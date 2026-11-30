"""Finite all-prime Rosser labels for the positive Greaves terms."""
from bisect import bisect_right
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

from flint import arb, ctx, fmpq

LABEL = Q(1123, 1000)
SUPPORT = Q(10331, 100000)
GRID, DEPTH, SCALE = 2048, 64, 2**180


def ball(v):
    v = Q(v)
    return arb(fmpq(v.numerator, v.denominator))


def lower_rational(v, scale=10**12):
    return Q(int((v.lower()*scale).floor().unique_fmpz()), scale)


def upper_integer(v):
    return int(v.upper().ceil().unique_fmpz())


@lru_cache(maxsize=1)
def envelopes(prec):
    """R1 positive-measure recursion at K=1, same certified tail majorant."""
    import main_s5 as s
    assert prec == ctx.prec and prec >= 96
    e = arb(1).exp()
    q = ball(Q(99, 100))
    assert e/3 < 1-1/(18*e) < q and 1-1/(9*e) < q
    width = 16*GRID+1
    even = [0]*width
    layer = [0]*(3*GRID+1)
    for j in range(GRID, 3*GRID):
        layer[j] = ((3*GRID-j)*SCALE+j-1)//j
    for depth in range(2, DEPTH+1):
        old = layer
        assert old[-1] == 0
        layer = [0]*((depth+2)*GRID+1)
        running = 0
        for j in range(len(layer)-1, (2 if depth%2 == 0 else 3)*GRID-1, -1):
            running += old[j-GRID]
            layer[j] = (running+j-1)//j
        if depth%2:
            peak = layer[3*GRID]
            for j in range(GRID, 3*GRID):
                layer[j] = (3*GRID*peak+j-1)//j
        else:
            for j in range(min(width,len(layer))):
                even[j] += layer[j]
    norm = arb(0)
    for i in range(2, DEPTH+2):
        norm = norm.max(arb(layer[i*GRID])/(SCALE*s.s5_h(arb(i+1))))
    return even,norm*q*q/(1-q*q)


def factor(sigma):
    import main_s5 as s
    assert 2 <= sigma <= 16
    # Evaluate both the finite decreasing majorant and its tail at a lower s.
    values, tail = envelopes(ctx.prec)
    i = (sigma*GRID).__floor__()
    return (1-arb(values[i])/SCALE-tail*s.s5_h(ball(sigma))).max(0)


@lru_cache(maxsize=3)
def primes_at(limit,prec):
    assert limit <= 5_000_000 and prec == ctx.prec and prec >= 96
    flags = bytearray(b'\1')*(limit+1)
    flags[:2] = b'\0\0'
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = b'\0'*((limit-p*p)//p+1)
    primes, harmonic, products = [], [0], [arb(1)]
    M = 2**56
    record = arb(0)
    vo = arb(1)
    for p in range(3,limit+1,2):
        if flags[p]:
            record = record.max(arb(p).log()*vo)
            vo *= arb(p-1)/p
            primes.append(p)
            harmonic.append(harmonic[-1]+M//p)
            products.append(vo)
    c = ball(LABEL)
    assert record < c
    pieces = (3*(-3*c).exp(),ball(Q(1,25)),15*(-9*c/2).exp(),
              35*(-45*c/8).exp(),ball(Q(1,11)),1/arb(100).sqrt())
    assert all(x < ball(SUPPORT) for x in pieces)
    return primes,harmonic,products


def prime_index(primes,log_bound):
    y = ball(log_bound).exp()
    j = y.ceil().unique_fmpz()
    assert j is not None
    return bisect_right(primes,int(j)-1)


def endpoint_tables(tau,a,b,L,stop,edges):
    """Closed L-subintervals with exact prime-prefix inclusion at both ends."""
    cut = upper_integer(ball(b*tau*stop).exp())
    cap = 2**(cut-1).bit_length()
    ps, harmonic, products = primes_at(cap,ctx.prec)
    N = max(1, (32*(stop-L)).__ceil__())
    knots = [tau*(L+(stop-L)*Q(i,N)) for i in range(N+1)]
    at = [[prime_index(ps,t*ell) for t in edges] for ell in knots]
    volume = ball(knots[0])*products[at[1][-1]]/2
    for u,row in zip(knots,at[1:]):
        volume = volume.min(ball(u)*products[row[-1]]/2)
    return volume,[(lo,hi) for lo,hi in zip(at,at[1:])],harmonic


def weighted_bounds(heights,boxes,H,upper):
    coeffs = [-heights[0]]+[x-y for x,y in zip(heights,heights[1:])]+[heights[-1]]
    best = None
    for lo,hi in boxes:
        val = arb(0)
        for c,l,r in zip(coeffs,lo,hi):
            x,y = c*H[l],c*(H[r]+r)
            val += x.max(y) if upper else x.min(y)
        best = val if best is None else (best.max(val) if upper else best.min(val))
    return best/(2**56)


def positive_candidates(tau,a,b,L,stop,delta):
    import smooth_general as gen
    from smooth_positive import density
    tau,a,b,L,stop,delta = map(Q,(tau,a,b,L,stop,delta))
    U,V,W = gen.opt.weight_params(tau)
    assert 0 < V < a < b < Q(1,3) < U < 1 and tau*U < Q(1,2)
    assert 2*ball(-L/2).exp() < ball(gen.opt.s.DEGREE_SLACK*L)
    assert L <= stop and 0 <= delta <= Q(1,2)
    ell,top = tau*L,tau*stop
    es = gen.mesh(a,b,1600)
    wt = [ball(gen.opt.s5_weight(u,U,V)) for u in es[:-1]]
    assert all(w >= 0 for w in wt) and ball(a*ell).exp() > 2
    volume,boxes,prefix = endpoint_tables(tau,a,b,L,stop,es)
    # log(Y)/v_* >= (log(Y)/ell) * (2 ell V(Z)/c).
    correction = lower_rational(2*volume/ball(LABEL))
    assert correction > 0
    mass = weighted_bounds(wt,boxes,prefix,True)
    root,marked = [(arb(0),'zero')],[(arb(0),'zero')]
    for off in (Q(-2),Q(-1),Q(-1,2),Q(-1,4),Q(0),Q(1,4),Q(1,2),Q(1),Q(2),Q(3),Q(4),Q(5)):
        T = Q(1,2)-off/L
        sig = T/tau
        if T > tau or sig < 2*b or not 2 <= sig*correction <= 16:
            continue
        if not ball(T*L).exp() >= 100:
            continue
        E = ball((T-Q(1,2))*(stop if T>Q(1,2) else L)).exp()
        def charge(small):
            A = ball(SUPPORT)
            C = density(ball(small*L)+A.log(),b*top)
            reduction = (A*E/(4*ball(delta))).min(1) if delta else arb(1)
            return ball(top/(2*(1-delta)))*E*A*C*reduction
        root.append((ball(W)*(volume*factor(sig*correction)-charge(T)),off))
        if sig < 3*b or (sig-b)*correction < 2 or not ball((T-tau*b)*L).exp() >= 100:
            continue
        heights = [w*factor((sig-v)*correction) for w,v in zip(wt,es[1:])]
        marked.append((volume*weighted_bounds(heights,boxes,prefix,False)
                       -mass*charge(T-tau*b),off))
    r,g = max(root,key=lambda item:float(item[0]))
    m,j = max(marked,key=lambda item:float(item[0]))
    return r+m-gen.bad_square(tau,a,U,W,L,stop)/ball(1-delta),g,j
