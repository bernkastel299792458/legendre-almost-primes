"""Explicit Greaves sieve in a square window. Run with python -I -B -X utf8.
The embedded data are rational sieve choices, never computed margins.
--dump displays the choices. --rows writes an independent upper bound per q block.
"""
import argparse
import base64
import csv
import json
import math
import zlib
from math import isqrt
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from flint import arb, ctx, fmpq, fmpz
if not __debug__:
    raise RuntimeError("run without -O; the certificate checks its hypotheses with assertions")
ctx.prec = 160
_JQ, _jfmpq, _jfmpz, _jcache, _jmath = Q, fmpq, fmpz, lru_cache, math



@lru_cache(maxsize=2)
def gram_surplus_table(prec):
    # For every k < R <= k+1, the strict prefix includes 1,...,k.
    limit=1<<18
    phi=list(range(limit+1))
    sf=bytearray([1])*(limit+1)
    for p in range(2,limit+1):
        if phi[p]!=p:
            continue
        for k in range(p,limit+1,p):
            phi[k]-=phi[k]//p
        if p*p<=limit:
            sf[p*p::p*p]=bytes(limit//(p*p))
    scale=1<<48
    lower=[None]*limit.bit_length()
    acc=0
    for k in range(1,limit):
        if sf[k]:
            acc+=scale//phi[k]
        j=k.bit_length()-1
        value=arb(acc)/scale-arb(k+1).log()
        lower[j]=value if lower[j] is None else lower[j].min(value)
    tail=arb('1.332')-12/arb(limit).root(3)
    rows=[]
    for j in reversed(range(limit.bit_length())):
        if lower[j] is not None:
            tail=tail.min(lower[j])
        rows.append((1<<j,tail))
    return rows

def gram_surplus(logR):
    size=logR.exp()
    for cutoff,val in gram_surplus_table(ctx.prec):
        if size>cutoff:
            return val
    return arb(0)


S5_END = 463181

S5_GRID = 2048

S5_SCALE = 1 << 180

S5_DEPTH = 64

S5_TAG = Q(10331,100000)

DEGREE_SLACK = Q(1,10**24)

GC = Q(148,100)

S5_NUM, S5_DEN = 100027, 100000

def ball(x):
    x = Q(x)
    return arb(fmpq(x.numerator,x.denominator))

@lru_cache(maxsize=2)
def s5_tags(prec):
    assert prec == ctx.prec and ctx.prec >= 96
    K = ball(Q(S5_NUM,S5_DEN))
    assert 350000 <= S5_END < 4*10**9
    assert 1 + 2/(arb(S5_END).sqrt()*arb(S5_END).log()) < K
    assert ball(Q(100016,100000)) < K
    marked = bytearray(S5_END+1)
    for p in range(2, math.isqrt(S5_END)+1):
        if not marked[p]:
            marked[p*p::p] = b'\x01' * (1+(S5_END-p*p)//p)
    assert not marked[S5_END]
    product, previous, record, count = arb(1), arb(0), 0, 0
    for p in range(3, S5_END, 2):
        if marked[p]:
            continue
        value = arb(p).log()*product
        if value > previous:
            previous, record = value,p
        else:
            assert value < previous
        product *= arb(p-1)/p
        count += 1
    c = arb(S5_END).log()*product
    assert c > previous and record == 302831 and count == 38683
    support = (3*(-3*c).exp(), ball(Q(1,25)), 15*(-9*c/2).exp(),
               35*(-45*c/8).exp(), ball(Q(1,11)), 1/arb(100000).sqrt())
    assert all(v < ball(S5_TAG) for v in support)
    return c

def s5_h(s):
    if s <= 2:
        return arb(-2).exp()
    if s <= 3:
        return (-s).exp()
    return 3*(-s).exp()/s

def s5_ceil(a,b):
    return (a+b-1)//b

@lru_cache(maxsize=2)
def s5_envelope(prec):
    assert prec == ctx.prec
    s5_tags(prec)
    K, q, e = ball(Q(S5_NUM,S5_DEN)), ball(Q(99,100)), arb(1).exp()
    assert e/3 < 1-1/(18*e)
    assert (K-1)*4*e/3+K*(1-1/(18*e)) < q
    assert 3*K*(K-1)+K*K*(1-1/(9*e)) < q
    grid,scale,N,D = S5_GRID,S5_SCALE,S5_NUM,S5_DEN
    width = 16*grid+1
    sums = [[0]*width for _ in range(2)]
    layer = [0]*(3*grid+1)
    for j in range(grid,3*grid):
        layer[j] = s5_ceil(scale*(3*N*grid-D*j),D*j)
    for depth in range(1,S5_DEPTH+1):
        if depth > 1:
            prev = layer
            assert prev[-1] == 0
            layer = [0]*((depth+2)*grid+1)
            running = 0
            first = (2 if depth%2 == 0 else 3)*grid
            for j in range(len(layer)-1,first-1,-1):
                now = prev[j-grid]
                running += now
                layer[j] = s5_ceil((N-D)*now*j+N*running,D*j)
            if depth%2:
                base = layer[3*grid]
                for j in range(grid,3*grid):
                    layer[j] = s5_ceil(3*grid*N*base,D*j)
        target = sums[depth%2]
        for j in range(min(width,len(layer))):
            target[j] += layer[j]
    norm = arb(0)
    for i in range(2,S5_DEPTH+2):
        norm = norm.max(arb(layer[i*grid])/(scale*s5_h(arb(i+1))))
    return sums,[norm*q**k/(1-q*q) for k in (2,1)]

def rosser_factor(upper,s):
    s = min(Q(s),Q(16))
    assert s >= (1 if upper else 2)
    sums,tails = s5_envelope(ctx.prec)
    i = int(upper)
    excess = arb(sums[i][(s*S5_GRID).__floor__()])/S5_SCALE + tails[i]*s5_h(ball(s))
    return 1+excess if upper else 1-excess

def mertens_pair(loglo):
    """Error in sum_{a<=p<b} 1/p - log(log b/log a), for log a >= loglo."""
    loglo = Q(loglo)
    assert loglo >= 7
    c = Q(42, 100) if loglo >= 23 else (2 if loglo >= 11 else 5)
    return c / loglo**3

def _rosser(upper, cap, sigma, L0):
    assert ball(cap * L0) > arb(S5_END).log()
    factor = rosser_factor(upper, sigma / cap)
    if not upper and not factor > 0:
        return arb(0)
    error = 1 / (2 * ball(cap * L0)**2)
    product = (-arb.const_euler()).exp() / ball(cap)
    return product * (1 + error if upper else 1 - error) * factor

def lower(cap, sigma, L0):
    """Lower sieve coefficient; the zero weight is available if a lower sieve fails."""
    cap, sigma, L0 = map(Q, (cap, sigma, L0))
    assert cap > 0 and sigma >= 0 and L0 > 0
    if sigma < 2 * cap or not ball(cap * L0) > arb(S5_END).log():
        return arb(0)
    return _rosser(False, cap, sigma, L0)

def mesh(lo, hi, scale):
    """Shared rational grid, with exact final partial cell."""
    return [lo] + [Q(i, scale) for i in range((lo*scale).__floor__()+1,
                                                (hi*scale).__ceil__())] + [hi]

@lru_cache(maxsize=16000)
def log_ratio(lo, hi):
    return ball(hi / lo).log()

@lru_cache(maxsize=32000)
def endpoint_error(edge, logD0):
    return ball(mertens_pair(edge*logD0)/2)

def prime_integral(edges, heights, logD0, upper_bound):
    """Abel summation with one left-limit remainder at each mesh boundary."""
    assert len(heights) + 1 == len(edges)
    area = arb(0)
    fee = abs(heights[0])*endpoint_error(edges[0],logD0)
    fee += abs(heights[-1])*endpoint_error(edges[-1],logD0)
    for i, value in enumerate(heights):
        area += value * log_ratio(edges[i], edges[i+1])
        if i:
            fee += abs(value - heights[i-1])*endpoint_error(edges[i],logD0)
    return area + (fee if upper_bound else -fee), fee

@lru_cache(maxsize=160000)
def cap_loss(r, c):
    """Integral of (r-v)/v from c to r when r>c."""
    return ball(r)*log_ratio(c, r)-ball(r-c) if r > c else arb(0)

@lru_cache(maxsize=32000)
def reciprocal_prime_factor(u, ell):
    return 1 + 1/(ball(u*ell).exp()-1)

def gram(r, c, ell):
    """Return g,d with G(D^r,D^c) >= g log D+d, d>=0, for log D>=ell."""
    assert c <= r <= 2*c
    extra = ball(Q(1332, 1000)) - 12*(-ball(r*ell)/3).exp()
    if r*ell < 16:
        extra = extra.max(gram_surplus(ball(r*ell)))
    if r == c:
        return ball(r), extra.max(0)
    err = ball(mertens_pair(c*ell))
    inflate = reciprocal_prime_factor(c, ell)
    g = ball(r)-inflate*(cap_loss(r, c)+err*ball(r-c))
    d = extra-inflate*ball(GC)*(log_ratio(c, r)+err)
    if not d >= 0:
        g += d.min(0)/ball(ell)
        d = arb(0)
    assert g > 0
    return g, d

def singleton(u, r, c, ell, g, d):
    """Uniform lower bound on 1+lambda_p for log_D p>=u, p<D^c."""
    s = r-u
    k = ball(s)
    if s > c:
        k -= cap_loss(s, c)
        k += ball(mertens_pair(c*ell))*ball(s-c)
    ratio = (k/g).max((k+ball(GC/ell))/(g+d/ball(ell)))
    return (1-reciprocal_prime_factor(u, ell)*ratio).max(0)

def weight_params(tau):
    degree = (1+DEGREE_SLACK)/tau
    U = (2*degree-1)/3
    V = (1-U)/2
    return U,V,U-V

def s5_weight(u,U,V):
    return min(u-V,9*(U-Q(1,3))*u*u,U-V)

def positive_s5(tau,L,a,b,grid,Tbase,Tpos):
    """Tbase and Tpos are total-level exponents to base x. Others to base D."""
    tau,a,b,Tbase,Tpos = map(Q,(tau,a,b,Tbase,Tpos))
    U,V,W = weight_params(tau)
    ell = tau*L
    assert 0<V<a<b<Q(1,3)<U<1
    assert a*ell >= 7 and ball(b*ell)>arb(S5_END).log()
    assert 2*(-arb(L)/2).exp() < ball(DEGREE_SLACK*L)
    assert Tbase<=tau and Tpos<=tau
    assert (Q(1,2)-max(Tbase,Tpos))*L >= 1
    assert Tbase>=2*b*tau and Tpos>=3*b*tau
    assert ball(min(Tbase,Tpos-b*tau)*L)>arb(100000).log()
    assert Tbase<=16*b*tau and Tpos-a*tau<=16*b*tau
    base=ball(W)*lower(b,Tbase/tau,ell)
    pos_edges=mesh(a,b,grid)
    p_steps=[]
    coeffs=[]
    for u,v in zip(pos_edges,pos_edges[1:]):
        w=ball(s5_weight(u,U,V))
        p_steps.append(w*lower(b,Tpos/tau-v,ell))
        coeffs.append(w)
    positive,fee_main=prime_integral(pos_edges,p_steps,ell,False)
    mass,fee_mass=prime_integral(pos_edges,coeffs,ell,True)
    # Count odd d below A*D'. Odd and squarefree allows excluding 3^2,5^2,7^2.
    period=2*9*25*49
    density=Q(8*24*48,period)
    # Incomplete period has at most one period's length of odd candidates.
    # X=D' >= exp((Tpos-b*tau)L); absorb this endpoint error uniformly.
    def count_ratio(level):
        odd=(ball(S5_TAG)+(-ball(level*L)).exp())/2
        sf=ball(density*S5_TAG)+ball(period//2)*(-ball(level*L)).exp()
        return odd.min(sf)
    def fee(level):
        return ball(ell)/2*(-ball((Q(1,2)-level)*L)).exp()
    rem_base=fee(Tbase)*ball(W)*count_ratio(Tbase)
    rem_pos=fee(Tpos)*mass*count_ratio(Tpos-b*tau)
    assert ball(a*ell).exp()-1>arb(1).exp() and L>6
    square_small=ball(W*ell).min(ball(9*(U-Q(1,3))*(a*a*ell+2*a+2/ell)))
    square=(square_small/(ball(a*ell).exp()-1)
            +ball(W*ell)*(1+(-arb(L)/2).exp())*(-arb(L)/6).exp())
    return dict(base=base,positive=positive,square=square,rem_base=rem_base,
                rem_positive=rem_pos,abel_positive=fee_main,mark_mass=mass,
                abel_mark_mass=fee_mass,lower_p_cells=len(coeffs))


@lru_cache(maxsize=64000)
def pair_kernel(t, t1, v, ell, tau, H, stop=None):
    """Main and remainder coefficients per 1/(p q), before the pair weight."""
    assert 0 < H <= Q(1, 2)
    r = (H/tau - t1 - v)/2
    if r <= 0:
        raise ValueError(f"nonempty prime-pair cell above direct level {H}: {t1=}, {v=}")
    c = min(t, r)
    assert r <= 2*c
    g, d = gram(r, c, ell)
    # For all larger ell, ell/(g ell+d)^2 is decreasing after d/g.
    # Replacing d by a smaller constant preserves the lower bound for G.
    drem = d.min(g*ball(ell))
    logR0 = ball(r*ell)
    K = arb('3.335677').min(arb('1.599904')+arb('38.15809')*(-logR0/2).exp())
    main = 1 / (g if stop is None else g+d/ball(tau*stop))
    rem = ((K/(g+drem/ball(ell)))**2 / ball(2*ell)
           * (-ball((Q(1,2)-H)*ell/tau)).exp())
    return main, rem

def pair_factor(t, t1, v, ell, tau, H, unpaid, stop=None):
    """Per-cell bounds prior to multiplication by the two prime masses."""
    if unpaid.is_zero():
        return arb(0), arb(0)
    m, e = pair_kernel(t,t1,v,ell,tau,H,stop)
    return unpaid*m, unpaid*e

def pair_cell(t,t1,r,c,ell,tau,H,a,pgrid,g,d,weight,W,stop=None):
    """Post p summation, pre q summation. W means U-V; weight is W(t)."""
    if a >= c:
        return arb(0), arb(0)
    edges = mesh(a,c,pgrid)
    main, rem = [], []
    for u,v in zip(edges,edges[1:]):
        lam = singleton(u,r,c,ell,g,d)
        unpaid = (ball(weight(v))-ball(W-weight(t1))*lam**2).max(0)
        m,e = pair_factor(t,t1,v,ell,tau,H,unpaid,stop)
        main.append(m)
        rem.append(e)
    return prime_integral(edges,main,ell,True)[0], prime_integral(edges,rem,ell,True)[0]


def _jb(x):
    x = _JQ(x)
    return arb(_jfmpq(x.numerator, x.denominator))

@_jcache(maxsize=1)
def _j_phi_sums(precision):
    # Squarefree harmonic sums up to 4095, including k=1.
    limit = 2**12
    phi = list(range(limit))
    free = bytearray([1])*limit
    for p in range(2, limit):
        if phi[p] == p:
            for k in range(p, limit, p):
                phi[k] -= phi[k]//p
            for k in range(p*p, limit, p*p):
                free[k] = 0
    total = arb(0)
    result = []
    for k in range(1, limit):
        if free[k]:
            total += arb(1)/phi[k]
        if (k+1) & k == 0:
            result.append(total)
    assert len(result) == 12
    return result

@_jcache(maxsize=512)
def _j_smooth_gcd(A, B, precision):
    assert min(A,B) > 1
    result = _jb(A).zeta()*_jb(B).zeta()
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        a,b = arb(p)**_jb(-A), arb(p)**_jb(-B)
        result *= (1+a+b)*(1-a)*(1-b)
    return result

@_jcache(maxsize=8192)
def _j_primorial_ratio(radius_log, precision):
    """Uniform upper bound on (d/phi(d))/(L'/L) for d < exp(r L')."""
    cap = _jb(radius_log)
    prod, ratio, p = 1,_JQ(1),2
    while True:
        while not _jfmpz(p).is_prime():
            p += 1
        prod *= p
        new = ratio*_JQ(p,p-1)
        logprod = arb(prod).log()
        if logprod > cap:
            return _jb(ratio).max(_jb(new)*cap/logprod)
        ratio = new
        p += 1

def _j_mertens(loglo):
    assert loglo >= 7
    return (_JQ(42,100) if loglo>=23 else 2 if loglo>=11 else 5)/loglo**3

@_jcache(maxsize=8192)
def _j_weight_series(r,c,L,precision):
    den = _jb(min(r,c))
    if r>c:
        err = _jb(_j_mertens(c*L))
        den = den.max(_jb(2*r-c)-(_jb(r)+arb(1)/L)*_jb(r/c).log()
                      -err*(_jb(r-c)+arb(1)/L))
    ratio = _j_primorial_ratio(r*L,precision)/(den*L)
    return [arb(1).min(ratio*s) for s in _j_phi_sums(precision)]

@_jcache(maxsize=100000)
def _j_geom(p,r,c,L,precision):
    b = arb(2)**_jb(-p)
    acc = 1/(1-b)
    for w in reversed(_j_weight_series(r,c,L,precision)):
        acc = w+b*acc
    # All box powers refer to LOWER dyadic endpoints.
    return b*acc

_JHALF = _JQ(1,2)

_JQUARTER = _JQ(1,4)

@_jcache(maxsize=16000)
def _j_original_dc(t0,t1,r,c,L,prec):
    """S3 Fejer DC on the original support; multiply by exp(-gap*L)."""
    den=_jb(min(r,c))
    if r>c:
        den=den.max(_jb(2*r-c)-(_jb(r)+arb(1)/L)*_jb(r/c).log()
                    -_jb(_j_mertens(c*L))*(_jb(r-c)+arb(1)/L))
    const=arb('3.335677').min(arb('1.599904')+arb('38.15809')*_jb(-r*L/2).exp())
    density=(_jb(t1/t0).log()+_jb(_j_mertens(t0*L))).min(_jb(_JQ(63,50)/(t1*L)))
    return density*(const/den)**2/(2*L)

def _j_dc_cutoffs(kapset, raw, slope, stationary, total,L):
    # Numerics suggest a rational cutoff; the chosen row is fully rechecked.
    dc0=raw*_jb((total-_JHALF)*L).exp()
    at_slope=(dc0/slope).log()
    at_stationary=_jb(_JQ(4,5))*(4*dc0/stationary).log()
    y=at_slope.min(at_stationary)
    tick=int((8*y).mid().floor().unique_fmpz())
    lower=max(_JQ(0),total-_JHALF)
    kapset.update(max(lower,_JQ(tick+i,8*L)) for i in (-8,0,8))

def joint_ge(t0,t1,r,c,L):
    t0,t1,r,c=map(_JQ,(t0,t1,r,c))
    assert 0<t0<t1 and 0<c<=min(r,t0) and r>0 and L>=16
    assert (1-r-t1)*L>=1 and t0*L>=7
    # The Cauchy outer axis is the longer merged axis m=q*a.
    delta = arb(1).min(_jb(t1/t0).log()+_jb(_j_mertens(t0*L)))
    sdelta = delta.sqrt()
    pi, half, quarter = arb.pi(), _JHALF, _JQUARTER
    diagonal = ((1,half,0,0,0),(half,1,0,0,0))
    template = ((1,1,0,0,0),*diagonal,(_JQ(3,2),_JQ(3,2),-half,-half,half),
                (quarter,3*quarter,quarter,quarter,0))
    fixed=[]
    for p,q,phase,xpo,j in template:
        geom = _j_geom(p,r,c,L,ctx.prec)*_j_geom(q,r,c,L,ctx.prec)
        gcd = _j_smooth_gcd(p+q+phase,p+q+2*phase,ctx.prec)
        sparse = delta if p==q==1 else sdelta
        fixed.append(geom*gcd*sparse*(arb(L)**_jb(1+j))/2)
    total=t1+2*r
    # Endpoint derivative estimate (D),(H) of S2 with the actual displacement
    # 2 sqrt(x)/(ge^2). Its low-frequency piece has (g,e) exponents 3/2-s,3/2.
    diff_choices = {1: [], 2: []}
    for idx in (1,2):
        p,q,_,_,_=template[idx]
        raw = 4*(arb(2) if idx==1 else arb(5)).sqrt()
        gap = half-p*(t1+r)-q*r
        for off in (3,8,16):
            lam = total-half-_JQ(off,L)
            if lam<=0:
                continue
            lows=[]
            for s in (quarter, _JQ(1,8)):
                low_gap = gap+s*(total-half-lam)
                if low_gap*L<1:
                    continue
                series = _j_geom(p-s,r,c,L,ctx.prec)*_j_geom(q-s,r,c,L,ctx.prec)
                gcd = _j_smooth_gcd(p+q-s,p+q,ctx.prec)
                coeff = raw*(2*pi)**_jb(s)/(_jb(s)*pi)
                lows.append(series*gcd*sdelta*(L*coeff/2)*_jb(-low_gap*L).exp())
            if lows and gap*L>=2:
                low=min(lows,key=lambda x:x.mid())
                high0 = fixed[idx]*raw*_jb(-gap*L).exp()
                diff_choices[idx].append((lam,low+high0*(arb(1)/2+arb(4).log()/pi),high0))
    # Balancing the DC and positive-resonance powers. Neighbouring candidates
    # absorb the different constants. Each candidate is separately certified.
    centre = max(_JQ(0), (3*total-1-2*r)/5)
    offsets = (-6,-3,0,3,6)
    kapset = {max(_JQ(0),centre+_JQ(i,L)) for i in offsets}
    # When one of the two zero-order harmonics dominates, the radius which
    # balances DC against that term's slope can be much smaller.
    dc0 = 4*fixed[0]*_jb((total-half)*L).exp()
    slope = sum(fixed[i]*k/pi*_jb((p*(t1+r)+q*r-half)*L).exp()
                for i,k,(p,q,_,_,_) in zip((1,2),(4*arb(2).sqrt(),4*arb(5).sqrt()),diagonal))
    ymid = int(((dc0/slope).log()*8).mid().floor().unique_fmpz())
    kapset.update(max(_JQ(0),_JQ(ymid+i,8*L)) for i in (-8,0,8))
    rawdc=_j_original_dc(t0,t1,r,c,L,ctx.prec)
    stat_guess=32*fixed[4]*_jb((quarter*(t1+r)+3*quarter*r-quarter)*L).exp()
    _j_dc_cutoffs(kapset,rawdc,slope,stat_guess,total,L)
    kapset = sorted(kapset)
    best=None
    for kap in kapset:
        eps = _jb(-kap*L).exp()
        if kap:
            w0 = arb(1)/2+(1+(1+eps).log()+_jb(kap*L))/pi
            wneg = _jb(_JQ(3,2)).zeta()/pi+(2*eps.sqrt()).min(arb(1)/2)
            wpos = (1+eps)**_jb(quarter)*(4/pi+arb(1)/2)
            dc = 4
        else:
            w0 = wneg = wpos = 1/(2*pi)+arb(1)/4
            dc=2
        coeffs=(dc, 4*arb(2).sqrt()*w0,4*arb(5).sqrt()*w0,
                16*(2/pi).sqrt()*wneg,
                2*wpos*(8*arb(2).sqrt()*_jb(_JQ(5,2))/15).sqrt()
                *arb(4)**_jb(1+quarter)*(1+2*_jb(-_JQ(L,2)).exp())**_jb(quarter))
        values=[]; gaps=[]
        for idx,((p,q,phase,xpo,j),cnst,cf) in enumerate(zip(template,fixed,coeffs)):
            if idx==0:
                xpo=-kap
            elif idx==4:
                xpo+=kap/4
            gap=half-p*(t1+r)-q*r-xpo
            degree = 1+j+int(bool(kap) and idx in (1,2))
            if idx==0 and gap>=0:
                raw=rawdc*_jb(-gap*L).exp()
                if gap*L>=degree:
                    raw=raw.min(cnst*cf*_jb(-gap*L).exp())
                values.append(raw)
                gaps.append(gap)
                continue
            if gap<=0 or gap*L<degree:
                break
            paid=cnst*cf*_jb(-gap*L).exp()
            for lam,base,slope0 in diff_choices.get(idx,()):
                if kap>=lam:
                    paid=paid.min(base+slope0*_jb((kap-lam)*L)/pi)
            values.append(paid)
            gaps.append(gap)
        if len(values)==len(template):
            value=sum(values,arb(0))
            if best is None or value.mid()<best[0].mid():
                best=value,kap,min(gaps),values
    return (arb.pos_inf(),None,None,[]) if best is None else best

@_jcache(maxsize=10000)
def _j_divmoment(r,L,prec):
    y=_jb(2*r*L)
    # majorizes sum_{n<=e^y} d_9(n)/e^y by induction on log-harmonic measures
    poly=sum(_jmath.comb(8,k)*y**k/_jmath.factorial(k) for k in range(9))
    # 9^omega(n)=sum_{d|n} mu^2(d)8^omega(d); keep the small prime Euler factors.
    s=1+8/y
    correction=arb(1)
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        z=arb(p)**(-s)
        correction*=(1+8*z)*(1-z)**8
    rankin=arb(8).exp()*(1+y/8)**8*correction
    return poly.min(rankin).sqrt()

@_jcache(maxsize=4096)
def _j_divprofiles(r,L,prec):
    y=_jb(2*r*L)
    M=_j_divmoment(r,L,prec)
    # gcd(d1,d2)<2^(j+1). Mark its prime factors with p^(-alpha).
    bounds=[M for j in range(48)]
    s=1+3/y
    for alpha in (_JQ(1,8),_JQ(1,4),_JQ(1,2),_JQ(1)):
        al=_jb(alpha)
        correction=arb(1)
        for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
            z=arb(p)**(-s)
            v=arb(p)**(-al)
            correction*=(1+(3+4*v+v*v)*z)*(1-z)**3*(1-v*z)**4*(1-v*v*z)
        sq=arb(3).exp()*(1+y/3)**3*(1+al).zeta()**4*(1+2*al).zeta()*correction
        step=arb(2)**al
        val=sq.sqrt()
        for j in range(len(bounds)):
            val*=step
            bounds[j]=bounds[j].min(val)
    return bounds,M

@_jcache(maxsize=30000)
def _j_lcmseries(p,r,c,L,prec):
    b=arb(2)**_jb(-p)
    bounds,M=_j_divprofiles(r,L,prec)
    weights=_j_weight_series(r,c,L,prec)
    acc=M/(1-b)
    for j in reversed(range(len(bounds))):
        w=weights[j] if j<len(weights) else 1
        acc=w*w*bounds[j]+b*acc
    return b*acc

def joint_lcm(t0,t1,r,c,L):
    t0,t1,r,c=map(_JQ,(t0,t1,r,c))
    assert t0*L>=7 and L*(1-max(2*r,t1))>=1 and c<=min(r,t0)
    total = 2*r+t1
    # Long q when its exponent dominates; orient long axis outside Schwarz.
    q_out = t1>=2*r
    a,b = (t1,2*r) if q_out else (2*r,t1)
    half,quarter,pi=_JHALF,_JQUARTER,arb.pi()
    delta = arb(1).min(_jb(t1/t0).log()+_jb(_j_mertens(t0*L)))
    loglo=_jb(t0*L)-arb(2).log()
    if loglo>23:
        delta=delta.min(1/(2*loglo)+arb('0.42')/loglo**3)
    sdelta=delta.sqrt()
    rows=((1,1,0,0),(1,half,0,0),(half,1,0,0),(_JQ(3,2),_JQ(3,2),-half,half),
          (quarter,3*quarter,quarter,0))
    geos=[]
    for i,(p,q,xpo,j) in enumerate(rows):
        pq,pl=(p,q) if q_out else (q,p)
        ratio=arb(2)**_jb(-pq)
        # Extend q dyadic series to infinity; all terms have positive p.
        geo=ratio/(1-ratio)*_j_lcmseries(pl,r,c,L,ctx.prec)
        if i==0:
            sparse=delta
        elif not q_out and i==2:
            sparse=delta
        elif not q_out and i==4:
            sparse=arb(1).min(_jb(_JQ(15,8)).sqrt()*delta)
        else:
            sparse=sdelta
        if q_out and i==4:
            sparse*=_jb(_JQ(15,8)).sqrt()
        geos.append(geo*sparse*arb(L)**_jb(1+j)/2)
    centre=max(_JQ(0),(3*total-1-2*b)/5)
    kapset={max(_JQ(0),centre+_JQ(off,L)) for off in (-8,-4,0,4,8)}
    rawdc=_j_original_dc(t0,t1,r,c,L,ctx.prec)
    slope=sum(geos[i]*cn/pi*_jb((p*a+q*b-half)*L).exp()
              for i,cn,(p,q,_,_) in zip((1,2),(4*arb(2).sqrt(),4*arb(5).sqrt()),rows[1:3]))
    stat_guess=32*geos[4]*_jb((quarter*a+3*quarter*b-quarter)*L).exp()
    _j_dc_cutoffs(kapset,rawdc,slope,stat_guess,total,L)
    best=None
    for k in kapset:
        e=_jb(-k*L).exp()
        if k:
            w0=arb(1)/2+(1+(1+e).log()+_jb(k*L))/pi
            wneg=_jb(_JQ(3,2)).zeta()/pi+(2*e.sqrt()).min(arb(1)/2)
            wpos=(1+e)**_jb(quarter)*(4/pi+arb(1)/2)
            dc=4
        else:
            dc=2
            w0=wneg=wpos=1/(2*pi)+arb(1)/4
        coeffs=(dc,4*arb(2).sqrt()*w0,4*arb(5).sqrt()*w0,16*(2/pi).sqrt()*wneg,
                2*wpos*(8*arb(2).sqrt()*_jb(_JQ(5,2))/15).sqrt()*arb(4)**_jb(1+quarter)*(1+2*_jb(-_JQ(L,2)).exp())**_jb(quarter))
        vals=[]; gaps=[]
        for i,((p,q,xpo,j),cf,geo) in enumerate(zip(rows,coeffs,geos)):
            xpo=-k if i==0 else xpo+k/4 if i==4 else xpo
            gap=half-p*a-q*b-xpo
            degree=5+j+int(bool(k) and i in (1,2))
            if i==0 and gap>=0:
                raw=rawdc*_jb(-gap*L).exp()
                if gap*L>=degree:
                    raw=raw.min(geo*cf*_jb(-gap*L).exp())
                vals.append(raw)
                gaps.append(gap)
                continue
            if gap<=0 or gap*L<degree: break
            vals.append(geo*cf*_jb(-gap*L).exp()); gaps.append(gap)
        if len(vals)==5:
            value=sum(vals,arb(0))
            if best is None or value.mid()<best[0].mid():
                best=value,k,min(gaps),vals
    return (arb.pos_inf(),None,None,[]) if best is None else best

def joint_method_detail(t0,t1,r,c,L):
    ge=joint_ge(t0,t1,r,c,L)
    lcm=joint_lcm(t0,t1,r,c,L)
    if lcm[0].is_finite() and (not ge[0].is_finite() or lcm[0].mid()<ge[0].mid()):
        return ('q-lcm', *lcm)
    return ('g-e', *ge)

def joint_bilinear_detail(t0,t1,r,c,L):
    return joint_method_detail(t0,t1,r,c,L)[1:]

def joint_bilinear(t0,t1,r,c,L):
    return joint_bilinear_detail(t0,t1,r,c,L)[0]


def direct_square(r, ell, g, d, gap, length):
    """Normalized upper coefficient per reciprocal outer prime, before C_q."""
    assert gap >= 0
    logR = ball(r*ell)
    numerator = arb('3.335677').min(arb('1.599904')+arb('38.15809')*(-logR/2).exp())
    # Exact finite numerator maximum at small radii can be used as well.
    if logR < 14:
        numerator = numerator.min(small_numerator(logR))
    surplus = d.min(g*ball(ell))
    return (numerator/(g+surplus/ball(ell)))**2 * (-ball(gap*length)).exp()/ball(2*ell)

@lru_cache(maxsize=1)
def small_caps():
    height = 1<<14
    phi = list(range(height+1))
    sigma = [1]*(height+1)
    sf = bytearray([1])*(height+1)
    for p in range(2,height+1):
        if phi[p] != p:
            continue
        for i in range(p,height+1,p):
            phi[i] -= phi[i]//p
            sigma[i] *= p+1
        if p*p<=height:
            sf[p*p::p*p]=bytes(height//(p*p))
    total, scale = 0,1<<36
    maxima=[Q(0)]*height.bit_length()
    for k in range(1,height+1):
        if sf[k]:
            total += (scale*sigma[k]+phi[k]-1)//phi[k]
        j=k.bit_length()-1
        maxima[j]=max(maxima[j],Q(total,k*scale))
    cap=Q('1.599904')+Q('38.15809')/math.isqrt(height)
    result=[]
    for j in reversed(range(len(maxima))):
        cap=max(cap,maxima[j])
        result.append((1<<j,ball(cap)))
    return result

def small_numerator(logR):
    for lo,val in small_caps():
        if logR.exp()>=lo:
            return val
    return arb('3.335677')


def _dr_terms(a,b,eta,k,L):
    """S2 PRIME upper-endpoint powers, for two half-shifted sawteeth."""
    half, quart = Q(1,2), Q(1,4)
    bk, length = ball(k), ball(L)
    pi = arb.pi()
    rounding = 1+(-bk*length).exp()
    w0 = arb(1)/2+(1+bk*length+rounding.log())/pi
    poisson = 4+3/pi*((1+bk)*length+arb(34).log())
    wp = (4/pi+arb(1)/2)*rounding**ball(quart)
    return (
        (a*b, Q(1), Q(1), -k, 0),
        (2*w0*(a*eta*b).sqrt(), Q(1), half, 0, int(k>0)),
        (2*w0*b*(a*poisson).sqrt(), half, Q(1), 0, int(k>0)+half),
        (2*(1+3/pi)*(a*b*length/pi).sqrt(),3*half,3*half,-half,half),
        (2*wp*b*(16*(2/pi).sqrt()*a).sqrt()
         *((1+2*(-length/2).exp())/2)**ball(quart),quart,3*quart,(1+k)/4,0)
    )

@lru_cache(maxsize=40000)
def direct_rosser_detail(t0,t1,sigma,L,prec):
    """Return cost, kappa, min gap, 5 normalized terms then small tail, direction."""
    assert prec==ctx.prec and 0<t0<t1 and sigma>0
    logmin = ball(t0*L)-arb(2).log()
    if logmin <= 23 or 1+max(t1,sigma)*L>L:
        return arb.pos_inf(),None,None,(),None
    gap0 = Q(1,2)-t1
    if gap0*L<1:
        return arb.pos_inf(),None,None,(),None
    density = 1/(2*logmin)+arb('.42')/logmin**3
    eta = ball(Q(33,128))
    # Every high q interval has its real top >= x^t0; the odd d tail is paid once.
    small = 128*density*(-ball(gap0*L)).exp()
    totallevel=t1+sigma
    short=min(t1,sigma)
    ideal=max(Q(0),(3*totallevel-1-2*short)/5)
    best=(arb.pos_inf(),None,None,(),None)
    for k in sorted({max(Q(0),ideal+Q(i,L)) for i in (-7,-4,-2,0,2,4,7)}):
        for prime_outer in (True,False):
            a,b=(density,eta) if prime_outer else (eta,density)
            terms=[]
            gaps=[gap0]
            for coeff,pu,pv,xpo,j in _dr_terms(a,b,eta,k,L):
                p,n=(pu,pv) if prime_outer else (pv,pu)
                gap=Q(1,2)-p*t1-n*sigma-xpo
                if gap<=0 or gap*L < 2+j:
                    break
                z=2**ball(-p)
                qseries=(1-z*(-ball(p*(t1-t0)*L)).exp())/(1-z)
                dseries=1/(1-2**ball(-n))
                terms.append(coeff*ball(S5_TAG)**ball(n)*qseries*dseries*(-ball(gap*L)).exp())
                gaps.append(gap)
            else:
                norm=ball(L)/2
                values=tuple(t*norm for t in (*terms,small))
                total=sum(values,arb(0))
                if not best[0].is_finite() or total.mid()<best[0].mid():
                    best=total,k,min(gaps),values,('q-outer' if prime_outer else 'q-inner')
    return best

def direct_rosser_bound(t0,t1,sigma,L,prec):
    """x-exponents; unweighted oscillatory cost in units h/L, or +inf."""
    return direct_rosser_detail(t0,t1,sigma,L,prec)[0]

def direct_rosser_cell(t,t1,ell,tau,T,H,a,pgrid,weight,W,stop=None,mode='B',cap_ratio=Q(1)):
    """Return (main per 1/q, pair main per 1/q, pair rem per 1/q, q-rem).

    q-rem is multiplied by the SUP of C(q) and already summed over q, in
    units h/log D. Remaining three outputs are pending the outer prime sum;
    main is pending multiplication by C(q) as well.
    """
    sigma=T/tau-t1
    L=ell/tau
    assert 0<=cap_ratio<=1
    cap=min(sigma,max(a,min(t,(1-t1)/2)))
    if cap>a:
        cap=a+cap_ratio*(cap-a)
    if sigma<=0 or ball(sigma*ell)<=arb(100000).log() or ball(cap*ell)<=arb(S5_END).log():
        raise ValueError('ineligible Rosser parameters')
    assert 0<cap<=t
    if not 1<=sigma/cap<=16:
        raise ValueError('Rosser ratio outside certified kernel range')
    joint=_rosser(True,cap,sigma,ell)
    cutoff=min(cap,sigma/3)
    main_pair,rem_pair=arb(0),arb(0)
    if cutoff>a:
        assert cutoff<=t and 2*cutoff+t1<=1
        edges=mesh(a,cutoff,pgrid)
        ms,es=[],[]
        for u,v in zip(edges,edges[1:]):
            m,e=pair_factor(t,t1,v,ell,tau,H,ball(weight(v)),stop)
            ms.append(m)
            es.append(e)
        main_pair=prime_integral(edges,ms,ell,True)[0]
        rem_pair=prime_integral(edges,es,ell,True)[0]
    if mode=='B':
        cost=ball(tau*(W-weight(t)))*direct_rosser_bound(t*tau,t1*tau,sigma*tau,L,ctx.prec)
    else:
        raise ValueError(mode)
    return joint,main_pair,rem_pair,cost


def positive_b_bound(t0,t1,sigma,L,fourier=None,details=False):
    """h/log(x) units, before sup w; a fixed inner tree of level x^sigma."""
    lo=ball(t0*L)-arb(2).log()
    half,qt=Q(1,2),Q(1,4)
    if not lo>23:
        return (arb.pos_inf(),None) if details else arb.pos_inf()
    assert 1+max(t1,sigma)*L<=L
    density=1/(2*lo)+arb('.42')/lo**3
    eta=ball(Q(33,128))
    centre=max(Q(0),(3*(t1+sigma)-1-2*min(t1,sigma))/5)
    gap0=half-t1
    assert gap0*L>=1
    tail=128*density*(-ball(gap0*L)).exp()
    pi=arb.pi()
    best=None
    cut=None
    for qouter in ((False,True) if fourier is None else (int(fourier[0]),)):
        assert qouter in (False,True)
        a,b=(density,eta) if qouter else (eta,density)
        template=((a*b/2,1,1,0),( (a*eta*b).sqrt(),1,half,0),
                  (b*a.sqrt(),half,1,0),((a*b*L/(2*pi)).sqrt(),3*half,3*half,-half),
                  (4*(2/pi)**ball(qt)*a.sqrt()*b,qt,3*qt,qt))
        fixed=[]
        for coeff,pu,pv,phase in template:
            pq,pd=(pu,pv) if qouter else (pv,pu)
            qr=2**ball(-pq)
            qgeom=(1-qr*(-ball(pq*(t1-t0)*L)).exp())/(1-qr)
            dgeom=1/(1-2**ball(-pd))
            coeff*=2*ball(half)**ball(phase)*ball(S5_TAG)**ball(pd)*qgeom*dgeom
            fixed.append((coeff,half-pq*t1-pd*sigma-phase))
        for kap in (sorted({max(Q(0),centre+Q(j,L)) for j in (-8,-4,0,4,8)})
                    if fourier is None else (Q(fourier[1]),)):
            assert kap>=0
            kapL=ball(kap*L)
            round_up=1+(-kapL).exp()
            w0=arb(1)/2+(1+kapL+round_up.log())/pi
            wneg=1+3/pi
            wpos=(4/pi+arb(1)/2)*round_up**ball(qt)
            poisson=4+3/pi*((1+ball(kap))*L+arb(34).log())
            weights=(1,w0,w0*poisson.sqrt(),wneg,
                     wpos*(1+2*(-arb(L)/2).exp())**ball(qt))
            value=tail
            for i,((coeff,g0),weight) in enumerate(zip(fixed,weights)):
                gap=g0+(kap if i==0 else -kap/4 if i==4 else 0)
                deg=2+int(bool(kap) and i in (1,2))+(half if i in (2,3) else 0)
                if gap<=0 or gap*L<deg:
                    break
                value+=coeff*weight*(-ball(gap*L)).exp()
            else:
                if best is None or value.mid()<best.mid():
                    best=value
                    cut=(int(qouter),str(kap))
    bound=arb.pos_inf() if best is None else best*L/2
    return (bound,cut) if details else bound

def positive_select(tau,L,a,b,grid,Tbase,Tpos,coarse=120,witness=None):
    """Drop-in positive_s5 plus a list of used B+ cells; Q level conventions match."""
    old=positive_s5(tau,L,a,b,grid,Tbase,Tpos)
    ell=tau*L
    U,V,W=weight_params(tau)
    cells=mesh(a,b,coarse)
    edges=[a]
    pos_main,rem_abs=[],[]
    rem_b=arb(0)
    picks=[]
    plans=[]
    if witness is not None:
        assert len(witness)==len(cells)-1
    for index,(t,t1) in enumerate(zip(cells,cells[1:])):
        plan=None if witness is None else witness[index]
        fine=mesh(t,t1,grid)
        edges.extend(fine[1:])
        heights=[ball(s5_weight(v,U,V)) for v in fine[:-1]]
        abs_heights=[h*lower(b,Tpos/tau-v,ell) for h,v in zip(heights,fine[1:])]
        # Same absolute odd-squarefree count as in positive_s5, per p-cell lower calibration.
        Ymin=Tpos-t1*tau
        period=22050
        density=Q(8*24*48,period)
        exp_end=(-ball(Ymin*L)).exp()
        ratio=((ball(S5_TAG)+exp_end)/2).min(ball(density*S5_TAG)+period//2*exp_end)
        coeff=ratio*ball(ell)/2*(-ball((Q(1,2)-Tpos)*L)).exp()
        amass=prime_integral(fine,heights,ell,True)[0]
        a_value=prime_integral(fine,abs_heights,ell,False)[0]-coeff*amass
        best=(a_value,'abs',Tpos,abs_heights,[h*coeff for h in heights],arb(0),None)
        if plan is not None:
            assert plan[0] in ('abs','B+')
            if plan[0]=='abs':
                assert Q(plan[1])==Tpos and plan[2] is None
        lo_mass=prime_integral(fine,heights,ell,False)[0]
        for T in ((Q(1,2)+Q(i,200) for i in range(-1,11)) if plan is None
                  else (Q(plan[1]),) if plan[0]=='B+' else ()):
            if T>tau or T<Tpos:
                continue
            sigma=T-t1*tau
            if not 2<=sigma/(b*tau)<=16:
                continue
            bound,cut=positive_b_bound(t*tau,t1*tau,sigma,L,
                                   fourier=None if plan is None else plan[2],details=True)
            R=ball(tau*s5_weight(t1,U,V))*bound
            if not R.is_finite():
                continue
            m=lower(b,sigma/tau,ell)
            value=m*lo_mass-R
            if plan is not None or value.mid()>best[0].mid():
                best=(value,'B+',T,[h*m for h in heights],[arb(0)]*len(heights),R,cut)
        _,kind,T,mh,rh,R,cut=best
        if plan is not None:
            assert kind==plan[0] and T==Q(plan[1])
        pos_main.extend(mh)
        rem_abs.extend(rh)
        rem_b+=R
        picks.append((str(t),str(t1),kind,str(T)))
        plans.append((kind,str(T),cut))
    old['positive'],old['abel_positive']=prime_integral(edges,pos_main,ell,False)
    abs_rem=prime_integral(edges,rem_abs,ell,True)[0]
    old.update(rem_positive=abs_rem+rem_b,rem_positive_B=rem_b,rem_positive_abs=abs_rem,
               marked_choices=picks,marked_plan=plans,lower_p_cells=len(pos_main))
    return old


def base_buchstab(tau,L,b,Tbase,cmin,grid,witness=None,details=False):
    half=Q(1,2)
    U,V,W=weight_params(tau); ell=tau*L
    assert cmin<=b and ball(b*ell)>arb(S5_END).log()
    top=lower(b,Tbase/tau,ell)
    cstart=cmin if witness is None else Q(witness['c'])
    assert cmin<=cstart<=b
    if cstart==b or not ball(cstart*ell)>arb(S5_END).log():
        assert witness is None or (cstart==b and not witness['levels'])
        out=ball(W)*top,arb(0),b
        return (*out,{'c':str(b),'levels':[]}) if details else out
    edges=mesh(cstart,b,grid)
    mains=[]; absolute=[]; bilinear=[]; plans=[]
    if witness is not None:
        assert len(witness['levels'])==len(edges)-1
    for i,(t,t1) in enumerate(zip(edges,edges[1:])):
        plan=None if witness is None else witness['levels'][i]
        T=half-Q(10,L)
        if plan is not None:
            assert plan[0] in ('abs','B+')
            if plan[0]=='abs':
                assert plan[2] is None
                T=Q(plan[1])
        masses=ball(t1/t).log()
        def kernel(T):
            assert 1<=(T/tau-t1)/t<=16 and T<=tau
            return _rosser(True,t,T/tau-t1,ell)
        def absfactor(T):
            assert (half-T)*L>=1
            sigma=T-t1*tau
            assert ball(sigma*L)>arb(100000).log()
            inward=(-ball(sigma*L)).exp()
            den=((ball(S5_TAG)+inward)/2).min(ball(Q(8*24*48,22050)*S5_TAG)+11025*inward)
            return den*ball(ell)/2*(-ball((half-T)*L)).exp()
        m=kernel(T)
        R=absfactor(T)
        best=((m+R)*masses,m,R,arb(0),('abs',str(T),None))
        for T in ((half+Q(k,200) for k in range(-1,9)) if plan is None
                  else (Q(plan[1]),) if plan[0]=='B+' else ()):
            if T>tau:
                continue
            m=kernel(T)
            if plan is None and m*masses>=best[0]:
                continue
            bound,cut=positive_b_bound(t*tau,t1*tau,T-t1*tau,L,
                                      fourier=None if plan is None else plan[2],details=True)
            R=ball(tau)*bound
            val=m*masses+R
            if (plan is not None or val.mid()<best[0].mid()) and R.is_finite():
                best=(val,m,arb(0),R,('B+',str(T),cut))
        _,m,Rabs,Rbil,choice=best
        if plan is not None:
            assert choice[0]==plan[0] and Q(choice[1])==Q(plan[1])
        plans.append(choice)
        mains.append(m)
        absolute.append(Rabs)
        bilinear.append(Rbil)
    # Search suffixes with any lower endpoint from this mesh; all choices are rigorous.
    best=(top,arb(0),b,[])
    for j,c in (enumerate(edges[:-1]) if witness is None else [(0,cstart)]):
        assert 2<=Tbase/(tau*c)<=16
        # Same base remainder for every root cap c.
        base=lower(c,Tbase/tau,ell)-prime_integral(edges[j:],mains[j:],ell,True)[0]
        rem=prime_integral(edges[j:],absolute[j:],ell,True)[0]+sum(bilinear[j:])
        if witness is not None or (base-rem).mid()>(best[0]-best[1]).mid():
            best=(base,rem,c,plans[j:])
    out=ball(W)*best[0],ball(W)*best[1],best[2]
    return (*out,{'c':str(best[2]),'levels':best[3]}) if details else out


def replay(data,L,stop,writer=None,verbose=True,pair_writer=None,positive_writer=None):
    tau,a,b,Tbase,Tpos,H=map(Q,data['exponents'])
    assert stop is None or stop>=L
    ell=tau*L
    U,V,W=weight_params(tau)
    def weight(u): return s5_weight(u,U,V)
    pg,fg,mg,mp,bg=data['grids']
    pos=positive_select(tau,L,a,b,mg,Tbase,Tpos,mp,witness=data['marked'])
    base,extra,root=base_buchstab(tau,L,b,Tbase,Q('.15'),bg,witness=data['root'])
    if positive_writer is not None:
        positive_rows(data,L,stop,positive_writer,pos["rem_base"])
    names=('joint','pairs','abs_error','pair_error')
    heights={k:[] for k in names}
    edges=[b]
    binary=defaultdict(lambda:arb(0))
    frequencies=defaultdict(lambda:arb(0))
    gaps=defaultdict(list)
    methods=Counter()
    t=b
    for i,(end,kind,level) in enumerate(data['rows']):
        t1,T=Q(end),Q(level)
        assert t<t1<=U and T>tau*t1
        amp=ball(tau*(W-weight(t)))
        osc,absolute=arb(0),arb(0)
        direction=''
        if kind.startswith('Rosser'):
            ratio=Q(kind[6:]) if len(kind)>6 else Q(1)
            assert 0<=ratio<=1
            j,pm,pe,osc=direct_rosser_cell(t,t1,ell,tau,T,H,a,pg,weight,W,stop,cap_ratio=ratio)
            sigma=T/tau-t1
            cap=min(sigma,max(a,min(t,(1-t1)/2)))
            if cap>a:
                cap=a+ratio*(cap-a)
            r=Q(0)
            total,k,gap,pieces,direction=direct_rosser_detail(t*tau,t1*tau,T-t1*tau,L,ctx.prec)
            assert osc.overlaps(amp*total)
            method='Rosser'
        else:
            family,*cut=kind.split('@')
            assert family in ('B','abs')
            r=(T/tau-t1)/2
            cap=min(t,r,(1-t1)/2)
            if cut:
                ratio=Q(cut[0]); assert len(cut)==1 and 0<=ratio<=1
                lo=min(cap,max(a,r/2))
                cap=lo+ratio*(cap-lo)
            assert 0<cap<=min(t,r) and 2*cap+t1<=1 and r<=2*cap
            g,d=gram(r,cap,ell)
            j=1/(g if stop is None else g+d/ball(tau*stop))
            pm,pe=pair_cell(t,t1,r,cap,ell,tau,H,a,pg,g,d,weight,W,stop)
            if family=='abs':
                gap=Q(1,2)-T
                absolute=direct_square(r,ell,g,d,gap,L)
                method,k,pieces='abs',None,[]
            else:
                method,total,k,gap,pieces=joint_method_detail(t*tau,t1*tau,r*tau,cap*tau,L)
                osc=amp*total
        if pair_writer is not None:
            cut=min(cap,sigma/3) if kind.startswith('Rosser') else cap
            if cut>a:
                pedges=mesh(a,cut,pg)
                qm=prime_integral([t,t1],[arb(1)],ell,True)[0]
                for u,v in zip(pedges,pedges[1:]):
                    unpaid=ball(weight(v))
                    if not kind.startswith('Rosser'):
                        lam=singleton(u,r,cap,ell,g,d)
                        unpaid=(unpaid-ball(W-weight(t1))*lam**2).max(0)
                    if unpaid.is_zero():
                        continue
                    m,e=pair_factor(t,t1,v,ell,tau,H,unpaid,stop)
                    p_mass=prime_integral([u,v],[arb(1)],ell,True)[0]
                    inner=(H/tau-t1-v)/2
                    pair_writer.writerow([L,stop or 'inf',i,str(u),str(v),str(t),str(t1),str(H),
                                          str(inner),str(min(t,inner)),unpaid.str(16),
                                          (m*p_mass*qm).str(16),(e*p_mass*qm).str(16)])
        assert osc.is_finite()
        methods[method]+=1
        gaps[method].append(gap)
        binary[method]+=osc
        for name,v in zip(('DC','diagonal','spacing_or_Poisson','zero','positive','small_d'),pieces):
            frequencies[name]+=amp*v
        sub=mesh(t,t1,fg)
        w=[ball(W-weight(u)) for u in sub[:-1]]
        entries=([v*j for v in w],[pm]*len(w),
                 [v*absolute*(-ball((t1-hi)*ell)).exp() for v,hi in zip(w,sub[1:])],[pe]*len(w))
        edges.extend(sub[1:])
        for nm,values in zip(names,entries):
            heights[nm].extend(values)
        if writer is not None:
            values=[prime_integral(sub,col,ell,True)[0] for col in entries]
            writer.writerow([L,stop if stop is not None else 'inf',i,str(t),str(t1),kind,method,str(T),
                             str(r),str(cap),str(k or 0),str(gap),direction,*[v.str(16) for v in values],osc.str(16)])
        t=t1
    assert t==U and edges[0]==b and edges[-1]==U
    costs={k:prime_integral(edges,hs,ell,True)[0] for k,hs in heights.items()}
    main=base+pos['positive']-costs['joint']-costs['pairs']-pos['square']
    multiplicative=pos['rem_base']+extra+pos['rem_positive']+costs['abs_error']+costs['pair_error']+sum(binary.values(),arb(0))
    margin=main-multiplicative
    if verbose:
        print('L',L,'to',stop or 'inf','tau,a,b,Tbase,Tpos,H',*data['exponents'],'rows',dict(methods),'root',root)
        for name,v in dict(base=base,positive=pos['positive'],bad_square=pos['square'],**costs,root_abs=pos['rem_base'],
                       root_extra=extra,positive_abs=pos['rem_positive_abs'],positive_B=pos['rem_positive_B'],
                       **{'osc_'+k:v for k,v in binary.items()}).items():
            print(' ',name,v.str(17))
        print('oscillation terms excluding the positive families', {k:v.str(10) for k,v in frequencies.items()})
        print('min power gap for each q method',{k:str(min(v)) for k,v in gaps.items()})
        print('net main',main.str(19),'total remainder',multiplicative.str(19),'margin',margin.str(21),flush=True)
    return margin

ROW_HEADER=['L','Lstop','block','t','t1','sieve','method','T','r_or_zero','sieve_cap','kappa','min_gap','direction',
            'local_joint_main','local_pair_main','local_abs_error','local_pair_error','osc_error']

PAIR_HEADER=["L","Lstop","block","p_lo","p_hi","q_lo","q_hi","H","radius","cap","amplitude","local_main","local_error"]

def positive_rows(data,L,stop,writer,root_abs):
    """Local main and error bounds, before combining neighboring Abel endpoints."""
    tau,a,b,base,mark,_=map(Q,data['exponents'])
    _,_,fine,coarse,root_grid=data['grids']
    U,V,W=weight_params(tau)
    ell=tau*L
    c0=Q(data['root']['c'])
    writer.writerow([L,stop or 'inf','base',1,'','','abs',str(base),str(c0),
                     (ball(W)*lower(c0,base/tau,ell)).str(18),root_abs.str(18)])
    for family,edges,plans,sign in (
        ('root prime',mesh(c0,b,root_grid) if c0<b else [b],data['root']['levels'],-1),
        ('marked prime',mesh(a,b,coarse),data['marked'],1)):
        assert len(edges)==len(plans)+1
        for t,t1,plan in zip(edges,edges[1:],plans):
            kind=plan[0]
            T=Q(plan[1])
            sigma=T-tau*t1
            if family=='root prime':
                steps=[t,t1]; weights=[ball(W)]
                main_heights=[ball(W)*_rosser(True,t,sigma/tau,ell)]
                cap=t
                amplitude=ball(W)
            else:
                steps=mesh(t,t1,fine)
                weights=[ball(s5_weight(u,U,V)) for u in steps[:-1]]
                cap=b
                main_heights=[w*lower(b,T/tau-(t1 if kind=='B+' else hi),ell)
                              for w,hi in zip(weights,steps[1:])]
                amplitude=ball(s5_weight(t1,U,V))
            main=prime_integral(steps,main_heights,ell,sign<0)[0]
            if kind=='abs':
                endpoint=(-ball(sigma*L)).exp()
                ratio=((ball(S5_TAG)+endpoint)/2).min(ball(Q(8*24*48,22050)*S5_TAG)+11025*endpoint)
                charge=ratio*ball(ell)/2*(-ball((Q(1,2)-T)*L)).exp()*prime_integral(steps,weights,ell,True)[0]
            else:
                assert kind=='B+'
                charge=ball(tau)*amplitude*positive_b_bound(t*tau,t1*tau,sigma,L,fourier=plan[2])
            writer.writerow([L,stop or 'inf',family,sign,str(t),str(t1),kind,str(T),str(cap),main.str(18),charge.str(18)])


def verify_gram_constants():
    limit = 1_000_000
    cut = 20_000
    phi = list(range(limit + 1))
    squarefree = bytearray([1]) * (limit + 1)
    moment = arb(1)
    constant = arb.const_euler()
    for p in range(2, limit + 1):
        if phi[p] != p:
            continue
        for n in range(p, limit + 1, p):
            phi[n] -= phi[n] // p
        if p <= isqrt(limit):
            squarefree[p*p::p*p] = bytes(limit // (p*p))
        if p <= cut:
            t = arb(p).root(3)
            moment *= 1 + (t + t*t) / (p*(p-1))
            constant += arb(p).log() / (p*(p-1))
    # Bound the uncomputed log Euler product and positive constant tail.
    c = arb(cut)
    moment *= (6 * c / (c-1) / c.root(3)).exp()
    error_constant = 3 / arb(1).exp() * moment
    const_hi = constant + (c.log() + 1) / (c-1)
    assert constant > arb(1332)/1000 and const_hi < arb(1334)/1000
    assert error_constant < 12
    # For T>=limit the uniform error is <=12/100.
    assert 1334 + 120 < 1480
    # For 1<=T<=limit bound G(T) by sums through the right integer,
    # log T by log(left integer), using [left,right+1) blocks.
    scale = 1 << 60
    acc = 0
    left = 1
    max_excess = arb(0)
    while left <= limit:
        right = min(limit, left + left // 1000)
        for n in range(left, right+1):
            if squarefree[n]:
                acc += (scale + phi[n] - 1) // phi[n]
        excess = arb(acc) / scale - arb(left).log()
        max_excess = max_excess.max(excess)
        left = right+1
    assert max_excess < arb(148)/100
    print("strict interval for C0 with explicit prime tail")
    print(constant, const_hi)
    print("strict upper coefficient of T^(-1/3)", error_constant)
    print("strict upper of sup(G(T)-log(T)) for 1<=T<=10^6", max_excess)


@lru_cache(maxsize=8)
def constants(precision):
    """Return a global constant and two coefficients for a sharper finite-prime bound."""
    primes = [n for n in range(2,98)
              if all(n % j for j in range(2,math.isqrt(n)+1))]
    prod = lambda pp: math.prod(1+Q(2,p*(p-1)) for p in pp)
    large = [p for p in primes if p>7]
    tail = ball(Q(2,97)).exp()  # sum_{n>=98} 2/(n(n-1))
    global_C = ball(prod(primes))*tail
    small = [2,3,5,7]
    avg = math.prod(1+Q(1,p*p) for p in small)
    # Exact maximum positive excess of the small-prime periodic weight.
    unit = math.prod(p-1 for p in small)
    period = math.prod(small)**2
    cum = excess = 0
    for j in range(1,period+1):
        w = unit
        for p in small:
            if j%(p*p)==0:
                w=0
                break
            if j%p==0:
                w=w//(p-1)*(p+1)
        cum += w
        excess = max(excess,cum*avg.denominator-j*unit*avg.numerator)
    assert Q(cum,unit*period)==avg
    B = Q(excess,unit*avg.denominator)
    K = arb(1)
    for p in large:
        K *= 1+2/((p-1)*arb(p).sqrt())
    # n>=98 has n/(n-1)<=98/97, with sum_{n>=98}n^-3/2 <= 2/sqrt(97).
    K *= (4*ball(Q(98,97))/arb(97).sqrt()).exp()
    return global_C,ball(avg*prod(large))*tail,ball(B)*K


PAYLOAD = (
    'c-q}vNv|Zgk^V35Iu9t4!C;U&>g>~88-0+ihG2{=8Qq!%5d7bV%&f}%f*HYl0t_GgAgHR7TQD}p#;o7p{uJK6%cZ`*{rKhEU'
    'w``L+uL`aet-M&e}Dh=moLBkHvaV%gFI3QZ|`sI5x38jA2D(Nl5>2tl=L^2?c3+~x1YZL^~W&<ad=NTg!fp+|I+@Ycli42uf'
    'M&0_xsyl-oATFecX85r}+8H|9ts*4E*%={eSd-bKDpH6gmv8Qi{E6&3(rH_xAboyU{PU7G;1=rPfu))`)65=5wd3y$93%bhU'
    'RY^a1#!|JT~>gei0H&>p$ORX1uWr_>%oQdZze<rdlpz~hv1i?`tAT54(=@z?X^M3wHz5gSS7b6vk%;#lwL(YY;4XU;@{m-D4'
    'mINg(@b!wClO$5e3yQGYcon|DxUlvY_ZX9w+Bo_WuzZ4>INj5=L&kky)zU)1S{R@>=<bKZFS~-dAuH0p*Ql$I&TFW^%x(Bh#'
    '9ks&kBOrE6cZRq_B(+>SGA%*TAa*(KYkvg9(s`RdKp6@pc2;C5iC6P+?qvA@Rk~2M3^KLomph+*fG)Y_+PW0nA+d{JE<<hJQ'
    '@Z5J^Z|LHn)}A(mM)3<5zy&p=)=x=<5=2RJ2B_#5asL_L!Uf|BP=*y<gV!CZoWFuyvw{dQQ#Vd?g8s!-1+Jbur71lIJVpQQq'
    'EMx(u2^8nxp}oMTE0gYoYUSy9cc^dWs(qjDCPn?riszjM4A&Ki=Q|_QTiz`tsvu2mJ8oZ)j!w^4~xIJf?CU?<+jg6ONMm5zr'
    'n<%9XPsXzYH54$a<m*s5Dc(4mICK3&Ol?f>XHlNV=B>AN1Iu5c*>poAjF`R__3H<8Yt<|dVx^+Rcc%O)Bp8M@5S^k<*G1Pv4'
    'Cil~m5d;rvYiH&t&xXM!NLsFn&Qg*rztMGq!<F8||pUZu~fByRI+n2A$$T3mu1eH>;F_o@c$3ne1aW_%j*4THr7~G|)6>Q`o'
    'hvC`Ul||Q8YV5Y_ePW&`j$QdBem2vi=#d?buT?v)rg=Lp&Sm+LRAVWd5x#9!=FJXE<`~(fV?rZu+u0h22{o;HHpXrn?A!T%0'
    'LuXEgVOUc2Y@n`1|w8c<>yM5mTvhcE>_D>rtMq^HnnM~W1%=W|B2+W^<*_fVT3K7+wAl+9(St)!GgtW!>z=KV5$A9Cf<pEZK'
    '%<PYnb1#%<;TL1nhj?xwILNV|DgDj^$*-TE*K&79<G(MK(}PlO0LeqC>(?59?_okGGn@A~>e7%UVsb7V>cOxSj}E>#6YfAxL'
    '&?>5Ax}$<UckkuAvb@O%tKbb;RKDpGBqkn4c8R0Exy4XZGU)i@_N9HK}A!DUxGGcHm)H-;GRino}ocA_Dl+kMb6wVe7lo}k3'
    'kK!8zBfnvnS_`qWHIQl2p((t#A{;1pg*kc9I>IA6KIyt_cgF4QzS5T&MA|?_Yo5~=xsVF2IcrS8dj89lnSGIi0{)roEN?rjP'
    '#EppJSvh#NXf{6^NNG2OwoCcRQED3rIbF3V^@c6ou5gywY&xSqd;J?ZYwUbw!PS(4BjAqV@PGtjQ(;u4YLL=$swp=ljS^eb@'
    'W?GuYdUD5hDcB?bZQ4ZLYxspoq-l2JQ+yod2H&c4p<P6jG$2fO+^&m4q?e!*?~zCq9V`PKuXo04MT6jW|U<V)G?QoeStEs#x'
    '!qC3hb>ENh$mS3LkZ`(jtffXeemkr~&GjM?E#n=4>}88wZ<GP&|N5IchZk2PD`y_&lfRjM)6cYK<A85(hR$oq4F~oRk_ko(q'
    '~e*j>!-L*c>ch~|4HC6;GPimb#kf_hg*4z#rMJOH3b@jaeRBkGL=L4A=G@2jTJoZXDbkqw!k{zu0slP3Jx!i=XFxKdd>$Wl_'
    'K4xZ0BYb@xayEtRmfh{F{2q1J#5%lF;%6YDz4|8rFP@=TIf{LRzC`RSnpxH9~Q#7Vg$0WrC*pyk@`O4G=ZKlVFH)doLoRuP@'
    'AS7;JwJ1XXT107jwGbLzFrqWtsZ8K`Rz4;gh>4UKqUor7Ol)Cg$DYsg<Y1mHq8!X;aAn`Tk~Li9VNDcMbo%GXWdpIP+G#@@1'
    'no|2NLigr*wl4wF&jwv#HdgbQW$OdBA&mTIC@SXPhJg<is+GG!{#;Y0gEu74TUjy6DA`e?n)OMNgFp9D!FthGEa`?ab^tfgv'
    'oFh4B&*xe2-JCYil1i>C3pM3920RDSiPvlk$&p)qvI0Zjc%3BoOF{7j$McAo3MsyRGwb!16R0=qNPB*>GfP*T_`X#xsDuvqT'
    'cm`bXg5jJ82D38G}iXktY8Yx2io9#642bRR_K;Gs63kpZ6*pO#9yARA8%rkPU83+~*f$%rm>i5EJ7>?XM|7{rf?L1XavbDX('
    'L#R=l;jC}^{xjpLxIuVW|=Gr!re!F70w((QYj8P@Jqllur+Au~uDC?6=t<~6FEykCkw#JD+uDmpX1ts~oJkCC2J@K(34+qBM'
    '{Ik}Q1t!^raYTo`y%kyDB$AIy@%f~(N4a!_C5+u=pHE8lvBKhVW%c=lGO5)P4Rh!;!4OJp%g=z%wWU;z5p3J+v*e6x(H|$ID'
    '5s#L=t4<Z+})MN?t1BIuv(+U9YtB|6K-`Jz=u{RaseI50dIp6e8i-jW4Zoy?kch+TIav(ET8}JK9yX(&Xf1;sM)^IQG_+VB>'
    'a-wI8$T5lB?eLpH_0kCCSz`#IP*2iCwCOb<n|DcI3WhYR7!;be-wS@W1Y+V<Fl+%RBhGfj-p5-Gq^9;W|Vwt!jq)nL)#Y%pt'
    'GAi*2hgGr-d++<r()9dTa+KAkVGO(YIuhHqx%LRI8`#@>^L{J%Ob`i0gq-Oor|YwuS^UUxNL9^BCG=VR$zH*4qyjbp;DrE92'
    'b6lM~U51^28-9k~f0G1NC%17v&T24VeLg!fOLFUDLISiZq10aTOvd~9BjI|JbfGkOB8+5+IV@j!vdK^PoG>F{2x%eSz2~x8-'
    'gn<f!l2cce1|LGDN;h!>libbK`vqb#r38ENsCl5f*;1`CqRAHO)NCDfrQOZOlBKdEAFyZ|1(ssc0T#^^c9ZzffKx$^F0ql8>'
    'M+qRg>A166ly%V#4DQ_rF8j0U2AQ%AZDKuLpeCuQMn>@i;~aasDjy$a+N#TqRO3Vcjob{m$nK;UKLh#BDNPg9m2G3TgIDNGP'
    'RQ`A158u)O0fC$?;X0RCG_3Z`w`RX`qV9bpVoE+S2hnFRHQ-ecQ#UZRrQ+G!#=FJg+(>U8ZsyovrD6jb2$yyP}D75yZSOHn$'
    '6|RNn0ov)9(Hn8Nsza?|I$<qK0&TyDhcq7|<jMU-}oZ-k$d85SIjpCMWc5e9ldL>Qi9N(i1a!5S)x8U&WWmccX8EDQ*^cNKV'
    'LTm^?jy?bQGM>Zcv@)i+qE0H}E4^A|x5=9Nc@J~}zIpZ^``a^~3A9n3ai3%$au8Ru85RH3?wE_|Jp9-PQwPAZu9fHizcV;1$'
    'L`|=1bRKqogqj-CRI!GY1IoB%m7qF{M=(F9dTS+SW@S<OFe?q>GOHFGpx_asCIiY!AljUO^cZJmwOi84@=Pma9d(2u7=lem<'
    '1?U4m{XuB7YQ6pD!GXgteO}xhzf6<a-fS;?Tlh@z}ASMp>jD}&e9UypS}JO6_|!g9Jtt}?TGX^`yWcg!J1dukw7}sb0W2h%0'
    '`M>1%u(l-Y9M!cPlMMsH^O<iY*$F?NST|&QxPEG5{7;B&0u9%4UUtq;;Yr*;v$|MLua3fS`BQEC3Y}5d`y4D=Fjdp%x(_?V&'
    '&8&Yh|PRiMCn<0_%2D6dlV%-*PcC?j2Vt@j;uy;aJ8D5YPN?!=ZcGw%PW3MVD_$MZn}JXQ4(=49Fndt)%2j#luH^=#&{i+IP'
    '<(9Yg6#P)7P*)B;RyLKT$X-bO%$wXX3h_uC_a!uAQCAzz;?AeXkGXya=jnCV8kgK#jIo2Twx))(CyJzJFgp2lh+9sG0R(f-p'
    'QKmMpt!g>78!;z^rCmWIWzmSA6t;54QyIZDHyq(3<u^mNo!%#Dc$F0{d>szC-AdPuVPbeICD8uW78bpvl=lQGb5z$1Cbw=21'
    '@MvDnY~y@c1MZxx|k?$vpcEs(KI=+D%+ed9-+?Q%hi8A(#@1FP9bthm8&0%r&qpu(8^BK9;GVx<tw&yg|hF+60bezD4N7iN}'
    'iSi@fBrB-@(9b@0H}*@YeKD#@ig{(3bghbLcpB+a+WG<zX_fhlNSA<F0(cc41lVO0^4DDkrRf8kmyrI#Iq~4TxuH^ggT6NJq'
    'rRXlyTrGY2+*U~IftvPFL+CaI@Uv|3MA>+xcXZL!5Bt0kMiq)rg4ru4LNjiwwHh#40a-Su)<AtywCk2x%mqjR&<xCL(bd1zS'
    'lC9-m*@ljvVY%hzt-Cp@n2DQ=aN!smV{8r+2Nc`~}YTg2`m;9+tRdjc#ZXxVdsJTSpU2m_l9*NSHVZE8^d77>!>gN;PPn4cU'
    '|9YypWmVU`IBmt|%Op`A6+!C+Q3<8CdywK516U@8;+{fX-I*>dvYw^)q1QrgkC16Si`3zMuA=(g6$@=WNlE2t@w;7e>-wp#a'
    '1yti==vUcj(32BDr-PGAGdIWS_<t+A9oIt8^o5#On0E9O6?AmvSqIpd9|E}Pr3vp#C8WtNB<q$%E)Fea+ztUn>(frO|DFfx3'
    '{|j4Hj;p4|R3eu1L|d#M0KYl+@VbTIiB^#3*uDUN)C_RW1q?ex?!qK23%cj^v}8@Ko7KNzXOi*8mXHWBJ+{338c2m!j-MaGJ'
    '-9ftK|ZG;-fdojc5nlDyXe(9_fK^P0O(cQ|B3=vG7-x7nh~_4?$%7XwVzJ4U+7s2UGm>u^Czu&w(-^GJ0a>A`MV&bZev>e8@'
    'YQr)$b3%KZ~bi+3|u3KsINagokQ-vx{vk%pArM97dz6(RpcaGcb8@t5%RKQeUudTtla3rwCNstliD8ZUY8V<mvA6Aa1Mzsfh'
    '|G`<Js(q_?cszG8-x(}M&^eRBlS+#t8Q`K>JSm}pY92AX3qB3Eu40vR?m}hqk*d>W>Ud?3tZ5WgzRirQvWxPOV71V}3V~-3T'
    'wn(%sc>%u$S|bJyiBMz3~>Np)=Sc(m<#~d%}HO(K?V>^2AuLRUBEsDV6<k_LEm5QjsWdRhqg}y9pR*+_N${%C;l;dRn&&Fsz'
    '-=M0#I<j7&dGt3Dg}E+^)Jk0u<H(LbwHgMg}7&FclLN+%kp(A;PS}bx3;L?}*r*;)Gj96k#Bhn?2x6H|hn7l2=hW444QSVo{'
    'n337Sz;VFM-(PtK@H&d%#DMU*PkSG2O(5R2B(z^#}8!~-j;Q%N;tU}SZr3U>|-RTKkaL=#gAn9K#v#1N-GnV_XAnNY@nI-FE'
    '-kNpOSsE;RANThV7il0vB6NWFd@mMF>@PHssn?-d#;em!?sS={o`6N!t43)J$pfFQ<D!Vfu+Q_sNnj$#bdkr(>aQPV|9H$ot'
    'n5K2U+L&jH@WZ~x9b9W<i^-Y$*j{2_Y@G1~IS=LNWK_4e4cImtJ<LsPuK_r@8DrXbJu~Xt`Czn$ncIUXd-#$vOV3ltzGJ!FX'
    'TJ=WRYFc_pBOL0PfaJgg@a9ip-9)2QFpUk_6=vBm5&pB2|Bn5vr(NfuYI0-+~$ShjN2|H&tS7EE1D8@5#DQ*qA?i3&KIW%)-'
    'DkNdnN1KOPmwnN#ond^^H*I>;s{hKoOC8L3zG-P-vA{cR=9)-|jT0u(*L*XmZ}BE2eby-<mGVFt(4Z&hdH$7EZyeJyuns#8<'
    'ZyWi&N&Z3TWawm+BOPDwWPevzxAuFi$4r>^v&<*Y~axhKN=_h_$G7Z-<Jskbuw<XXGWem4}SJUtM5+DLL;mQ(@9v@BGBQoD@'
    'Bde0>78fA!3La5WM>aAmkakA%IN}^YyWPe4=zOK=j4hzL-l&5Aensk<IT8~!iiN9XkHM=>i`NMRoYiiPndA&wW2zPcq{TC*<'
    'hDq1dmqg`}h5uREEsV{|cz^Y{cDahIcIFP_<;)$LRh(C-gzeh@dakk^0&O`{*H7Ek)0>$>-d?=0hAML1Udy)(hEuJhxI`A=&'
    'aVIC_Bx;?OdJMl-N01ZmJeFPR3wcEedFa!mB-6m*E98AAsx$keT4US6s=~;ThyEz3A^)@uDs$c?NS@btTmouD8r_YoEBIrDR'
    '%_iU@2#jdoGWy@-3H_@$T$9j29Mqkq(3Z1ouyc>bSyWOoZJ!mlp{pm+RTO!p`w-w$2E(6ZwiQ>@;3rzP&1H4Hp+K@gA;FLvD'
    '9)jf8JMUt6idUYF9O1-hN7Y?s-tyskS{8R_~vY)Kf2sWrB`;7Ez_o{m&fX?OVQzEs{`l)CCfl*VsQT(y;ktMg#I#e7XIZ^hG'
    '9*uN^MenTPftG{=FuPXq#a=*^;OB=bxp-B8bIUM@k$%v14F>LC{$=bGYVYaQ3Sh8hGXE;!n+wh}Sa}>$XMO?8P7t)vNpwm6S'
    'NcwS7EwgI0$eZby*PI-i?g&jOw==Xj+tTPi&6YGcUu`n)(b1mLQus1ZGm5CPOe$7z-UFlNrHrzd7@BHBod7y!dQOKPlR3&`C'
    '2s*SBe#&T!Hs1%c8NI~A}42~a0<~zb<@SmU|{HQ3ftI83{2ao;%7IFfr*<F7wjf6&a4e^Sn+Zgn6trfLD4iusvUt$ox>n2hk'
    '-d873(NY4g-@mDz>7sHc8+ORS<@TSdY%yP=m1bNdb)gsI(2UdbKb_CG*30b@6ua<6D;xKx<U53^XB9`56ULb4I}JF4*#vQxU'
    'urSPfiPz2j&nLLec9xelZ~CNxxGym(BcG8DjeDi5J^ZB}Zod08ZtHb7}=c2Y>?0LZ%=14`!%=PS8ak$VhYH9Ixhnxl!}6^km'
    '`99>-(o&2s2lFx-6ZcTvmig5CZ1%j7%zQn(ElGX}<Pe)2DZW!7Qfa4E4#8nuYR$=H%{9B92H2}`E41i-G+6sV^dW&bBH-%CE'
    'E6z^6ba_Xi(oI$byy)cq9QBWI1KbQ^qmsMCs87JG2((gnI>P*lK<k&U&q36KTo@kSZ%=52W5$3ngME2d#A()9=AtN*FbDTqi'
    '4lK2rNfB6$};*I@#h2PkoS3SP}VWuIrysId~l7vMtJRibz{0`{L~y7=dFhM&6{(~7cZ4y#Pbz~)bY%Jb;xq#kInDd1D3njFc'
    '_L%nq)B4sLJ@`p~`)-BT{Mpe$;aX{p(Tx-Vf2id;Wyb-sy$qy?QYi&z}nU8T+P<N>9Jce7^ngj@hz%QkTcu@6W)>>9ulxL^d'
    'A3oTbZiQ5!g(i`wt;m{2m{u{hB5!^52Z<@;QoZ<_M5CvUS)t#s*6PXCvCV_=7@=i^0oCY%J9s?Mk5vYFXEk&On5HavNO&up!'
    '{`$-pg#DOO_XMQ3Zpy#i(T)+w5j$f|Tbp&}M$fm*5<+?!R(Rj0X%@x|i8Q@X*^*b^KyH^KPTlU;Nw};0sHklo9B8RWpqjQYz'
    'o*yQmlSk;{Dk6ushmth+%+8)Y&6PYlSDOsk;qBKid|aQ$1z*@Rd4w*WKsTGaqu9c*c@!?o*dshji!IaHV{VVo+gk`6Ey*?$n'
    '}ilmqO-%@<eXjGPg7)DjadtCKN;c4r%48Ocw0O&zkU+H;yrU=_UJ60NVCJ<$vjd=v8=;Lp5`tdnX@C&FK_xHpRVdI;`6FKp!'
    'w&IDb(z6cXm$b?d<~Du_bJ#cl6l62HQHiI<|*{CGo8iQ;$`T)Xfv=;_!EJ&gj=K0$6NsZlSuCi6hg+Q{K%{-mWc{O{KJ5>9>'
    '*O+G1q0clK;v*Bm2HcQ;>=75kL2krX^aC*K?s&sx&b`*L{)Hu&l^2mkc34||Vn><MTP6CTrt7t<{te!1<IU;Og!68`qX*Pp('
    '0*Ezqxef#p$-<}@&r(EiLF73Vh)}O{_mb8EGpIM&I`)6*vfA60h_wVDA3%|$ly?>Upe;=QXy93|9kI&(izEcO|{{cpfWgq'
)


def run_certificate():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dump',action='store_true')
    parser.add_argument('--rows',metavar='CSV')
    parser.add_argument('--positive-rows',metavar='CSV')
    parser.add_argument('--pairs',metavar='CSV.GZ')
    parser.add_argument('--adjacent',action='store_true')
    parser.add_argument('--target130',action='store_true')
    args=parser.parse_args()
    data=json.loads(zlib.decompress(base64.b85decode(PAYLOAD)))
    if args.dump:
        print(json.dumps(data,indent=2))
        return
    verify_gram_constants()
    c0,c1,c2=constants(ctx.prec)
    assert c0<arb('3.335677') and c1<arb('1.599904') and c2<arb('38.15809')
    print('R3 absolute norm constants',c0.str(14),c1.str(14),c2.str(14))
    L0=data['L0']
    samples=data['segments']
    out=pout=zout=None
    try:
        writer=pw=zw=None
        if args.positive_rows:
            zout=open(args.positive_rows,"w",encoding="utf8",newline="")
            zw=csv.writer(zout)
            zw.writerow(["L","Lstop","family","main_sign","t","t1","method","T","cap","local_main","local_error"])
        if args.pairs:
            import gzip
            pout=gzip.open(args.pairs,"wt",encoding="utf8",newline="")
            pw=csv.writer(pout)
            pw.writerow(PAIR_HEADER)
        if args.rows:
            out=open(args.rows,'w',encoding='utf8',newline='')
            writer=csv.writer(out)
            writer.writerow(ROW_HEADER)
        if args.target130:
            margin=replay(data['designs'][data['target']],130,131,writer,pair_writer=pw,positive_writer=zw)
            assert margin<0
            print('TARGET-130 DIAGNOSTIC VERIFIED')
            return
        bad=replay(data['designs'][samples[0][2]],L0-1,L0,writer,pair_writer=pw,positive_writer=zw)
        assert bad<0
        print('ADJACENT NEGATIVE',L0-1,bad.str(22),flush=True)
        point=replay(data['designs'][samples[0][2]],L0-1,L0-1,verbose=False)
        assert point<0
        print('SINGLETON NEGATIVE',L0-1,point.str(22),flush=True)
        if args.adjacent:
            return
        next_left=L0
        margins=[]
        for left,right,design in samples:
            assert left==next_left and (right is None or right>left)
            margin=replay(data['designs'][design],left,right,writer,pair_writer=pw,positive_writer=zw)
            assert margin>0,(left,right,margin)
            next_left=right
            margins.append(margin)
        assert next_left is None and margins
        certified=margins[0]
        for m in margins[1:]:
            certified=certified.min(m)
        print('VERIFIED full ray L >=',L0,'margin in h/log(D) units',certified.str(23))
    finally:
        if zout is not None:
            zout.close()
        if pout is not None:
            pout.close()
        if out is not None:
            out.close()

if __name__=='__main__':
    run_certificate()

