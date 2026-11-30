"""S5 finite sieve kernels and the two positive Greaves terms, in h/log(D) units.

Uses R1's positive-measure recursion, P2's tag record and S1's
finite Selberg Gram/singleton bounds. All sieve exponents except Tbase,Tpos
in positive_s5 are expressed to base D. No auxiliary files are required.
"""
from fractions import Fraction as Q
from functools import lru_cache
import math
from flint import arb, ctx, fmpq

S5_END = 463181
S5_GRID = 2048
S5_SCALE = 1 << 180
S5_DEPTH = 64
S5_NUM, S5_DEN = 100027, 100000
S5_TAG = Q(10331,100000)
DEGREE_SLACK = Q(1,10**24)
GC = Q(148,100)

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


def selberg(cap, sigma, L0):
    """Upper sieve with R=Y^(sigma/2), including the finite restricted-G correction."""
    cap, sigma, L0 = map(Q, (cap, sigma, L0))
    assert min(cap, sigma, L0) > 0
    r = sigma / 2
    den = ball(min(r, cap))
    if r > cap and cap * L0 >= 7:
        loss = ball(mertens_pair(cap * L0))
        extra = (ball(2 * r - cap) - ball(r + 1 / L0) * ball(r / cap).log()
                 - loss * ball(r - cap + 1 / L0))
        den = den.max(extra)
    assert den > 0
    return 1 / den


def upper_choice(cap, sigma, L0):
    """Return (method, bound); a chosen sieve is fixed on its whole parameter block."""
    cap, sigma, L0 = map(Q, (cap, sigma, L0))
    square = selberg(cap, sigma, L0)
    if sigma >= cap and ball(cap * L0) > arb(S5_END).log():
        line = _rosser(True, cap, sigma, L0)
        if line < square:
            return "Rosser", line
    return "Selberg", square


def upper(cap, sigma, L0):
    return upper_choice(cap, sigma, L0)[1]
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
        from finite_s5 import gram_surplus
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


def decimal_bound(value, up=False):
    scale = 10**9
    rounded = (value*scale).upper().ceil() if up else (value*scale).lower().floor()
    n = int(rounded.unique_fmpz())
    return ('-' if n < 0 else '') + f'{abs(n)//scale}.{abs(n)%scale:09d}'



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

