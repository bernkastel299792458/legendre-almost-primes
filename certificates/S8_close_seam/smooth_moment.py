"""Uniform bound on G^2 sum_m m |beta_m| / R^4 for a Selberg square."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, lcm, prod
from flint import arb, ctx, fmpq

PRIMES = (2, 3, 5, 7)
MASKS = range(16)


def ball(q):
    v = Q(q)
    return arb(fmpq(v.numerator, v.denominator))


def mask_product(mask, fn):
    return prod(fn(p) for i, p in enumerate(PRIMES) if mask & (1 << i))


def correction(p):
    return Q(1 + p*p*(p-2), (p*p+1)**2)


@lru_cache(maxsize=2)
def analytic(prec):
    # Partial summation on integers coprime to 210, including both jump limits.
    density = Q(48,210)
    count = 0
    deviations = [Q(0)]
    for k in range(1, 211):
        deviations.append(count - density*k)
        count += int(gcd(k,210)==1)
        deviations.append(count - density*k)
    oscillation = max(deviations)-min(deviations)
    cutoff = 10080
    flag = bytearray([1])*(cutoff+1)
    h1, ha = arb(1), arb(1)
    for p in range(2, cutoff+1):
        if flag[p]:
            flag[p*p::p] = bytes(len(flag[p*p::p]))
            if p <= 7:
                continue
            cp = ball(Q(p+1,p*(p-1)))
            h1 *= 1+cp/p
            ha *= 1+cp/arb(p).root(4)
    # For n>cutoff, c_n <= (1+2/cutoff)/n. Sum over all integers.
    inflation = 1+arb(2)/cutoff
    h1 *= (inflation/cutoff).exp()
    ha *= (4*inflation/arb(cutoff).root(4)).exp()
    rows = []
    for s in MASKS:
        m = mask_product(s, lambda p:p)
        a = ball(mask_product(s, lambda p:Q(p*p+1,p*p*(p-1))))
        rows.append((a*ball(density)*h1/2,
                     a*ball(oscillation)*ha*arb(m)**ball(Q(3,4))))
    coefficients = [arb(0) for _ in range(3)]
    for s,t in product(MASKS,repeat=2):
        a,b = rows[s]
        c,d = rows[t]
        v = ball(mask_product(s&t,correction))
        coefficients[0] += a*c*v
        coefficients[1] += (a*d+b*c)*v
        coefficients[2] += b*d*v
    return coefficients


def analytic_upper(logr):
    a,b,c = analytic(ctx.prec)
    y = (-logr*3/4).exp()
    return a+y*(b+y*c)


@lru_cache(maxsize=1)
def finite():
    limit, scale = 1 << 17, 1 << 24
    weights = [1]*(limit+1)
    denominators = [1]*(limit+1)
    free = bytearray([1])*(limit+1)
    masks = bytearray(limit+1)
    for p in range(2,limit+1):
        if weights[p]!=1:
            continue
        for k in range(p,limit+1,p):
            weights[k] *= p*p+1
            denominators[k] *= p-1
            if p in PRIMES:
                masks[k] |= 1 << PRIMES.index(p)
        free[p*p::p*p] = bytes(len(free[p*p::p*p]))
    ratios = [mask_product(s,correction) for s in MASKS]
    den = lcm(*(Q(z).denominator for z in ratios))
    kernel = [[int(den*ratios[s&t]) for t in MASKS] for s in MASKS]
    linear = [0]*16
    total = 0
    maxima = [(0,1)]*limit.bit_length()
    for k in range(1,limit+1):
        if free[k]:
            w = (weights[k]*scale+denominators[k]-1)//denominators[k]
            s = masks[k]
            col = kernel[s]
            total += w*(2*linear[s]+w*col[s])
            linear = [v+w*c for v,c in zip(linear,col)]
        row = k.bit_length()-1
        a,b = maxima[row]
        if total*b>a*k**4:
            maxima[row] = (total,k**4)
    return [(1<<i,ball(Q(a,b*scale**2*den))) for i,(a,b) in enumerate(maxima)]


@lru_cache(maxsize=2)
def table(prec):
    rows = finite()
    hi = analytic_upper(arb(rows[-1][0]).log())
    out = []
    for k,b in reversed(rows):
        hi = hi.max(b)
        out.append((k,hi))
    return out


def moment_cap(logr):
    hi = analytic_upper(logr)
    if logr < 13:
        r = logr.exp()
        for k,b in table(ctx.prec):
            if r>=k:
                return b.min(hi)
    return hi


if __name__=='__main__':
    ctx.prec=144
    print("analytic coefficients", *analytic(ctx.prec))
    for i in (2,4,6,8,10,12,15,20,25,30):
        print(i,moment_cap(arb(i)))
