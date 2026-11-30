"""Certified upper bound for G^2/R^2 times the l1 norm of signed LCM coefficients.

Works for every Selberg divisor family cut off at R and closed under divisors.
The returned ball bounds all radii R >= exp(log_radius), not just that point.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod
from math import lcm

from flint import arb, ctx, fmpq, fmpz


PRIMES = (2, 3, 5, 7)
MODULUS = prod(PRIMES) ** 2
MASKS = range(1 << len(PRIMES))


def ball(x):
    x = Fraction(x)
    return arb(fmpq(x.numerator, x.denominator))


@lru_cache(maxsize=1)
def periodic_classes():
    """For each local type return its exact weight, density and prefix discrepancy."""
    types = []
    for mask in MASKS:
        weight = Fraction(1)
        count = 1
        for i, p in enumerate(PRIMES):
            if mask & (1 << i):
                weight *= Fraction(p + 1, p - 1)
                count *= p - 1
            else:
                count *= p * (p - 1)
        types.append((weight, count))
    seen = [0] * len(MASKS)
    discrepancies = [0] * len(MASKS)
    for n in range(1, MODULUS + 1):
        if any(n % (p*p) == 0 for p in PRIMES):
            continue
        mask = sum(1 << i for i, p in enumerate(PRIMES) if n % p == 0)
        seen[mask] += 1
        # Other numerator discrepancies decreased since the preceding step.
        diff = seen[mask] * MODULUS - n * types[mask][1]
        discrepancies[mask] = max(discrepancies[mask], diff)
    assert seen == [count for _, count in types]
    return [(weight * Fraction(count, MODULUS), weight * Fraction(delta, MODULUS))
            for (weight, count), delta in zip(types, discrepancies)]


@lru_cache(maxsize=16)
def constants(prec, alpha=Fraction(1, 4)):
    """The three coefficients of the quadratic in R^(alpha-1)."""
    cutoff = 210 * 48
    h1 = arb(2 / arb(cutoff)).exp()
    # Every complete block of 210 integers contains 48 coprime residues.
    # For k>=cutoff/210, n in (210k,210(k+1)] has n>210k. Bound the
    # decreasing sum over k by the integral starting at cutoff/210-1.
    al = ball(alpha)
    tail = (2*(1+1/arb(cutoff))*ball(Fraction(48,210))
            *arb(cutoff-210)**(-al)/al)
    hrest = tail.exp()
    for p in range(PRIMES[-1] + 1, cutoff + 1):
        if fmpz(p).is_prime():
            h1 *= 1 + 2 / arb(p * (p - 1))
            hrest *= 1 + 2 / ((p - 1) * arb(p)**al)
    types = [(ball(a)*h1, ball(b)*hrest) for a, b in periodic_classes()]
    reduction = [ball(prod(Fraction((p-1)**2, (p+1)**2)
                           for i, p in enumerate(PRIMES) if mask & (1 << i)))
                 for mask in MASKS]
    coeffs = [arb(0), arb(0), arb(0)]
    for s, t in product(MASKS, repeat=2):
        a, b = types[s]
        c, d = types[t]
        factor = reduction[s & t]
        coeffs[0] += factor*a*c
        coeffs[1] += factor*(a*d+b*c)
        coeffs[2] += factor*b*d
    return tuple(coeffs)


def analytic_cap(log_radius):
    alpha = Fraction(1,4)
    a, b, c = constants(ctx.prec, alpha)
    v = (-log_radius * ball(1-alpha)).exp()
    return a + v * (b + v * c)


@lru_cache(maxsize=1)
def finite_caps():
    """Integer upper prefix including all squarefree pairs; no smoothness required."""
    limit = 1 << 18
    scale = 1 << 28
    phi = list(range(limit+1))
    sigma = [1] * (limit+1)
    free = bytearray([1]) * (limit+1)
    masks = bytearray(limit+1)
    for i, p in enumerate(PRIMES):
        for n in range(p, limit+1, p):
            masks[n] |= 1 << i
    for p in range(2, limit+1):
        if phi[p] != p:
            continue
        for n in range(p, limit+1, p):
            phi[n] -= phi[n]//p
            sigma[n] *= p+1
        if p*p <= limit:
            free[p*p::p*p] = bytes(limit//(p*p))
    factors = [prod(Fraction((p-1)**2, (p+1)**2)
                    for i,p in enumerate(PRIMES) if mask & (1 << i)) for mask in MASKS]
    denom = lcm(*(Fraction(v).denominator for v in factors))
    kernel = [[int(denom * factors[s&t]) for s in MASKS] for t in MASKS]
    conv = [0]*len(MASKS)
    total = 0
    maxs = [(0,1)]*limit.bit_length()
    for n in range(1, limit+1):
        if free[n]:
            mask = masks[n]
            col = kernel[mask]
            w = (scale*sigma[n]+phi[n]-1)//phi[n]
            total += w*(2*conv[mask] + w*col[mask])
            conv = [v+w*f for v,f in zip(conv,col)]
        elif n & (n-1):
            continue
        j = n.bit_length()-1
        z, d = maxs[j]
        if total*d > z*n*n:
            maxs[j] = (total, n*n)
    return [(1<<j, Fraction(z,d*denom*scale**2)) for j,(z,d) in enumerate(maxs)]


@lru_cache(maxsize=8)
def finite_upper(prec):
    table = finite_caps()
    upper = analytic_cap(arb(table[-1][0]).log())
    result=[]
    for n, mx in reversed(table):
        upper=upper.max(ball(mx))
        result.append((n,upper))
    return result


def signed_cap(log_radius):
    upper = analytic_cap(log_radius)
    if log_radius < 14:
        radius = log_radius.exp()
        for n, candidate in finite_upper(ctx.prec):
            if radius >= n:
                return upper.min(candidate)
    return upper


def direct_square(r, ell, g, d, gap, length):
    """Drop-in replacement for S5's engine_s5.direct_square."""
    from engine_s5 import direct_square as original
    assert gap >= 0
    radius = ball(r*ell)
    gram_lower = g + d.min(g*ball(ell))/ball(ell)
    signed = signed_cap(radius)*(-ball(gap*length)).exp() / (2*ball(ell)*gram_lower**2)
    return original(r, ell, g, d, gap, length).min(signed)


def install_pair(module=None):
    """Replace only the absolute residual-prime-pair numerator."""
    if module is None:
        import pair_s5 as module
    original = module.pair_kernel
    if getattr(original, 'signed', False):
        return

    @lru_cache(maxsize=64000)
    def kernel(t,t1,v,ell,tau,H,stop=None):
        main, old = original(t,t1,v,ell,tau,H,stop)
        logR=ball((H/tau-t1-v)*ell/2)
        K = arb('3.335677').min(arb('1.599904')+arb('38.15809')*(-logR/2).exp())
        return main, old * (signed_cap(logR)/(K*K)).min(1)

    kernel.signed=True
    module.pair_kernel=kernel


def install_lcm_dc(module=None):
    """Replace the DC of the selected q-lcm cutoff; keep the g-e Vaaler form."""
    if module is None:
        import ledger_s5 as module
    from main_s5 import gram
    original=module.joint_lcm
    if getattr(original, 'signed', False):
        return

    def lcm_dc(t0,t1,r,c,L):
        value, k, gap, pieces = original(t0,t1,r,c,L)
        if k is None:
            return value,k,gap,pieces
        zero_gap=Fraction(1,2)-t1-2*r+k
        if zero_gap<0:
            return value,k,gap,pieces
        g,d=gram(r,c,L)
        den=g+d.min(g*L)/L
        density=(ball(t1/t0).log()+ball(module._j_mertens(t0*L))).min(ball(Fraction(63,50)/(t1*L)))
        dc=density*signed_cap(ball(r*L))*ball(-zero_gap*L).exp()/(2*L*den**2)
        pieces=[pieces[0].min(dc),*pieces[1:]]
        return sum(pieces,arb(0)),k,gap,pieces

    lcm_dc.signed=True
    module.joint_lcm=lcm_dc


if __name__ == '__main__':
    ctx.prec = 144
    print('P, period, classes:', prod(PRIMES), MODULUS, len(MASKS))
    print('asymptotic, R^(-3/4), R^(-3/2) coefficients', *[v.str(18) for v in constants(ctx.prec)])
    for lr in (5, 8, 10, 15, 20, 25, 30, 50):
        old = arb('3.335677').min(arb('1.599904')+arb('38.15809')*arb(-lr).exp().sqrt())**2
        a = signed_cap(arb(lr))
        print('log R>=', lr, 'signed bound', a.str(11), 'old absolute', old.str(11),
              'old/signed', (old/a).str(11))
