"""Phase-grouped cap for a complete Selberg square error over one interval.

This cap does not bound the coefficient l1 norm. Fourier envelopes must keep
their original l1 cap. The only S7 inputs here are its local class majorants.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm, prod

from flint import arb, ctx, fmpz
from joint_signed import MASKS, PRIMES, ball, periodic_classes


@lru_cache(maxsize=1)
def phase_kernel():
    kernel = []
    for s in MASKS:
        row = []
        for t in MASKS:
            local = [(p, -p if (s ^ t) & (1 << i) else p*(p-2))
                     for i, p in enumerate(PRIMES) if (s | t) & (1 << i)]
            period = prod(p for p, c in local)
            mass = prod(p+c for p, c in local)
            norm = prod((p+1)**(((s >> i) & 1) + ((t >> i) & 1))
                        for i, p in enumerate(PRIMES))
            width = 0
            low = high = 0
            for j in range(1, period+1):
                # Just before and at the jump j for D(j) = sum(g)-mean*j.
                before = width-mass
                width = before + period*prod(1+c for p,c in local if j % p == 0)
                low = min(low, before, width)
                high = max(high, before, width)
            assert width == 0
            bound = Q(high-low, period)
            assert bound <= prod(1+abs(c) for p,c in local)
            row.append(bound/norm)
        kernel.append(tuple(row))
    return tuple(kernel)


@lru_cache(maxsize=4)
def analytic_coeffs(precision):
    # Reproduce joint_signed.constants(alpha=1/4), replacing its final matrix.
    assert ctx.prec == precision
    cutoff = 210*48
    alpha = Q(1, 4)
    h1 = (arb(2)/cutoff).exp()
    a = ball(alpha)
    hrest = (2*(1+arb(1)/cutoff)*ball(Q(48,210))*arb(cutoff-210)**(-a)/a).exp()
    for p in range(PRIMES[-1]+1, cutoff+1):
        if fmpz(p).is_prime():
            h1 *= 1 + 2/arb(p*(p-1))
            hrest *= 1 + 2/((p-1)*arb(p)**a)
    types = [(ball(d)*h1, ball(e)*hrest) for d,e in periodic_classes()]
    kernel = phase_kernel()
    coeffs = [arb(0), arb(0), arb(0)]
    for s, (a,b) in enumerate(types):
        for t, (c,d) in enumerate(types):
            w = ball(kernel[s][t])
            coeffs[0] += w*a*c
            coeffs[1] += w*(a*d+b*c)
            coeffs[2] += w*b*d
    return tuple(coeffs)


def analytic(log_radius):
    a,b,c = analytic_coeffs(ctx.prec)
    v = (-3*log_radius/4).exp()
    return a+v*(b+v*c)


@lru_cache(maxsize=1)
def finite_caps():
    limit = 1 << 18
    scale = 1 << 28
    phi = list(range(limit+1))
    sigma = [1]*(limit+1)
    free = bytearray([1])*(limit+1)
    masks = bytearray(limit+1)
    for i,p in enumerate(PRIMES):
        for n in range(p,limit+1,p):
            masks[n] |= 1 << i
    for p in range(2,limit+1):
        if phi[p] != p:
            continue
        for n in range(p,limit+1,p):
            phi[n] -= phi[n]//p
            sigma[n] *= p+1
        if p*p<=limit:
            free[p*p::p*p] = bytes(limit//(p*p))
    fractions = phase_kernel()
    denom = lcm(*(x.denominator for row in fractions for x in row))
    matrix = [[int(denom*x) for x in row] for row in fractions]
    conv = [0]*len(MASKS)
    total = 0
    maxs = [(0,1)]*limit.bit_length()
    for n in range(1,limit+1):
        if free[n]:
            s = masks[n]
            row = matrix[s]
            w = (scale*sigma[n]+phi[n]-1)//phi[n]
            total += w*(2*conv[s]+w*row[s])
            conv = [v+w*k for v,k in zip(conv,row)]
        elif n & (n-1):
            continue
        j = n.bit_length()-1
        z,d = maxs[j]
        if total*d > z*n*n:
            maxs[j] = total,n*n
    return [(1 << j,Q(z,d*denom*scale**2)) for j,(z,d) in enumerate(maxs)]


@lru_cache(maxsize=4)
def finite_upper(precision):
    assert ctx.prec == precision
    table = finite_caps()
    upper = analytic(arb(table[-1][0]).log())
    result = []
    for n, mx in reversed(table):
        upper = upper.max(ball(mx))
        result.append((n,upper))
    return result


def phase_cap(log_radius):
    value = analytic(log_radius)
    if log_radius < 14:
        radius = log_radius.exp()
        for n,candidate in finite_upper(ctx.prec):
            if radius >= n:
                return value.min(candidate)
    return value


def install_pair(module=None):
    if module is None:
        import pair_s5 as module
    original = module.pair_kernel
    if getattr(original, 'phase_grouped', False):
        return
    # Must replace the unscaled S5 pair kernel, before S7 installs its cap.
    assert not getattr(original, 'signed', False)

    @lru_cache(maxsize=64000)
    def kernel(t,t1,v,ell,tau,H,stop=None):
        main, old = original(t,t1,v,ell,tau,H,stop)
        logR = ball((H/tau-t1-v)*ell/2)
        major = arb('3.335677').min(arb('1.599904')+arb('38.15809')*(-logR/2).exp())
        return main, old*(phase_cap(logR)/(major*major)).min(1)

    kernel.phase_grouped = True
    module.pair_kernel = kernel
