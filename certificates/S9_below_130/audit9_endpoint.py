"""Certified local prime-harmonic endpoint errors on one logarithmic slab."""
from bisect import bisect_left, bisect_right
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

from flint import arb, ctx, fmpq

LIMIT = 1_000_000
H_SCALE = 2**56
E_SCALE = 10**12


def ball(value):
    value = Q(value)
    return arb(fmpq(value.numerator, value.denominator))


def upward(value):
    return int((value.upper()*E_SCALE).ceil().unique_fmpz())


def prime_mertens():
    """M1 = gamma + sum_{j >= 2} mu(j)*log(zeta(j))/j."""
    end = 48
    mu = [1]*(end+1)
    for p in range(2, end+1):
        if any(p % d == 0 for d in range(2, isqrt(p)+1)):
            continue
        for n in range(p, end+1, p):
            mu[n] *= -1
        for n in range(p*p, end+1, p*p):
            mu[n] = 0
    total = arb.const_euler() + sum(mu[k]*arb(k).zeta().log()/k for k in range(2, end+1) if mu[k])
    tail = ball(Q(3, (end+1)*2**end))
    return total + arb(0,tail)


@lru_cache(maxsize=2)
def extrema(precision):
    assert precision == ctx.prec and precision >= 96
    flags = bytearray([1])*(LIMIT+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(LIMIT)+1):
        if flags[p]:
            flags[p*p::p] = bytes((LIMIT-p*p)//p+1)
    primes = [p for p,yes in enumerate(flags) if yes]
    mertens = prime_mertens()
    prefix, caps = 0, []
    for i,p in enumerate(primes):
        left = arb(p).log().log() + mertens
        # Both limits lie between lower(H(p-)) and upper(H(p+)).
        before = abs(arb(prefix)/H_SCALE-left)
        prefix += H_SCALE//p
        after = abs(arb(prefix+i+1)/H_SCALE-left)
        caps.append(upward(before.max(after)))
    at_limit = arb(LIMIT).log().log()+mertens
    final = abs(arb(prefix)/H_SCALE-at_limit).max(abs(arb(prefix+len(primes))/H_SCALE-at_limit))
    caps[-1] = max(caps[-1],upward(final))
    assert arb(LIMIT).log() >= 13
    return primes,caps


def install(gen, ell_min, ell_max):
    """Replace the endpoint estimator for a single slab; returns its predecessor."""
    assert 0 < ell_min <= ell_max
    standard = gen.endpoint_error
    s = gen.opt.s

    @lru_cache(maxsize=60000)
    def endpoint(t, ell):
        assert ell == ell_min
        old = standard(t,ell)
        lo,hi = ball(t*ell_min),ball(t*ell_max)
        if lo >= arb(LIMIT).log():
            return old
        ps,caps = extrema(ctx.prec)
        start = int(lo.exp().lower().floor().unique_fmpz())
        assert start >= 2
        i = max(0,bisect_right(ps,start)-1)
        beyond = not (hi < arb(LIMIT).log())
        stop = LIMIT if beyond else int(hi.exp().upper().ceil().unique_fmpz())
        j = min(len(ps)-1,bisect_left(ps,stop))
        finite = arb(max(caps[i:j+1]))/E_SCALE
        if beyond:
            finite = finite.max(ball(Q(1,13**3)))
        return old.min(finite)

    s.endpoint_error = endpoint
    return standard


if __name__ == '__main__':
    ctx.prec = 144
    print('M1',prime_mertens().str(24))
    ps,bounds = extrema(ctx.prec)
    print('primes',len(ps),'to',LIMIT)
    for y in (100,200,500,1000,2000,10000,50000,100000):
        i = max(0,bisect_right(ps,y)-1)
        j = min(len(ps)-1,bisect_left(ps,y+y//100))
        print(y,y+y//100,'E <=',max(bounds[i:j+1]),'/',E_SCALE)
