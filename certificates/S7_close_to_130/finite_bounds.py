"""Certified all-radius upper bound for G times the absolute Selberg weight sum."""
from functools import lru_cache
from math import isqrt

from flint import arb, ctx


def sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit - p*p)//p + 1)
    return prime


@lru_cache(maxsize=4)
def numerator_constants(prec):
    assert prec == ctx.prec
    cutoff = 16384
    primes = sieve(cutoff)
    n = arb(cutoff)
    mean = arb(1)
    # Several Holder exponents, picked independently at each radius.
    constants = []
    for a, b in [(3, 5), (2, 3), (3, 4)]:
        theta = arb(a)/b
        c = arb(1)
        for p in range(2, cutoff + 1):
            if primes[p]:
                power = arb(p)**(-theta)
                c *= 1 + (2 + (p+1)*power)*power/(p-1)
                if (a,b)==(3,5):
                    mean *= 1 + 1/arb(p*p)
        # Bound the logarithm of the omitted Euler factors using all integers.
        c *= ((2 + 2/n)*n**(-theta)/theta
              + (1 + 2/n)*n**(1-2*theta)/(2*theta-1)).exp()
        constants.append((theta, c))
    return mean*(1/n).exp(), constants


def numerator_cap(log_radius):
    """For every R >= exp(log_radius), sum_{k<R} mu²(k) sigma(k)/phi(k) / R."""
    mean, constants = numerator_constants(ctx.prec)
    values = [mean + c*((theta-1)*log_radius).exp() for theta, c in constants]
    bound = values[0]
    for val in values[1:]:
        bound = bound.min(val)
    return bound


if __name__ == '__main__':
    ctx.prec = 144
    mean, cs = numerator_constants(ctx.prec)
    print('mean upper', mean.str(18))
    for theta, c in cs:
        print('theta,constant upper', theta.str(8), c.str(18))
    for k in (4,6,8,10,12,16,20,24,32,64,120):
        print('logR', k, 'K upper', numerator_cap(arb(k)).str(14))
