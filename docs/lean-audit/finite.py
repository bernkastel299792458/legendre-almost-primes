"""Verify finite intervals in explicit Mertens sum estimates using integer sums and Arb.
Run with python-flint and numpy. The optional argument is the inclusive upper endpoint.
"""
import argparse
from functools import lru_cache
from math import isqrt

import numpy as np
from flint import arb, ctx, fmpz

ESTIMATES = {
    "dusart": (2278383, 1, 5),
    "van20-third": (50000, 82, 100),
    "van20-fourth": (2000000, 21, 100),
}
SCALE = 1 << 60


def mertens_constant():
    # Euler products and Möbius inversion give B = gamma + sum mu(k) log(zeta(k))/k.
    # For k>64, log(zeta(k)) <= 2^-k + integral_2^infty t^-k dt <= 3*2^-k.
    b = arb.const_euler()
    for k in range(2, 65):
        b += int(fmpz(k).moebius_mu()) * arb(k).zeta().log() / k
    return b + arb(0, arb(3) / (1 << 64))


def verify(limit, estimate="dusart"):
    threshold, numerator, denominator = ESTIMATES[estimate]
    if limit < threshold:
        raise ValueError("Upper endpoint below threshold")
    ctx.prec = 160
    coefficient = arb(numerator) / denominator
    if not arb(threshold).log()**3 > 3 * coefficient:
        raise ValueError("Cannot certify monotone envelopes from this threshold")
    b = mertens_constant()
    @lru_cache(maxsize=16384)
    def envelopes(x):
        t = arb(x).log()
        center = t.log() + b
        error = coefficient / t**3
        return center - error, center + error

    small = np.ones(isqrt(limit) + 1, dtype=bool)
    small[:2] = False
    for p in range(2, isqrt(len(small)-1) + 1):
        if small[p]:
            small[p*p::p] = False
    base = list(map(int, np.flatnonzero(small)))
    total = count = boxes = 0
    for lo in range(2, limit + 1, 1 << 20):
        hi = min(limit + 1, lo + (1 << 20))
        mask = np.ones(hi-lo, dtype=bool)
        for p in base:
            if p*p >= hi:
                break
            start = max(p*p, ((lo+p-1)//p)*p)
            mask[start-lo::p] = False
        primes = np.flatnonzero(mask) + lo
        sums = np.zeros(len(primes)+1, dtype=np.uint64)
        np.cumsum(np.uint64(SCALE) // primes.astype(np.uint64), out=sums[1:])
        if np.any(sums[1:] < sums[:-1]):
            raise OverflowError("Wrapped integer partial sum")
        if hi > threshold:
            left = max(lo, threshold)
            skip = int(np.searchsorted(primes, left, side="right"))
            nodes = np.concatenate(([left], primes[skip:], [hi]))
            def check(i, j):
                nonlocal boxes
                # On [nodes[i],nodes[j]), the first and last possible prime counts
                # are skip+i and skip+j-1. Each integer reciprocal loses <1/SCALE.
                a, z = skip+i, skip+j-1
                lower = arb(total+int(sums[a])) / SCALE
                upper = arb(total+int(sums[z])+count+z) / SCALE
                # Both envelopes increase for log(x)^3 > 3 * coefficient.
                if lower > envelopes(int(nodes[j]))[0] and upper < envelopes(int(nodes[i]))[1]:
                    boxes += 1
                    return
                if j == i+1:
                    raise ValueError(f"Uncertified gap [{nodes[i]}, {nodes[j]})")
                mid = (i+j)//2
                check(i,mid)
                check(mid,j)
            check(0,len(nodes)-1)
        total += int(sums[-1])
        count += len(primes)
    print(f"Verified every real x in [{threshold}, {limit}] with coefficient {numerator}/{denominator}")
    print(f"Primes up to endpoint: {count}; interval boxes: {boxes}")
    print(f"Meissel-Mertens constant enclosure: {b}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", nargs="?", type=int, default=767135587)
    parser.add_argument("--estimate", choices=ESTIMATES, default="dusart")
    args = parser.parse_args()
    verify(args.limit, args.estimate)
