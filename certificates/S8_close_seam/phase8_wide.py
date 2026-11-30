"""Integer phase kernels for larger primorials and rigorous all-R class bounds."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
import sys

import numpy as np
from flint import arb, fmpz, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent.parent/'S7_close_to_130'))
from phase8_kernel import ball


@lru_cache(maxsize=2)
def wide_matrix(primes):
    size = 1 << len(primes)
    divisors = [prod(p for i,p in enumerate(primes) if s >> i & 1) for s in range(size)]
    sigma = [prod(p+1 for i,p in enumerate(primes) if s >> i & 1) for s in range(size)]
    vals = {}
    for states in product((0,1,2), repeat=len(primes)):
        both = sum(1 << i for i,v in enumerate(states) if v == 2)
        xor = sum(1 << i for i,v in enumerate(states) if v == 1)
        period = divisors[both|xor]
        g = np.ones(period, dtype=np.int64)
        for p, v in zip(primes, states):
            if v:
                g[p-1::p] *= 1+(-p if v==1 else p*(p-2))
        # |prefix| <= full l1 mass; center exactly integral.
        l1 = prod((2*(p-1) if v==1 else p*(p-1)) for p,v in zip(primes,states) if v)
        assert 4*l1<2**63
        mass = 0 if xor else prod(p-1 for p,v in zip(primes,states) if v==2)
        prefix = np.cumsum(g-mass)
        assert prefix[-1] == 0
        # Between jumps the slope is -mass and mass>=0.
        width = int(max(0,prefix.max())-min(0,prefix.min())+mass)
        assert width <= sigma[xor]*prod((p-1)**2 for i,p in enumerate(primes) if both >> i & 1)
        vals[both,xor] = Q(width, sigma[xor]*sigma[both]**2)
    matrix = [[vals[s&t,s^t] for t in range(size)] for s in range(size)]
    return matrix, divisors


def model(primes):
    matrix, divs = wide_matrix(primes)
    locals = [prod(Q(p+1,p*(p-1)) if s >> i & 1 else 1 for i,p in enumerate(primes))
              for s in range(len(divs))]
    base = prod(Q(p-1,p) for p in primes)
    # Drop squarefreeness for primes larger than the last selected p.
    cutoff = 16384
    tail = (arb(2)/cutoff).exp()
    for p in range(primes[-1]+1,cutoff+1):
        if fmpz(p).is_prime():
            tail *= 1+arb(2)/(p*(p-1))
    quad = sum(a*b*matrix[s][t] for s,a in enumerate(locals) for t,b in enumerate(locals))
    return ball(base**2*quad)*tail**2


if __name__ == '__main__':
    ctx.prec=128
    primes=(2,3,5,7,11,13,17)
    for k in range(4,len(primes)+1):
        group=primes[:k]
        print(group, 'all-R analytic cap constant term', model(group).str(16),flush=True)
