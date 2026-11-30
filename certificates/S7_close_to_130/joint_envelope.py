"""Small-prime coprimality in the two dyadic Selberg-weight envelopes."""
from functools import lru_cache
from fractions import Fraction as Q
from math import gcd, prod

from flint import arb, ctx, fmpz

from joint_signed import ball, PRIMES


@lru_cache(maxsize=2)
def denominators(prec):
    limit=1<<12
    phi=list(range(limit))
    free=bytearray([1])*limit
    for p in range(2,limit):
        if phi[p] != p:
            continue
        for k in range(p,limit,p):
            phi[k] -= phi[k]//p
        for k in range(p*p,limit,p*p):
            free[k]=0
    sums=[]
    for mask in range(1<<len(PRIMES)):
        div=prod(p for i,p in enumerate(PRIMES) if mask & (1<<i))
        total=arb(0)
        values=[]
        for k in range(1,limit):
            if free[k] and gcd(k,div)==1:
                total+=1/arb(phi[k])
            if k & (k+1) == 0:
                values.append(total)
        sums.append(values)
    return sums


@lru_cache(maxsize=32000)
def weight_series(r,c,L,prec):
    from main_s5 import gram
    g,d=gram(r,c,L)
    radius=ball(r*L)
    values=[arb(0) for _ in range(12)]
    for mask, sums in enumerate(denominators(prec)):
        small=[p for i,p in enumerate(PRIMES) if mask & (1<<i)]
        primorial=prod(small)
        ratio=prod(Q(p,p-1) for p in small)
        p=11
        # For all remaining p, log primorial <= (p-2)log p and
        # r*d/g <= log p imply ratio/(g log(primorial)/r+d) is decreasing.
        assert ball(r)*d/g < arb(p).log()
        best=ball(ratio)/(g*L+d)
        while True:
            if fmpz(p).is_prime():
                primorial *= p
                ratio *= Q(p,p-1)
                logprod=arb(primorial).log()
                if logprod > radius:
                    best=best.max(ball(ratio)/(g*logprod/ball(r)+d))
                    break
                best=best.max(ball(ratio)/(g*L+d))
            p+=1
        for j, v in enumerate(sums):
            values[j]=values[j].max(best*v)
    return tuple(v.min(1) for v in values)


def install(module=None):
    """Install before computing any S5 candidate in this Python process."""
    if module is None:
        import ledger_s5 as module
    module._j_weight_series=weight_series
    module._j_geom.cache_clear()
    module._j_lcmseries.cache_clear()
