"""Finite rough-cofactor upper bound for the full-window bad-square charge."""
from bisect import bisect_left, bisect_right
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, isqrt

import numpy as np
from flint import arb, ctx, fmpq

LIMIT = 2_000_000
WEIGHT_SCALE = 2**20
LOG_GRID = 16


def ball(value):
    value = Q(value)
    return arb(fmpq(value.numerator,value.denominator))


def ceiling(value):
    return int(value.upper().ceil().unique_fmpz())


@lru_cache(maxsize=2)
def support(prec):
    assert prec == ctx.prec and prec >= 96
    least = np.arange(LIMIT+1,dtype=np.int32)
    small = [p for p in range(2,isqrt(LIMIT)+1) if all(p % d for d in range(2,isqrt(p)+1))]
    for p in reversed(small):
        least[p::p] = p
    primes = np.flatnonzero(least == np.arange(LIMIT+1))[2:]
    # bucket j means m < or = exp(j/LOG_GRID). All grid points are nonintegers except exp(0).
    bounds = [1]
    while bounds[-1] < LIMIT:
        x = (arb(len(bounds))/LOG_GRID).exp().floor().unique_fmpz()
        assert x is not None
        bounds.append(int(x))
    return least,primes,np.array(bounds)


@lru_cache(maxsize=5)
def wheel(z_min):
    modulus = 1
    for p in (2,3,5,7,11):
        if p < z_min:
            modulus *= p
    flags = np.array([int(gcd(i,modulus)==1) for i in range(modulus)],dtype=np.int64)
    prefix = np.r_[0, np.cumsum(np.tile(flags,2))]
    caps = np.array([(prefix[k:k+modulus]-prefix[:modulus]).max() for k in range(modulus)],dtype=np.int64)
    return modulus,int(flags.sum()),caps


def subslab(tau,a,U,W,lo,hi):
    least,primes,bounds = support(ctx.prec)
    ell_min,ell_max = tau*lo,tau*hi
    z_min = int(ball(a*ell_min).exp().lower().ceil().unique_fmpz())
    h_min = 2*ball(lo/2).exp()
    h_max = ceiling(2*ball(hi/2).exp())
    xh_max = ceiling(ball(hi).exp()+2*ball(hi/2).exp())
    # Largest T allowed for the enumerated prime side. Every listed T is an exact integer.
    t0 = ceiling(ball((lo+hi)/6).exp())
    choices = sorted({max(1,t0*j//8) for j in (4,6,8,10,12,16,20,24,32,40,48)})
    choices = [T for T in choices if T <= LIMIT and xh_max//((T+1)**2) <= LIMIT]
    if not choices:
        return arb.pos_inf()
    # Bound w(p0) by w(p) or w(P^-(k)), respectively. The cubic weight cap
    # is dispensable: use only w(t)<=min(W,t-V), valid for every admissible shape.
    V = (1-U)/2
    weights = []
    for j in range(len(bounds)):
        t = Q(j,LOG_GRID)/ell_min
        cost = max(0,min(W,t-V))
        weights.append((cost*WEIGHT_SCALE).__ceil__())
    weights = np.array(weights,dtype=np.int64)
    start,stop = bisect_left(primes,z_min),bisect_right(primes,choices[-1])
    ps = primes[start:stop]
    mod,phi,cap = wheel(min(z_min,12))
    squares = ps*ps
    # ceil(ceil(h_max)/p^2) positions cover the quotient for every real h in the slab.
    n_pos = (h_max+squares-1)//squares
    count = (n_pos//mod)*phi+cap[n_pos%mod]
    cost = weights[np.searchsorted(bounds,ps)]
    # A large squared-prime divisor leaves an arbitrary positive integer cofactor k.
    k_stop = xh_max//((choices[0]+1)**2)
    k_least = least[2:k_stop+1]
    k_cost = np.where(k_least >= z_min,weights[np.searchsorted(bounds,k_least)],0)
    # Explicit total bound implies all nonnegative int64 products/prefix sums are exact.
    # sum_{p>=2} 1/p^2 <= sum_{m>=2} 1/(m(m-1)) = 1.
    assert (h_max+len(ps))*int(weights.max()) < 2**63
    assert int(weights.max())*k_stop < 2**63
    p_sums = np.r_[0,np.cumsum(count*cost)]
    k_sums = np.r_[0,np.cumsum(k_cost)]
    ledgers = []
    for T in choices:
        total_p = int(p_sums[bisect_right(ps,T)])
        cutoff = xh_max//((T+1)**2)
        total_k = int(k_sums[max(0,cutoff-1)])
        ledgers.append(total_p+total_k)
    return ball(ell_max*min(ledgers)/WEIGHT_SCALE)/h_min


@lru_cache(maxsize=300)
def bad_square(tau,a,U,W,L,stop):
    tau,a,U,W,L,stop = map(Q,(tau,a,U,W,L,stop))
    assert 0 < (1-U)/2 < a and W == (3*U-1)/2 and L <= stop
    if L < 1 or stop > 45:
        return arb.pos_inf()
    n = max(1,(8*(stop-L)).__ceil__())
    top = arb(0)
    for j in range(n):
        lo = L+(stop-L)*j/n
        hi = L+(stop-L)*(j+1)/n
        top = top.max(subslab(tau,a,U,W,lo,hi))
    return top


def install(gen):
    original = gen.bad_square
    @lru_cache(maxsize=300)
    def bound(*args):
        return original(*args).min(bad_square(*args))
    gen.bad_square = bound
    return original


def finite_check(n,tau,a,U,W):
    """Factor every integer in one small actual window and compare both bad-square charges."""
    logx = 2*arb(n).log()
    lo = Q(int((256*logx.lower()).floor().unique_fmpz()),256)
    hi = Q(int((256*logx.upper()).ceil().unique_fmpz()),256)
    paid = bad_square(tau,a,U,W,lo,hi)
    ell = ball(tau)*logx
    least,_,_ = support(ctx.prec)
    assert (n+1)**2 < len(least)
    total = arb(0)
    for m in range(n*n+1,(n+1)**2):
        p0 = int(least[m])
        if arb(p0).log() < ball(a)*ell:
            continue
        remaining = m
        while remaining>1:
            p = int(least[remaining])
            remaining //= p
            if remaining%p == 0 and arb(p).log() < ball(U)*ell:
                total += ball(W).min(arb(p0).log()/ell-ball((1-U)/2))
                break
    observed = ell*total/(2*n)
    assert observed < paid
    print('full-window audit',n,'actual',observed.str(12),'bound',paid.str(12),flush=True)


if __name__ == '__main__':
    ctx.prec=144
    tau = Q(515,1000)
    U = (2*(1+Q(1,10**4))/tau-1)/3
    W = (3*U-1)/2
    for n in [67,347,813,1234]:
        finite_check(n,tau,Q('.22'),U,W)
    for L in [20,24,28,32,36,40]:
        print('L',L,L+1,'a=.22','bad cost <',bad_square(tau,Q('.22'),U,W,L,L+1).str(15),flush=True)
