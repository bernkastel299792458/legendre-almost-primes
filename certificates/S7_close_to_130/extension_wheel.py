"""Finite wheel and Selberg bounds for the entire negative q family."""
from functools import lru_cache
from fractions import Fraction as Q
from math import gcd, isqrt, prod
import numpy as np
from flint import arb, fmpq

SCALE = 1 << 54
WHEELS = (1, 2, 6, 30, 210, 2310, 30030, 510510)
MAX_K = 500000


def ball(q):
    q = Q(q)
    return arb(fmpq(q.numerator, q.denominator))


@lru_cache
def oscillation(wheel):
    # Scaled discrepancy immediately after integer and before the next integer.
    good = bytearray([1])*wheel
    for p in (2,3,5,7,11,13,17):
        if wheel % p == 0:
            good[::p] = bytes(wheel//p)
    density = sum(good)
    count = 0
    lo = hi = 0
    for t in range(wheel):
        value = wheel*count-density*t
        lo = min(lo, value-density)
        hi = max(hi, value)
        count += good[(t+1)%wheel]
    assert count == density
    return Q(density,wheel), Q(hi-lo,wheel)


@lru_cache(maxsize=1)
def sieve(limit):
    phi = list(range(limit+1))
    largest = [1]*(limit+1)
    sigma = [1]*(limit+1)
    free = bytearray([1])*(limit+1)
    for p in range(2,limit+1):
        if phi[p] == p:
            for k in range(p,limit+1,p):
                phi[k] -= phi[k]//p
                largest[k] = p
                sigma[k] *= p+1
            if p*p <= limit:
                free[p*p::p*p] = bytes(limit//(p*p))
    return [(k, phi[k], largest[k], sigma[k]) for k in range(1,limit+1) if free[k]]


@lru_cache(maxsize=3)
def candidates(smooth,limit):
    # For integer cutoff B, Selberg dual coefficients are proportional to
    # mu(k) (B-sigma_1(k))_+ / phi(k). Store one exact certificate per choice.
    import bisect
    cuts = [2]
    while cuts[-1] < limit:
        cuts.append(max(cuts[-1]+1, (cuts[-1]*9+7)//8))
    candidates = []
    for wheel in WHEELS:
        density, osc = oscillation(wheel)
        buckets = [[0]*6 for _ in cuts]
        for k,phi,p,sigma in sieve(limit):
            if p>smooth or gcd(k,wheel)!=1 or sigma>=cuts[-1]:
                continue
            row = buckets[bisect.bisect_right(cuts,sigma)]
            h = SCALE//phi
            row[0]+=h
            row[1]+=h*sigma
            row[2]+=h*sigma*sigma
            row[3]+=1
            row[4]+=sigma
            row[5]+=sigma*sigma
        acc = [0]*6
        for cut,values in zip(cuts,buckets):
            acc = [a+b for a,b in zip(acc,values)]
            A,B,C,N,S,T = acc
            norm = cut*A-B
            mass = cut*cut*(A+N)-2*cut*(B+S)+(C+T)
            moduli = cut*(B+S)-(C+T)
            assert norm>0 and mass>0 and moduli>0
            main = density * (mass*SCALE) / (norm*norm)
            err = osc * Q(moduli*moduli,norm*norm)
            candidates.append((main,err,wheel,cut))
    # Remove dominated lines. Orientation uses rational arithmetic.
    hull = []
    for cand in sorted(candidates,key=lambda r:(-r[1],r[0])):
        a,b,_,_=cand
        if hull and b==hull[-1][1]:
            continue
        while hull:
            u,v = hull[-1][:2]
            cross = (a-u)/(v-b)
            if cross<=hull[-1][4]:
                hull.pop()
            else:
                break
        hull.append((*cand,cross if hull else Q(0)))
    return hull,np.array([float(v[4]) for v in hull])


def smooth_limit(logz,limit):
    if logz > arb(limit+1).log():
        return limit
    lower = logz.exp().lower().floor().unique_fmpz()
    assert lower is not None
    # Strict support; deleting the floor endpoint is permissible.
    return min(limit,int(lower)-1)


def upper(smooth,limit,tau,L,stop,v):
    hull,cross = candidates(smooth,limit)
    assert tau*v<Q(1,2)
    qi = (-ball((Q(1,2)-tau*v)*L)).exp()/2
    i=max(0,np.searchsorted(cross,float(qi.mid()),side='right')-1)
    main,err,wheel,cut,_=hull[i]
    value=ball(main)+qi*ball(err)
    if smooth>=19 and qi > arb(1)/5000:
        minimum=Q(int((1024/qi).lower().floor().unique_fmpz()),1024)
        assert minimum>=1
        value=value.min(ball(short_density(minimum)))
    return ball(tau*stop)*value,(wheel,cut)

@lru_cache(maxsize=4)
def diameter_table(wheel, upto=600):
    # First k survivors in an interval span >= diameter[k], including wraparound.
    flags=np.ones(wheel,dtype=np.bool_)
    for p in (2,3,5,7,11,13,17,19):
        if wheel%p==0: flags[::p]=False
    indices=np.flatnonzero(flags).astype(np.int32)
    assert 2*wheel < 2**31 and len(indices)>upto+1
    periodic=np.concatenate((indices,indices[:upto]+wheel))
    size=len(indices)
    ds=[0,0]+[int((periodic[j:j+size]-indices).min()) for j in range(1,upto+1)]
    assert len(ds)==upto+2 and all(ds[j]<ds[j+1] for j in range(1,upto+1))
    fees=[Q(0)]*len(ds)
    for k in reversed(range(2,upto+1)):
        fees[k]=max(fees[k+1],Q(k,ds[k]))
    return ds,fees,Q(size,wheel)


def interval_density(wheel,minimum):
    import bisect
    ds,fees,density=diameter_table(wheel)
    k=min(len(ds)-2,bisect.bisect_right(ds,minimum)-1)
    # Once k>=upto+1, use the old uniform periodic discrepancy instead.
    if wheel==9699690:
        # D_{Mp}(x)=D_M(x)-D_M(x/p) for p not dividing M.
        # Thus osc(D_{Mp})<=2 osc(D_M).
        delta=2*oscillation(510510)[1]
    else:
        delta=oscillation(wheel)[1]
    return max(Q(k)/minimum,fees[k+1],density+delta/max(minimum,ds[-1]))


@lru_cache(maxsize=8000)
def short_density(minimum):
    return min(interval_density(w,minimum) for w in (510510,9699690))


if __name__=='__main__':
    print('wheel, density, discrepancy')
    for modulus in WHEELS:
        print(modulus,*oscillation(modulus))
    print('minimum H, uniform rational upper density for wheels 510510, 9699690')
    for length in (6,12,20,40,100,300,600,1000,2000):
        print(length,*(interval_density(m,Q(length)) for m in (510510,9699690)))
