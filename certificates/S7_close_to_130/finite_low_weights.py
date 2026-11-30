"""Signed-LCM tariffs for finite tilted Selberg squares on the pre-sieve alone."""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
from bisect import bisect_right
from extension_wheel import sieve,SCALE,ball
from joint_signed import PRIMES,MASKS
import numpy as np


@lru_cache(maxsize=3)
def curves(smooth,limit):
    cuts=[2]
    while cuts[-1]<limit:
        cuts.append(max(cuts[-1]+1,(cuts[-1]*33+31)//32))
    # Accumulate lower and upper versions of 1/phi(k), sigma(k)/phi(k),
    # sigma(k)^2/phi(k), with a separate class for the local sign cancellation.
    bins=[[[0]*4 for _ in MASKS] for _ in cuts]
    for k,phi,p,s in sieve(limit):
        if p>smooth or s>=cuts[-1]:
            continue
        mask=sum(1<<i for i,p0 in enumerate(PRIMES) if k%p0==0)
        row=bins[bisect_right(cuts,s)][mask]
        lo=SCALE//phi
        hi=(SCALE+phi-1)//phi
        row[0]+=lo
        row[1]+=lo*s
        row[2]+=hi*s
        row[3]+=hi*s*s
    # Need exact upper prefix of (B-sigma)^2/phi; evaluating directly for each
    # cut is avoided by taking h_floor for the whole positive square instead.
    gsum=[[0,0,0,0,0,0] for _ in cuts]
    for k,phi,p,s in sieve(limit):
        if p<=smooth and s<cuts[-1]:
            row=gsum[bisect_right(cuts,s)]
            h=(SCALE+phi-1)//phi
            row[0]+=h
            row[1]+=h*s
            row[2]+=h*s*s
    totals=[0]*3
    sums=[[0]*4 for _ in MASKS]
    factors=[[Q(prod((p-1)**2 for i,p in enumerate(PRIMES) if (m&n)&(1<<i)),
                prod((p+1)**2 for i,p in enumerate(PRIMES) if (m&n)&(1<<i))) for n in MASKS] for m in MASKS]
    results=[]
    for B,rows,data in zip(cuts,bins,gsum):
        totals=[s+t for s,t in zip(totals,data)]
        for m in MASKS:
            sums[m]=[s+t for s,t in zip(sums[m],rows[m])]
        z=sum(B*i-j for i,j,_,_ in sums)
        mass=B*B*totals[0]-2*B*totals[1]+totals[2]
        mod=[B*k-l for _,_,k,l in sums]
        assert z>0 and min(mod)>=0 and mass>0
        fee=sum(factors[m][n]*mod[n]*mod[m] for m in MASKS for n in MASKS)
        results.append((ball(Q(SCALE*mass,z*z)),ball(fee/(z*z)),B))
    return results,np.array([[float(m),float(e)] for m,e,_ in results])


def cap_choices(curve,ell,price):
    rows,v=curve
    output=[]
    for z in (1,3,4,4.5,5,5.5,6,7,9):
        j=int((v[:,0]+float(price)*v[:,1]/z).argmin())
        m,fee,cut=rows[j]
        output.append(('tilted',ell*m,ell*price*fee))
    return output
