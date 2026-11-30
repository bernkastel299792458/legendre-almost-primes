"""Finite Selberg squares with actual one-sided wheel errors at quotient width B."""
import argparse
from bisect import bisect_left, bisect_right
from functools import cache
from math import gcd, isqrt
from fractions import Fraction as Q
import numpy as np

W=9699690
SMALL=(2,3,5,7,11,13,17,19)
SCALE=4096


@cache
def geometry():
    flags=np.ones(W,dtype=np.bool_)
    for p in SMALL:
        flags[::p]=False
    hits=np.flatnonzero(flags).astype(np.int32)
    copied=np.concatenate((hits,hits[:450]+W))
    hi=[0]
    lo=[0]
    size=len(hits)
    for k in range(1,451):
        diff=copied[k:k+size]-hits
        lo.append(int(diff.min()))
        hi.append(int(diff.max()))
    # Independent periodic range on the 17-wheel, doubled by the last prime.
    small=W//19
    flags=np.ones(small,dtype=np.int64)
    for p in SMALL[:-1]:
        flags[::p]=0
    phi=int(flags.sum())
    sums=np.cumsum(flags)*small-phi*np.arange(small)
    delta=Q(2*(int(sums.max()-sums.min())+phi),small)
    return lo,hi,Q(size,W),delta


@cache
def counts(k):
    lo,hi,v,dis=geometry()
    # An interval of k consecutive integers contains s reduced residues only if
    # their span is strictly less than k. It contains at least s if every jump
    # from a reduced residue to the s-th subsequent one is at most k.
    lower=max((v*k-dis).__ceil__(),bisect_right(hi,k)-1)
    upper=(v*k+dis).__floor__()
    if k<=lo[-1]:
        upper=min(upper,bisect_left(lo,k))
    return lower,upper


@cache
def support(R,smooth):
    kinds=[]
    for d in range(1,R+1):
        if gcd(W,d)>1:
            continue
        rem=d
        phi=1
        sigma=1
        sign=1
        for p in range(2,isqrt(d)+1):
            if rem%p:
                continue
            rem//=p
            if rem%p==0 or p>smooth:
                phi=0
                break
            sign=-sign
            phi*=p-1
            sigma*=p+1
        if not phi or rem>smooth:
            continue
        if rem>1:
            sign=-sign
            phi*=rem-1
            sigma*=rem+1
        kinds.append((d,phi,sigma,sign))
    ds,phi,sigma,sign=np.array(kinds,dtype=np.int64).T
    lcms,maps=np.unique(np.lcm.outer(ds,ds).ravel(),return_inverse=True)
    return ds,phi,sigma,sign,lcms,maps.ravel(),ds[:,None]%ds==0


def certificate(B,R,smooth):
    ds,phi,sigma,sign,ls,maps,div= support(R,smooth)
    los=np.array([counts(B//int(d))[0] for d in ls])
    his=np.array([counts(-(-B//int(d)))[1] for d in ls])
    best=None
    for cutoff in (R,R*2,R*4,R*8,0):
        v=np.maximum(0,1-sigma/cutoff)/phi if cutoff else 1/phi
        lam=np.rint(sign*ds*(v@div)/v.sum()*SCALE).astype(np.int64)
        lam[0]=SCALE
        beta=np.zeros(len(ls),dtype=np.int64)
        assert sum(map(abs,map(int,lam)))**2 < 2**62
        np.add.at(beta,maps,(lam[:,None]*lam).ravel())
        toll=np.where(beta>=0,his,los)
        # Use unbounded integer arithmetic for the final signed total.
        top=sum(int(a)*int(b) for a,b in zip(toll,beta))
        k=top//SCALE**2
        if best is None or k<best[0]:
            best=(k,cutoff,R,int(np.count_nonzero(lam)))
    return best


def best_at(B,smooth):
    radii=[r for r in (27,36,50,70,95,130,180,250,350,500,700,950,1300,1800,2400,3200)
           if r<=4*isqrt(B)]
    return min(certificate(B,r,smooth) for r in radii)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--smooth',type=int,default=1009)
    p.add_argument('--blocks',type=int,nargs='+',default=[878,2238,5000,23229,100000,300000,1000000,3000000,10000000])
    args=p.parse_args()
    for B in args.blocks:
        k,c,r,n=best_at(B,args.smooth)
        print('B K K/B tilt cutoff R and nonzero coefficients',
              B,k,k/B,c,r,n,flush=True)
