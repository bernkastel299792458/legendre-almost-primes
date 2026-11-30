"""Remove primes above the local Selberg cap from the small-prime signed majorant."""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
import numpy as np
from flint import arb,ctx
from finite_bounds import numerator_constants
from joint_signed import PRIMES, MASKS, ball
from finite_130 import gram_prefix, last, MAXR
from main_s5 import mertens_pair


@lru_cache(maxsize=1)
def constants(prec):
    assert ctx.prec==prec
    upper,cs=numerator_constants(prec)
    # The factor exp(1/16384) was an upper bound on a positive missing product.
    lower=upper*(-arb(1)/16384).exp()
    ratio=ball(prod(Q(p*(p-1),p*p+1) for p in PRIMES))
    mean_lo,mean_hi=lower*ratio,upper*ratio
    cc=[]
    for theta,c in cs:
        for p in PRIMES:
            z=arb(p)**(-theta)
            c*= (1+z)/(1+(2*z+(p+1)*z*z)/(p-1))
        cc.append((theta,c))
    _,A=gram_prefix()
    idx=np.arange(MAXR+1)
    ceilf=np.diff(A,prepend=0)
    for p in PRIMES:
        ceilf[::p]=0
    cum=np.cumsum(ceilf)
    ds=1<<30
    bounds=[]
    for j in range(22):
        lo,hi=1<<j,2<<j
        # For k-1<y<=k, i.e. the strict cutoff, k-1 is included.
        ks=idx[lo+1:hi+1]
        p0=cum[lo:hi]
        # Convert the proportion lower bound to a fixed-point lower bound, no floats.
        # p0/2^30 approximates a *sum*, and p0 already carries 30 binary places.
        m=int(((p0-ks)//ks).min())
        bounds.append((lo,hi,arb(m)/ds))
    tail=None
    for theta,c in cc:
        cand=mean_lo-c*(arb(MAXR)**(theta-1))
        tail=cand if tail is None else tail.max(cand)
    masks=[]
    for i in MASKS:
        m=prod(p for k,p in enumerate(PRIMES) if i&(1<<k))
        f=ball(prod(Q(p+1,p-1) for k,p in enumerate(PRIMES) if i&(1<<k)))
        masks.append((m,f/arb(m),arb(m).log()))
    kernel=[[ball(prod(Q((p-1)**2,(p+1)**2) for j,p in enumerate(PRIMES) if (s&t)&(1<<j)))
             for t in MASKS] for s in MASKS]
    return mean_hi,cc,cum,[(arb(i).log(),arb(j).log(),l) for i,j,l in bounds],tail,masks,kernel


@lru_cache(maxsize=16384)
def restricted(r,c,ell,top,prec):
    assert r>c and r<=2*c and c*ell>=7
    mu,cc,cum,bounds,tail,masks,kernel=constants(prec)
    left,right=ball(r*ell),ball(r*top)
    low_c=ball(c*ell)
    assert low_c>arb(7).log()
    err=ball(mertens_pair(c*ell))
    ub=[]
    for m,amp,ml in masks:
        lm,rm=left-ml,right-ml
        k=last(rm)
        yh=mu+cc[0][1]*((cc[0][0]-1)*lm).exp()
        for theta,val in cc[1:]:
            yh=yh.min(mu+val*((theta-1)*lm).exp())
        if k<=MAXR:
            yh=yh.min((arb(int(cum[k]))/(1<<30))*(-lm).exp())
        removed=arb(0)
        for ly,hy,minimum in bounds:
            if rm-ly<=low_c:
                break
            # p < R/(m*y_low), p >= max(C, R/(m*y_high)).
            rat=(lm-ly)/low_c
            if rm-hy>0:
                rat=rat.min((rm-ly)/(rm-hy))
            if rat>1:
                removed+=minimum*(rat.log()-err).max(0)
        ly=arb(MAXR).log()
        if lm-ly>low_c:
            removed+=tail.max(0)*(((lm-ly)/low_c).log()-err).max(0)
        value=amp*(yh-removed)
        assert value>=0
        ub.append(value)
    return sum(ub[i]*sum(kernel[i][j]*ub[j] for j in MASKS) for i in MASKS)


if __name__=='__main__':
    from extension_wheel import sieve
    ctx.prec=144
    kernel=constants(ctx.prec)[-1]
    for r,c in ((9,7),(11,7),(13,8)):
        u=[arb(0) for i in MASKS]
        radius,cap=arb(r).exp(),last(arb(c))
        for n,phi,p,sigma in sieve(last(arb(r))):
            if p<=cap:
                i=sum(1<<j for j,k in enumerate(PRIMES) if n%k==0)
                u[i]+=arb(sigma)/phi/radius
        measured=sum(u[i]*sum(kernel[i][j]*u[j] for j in MASKS) for i in MASKS)
        bound=restricted(Q(r),Q(c),Q(1),Q(1),ctx.prec)
        assert bound>=measured
        print('logR,logC',r,c,'finite restricted mass',measured.str(14),'bound',bound.str(14))
