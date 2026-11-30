"""Upper rays for odd, squarefree smooth numbers and a finer partial summation."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

import numpy as np
from flint import arb
import smooth_positive as original
from smooth_window import ball

SCALE=original.SCALE
STEP=original.STEP
LIMIT=1<<16


@lru_cache(maxsize=1)
def odd_prefix():
    mask=np.ones(LIMIT+1,dtype=np.int64)
    mask[::2]=0
    for d in range(3,isqrt(LIMIT)+1,2):
        mask[::d**2]=0
    mass=np.cumsum(mask)
    n=np.arange(1,LIMIT+1,dtype=np.int64)
    ratios=(mass[1:]*SCALE+n-1)//n
    return mass,np.maximum.accumulate(ratios[::-1])[::-1]


def sf_tail(logy):
    t=logy if isinstance(logy,arb) else ball(logy)
    return original.up(4/arb.pi()**2+(-t/2).exp()/2+3*(-t).exp()/4)


@lru_cache(maxsize=1024)
def odd_ray(i):
    t=i*STEP
    if t>=12:
        return sf_tail(t)
    lo=ball(t).exp()
    if lo>=LIMIT:
        return sf_tail(t)
    mass,ratios=odd_prefix()
    n=int(lo.floor().unique_fmpz())
    # From lo up to the next integer the count is fixed. At our integer
    # threshold the endpoint is included either way. For later y<=LIMIT
    # the maximum occurs at an integer. The analytic estimate covers y>=LIMIT.
    fixed=original.up(ball(int(mass[n]))/lo)
    suffix=int(ratios[n]) if n<LIMIT else 0
    return max(fixed,suffix,sf_tail(arb(LIMIT).log()))


@lru_cache(maxsize=400)
def density_table(maxj,maxi):
    small=original.small_weights()
    weights=[]
    for j in range(1,maxj+1):
        t=(j-1)*STEP
        upper=j*STEP
        if j<len(small):
            weight=small[j]
        else:
            vals=ball(upper/t).log()+ball(original.opt.s.mertens_pair(t))
            weight=original.up(ball(upper)*vals)
        if weight:
            weights.append((j,weight))
    caps=[SCALE]
    v=[ball(-k*STEP).exp() for k in range(41)]
    layers=[original.up(a-b) for a,b in zip(v,v[1:])]
    tails=list(map(original.up,v))
    for i in range(1,maxi+1):
        stop=min(i,40)
        integ=tails[stop]*caps[0]+sum(layers[j]*caps[i-j-1] for j in range(stop))
        total=min(integ,SCALE**2)+sum(w*caps[max(0,i-j)] for j,w in weights)
        den=i*SCALE
        cap=(2*total+den-1)//den
        odd=original.up((1+ball(-i*STEP).exp())/2)
        caps.append(min(caps[-1],cap,odd,odd_ray(i)))
    return caps


if __name__=='__main__':
    import smooth_general
    old=original.density_table
    for L,ta,aa,bb,dd in [(130,'.515','.068','.196','.23'),(150,'.519','.065','.201','.36'),
                              (200,'.520','.068','.201','.32'),(220,'.520','.064','.200','.32')]:
        args=(*map(Q,(ta,aa,bb)),L,L+1,Q(dd))
        original.density_table=old
        prev=original.candidates(*args)
        original.density_table=density_table
        new=original.candidates(*args)
        print(L,'old',prev[0].str(12),'new',new[0].str(12),'gain',
              (new[0]-prev[0]).str(12),flush=True)
