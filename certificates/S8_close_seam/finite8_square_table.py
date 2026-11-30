"""Integer reconstruction of wheel/Selberg interval envelopes for the S8 ledger."""
import argparse
from bisect import bisect_left
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import isqrt
from pathlib import Path

import numpy as np
from finite8_square import W, SCALE, geometry, support
from finite8_blocks import UniformDensity

HERE=Path(__file__).resolve().parent
DEFAULT=HERE/'finite8_square_table.json'
SMOOTH=1009
RADII=(27,36,50,70,95,130,180,250,350,500,700,950,1300,1800,2400,3200,4500,
       6400,9000,12500)


@lru_cache(maxsize=8)
def square(r,smooth=SMOOTH):
    ds,phi,sigma,sign,_,_,div=support(r,smooth)
    # The chosen coefficients are arbitrary integers after rounding. The
    # quotient of the rounded square by SCALE**2 majorizes rough integers.
    mass=(r-sigma).clip(min=0)*((1<<30)//phi)
    norm=sum(map(int,mass))
    assert 0<norm<2**62
    num=mass@div
    lam=np.array([int(s)*(SCALE*int(d)*int(n)+norm//2)//norm
                  for s,d,n in zip(sign,ds,num)],dtype=np.int64)
    assert lam[0]==SCALE
    active=lam!=0
    ds,lam=ds[active],lam[active]
    ls,index=np.unique(np.lcm.outer(ds,ds).ravel(),return_inverse=True)
    total=sum(abs(int(a)) for a in lam)**2
    assert total<2**62
    beta=np.zeros(len(ls),dtype=np.int64)
    np.add.at(beta,index.ravel(),(lam[:,None]*lam).ravel())
    keep=beta!=0
    return ls[keep],beta[keep]


def cap(B,r,smooth=SMOOTH):
    """Verify the actual merged coefficients and integer upper/lower counts."""
    lo,hi,v,dis=geometry()
    phi=v.numerator*(W//v.denominator)
    osc=dis.numerator*(W//dis.denominator)
    assert W%v.denominator==W%dis.denominator==0 and B*phi+osc<2**62
    ds,beta=square(r,smooth)
    # beta >= 0 uses ceil(B/d); beta < 0 uses floor(B/d).
    k=(B+np.where(beta>0,ds-1,0))//ds
    lower=np.maximum(-((osc-phi*k)//W),np.searchsorted(hi,k,side='right')-1)
    upper=(phi*k+osc)//W
    upper=np.where(k<=lo[-1],np.minimum(upper,np.searchsorted(lo,k)),upper)
    counts=np.where(beta>0,upper,lower)
    # Products are bounded by bucketed maxima before summing with int64.
    # The exceptional largest coefficients are then handled by Python ints.
    top=0
    while len(beta):
        cut=(ds<8*ds[0])
        coeff=beta[cut]
        toll=counts[cut]
        if int(np.abs(coeff).max())*int(np.abs(toll).max())*len(coeff)<2**62:
            top+=int(coeff@toll)
        else:
            top+=sum(int(a)*int(b) for a,b in zip(coeff,toll))
        ds,beta,counts=ds[~cut],beta[~cut],counts[~cut]
    assert top>=0
    return top//SCALE**2


def generate(path,maximum,step):
    rows=[]
    B=80
    while True:
        i=min(len(RADII)-1,bisect_left(RADII,isqrt(B)))
        rs=RADII[max(0,i-1):min(len(RADII),i+2)]
        k,r=min((cap(B,r),r) for r in rs)
        rows.append([B,k,r])
        if len(rows)%100==0 or B==maximum:
            print('verified square blocks',len(rows),'B',B,'K/B',k/B,flush=True)
        if B==maximum:
            break
        B=min(maximum,B+max(1,B//step))
    path.write_text(json.dumps(rows,separators=(',',':')),encoding='utf8')
    return rows


def verify(rows,smooth=SMOOTH):
    prev=0
    for B,k,r in rows:
        assert B>prev and r in RADII
        assert cap(B,r,smooth)==k and 0<k<=B
        prev=B
    return UniformDensity(rows)


@lru_cache(maxsize=1)
def load(path=DEFAULT):
    """The returned callable maps an exact lower bound H0 to a density cap."""
    return verify(json.loads(Path(path).read_text(encoding='utf8')))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--generate',action='store_true')
    p.add_argument('--maximum',type=int,default=10**10)
    p.add_argument('--step-denominator',type=int,default=50)
    p.add_argument('--table',type=Path,default=DEFAULT)
    args=p.parse_args()
    if args.generate:
        rows=generate(args.table,args.maximum,args.step_denominator)
        density=UniformDensity(rows)
    else:
        density=load(args.table)
    for k in (1000,3000,10000,30000,100000,300000,10**6,10**7,10**8,10**9,10**10):
        print('H>=',k,'density<=',float(density(Q(k))),flush=True)
