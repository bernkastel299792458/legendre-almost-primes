"""Uniform short-quotient caps, optionally using published admissible-set computations."""
from fractions import Fraction as Q
from functools import cache
from math import prod
import numpy as np
from finite8_blocks import UniformDensity


@cache
def wheel23():
    # Compute the minimal span of 2..301 consecutive reduced residues for
    # 23#. Two extra 19# periods cover all lookahead, including wraparound.
    P=9699690
    assert P==prod((2,3,5,7,11,13,17,19)) and 25*P<2**31
    flags=np.ones(P,dtype=np.bool_)
    for p in (2,3,5,7,11,13,17,19):
        flags[::p]=False
    base=np.flatnonzero(flags).astype(np.int32)
    stop=300
    spans=np.full(stop,np.iinfo(np.int32).max,dtype=np.int32)
    counted=0
    for j in range(23):
        pts=base+j*P
        pts=pts[pts%23!=0]
        look=base[:2*stop]+(j+1)*P
        look=look[look%23!=0]
        assert len(look)>=stop
        seq=np.concatenate((pts,look[:stop]))
        counted+=len(pts)
        for k in range(1,stop+1):
            spans[k-1]=min(spans[k-1],int((seq[k:k+len(pts)]-pts).min()))
    assert counted==len(base)*22 and np.all(spans[1:]>spans[:-1])
    # In a block of d_k consecutive integers at most k-1 residues fit.
    return [(int(span),i+1) for i,span in enumerate(spans)]


@cache
def bound(use_published=False):
    rows=dict(wheel23())
    if use_published:
        # Gordon-Rodemich, Dense Admissible Sets, sec.3 (1998), rho*(x)<=pi(x)
        # up to 1731. With smooth>=1009 every sifted block here is admissible:
        # small primes are absent and >1009 primes exceed the number of odds.
        max_b=1731
        flags=np.ones(max_b+1,dtype=np.int64)
        flags[:2]=0
        for p in range(2,42):
            if flags[p]:
                flags[p*p::p]=0
        pi=np.cumsum(flags)
        for b in range(2,max_b+1):
            rows[b]=min(rows.get(b,b),int(pi[b]))
        # A selection of exact endpoints from Clark-Jarvis (2001), Table 1.
        # Every item is (integer width of block, exact number).
        for b,k in [(6,2),(26,7),(100,23),(200,42),(300,58),(398,74),(504,90),
                    (600,104),(702,120),(804,134),(878,146),(908,150),
                    (1002,163),(1050,170)]:
            rows[b]=min(rows.get(b,b),k)
    # Close the small bounds under integer subadditivity. For larger widths
    # combine pieces up to this maximum, then apply the suffix lemma.
    end=8192
    vals=np.arange(end+1,dtype=np.int64)
    for b,k in rows.items():
        vals[b]=min(vals[b],k)
    # Every subset of a block is contained in the longer block.
    vals=np.minimum.accumulate(vals[::-1])[::-1].copy()
    for k in range(2,end+1):
        mid=k//2
        vals[k]=min(vals[k],int((vals[1:mid+1]+vals[k-mid:k][::-1]).min()))
    return UniformDensity([(b,int(vals[b])) for b in range(1,end+1)])


if __name__=='__main__':
    for b in (40,100,300,600,877,1000,1500,2237,5000):
        print('H>=',b,'wheel23, published',float(bound()(Q(b))),float(bound(True)(Q(b))),flush=True)
