"""Generate or independently check a table of translated interval count bounds."""
import argparse
from bisect import bisect_left
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import prod
from pathlib import Path

import numpy as np

WHEEL = 9699690
PRIMES = (23,29,31,37,41,43,47,53,59,61)
ROOT = Path(__file__).resolve().parent


def generate(maximum, denominator, out):
    from finite8_lp import lp
    rows=[]
    B=32
    while True:
        rows.append(lp(B,WHEEL,len(PRIMES),B,freeze=True))
        if len(rows)%40==0 or B==maximum:
            print('blocks',len(rows),'B',B,'K',rows[-1][1],flush=True)
        if B==maximum:
            break
        B=min(maximum,B+max(1,B//denominator))
    out.write_text(json.dumps(rows,separators=(',',':')),encoding='utf8')


def verify(rows):
    pset=(2,3,5,7,11,13,17,19)
    assert prod(pset)==WHEEL
    wheel=np.ones(WHEEL,dtype=np.int8)
    for p in pset:
        wheel[::p]=0
    prefix=np.concatenate((np.zeros(1,dtype=np.int32),np.tile(wheel,2).cumsum(dtype=np.int32)))
    assert len(prefix)==2*WHEEL+1 and 2*WHEEL<2**31
    @lru_cache(maxsize=None)
    def extreme(length,upper):
        q,r=divmod(length,WHEEL)
        dif=prefix[r:r+WHEEL]-prefix[:WHEEL]
        return q*int(prefix[WHEEL])+int(dif.max() if upper else dif.min())
    divisors=[prod(p for i,p in enumerate(PRIMES) if (mask>>i)&1)
              for mask in range(1<<len(PRIMES))]
    prev=0
    for B,K,D,weights in rows:
        assert B>prev and 0<K<=B and D>0
        prev=B
        tariff=0
        test=[0]*len(divisors)
        for mask,a in weights:
            assert 0<=mask<len(test) and a and not test[mask]
            test[mask]=a
            d=divisors[mask]
            width=(B+d-1)//d if a>0 else B//d
            tariff+=a*extreme(width,a>0)
        assert tariff//D==K
        for i in range(len(PRIMES)):
            bit=1<<i
            for m in range(len(test)):
                if m&bit:
                    test[m]+=test[m^bit]
        assert test[0]>=D and min(test[1:])>=0


class UniformDensity:
    """Upper bound for all real H >= h0, from verified (B,K) rows."""
    def __init__(self,rows):
        self.widths=[r[0] for r in rows]
        self.caps=[r[1] for r in rows]
        assert len(rows)>=2 and self.widths==sorted(set(self.widths))
        # Every block above the cut partitions into pieces between floor(Bmax/2)
        # and Bmax. The envelope here is for integer lengths of such pieces.
        z=self.widths[-1]
        sizes=[0]+self.widths[:-1]
        tail=max(Q(k,max(z//2,small+1)) for k,large,small in zip(self.caps,self.widths,sizes)
                 if large>=z//2)
        self.suffix=[Q(0)]*(len(rows)+1)
        self.suffix[-1]=tail*(1+Q(1,z))
        for i in range(len(rows)-1,0,-1):
            self.suffix[i]=max(self.suffix[i+1],Q(self.caps[i],self.widths[i-1]))

    def __call__(self,h0):
        assert h0>0
        i=bisect_left(self.widths,h0)
        if i==len(self.widths):
            return self.suffix[i]
        return max(Q(self.caps[i])/h0,self.suffix[i+1])


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--generate',action='store_true')
    ap.add_argument('--maximum',type=int,default=100000)
    ap.add_argument('--step-denominator',type=int,default=40)
    ap.add_argument('--table',type=Path,default=ROOT/'finite8_blocks.json')
    a=ap.parse_args()
    if a.generate:
        generate(a.maximum,a.step_denominator,a.table)
    rows=json.loads(a.table.read_text())
    verify(rows)
    print('VERIFIED',len(rows),'translated interval LP bounds, largest B',rows[-1][0])
    bound=UniformDensity(rows)
    for B in [100,300,877,2237,5000,23228,50000,100000]:
        print('H>=',B,'density<=',bound(Q(B)),float(bound(Q(B))))
