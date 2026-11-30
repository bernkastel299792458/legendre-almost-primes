"""Pointwise rough-count bounds on a moving short quotient interval (S9)."""
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import gcd, isqrt
from pathlib import Path
import sys

import numpy as np
if __name__=='__main__':
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'S8_close_seam'))
import smooth_general as gen
from smooth_window import ball
from finite8_blocks import UniformDensity, PRIMES
from finite8_square import counts


@lru_cache(maxsize=12)
def projected_lp(cut):
    """Project the S8 polynomial onto primes <=cut, recompute both count directions."""
    assert cut >= 19
    rows = json.loads((Path(gen.__file__).with_name('finite8_blocks.json')).read_text())
    active = [p for p in PRIMES if p<=cut]
    size = 1<<len(active)
    divisors = [1]
    for p in active:
        divisors += [d*p for d in divisors]
    recs = []
    for B,_,scale,coeff in rows:
        assert scale>0 and B>0
        tariff = 0
        test = [0]*size
        for mask,c in coeff:
            if mask >= size:
                continue
            assert not test[mask]
            test[mask] = c
            d = divisors[mask]
            if c>0:
                tariff += c*counts((B+d-1)//d)[1]
            else:
                tariff += c*counts(B//d)[0]
        for i in range(len(active)):
            bit = 1<<i
            for mask in range(size):
                if mask&bit:
                    test[mask] += test[mask^bit]
        assert test[0]>=scale and min(test)>=0
        k=min(B,tariff//scale)
        assert 0<k<=B
        recs.append((B,k))
    return UniformDensity(recs)


@lru_cache(maxsize=20)
def short_counts(cut, end=200):
    """Exact optima through end for the indicated cut, then certified subadditivity."""
    assert cut>=23 and end<=320
    primes=[p for p in range(13,min(cut,end)+1) if all(p%k for k in range(2,isqrt(p)+1))]
    wheel=2310
    seqs=[sum(1<<j for j in range(end) if gcd(t+j,wheel)==1)
          for t in range(wheel) if gcd(t,wheel)==1]
    erasers={p:[sum(1<<j for j in range(r,end,p)) for r in range(p)] for p in primes}
    tiny=[0]
    for width in range(1,end+1):
        if not width%2:
            tiny.append(tiny[-1])
            continue
        best=tiny[-1]
        high=1<<(width-1)
        keep=(high<<1)-1
        allowed=[[bits for r,bits in enumerate(erasers[p]) if r not in (0,(width-1)%p)] for p in primes]
        def search(bits,i):
            nonlocal best
            count=bits.bit_count()
            if count<=best or best>tiny[-1]:
                return
            if i==len(primes) or primes[i]>count:
                best=count
                return
            children=[]
            for erased in allowed[i]:
                sub=bits&~erased
                if sub==bits:
                    search(bits,i+1)
                    return
                if sub.bit_count()>best:
                    children.append(sub)
            for sub in sorted(children,key=int.bit_count,reverse=True):
                search(sub,i+1)
        for bits in seqs:
            if bits&high:
                search(bits&keep,0)
                if best>tiny[-1]:
                    break
        assert tiny[-1]<=best<=tiny[-1]+1
        tiny.append(best)
    table=gen.short_bound()
    assert table.widths==list(range(1,len(table.caps)+1))
    cap=np.array([0,*table.caps],dtype=np.int64)
    cap[:end+1]=np.minimum(cap[:end+1],tiny)
    for k in range(end+1,len(cap)):
        cap[k]=min(cap[k],int((cap[1:end+1]+cap[k-end:k][::-1]).min()))
    caps=list(map(int,cap))
    assert all(i<=j for i,j in zip(caps,caps[1:]))
    prefix=[0]
    for k in caps[1:]:
        prefix.append(prefix[-1]+k)
    return caps,prefix


@lru_cache(maxsize=64000)
def wheel_density(smooth,tau,L,stop,v,delta):
    assert smooth>=19
    if smooth>=61:
        return gen_wheel(smooth,tau,L,stop,v,delta)
    base=gen.smooth_upper(smooth,gen.wheel.MAX_K,tau,L,stop,v,delta)
    if smooth<23:
        return base
    cut=max(p for p in (23,29,31,37,41,43,47,53,59) if p<=smooth)
    h=ball(2*(1-delta))*ball((Q(1,2)-tau*v)*L).exp()
    low=Q(int((h.lower()*1024).floor().unique_fmpz()),1024)
    return base.min(ball(tau*stop*projected_lp(cut)(low)))


gen_wheel=gen.wheel_density


def integral(caps,prefix,y):
    k=y.__floor__()
    if y==k:
        return prefix[k]
    return prefix[k]+(y-k)*caps[k+1]


def level_density(caps,pre,lo,hi,delta):
    # Evaluate slab in narrow strips. Monotonicity of the translated trapezoid
    # weights at fixed centre gives a directed inequality on each strip.
    cap=None
    while lo < hi:
        h=min(hi,lo+Q(max(1,(lo*256).__floor__()),65536))
        n=caps[((1-delta)*h).__ceil__()]
        if delta:
            diff=integral(caps,pre,h)-integral(caps,pre,(1-2*delta)*h)
            n=min(n,diff/(2*delta*h))
        dens=n/((1-delta)*lo)
        cap=dens if cap is None else max(dens,cap)
        lo=h
    assert cap is not None
    return cap


def local_wheel(smooth,tau,L,stop,u,v,delta):
    base=wheel_density(smooth,tau,L,stop,v,delta)
    if smooth<23:
        return base
    hi=ball(2)*ball((Q(1,2)-tau*u)*stop).exp()
    if hi>=8191:
        return base
    lo=ball(2)*ball((Q(1,2)-tau*v)*L).exp()
    d=65536
    low=Q(int((lo.lower()*d).floor().unique_fmpz()),d)
    high=Q(int((hi.upper()*d).ceil().unique_fmpz()),d)
    cut=max(p for p in (23,29,31,37,41,43,47) if p<=smooth)
    caps,pre=short_counts(cut)
    return base.min(ball(tau*stop*level_density(caps,pre,low,high,delta)))


if __name__=='__main__':
    for cut in (23,31,47,61):
        cap,pre=short_counts(min(47,cut))
        print('cut',cut,'C(40/100/200/1000)',*[cap[k] for k in (40,100,200,1000)],
              'D(H>=878)',projected_lp(cut)(Q(878)),flush=True)

