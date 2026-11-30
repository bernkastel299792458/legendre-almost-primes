"""A self-contained local two-prime-chain certificate for all n <= 2**32."""
from bisect import bisect_right
from math import isqrt

import numpy as np

END = 2**32
FIRST = 2**12


def sieve(limit):
    flags = bytearray(b'\1')*(limit+1)
    flags[:2] = b'\0\0'
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return flags


def prime_chain(lo,hi,base,reach,start,finish):
    """Check that a prime chain brackets [start,finish], every jump <=reach."""
    assert lo % 2 and lo > 1 and lo <= start <= finish < hi
    assert base[0] == 2
    prev = first = None
    max_gap = nodes = 0
    for a in range(lo,hi+1,2**23):
        end = min(hi,a+2**23-1)
        size = (end-a)//2+1
        flags = bytearray(b'\1')*size
        for p0 in base[1:]:
            p = int(p0)
            if p*p > end:
                break
            # a+2*i is a multiple of the odd p iff i is in one class mod p.
            m = max(p*p,((a+p-1)//p)*p)
            if m % 2 == 0:
                m += p
            i = (m-a)//2
            if i<size:
                flags[i::p] = bytes((size-1-i)//p+1)
        hits = np.flatnonzero(np.frombuffer(flags,dtype=np.uint8))
        if not len(hits):
            continue
        p = a+2*int(hits[0])
        if prev is None:
            first = p
        else:
            max_gap = max(max_gap,p-prev)
        if len(hits)>1:
            max_gap = max(max_gap,2*int(np.diff(hits).max()))
        prev = a+2*int(hits[-1])
        nodes += len(hits)
    assert first <= start <= finish < prev and max_gap <= reach, (first,prev,max_gap,reach)
    return nodes,max_gap


def run(end=END):
    if not __debug__:
        raise RuntimeError('Python assertions must be enabled')
    assert FIRST < end <= END
    small=sieve(FIRST**2)
    for n in range(1,FIRST):
        witness = small.find(b'\1',n*n+1,(n+1)**2)
        assert witness>=0
    del small
    # For U up to END the chosen k ranges from 96 to 256. All q needed
    # are <=U/k; enumerate to this maximum (including room for its successor).
    blocks = []
    lo = FIRST
    while lo<end:
        hi = min(2*lo,end)
        k = 96 if hi<=2**16 else 192 if hi<=2**28 else 256
        blocks.append((lo,hi,k))
        lo=hi
    cutoff=max(u//k for _,u,k in blocks)+2048
    ps = np.flatnonzero(np.frombuffer(sieve(cutoff),dtype=np.uint8))
    assert int(ps[-1]) > max(u//k for _,u,k in blocks)
    lodata = []
    for l,u,k in blocks:
        T=k*u
        i = bisect_right(ps,l*l//T)-1
        j = bisect_right(ps,u*u//T)
        assert 0<=i<j<len(ps)
        q=ps[i:j].astype(np.int64)
        gaps=ps[i+1:j+1]-q
        assert T*int(gaps.max())+int(q[-1]) < 2**62
        D=int(((T*gaps+q-1)//q).max())
        lodata.append((l,u,k,T,D,int(gaps.max())))
    max_p=max(T+D+2*k for _,_,k,T,D,_ in lodata)
    primes = np.flatnonzero(np.frombuffer(sieve(isqrt(max_p)),dtype=np.uint8))
    print('prefix direct prime in every square window 1..',FIRST-1,flush=True)
    for l,u,k,T,D,g in lodata:
        r,maxgap = prime_chain(T-2*k+1,T+D+2*k,primes,2*k,T,T+D)
        print('prefix block',l,u,'coarse max gap',g,'fine nprimes/maxgap',r,maxgap,
              'limit',2*k,'span',D,flush=True)
    print('VERIFIED elementary prime-product prefix 1 <= n <=',end,flush=True)
    return end


if __name__=='__main__':
    run()
