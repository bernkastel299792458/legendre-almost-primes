"""Exact maximal number of admissible offsets in B consecutive integers."""
from functools import lru_cache
from math import gcd, isqrt
import sys


@lru_cache(maxsize=None)
def exact(end=100):
    assert 1<=end<=600
    w=2310
    primes=[p for p in range(13,end+1) if all(p%i for i in range(2,isqrt(p)+1))]
    base=[sum(1<<j for j in range(end) if gcd(t+j,w)==1)
          for t in range(w) if gcd(t,w)==1]
    marks={p:[sum(1<<j for j in range(r,end,p)) for r in range(p)] for p in primes}
    caps=[0]
    for B in range(1,end+1):
        if B%2==0:
            # If both endpoints occur they occupy both classes modulo 2.
            caps.append(caps[-1])
            continue
        limits=(1<<B)-1
        best=caps[-1]
        high=1<<(B-1)
        # An improvement over the preceding width must retain both endpoints.
        allowed=[tuple(group for r,group in enumerate(marks[p]) if r not in (0,(B-1)%p))
                 for p in primes]
        def search(bits,i):
            nonlocal best
            size=bits.bit_count()
            if size<=best or best>caps[-1]:
                return
            if i==len(primes) or primes[i]>size:
                best=size
                return
            p=primes[i]
            residuals=[]
            for erased in allowed[i]:
                s=bits&~erased
                if s==bits:
                    # No removal by choosing this residue. Every other branch
                    # is a subset, hence cannot improve the largest completion.
                    search(bits,i+1)
                    return
                if s.bit_count()>best:
                    residuals.append(s)
            residuals.sort(key=int.bit_count,reverse=True)
            for s in residuals:
                search(s,i+1)
        for seq in base:
            # Translate the first survivor to position 0. It is retained at
            # every later prime by allowing only nonzero erased residues.
            if seq&high:
                search(seq&limits,0)
                if best>caps[-1]:
                    break
        assert best<=caps[-1]+1
        caps.append(best)
    return tuple(caps)


if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 100
    a=exact(n)
    print('Bmax',n,'C(Bmax)',a[-1])
    print('C(0..Bmax)',a)
