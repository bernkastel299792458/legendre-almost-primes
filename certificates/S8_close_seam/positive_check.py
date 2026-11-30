"""Check the uniform log-d recursion on explicit supports and print production caps."""
from fractions import Fraction as Q
from math import isqrt
import numpy as np
from smooth_positive import SCALE, ball, density, density_table, opt


def exact_counts():
    limit=10**6
    primes=np.flatnonzero(np.frombuffer(opt.f.sieve(limit),dtype=np.uint8))
    for z in (7,19,101,1009):
        flags=np.ones(limit+1,dtype=np.bool_)
        flags[:1]=False
        flags[::2]=False
        for p0 in primes[1:]:
            p=int(p0)
            if p>=z:
                flags[p::p]=False
            elif p<=isqrt(limit):
                flags[p*p::p*p]=False
        sums=np.cumsum(flags)
        # Enlarge the prime endpoint by at most one half-natural-log bin.
        j=int((2*ball(z).log()).upper().ceil().unique_fmpz())
        for i in range(28):
            start=int(ball(Q(i,2)).exp().upper().ceil().unique_fmpz())
            if start>limit:
                break
            ys=np.arange(start,limit+1,dtype=np.int64)
            num=density_table(j,40)[i]
            assert np.all(sums[start:]*SCALE<=ys*num)
        print('all integer upper-count inequalities passed, z=',z,'through',limit,flush=True)


if __name__=='__main__':
    exact_counts()
    for L in (150,200,210,220):
        tau,b=Q('.52'),Q('.201')
        T=Q('.5')
        A=ball(opt.s.S5_TAG)
        logz=b*tau*(L+1)
        print(L,'root density',density(ball(T*L)+A.log(),logz).str(9),
              'marked density',density(ball((T-tau*b)*L)+A.log(),logz).str(9))
