"""Compare the smooth-support ray bounds with exact squarefree counts."""
from math import isqrt
from flint import arb, ctx
from smooth_positive import SCALE, density_table


def check(limit=100000):
    ctx.prec=144
    spf=list(range(limit+1))
    for p in range(2,isqrt(limit)+1):
        if spf[p]!=p:continue
        for n in range(p*p,limit+1,p):
            if spf[n]==n:spf[n]=p
    edges=[1]
    k=1
    while edges[-1]<=limit:
        edges.append(int((arb(k)/2).exp().ceil().unique_fmpz()))
        k+=1
    for j in (3,6,10,15,23,27):
        cutoff=int((arb(j)/2).exp().floor().unique_fmpz())
        caps=density_table(j,len(edges))
        flags=bytearray(limit+1)
        flags[1]=1
        count=0
        i=0
        for n in range(1,limit+1):
            if n==edges[i+1]:i+=1
            if n>1:
                p=spf[n]
                q=n//p
                flags[n]=p!=2 and p<=cutoff and q%p!=0 and flags[q]
            count+=flags[n]
            assert count*SCALE<=caps[i]*n,(n,i,j,count,caps[i])
        print('log z upper',j,'/ 2','z floor',cutoff,'count',count,
              'exact integer endpoint comparisons',limit,'passed')


if __name__=='__main__':
    check()
