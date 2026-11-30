"""Independent exact small-LCM regressions and four finite moment geometries."""
from fractions import Fraction as Q
from math import gcd,lcm
from collections import defaultdict
from pathlib import Path
import sys
from flint import ctx,arb

from joint_signed import ball, signed_cap
from joint_obstacle import arithmetic,dual
from joint_mean import geometry,series,periodic_norms
from joint_lcm_moment import bounds as lcm_bounds, finite_tail
import finite_fourier as finite
import ledger_s5 as ledger


def check(n):
    phi,sigma,sign=arithmetic(1<<18)
    divs=[k for k in range(1,n+1) if sign[k]]
    G=sum(Q(1,phi[k]) for k in divs)
    lam={d:(1 if sign[d]>0 else -1)*d/G*sum(Q(1,phi[k]) for k in divs if k%d==0) for d in divs}
    A=defaultdict(Q)
    for d in divs:
        for e in divs:
            A[lcm(d,e)]+=lam[d]*lam[e]
    norm=sum(abs(v) for v in A.values())
    assert sum(v/k for k,v in A.items())==1/G
    assert dual(n,1<<18)<=sum((1 if sign[m]>0 else -1)*v for m,v in A.items())<=norm
    R=Q(2*n+1,2)
    upper=G**2*norm/R**2
    assert ball(upper)<=signed_cap(ball(R).log())
    print('N',n,'exact coalesced norm * G^2/R^2',float(upper),'LCMs',len(A))
    return A


def check_means(r):
    left,right=130,131
    R=ball(r*left).exp()
    n=int(R.floor().unique_fmpz())
    phi,_,sign=arithmetic(1<<18)
    free=[i for i in range(1,n+1) if sign[i]]
    G=sum(Q(1,phi[k]) for k in free)
    la={i:Q(i)/G*sum(Q(1,phi[k]) for k in free if k%i==0) for i in free}
    old=finite.amplitudes(r,r,left,right,ctx.prec)
    g,d=finite.main.gram(r,r,left)
    den=g*left+d
    norms=periodic_norms(ctx.prec)
    masks=(2,3,5,7)
    checked=0
    for k in free:
        s=sum(1<<i for i,p in enumerate(masks) if k%p==0)
        large=k//gcd(k,210)
        H=ball(Q(large,phi[large]))
        for j in range(6):
            lo=int((R/(1<<(j+1))).floor().unique_fmpz())
            bound=(H*old[j].min(norms[s][j]/den))**2
            total=Q(0)
            for a in range(1,n//k+1):
                if k*a in la and k*a>lo:
                    total+=la[k*a]**2
                assert ball(total)<=a*bound
                checked+=1
    print('dyadic original-axis squared-prefix checks',checked,'R=',R.str(12))


if __name__=='__main__':
    ctx.prec=144
    for n in (6,19,54,107):
        check(n)
    for r in (Q('.018'),Q('.035')):
        R=ball(130*r).exp()
        n=int(R.floor().unique_fmpz())
        A=check(n)
        bound=lcm_bounds(r,r,130,131,ctx.prec)
        w=finite.amplitudes(r,r,130,131,ctx.prec)
        bound=finite_tail(r,130,131,w,bound,arb.pos_inf(),ctx.prec)
        Y=R*R
        cells=0
        for v in bound:
            if Y<1:
                break
            lo=int((Y/2).floor().unique_fmpz())
            hi=int(Y.floor().unique_fmpz())
            moment=sum(x*x for m,x in A.items() if lo<m<=hi)
            assert ball(moment)<=Y*v*v
            Y/=2
            cells+=1
        print('exact rational moments range at L=130, r=',r,'checked dyadic intervals',cells)
        check_means(r)
    r,c,L,Qend=Q('.13'),Q('.12'),400,402
    g,d=finite.main.gram(r,c,L)
    w=finite.amplitudes(r,c,Q(L),Q(Qend),ctx.prec)
    for p,q,phase in finite.POWERS:
        A,B=p+q+phase,p+q+2*phase
        old=series(p,w)*series(q,w)*ledger._j_smooth_gcd(A,B,ctx.prec)
        new=geometry(p,q,phase,w,g*L+d,ctx.prec)
        assert new<=old
        print('p,q,phase',p,q,phase,'new/old certified geometry', (new/old).str(12))
