"""Finite independent checks of the S5 q by lcm bound and its dyadic weights."""
from collections import defaultdict
from fractions import Fraction as F
from math import gcd,lcm
from flint import arb,ctx
from ledger_s5 import _jb,_j_divmoment,_j_weight_series,_j_divprofiles


def moment_test():
    limit=8192
    omega=[0]*(limit+1)
    for p in range(2,limit+1):
        if omega[p]==0:
            for k in range(p,limit+1,p):
                omega[k]+=1
    total=0
    # For B <= exp(y), the same Rankin estimate bounds the sum through B by B*F(y).
    for i in range(1,limit+1):
        total+=9**omega[i]
        y=(arb(i).log()*32).upper().ceil().unique_fmpz()
        # Use y>=1/32 at i=1; the moment routine accepts 2*r*L=y.
        y=F(max(1,int(y)),32)
        v=_j_divmoment(y/2,1,ctx.prec)
        assert total < arb(i)*v**2
    print('Rankin and polynomial at 8192 integer prefixes passed.')


def selberg_test():
    for u in (F(8,3),F(7,2),F(9,2)):
        radius=_jb(u).exp()
        rng=range(1,int(radius.floor().unique_fmpz())+1)
        phi=list(range(len(rng)+1))
        mu=[1]*len(phi)
        for p in range(2,len(phi)):
            if phi[p]==p:
                for i in range(p,len(phi),p):
                    phi[i]-=phi[i]//p
                    mu[i]=-mu[i]
                for i in range(p*p,len(phi),p*p):
                    mu[i]=0
        support=[d for d in rng if mu[d]]
        G=sum(F(1,phi[d]) for d in support)
        lam={d:d*sum(F(mu[k//d]*mu[k],phi[k]) for k in support if k%d==0)/G for d in support}
        gamma=defaultdict(F)
        count=defaultdict(int)
        for d,ld in lam.items():
            for e,le in lam.items():
                h=lcm(d,e)
                gamma[h]+=ld*le
                count[h]+=1
        assert sum(gamma.values())==sum(lam.values())**2
        assert sum(x/d for d,x in gamma.items())==1/G
        w=_j_weight_series(u,u,1,ctx.prec)
        profiles,M=_j_divprofiles(u,1,ctx.prec)
        high=radius**2
        j=0
        while high>=1:
            cutoff=high/2
            entries=[(d,k) for d,k in gamma.items() if d>cutoff and d<=high]
            sq=sum((val*val for _,val in entries),F(0))
            W=w[j] if j<12 else arb(1)
            assert _jb(sq)<=high*(W**2*M)**2
            mj=profiles[j] if j<len(profiles) else M
            assert _jb(sq)<=high*(W**2*mj)**2
            # Replace both coefficients by one; there is no cancellation.
            assert sum(count[h]**2 for h,_ in entries)<=high*mj**2
            for h,k in entries:
                for d,ld in lam.items():
                    if h%d: continue
                    if any(lcm(d,e)==h for e in lam):
                        assert abs(_jb(ld))<=W
            high=cutoff
            j+=1
        print('log R',u,'lcm coefficients',len(gamma),'dyadic cells',j,
              'exact Gram, gcd-sensitive envelopes for both Selberg and unsigned counts passed.')


def run():
    ctx.prec=160
    moment_test()
    selberg_test()


if __name__=='__main__':
    run()
