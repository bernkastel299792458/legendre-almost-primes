"""A rigorous, fixed-plan lower bound on any termwise |E|<=1 LCM charge."""
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path
import sys

from flint import arb,ctx
from joint_signed import ball

S5=Path(__file__).resolve().parent.parent/'S5_greaves_end_to_end'
sys.path.insert(0,str(S5))
from main_s5 import weight_params,s5_weight,prime_integral,mesh


@lru_cache(maxsize=1)
def arithmetic(limit):
    phi=list(range(limit+1))
    sigma=[1]*(limit+1)
    sign=[1]*(limit+1)
    for p in range(2,limit+1):
        if phi[p]!=p:
            continue
        for n in range(p,limit+1,p):
            phi[n]-=phi[n]//p
            sigma[n]*=p+1
            sign[n]*=-2
        for n in range(p*p,limit+1,p*p):
            sign[n]=0
    return phi,sigma,sign


def dual(prefix,limit):
    phi,sigma,sign=arithmetic(limit)
    scale=1<<52
    lo=[0]*(prefix+1)
    hi=[0]*(prefix+1)
    gramupper=0
    for j in range(1,prefix+1):
        if sign[j]:
            f=scale*sigma[j]
            lo[j]=f//phi[j]
            hi[j]=(f+phi[j]-1)//phi[j]
            gramupper+=(scale+phi[j]-1)//phi[j]
    numer=0
    for k in range(1,prefix+1):
        if sign[k]>0:
            z=sum(lo[k::k])*k//sigma[k]
        elif sign[k]<0:
            z=(sum(hi[k::k])*k+sigma[k]-1)//sigma[k]
        else:
            continue
        numer+=sign[k]*z*z
    return Q(max(0,numer),gramupper**2)


def run(limit):
    data=json.loads((S5/'repair130.json').read_text(encoding='utf8'))
    tau,a,b,*_=map(Q,data['exponents'])
    U,V,W=weight_params(tau)
    T=Q('.52175')
    n=arb(65).exp().ceil().unique_fmpz()
    assert n is not None
    L=2*arb(n).log()
    assert 130<=L and L<=131
    ell=ball(tau)*L
    print('n=',n,'L=',L.str(30),'prefix limit',limit)
    t=b
    mass=[]
    edges=[b]
    paid_rows=0
    maxprefix=0
    for t1,kind,unusedT in data['rows']:
        t1=Q(t1)
        r=(T/tau-t1)/2
        c=min(t,r,(1-t1)/2)
        prefix=(ball(r)*ell).exp().ceil().unique_fmpz()
        v=arb(0)
        if c==r and prefix is not None and int(prefix)-1<=limit:
            k=int(prefix)-1
            maxprefix=max(maxprefix,k)
            v=ball(dual(k,limit))
            paid_rows+=1
        sub=mesh(t,t1,data['grids'][1])
        for lo,hi in zip(sub,sub[1:]):
            # Sum C(q) q/q, rounded down at both ends of each small cell.
            amp=ball(W-s5_weight(hi,U,V))
            assert amp>=0
            mass.append(amp*v*ell/(2*arb(n))*(ball(lo)*ell).exp())
        edges.extend(sub[1:])
        t=t1
    bound, error=prime_integral(edges,mass,tau*130,False)
    budget=arb('0.062559')
    assert t==U and bound>budget
    print('nonzero-cell candidates',paid_rows,'maximum actual prefix',maxprefix)
    print('normalized absolute LCM charge >=',bound.str(20),'Abel fee',error.str(15),
          'ratio to upper rounded budget .062559 >=',(bound/budget).str(15))


if __name__=='__main__':
    ctx.prec=160
    run(1<<18)
