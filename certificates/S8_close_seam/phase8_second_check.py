"""Check the two-shift discrepancy, the six powers normalization and finite smooth support."""
from fractions import Fraction as Q
from math import prod,lcm
from pathlib import Path
import sys
from flint import arb,ctx
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'S7_close_to_130'))
import finite_130
from phase8_check import fact
from phase8_second import second_matrix, second_moment, cubic_charge


def B3(x,d):
    r=Q(x%d,d)
    return r*(r-Q(1,2))*(r-1)


def averaged(n,h,t1,t2,d):
    def mixed(x):
        return B3(x+t1+t2,d)-B3(x+t1,d)-B3(x+t2,d)+B3(x,d)
    return Q(d*d,6*t1*t2)*(mixed(n*n)-mixed(n*n+h))


def test(R,C,q):
    fs={k:fact(k) for k in range(1,R)}
    ds=[k for k,ps in fs.items() if prod(ps)==k and all(p<C for p in ps)]
    phi={k:prod(p-1 for p in fs[k]) for k in ds}
    G=sum(Q(1,phi[k]) for k in ds)
    lam={d:(-1)**len(fs[d])*d*sum(Q(1,phi[k]) for k in ds if k%d==0)/G for d in ds}
    beta={}
    for d in ds:
        for e in ds:
            l=lcm(d,e)
            beta[l]=beta.get(l,0)+lam[d]*lam[e]
    groups=[Q(0)]*16
    for d in ds:
        mask=sum(1<<i for i,p in enumerate((2,3,5,7)) if d%p==0)
        groups[mask]+=Q(prod(p**3+1 for p in fs[d]),phi[d])
    B=sum(x*y*second_matrix()[i][j] for i,x in enumerate(groups) for j,y in enumerate(groups))/G**2
    sample=Q(0)
    for n in [*range(5,85,2),10**28+3,10**73+7]:
        t1,t2=max(1,n//4),max(1,n//6)
        h=2*n-t1-t2
        S=sum(b*averaged(n,h,t1,t2,q*l) for l,b in beta.items())
        ratio=abs(S)*t1*t2/(q*q*B)
        assert ratio<=1
        sample=max(sample,ratio)
    print('R,C,q, max sampled |E2|/bound',R,C,q,float(sample))


def direct(lr,lc):
    r,c=int(arb(lr).exp().floor().unique_fmpz()),int(arb(lc).exp().floor().unique_fmpz())
    flag=bytearray([1])*(r+1)
    free=bytearray([1])*(r+1)
    nums=[1]*(r+1)
    den=[1]*(r+1)
    for p in range(2,r+1):
        if not flag[p]:continue
        flag[p*p::p]=bytes(len(flag[p*p::p]))
        free[p*p::p*p]=bytes(len(free[p*p::p*p]))
        if p>c: free[p::p]=bytes(len(free[p::p]))
        for k in range(p,r+1,p):
            nums[k]*=p**3+1
            den[k]*=p-1
    u=[arb(0) for _ in range(16)]
    for k in range(1,r+1):
        if free[k]:
            s=sum(1<<i for i,p in enumerate((2,3,5,7)) if k%p==0)
            u[s]+=arb(nums[k])/den[k]
    m=second_matrix()
    check=sum(x*y*arb(m[i][j].numerator)/m[i][j].denominator for i,x in enumerate(u) for j,y in enumerate(u))*(-arb(6*lr)).exp()
    cap=second_moment(Q(lr),Q(lc),Q(1),Q(1),ctx.prec)
    assert check<cap
    print('logR,logC,actual,majorant',lr,lc,check.str(12),cap.str(12))


if __name__=='__main__':
    ctx.prec=160
    for pars in ((17,11,13),(37,13,17),(63,19,23)):
        test(*pars)
    for pars in ((8,7),(11,7),(12,8)):
        direct(*pars)
