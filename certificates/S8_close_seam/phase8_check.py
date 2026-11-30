"""Independent exact window tests, periodic obstruction and RH hybrid pilot."""
from fractions import Fraction as Q
from math import gcd, lcm, prod
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'S7_close_to_130'))
from flint import arb,ctx,fmpz
from phase8_kernel import phase_kernel
from phase8_moment import integrated_matrix
from phase8_restricted import restricted
import finite_130


def fact(k):
    return [p for p in range(2,k+1) if k%p==0 and fmpz(p).is_prime()]


def excess(n,h,d):
    return (n*n+h)//d-(n*n)//d-Q(h,d)


def integral_fract(x,d):
    k,r=divmod(x,d)
    return Q(k*d,2)+Q(r*r,2*d)


def smooth_error(n,h,t,d):
    x=n*n
    return (integral_fract(x+t,d)-integral_fract(x,d)
            -integral_fract(x+h+t,d)+integral_fract(x+h,d))/t


def square(R,C,q):
    small=(2,3,5,7)
    ps={k:fact(k) for k in range(1,R)}
    ds=[k for k,p in ps.items() if prod(p)==k and all(v<C for v in p)]
    phi={d:prod(p-1 for p in ps[d]) for d in ds}
    G=sum(Q(1,phi[d]) for d in ds)
    lam={d:(-1)**len(ps[d])*d*sum(Q(1,phi[k]) for k in ds if k%d==0)/G for d in ds}
    beta={}
    for d in ds:
        for e in ds:
            l=lcm(d,e)
            beta[l]=beta.get(l,0)+lam[d]*lam[e]
    assert sum(v/l for l,v in beta.items())==1/G
    total0=sum(abs(b) for b in beta.values())
    total1=sum(l*abs(b) for l,b in beta.items())
    bound=[]
    for power,matrix in [(1,phase_kernel()),(2,integrated_matrix())]:
        groups=[Q(0)]*16
        for d in ds:
            mask=sum(1<<i for i,p in enumerate(small) if d%p==0)
            groups[mask]+=Q(prod(1+p**power for p in ps[d]),phi[d])
        bound.append(sum(a*b*matrix[i][j] for i,a in enumerate(groups)
                         for j,b in enumerate(groups))/G**2)
    mx=ms=Q(0)
    for n in [*range(2,130),10**28+3,10**48-3,10**73+7]:
        t=max(1,n//3)
        e=sum(b*excess(n,2*n,q*l) for l,b in beta.items())
        smooth=sum(b*smooth_error(n,2*n-t,t,q*l) for l,b in beta.items())
        assert abs(e)<=bound[0] and abs(smooth)*4*t/q<=bound[1]
        mx=max(mx,abs(e))
        ms=max(ms,abs(smooth)*4*t/q)
    print('R C q',R,C,q,'l1 and hard group, max |E|',*[float(v) for v in (total0,bound[0],mx)],
          'l1 moment and grouped moment, max 4 t |Ebar|/q',*[float(v) for v in (total1,bound[1],ms)])


def check_restricted():
    # Direct finite class sums, independently counted one k at a time.
    for lr,lc in ((8,7),(11,7),(12,8)):
        r=int(arb(lr).exp().floor().unique_fmpz())
        c=int(arb(lc).exp().floor().unique_fmpz())
        kmax=r
        free=bytearray([1])*(kmax+1)
        flag=bytearray([1])*(kmax+1)
        weights=[1]*(kmax+1)
        den=[1]*(kmax+1)
        for p in range(2,kmax+1):
            if not flag[p]:
                continue
            flag[p*p::p]=bytes(len(flag[p*p::p]))
            if p>c:
                free[p::p]=bytes(len(free[p::p]))
            free[p*p::p*p]=bytes(len(free[p*p::p*p]))
            for d in range(p,kmax+1,p):
                weights[d]*=p*p+1
                den[d]*=p-1
        groups=[arb(0) for _ in range(16)]
        for k in range(1,kmax+1):
            if free[k]:
                mask=sum(1<<i for i,p in enumerate((2,3,5,7)) if k%p==0)
                groups[mask]+=arb(weights[k])/den[k]
        mat=integrated_matrix()
        exact=sum(a*b*arb(mat[i][j].numerator)/mat[i][j].denominator
                  for i,a in enumerate(groups) for j,b in enumerate(groups))*(-arb(4*lr)).exp()
        bound=restricted(Q(lr),Q(lc),Q(1),Q(1),ctx.prec)
        assert exact<bound
        print('restricted actual and cap',lr,lc,exact.str(12),bound.str(12))


def hybrids():
    for L in [130,150,200,250,300,339]:
        N=int((arb(L)/2).exp().ceil().unique_fmpz())
        u=arb(N).log()
        z=arb(4*N+4).log()
        upper=68*(z+18)*(z+4)/(7*(arb(1)/2+(u/3).log()))
        cnt=int(upper.floor().unique_fmpz())
        min_mod=N//(cnt+1)+1
        chain=4*1854*N//(142*10**18-1854)
        offsets=[]
        for n in range(N,N+64):
            x=n*n
            k=x//2+1
            while not fmpz(k).is_prime():
                k+=1
            assert x<2*k<=(x+2*n)
            offsets.append(2*k-x)
        print('L, N, G1 exception upper, minimum period of nonempty superset with this cap,'
              ' G1 full-chain steps lower (floor), max 2p-offset in 64 explicit instances:',
              L,N,cnt,min_mod,chain,max(offsets))


if __name__=='__main__':
    ctx.prec=384
    for R,C,q in [(17,11,13),(37,13,17),(63,19,23)]:
        square(R,C,q)
    check_restricted()
    hybrids()
