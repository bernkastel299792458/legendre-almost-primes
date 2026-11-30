"""Second primitive of the four-prime window discrepancy and its weighted moment."""
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd,prod
from flint import arb,ctx
from phase8_moment import PRIMES,MASKS,ball

# A lattice with no grouped primes has 4 osc(P2) = 1/(9 sqrt(3)) < 1/15.
UNIT=Q(1,15)


@lru_cache(None)
def cubic_charge(xor,both):
    local=[(p,-p if xor>>i&1 else p*(p-2)) for i,p in enumerate(PRIMES) if (xor|both)>>i&1]
    w=prod(p for p,c in local)
    mu=Q(prod(Q(p+c,p) for p,c in local))
    d=[Q(0)]
    for i in range(1,w+1):
        d.append(d[-1]-mu+prod(1+c for p,c in local if i%p==0))
    assert d[-1]==0
    center=sum(d[:-1])/w
    p0=[Q(0)]
    for v in d[:-1]:
        p0.append(p0[-1]+v-center)
    assert p0[-1]==0
    slopes=[v-center+mu/2 for v in d[:-1]]
    pbar=sum(v+a/2-mu/6 for v,a in zip(p0,slopes))/w
    base=Q(0)
    lo=hi=Q(0)
    parts=8
    step=Q(1,parts)
    for v,a in zip(p0,slopes):
        f=v-pbar
        for j in range(parts):
            t=Q(j,parts)
            y=base+t*(f+t*(a/2-t*mu/6))
            dy=f+t*(a-t*mu/2)
            d2=a-mu*t
            # Bernstein coefficients of a cubic on this subinterval.
            b0=y
            b1=y+dy*step/3
            b2=y+2*dy*step/3+d2*step*step/6
            b3=y+dy*step+d2*step*step/2-mu*step**3/6
            lo=min(lo,b0,b1,b2,b3)
            hi=max(hi,b0,b1,b2,b3)
        base+=f+a/2-mu/6
    assert base==0
    old=UNIT*prod(1+p*p*abs(c) for p,c in local)
    return min(4*(hi-lo),old)


@lru_cache(None)
def second_matrix():
    scale=[prod(p**3+1 for i,p in enumerate(PRIMES) if m>>i&1) for m in MASKS]
    return [[cubic_charge(s^t,s&t)/(scale[s]*scale[t]) for t in MASKS] for s in MASKS]


@lru_cache(maxsize=4)
def data(prec):
    limit=1<<16
    scale=1<<24
    scaleh=1<<40
    density=Q(48,210)
    count=0
    deviation=[Q(0)]
    for i in range(1,211):
        deviation.append(count-density*i)
        count+=int(gcd(i,210)==1)
        deviation.append(count-density*i)
    osc=max(deviation)-min(deviation)
    cutoff=10080
    h1,ha=arb(1),arb(1)
    flags=bytearray([1])*(limit+1)
    free=bytearray([1])*(limit+1)
    nums,dens=[1]*(limit+1),[1]*(limit+1)
    for p in range(2,limit+1):
        if not flags[p]:
            continue
        flags[p*p::p]=bytes(len(flags[p*p::p]))
        free[p*p::p*p]=bytes(len(free[p*p::p*p]))
        if p in PRIMES:
            free[::p]=bytes(len(free[::p]))
            continue
        for k in range(p,limit+1,p):
            nums[k]*=p**3+1
            dens[k]*=p-1
        if p<=cutoff:
            cp=ball(Q(p*p+1,p*p*(p-1)))
            h1*=1+cp/p
            ha*=1+cp/arb(p).root(4)
    tail=1+arb(2)/cutoff
    base=ball(density)*h1*(tail/cutoff).exp()/3
    tailcoef=ball(osc)*ha*(4*tail/arb(cutoff).root(4)).exp()
    above=[0]*limit
    inverse=[0]*limit
    bins=[Q(0)]*16
    for k in range(1,limit):
        above[k]=above[k-1]
        inverse[k]=inverse[k-1]
        if free[k]:
            above[k]+=(scale*nums[k]+dens[k]-1)//dens[k]
            inverse[k]+=scaleh*nums[k]//(dens[k]*k**3)
        i=k.bit_length()-1
        bins[i]=max(bins[i],Q(above[k],scale*k**3))
    u=base+tailcoef*arb(limit)**ball(Q(-3,4))
    prev=[u]
    for v in reversed(bins):
        u=u.max(ball(v))
        prev.append(u)
    bounds=[(arb(1<<i).log(),v) for i,v in enumerate(reversed(prev))]
    lower=Q(2,7)*density-osc*Q(257,65536)
    incs=[]
    last=Q(0)
    for k in range(8):
        b=limit<<k
        nxt=max(last,lower-Q(above[-1],scale*b**3))
        if nxt>last:
            incs.append((arb(b).log(),ball(nxt-last)))
            last=nxt
    rows=[]
    for s in MASKS:
        m=prod(p for i,p in enumerate(PRIMES) if s>>i&1)
        f=prod(Q(p**3+1,p-1) for i,p in enumerate(PRIMES) if s>>i&1)
        rows.append((arb(m).log(),ball(f/m**3) if isinstance(f,Q) else ball(Q(f,m**3))))
    return (base,tailcoef,rows,bounds,incs,above,inverse,[[ball(v) for v in row] for row in second_matrix()])


@lru_cache(maxsize=160000)
def second_moment(r,c,ell,top,prec):
    from main_s5 import mertens_pair
    assert 0<c<=r
    c=max(c,r/2)
    use_cut=c<r and c*ell>=7
    err=ball(mertens_pair(c*ell)) if use_cut else arb(0)
    a,b,rows,bounds,incs,above,inverse,matrix=data(prec)
    total=[]
    for lm,weight in rows:
        ly,hy=ball(r*ell)-lm,ball(r*top)-lm
        if hy<=0:
            total.append(arb(0))
            continue
        ub=a+b*(-3*ly/4).exp()
        if ly<bounds[-1][0]:
            for pos,val in reversed(bounds):
                if ly>=pos:
                    ub=ub.min(val)
                    break
        if hy<arb(len(above)-1).log():
            j=int(hy.exp().upper().floor().unique_fmpz())
            ub=ub.min(arb(above[j])/(1<<24)*(-3*ly).exp())
        local=arb(0)
        cut=ly-ball(c*ell)
        if use_cut and cut>0:
            limit=len(above)-1
            topi=limit if cut>arb(limit).log() else int(cut.exp().lower().floor().unique_fmpz())
            coeff=(-3*cut).exp()
            low=1
            for bound in (1,7,63,511,4095,limit):
                hi=min(topi,bound)
                if hi<low:
                    break
                rate=1/(3*(hy-arb(low).log()))
                if rate>err:
                    h=arb(inverse[hi]-inverse[low-1])/(1<<40)
                    m=arb(above[hi]-above[low-1])/(1<<24)
                    local+=((rate-err)*h-rate*coeff*m).max(0)
                low=hi+1
            for cuti,inc in incs:
                rat=(ly-cuti)/ball(c*ell)
                if rat>1:
                    local+=inc*(rat.log()-err).max(0)
        val=weight*(ub-local)
        assert val>=0
        total.append(val)
    return sum(x*sum(y*matrix[i][j] for j,y in enumerate(total)) for i,x in enumerate(total))


if __name__=='__main__':
    from pathlib import Path
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'S5_greaves_end_to_end'))
    ctx.prec=144
    print('unit charge',cubic_charge(0,0),'2 only',cubic_charge(1,0))
    for x,c in ((5,5),(10,7),(13,7),(20,10),(35,18),(65,33),(80,60)):
        print(x,c,second_moment(Q(x),Q(c),Q(1),Q(1),ctx.prec))
