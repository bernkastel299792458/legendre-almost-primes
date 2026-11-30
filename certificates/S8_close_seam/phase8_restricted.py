"""Remove k with P+(k)>=C from the integrated small-prime moment, C<R<=C^2."""
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd,prod
from flint import arb,ctx
from phase8_moment import integrated_matrix, ball, PRIMES, MASKS


@lru_cache(maxsize=2)
def constants(prec):
    limit = 1 << 16
    scale = 1 << 16
    density = Q(48,210)
    dev = []
    count = 0
    for j in range(1,211):
        dev.append(count-j*density)
        count += int(gcd(j,210)==1)
        dev.append(count-j*density)
    osc = max(dev)-min(dev)
    assert osc>0
    alpha = Q(1,4)
    h1,ha=arb(1),arb(1)
    cutoff=10080
    flag = bytearray([1])*(limit+1)
    num,den=[1]*(limit+1),[1]*(limit+1)
    free=bytearray([1])*(limit+1)
    for p in range(2,limit+1):
        if not flag[p]:
            continue
        flag[p*p::p]=bytes(len(flag[p*p::p]))
        free[p*p::p*p]=bytes(len(free[p*p::p*p]))
        if p in PRIMES:
            free[::p]=bytes(len(free[::p]))
            continue
        for k in range(p,limit+1,p):
            num[k] *= p*p+1
            den[k] *= p-1
        if p<=cutoff:
            cp=ball(Q(p+1,p*(p-1)))
            h1*=1+cp/p
            ha*=1+cp/arb(p).root(4)
    tail=1+arb(2)/cutoff
    a=ball(density)*h1*(tail/cutoff).exp()/2
    b=ball(osc)*ha*(4*tail/arb(cutoff).root(4)).exp()
    # Lower over y>u on each dyadic bin uses j<y<=j+1.
    # Upper over y>=u uses j<=y<j+1 and includes j even if y=j.
    mini,maxi=[Q(2)]*16,[Q(0)]*16
    below,above=0,0
    moment_scale=1<<40
    inverse=[0]*limit
    massup=[0]*limit
    for j in range(1,limit):
        if free[j]:
            below+=scale*num[j]//den[j]
            above+=(scale*num[j]+den[j]-1)//den[j]
        inverse[j]=inverse[j-1]+(moment_scale*num[j]//(den[j]*j*j) if free[j] else 0)
        massup[j]=above
        i=j.bit_length()-1
        mini[i]=min(mini[i],Q(below,scale*(j+1)**2))
        maxi[i]=max(maxi[i],Q(above,scale*j*j))
    # Adding prime-square multiples with p>=11 overcounts their removal.
    low=Q(3,7)*density-osc*Q(257,65536)
    assert low>0
    rest_incs=[]
    prev=Q(0)
    for k in range(8):
        bnd=limit<<k
        next_v=max(prev,low-Q(above,scale*bnd*bnd))
        if next_v>prev:
            rest_incs.append((arb(bnd).log(),ball(next_v-prev)))
            prev=next_v
    high=a+b*arb(limit)**ball(alpha-1)
    lower=[low]
    upper=[high]
    for lo,hi in reversed(list(zip(mini,maxi))):
        low=min(lo,low)
        high=high.max(ball(hi))
        lower.append(low)
        upper.append(high)
    lower.reverse()
    upper.reverse()
    increments = []
    prev = Q(0)
    for i,v in enumerate(lower):
        if v>prev:
            increments.append((arb(1<<i).log(),ball(v-prev)))
            prev=v
    rows=[]
    for s in MASKS:
        m=prod(p for i,p in enumerate(PRIMES) if s>>i & 1)
        factor=prod(Q(p*p+1,p-1) for i,p in enumerate(PRIMES) if s>>i & 1)
        rows.append((arb(m).log(),ball(Q(factor,m*m))))
    return (a,b,rows,increments,[(arb(1<<i).log(),v) for i,v in enumerate(upper)],
            [[ball(v) for v in row] for row in integrated_matrix()],
            inverse,massup,rest_incs)


def prime_lower(ly,lhi,logc,err,inverse,massup):
    # For i<Y/C actual p cutoff B=Y/i. Partial summation yields
    # sum_{C<=p<B} p/B^2 >= (1-C^2/B^2)/(2 log B)-E(log C).
    limit=len(inverse)-1
    log_cut=ly-logc
    if log_cut<=0:
        return arb(0)
    top=limit if log_cut>arb(limit).log() else int(log_cut.exp().lower().floor().unique_fmpz())
    if top<1:
        return arb(0)
    coeff=(-2*log_cut).exp()
    z=arb(0)
    low=1
    for bound in (1,7,63,511,4095,limit):
        hi=min(top,bound)
        if hi<low:
            break
        rate=1/(2*(lhi-arb(low).log()))
        if rate>err:
            h=arb(inverse[hi]-inverse[low-1])/(1<<40)
            b=arb(massup[hi]-massup[low-1])/(1<<16)
            z+=((rate-err)*h-rate*coeff*b).max(0)
        low=hi+1
    return z


@lru_cache(maxsize=65536)
def restricted(r,c,ell,top,prec):
    """Whole-slab first moment. Call only with c*ell>=7 and c<r<=2*c."""
    from main_s5 import mertens_pair
    assert c*ell>=7 and c<r<=2*c and ell<=top and ctx.prec==prec
    a,b,rows,incs,upper,matrix,inverse,massup,rest_incs=constants(prec)
    err=ball(mertens_pair(c*ell))
    cls=[]
    for lm,factor in rows:
        ly=ball(r*ell)-lm
        lhi=ball(r*top)-lm
        hi=a+b*(-3*ly/4).exp()
        if lhi<arb(len(massup)-1).log():
            j=int(lhi.exp().upper().floor().unique_fmpz())
            hi=hi.min(arb(massup[j])/(1<<16)*(-2*ly).exp())
        if ly<upper[-1][0]:
            for bound,val in reversed(upper):
                if ly>=bound:
                    hi=hi.min(val)
                    break
        deduct=arb(0)
        for lcut,inc in incs:
            rat=(ly-lcut)/ball(c*ell)
            if rat>1:
                deduct += inc*(rat.log()-err).max(0)
        other=prime_lower(ly,lhi,ball(c*ell),err,inverse,massup)
        for lcut,inc in rest_incs:
            rat=(ly-lcut)/ball(c*ell)
            if rat>1:
                other+=inc*(rat.log()-err).max(0)
        deduct=deduct.max(other)
        v=factor*(hi-deduct)
        assert v>=0
        if ball(r*top)<=lm:
            v=arb(0)
        cls.append(v)
    return sum(x*sum(matrix[i][j]*y for j,y in enumerate(cls)) for i,x in enumerate(cls))
