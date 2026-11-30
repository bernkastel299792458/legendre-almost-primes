"""Independent rational checks for the smoothing identities and Selberg moment."""
from fractions import Fraction as Q
from math import gcd, lcm, prod
from flint import arb, ctx
from smooth_moment import moment_cap, ball


def factors(n):
    return [p for p in range(2,n+1) if n%p==0 and all(p%d for d in range(2,p))]


def local_moment(radius,cap):
    support={}
    for d in range(1,radius):
        ps=factors(d)
        if prod(ps)==d and all(p<cap for p in ps):
            support[d]=((-1)**len(ps),prod(p-1 for p in ps))
    G=sum(Q(1,f) for _,f in support.values())
    ls={d:Q(sign*d,G)*sum(Q(1,f) for k,(_,f) in support.items() if not k%d)
        for d,(sign,_) in support.items()}
    beta={}
    for d,ld in ls.items():
        for e,le in ls.items():
            m=lcm(d,e)
            beta[m]=beta.get(m,0)+ld*le
    moments=sum(m*abs(x) for m,x in beta.items())*G**2/radius**4
    assert sum(b/m for m,b in beta.items())==1/G
    allpairs=Q(0)
    local=Q(0)
    for u,(_,f) in support.items():
        for v,(_,g) in support.items():
            ps=factors(lcm(u,v))
            allpairs+=Q(prod(1+p*p*(p-2) if gcd(u,v)%p==0 else 1+p*p for p in ps),
                         f*g*radius**4)
            local+=Q(prod(1+p*p for p in factors(u))*prod(1+p*p for p in factors(v)),
                      f*g*radius**4)*prod(Q(1+p*p*(p-2),(1+p*p)**2)
                                         for p in (2,3,5,7) if gcd(u,v)%p==0)
    bound=moment_cap(arb(radius).log())
    assert moments<=allpairs<=local and ball(local)<bound
    print('R,C,support,direct,all-prime upper,four-prime upper,certificate',
          radius,cap,len(ls),float(moments),float(allpairs),float(local),bound.str(12))


def signed_integral(left,right,period,shift):
    # Integrate the (constant between jumps) lattice count directly; no B2 formula.
    lo=(left-shift)//period-1
    hi=(right-shift)//period+1
    terms=Q(0)
    for k in range(lo,hi+1):
        u=max(left,shift+period*k)
        v=min(right,shift+period*(k+1))
        if u<v:
            terms+=(v-u)*k
    return terms


def smoothing_checks():
    total=0
    peak=0
    for period in (1,2,6,10,14,15):
        for x in range(period):
            for h in (7,19,36,51):
                for delta in (Q(1,10),Q(1,5),Q(1,3),Q(1,2)):
                    s,w=h*delta,h*(1-delta)
                    for off in (0,Q(period,2)):
                        a=signed_integral(x+w,x+w+s,period,off)
                        b=signed_integral(x,x+s,period,off)
                        error=abs((a-b)/s-w/period)
                        cap=min(1,Q(period,4*s))
                        assert error<=cap
                        peak=max(peak,error/cap)
                        total+=1
    print('exact trapezoidal discrepancy checks',total,'largest attained fraction of bound',peak)


if __name__=='__main__':
    ctx.prec=128
    smoothing_checks()
    for r,c in ((9,4),(20,20),(36,12),(51,17),(64,64)):
        local_moment(r,c)
