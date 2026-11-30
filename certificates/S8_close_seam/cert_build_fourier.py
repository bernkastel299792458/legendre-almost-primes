"""Bounds for absolutely convergent Fourier series of a translated average of window counts."""
from functools import lru_cache
from fractions import Fraction as Q
from flint import arb,ctx
from finite_fourier import factor,odd_rosser,select
from main_s5 import ball
HALF=Q(1,2)
def peak(e,L,stop):
    return ball(e*(stop if e>=0 else L)).exp()

def integration_weights(rho,stop):
    # rho=M_max/(pi*delta*h); high-frequency averaging introduces M_max/(pi*k*delta*h).
    assert rho>0
    m=max(1,int(rho.upper().floor().unique_fmpz()))
    K=arb(m); pi=arb.pi()
    def terms(a):
        if not a:mass=1+K.log()
        else:mass=1+(K**ball(a)-1)/ball(a)
        if m==1:mass=mass.min(rho)
        tail=rho*K**ball(a-1)/ball(1-a)
        return mass/pi,tail/pi
    l,u=terms(Q(0))
    B=3/pi
    A=4+B*(stop+(34*K).log())
    odd=(l+u)*A.sqrt()+u*B/(2*A.sqrt())
    return l+u,sum(terms(-HALF)),sum(terms(Q(1,4))),odd

@lru_cache(maxsize=48000)
def square(t,t1,r,c,L,stop,delta):
    mode,old,k,_,pieces=select(t,t1,r,c,L,stop)
    wf,wn,wp=factor(k,ctx.prec)
    rho=peak(t1+2*r-HALF,L,stop)/(2*arb.pi()*ball(delta))
    W,N,P,_=integration_weights(rho,stop)
    W=W.min((2+(ball(4*(1-delta)/delta)).log())/arb.pi())
    P=P.min(cusp_uniform(rho,delta)*cusp_ratio(mode,t,t1,r,c,L,stop))
    val=(pieces[1]+pieces[2])*W/wf+pieces[3]*N/wn+pieces[4]*P/wp
    return val.min(old)

@lru_cache(maxsize=48000)
def odd(t,t1,sigma,L,stop,delta):
    old,k,_,p,direction=odd_rosser(t,t1,sigma,L,stop,ctx.prec)
    wf,wn,wp=factor(k,ctx.prec)
    rho=ball(Q(10331,100000))*peak(t1+sigma-HALF,L,stop)/(arb.pi()*ball(delta))
    W,N,P,O=integration_weights(rho,stop)
    poisson=4+3/arb.pi()*(stop+arb(34*k).log())
    universal=(2+ball(4*(1-delta)/delta).log())/arb.pi()
    W=W.min(universal)
    K=max(1,int(rho.upper().ceil().unique_fmpz()))
    ak=4+3/arb.pi()*(stop+arb(34*K).log())
    O=O.min(universal*ak.sqrt()+3/(arb.pi()**2*ak.sqrt()))
    count=1+int((ball((t1-t)*stop)/arb(2).log()).upper().floor().unique_fmpz())
    pq,pd=(Q(1,4),Q(3,4)) if direction=="q-outer" else (Q(3,4),Q(1,4))
    def geometry(e):
        z=arb(2)**ball(-pq-e)
        return (1-z**count)/(1-z)/(1-arb(2)**ball(-pd-e))
    P=P.min(cusp_uniform(rho,delta)*geometry(Q(1,4))/geometry(0))
    return (p[1]*W/wf+p[2]*O/(wf*poisson.sqrt())+p[3]*N/wn+p[4]*P/wp+p[5]).min(old)

@lru_cache(maxsize=32768)
def cusp_ratio(mode,t,t1,r,c,L,stop):
    """Ratio of the same positive stationary box majorant after multiplication by (m/Mmax)^(1/4)."""
    from finite_fourier import amplitudes
    import main_s5 as main
    import ledger_s5 as ledger
    from joint_mean import series,probabilities,periodic_norms
    from joint_lcm_moment import bounds,finite_tail
    a=Q(1,4); p=Q(1,4); q=Q(3,4)
    prec=ctx.prec
    g,d=main.gram(r,c,L);den=g*ball(L)+d
    weights=amplitudes(r,c,L,stop,prec)
    def ge(extra):
        pp,qq=p+extra,q+extra
        A,B=p+q+a+extra,p+q+2*a
        h=ledger._j_smooth_gcd(A,B,prec)
        probs,gain1,gain2=probabilities(A,B,prec)
        op,oq=series(pp,weights),series(qq,weights)
        res=arb(0);reson=ball(Q(15,8)).sqrt()
        for mask,row in enumerate(periodic_norms(prec)):
            caps=[w.min(n/den) for w,n in zip(weights,row)]
            np,nq=series(pp,caps),series(qq,caps)
            loc=(op*oq).min(gain1*np*oq).min(reson*gain1*op*nq).min(reson*gain2*np*nq)
            res+=probs[mask]*loc
        return arb(2)**ball(2*extra)*h*res
    if mode=='finite-g-e':
        return ge(a)/ge(0)
    pq,pl=(p,q) if mode=='finite-q-out' else (q,p)
    original,tail=ledger._j_divprofiles(r,L,prec)
    growth=ball(Q(stop,L))**4
    lcm=[(weights[i]**2 if i<len(weights) else arb(1))*m*growth for i,m in enumerate(original)]
    lcm=[old.min(new) for old,new in zip(lcm,bounds(r,c,L,stop,prec))]
    lcm=finite_tail(r,L,stop,weights,lcm,tail*growth,prec)
    count=1+int((ball((t1-t)*stop)/arb(2).log()).upper().floor().unique_fmpz())
    def moments(a0):
        v=arb(2)**ball(-pq-a0)
        u=arb(2)**ball(-pl-a0)
        acc=arb(0)
        for w in reversed(lcm):acc=w+u*acc
        return (1-v**count)/(1-v)*acc
    return moments(a)/moments(Q(0))

def old_cusp_uniform(rho):
    # The decreasing sequence k^(a-1)min(1,rho/k) is bounded by its integral from zero.
    return 16*rho.root(4)/(3*arb.pi())


@lru_cache(maxsize=128)
def cusp_constant(delta):
    # In one dyadic box A*B <= R. Take the worst sum/B^(1/4)
    # over every real B>0; only the arithmetical lattice in k is discrete.
    R=4*(1-delta)/delta
    assert R>=4
    cutoff=256
    N=512
    a,b,c=[[arb(0)] for _ in range(3)]
    for k in range(1,N+1):
        w=arb(k).root(4)
        a.append(a[-1]+w)
        b.append(b[-1]+w/k)
        c.append(c[-1]+w/(k*k))
    tail=(arb(N).root(4)/N)*4/3
    top=arb(7)/3  # B<=1: sum(k^(-7/4)) <= 1+4/3.
    lo=Q(1)
    while lo<cutoff:
        hi=min(Q(cutoff),lo*Q(33,32))
        n=int(hi);m=min(n,int(lo/R))
        total=ball(R/lo)*a[m]+b[n]-b[m]+ball(hi)*(c[-1]-c[n]+tail)
        top=top.max(total/ball(lo).root(4))
        lo=hi
    # Unimodal quadrature error <= peak=(R/B)^(3/4).
    cont=arb(16)/3-arb(16)/5/ball(R).root(4)+ball(R)**ball(Q(3,4))/cutoff
    return top.max(cont).min(arb(16)/3)/arb.pi()

def cusp_uniform(rho,delta):
    return cusp_constant(delta)*rho.root(4)
