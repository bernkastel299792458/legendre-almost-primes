"""Exact small wheels and large-radius Gram estimates with squarefree support."""
from functools import lru_cache
from math import gcd
from fractions import Fraction as Q
from flint import arb,ctx
from extension_wheel import sieve,ball,oscillation
import finite_bounds

SMALL = 200000
WHEELS = (1, 2, 6, 30, 210, 2310, 30030, 510510)


@lru_cache(maxsize=4)
def constants(prec):
    assert prec==ctx.prec
    n=16384
    primes=finite_bounds.sieve(n)
    theta=arb(2)/3
    excess=arb(1)
    cnum=arb(1)
    for p in range(2,n+1):
        if primes[p]:
            z=arb(p)**(-theta)
            excess*=1+(z+p*z*z)/(p-1)
            cnum*=1+(2*z+(p+1)*z*z)/(p-1)
    tail=(2+arb(2)/n)
    excess*=((1+arb(2)/n)*arb(n)**(-theta)/theta+
             (1+arb(2)/n)*arb(n)**(1-2*theta)/(2*theta-1)).exp()
    cnum*=(tail*arb(n)**(-theta)/theta+
           (1+arb(2)/n)*arb(n)**(1-2*theta)/(2*theta-1)).exp()
    pre=finite_bounds.numerator_constants(prec)[0]
    out={}
    upperbase=arb('1.334')
    # Verify upper intercept from Euler derivative, with all-integer prime tail.
    known=arb.const_euler()
    for p in range(2,n+1):
        if primes[p]:
            known+=arb(p).log()/(p*(p-1))
    assert known>arb('1.332') and known+(arb(n).log()+1)/(n-1)<upperbase
    for wheel in WHEELS:
        d,osc=oscillation(wheel)
        density=ball(d)
        gram_err=excess
        num_err=cnum
        num_mean=pre
        shift=arb(0)
        for p in (2,3,5,7,11,13,17):
            if wheel%p==0:
                z=arb(p)**(-theta)
                gram_err*=(1+z)/(1+(z+p*z*z)/(p-1))
                num_err*=(1+z)/(1+(2*z+(p+1)*z*z)/(p-1))
                num_mean*=ball(Q(p*(p-1),p*p+1))
                shift+=arb(p).log()/p
        # Harmonic error for y<1: |gamma-log(1/y)| y^(1/3) <= max(gamma,3/e).
        gram_err=gram_err*3/arb(1).exp()/density
        alpha=arb('1.332')+shift
        beta=upperbase+shift
        # Global upper intercept for F_W / density from all finite prefixes and tail.
        scale=1<<48
        acc=0
        high=arb(0)
        for k,phi,p,sigma in sieve(SMALL):
            if gcd(k,wheel)==1:
                acc+=(scale+phi-1)//phi
                high=high.max(arb(acc)/scale/density-arb(k).log())
        high=high.max(beta+gram_err/arb(SMALL).root(3))
        out[wheel]=(density,ball(osc),alpha,high,gram_err,num_mean/density,num_err/density)
    return out


def estimates(wheel,rho,cap):
    """For fixed log R, log C. G/V >= lower; normalized numerator /(R V) <= upper."""
    density,osc,alpha,hi,err,nmean,nerr=constants(ctx.prec)[wheel]
    R,C=ball(rho),ball(cap)
    hi0=R+alpha-err*(-R/3).exp()
    G=hi0
    assert 0<cap<=rho<=2*cap
    if cap<rho:
        assert cap>=7
        delta=ball((Q(42,100) if cap>=23 else 2 if cap>=11 else 5)/cap**3)
        loss=R*(R/C).log()-(R-C)+(R-C)*delta
        loss+=hi*((R/C).log()+delta)
        G-=loss*(1+1/(C.exp()-1))
    num=nmean+nerr*(-R/3).exp()
    return G,num,hi,osc


def fixed_row(s,t,t1,tau,L,stop,a,H,pg,fg,w,W,sub,amps,score,limit_wheels=WHEELS):
    ell=tau*L
    # The support contains only primes < D^cap at the LEFT endpoint.
    cap0=min(t,(1-t1)/2)*ell
    # For m(q)<z at the extreme tail, using C<=m(q) is still sufficient.
    if cap0<7:
        return None
    span=(Q(1,2)-tau*t1)*L
    cap_options=[cap0]
    best=None
    # Tune wheel and radius using an inexpensive float score on this q-cell,
    # certify only the selected candidates; pilots play no role in validity.
    cs=constants(ctx.prec)
    import math
    import numpy as np
    cache=[]
    pedges=s.mesh(a,min(cap0/ell, (H/tau-t1)-Q(1,10**9)),pg) if a<min(cap0/ell,(H/tau-t1)-Q(1,10**9)) else [a]
    us=np.asarray([float(u) for u in pedges[:-1]])
    vs=np.asarray([float(v) for v in pedges[1:]])
    cutoff_w = float(W-w(t1))
    amp=float(W-w(t))
    fl_ell=float(ell)
    Uf,Vf,Af=map(float,s.weight_params(tau))
    Hq=float(H/tau-t1)
    for wheel in limit_wheels:
        if not ball(a*ell).exp() > 17:
            continue
        for shift in (-3,-2,-1,0,1,2,3,4,5):
            rho=span/2+Q(shift,2)
            cap=min(rho,cap0)
            if cap<7 or rho>2*cap: continue
            G,num,hi,osc=estimates(wheel,rho,cap)
            if not G>0: continue
            # Actual weighted two-prime terms will be checked with the frozen radius.
            val=float(1/G+osc*(num/G)**2*ball(2*rho-span).exp()/2)
            if len(us):
                ends=np.minimum(vs,float(cap/ell))
                weights=np.minimum(ends-Vf,9*(Uf-1/3)*ends**2)
                lam=np.maximum(0,1-(float(rho)+float(hi)-us*fl_ell)/float(G)/(1-np.exp(-us*fl_ell)))
                unpaid=np.maximum(0,weights-cutoff_w*lam**2)
                val+=np.sum(unpaid/amp*np.maximum(0,np.log(ends/us))/np.maximum(1,(Hq-ends)*fl_ell/2+1.33))
            cache.append((val,wheel,rho,cap))
    for _,wheel,rho,cap in sorted(cache)[:2]:
        G,num,hi,osc=estimates(wheel,rho,cap)
        dens=cs[wheel][0]
        pcap=cap/ell
        # With fixed absolute C and moving a, cover eligible p by exponents p<D^(cap/ell).
        # Only p strictly below C may leave a deficit. Larger p are fully paid.
        m=e=arb(0)
        if a<pcap:
            ps=s.mesh(a,pcap,pg)
            mm=[];ee=[]
            for u,v in zip(ps,ps[1:]):
                minlog=u*ell
                if minlog>=rho:
                    lam=arb(1)
                else:
                    lam=(1-(ball(rho-minlog)+hi)/G*(1+1/(ball(minlog).exp()-1))).max(0)
                unpaid=(ball(w(v))-ball(W-w(t1))*lam**2).max(0)
                if not unpaid.is_zero() and H/tau-t1-v<=0:
                    break
                ms,es=s.pair_factor(t,t1,v,ell,tau,H,unpaid,stop)
                mm.append(ms);ee.append(es)
            else:
                m=score(ps,mm,ell);e=score(ps,ee,ell)
            if len(mm)!=len(ps)-1: continue
        bound=ball(tau*stop)/G
        error=ball(tau*stop)*osc*(num/G)**2/2
        col=[h*(bound+error*ball(2*rho-(Q(1,2)-tau*v)*L).exp())+m+e
             for h,v in zip(amps,sub[1:])]
        value=score(sub,col,ell)
        if best is None or value.mid()<best[0].mid():
            best=(value,'wheel-large',col,arb(0))
    return best

