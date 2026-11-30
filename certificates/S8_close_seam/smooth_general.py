"""Smooth Selberg/Greaves bound on any compact slab, using fixed power parameters."""
import argparse
import json
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys
from flint import arb, ctx
from smooth_window import ball, mesh, score, opt, wheel, smooth_upper, joint_signed
from phase8_moment import moment_cap
from phase8_kernel import phase_cap
from phase8_restricted import restricted
from finite8_blocks import UniformDensity, verify as verify_blocks
from finite8_square_table import load as square_table
import finite8_square_tiers as square_tiers
from finite8_short import bound as short_bound
from finite8_tiny import exact as exact_short
from finite8_gram import gram_log, mass_log

_analytic_endpoint=opt.s.endpoint_error


@lru_cache(maxsize=1)
def small_endpoints():
    # Left and right limits of sum(1/p)-log log y, centered at one
    # reference y with a known absolute endpoint error from S5.
    import bisect
    ref=60001
    flags=opt.f.sieve(ref)
    ps=[p for p in range(2,ref) if flags[p]]
    h=arb(0)
    jumps=[]
    for p in ps:
        d=h-arb(p).log().log()
        h+=1/arb(p)
        jumps.append((d,d+1/arb(p)))
    center=h-arb(ref).log().log()
    err=arb(1)/11**3
    assert arb(ref).log()>11
    # The first retained jump is the prime before the left endpoint.
    suffix=[err]*len(ps)
    hi=err
    for i in reversed(range(len(ps))):
        u,v=jumps[i]
        hi=hi.max(abs(u-center)+err).max(abs(v-center)+err)
        suffix[i]=hi
    return ps,suffix


@lru_cache(maxsize=60000)
def endpoint_error(t,ell):
    if t*ell>=7:
        return _analytic_endpoint(t,ell)
    ps,errors=small_endpoints()
    y=int(ball(t*ell).exp().lower().floor().unique_fmpz())
    assert y>=3
    return errors[bisect_right(ps,y)-1]


opt.s.endpoint_error=endpoint_error


@lru_cache(maxsize=1)
def blocks():
    rows=json.loads(Path(__file__).with_name('finite8_blocks.json').read_text())
    verify_blocks(rows)
    return UniformDensity(rows)


@lru_cache(maxsize=120000)
def wheel_density(smooth,tau,L,stop,v,delta):
    value=smooth_upper(smooth,wheel.MAX_K,tau,L,stop,v,delta)
    assert smooth>=61
    h=ball(2*(1-delta))*ball((Q(1,2)-tau*v)*L).exp()
    low=Q(int((h.lower()*1024).floor().unique_fmpz()),1024)
    density=blocks()(low)
    if smooth>=1009:
        density=min(density,square_table()(low))
    else:
        tier=square_tiers.select(smooth)
        if tier:
            density=min(density,square_tiers.load(tier)(low))
    return value.min(ball(tau*stop*density))


@lru_cache(maxsize=2)
def short_counts(all_tiny):
    table=short_bound()
    caps=[0,*table.caps]
    assert table.widths==list(range(1,len(caps)))
    if all_tiny:
        limit=200
        tiny=exact_short(limit)
        for n in range(1,limit+1):
            caps[n]=min(caps[n],tiny[n])
        # Split off one certified short block. Every resulting count bound
        # remains valid, whatever the placement of the subinterval.
        for n in range(limit+1,len(caps)):
            caps[n]=min(caps[n],min(tiny[k]+caps[n-k] for k in range(1,limit+1)))
    assert all(x<=y for x,y in zip(caps,caps[1:]))
    prefix=[0]
    for k in caps[1:]:
        prefix.append(prefix[-1]+k)
    return caps,prefix


def local_wheel(smooth,tau,L,stop,u,v,delta):
    old=wheel_density(smooth,tau,L,stop,v,delta)
    lo=ball(2)*ball((Q(1,2)-tau*v)*L).exp()
    hi=ball(2)*ball((Q(1,2)-tau*u)*stop).exp()
    if hi>=8191 or smooth<23:
        return old
    scale=65536
    low=Q(int((lo.lower()*scale).floor().unique_fmpz()),scale)
    high=Q(int((hi.upper()*scale).ceil().unique_fmpz()),scale)
    caps,pre=short_counts(smooth>=100)
    def primitive(y):
        k=y.__floor__()
        return pre[k]+(y-k)*caps[k+1]
    # On a fixed length interval rough count is bounded by caps[ceil(length)].
    # Both the average at fixed shorter length and its level-set integral are valid.
    exact=caps[((1-delta)*high).__ceil__()]
    levels=(primitive(high)-primitive((1-2*delta)*high))/(2*delta*high)
    return old.min(ball(tau*stop*min(exact,levels)/((1-delta)*low)))


@lru_cache(maxsize=1)
def prime_squares():
    import numpy as np
    return np.flatnonzero(np.frombuffer(opt.f.sieve(2000000),dtype=np.uint8))


@lru_cache(maxsize=100)
def bad_square(tau,a,U,W,L,stop):
    primes=prime_squares()
    ell,top=tau*L,tau*stop
    low=ball(a*ell).exp()
    trivial=ball(W*top)/(low-1)
    if low<2000000:
        value=ball(W*top)/2000000
        i=int(low.floor().unique_fmpz())
        for p0 in primes[bisect_right(primes,i):]:
            p=int(p0)
            value+=(9*ball(U-Q(1,3))*arb(p).log()**2/ball(ell)).min(ball(W*top))/(p*p)
        trivial=trivial.min(value)
    return trivial+ball(W*ell)*(1+ball(Q(-L,2)).exp())*ball(Q(-L,6)).exp()


def analytic_positive(tau,a,b,L,stop,delta,tb,tp):
    """All positive sums on the same averaged window, native normalization h'/ell."""
    U,V,W=opt.weight_params(tau)
    ell=tau*L
    s=opt.s
    # The finite endpoint table extends the marked prime sum below exp(7).
    a0=max(a,7/ell)
    p=dict(s.positive_s5(tau,L,a0,b,1600,tb,tp))
    if a<a0:
        assert V<a and (tp/tau-a)/b<=16 and ball(a*ell).exp()>=62
        es=mesh(a,a0,1600)
        wt=[ball(s.s5_weight(u,U,V)) for u in es[:-1]]
        term=[w*s.lower(b,tp/tau-v,ell) for w,v in zip(wt,es[1:])]
        p['positive']+=s.prime_integral(es,term,ell,False)[0]
        dens=Q(8*24*48,22050)
        tiny=ball(-(tp-tau*b)*L).exp()
        count=((ball(s.S5_TAG)+tiny)/2).min(ball(dens*s.S5_TAG)+11025*tiny)
        p['rem_positive']+=score(es,wt,ell)*count*ball(ell)*ball((tp-Q(1,2))*L).exp()/2
    def discount(t):
        # Partial summation for both periodic candidate sets in S5's tag count.
        small=Q(10331,100000)
        loglower=min(tb,tp-tau*b)*L
        factor=(arb(1)/2+2*22050/(ball(Q(2,5)*small)*ball(loglower).exp())).min(1)
        return (factor*ball(small)*ball((t-Q(1,2))*L).exp()/(4*ball(delta))).min(1)
    new_product=(-s.endpoint_error(b,ell)).exp()
    old_product=1-1/(2*ball(b*ell)**2)
    return ((p['base']+p['positive'])*(new_product/old_product).max(1)-
            (bad_square(tau,a,U,W,L,stop)+p['rem_base']*discount(tb)+
             p['rem_positive']*discount(tp))/ball(1-delta))


def positive_candidates(tau,a,b,L,stop,delta):
    from smooth_positive import candidates as smooth_support
    best=smooth_support(tau,a,b,L,stop,delta)
    for g in (2,3,4,5,6):
        for j in (1,2,3,4):
            tb,tp=Q(1,2)-Q(g,L),Q(1,2)-Q(j,L)
            if tb<2*b*tau or tp<3*b*tau:
                continue
            grant=analytic_positive(tau,a,b,L,stop,delta,tb,tp)
            if best is None or grant.mid()>best[0].mid():
                best=grant,g,j
    assert best
    return best


@lru_cache(maxsize=240000)
def denominator(r,c,ell,top):
    if r==c or (r<=2*c and c*ell>=7):
        return opt.denominator(r,c,ell,top)
    # The union bound for the removed integers remains valid when two
    # primes >= D^c can divide the same integer. Only a lower bound is used.
    s=opt.s
    _,extra=s.gram(r,r,ell)
    err=2*endpoint_error(c,ell)
    inflate=1+1/(ball(c*ell).exp()-1)
    logratio=ball(r/c).log()
    g=ball(r)-inflate*(ball(r)*logratio-ball(r-c)+err*ball(r-c))
    d=extra-inflate*ball(s.GC)*(logratio+err)
    den=(g+d/ball(ell)).min(g+d/ball(top))
    return den,g,d


@lru_cache(maxsize=160000)
def first_moment(r,c,ell,top):
    v=moment_cap(ball(r*ell))
    if c<r and max(c,r/2)*ell>=7:
        v=v.min(restricted(r,max(c,r/2),ell,top,ctx.prec))
    return v


def run(L,stop,tau,a,b,delta,grid,step,phase=True,fine=1600,stretch=0,retain=False,rosser=False,tilt=False,singletons=False,wide_tilt=False):
    s=opt.s
    ell,top=tau*L,tau*stop
    U,V,W=opt.weight_params(tau)
    assert L<=stop and Q(0)<delta<=Q(1,2) and tau*U<Q(1,2)
    def w(u):
        return opt.s5_weight(u,U,V)
    grant,gb,gp=positive_candidates(tau,a,b,L,stop,delta)
    print('positive',L,stop,tau,a,b,delta,grant.str(12),gb,gp,flush=True)
    smooth=wheel.smooth_limit(ball(a*ell),wheel.MAX_K)
    pair_smooth=wheel.smooth_limit(ball(b*ell),wheel.MAX_K)
    @lru_cache(maxsize=65536)
    def pwheel(v):
        return wheel_density(pair_smooth,tau,L,stop,v,delta)
    @lru_cache(maxsize=262144)
    def pair_bound(t,t1,v,H):
        r=(H/tau-t1-v)/2
        c=min(t,r)
        if not 0<c<=r or (r>c and c*ell<7):
            return None
        den,_,_=denominator(r,c,ell,top)
        if not den>0:
            return None
        lr=ball(r*ell)
        ratio=ball((H-Q(1,2))*(stop if H>Q(1,2) else L)).exp()/2
        cap=phase_cap(lr) if phase else joint_signed.signed_cap(lr)
        # For signed grouped errors the hard cap is available after averaging.
        fee=ratio*cap.min(first_moment(r,c,ell,top)*ratio/(4*ball(delta)))
        return 1/den+fee/(ball(ell*(1-delta))*den**2)
    def pair_cost(t,t1,r,c,den,g,d,alpha=Q(0),save=None,aux=None):
        if c<=a:
            return arb(0)
        heights=[]
        es=mesh(a,c,240)
        for u,v in zip(es,es[1:]):
            lam=s.singleton(u,r,c,ell,g,d) if r is not None and r<=2*c else arb(0)
            if r is not None and u<r:
                lo=ball(u*ell)
                lam=lam.max(1-(1+1/(lo.exp()-1))*opt.full_upper((r-u)*top)/(den*ball(ell)))
            elif r is not None:
                lam=arb(1)
            aux_single=arb(1)
            if aux is not None:
                r0,c0,den0=aux
                if u<c0 and u<r0:
                    aux_single=(1-(1+1/(ball(u*ell).exp()-1))*opt.full_upper((r0-u)*top)/(den0*ball(ell))).max(0)
            lam=ball(alpha)*aux_single+ball(1-alpha)*lam
            unpaid=(ball(w(v))-ball(W-w(t1))*lam**2).max(0)
            if save is not None:
                save.append((u,v,lam))
            if unpaid.is_zero():
                heights.append(arb(0))
                continue
            best=None
            if tau*(t1+v)<Q(1,2):
                best=pwheel(t1+v)
            for off in (-2,0,2):
                H=Q(1,2)+Q(off,L)
                if H<=tau*(t1+v):
                    continue
                val=pair_bound(t,t1,v,H)
                if val is not None:
                    best=val if best is None else best.min(val)
            if best is None:
                return None
            heights.append(unpaid*best)
        if save is not None:
            save.append((es,heights))
        return score(es,heights,ell)
    edges=[b]
    fixed,fees=[],[]
    labels=Counter()
    bounds=mesh(b,U,grid)
    for t,t1 in zip(bounds,bounds[1:]):
        sub=mesh(t,t1,fine)
        amps=[ball(W-w(u)) for u in sub[:-1]]
        rows=[('wheel',h*local_wheel(smooth,tau,L,stop,u,v,delta),arb(0))
              for h,u,v in zip(amps,sub,sub[1:])]
        best=[float(z[1]) for z in rows]
        if rosser:
            from smooth_positive import density as odd_smooth_density
            for ioff in range(-5,5):
                T=Q(1,2)+Q(ioff,L)
                sig=T/tau-t1
                maxcap=min(sig,max(a,min(t,(1-t1)/2)))
                if sig*ell<12 or maxcap*ell<=13:
                    continue
                for c0 in {maxcap,min(maxcap,max(a,Q(131,10)/ell)), min(maxcap,max(a,sig/3))}:
                    if not 1<=sig/c0<=16 or not ball(c0*ell)>arb(s.S5_END).log():
                        continue
                    cut=min(c0,sig/3)
                    if cut>a:
                        assert cut<=t and 2*cut+t1<=1
                    pc=pair_cost(t,t1,None,cut,None,None,None)
                    if pc is None:
                        continue
                    lr=ball(c0*ell)
                    improved=(s.endpoint_error(c0,ell)+1/(lr.exp()-1)).exp()
                    j=s._rosser(True,c0,sig,ell)*(improved/(1+1/(2*lr**2))).min(1)
                    astar=ball(s.S5_TAG)
                    # S1 upper odd tree supported on d<A_*Y (Y=D^sig).
                    density=ball(Q(8*24*48,22050))
                    invY=ball(-sig*ell).exp()
                    count=((astar+invY)/2).min(astar*density+11025*invY)
                    mom=(astar**2/4+2*astar*invY).min(density*astar**2/2+44100*astar*invY)
                    smooth_count=astar*odd_smooth_density(ball(sig*ell)+astar.log(),c0*top)
                    count=count.min(smooth_count)
                    mom=mom.min(astar*smooth_count)
                    for i,(amp,v) in enumerate(zip(amps,sub[1:])):
                        exp=T-Q(1,2)+tau*(v-t1)
                        ratio=ball(exp*(stop if exp>=0 else L)).exp()/2
                        fee=amp*ball(top/(1-delta))*ratio*count.min(mom*ratio/(2*ball(delta)))
                        main=amp*j+pc
                        val=float(main+fee)
                        if val<best[i]:
                            best[i]=val
                            rows[i]=('odd-Rosser',main,fee)
        # q R^2/h is varied on a fixed logarithmic scale independent of L.
        for k in range(-8,9+stretch,step):
            T=Q(1,2)+Q(k,2*L)
            r=(T/tau-t1)/2
            c=min(t,r,(1-t1)/2)
            if not (0<c<=r) or (c<r and c*ell<7):
                continue
            den,g,d=denominator(r,c,ell,top)
            if not den>0:
                continue
            marked=[] if singletons and c>a and t1<U else None
            pc=pair_cost(t,t1,r,c,den,g,d,save=marked)
            if pc is None:
                continue
            lr=ball(r*ell)
            cap=phase_cap(lr) if phase else joint_signed.signed_cap(lr)
            mc=first_moment(r,c,ell,top)
            repairs=[]
            if marked:
                es,heights=marked.pop()
                cq=ball(W-w(t1))
                # Use only primes for which S5's retained single-prime credit is insufficient.
                etas=[((ball(w(v))/cq).sqrt()-lam).max(0).upper() for u,v,lam in marked]
                for cut in {b,c,r-a,r-2*a,(a+c)/2}:
                    indices=[i for i,(_,v,_) in enumerate(marked) if v<=cut and not etas[i].is_zero()]
                    if not indices:
                        continue
                    last=indices[-1]
                    zeta=es[last+1]
                    r0=min(r-zeta-Q(2,ell),Q(5,2)*a)
                    if r0<=0:
                        continue
                    den0=denominator(r0,min(a,r0),ell,top)[0]
                    if not den0>0:
                        continue
                    left=es[:last+2]
                    seq=etas[:last+1]
                    h1=score(left,seq,ell)
                    h2=score(left,[v*v for v in seq],ell)
                    extra=score(es[last+1:],heights[last+1:],ell) if last+1<len(heights) else arb(0)
                    shift=ball((r0+zeta-r)*ell).exp()
                    k0=arb('3.335677').min(arb('1.599904')+arb('38.15809')*ball(-r0*ell/2).exp())
                    k1=arb('3.335677').min(arb('1.599904')+arb('38.15809')*ball(-r*ell/2).exp())
                    repairs.append((extra,(h1*h1+h2)/den0,shift,2*k0*k1*h1/(den0*den),(k0*h1/den0)**2))
            tilted=[]
            if tilt and c>a:
                # Any nested divisor family has the same orthogonality identity.
                for c0 in ({a,min(c,Q(8,5)*a),min(c,Q(11,5)*a)} if wide_tilt else {a}):
                    r0=min(r,Q(5,2)*c0)
                    d0=denominator(r0,min(c0,r0),ell,top)[0]
                    finite_aux=(c0 in (a,Q(8,5)*a,Q(11,5)*a) and c0*top<=Q(48,5)
                                and r0*top<=25)
                    if finite_aux:
                        d0=d0.max(gram_log(r0,c0,ell,top))
                    if not d0>0:
                        continue
                    rel=ball((r0-r)*ell).exp()
                    k0=arb('3.335677').min(arb('1.599904')+arb('38.15809')*ball(-r0*ell/2).exp())
                    if finite_aux:
                        k0=k0.min(mass_log(r0,c0,ell,top))
                    for alpha in (Q(1,20),Q(1,10),Q(1,5),Q(3,10),Q(2,5)):
                        extra=pair_cost(t,t1,r,c,den,g,d,alpha,aux=(r0,c0,d0))
                        if extra is not None:
                            tilted.append((alpha,extra,rel,k0,d0))
            for i,(amp,v) in enumerate(zip(amps,sub[1:])):
                exp=T-Q(1,2)+tau*(v-t1)
                ratio=ball(exp*(stop if exp>=0 else L)).exp()/2
                fee=amp*ratio*cap.min(mc*ratio/(4*ball(delta)))/(ball(ell*(1-delta))*den**2)
                main=amp/den+pc
                val=float(main+fee)
                if val<best[i]:
                    best[i]=val
                    rows[i]=('square',main,fee)
                for extra,increment,shift,cross,diag in repairs:
                    m=amp*(1/den+increment)+extra
                    def smooth_factor(y):
                        return y*(y/(4*ball(delta))).min(1)
                    f=fee+amp*(cross*smooth_factor(ratio*shift)+diag*smooth_factor(ratio*shift**2))/ball(ell*(1-delta))
                    val=float(m+f)
                    if val<best[i]:
                        best[i]=val
                        rows[i]=('marked square',m,f)
                if tilted:
                    cap1=arb('3.335677').min(arb('1.599904')+arb('38.15809')*ball(-r*ell/2).exp())
                    def absolute(e,cap,denprod):
                        return amp*cap*e*(e/(4*ball(delta))).min(1)/(ball(ell*(1-delta))*denprod)
                    for alpha,extra,rel,cap0,d0 in tilted:
                        cross=absolute(ratio*rel,cap0*cap1,d0*den)
                        small=absolute(ratio*rel**2,cap0**2,d0**2)
                        m=amp*(ball(1-alpha**2)/den+ball(alpha**2)/d0)+extra
                        f=ball((1-alpha)**2)*fee+ball(2*alpha*(1-alpha))*cross+ball(alpha**2)*small
                        val=float(m+f)
                        if val<best[i]:
                            best[i]=val
                            rows[i]=('mixed square',m,f)
        for lab,m,f in rows:
            fixed.append(m)
            fees.append(f)
            labels[lab]+=1
        edges.extend(sub[1:])
    assert edges[0]==b and edges[-1]==U and len(fixed)+1==len(edges)
    budget=grant-score(edges,fixed,ell)
    fee=score(edges,fees,ell)
    margin=budget-fee
    print('slab',L,stop,'params',tau,a,b,delta,'grid',grid,'room',budget.str(14),'fee',fee.str(14),
          'margin',margin.str(15),'methods',dict(labels),flush=True)
    return (margin,edges,fixed,fees) if retain else margin


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--slab',action='append',nargs=2,type=int,required=True)
    p.add_argument('--design',nargs=4,type=Q,default=list(map(Q,('.515','.105','.19','.2'))))
    p.add_argument('--grid',type=int,default=160)
    p.add_argument('--fine',type=int,default=1600)
    p.add_argument('--step',type=int,default=2)
    p.add_argument('--rosser',action='store_true')
    p.add_argument('--tilt',action='store_true')
    p.add_argument('--singletons',action='store_true')
    p.add_argument('--wide-tilt',action='store_true')
    args=p.parse_args()
    for lo,hi in args.slab:
        run(lo,hi,*args.design,args.grid,args.step,fine=args.fine,rosser=args.rosser,tilt=args.tilt,singletons=args.singletons,wide_tilt=args.wide_tilt)
