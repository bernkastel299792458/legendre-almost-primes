"""Second-order uniform translate on the square window, normalized by its inner length."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from flint import arb,ctx
import smooth_general as base
from smooth_general import ball, mesh, score, opt, wheel, denominator, first_moment, phase_cap, joint_signed
from phase8_second import second_moment, UNIT


def positive_candidates(tau,a,b,L,stop,delta,first,second):
    """Freeze both marked levels on a bounded slab, with direct periodic moments."""
    s=opt.s
    U,V,W=opt.weight_params(tau)
    ell,top=tau*L,tau*stop
    assert V<a<b<Q(1,3)<U<1 and ball(b*ell)>arb(s.S5_END).log()
    assert 2*(-arb(L)/2).exp()<ball(s.DEGREE_SLACK*L)
    coeffs=[ball(s.s5_weight(u,U,V)) for u in mesh(a,b,1600)[:-1]]
    edges=mesh(a,b,1600)
    mass=score(edges,coeffs,ell)
    bad=base.bad_square(tau,a,U,W,L,stop)
    product=(-s.endpoint_error(b,ell)).exp()/(1-1/(2*ball(b*ell)**2))
    density=Q(8*24*48,22050)
    def fee(T,inner):
        assert inner>0 and ball(inner*L)>arb(100000).log()
        small=ball(s.S5_TAG)
        inv=ball(-inner*L).exp()
        ncap=((small+inv)/2).min(ball(density)*small+11025*inv)
        rho=ball(min(density,Q(1,2)))
        remainder=2*22050*inv/(rho*small)
        exponent=T-Q(1,2)
        decay=ball(exponent*(stop if exponent>0 else L)).exp()
        ratio=small*decay
        f1=(arb(1)/2+remainder).min(1)*ratio/(4*ball(first))
        f2=(arb(1)/3+remainder).min(1)*ball(UNIT)*ratio**2/ball(first*second)
        return ncap*ball(top)*decay/2*f1.min(f2).min(1)/ball(1-delta)
    roots=[]
    positives=[]
    for off in (5,4,3,2,1,0,-1,-2):
        T=Q(1,2)-Q(off,L)
        if T>tau or T>16*b*tau or T>=1:
            continue
        if T>=2*b*tau:
            roots.append((product.max(1)*ball(W)*s.lower(b,T/tau,ell)-ball(W)*fee(T,T),off))
        if T>=3*b*tau and T-a*tau<=16*b*tau:
            hh=[weight*s.lower(b,T/tau-v,ell) for weight,v in zip(coeffs,edges[1:])]
            sums=s.prime_integral(edges,hh,ell,False)[0]
            positives.append((product.max(1)*sums-mass*fee(T,T-b*tau),off))
    r,g=max(roots,key=lambda z:float(z[0]))
    p,j=max(positives,key=lambda z:float(z[0]))
    return r+p-bad/ball(1-delta),g,j


def local_wheel_double(smooth,tau,L,stop,u,v,delta,first):
    # Fix the other translate and use the nested level sets of a two-box convolution.
    old=base.wheel_density(smooth,tau,L,stop,v,delta)
    lo=ball(2)*ball((Q(1,2)-tau*v)*L).exp()
    hi=ball(2)*ball((Q(1,2)-tau*u)*stop).exp()
    if hi>=8191 or smooth<23:
        return old
    small=Q(int((lo.lower()*65536).floor().unique_fmpz()),65536)
    large=Q(int((hi.upper()*65536).ceil().unique_fmpz()),65536)
    caps,prefix=base.short_counts(smooth>=100)
    beta=1-delta
    assert beta>=first
    def primitive(y):
        j=y.__floor__()
        return prefix[j]+(y-j)*caps[j+1]
    bound=(primitive((beta+first)*large)-primitive((beta-first)*large))/(2*first*large)
    return old.min(ball(tau*stop*min(bound,caps[(beta*large).__ceil__()])/(beta*small)))


def run(L,stop,tau,a,b,delta,grid,step,second,phase=True,fine=1600,stretch=0,retain=False,rosser=False):
    first=delta-second
    assert 0<second<=first and first<=1-delta
    s=opt.s
    ell,top=tau*L,tau*stop
    U,V,W=opt.weight_params(tau)
    assert L<=stop and Q(0)<delta<=Q(1,2) and tau*U<Q(1,2)
    def w(u):
        return opt.s5_weight(u,U,V)
    grant,gb,gp=positive_candidates(tau,a,b,L,stop,delta,first,second)
    print('positive',L,stop,tau,a,b,delta,grant.str(12),gb,gp,flush=True)
    smooth=wheel.smooth_limit(ball(a*ell),wheel.MAX_K)
    pair_smooth=wheel.smooth_limit(ball(b*ell),wheel.MAX_K)
    @lru_cache(maxsize=65536)
    def pwheel(v):
        return base.wheel_density(pair_smooth,tau,L,stop,v,delta)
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
        fee=ratio*cap.min(first_moment(r,c,ell,top)*ratio/(4*ball(first))).min(second_moment(r,c,ell,top,ctx.prec)*ratio**2/ball(first*second))
        return 1/den+fee/(ball(ell*(1-delta))*den**2)
    def pair_cost(t,t1,r,c,den,g,d):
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
            unpaid=(ball(w(v))-ball(W-w(t1))*lam**2).max(0)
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
        return score(es,heights,ell)
    edges=[b]
    fixed,fees=[],[]
    labels=Counter()
    bounds=mesh(b,U,grid)
    for t,t1 in zip(bounds,bounds[1:]):
        sub=mesh(t,t1,fine)
        amps=[ball(W-w(u)) for u in sub[:-1]]
        rows=[('wheel',h*local_wheel_double(smooth,tau,L,stop,u,v,delta,first),arb(0))
              for h,u,v in zip(amps,sub,sub[1:])]
        best=[float(z[1]) for z in rows]
        if rosser:
            for ioff in range(-5,3):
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
                    mom2=(astar**3/6+4*astar**2*invY).min(density*astar**3/3+44100*astar**2*invY)
                    for i,(amp,v) in enumerate(zip(amps,sub[1:])):
                        exp=T-Q(1,2)+tau*(v-t1)
                        ratio=ball(exp*(stop if exp>=0 else L)).exp()/2
                        cap=count.min(mom*ratio/(2*ball(first)))
                        cap=cap.min(4*ball(UNIT)*mom2*ratio**2/ball(first*second))
                        fee=amp*ball(top/(1-delta))*ratio*cap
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
            pc=pair_cost(t,t1,r,c,den,g,d)
            if pc is None:
                continue
            lr=ball(r*ell)
            cap=phase_cap(lr) if phase else joint_signed.signed_cap(lr)
            mc=first_moment(r,c,ell,top)
            mc2=second_moment(r,c,ell,top,ctx.prec)
            for i,(amp,v) in enumerate(zip(amps,sub[1:])):
                exp=T-Q(1,2)+tau*(v-t1)
                ratio=ball(exp*(stop if exp>=0 else L)).exp()/2
                fee=amp*ratio*cap.min(mc*ratio/(4*ball(first))).min(mc2*ratio**2/ball(first*second))/(ball(ell*(1-delta))*den**2)
                main=amp/den+pc
                val=float(main+fee)
                if val<best[i]:
                    best[i]=val
                    rows[i]=('square',main,fee)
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
    p.add_argument('--design',nargs=5,type=Q,default=list(map(Q,('.519','.092','.18','.32','.14'))))
    p.add_argument('--grid',type=int,default=240)
    p.add_argument('--fine',type=int,default=1600)
    p.add_argument('--step',type=int,default=2)
    p.add_argument('--rosser',action='store_true')
    args=p.parse_args()
    for lo,hi in args.slab:
        run(lo,hi,*args.design[:4],args.grid,args.step,args.design[-1],fine=args.fine,rosser=args.rosser)
