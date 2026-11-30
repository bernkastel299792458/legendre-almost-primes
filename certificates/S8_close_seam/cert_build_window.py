"""Greaves row bounds with a common trapezoidal weight, finite Fourier and direct squares."""
import json,sys
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from collections import Counter
from flint import arb
HERE=Path(__file__).resolve().parent
S7=HERE.parent/'S7_close_to_130'; S5=HERE.parent/'S5_greaves_end_to_end'
sys.path[:0]=[str(S7),str(S5)]
import extension_certificate as ext
import extension_wheel as wheel
from finite_fourier import odd_rosser,select
import cert_build_fourier as integrated
from joint_signed import signed_cap
import phase8_moment as smooth_moment
from bisect import bisect_left,bisect_right
s=ext.s
ball=s.ball
HALF=Q(1,2)
TAG=Q(10331,100000)
def peak(e,L,stop):return ball(e*(stop if e>=0 else L)).exp()

def positive(tau,a,b,L,stop,delta):
    ell=tau*L
    assert 0<delta<=HALF and a*ell>=7 and ball(b*ell)>arb(s.S5_END).log()
    # Build both old positive trees after adjusting the absolute/finite Fourier rounding tariffs.
    # Function source is identical to S5 apart from the two absolute row tariffs.
    old_bbound=s.positive_b_bound
    def fourier(t,t1,sigma,_length,fourier=None,details=False):
        val=integrated.odd(t,t1,sigma,L,stop,delta)/ball(1-delta)
        return (val,(None,None)) if details else val
    s.positive_b_bound=fourier
    baseoptions=[];poptions=[]
    U,V,W=s.weight_params(tau)
    for g in (1,2,3,4,6,8):
        tb=tp=HALF-Q(g,L)
        opt=s.positive_select(tau,L,a,b,2400,tb,tp,120)
        # Keeping a directly counted marked witness is often stronger at these L.
        marked=[['abs',str(tp),None]]*(len(s.mesh(a,b,120))-1)
        direct=s.positive_select(tau,L,a,b,2400,tb,tp,120,witness=marked)
        f=(ball(TAG)*peak(tp-HALF,L,stop)/(4*ball(delta))).min(1)/ball(1-delta)
        # For the B+ design, only each absolute remainder is discounted. Both are per effective length.
        poptions.append(opt['positive']-opt['rem_positive_abs']*f-opt['rem_positive_B']-opt['square']/ball(1-delta))
        poptions.append(direct['positive']-direct['rem_positive_abs']*f-direct['square']/ball(1-delta))
        c=max(Q('.12'),Q('13.1')/ell)
        # Absolute deduct-back charges in the root Buchstab sum are correct for a hard interval.
        # Conservatively increase all of them by 1/(1-delta) (including Fourier, which is already increased).
        base,extra,_=s.base_buchstab(tau,L,b,tb,min(b,c),800)
        baseoptions.append(base-extra/ball(1-delta)-opt['rem_base']*f)
        baseoptions.append(ball(W)*s.lower(b,tb/tau,ell)-opt['rem_base']*f)
    s.positive_b_bound=old_bbound
    return max(baseoptions,key=float)+max(poptions,key=float)


def outer(data,L,stop,delta,params=None,full=False,block_density=None,supplied=None,merge=False,save=None,wide_pairs=False,vector=False,scale=Q(1)):
    from smooth_window import smooth_upper
    from phase8_kernel import phase_cap
    ref_tau,ref_a,ref_b,*_=map(Q,data['exponents'])
    tau,a,b=map(Q,params) if params else (ref_tau,ref_a,ref_b)
    ell=tau*L
    U,V,W=s.weight_params(tau);ref_u=Q(data['rows'][-1][1])
    def shift(t):return b+(t-ref_b)*(U-b)/(ref_u-ref_b)
    def w(t):return min(t-V,scale*9*(U-Q(1,3))*t*t,U-V) if scale!=1 else s.s5_weight(t,U,V)
    assert 2*b<U+V and 3*b<1
    def pair_cap(t1):return max((1-t1)/2,U+V-t1) if wide_pairs else (1-t1)/2
    assert tau*U<HALF and a*ell>0 and 0<V<a<b<Q(1,3)<U
    smooth=wheel.smooth_limit(ball(a*ell),wheel.MAX_K)
    assert smooth>61
    from smooth_general import positive_candidates,local_wheel,endpoint_error,first_moment,denominator,opt,wheel_density
    pair_smooth=wheel.smooth_limit(ball(b*ell),wheel.MAX_K)
    if a*ell<7:s.endpoint_error=endpoint_error
    npos=positive_candidates(tau,a,b,L,stop,delta)[0]
    if a*ell>=7 and scale==1:npos=npos.max(positive(tau,a,b,L,stop,delta))
    if supplied is not None:
        margin,oe,main_cols,error_cols=supplied
        assert oe[0]==b and oe[-1]==U
        supplied_height=[m+e for m,e in zip(main_cols,error_cols)]
        # positive_candidates can be called directly to keep the two interval bounds independent.
        from smooth_general import positive_candidates
        npos=npos.max(positive_candidates(tau,a,b,L,stop,delta)[0])
    pg,fg=700,3200
    # A uniform choice per double-prime cell. Every partial charge is paid with the same window.
    @lru_cache(maxsize=None)
    def pair(t,t1,v):
        opts=[]
        if tau*(t1+v)<HALF:
            opts.append(wheel_density(pair_smooth,tau,L,stop,t1+v,delta))
        for g in (0,1,2,3,4):
            H=HALF-Q(g,L)
            r=(H/tau-t1-v)/2
            if r<=0 or r>2*t:continue
            c=min(t,r)
            G,d=s.gram(r,c,ell)
            den=denominator(r,c,ell,tau*stop)[0]
            frac=peak(H-HALF,L,stop)/2
            cap=phase_cap(ball(r*ell))
            first=first_moment(r,c,ell,tau*stop)
            residual=frac*cap.min(first*frac/(4*ball(delta)))/(ball(ell*(1-delta))*den**2)
            opts.append(1/den+residual)
        if not opts:raise ValueError("no pair level")
        return min(opts,key=float)
    def pairfee(t,t1,c,r=None,G=None,d=None,alpha=Q(0)):
        if c<=a:return arb(0)
        es=s.mesh(a,c,pg)
        ht=[]
        for u,v in zip(es,es[1:]):
            unpaid=ball(w(v))
            if r is not None:
                lam=s.singleton(u,r,c,ell,G,d)
                if r>u:
                    den=denominator(r,c,ell,tau*stop)[0]
                    lam=lam.max(1-(1+1/(ball(u*ell).exp()-1))*opt.full_upper((r-u)*tau*stop)/(den*ball(ell)))
                else:lam=arb(1)
                if alpha:lam=ball(alpha)+ball(1-alpha)*lam
                unpaid=(unpaid-ball(W-w(t1))*lam**2).max(0)
            ht.append(unpaid*pair(t,t1,v) if not unpaid.is_zero() else arb(0))
        return ext.score(es,ht,ell)
    cols=[];edges=[b]; oscill=arb(0);counts=Counter()
    def one(t,t1,met,lev,kind,wide,lock):
        assert b<=t<t1<=U
        sub=s.mesh(t,t1,fg)
        if supplied is not None:
            sub=sorted(set(sub) | set(oe[bisect_right(oe,t):bisect_left(oe,t1)]))
        amps=[ball(W-w(v)) for v in sub[:-1]]
        wheels=[amp*local_wheel(smooth,tau,L,stop,u,v,delta) for amp,u,v in zip(amps,sub,sub[1:])]
        if block_density is not None:
            for i,v in enumerate(sub[1:]):
                Hlo=(ball(2*(1-delta))*peak(HALF-tau*v,L,L)).lower()
                floor=int((Hlo*1024).floor().unique_fmpz())
                assert floor>0
                wheels[i]=wheels[i].min(amps[i]*ball(tau*stop*block_density(Q(floor,1024))))
        # All pointwise estimates can be chosen independently on each fine cell.
        direct=wheels[:]; used=[None]*len(wheels)
        if supplied is not None:
            for i,u in enumerate(sub[:-1]):
                j=bisect_right(oe,u)-1
                assert oe[j]<=u<sub[i+1]<=oe[j+1]
                direct[i]=direct[i].min(supplied_height[j])
        blocks=[]
        def block(col,osc,label,level):
            blocks.append((ext.score(sub,col,ell)+osc,col,osc,label,level))
        levels={Q(lev),*([Q(v,1000) for v in range(480,532,4)] if full else [Q(v,1000) for v in (490,495,500,505,510,515)]),*([Q(lev)+Q(v,1000) for v in (-4,-2,2,4)] if full else [])}
        if wide:
            levels={Q(lev)+Q(j,1000) for j in (-4,0,4)} | {Q(".510"),Q(".520")}
        if lock is not None:levels=set(map(Q,lock['square']))
        for T in levels:
            r=(T/tau-t1)/2;c=min(t,r,pair_cap(t1))
            if not (0<c<=r<=2*c) or (r>c and c*ell<7):continue
            g,d=s.gram(r,c,ell)
            den=denominator(r,c,ell,tau*stop)[0]
            assert d>=0
            try: pc=pairfee(t,t1,c,r,g,d)
            except ValueError:continue
            # G/L_D>=den on this slab, and 1/L_D<=1/(tau*L). 
            cap=phase_cap(ball(r*ell));moment=first_moment(r,c,ell,tau*stop)
            base=[amp/den+pc for amp in amps]
            for i,(amp,v) in enumerate(zip(amps,sub[1:])):
                frac=peak(T-HALF+tau*(v-t1),L,stop)/2
                fee=amp*frac*cap.min(moment*frac/(4*ball(delta)))/(ball(ell*(1-delta))*den**2)
                candidate=base[i]+fee
                if candidate.mid()<direct[i].mid():direct[i]=candidate;used[i]=str(T)
            if (lock is not None and lock['fourier']=='Fourier-square') or (lock is None and (abs(T-Q(lev))<=Q(4,1000) or T in (Q('.504'),Q('.512'),Q('.520'),Q('.528')) if full else T==Q(lev)) and met!='wheel'):
                val=integrated.square(t*tau,t1*tau,r*tau,c*tau,L,stop,delta)*ball(tau*(W-w(t))/(1-delta))
                block(base,val,'Fourier-square',str(T))
                if vector and c>a:
                    from smooth_general import gram_log,mass_log
                    r0=min(r,Q(5,2)*a)
                    den0=denominator(r0,min(a,r0),ell,tau*stop)[0]
                    finite_aux=a*tau*stop<=Q(48,5) and r0*tau*stop<=25
                    if finite_aux:den0=den0.max(gram_log(r0,a,ell,tau*stop))
                    if not den0>0:continue
                    rel=ball((r0-r)*ell).exp()
                    def k0(rad):return arb('3.335677').min(arb('1.599904')+arb('38.15809')*ball(-rad*ell/2).exp())
                    kbig,ksmall=k0(r),k0(r0)
                    if finite_aux:ksmall=ksmall.min(mass_log(r0,a,ell,tau*stop))
                    for alpha in (Q('.05'),Q('.1'),Q('.2'),Q('.3'),Q('.4')):
                        try:pm=pairfee(t,t1,c,r,g,d,alpha)
                        except ValueError:continue
                        col=[]
                        for amp,v in zip(amps,sub[1:]):
                            frac=peak(T-HALF+tau*(v-t1),L,stop)/2
                            def fee(y,k,dg):return amp*y*(y/(4*ball(delta))).min(1)*k/(ball(ell*(1-delta))*dg)
                            cross=fee(frac*rel,kbig*ksmall,den*den0)
                            small=fee(frac*rel**2,ksmall**2,den0**2)
                            mean=amp*(ball(1-alpha**2)/den+ball(alpha**2)/den0)
                            col.append(mean+pm+ball(2*alpha*(1-alpha))*cross+ball(alpha**2)*small)
                        block(col,ball((1-alpha)**2)*val,'Fourier-square',str(T))
        if 'Rosser' in met:
            rlevels={Q(lev)+Q(k,1000) for k in (-8,-4,-2,0,2,4,8)} if full else {Q(lev)}
        else:
            rlevels={Q('.505'),Q('.515'),Q('.525'),Q('.535')} if full and t<Q('.42') else set()
        if lock is not None:rlevels=set(map(Q,lock['rosser']))
        for T in rlevels:
            sigma=T/tau-t1
            capmax=min(sigma,max(a,min(t,pair_cap(t1))))
            caps={capmax,min(capmax,max(a,Q('13.1')/ell))}
            if met=='free-Rosser':caps.add(min(capmax,Q(kind)))
            elif met=='finite-Rosser' and capmax>a and kind[6:]:
                caps.add(a+Q(kind[6:])*(capmax-a))
            for c in caps:
                if not (0<c<=t and c<=capmax and 1<=sigma/c<=16 and ball(c*ell)>arb(s.S5_END).log() and ball(sigma*ell)>arb(100000).log()):continue
                cut=min(c,sigma/3)
                if cut>a:assert cut<=t and cut<=pair_cap(t1)
                try:pc=pairfee(t,t1,cut)
                except ValueError:continue
                m=s._rosser(True,c,sigma,ell)
                fee=ball(tau*(W-w(t))/(1-delta))*integrated.odd(t*tau,t1*tau,T-tau*t1,L,stop,delta)
                block([amp*m+pc for amp in amps],fee,'Fourier-Rosser',str(T))
        block(direct,arb(0),'pointwise',None)
        cost,pick,err,method,level=min(blocks,key=lambda x:float(x[0]))
        return cost,sub,pick,err,method,[met,lev,kind],dict(fourier=method,square=([level] if method=='Fourier-square' else sorted({v for v in used if v}) if method=='pointwise' else []),rosser=([level] if method=='Fourier-Rosser' else []))

    raw=data['rows']
    qq=[shift(Q(raw[0][0]))]+[shift(Q(row[1])) for row in raw]
    assert qq[0]==b and qq[-1]==U
    path={0:(arb(0),None,None)}
    for i,t in enumerate(qq[:-1]):
        for step in ((1,2,4,8) if merge else (1,)):
            j=i+step
            if j>len(raw):continue
            if step>1 and qq[j]-t>Q('.037'):continue
            met,lev,kind=raw[i+(step-1)//2][2]
            if step>1 and met=='wheel':continue
            take=one(t,qq[j],met,lev,kind,step>1,raw[i][3] if len(raw[i])>3 and step==1 else None)
            cost=path[i][0]+take[0]
            if j not in path or float(cost)<float(path[j][0]):path[j]=(cost,i,take)
    j=len(raw);selected=[]
    while j:
        _,j,take=path[j];selected.append(take)
    if save:
        out={'exponents':[str(tau),str(a),str(b)],'rows':[[str(q[1][0]),str(q[1][-1]),q[5],q[6]] for q in reversed(selected)]}
        Path(save).write_text(json.dumps(out,separators=(',',':')),encoding='utf8')
    for _,sub,pick,err,method,_,_ in reversed(selected):
        assert edges[-1]==sub[0]
        counts[method]+=1;edges.extend(sub[1:]);cols.extend(pick);oscill+=err
    assert edges[-1]==U and len(cols)+1==len(edges)
    charge=ext.score(edges,cols,ell)+oscill
    print('slab',L,stop,'params',tuple(map(str,(tau,a,b))),'delta',delta,'grant',npos.str(15),'cost',charge.str(15),'osc',oscill.str(10),'choices',dict(counts),'margin',(npos-charge).str(15),flush=True)
    return npos-charge


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('L',type=int);p.add_argument('stop',type=int);p.add_argument('--delta',type=Q,default=Q(1,5));p.add_argument('--params',nargs=3,type=Q);p.add_argument('--save',type=Path);p.add_argument('--merge',action='store_true');p.add_argument('--witness',default='tune_s8_witness_335.json');p.add_argument('--vector',action='store_true');p.add_argument('--mix-step',type=int,default=2);p.add_argument('--mix-fine',type=int,default=2400);p.add_argument('--u',type=Q);p.add_argument('--wide-pairs',action='store_true');p.add_argument('--tilt',action='store_true');p.add_argument('--singletons',action='store_true');p.add_argument('--mix',type=int);p.add_argument('--block',action='store_true');p.add_argument('--full',action='store_true')
    p.add_argument('--scale',type=Q,default=Q(1))
    ap=p.parse_args()
    data=json.loads((HERE/ap.witness).read_text())
    density=None
    if ap.block:
        from finite8_blocks import UniformDensity,verify
        rows=json.loads((HERE/'finite8_blocks.json').read_text());verify(rows);density=UniformDensity(rows)
    from cert_build_parameters import vary
    from contextlib import nullcontext
    from shape_s8 import multiplier
    with vary(*(ap.params or tuple(map(Q,data["exponents"][:3]))),ap.u), (multiplier(ap.scale) if ap.scale!=1 else nullcontext()):
        supplied=None
        if ap.mix:
            from smooth_general import run
            supplied=run(ap.L,ap.stop,*ap.params,ap.delta,ap.mix,ap.mix_step,retain=True,fine=ap.mix_fine,tilt=ap.tilt,singletons=ap.singletons)
        outer(data,ap.L,ap.stop,ap.delta,ap.params,ap.full,density,supplied,ap.merge,ap.save,ap.wide_pairs,ap.vector,ap.scale)

