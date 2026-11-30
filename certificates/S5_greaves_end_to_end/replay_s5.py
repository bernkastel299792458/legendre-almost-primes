"""Replay frozen Greaves sieves with exact endpoints and outward ball budgets."""
import csv
import json
from collections import Counter,defaultdict
from main_s5 import *
from ledger_s5 import joint_method_detail
from pair_s5 import pair_cell, pair_factor
from direct_rosser_s5 import direct_rosser_cell,direct_rosser_detail
from positive_bplus import positive_select,positive_b_bound
from main_s5 import _rosser
from positive_buchstab import base_buchstab
from engine_s5 import direct_square

def replay(data,L,stop,writer=None,verbose=True,pair_writer=None,positive_writer=None):
    tau,a,b,Tbase,Tpos,H=map(Q,data['exponents'])
    assert stop is None or stop>=L
    ell=tau*L
    U,V,W=weight_params(tau)
    def weight(u): return s5_weight(u,U,V)
    pg,fg,mg,mp,bg=data['grids']
    pos=positive_select(tau,L,a,b,mg,Tbase,Tpos,mp,witness=data['marked'])
    base,extra,root=base_buchstab(tau,L,b,Tbase,Q('.15'),bg,witness=data['root'])
    if positive_writer is not None:
        positive_rows(data,L,stop,positive_writer,pos["rem_base"])
    names=('joint','pairs','abs_error','pair_error')
    heights={k:[] for k in names}
    edges=[b]
    binary=defaultdict(lambda:arb(0))
    frequencies=defaultdict(lambda:arb(0))
    gaps=defaultdict(list)
    methods=Counter()
    t=b
    for i,(end,kind,level) in enumerate(data['rows']):
        t1,T=Q(end),Q(level)
        assert t<t1<=U and T>tau*t1
        amp=ball(tau*(W-weight(t)))
        osc,absolute=arb(0),arb(0)
        direction=''
        if kind.startswith('Rosser'):
            ratio=Q(kind[6:]) if len(kind)>6 else Q(1)
            assert 0<=ratio<=1
            j,pm,pe,osc=direct_rosser_cell(t,t1,ell,tau,T,H,a,pg,weight,W,stop,cap_ratio=ratio)
            sigma=T/tau-t1
            cap=min(sigma,max(a,min(t,(1-t1)/2)))
            if cap>a:
                cap=a+ratio*(cap-a)
            r=Q(0)
            total,k,gap,pieces,direction=direct_rosser_detail(t*tau,t1*tau,T-t1*tau,L,ctx.prec)
            assert osc.overlaps(amp*total)
            method='Rosser'
        else:
            family,*cut=kind.split('@')
            assert family in ('B','abs')
            r=(T/tau-t1)/2
            cap=min(t,r,(1-t1)/2)
            if cut:
                ratio=Q(cut[0]); assert len(cut)==1 and 0<=ratio<=1
                lo=min(cap,max(a,r/2))
                cap=lo+ratio*(cap-lo)
            assert 0<cap<=min(t,r) and 2*cap+t1<=1 and r<=2*cap
            g,d=gram(r,cap,ell)
            j=1/(g if stop is None else g+d/ball(tau*stop))
            pm,pe=pair_cell(t,t1,r,cap,ell,tau,H,a,pg,g,d,weight,W,stop)
            if family=='abs':
                gap=Q(1,2)-T
                absolute=direct_square(r,ell,g,d,gap,L)
                method,k,pieces='abs',None,[]
            else:
                method,total,k,gap,pieces=joint_method_detail(t*tau,t1*tau,r*tau,cap*tau,L)
                osc=amp*total
        if pair_writer is not None:
            cut=min(cap,sigma/3) if kind.startswith('Rosser') else cap
            if cut>a:
                pedges=mesh(a,cut,pg)
                qm=prime_integral([t,t1],[arb(1)],ell,True)[0]
                for u,v in zip(pedges,pedges[1:]):
                    unpaid=ball(weight(v))
                    if not kind.startswith('Rosser'):
                        lam=singleton(u,r,cap,ell,g,d)
                        unpaid=(unpaid-ball(W-weight(t1))*lam**2).max(0)
                    if unpaid.is_zero():
                        continue
                    m,e=pair_factor(t,t1,v,ell,tau,H,unpaid,stop)
                    p_mass=prime_integral([u,v],[arb(1)],ell,True)[0]
                    inner=(H/tau-t1-v)/2
                    pair_writer.writerow([L,stop or 'inf',i,str(u),str(v),str(t),str(t1),str(H),
                                          str(inner),str(min(t,inner)),unpaid.str(16),
                                          (m*p_mass*qm).str(16),(e*p_mass*qm).str(16)])
        assert osc.is_finite()
        methods[method]+=1
        gaps[method].append(gap)
        binary[method]+=osc
        for name,v in zip(('DC','diagonal','spacing_or_Poisson','zero','positive','small_d'),pieces):
            frequencies[name]+=amp*v
        sub=mesh(t,t1,fg)
        w=[ball(W-weight(u)) for u in sub[:-1]]
        entries=([v*j for v in w],[pm]*len(w),
                 [v*absolute*(-ball((t1-hi)*ell)).exp() for v,hi in zip(w,sub[1:])],[pe]*len(w))
        edges.extend(sub[1:])
        for nm,values in zip(names,entries):
            heights[nm].extend(values)
        if writer is not None:
            values=[prime_integral(sub,col,ell,True)[0] for col in entries]
            writer.writerow([L,stop if stop is not None else 'inf',i,str(t),str(t1),kind,method,str(T),
                             str(r),str(cap),str(k or 0),str(gap),direction,*[v.str(16) for v in values],osc.str(16)])
        t=t1
    assert t==U and edges[0]==b and edges[-1]==U
    costs={k:prime_integral(edges,hs,ell,True)[0] for k,hs in heights.items()}
    main=base+pos['positive']-costs['joint']-costs['pairs']-pos['square']
    multiplicative=pos['rem_base']+extra+pos['rem_positive']+costs['abs_error']+costs['pair_error']+sum(binary.values(),arb(0))
    margin=main-multiplicative
    if verbose:
        print('L',L,'to',stop or 'inf','tau,a,b,Tbase,Tpos,H',*data['exponents'],'rows',dict(methods),'root',root)
        for name,v in dict(base=base,positive=pos['positive'],bad_square=pos['square'],**costs,root_abs=pos['rem_base'],
                       root_extra=extra,positive_abs=pos['rem_positive_abs'],positive_B=pos['rem_positive_B'],
                       **{'osc_'+k:v for k,v in binary.items()}).items():
            print(' ',name,v.str(17))
        print('oscillation terms excluding the positive families', {k:v.str(10) for k,v in frequencies.items()})
        print('min power gap for each q method',{k:str(min(v)) for k,v in gaps.items()})
        print('net main',main.str(19),'total remainder',multiplicative.str(19),'margin',margin.str(21),flush=True)
    return margin

ROW_HEADER=['L','Lstop','block','t','t1','sieve','method','T','r_or_zero','sieve_cap','kappa','min_gap','direction',
            'local_joint_main','local_pair_main','local_abs_error','local_pair_error','osc_error']

PAIR_HEADER=["L","Lstop","block","p_lo","p_hi","q_lo","q_hi","H","radius","cap","amplitude","local_main","local_error"]
def positive_rows(data,L,stop,writer,root_abs):
    """Local main and error bounds, before combining neighboring Abel endpoints."""
    tau,a,b,base,mark,_=map(Q,data['exponents'])
    _,_,fine,coarse,root_grid=data['grids']
    U,V,W=weight_params(tau)
    ell=tau*L
    c0=Q(data['root']['c'])
    writer.writerow([L,stop or 'inf','base',1,'','','abs',str(base),str(c0),
                     (ball(W)*lower(c0,base/tau,ell)).str(18),root_abs.str(18)])
    for family,edges,plans,sign in (
        ('root prime',mesh(c0,b,root_grid) if c0<b else [b],data['root']['levels'],-1),
        ('marked prime',mesh(a,b,coarse),data['marked'],1)):
        assert len(edges)==len(plans)+1
        for t,t1,plan in zip(edges,edges[1:],plans):
            kind=plan[0]
            T=Q(plan[1])
            sigma=T-tau*t1
            if family=='root prime':
                steps=[t,t1]; weights=[ball(W)]
                main_heights=[ball(W)*_rosser(True,t,sigma/tau,ell)]
                cap=t
                amplitude=ball(W)
            else:
                steps=mesh(t,t1,fine)
                weights=[ball(s5_weight(u,U,V)) for u in steps[:-1]]
                cap=b
                main_heights=[w*lower(b,T/tau-(t1 if kind=='B+' else hi),ell)
                              for w,hi in zip(weights,steps[1:])]
                amplitude=ball(s5_weight(t1,U,V))
            main=prime_integral(steps,main_heights,ell,sign<0)[0]
            if kind=='abs':
                endpoint=(-ball(sigma*L)).exp()
                ratio=((ball(S5_TAG)+endpoint)/2).min(ball(Q(8*24*48,22050)*S5_TAG)+11025*endpoint)
                charge=ratio*ball(ell)/2*(-ball((Q(1,2)-T)*L)).exp()*prime_integral(steps,weights,ell,True)[0]
            else:
                assert kind=='B+'
                charge=ball(tau)*amplitude*positive_b_bound(t*tau,t1*tau,sigma,L,fourier=plan[2])
            writer.writerow([L,stop or 'inf',family,sign,str(t),str(t1),kind,str(T),str(cap),main.str(18),charge.str(18)])
