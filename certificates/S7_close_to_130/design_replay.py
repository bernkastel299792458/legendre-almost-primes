"""Rational/Arb replay and local changes of level for a mixed-profile witness."""
import argparse
import json
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from flint import arb, ctx
import extension_certificate as ext
import finite_fourier as ff
from joint_signed import direct_square, install_pair
from extension_wheel import smooth_limit, upper, MAX_K
from main_s5 import mesh, ball, weight_params, s5_weight, gram, prime_integral, _rosser
from pair_s5 import pair_cell, pair_factor
from direct_rosser_s5 import direct_rosser_cell


HERE=Path(__file__).resolve().parent


def evaluate(data,L,stop,refine=True,weight_scale=Q(1),return_parts=False):
    ctx.prec=144
    assert 130<=L<=stop and L>=3
    tau,a,b=(Q(str(data[k])) for k in ('tau','a','b'))
    ell=tau*L
    U,V,W=weight_params(tau)
    name='design_%d_160_%d_%d'%tuple(int(x*1000) for x in (tau,a,b))
    assert list(map(Q,ext.load_plan(name)['exponents']))[:3]==[tau,a,b]
    assert weight_scale>0
    def shape(x,uu,vv): return min(x-vv,weight_scale*9*(uu-Q(1,3))*x*x,uu-vv)
    original=ext.s.s5_weight
    ext.s.s5_weight=shape
    try:
        grant=ext.finite_positive(name,L,stop)
    finally:
        ext.s.s5_weight=original
    if weight_scale>1:
        extra=(weight_scale-1)*9*(U-Q(1,3))*(a*a*ell+2*a+2/ell)
        grant-=ball(extra)/(ball(a*ell).exp()-1)
    H=Q(1,2)-Q('2.2')/L
    smooth=smooth_limit(ball(a*ell),MAX_K)
    cuts=mesh(b,U,160)
    assert len(cuts)==len(data['rows'])+1 and smooth>17 and tau*U<Q(1,2)
    def w(x): return shape(x,U,V)
    def integral(ed,hs): return prime_integral(ed,hs,ell,True)[0]
    edges=[b]; fixed=[]; errors=[]; totalB=arb(0); counts=Counter()
    for i, (t,t1) in enumerate(zip(cuts,cuts[1:])):
        kind,lev=data['rows'][i]
        sub=mesh(t,t1,3200)
        amps=[ball(W-w(u)) for u in sub[:-1]]
        whe=[v*upper(smooth,MAX_K,tau,L,stop,b1)[0] for b1,v in zip(sub[1:],amps)]
        zero=[arb(0)]*len(amps)
        options=[(integral(sub,whe),'wheel',whe,zero,arb(0))]
        def add(tag,base,fee,whole):
            cost=integral(sub,[x+y for x,y in zip(base,fee)])+whole
            options.append((cost,tag,base,fee,whole))
        initial=Q(str(lev)) if lev else Q('.5')
        targets=sorted({initial+Q(j,1000) for j in ((0,-4,4,-8,8) if refine else (0,))})
        for T in targets:
            r=(T/tau-t1)/2
            c=min(t,r,(1-t1)/2)
            if 0<c<=r<=2*c and (r==c or c*ell>=7):
                g,d=gram(r,c,ell)
                try:
                    pm,pe=pair_cell(t,t1,r,c,ell,tau,H,a,360,g,d,w,W,stop)
                except ValueError:
                    pass
                else:
                    base=[v/(g+d/ball(tau*stop))+pm+pe for v in amps]
                    gap=Q(1,2)-T
                    E=direct_square(r,ell,g,d,max(0,gap),L)
                    if gap<0: E*=ball(-gap*stop).exp()
                    rem=[v*E*ball((hi-t1)*ell).exp() for v,hi in zip(amps,sub[1:])]
                    add('abs',base,rem,arb(0))
                    met,cost,*_=ff.select(t*tau,t1*tau,r*tau,c*tau,L,stop)
                    add(met,base,zero,ball(tau*(W-w(t)))*cost)
            if not kind.startswith('Rosser') and not refine: continue
            sigma=T/tau-t1
            cap=min(sigma,max(a,min(t,(1-t1)/2)))
            if sigma<=0 or ball(sigma*ell)<=arb(100000).log():
                continue
            for cp in {cap, min(cap,max(a,Q('13.1')/ell)),min(cap,(a+cap)/2)}:
                if not 1<=sigma/cp<=16 or ball(cp*ell)<=arb(463181).log(): continue
                assert cp<=t
                j=_rosser(True,cp,sigma,ell)
                pm=pe=arb(0)
                cut=min(cp,sigma/3)
                if cut>a:
                    assert 2*cut+t1<=1
                    ped=mesh(a,cut,360)
                    try:
                        pairs=[pair_factor(t,t1,v,ell,tau,H,ball(w(v)),stop) for v in ped[1:]]
                    except ValueError:
                        continue
                    pm,pe=[integral(ped,series) for series in zip(*pairs)]
                cost=ff.odd_rosser(t*tau,t1*tau,T-tau*t1,L,stop,ctx.prec)[0]
                add('Rosser',[v*j+pm+pe for v in amps],zero,ball(tau*(W-w(t)))*cost)
        _,tag,base,fee,cost=min(options,key=lambda item:item[0].mid())
        edges.extend(sub[1:]);fixed.extend(base);errors.extend(fee);totalB+=cost
        counts[tag]+=1
    charge=integral(edges,errors)+totalB
    budget=grant-integral(edges,fixed)
    print('replay',L,stop,'tau',tau,'grant',grant.str(15),'budget for residual B/abs',budget.str(15),
          'charge',charge.str(15),'net',(budget-charge).str(16),dict(counts),flush=True)
    return (budget,charge,budget-charge) if return_parts else budget-charge


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('design',type=int)
    p.add_argument('ends',nargs='+',type=int)
    p.add_argument('--fast',action='store_true')
    p.add_argument('--weight',type=Q,default=Q(1))
    args=p.parse_args()
    data=json.loads((HERE/f'mixed_design_{args.design}.json').read_text(encoding='utf8'))
    install_pair()
    for left,right in zip(args.ends,args.ends[1:]):
        evaluate(data,left,right,not args.fast,args.weight)
