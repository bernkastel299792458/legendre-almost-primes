"""Certified per-cell radius and wheel choices on [130,131], with actual pair costs."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import argparse
import json
import math
import numpy as np
from flint import arb
import finite_130 as f
from finite_130 import ball, gram, gram_prefix, mesh, weight_params, s5_weight, prime_integral
from joint_signed import signed_cap, install_pair
from extension_large import fixed_row
from extension_wheel import upper, smooth_limit, MAX_K
from finite_low_smooth import restricted
from finite_low_weights import curves,cap_choices
import main_s5 as s
import pair_s5 as pair


def score(edges,heights,ell):
    return prime_integral(edges,heights,ell,True)[0]


@lru_cache(maxsize=32768)
def denominator(r,c,ell,top):
    g,d=gram(r,c,ell)
    den=g+d/ball(top)
    if r==c and f.last(ball(r*top))<=f.MAXR:
        G,_=gram_prefix()
        cand=None
        for j in range(64):
            lo=ell+(top-ell)*j/64
            hi=lo+(top-ell)/64
            v=arb(int(G[f.last(ball(r*lo))]))/(1<<48)/ball(hi)
            cand=v if cand is None else cand.min(v)
        den=den.max(cand)
    return den,g,d


@lru_cache(maxsize=65536)
def full_upper(y):
    assert y>=0
    j=f.last(ball(y))
    if j<=f.MAXR:
        G,_=gram_prefix()
        return (arb(int(G[j]))+j)/(1<<48)
    return ball(y)+arb('1.48')


def pair_ledger(t,t1,r,c,ell,tau,H,a,pg,g,d,den,w,W,pair_smooth):
    if a>=c:
        return arb(0)
    es=mesh(a,c,pg)
    heights=[]
    for u,v in zip(es,es[1:]):
        lam=s.singleton(u,r,c,ell,g,d)
        # Bound the numerator by the unrestricted finite sum up to R/p.
        lp=ball(u*ell)
        s0=arb(1) if r<=u else 1-(1+1/(lp.exp()-1))*full_upper((r-u)*tau*131)/(den*ball(ell))
        lam=lam.max(s0)
        unpaid=(ball(w(v))-ball(W-w(t1))*lam**2).max(0)
        if unpaid.is_zero():
            heights.append(arb(0))
            continue
        candidates=[]
        if tau*(t1+v)<Q(1,2):
            candidates.append(unpaid*upper(pair_smooth,MAX_K,tau,130,131,t1+v)[0])
        for h0 in (H,Q('.494'),Q('.5')):
            if h0<=tau*(t1+v):
                continue
            m,e=pair.pair_factor(t,t1,v,ell,tau,h0,unpaid,131)
            candidates.append(m+e)
        if not candidates:
            raise ValueError('unpaid pair above available levels')
        k=candidates[0]
        for v0 in candidates[1:]:
            k=k.min(v0)
        heights.append(k)
    return score(es,heights,ell)


def run(data,grid=320,step=2,oscillatory=False):
    tau,a,b,Tb,Tp,H=map(Q,data['exponents'])
    U,V,W=weight_params(tau)
    pg,fg,mg,coarse,_=data['grids']
    ell,top=tau*130,tau*131
    levels=[Q(record[2]) for record in data['rows']]
    tag=data.get('tag',463181)
    if tag==463181:
        pos=f.positive_select(tau,130,a,b,mg,Tb,Tp,coarse,witness=data['marked'])
    else:
        from finite_low_tag import remainder
        pos=remainder(data,tag)
    main,bad=f.new_positive(data,tau,a,b,Tb,Tp,pos,tag)
    grant=main-bad-pos['rem_base']-pos['rem_positive']
    print('grant',grant.str(16),flush=True)
    def w(u):
        return s5_weight(u,U,V)
    if not hasattr(s,'pair_factor'):
        # extension_large.fixed_row accepts S5's single-file namespace.
        from types import SimpleNamespace
        large_ns=SimpleNamespace(mesh=mesh,weight_params=weight_params,pair_factor=pair.pair_factor)
    else:
        large_ns=s
    install_pair()
    smooth=smooth_limit(ball(a*ell),MAX_K)
    pair_smooth=smooth_limit(ball(b*ell),MAX_K)
    curve=curves(smooth,MAX_K)
    old_edges=[Q(j[0]) for j in data['rows']]
    tess=mesh(b,U,grid) if grid else [b,*old_edges]
    entries=[]
    edges=[b]
    old=0
    for t,t1 in zip(tess,tess[1:]):
        while old_edges[old]<t1:
            old+=1
        sub=mesh(t,t1,fg)
        amps=[ball(W-w(u)) for u in sub[:-1]]
        wheel=[h*upper(smooth,MAX_K,tau,130,131,v)[0] for h,v in zip(amps,sub[1:])]
        large=fixed_row(large_ns,t,t1,tau,130,131,a,H,pg,fg,w,W,sub,amps,score)
        if large:
            wheel=[i.min(j) for i,j in zip(wheel,large[2])]
        rows=[('paid',wheel,[arb(0)]*len(wheel))]
        center=levels[old]
        for v0 in set([center]+[center+Q(j,1000) for j in range(-12,13,step)]):
            r=(v0/tau-t1)/2
            c=min(t,r,(1-t1)/2)
            if not (0<c<=r<=2*c) or (c<r and c*ell<7):
                continue
            den,g,d=denominator(r,c,ell,top)
            try:
                pc=pair_ledger(t,t1,r,c,ell,tau,H,a,pg,g,d,den,w,W,pair_smooth)
            except ValueError:
                continue
            decay=ball((v0-Q(1,2))*(131 if v0>Q(1,2) else 130)).exp()
            cap=signed_cap(ball(r*ell))
            if c<r:
                cap=cap.min(restricted(r,c,ell,top,f.ctx.prec))
            fee=cap*decay/(2*ball(ell)*den**2)
            # The square support and radius are frozen independently on each selected fine cell.
            rows.append((str(v0),[h/den+pc for h in amps],
                         [h*fee*ball((v-t1)*ell).exp() for h,v in zip(amps,sub[1:])]))
        for i,(u,v) in enumerate(zip(sub,sub[1:])):
            entries.append([(typ,row[i],fee[i]) for typ,row,fee in rows])
            qi=ball((tau*v-Q(1,2))*130).exp()/2
            for typ,kmain,kfee in cap_choices(curve,ball(top),qi):
                entries[-1].append((typ,amps[i]*kmain,amps[i]*kfee))
        edges.extend(sub[1:])
    assert edges[0]==b and edges[-1]==U and len(entries)==len(edges)-1
    blocks=[]
    if oscillatory:
        from finite_fourier import select
        index={e:i for i,e in enumerate(edges)}
        for og in (40,80):
            path=mesh(b,U,og)
            for t,t1 in zip(path,path[1:]):
                if t not in index or t1 not in index:
                    continue
                i,j=index[t],index[t1]
                for level in (.500,.510,.520,.530,.540,.550,.560):
                    T=Q(str(level))
                    r=(T/tau-t1)/2
                    c=min(t,r,(1-t1)/2)
                    if not (0<c<=r<=2*c) or (r>c and c*ell<7):
                        continue
                    den,g,d=denominator(r,c,ell,top)
                    try:
                        pc=pair_ledger(t,t1,r,c,ell,tau,H,a,pg,g,d,den,w,W,pair_smooth)
                    except ValueError:
                        continue
                    _,bv,*_=select(t*tau,t1*tau,r*tau,c*tau,130,131)
                    osc=ball(tau*(W-w(t)))*bv
                    if osc>arb('.01'):
                        continue
                    vals=[ball(W-w(u))/den+pc for u in edges[i:j]]
                    blocks.append((i,j,vals,osc))
        print('oscillatory candidates below .01',len(blocks),flush=True)
    price=4.
    best=None
    for _ in range(12):
        fixed,charge=[],[]
        labels=Counter()
        for row in entries:
            lab,a0,b0=min(row,key=lambda v:float(v[1])+float(v[2])/price)
            labels[lab]+=1
            fixed.append(a0)
            charge.append(b0)
        osc=arb(0)
        used=set()
        oc=0
        for i,j,vals,fee0 in blocks:
            if any(k in used for k in range(i,j)):
                continue
            if score(edges[i:j+1],vals,ell)+fee0 < score(edges[i:j+1],fixed[i:j],ell)+score(edges[i:j+1],charge[i:j],ell)/price:
                fixed[i:j]=vals
                charge[i:j]=[arb(0)]*(j-i)
                osc+=fee0
                used.update(range(i,j))
                oc+=1
        room=grant-score(edges,fixed,ell)-osc
        fee=score(edges,charge,ell)
        if not room>0:
            price*=1.8
            continue
        ratio=fee/room
        print('grid',grid,'step',step,'price',price,'room',room.str(16),'fee',fee.str(16),
              'ratio',ratio.str(16),'paid/tilted cells',labels['paid'],labels['tilted'],'Fourier blocks',oc,flush=True)
        if best is None or ratio.mid()<best[0].mid():
            best=ratio,room,fee
        if abs(price-float(ratio))<1e-8:
            break
        price=float(ratio)
    assert best is not None
    print('best tested ratio, room, fee',*(v.str(18) for v in best))
    return best[1:]


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--grid',type=int,default=320)
    parser.add_argument('--step',type=int,default=2)
    parser.add_argument('--osc',action='store_true')
    parser.add_argument('--tag-trial',action='store_true')
    args=parser.parse_args()
    data=json.loads(Path(__file__).with_name('profile130.json').read_text())
    if args.tag_trial:
        from finite_low_tag import plan
        data=plan(data)
    run(data,args.grid,args.step,args.osc)
