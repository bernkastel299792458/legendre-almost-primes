"""Arb ledger for the averaged inner window on the whole slab 130 <= L <= 131."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path
import sys

import numpy as np
from flint import arb
from smooth_moment import moment_cap

HERE = Path(__file__).resolve().parent
S7 = HERE.parent/'S7_close_to_130'
sys.path.insert(0,str(S7))
import finite_low_opt as opt
import finite_low_tag as tag
import extension_wheel as wheel
import joint_signed

ball, score, mesh = opt.ball, opt.score, opt.mesh


def smooth_upper(smooth,limit,tau,L,stop,v,delta):
    hull,cross = wheel.candidates(smooth,limit)
    assert tau*v<Q(1,2)
    qi=ball((tau*v-Q(1,2))*L).exp()/(2*ball(1-delta))
    i=max(0,np.searchsorted(cross,float(qi.mid()),side='right')-1)
    a,b,*_ = hull[i]
    value=ball(a)+qi*ball(b)
    if smooth>=19 and qi>arb(1)/5000:
        length=Q(int((1024/qi).lower().floor().unique_fmpz()),1024)
        assert length>=1
        value=value.min(ball(wheel.short_density(length)))
    return value*ball(tau*stop)


def positive(data,delta,tb,tp):
    data=dict(data)
    exponents=data['exponents'][:]
    exponents[3:5]=map(str,(tb,tp))
    data['exponents']=exponents
    data['marked']=[['abs',str(tp),None] for _ in data['marked']]
    tau,a,b,*_=map(Q,exponents)
    p=tag.remainder(data,data['tag'])
    main,square=opt.f.new_positive(data,tau,a,b,tb,tp,p,data['tag'])
    # The effective modulus in the odd count is 2pd < 2 A_* x^T.
    def factor(T):
        return (ball(Q(10331,100000))*ball((T-Q(1,2))*130).exp()/(4*ball(delta))).min(1)
    return main-(square+p['rem_base']*factor(tb)+p['rem_positive']*factor(tp))/ball(1-delta)


def _evaluate(grid,delta,splits,level_step,use_phase):
    assert 0<delta<=Q(1,2)
    data=tag.plan(json.loads((S7/'profile130.json').read_text()))
    tau,a,b,_,_,H=map(Q,data['exponents'])
    U,V,W=opt.weight_params(tau)
    ell,top=tau*130,tau*131
    def w(t):
        return opt.s5_weight(t,U,V)
    pos=[]
    for g,j in splits:
        tb,tp=Q(1,2)-Q(g,130),Q(1,2)-Q(j,130)
        grant=positive(data,delta,tb,tp)
        print('positive offsets',g,j,'grant',grant.str(13),flush=True)
        pos.append(grant)
    grant=max(pos,key=float)
    opt.install_pair()
    base_pair=opt.pair.pair_factor
    def smooth_pair(t,t1,v,ell,tau,H,unpaid,stop):
        m,e=base_pair(t,t1,v,ell,tau,H,unpaid,stop)
        # Every p q [d,e] is at most x^H in this S5 square.
        factor=(ball((H-Q(1,2))*130).exp()/(8*ball(delta))).min(1)
        return m,e*factor/ball(1-delta)
    opt.pair.pair_factor=smooth_pair
    opt.upper=lambda *args:(smooth_upper(*args,delta),None)
    cap_function = joint_signed.signed_cap
    if use_phase:
        from phase8_kernel import phase_cap
        cap_function=phase_cap
    smooth=wheel.smooth_limit(ball(a*ell),wheel.MAX_K)
    pair_smooth=wheel.smooth_limit(ball(b*ell),wheel.MAX_K)
    outer=mesh(b,U,grid)
    # A different radius may be used in each cell. Abel summation is global.
    edges=[b]
    entries=[]
    for t,t1 in zip(outer,outer[1:]):
        sub=mesh(t,t1,3200)
        amps=[ball(W-w(u)) for u in sub[:-1]]
        rows=[[('wheel',amp*smooth_upper(smooth,wheel.MAX_K,tau,130,131,v,delta),arb(0))]
              for amp,v in zip(amps,sub[1:])]
        for lev in range(468,539,level_step):
            T=Q(lev,1000)
            r=(T/tau-t1)/2
            c=min(t,r,(1-t1)/2)
            if not (0<c<=r<=2*c) or (c<r and c*ell<7):
                continue
            den,g,d=opt.denominator(r,c,ell,top)
            try:
                pc=opt.pair_ledger(t,t1,r,c,ell,tau,H,a,360,g,d,den,w,W,pair_smooth)
            except ValueError:
                continue
            lr=ball(r*ell)
            cap=cap_function(lr)
            mc=moment_cap(lr)
            for row,v,amp in zip(rows,sub[1:],amps):
                exponent=T-Q(1,2)+tau*(v-t1)
                ratio=ball(exponent*(131 if exponent>=0 else 130)).exp()/2
                # ratio bounds qR^2/h; numerator bounds coefficients after inversion.
                fee=amp*ratio*cap.min(mc*ratio/(4*ball(delta)))/(ball(ell*(1-delta))*den**2)
                row.append(('square',amp/den+pc,fee))
        entries.extend(rows)
        edges.extend(sub[1:])
    assert edges[0]==b and edges[-1]==U and len(edges)==len(entries)+1
    for price in (1,1.5,2,3):
        picks=[min(row,key=lambda p:float(p[1])+float(p[2])/price) for row in entries]
        room=grant-score(edges,[r[1] for r in picks],ell)
        fee=score(edges,[r[2] for r in picks],ell)
        print('delta',delta,'grid',grid,'price',price,'room',room.str(13),'fee',fee.str(13),
              'margin',(room-fee).str(14),'ratio',(fee/room).str(11) if room>0 else 'n/a',
              'choices',dict(Counter(r[0] for r in picks)),flush=True)


def evaluate(grid,delta,splits,level_step,use_phase):
    original_upper=opt.upper
    original_pair=opt.pair.pair_factor
    try:
        return _evaluate(grid,delta,splits,level_step,use_phase)
    finally:
        opt.upper=original_upper
        opt.pair.pair_factor=original_pair


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--grid',type=int,default=320)
    parser.add_argument('--delta',type=Q,default=Q(1,5))
    parser.add_argument('--level-step',type=int,default=4)
    parser.add_argument('--offsets',default='2,2;3,2;2,1;3,3')
    parser.add_argument('--phase',action='store_true')
    args=parser.parse_args()
    splits=[tuple(map(Q,p.split(','))) for p in args.offsets.split(';')]
    evaluate(args.grid,args.delta,splits,args.level_step,args.phase)
