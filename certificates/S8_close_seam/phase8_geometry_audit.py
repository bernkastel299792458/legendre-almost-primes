"""Rebuild the spatial fourth-root ratios as explicit powers and the small-prime measure."""
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import json
import sys
from flint import arb,ctx
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/'S7_close_to_130'),str(HERE.parent/'S5_greaves_end_to_end')]
from cert_build_fourier import cusp_ratio,ball
from finite_fourier import amplitudes
from joint_mean import probabilities,periodic_norms
from joint_lcm_moment import bounds, finite_tail
import ledger_s5
import main_s5


def explicit_series(p,weights):
    base=arb(2)**ball(-p)
    return (sum(w*base**(i+1) for i,w in enumerate(weights))
            +base**(len(weights)+1)/(1-base))


def raw(mode,t,t1,r,c,l,hi,extra):
    p,q,phase=Q(1,4),Q(3,4),Q(1,4)
    weights=amplitudes(r,c,l,hi,ctx.prec)
    if mode=='finite-g-e':
        g,d=main_s5.gram(r,c,l)
        den=g*ball(l)+d
        A,B=p+q+phase+extra,p+q+2*phase
        small=(2,3,5,7)
        large=(11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
        # Exact local mask masses times the same S7 positive zeta upper tail.
        h=ball(A).zeta()*ball(B).zeta()
        for prime in small+large:
            u,v=arb(prime)**ball(-A),arb(prime)**ball(-B)
            h*=(1-u)*(1-v)
            if prime not in small:
                h*=1+u+v
        _,gain1,gain2=probabilities(A,B,ctx.prec)
        res=arb(0)
        def axis(power,cap):
            # 2^extra recovers upper-end orientation of the extra moment.
            return arb(2)**ball(extra)*explicit_series(power+extra,cap)
        u,v=axis(p,weights),axis(q,weights)
        for mask,row in enumerate(periodic_norms(ctx.prec)):
            mass=prod(arb(z)**ball(-A)+arb(z)**ball(-B)
                      for i,z in enumerate(small) if mask>>i&1)
            cap=[w.min(n/den) for w,n in zip(weights,row)]
            un,vn=axis(p,cap),axis(q,cap)
            reson=(arb(15)/8).sqrt()
            res+=mass*(u*v).min(gain1*un*v).min(reson*gain1*u*vn).min(reson*gain2*un*vn)
        return h*res
    pq,pl=(p,q) if mode=='finite-q-out' else (q,p)
    moment,tail=ledger_s5._j_divprofiles(r,l,ctx.prec)
    growth=ball(Q(hi,l))**4
    tab=[v*growth*(weights[i]**2 if i<len(weights) else arb(1)) for i,v in enumerate(moment)]
    tab=[v.min(w) for v,w in zip(tab,bounds(r,c,l,hi,ctx.prec))]
    tab=finite_tail(r,l,hi,weights,tab,tail*growth,ctx.prec)
    count=1+int((ball((t1-t)*hi)/arb(2).log()).upper().floor().unique_fmpz())
    return sum(arb(2)**ball(-i*(pq+extra)) for i in range(count))*sum(
        w*arb(2)**ball(-j*(pl+extra)) for j,w in enumerate(tab))


def check():
    plan=json.loads((HERE/'cert_build_plan.json').read_text(encoding='utf-8-sig'))
    for slab in (plan['upper'][0],plan['upper'][-1]):
        l,h=slab['ends']
        tau,a,b,_=map(Q,slab['params'])
        path=json.loads((HERE/slab['witness']).read_text(encoding='utf-8-sig'))
        st,en,_,lock=next(row for row in path['rows'] if row[3]['fourier']=='Fourier-square')
        assert list(map(Q,path['exponents'][:3]))==[tau,a,b]
        t,t1=Q(st)*tau,Q(en)*tau
        r=(Q(lock['square'][0])-t1)/2
        c=min(t,r,(tau-t1)/2)
        for mode in ('finite-g-e','finite-q-out','finite-lcm-out'):
            reference=raw(mode,t,t1,r,c,l,h,Q(1,4))/raw(mode,t,t1,r,c,l,h,Q(0))
            candidate=cusp_ratio(mode,t,t1,r,c,l,h)
            assert reference.overlaps(candidate)
            print(l,h,mode,'direct',reference.str(14),'certificate',candidate.str(14))


if __name__=='__main__':
    ctx.prec=144
    check()
