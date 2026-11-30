"""Pay wheel and oscillatory alternatives at face value; isolate the residual charge."""
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
import json
import argparse
from flint import arb
from finite_130 import verify, ball, weight_params, s5_weight, prime_integral
from finite_fourier import select
from extension_wheel import upper, smooth_limit, MAX_K


def run(data):
    details = {}
    levels = [Q(row[2]) for row in data['rows']]
    old_room, old_fee = verify(True,data,levels,details)
    tau,a,b,*_ = map(Q,data['exponents'])
    ell = 130*tau
    U,V,W = weight_params(tau)
    edges = details['edges']
    assert edges[0]==b and edges[-1]==U
    mass = lambda es, hs: prime_integral(es,hs,ell,True)[0]
    fixed, fees = details['fixed'], details['fee']
    smooth = smooth_limit(ball(a*ell),MAX_K)
    wheel = [ball(W-s5_weight(lo,U,V))*upper(smooth,MAX_K,tau,130,131,hi)[0]
             for lo,hi in zip(edges,edges[1:])]
    ends = {t:i for i,t in enumerate(edges)}
    rows = []
    left = b
    for record,level in zip(data['rows'],levels):
        end = Q(record[0])
        r = (level/tau-end)/2
        c = min(left,r,(1-end)/2)
        mode, value, *_ = select(left*tau,end*tau,r*tau,c*tau,130,131)
        idx, stop = ends[left],ends[end]
        amp=ball(tau*(W-s5_weight(left,U,V)))
        rows.append((idx,stop,mode,amp*value))
        left=end
    def evaluate(factor):
        factor=ball(factor)
        fixed_part, fee_part, osc = [],[],arb(0)
        counts=Counter()
        for i,j,mode,osc_bound in rows:
            cr=[]; fr=[]; labels=[]
            for k in range(i,j):
                if wheel[k].mid() < (fixed[k]+fees[k]/factor).mid():
                    cr.append(wheel[k]); fr.append(arb(0)); labels.append('wheel')
                else:
                    cr.append(fixed[k]); fr.append(fees[k]); labels.append('abs')
            ee=edges[i:j+1]
            if (mass(ee,fixed[i:j])+osc_bound).mid() < (mass(ee,cr)+mass(ee,fr)/factor).mid():
                cr=fixed[i:j];fr=[arb(0)]*(j-i);osc+=osc_bound; labels=[mode]*(j-i)
            fixed_part.extend(cr);fee_part.extend(fr);counts.update(labels)
        room=details['grant']-mass(edges,fixed_part)-osc
        charge=mass(edges,fee_part)
        return room,charge,counts
    factor=Q(1)
    for _ in range(8):
        room,charge,counts=evaluate(factor)
        print('price',str(factor),'room',room.str(14),'fee',charge.str(14),
              'margin',(room-charge).str(14),'fine picks',dict(counts),flush=True)
        if room<=0:
            factor*=2
        else:
            candidate=Q(round(float(charge/room)*100000),100000)
            if candidate==factor:
                break
            factor=candidate
    if room>0:
        ratio=charge/room
        print('remaining signed absolute fee / paid room',ratio.str(18),
              'basepoint log ratio / 130',(ratio.log()/130).str(17))
    return room,charge

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('design',nargs='?',type=Path,default=Path(__file__).with_name('profile130.json'))
    z=p.parse_args()
    run(json.loads(z.design.read_text(encoding='utf8')))
