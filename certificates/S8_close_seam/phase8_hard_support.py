"""Reprice the frozen hard-window design with the actual smooth Rosser support."""
import json
from fractions import Fraction as Q
from pathlib import Path

from smooth_positive import density
from smooth_window import opt, ball, mesh
import finite_low_tag as tag
from flint import arb, ctx


def revised(data):
    s=opt.s
    tau,a,b,tb,tp,_=map(Q,data['exponents'])
    ell,top=tau*130,tau*131
    U,V,W=opt.weight_params(tau)
    _,_,fine,coarse,_=data['grids']
    cuts=mesh(a,b,coarse)
    es=[a]
    for lo,hi in zip(cuts,cuts[1:]):es.extend(mesh(lo,hi,fine)[1:])
    weights=[ball(s.s5_weight(u,U,V)) for u in es[:-1]]
    mass=s.prime_integral(es,weights,ell,True)[0]
    A=ball(s.S5_TAG)
    def fee(T,low):
        assert T<=Q(1,2)-Q(1,130)
        cap=density(ball(low*130)+A.log(),b*top)
        return ball(top)*ball((T-Q(1,2))*130).exp()/2*A*cap
    return ball(W)*fee(tb,tb),mass*fee(tp,tp-tau*b)


def run():
    ctx.prec=144
    path=Path(__file__).resolve().parent.parent/'S7_close_to_130'
    data=tag.plan(json.loads((path/'profile130.json').read_text(encoding='utf8')))
    old=tag.remainder(data,data['tag'])
    oldfee=old['rem_base']+old['rem_positive']
    newfee=sum(revised(data))
    # Directed bounds for the same frozen design in phase8_low_full.log.
    room=arb('0.0429400866813793343')
    cost=arb('0.0455737533932044192')
    gain=oldfee-newfee
    print('old fee',oldfee.str(20),'new fee',newfee.str(20),'gain',gain.str(20))
    print('updated room', (room+gain).str(20),'charge',cost.str(20),
          'ratio',(cost/(room+gain)).str(20),'margin',(room+gain-cost).str(20))


if __name__=='__main__':
    run()
