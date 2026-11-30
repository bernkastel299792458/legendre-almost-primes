"""Replay or explore explicit connected S8 smoothed slabs."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path
import smooth_general as model


def install_tiers():
    from finite8_square_tiers import load,select
    base=model.wheel_density
    @lru_cache(maxsize=48000)
    def price(smooth,tau,L,stop,v,delta):
        old=base(smooth,tau,L,stop,v,delta)
        if smooth>=1009:
            return old
        h=model.ball(2*(1-delta))*model.ball((Q(1,2)-tau*v)*L).exp()
        lo=Q(int((h.lower()*1024).floor().unique_fmpz()),1024)
        val=load(select(smooth))(lo)
        return old.min(model.ball(tau*stop*val))
    model.wheel_density=price


def replay(slabs, must_cover=True, tilt=False):
    old=None
    for lo,hi,t,a,b,d,g,step,f,*options in slabs:
        if must_cover and old is not None:
            assert lo<=old<hi
        m=model.run(lo,hi,*map(Q,(t,a,b,d)),g,step,fine=f,tilt=tilt or 'tilt' in options)
        print('verified slab' if m>0 else 'nonpositive slab',lo,hi,m.str(20),flush=True)
        if must_cover:
            assert m>0
        old=hi


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--table',type=Path,default=Path(__file__).with_name('finite8_ray.json'))
    p.add_argument('--trial',action='store_true')
    p.add_argument('--tiers',action='store_true')
    p.add_argument('--tilt',action='store_true')
    p.add_argument('--row',nargs=9,action='append')
    ns=p.parse_args()
    if ns.tiers:
        install_tiers()
    if ns.row:
        rows=[[int(l),int(h),t,a,b,d,int(g),int(s),int(f)]
              for l,h,t,a,b,d,g,s,f in ns.row]
    else:
        rows=json.loads(ns.table.read_text(encoding='utf8'))
    replay(rows,not ns.trial,ns.tilt)
