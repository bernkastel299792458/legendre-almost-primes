"""Replay the S7 tag 302831 slab with the 210-phase grouped Selberg error."""
import argparse
import json
import sys
from pathlib import Path
from functools import lru_cache
from fractions import Fraction as Q

S7 = Path(__file__).resolve().parent.parent/'S7_close_to_130'
sys.path.insert(0, str(S7))
import finite_low_opt as low
import finite_low_smooth as restricted
from finite_low_tag import plan
from phase8_kernel import phase_cap, phase_kernel, install_pair, ball


def run(grid, use_lp, full_wheel, hard_support=False):
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(line_buffering=True)
    if hard_support:
        from phase8_hard_support import revised
        import finite_low_tag as tag
        original_tag=tag.remainder
        def reprice(data,prime):
            ledger=original_tag(data,prime)
            ledger['rem_base'],ledger['rem_positive']=revised(data)
            return ledger
        tag.remainder=reprice
    original_constants = restricted.constants
    @lru_cache(maxsize=1)
    def phase_classes(precision):
        *other, _ = original_constants(precision)
        return (*other, [[ball(v) for v in row] for row in phase_kernel()])
    restricted.constants = phase_classes
    low.signed_cap = phase_cap
    low.install_pair = install_pair
    if use_lp or full_wheel:
        from finite8_blocks import UniformDensity, verify
        rows=json.loads(Path(__file__).with_name('finite8_blocks.json').read_text(encoding='utf8'))
        verify(rows)
        density=UniformDensity(rows)
        if full_wheel:
            from finite8_square_table import load as load_squares
            from finite8_tiny import exact
            from finite8_short import bound as short
            squares=load_squares()
            base=short()
            verified=exact(320)
            caps=[0,*base.caps]
            for k in range(1,321):
                caps[k]=min(caps[k],verified[k])
            for k in range(321,len(caps)):
                caps[k]=min(caps[k],min(verified[i]+caps[k-i] for i in range(1,321)))
            short_bound=UniformDensity([(i,caps[i]) for i in range(1,len(caps))])
        old=low.upper
        @lru_cache(maxsize=65536)
        def lp_upper(smooth,limit,tau,left,stop,v):
            value,choice=old(smooth,limit,tau,left,stop,v)
            if smooth>=61:
                hh=2*ball((Q(1,2)-tau*v)*left).exp()
                lo=Q(int((hh*1024).lower().floor().unique_fmpz()),1024)
                value=value.min(ball(tau*stop*density(lo)))
                if full_wheel and smooth>=1009:
                    value=value.min(ball(tau*stop*min(squares(lo),short_bound(lo))))
            return value,choice
        low.upper=lp_upper
    data = plan(json.loads((S7/'profile130.json').read_text(encoding='utf8')))
    room,fee=low.run(data, grid)
    if hard_support and full_wheel and grid==3200:
        assert room>fee
        print('verified hard window [130,131] margin', (room-fee).str(20))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--grid', type=int, default=3200)
    parser.add_argument('--lp',action='store_true')
    parser.add_argument('--full-wheel',action='store_true')
    parser.add_argument('--hard-support',action='store_true')
    args=parser.parse_args()
    run(args.grid,args.lp,args.full_wheel,args.hard_support)
