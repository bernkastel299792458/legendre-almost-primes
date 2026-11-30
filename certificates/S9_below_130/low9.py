"""S9 finite-slab ledger driver; all inputs use exact rational numbers."""
import sys
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'S8_close_seam'))
import smooth_general as gen
import tag9


def evaluate(lo,hi,params,grid=160,fine=1200,step=2):
    gen.opt.s.DEGREE_SLACK = Q(1,10**8)
    gen.positive_candidates = tag9.positive_candidates
    return gen.run(lo,hi,*map(Q,params),grid=grid,fine=fine,step=step)


if __name__ == '__main__':
    small = '--small' in sys.argv
    if small:
        import short9
        import audit9_square
        short9.install()
        audit9_square.install(gen)
    for arg in (v for v in sys.argv[1:] if v!='--small'):
        lo,hi,*params = arg.split(',')
        if small:
            gen.opt.s.DEGREE_SLACK = Q(1,10000)
            gen.positive_candidates = tag9.positive_candidates
            margin = gen.run(int(lo),int(hi),*map(Q,params),grid=160,fine=1200,step=2)
        else:
            margin = evaluate(int(lo),int(hi),params)
        print('S9 candidate',arg,margin.str(16),flush=True)
