"""Apply a common admissible Greaves weight to both sides, then restore the modules."""
import argparse
from fractions import Fraction as Q
from contextlib import contextmanager
import smooth_general as general


@contextmanager
def multiplier(scale):
    assert scale>0
    opt=general.opt
    old=(opt.s.s5_weight,opt.s5_weight,general.bad_square)
    def weight(u,U,V):
        return min(u-V,scale*9*(U-Q(1,3))*u*u,U-V)
    def square(*args):
        return old[2](*args)*general.ball(max(scale,1))
    opt.s.s5_weight=opt.s5_weight=weight
    general.bad_square=square
    try:
        yield
    finally:
        opt.s.s5_weight,opt.s5_weight,general.bad_square=old


def run(lo,hi,tau,a,b,delta,scale,**options):
    with multiplier(scale):
        return general.run(lo,hi,tau,a,b,delta,**options)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('L',type=int)
    p.add_argument('scale',type=Q,nargs='+')
    p.add_argument('--slab',type=int,default=1)
    p.add_argument('--design',type=Q,nargs=4,default=list(map(Q,('.52','.068','.201','.32'))))
    p.add_argument('--grid',type=int,default=400)
    p.add_argument('--step',type=int,default=2)
    p.add_argument('--fine',type=int,default=2400)
    args=p.parse_args()
    for k in args.scale:
        print('weight scale',k,flush=True)
        run(args.L,args.L+args.slab,*args.design,k,grid=args.grid,fine=args.fine,step=args.step,tilt=True)
