import argparse
import contextlib
import io
import itertools
from types import SimpleNamespace
from engine_s5 import compute, Q, ctx
p=argparse.ArgumentParser()
p.add_argument('L',type=int)
p.add_argument('--taus',default='525,535,545,555')
p.add_argument('--bs',default='195,210,225,240,255')
p.add_argument('--as_',default='0')
p.add_argument('--qgrid',type=int,default=160)
p.add_argument('--stop',type=int)
a=p.parse_args()
ctx.prec=144
for ti,bi,ai in itertools.product(*[map(int,s.split(',')) for s in (a.taus,a.bs,a.as_)]):
    tau=Q(ti,1000); b=Q(bi,1000)
    # V approximately (2*tau-1)/(3*tau)
    v=(2*tau-1)/(3*tau)
    A=Q(ai,1000) if ai else max(Q(1,30),Q(int(v*1000)+1,1000))
    if A<=v: continue
    x=SimpleNamespace(tau=tau,a=A,b=b,root=10,mark=10,pair=3,Tbase=None,Tpos=None,H=None,pgrid=140,positive_grid=1200,qgrid=a.qgrid,shortlist=2,direct_only=False,fine_grid=2000,csv=None)
    with contextlib.redirect_stdout(io.StringIO()):
        val,rows=compute(x,a.L,a.stop)
    print(a.L,a.stop,ti,bi,float(A),round(float(val),8),flush=True)
