"""Evaluate admissible changes of U,V at fixed tau by rerunning the full ledger."""
import io
import sys
import contextlib
from types import SimpleNamespace
import main_s5,engine_s5,positive_bplus,positive_buchstab
from main_s5 import Q,ctx
def run():
    ctx.prec=144
    L=int(sys.argv[1])
    tau,b=map(Q,sys.argv[2:4])
    U0,V0,_=main_s5.weight_params(tau)
    offsets=sys.argv[4:] or ['0','-.002','-.006','-.01','.003','.006','.01']
    for off in map(Q,offsets):
        V=V0+off; U=U0-off/2
        for mod in (engine_s5,main_s5,positive_bplus,positive_buchstab):
            mod.weight_params=lambda tau:(U,V,U-V)
        a=max(Q((max(V,1-U-V)*1000).__floor__()+1,1000),Q('.035'))
        kwargs=SimpleNamespace(tau=tau,a=a,b=b,root=10,mark=10,pair=3,Tbase=None,Tpos=None,H=None,
            pgrid=160,positive_grid=1200,qgrid=200,shortlist=2,direct_only=False,fine_grid=2000,csv=None)
        with contextlib.redirect_stdout(io.StringIO()):
            m,rows=engine_s5.compute(kwargs,L,L+10)
        print('L,tau,b,a,V-V0,margin',L,float(tau),float(b),float(a),float(off),float(m),flush=True)
if __name__=='__main__':
    run()

