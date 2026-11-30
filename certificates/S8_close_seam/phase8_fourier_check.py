"""Independent checks of the absolute-frequency majorants used by the S8 Fourier rows."""
from pathlib import Path
from fractions import Fraction as Q
import sys
from flint import arb,ctx
root=Path(__file__).resolve().parent.parent
sys.path[:0]=[str(root/'S7_close_to_130'),str(root/'S5_greaves_end_to_end')]
from cert_build_fourier import integration_weights,cusp_constant
from phase8_kernel import ball


def check():
    N=2048
    powers=[arb(k).root(4) for k in range(1,N+1)]
    for stop in (130,339):
        for R in [Q(1,100),Q(1,2),Q(1),Q(21,10),Q(51,10),Q(21),Q(985,4)]:
            rho=ball(R)
            target=integration_weights(rho,stop)
            measured=[arb(0),arb(0),arb(0),arb(0)]
            for k,rootk in enumerate(powers,1):
                w=(rho/k).min(1)/(arb.pi()*k)
                for i,v in enumerate((1,1/rootk**2,rootk,(4+3/arb.pi()*(stop+arb(34*k).log())).sqrt())):
                    measured[i]+=w*v
            assert all(v<=u for v,u in zip(measured,target))
            print('L,rho,max finite sum/bound',stop,R,max(float(v/u) for v,u in zip(measured,target)))
    for delta in (Q(1,10),Q(1,5),Q(3,10)):
        R=4*(1-delta)/delta
        u=cusp_constant(delta)
        worst=0
        for r in (Q(1,100),Q(3,4),Q(1),Q(3,2),Q(19,6),Q(16),Q(38),Q(255),Q(256),Q(1001)):
            m=arb(0)
            for k,p in enumerate(powers,1):
                m+=ball(min(R*k/r,Q(1),r/k))*p/k/arb.pi()
            ratio=m/(ball(r).root(4)*u)
            assert ratio<1
            worst=max(worst,float(ratio))
        print('delta, max stationary finite sum/bound',delta,worst)


if __name__=='__main__':
    ctx.prec=100
    check()
