"""Apply the signed LCM dual in JOINT_PROOF to the new variable-level witness."""
import json
from pathlib import Path
import sys
from flint import arb, ctx
from joint_obstacle import dual, mesh, prime_integral, s5_weight, weight_params, ball, Q


def run(path,limit):
    data=json.loads(path.read_text(encoding='utf8'))
    tau,a,b,*_=map(Q,data['exponents'])
    U,V,W=weight_params(tau)
    n=arb(65).exp().ceil().unique_fmpz()
    L=2*arb(n).log()
    assert 130<=L<=131
    ell=ball(tau)*L
    heights=[]
    edges=[b]
    nrows=0
    maxprefix=0
    for ep,kind,level in data['rows']:
        t,t1=edges[-1],Q(ep)
        assert kind=='abs' and b<=t<t1<=U
        r=(Q(level)/tau-t1)/2
        c=min(t,r,(1-t1)/2)
        assert 0<c<=r<=2*c
        j=int((ball(r)*ell).exp().ceil().unique_fmpz())-1
        lb=arb(0)
        if c==r and j<=limit:
            nrows+=1
            maxprefix=max(maxprefix,j)
            lb=ball(dual(j,limit))
        fine=mesh(t,t1,data['grids'][1])
        for lo,hi in zip(fine,fine[1:]):
            h=ball(W-s5_weight(hi,U,V))*lb*ell*(ball(lo)*ell).exp()/(2*arb(n))
            assert h>=0
            heights.append(h)
        edges.extend(fine[1:])
    assert edges[-1]==U
    price,err=prime_integral(edges,heights,tau*130,False)
    print('witness',path.name,'n',n,'rows',nrows,'maxprefix',maxprefix,'price lower',
          price.str(18),'downward Abel correction',err.str(16))


if __name__=='__main__':
    ctx.prec=160
    args=sys.argv[1:]
    run(Path(args[0] if args else 'profile130.json'),int(args[1]) if len(args)>1 else 1<<18)
