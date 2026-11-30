"""Hard-window square/wheel ledger for the new finite positive main."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys

if __name__ == '__main__':
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'S8_close_seam'))

import smooth_general as gen
from smooth_window import ball,mesh,score
from flint import arb
import hard_quotient as short
from tag9 import positive_candidates


def run(L,stop,tau,a,b,grid=240,fine=1600):
    if not __debug__:
        raise RuntimeError('Python assertions must be enabled')
    ell,top=tau*L,tau*stop
    U,V,W=gen.opt.weight_params(tau)
    assert 0<V<a<b<Q(1,3)<U<1 and tau*U<Q(1,2)
    w=lambda u: gen.opt.s5_weight(u,U,V)
    grant,gr,gm=positive_candidates(tau,a,b,L,stop,Q(0))
    print('hard positive',grant.str(14),'offsets',gr,gm,flush=True)
    outer=gen.wheel.smooth_limit(ball(a*ell),gen.wheel.MAX_K)
    inner=gen.wheel.smooth_limit(ball(b*ell),gen.wheel.MAX_K)

    @lru_cache(maxsize=60000)
    def pair(t,t1,v):
        best=None
        if tau*(t1+v)<Q(1,2):
            best=short.wheel_density(inner,tau,L,stop,t1+v,Q(0))
        for k in (-4,-2,0,2):
            T=Q(1,2)+Q(k,L)
            r=(T/tau-t1-v)/2
            c=min(t,r)
            if not 0<c<=r or (r>c and c*ell<7):
                continue
            den=gen.denominator(r,c,ell,top)[0]
            if not den>0:
                continue
            cap=gen.phase_cap(ball(r*ell))
            val=1/den+cap*ball((T-Q(1,2))*(stop if k>0 else L)).exp()/(2*ball(ell)*den**2)
            best=val if best is None else best.min(val)
        return best

    fixed,fees,edges=[],[],[b]
    for t,t1 in zip(mesh(b,U,grid),mesh(b,U,grid)[1:]):
        sub=mesh(t,t1,fine)
        amps=[ball(W-w(u)) for u in sub[:-1]]
        rows=[(amp*short.local_wheel(outer,tau,L,stop,u,v,Q(0)),arb(0)) for amp,u,v in zip(amps,sub,sub[1:])]
        for k in range(-12,12,2):
            T=Q(1,2)+Q(k,2*L)
            r=(T/tau-t1)/2
            c=min(t,r,(1-t1)/2)
            if not 0<c<=r or (c<r and c*ell<7):
                continue
            den,g,d=gen.denominator(r,c,ell,top)
            if not den>0:
                continue
            pc=arb(0)
            if a<c:
                heights=[]
                pe=mesh(a,c,240)
                for u,v in zip(pe,pe[1:]):
                    lam=gen.opt.s.singleton(u,r,c,ell,g,d) if r<=2*c else arb(0)
                    if u<r:
                        frac=(1+1/(ball(u*ell).exp()-1))*gen.opt.full_upper((r-u)*top)/(den*ball(ell))
                        lam=lam.max(1-frac)
                    else:
                        lam=arb(1)
                    unpaid=(ball(w(v))-ball(W-w(t1))*lam**2).max(0)
                    if unpaid.is_zero():
                        heights.append(arb(0))
                        continue
                    vq=pair(t,t1,v)
                    if vq is None:
                        break
                    heights.append(unpaid*vq)
                if len(heights)+1!=len(pe):
                    continue
                pc=score(pe,heights,ell)
            cap=gen.phase_cap(ball(r*ell))
            for i,(amp,v) in enumerate(zip(amps,sub[1:])):
                exponent=T-Q(1,2)+tau*(v-t1)
                ratio=ball(exponent*(stop if exponent>0 else L)).exp()/2
                fee=amp*ratio*cap/(ball(ell)*den**2)
                main=amp/den+pc
                if float(main+fee)<float(sum(rows[i])):
                    rows[i]=(main,fee)
        fixed.extend(v[0] for v in rows)
        fees.extend(v[1] for v in rows)
        edges.extend(sub[1:])
    assert edges[0]==b and edges[-1]==U and len(edges)==len(fixed)+1
    budget=grant-score(edges,fixed,ell)
    fee=score(edges,fees,ell)
    print('HARD',L,stop,tau,a,b,'grid/fine',grid,fine,'room',budget.str(15),
          'fee',fee.str(15),'margin',(budget-fee).str(19),flush=True)
    return budget-fee


if __name__=='__main__':
    for rec in sys.argv[1:]:
        l,r,tau,a,b,grid,fine=rec.split(',')
        run(int(l),int(r),Q(tau),Q(a),Q(b),int(grid),int(fine))
