"""Replay a frozen S7 sieve design with S8 piecewise linear Greaves weights."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from collections import Counter
import json,sys
S8=Path(__file__).resolve().parent
S7=S8.parent/'S7_close_to_130'; S5=S8.parent/'S5_greaves_end_to_end'
sys.path[:0]=[str(S7),str(S5)]
import extension_certificate as ext
from extension_wheel import upper,smooth_limit,MAX_K
from finite_fourier import select,odd_rosser
from joint_signed import signed_cap,install_pair
from flint import arb
s=ext.s
ball=s.ball
HALF=Q(1,2)
def evaluate(data,L,stop,a=None,scale=Q(1),knots=None,pg=700,mode='std',phase=False):
    assert 130<=L<=stop<=339
    tau,olda,b,_,_,H=map(Q,data['exponents'])
    a=Q(a) if a is not None else olda
    U,V,W=s.weight_params(tau)
    assert 0<V<a<b<Q(1,3)<U and tau*U<HALF and a*tau*L>=7
    ell=tau*L
    original=s.s5_weight
    if knots:
        import bisect
        knots=[(Q(k),Q(v)) for k,v in knots]
        assert knots[0][0]==a and knots[-1][0]==b and knots[-1][1]==b-V
        assert all(0<=v<=u-V for u,v in knots)
        assert all(u<v and h<=j for (u,h),(v,j) in zip(knots,knots[1:]))
        def shape(t,U,V):
            if t>=b: return min(W,t-V)
            assert t>=a
            j=bisect.bisect_right(knots,(t,W))-1
            x,y=knots[j];z,k=knots[j+1]
            return y+(t-x)*(k-y)/(z-x)
    else:
        assert scale>0
        def shape(t,U,V): return min(t-V,scale*9*(U-Q(1,3))*t*t,U-V)
    @lru_cache(maxsize=None)
    def w(t): return shape(t,U,V)
    # full S1 square bound (6) also applies if the interpolated weight exceeds the S5 quadratic
    s.s5_weight=shape
    s.positive_b_bound=lambda t,t1,sigma,length,fourier=None,details=False: (
        (odd_rosser(t,t1,sigma,length,stop,s.ctx.prec)[0],(None,None)) if details else odd_rosser(t,t1,sigma,length,stop,s.ctx.prec)[0])
    vals=[]
    positive_kernel={}
    fg,cg,bg=data['grids'][2:5]
    for g0 in (6,7,8,9,10,11):
        tb=tp=HALF-Q(g0,L)
        pos=s.positive_select(tau,L,a,b,fg,tb,tp,cg)
        c=max(Q('.15'),Q('13.1')/ell)
        base,extra,_=s.base_buchstab(tau,L,b,tb,min(b,c),bg)
        sq=pos['square']
        full=ball(W*ell)/(ball(a*ell).exp()-1)+ball(W*ell)*(1+ball(-Q(L,2)).exp())*ball(-Q(L,6)).exp()
        if knots: sq=full
        elif scale>1: sq=(ball(scale)*sq).min(full)
        vals.append((base-extra-pos['rem_base'],pos['positive']-pos['rem_positive']-sq))
    grant=max((x[0] for x in vals),key=float)+max((x[1] for x in vals),key=float)
    s.s5_weight=original

    if phase:
        import phase8_kernel as ph
        ph.install_pair(s)
        capfee=ph.phase_cap
    else: install_pair(s); capfee=signed_cap
    smooth=smooth_limit(ball(a*ell),MAX_K)
    assert smooth>19
    edges=[b]; cols=[]; osc=arb(0); pairs=arb(0)
    for t,e,(method,lev,kind) in data['rows']:
        t,t1=Q(t),Q(e)
        assert t==edges[-1] and t<t1<=U
        T=Q(lev); sub=s.mesh(t,t1,data['grids'][1])
        amps=[ball(W-w(v)) for v in sub[:-1]]
        if method=='wheel':
            col=[v*upper(smooth,MAX_K,tau,L,stop,h)[0] for v,h in zip(amps,sub[1:])]
        elif 'Rosser' in method:
            sigma=T/tau-t1
            capmax=min(sigma,max(a,min(t,(1-t1)/2)))
            if method=='free-Rosser':
                cap=Q(kind)
                if cap>capmax: cap=capmax
            else:
                cap=capmax
                if cap>a and kind[6:]:
                    cap=a+Q(kind[6:])*(cap-a)
            assert 0<cap<=capmax and cap<=t and 1<=sigma/cap<=16
            if not ball(cap*ell)>arb(s.S5_END).log():
                cap=capmax
            assert ball(cap*ell)>arb(s.S5_END).log() and ball(sigma*ell)>arb(100000).log()
            j=s._rosser(True,cap,sigma,ell)
            cut=min(cap,sigma/3)
            pm=arb(0)
            if cut>a:
                assert 2*cut+t1<=1 and cut<=t
                ps=s.mesh(a,cut,pg)
                hs=[sum(s.pair_factor(t,t1,v,ell,tau,H,ball(w(v)),stop)) for v in ps[1:]]
                pm=ext.score(ps,hs,ell)
            col=[h*j+pm for h in amps]
            fee=ball(tau*(W-w(t)))*odd_rosser(t*tau,t1*tau,T-tau*t1,L,stop,s.ctx.prec)[0]
            osc+=fee
            pairs+=pm*ball(t1/t).log()
        else:
            r=(T/tau-t1)/2; c=min(t,r,(1-t1)/2)
            if '@' in kind:
                lower=min(c,max(a,r/2))
                c=lower+Q(kind.split('@')[1])*(c-lower)
            assert 0<c<=min(t,r) and 2*c+t1<=1 and c<=r<=2*c and (r==c or c*ell>=7)
            g,d=s.gram(r,c,ell)
            j=1/(g+d/ball(tau*stop))
            m,e=s.pair_cell(t,t1,r,c,ell,tau,H,a,pg,g,d,w,W,stop)
            pairs+=(m+e)*ball(t1/t).log()
            if method=='abs':
                gap=max(HALF-T,0)
                direct=s.direct_square(r,ell,g,d,gap,L)
                den=g+d.min(g*ball(ell))/ball(ell)
                signed=capfee(ball(r*ell))*ball(-gap*L).exp()/(2*ball(ell)*den**2)
                fee=direct.min(signed)*ball(max(T-HALF,0)*stop).exp()
                col=[h*(j+fee*ball((v-t1)*ell).exp())+m+e for h,v in zip(amps,sub[1:])]
            else:
                col=[h*j+m+e for h in amps]
                osc+=ball(tau*(W-w(t)))*select(t*tau,t1*tau,r*tau,c*tau,L,stop)[1]
        edges.extend(sub[1:]); cols.extend(col)
    assert edges[-1]==U and len(cols)+1==len(edges)
    spent=ext.score(edges,cols,ell)+osc
    print('slab',L,stop,'a',a,'scale',scale,'grant',grant.str(13),'negative',spent.str(13),'pair(diag)',pairs.str(10),'Fourier',osc.str(10),'margin',(grant-spent).str(17),flush=True)
    return grant-spent

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('L',type=int);p.add_argument('stop',type=int)
    p.add_argument('--a',default='0.07');p.add_argument('--scale',nargs='+',type=Q,default=[Q(1)])
    p.add_argument('--witness',default='tune_s8_witness_335.json')
    p.add_argument('--phase',action='store_true')
    p.add_argument('--pg',type=int,default=700)
    args=p.parse_args()
    data=json.loads((S8/args.witness).read_text(encoding='utf8'))
    for sc in args.scale:
        evaluate(data,args.L,args.stop,args.a,sc,pg=args.pg,phase=args.phase)

