"""S2 direct prime x odd tagged Rosser bound for a Greaves q interval.

For a single-file certificate take the functions from _dr_terms onward.
All public inputs except T,H use D exponents. T,H are total x exponents.
"""
from functools import lru_cache
from fractions import Fraction as Q
from flint import arb, ctx
from main_s5 import (ball, mesh, prime_integral, _rosser, S5_END, S5_TAG)
from pair_s5 import pair_factor


def _dr_terms(a,b,eta,k,L):
    """S2 PRIME upper-endpoint powers, for two half-shifted sawteeth."""
    half, quart = Q(1,2), Q(1,4)
    bk, length = ball(k), ball(L)
    pi = arb.pi()
    rounding = 1+(-bk*length).exp()
    w0 = arb(1)/2+(1+bk*length+rounding.log())/pi
    poisson = 4+3/pi*((1+bk)*length+arb(34).log())
    wp = (4/pi+arb(1)/2)*rounding**ball(quart)
    return (
        (a*b, Q(1), Q(1), -k, 0),
        (2*w0*(a*eta*b).sqrt(), Q(1), half, 0, int(k>0)),
        (2*w0*b*(a*poisson).sqrt(), half, Q(1), 0, int(k>0)+half),
        (2*(1+3/pi)*(a*b*length/pi).sqrt(),3*half,3*half,-half,half),
        (2*wp*b*(16*(2/pi).sqrt()*a).sqrt()
         *((1+2*(-length/2).exp())/2)**ball(quart),quart,3*quart,(1+k)/4,0)
    )


@lru_cache(maxsize=40000)
def direct_rosser_detail(t0,t1,sigma,L,prec):
    """Return cost, kappa, min gap, 5 normalized terms then small tail, direction."""
    assert prec==ctx.prec and 0<t0<t1 and sigma>0
    logmin = ball(t0*L)-arb(2).log()
    if logmin <= 23 or 1+max(t1,sigma)*L>L:
        return arb.pos_inf(),None,None,(),None
    gap0 = Q(1,2)-t1
    if gap0*L<1:
        return arb.pos_inf(),None,None,(),None
    density = 1/(2*logmin)+arb('.42')/logmin**3
    eta = ball(Q(33,128))
    # Every high q interval has its real top >= x^t0; the odd d tail is paid once.
    small = 128*density*(-ball(gap0*L)).exp()
    totallevel=t1+sigma
    short=min(t1,sigma)
    ideal=max(Q(0),(3*totallevel-1-2*short)/5)
    best=(arb.pos_inf(),None,None,(),None)
    for k in sorted({max(Q(0),ideal+Q(i,L)) for i in (-7,-4,-2,0,2,4,7)}):
        for prime_outer in (True,False):
            a,b=(density,eta) if prime_outer else (eta,density)
            terms=[]
            gaps=[gap0]
            for coeff,pu,pv,xpo,j in _dr_terms(a,b,eta,k,L):
                p,n=(pu,pv) if prime_outer else (pv,pu)
                gap=Q(1,2)-p*t1-n*sigma-xpo
                if gap<=0 or gap*L < 2+j:
                    break
                z=2**ball(-p)
                qseries=(1-z*(-ball(p*(t1-t0)*L)).exp())/(1-z)
                dseries=1/(1-2**ball(-n))
                terms.append(coeff*ball(S5_TAG)**ball(n)*qseries*dseries*(-ball(gap*L)).exp())
                gaps.append(gap)
            else:
                norm=ball(L)/2
                values=tuple(t*norm for t in (*terms,small))
                total=sum(values,arb(0))
                if not best[0].is_finite() or total.mid()<best[0].mid():
                    best=total,k,min(gaps),values,('q-outer' if prime_outer else 'q-inner')
    return best


def direct_rosser_bound(t0,t1,sigma,L,prec):
    """x-exponents; unweighted oscillatory cost in units h/L, or +inf."""
    return direct_rosser_detail(t0,t1,sigma,L,prec)[0]


def direct_rosser_cell(t,t1,ell,tau,T,H,a,pgrid,weight,W,stop=None,mode='B',cap_ratio=Q(1)):
    """Return (main per 1/q, pair main per 1/q, pair rem per 1/q, q-rem).

    q-rem is multiplied by the SUP of C(q) and already summed over q, in
    units h/log D. Remaining three outputs are pending the outer prime sum;
    main is pending multiplication by C(q) as well.
    """
    sigma=T/tau-t1
    L=ell/tau
    assert 0<=cap_ratio<=1
    cap=min(sigma,max(a,min(t,(1-t1)/2)))
    if cap>a:
        cap=a+cap_ratio*(cap-a)
    if sigma<=0 or ball(sigma*ell)<=arb(100000).log() or ball(cap*ell)<=arb(S5_END).log():
        raise ValueError('ineligible Rosser parameters')
    assert 0<cap<=t
    if not 1<=sigma/cap<=16:
        raise ValueError('Rosser ratio outside certified kernel range')
    joint=_rosser(True,cap,sigma,ell)
    cutoff=min(cap,sigma/3)
    main_pair,rem_pair=arb(0),arb(0)
    if cutoff>a:
        assert cutoff<=t and 2*cutoff+t1<=1
        edges=mesh(a,cutoff,pgrid)
        ms,es=[],[]
        for u,v in zip(edges,edges[1:]):
            m,e=pair_factor(t,t1,v,ell,tau,H,ball(weight(v)),stop)
            ms.append(m)
            es.append(e)
        main_pair=prime_integral(edges,ms,ell,True)[0]
        rem_pair=prime_integral(edges,es,ell,True)[0]
    if mode=='B':
        cost=ball(tau*(W-weight(t)))*direct_rosser_bound(t*tau,t1*tau,sigma*tau,L,ctx.prec)
    else:
        raise ValueError(mode)
    return joint,main_pair,rem_pair,cost


def direct_rosser_levels(t,t1,tau,L,Tmax=None):
    """Finite choices to pass to direct_rosser_cell; only discovery uses slopes."""
    half=Q(1,2)
    levels=set()
    for j in (6,9,12,16,20,24,30):
        goal=Q(j,L)
        ls=min(half+tau*t/2-goal,Q(3,4)-tau*t1-5*goal/2)
        rs=min(1-tau*t1-2*goal,(Q(3,4)+tau*t-5*goal/2)/2)
        for T in (ls,rs):
            T=min(tau if Tmax is None else Tmax,Q(int(T*1000),1000))
            if max(t1*tau,Q('.475'))<T:
                levels.add(T)
    return sorted(levels)


if __name__ == '__main__':
    import argparse,csv,sys
    from pathlib import Path
    from main_s5 import weight_params,s5_weight
    parser=argparse.ArgumentParser()
    parser.add_argument('input',nargs='?')
    parser.add_argument('--check-s2',action='store_true')
    parser.add_argument('--tau',type=Q,default=Q('.54'))
    parser.add_argument('--a',type=Q,default=Q('.05'))
    parser.add_argument('--L',type=int,default=800)
    parser.add_argument('--stop',type=int,default=810)
    parser.add_argument('--pgrid',type=int,default=160)
    args=parser.parse_args()
    ctx.prec=144
    if args.check_s2:
        sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'S2_bilinear_upgrade'))
        import prime_plus
        for t,t1,s,L in [(Q('.11'),Q('.115'),Q('.420'),800),
                         (Q('.376'),Q('.379'),Q('.161'),800),
                         (Q('.431'),Q('.434'),Q('.091'),650),
                         (Q('.465'),Q('.468'),Q('.036'),1200)]:
            alt=direct_rosser_bound(t,t1,s,L,ctx.prec)
            params={'blocks':[{'mu':0,'t0':str(t),'t1':str(t1),'sigma':str(s),'kappa':'0'}],
                    'odd_shift':True,'tag_support':True,'alpha':'.1','beta':'.49','L0':L}
            ideal=max(Q(0),(3*(t1+s)-1-2*min(t1,s))/5)
            cost=arb.pos_inf()
            for j in (-7,-4,-2,0,2,4,7):
                k=max(Q(0),ideal+Q(j,L))
                value,_,_=prime_plus.direct_bound(params,1,kap=k)
                if value is not None:
                    cost=cost.min(value)
            # Undo S2's Richert amplitude and hV(z) denominator.
            nc=2*(1-1/(2*ball(Q('.1')*L)**2))/(arb.const_euler().exp()*ball(Q('.1')))
            cmax=ball(1-t/Q('.49'))+2*(-arb(L)/2).exp()/L
            s2=cost*nc/(2*cmax)
            assert alt.is_finite() and alt.overlaps(s2)
            print(f'L={L} t0={t} t1={t1} sigma={s}: S5={alt}; normalized S2={s2}')
        sys.exit(0)
    tau,L=args.tau,args.L
    ell,H=tau*L,Q(1,2)-Q(3,L)
    U,V,W=weight_params(tau)
    def weight(s): return s5_weight(s,U,V)
    saving=arb(0)
    with open(args.input,encoding='utf8') as data:
        for row in csv.DictReader(data):
            t,t1=Q(row['t']),Q(row['t1'])
            fine=mesh(t,t1,2000)
            wmass=prime_integral(fine,[ball(W-weight(z)) for z in fine[:-1]],ell,True)[0]
            mass=prime_integral([t,t1],[arb(1)],ell,True)[0]
            prior=sum((arb(row[k]) for k in ('joint_main_diagnostic','joint_rem_diagnostic',
                          'pair_main_diagnostic','pair_rem_diagnostic')),arb(0))
            best=arb.pos_inf()
            for T in direct_rosser_levels(t,t1,tau,L):
                try:
                    j,p,e,o=direct_rosser_cell(t,t1,ell,tau,T,H,args.a,args.pgrid,weight,W,args.stop)
                except ValueError:
                    continue
                val=j*wmass+(p+e)*mass+o
                if val<best:
                    best,which,parts=val,T,(j*wmass,p*mass,e*mass,o)
            if best < prior:
                print(row['cell'],str(t),str(which),best.str(8),*(p.str(6) for p in parts),'saving~',float(prior-best))
                saving+=prior-best
    print('Sum of diagnostic savings (prior CSV is rounded)',saving.str(14))
