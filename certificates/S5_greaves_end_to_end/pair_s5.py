"""Subcritical Selberg upper bounds for the residual Greaves prime pairs.

For embedding in the stand-alone certificate, take the two functions below.
They share Q, arb, ball, gram, singleton, mesh and prime_integral with S1.
"""
from fractions import Fraction as Q
from functools import lru_cache
from flint import arb


@lru_cache(maxsize=64000)
def pair_kernel(t, t1, v, ell, tau, H, stop=None):
    """Main and remainder coefficients per 1/(p q), before the pair weight."""
    assert 0 < H <= Q(1, 2)
    r = (H/tau - t1 - v)/2
    if r <= 0:
        raise ValueError(f"nonempty prime-pair cell above direct level {H}: {t1=}, {v=}")
    c = min(t, r)
    assert r <= 2*c
    g, d = gram(r, c, ell)
    # For all larger ell, ell/(g ell+d)^2 is decreasing after d/g.
    # Replacing d by a smaller constant preserves the lower bound for G.
    drem = d.min(g*ball(ell))
    logR0 = ball(r*ell)
    K = arb('3.335677').min(arb('1.599904')+arb('38.15809')*(-logR0/2).exp())
    main = 1 / (g if stop is None else g+d/ball(tau*stop))
    rem = ((K/(g+drem/ball(ell)))**2 / ball(2*ell)
           * (-ball((Q(1,2)-H)*ell/tau)).exp())
    return main, rem


def pair_factor(t, t1, v, ell, tau, H, unpaid, stop=None):
    """Per-cell bounds prior to multiplication by the two prime masses."""
    if unpaid.is_zero():
        return arb(0), arb(0)
    m, e = pair_kernel(t,t1,v,ell,tau,H,stop)
    return unpaid*m, unpaid*e


def pair_cell(t,t1,r,c,ell,tau,H,a,pgrid,g,d,weight,W,stop=None):
    """Post p summation, pre q summation. W means U-V; weight is W(t)."""
    if a >= c:
        return arb(0), arb(0)
    edges = mesh(a,c,pgrid)
    main, rem = [], []
    for u,v in zip(edges,edges[1:]):
        lam = singleton(u,r,c,ell,g,d)
        unpaid = (ball(weight(v))-ball(W-weight(t1))*lam**2).max(0)
        m,e = pair_factor(t,t1,v,ell,tau,H,unpaid,stop)
        main.append(m)
        rem.append(e)
    return prime_integral(edges,main,ell,True)[0], prime_integral(edges,rem,ell,True)[0]


# This import is only needed when used as a separate module.
try:
    from main_s5 import ball, gram, singleton, mesh, prime_integral
except ImportError:
    import sys
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'S1_greaves_explicit'))
    from certify_main import ball, gram, singleton, mesh, prime_integral


if __name__ == '__main__':
    import argparse
    from pathlib import Path
    from fractions import Fraction
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'S1_greaves_explicit'))
    from certify_main import B, DEGREE_SLACK, decimal_bound
    parser = argparse.ArgumentParser()
    parser.add_argument('--L',type=int,default=1000)
    parser.add_argument('--tau',type=Fraction,nargs='+',default=[Q('.52'),Q('.53'),Q('.54')])
    parser.add_argument('--H',type=Fraction,nargs='+',default=[Q('.48'),Q('.49'),Q('.495'),Q('.499')])
    parser.add_argument('--qgrid',type=int,default=200)
    parser.add_argument('--pgrid',type=int,default=120)
    parser.add_argument('--profile',action='store_true')
    args=parser.parse_args()
    for tau in args.tau:
        U=(2*(1+DEGREE_SLACK)/tau-1)/3
        V=(1-U)/2
        W=U-V
        a=Q('.04') if tau==Q('.515') else Q('.055')
        ell=tau*args.L
        def weight(u):
            return min(u-V,9*(U-Q(1,3))*u*u,W)
        edges=mesh(B,U,args.qgrid)
        for H in args.H:
            main=[]
            rem=[]
            for t,t1 in zip(edges,edges[1:]):
                J=Q(1)
                if args.profile:
                    target=Q('.012')
                    J=min(tau,max(Q('.499'),min((2-tau*t1-4*target)/3,
                                                (Q('1.5')+tau*t-5*target)/3)))/tau
                r=(J-t1)/2
                c=min(t,r)
                g,d=gram(r,c,ell)
                m,e=pair_cell(t,t1,r,c,ell,tau,H,a,args.pgrid,g,d,weight,W)
                main.append(m)
                rem.append(e)
            m=prime_integral(edges,main,ell,True)[0]
            e=prime_integral(edges,rem,ell,True)[0]
            print(f'L={args.L} tau={tau} H={H} profile={args.profile} qgrid={args.qgrid} pgrid={args.pgrid} main<={decimal_bound(m,True)} remainder<={decimal_bound(e,True)}',flush=True)
