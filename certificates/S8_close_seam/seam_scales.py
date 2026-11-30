"""X2 machine-year forecasts, finite Chen budgets and window frequency scales."""
from argparse import ArgumentParser
from pathlib import Path
import sys
from flint import arb, ctx

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'S7_close_to_130'))
from finite_cost import forecast


def chen_budget(L,k):
    """N2's narrow common-density proof, with k fixed and the actual L_min."""
    L=arb(L)
    a,b=arb(1)/10,arb(1)/3
    eg=arb.const_euler().exp()
    theta=arb(1)/2-(k*L).log()/L
    u=theta-3*a
    if not (a<u<b and theta-b>=a and theta-b<3*a):
        return None
    assert (a*L).exp()>7080
    K=arb('1.00113')
    s=4/K
    f=2*eg*(s-1).log()/s
    eta=5/(a*L)**3
    W=(b/a).log()+eta
    G=2*eg*K*a/(theta-b)
    weighted=(2*eg*K/3*(u/a).log()+2*eg*K*a/theta*
              (b*(theta-u)/(u*(theta-b))).log()+eta*G)/2
    fraction=arb(1)
    for p in (2,3,5,7,11,13):
        fraction*=1-arb(1)/p**2
    fraction+=32/((theta-b)*L).exp()
    v=(1-1/(2*(a*L)**2))/(a*eg)
    h0=2*(1-(-L/2).exp())
    d=(-L/6).exp()/h0
    rem=fraction*(2*L*(-L/10).exp()+W/k)/(h0*v)
    B=f-weighted-rem-d*G/2-L/(2*v)*(1/((a*L).exp()-1)+d)
    return 2*v*B


def count_lower(T):
    v=T/(2*arb.pi())
    return v*(v.log()-1)-arb('.1038')*T.log()-arb('.2573')*T.log().log()-arb('9.3675')


def main():
    p=ArgumentParser()
    p.add_argument('extra',type=int,nargs='*')
    extra=p.parse_args().extra
    ctx.prec=1024
    for l in sorted(set([130,150,200,250,300,339]+extra)):
        n=int((arb(l)/2).exp().ceil().unique_fmpz())
        cells,years,_=forecast(n-1)
        vals=[(k,chen_budget(l,k)) for k in range(1,65)]
        k,cap=max((v for v in vals if v[1] is not None),key=lambda v:float(v[1]))
        # h/C = 2/sqrt(n(n+2)); allow 5.405 times the unweighted pole.
        scale=(arb(n)*(n+2)).sqrt()
        t=arb('.9')*arb.pi()*scale/(2*arb('5.405'))
        delta=(1+2/arb(n)).log()/2
        band=1/(2*arb('1.02')*delta)
        print(f'L={l} n={n} grid={cells} years={years:.8g} k={k} '
              f'Chen_cap={cap.str(12)} H90={t.str(8)} H90/verified={(t/(3*10**12)).str(7)} '
              f'Npositive(H90)>={count_lower(t).str(8)} plateau_cos_band={band.str(8)}')


if __name__=='__main__':
    main()
