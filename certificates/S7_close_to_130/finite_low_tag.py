"""Independent 302831-record tag trial for a slightly earlier Buchstab cut."""
from fractions import Fraction as Q
from flint import arb
import finite_130 as f


def plan(data):
    import level_profile
    tau=Q('.515')
    a,b=Q('.105'),Q('.190')
    U,_,_=f.weight_params(tau)
    row=level_profile.candidates(130,.515,.19,[.105],160)[0]
    tb=Q(1,2)-Q('6.25')/130
    tp=Q(1,2)-Q('4.75')/130
    _,_,_,coarse,_=data['grids']
    ends=f.mesh(b,U,160)[1:]
    assert len(ends)==len(row[-1])
    return {**data,'tag':302831,'exponents':list(map(str,(tau,a,b,tb,tp,Q(157,325)))),
            'root':{'c':str(b),'levels':[]},
            'marked':[['abs',str(tp),None]]*(len(f.mesh(a,b,coarse))-1),
            'rows':[[str(x),'abs',str(Q(round(float(y)*1000),1000))] for x,y in zip(ends,row[-1])]}


def remainder(data,tag):
    from main_s5 import S5_TAG
    tau,a,b,tb,tp,H=map(Q,data['exponents'])
    U,V,W=f.weight_params(tau)
    ell=tau*130
    assert tag==302831 and f.ball(b*ell)>arb(tag).log()
    ps=f.sieve(tag)
    vo,record=arb(1),arb(0)
    assert ps[tag]
    for p in range(3,tag,2):
        if ps[p]:
            record=record.max(arb(p).log()*vo)
            vo*=arb(p-1)/p
    c=arb(tag).log()*vo
    assert c>record
    components=[3*(-3*c).exp(),f.ball(Q(1,25)),15*(-9*c/2).exp(),
                35*(-45*c/8).exp(),f.ball(Q(1,11)),1/arb(100000).sqrt()]
    assert all(y<f.ball(S5_TAG) for y in components)
    print('tag',tag,'record surplus',(c-record).str(15),'six support terms max',
          max(components,key=float).str(15),'support bound',S5_TAG)
    assert 0<V<a<b<Q(1,3)<U<1 and a*ell>=7
    assert 2*arb(-65).exp()<f.ball(Q(130,10**24))
    assert tb>=2*b*tau and tp>=3*b*tau and max(tb,tp)<=tau
    assert (Q(1,2)-max(tb,tp))*130>=1
    assert f.ball(min(tb,tp-b*tau)*130)>arb(100000).log()
    assert tb<=16*b*tau and tp-tau*a<=16*b*tau
    def charge(t,low):
        tiny=f.ball(-low*130).exp()
        ratio=((f.ball(S5_TAG)+tiny)/2).min(f.ball(Q(8*24*48,22050)*S5_TAG)+11025*tiny)
        return ratio*f.ball(ell)/2*f.ball((t-Q(1,2))*130).exp()
    base=f.ball(W)*charge(tb,tb)
    es=[a]
    h=[]
    _,_,mg,coarse,_=data['grids']
    cells=f.mesh(a,b,coarse)
    for u,v in zip(cells,cells[1:]):
        ss=f.mesh(u,v,mg)
        coeff=charge(tp,tp-v*tau)
        h.extend(f.ball(f.s5_weight(y,U,V))*coeff for y in ss[:-1])
        es.extend(ss[1:])
    positive=f.prime_integral(es,h,ell,True)[0]
    square=f.ball(9*(U-Q(1,3))*(a*a*ell+2*a+Q(2,ell)))/(f.ball(a*ell).exp()-1)
    square+=f.ball(W*ell)*(1+arb(-65).exp())*f.ball(Q(-130,6)).exp()
    return dict(rem_base=base,rem_positive=positive,positive=arb(0),square=square)
