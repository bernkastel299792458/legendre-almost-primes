"""S2 odd-lattice direct Rosser estimate for a marked *lower* sieve."""
from main_s5 import *

def positive_b_bound(t0,t1,sigma,L,fourier=None,details=False):
    """h/log(x) units, before sup w; a fixed inner tree of level x^sigma."""
    lo=ball(t0*L)-arb(2).log()
    half,qt=Q(1,2),Q(1,4)
    if not lo>23:
        return (arb.pos_inf(),None) if details else arb.pos_inf()
    assert 1+max(t1,sigma)*L<=L
    density=1/(2*lo)+arb('.42')/lo**3
    eta=ball(Q(33,128))
    centre=max(Q(0),(3*(t1+sigma)-1-2*min(t1,sigma))/5)
    gap0=half-t1
    assert gap0*L>=1
    tail=128*density*(-ball(gap0*L)).exp()
    pi=arb.pi()
    best=None
    cut=None
    for qouter in ((False,True) if fourier is None else (int(fourier[0]),)):
        assert qouter in (False,True)
        a,b=(density,eta) if qouter else (eta,density)
        template=((a*b/2,1,1,0),( (a*eta*b).sqrt(),1,half,0),
                  (b*a.sqrt(),half,1,0),((a*b*L/(2*pi)).sqrt(),3*half,3*half,-half),
                  (4*(2/pi)**ball(qt)*a.sqrt()*b,qt,3*qt,qt))
        fixed=[]
        for coeff,pu,pv,phase in template:
            pq,pd=(pu,pv) if qouter else (pv,pu)
            qr=2**ball(-pq)
            qgeom=(1-qr*(-ball(pq*(t1-t0)*L)).exp())/(1-qr)
            dgeom=1/(1-2**ball(-pd))
            coeff*=2*ball(half)**ball(phase)*ball(S5_TAG)**ball(pd)*qgeom*dgeom
            fixed.append((coeff,half-pq*t1-pd*sigma-phase))
        for kap in (sorted({max(Q(0),centre+Q(j,L)) for j in (-8,-4,0,4,8)})
                    if fourier is None else (Q(fourier[1]),)):
            assert kap>=0
            kapL=ball(kap*L)
            round_up=1+(-kapL).exp()
            w0=arb(1)/2+(1+kapL+round_up.log())/pi
            wneg=1+3/pi
            wpos=(4/pi+arb(1)/2)*round_up**ball(qt)
            poisson=4+3/pi*((1+ball(kap))*L+arb(34).log())
            weights=(1,w0,w0*poisson.sqrt(),wneg,
                     wpos*(1+2*(-arb(L)/2).exp())**ball(qt))
            value=tail
            for i,((coeff,g0),weight) in enumerate(zip(fixed,weights)):
                gap=g0+(kap if i==0 else -kap/4 if i==4 else 0)
                deg=2+int(bool(kap) and i in (1,2))+(half if i in (2,3) else 0)
                if gap<=0 or gap*L<deg:
                    break
                value+=coeff*weight*(-ball(gap*L)).exp()
            else:
                if best is None or value.mid()<best.mid():
                    best=value
                    cut=(int(qouter),str(kap))
    bound=arb.pos_inf() if best is None else best*L/2
    return (bound,cut) if details else bound

def positive_select(tau,L,a,b,grid,Tbase,Tpos,coarse=120,witness=None):
    """Drop-in positive_s5 plus a list of used B+ cells; Q level conventions match."""
    old=positive_s5(tau,L,a,b,grid,Tbase,Tpos)
    ell=tau*L
    U,V,W=weight_params(tau)
    cells=mesh(a,b,coarse)
    edges=[a]
    pos_main,rem_abs=[],[]
    rem_b=arb(0)
    picks=[]
    plans=[]
    if witness is not None:
        assert len(witness)==len(cells)-1
    for index,(t,t1) in enumerate(zip(cells,cells[1:])):
        plan=None if witness is None else witness[index]
        fine=mesh(t,t1,grid)
        edges.extend(fine[1:])
        heights=[ball(s5_weight(v,U,V)) for v in fine[:-1]]
        abs_heights=[h*lower(b,Tpos/tau-v,ell) for h,v in zip(heights,fine[1:])]
        # Same absolute odd-squarefree count as in positive_s5, per p-cell lower calibration.
        Ymin=Tpos-t1*tau
        period=22050
        density=Q(8*24*48,period)
        exp_end=(-ball(Ymin*L)).exp()
        ratio=((ball(S5_TAG)+exp_end)/2).min(ball(density*S5_TAG)+period//2*exp_end)
        coeff=ratio*ball(ell)/2*(-ball((Q(1,2)-Tpos)*L)).exp()
        amass=prime_integral(fine,heights,ell,True)[0]
        a_value=prime_integral(fine,abs_heights,ell,False)[0]-coeff*amass
        best=(a_value,'abs',Tpos,abs_heights,[h*coeff for h in heights],arb(0),None)
        if plan is not None:
            assert plan[0] in ('abs','B+')
            if plan[0]=='abs':
                assert Q(plan[1])==Tpos and plan[2] is None
        lo_mass=prime_integral(fine,heights,ell,False)[0]
        for T in ((Q(1,2)+Q(i,200) for i in range(-1,11)) if plan is None
                  else (Q(plan[1]),) if plan[0]=='B+' else ()):
            if T>tau or T<Tpos:
                continue
            sigma=T-t1*tau
            if not 2<=sigma/(b*tau)<=16:
                continue
            bound,cut=positive_b_bound(t*tau,t1*tau,sigma,L,
                                   fourier=None if plan is None else plan[2],details=True)
            R=ball(tau*s5_weight(t1,U,V))*bound
            if not R.is_finite():
                continue
            m=lower(b,sigma/tau,ell)
            value=m*lo_mass-R
            if plan is not None or value.mid()>best[0].mid():
                best=(value,'B+',T,[h*m for h in heights],[arb(0)]*len(heights),R,cut)
        _,kind,T,mh,rh,R,cut=best
        if plan is not None:
            assert kind==plan[0] and T==Q(plan[1])
        pos_main.extend(mh)
        rem_abs.extend(rh)
        rem_b+=R
        picks.append((str(t),str(t1),kind,str(T)))
        plans.append((kind,str(T),cut))
    old['positive'],old['abel_positive']=prime_integral(edges,pos_main,ell,False)
    abs_rem=prime_integral(edges,rem_abs,ell,True)[0]
    old.update(rem_positive=abs_rem+rem_b,rem_positive_B=rem_b,rem_positive_abs=abs_rem,
               marked_choices=picks,marked_plan=plans,lower_p_cells=len(pos_main))
    return old

if __name__=='__main__':
    import sys
    from collections import Counter
    ctx.prec=144
    L=int(sys.argv[1]); tau,a,b=map(Q,sys.argv[2:5])
    T=Q(1,2)-Q(10,L)
    for coarse in (40,80,120,160,240):
        base=positive_s5(tau,L,a,b,1200,T,T)
        new=positive_select(tau,L,a,b,1200,T,T,coarse)
        print(L,tau,a,b,coarse,'gain',float((new['positive']-new['rem_positive'])-(base['positive']-base['rem_positive'])), 'positive',new['positive'].str(12),'remp',new['rem_positive'].str(12),Counter(i[2] for i in new['marked_choices']),flush=True)
