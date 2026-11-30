"""Optional one-step Buchstab representation of the base Greaves lower sieve."""
from main_s5 import *
from main_s5 import _rosser
from positive_bplus import positive_b_bound

def base_buchstab(tau,L,b,Tbase,cmin,grid,witness=None,details=False):
    half=Q(1,2)
    U,V,W=weight_params(tau); ell=tau*L
    assert cmin<=b and ball(b*ell)>arb(S5_END).log()
    top=lower(b,Tbase/tau,ell)
    cstart=cmin if witness is None else Q(witness['c'])
    assert cmin<=cstart<=b
    if cstart==b or not ball(cstart*ell)>arb(S5_END).log():
        assert witness is None or (cstart==b and not witness['levels'])
        out=ball(W)*top,arb(0),b
        return (*out,{'c':str(b),'levels':[]}) if details else out
    edges=mesh(cstart,b,grid)
    mains=[]; absolute=[]; bilinear=[]; plans=[]
    if witness is not None:
        assert len(witness['levels'])==len(edges)-1
    for i,(t,t1) in enumerate(zip(edges,edges[1:])):
        plan=None if witness is None else witness['levels'][i]
        T=half-Q(10,L)
        if plan is not None:
            assert plan[0] in ('abs','B+')
            if plan[0]=='abs':
                assert plan[2] is None
                T=Q(plan[1])
        masses=ball(t1/t).log()
        def kernel(T):
            assert 1<=(T/tau-t1)/t<=16 and T<=tau
            return _rosser(True,t,T/tau-t1,ell)
        def absfactor(T):
            assert (half-T)*L>=1
            sigma=T-t1*tau
            assert ball(sigma*L)>arb(100000).log()
            inward=(-ball(sigma*L)).exp()
            den=((ball(S5_TAG)+inward)/2).min(ball(Q(8*24*48,22050)*S5_TAG)+11025*inward)
            return den*ball(ell)/2*(-ball((half-T)*L)).exp()
        m=kernel(T)
        R=absfactor(T)
        best=((m+R)*masses,m,R,arb(0),('abs',str(T),None))
        for T in ((half+Q(k,200) for k in range(-1,9)) if plan is None
                  else (Q(plan[1]),) if plan[0]=='B+' else ()):
            if T>tau:
                continue
            m=kernel(T)
            if plan is None and m*masses>=best[0]:
                continue
            bound,cut=positive_b_bound(t*tau,t1*tau,T-t1*tau,L,
                                      fourier=None if plan is None else plan[2],details=True)
            R=ball(tau)*bound
            val=m*masses+R
            if (plan is not None or val.mid()<best[0].mid()) and R.is_finite():
                best=(val,m,arb(0),R,('B+',str(T),cut))
        _,m,Rabs,Rbil,choice=best
        if plan is not None:
            assert choice[0]==plan[0] and Q(choice[1])==Q(plan[1])
        plans.append(choice)
        mains.append(m)
        absolute.append(Rabs)
        bilinear.append(Rbil)
    # Search suffixes with any lower endpoint from this mesh; all choices are rigorous.
    best=(top,arb(0),b,[])
    for j,c in (enumerate(edges[:-1]) if witness is None else [(0,cstart)]):
        assert 2<=Tbase/(tau*c)<=16
        # Same base remainder for every root cap c.
        base=lower(c,Tbase/tau,ell)-prime_integral(edges[j:],mains[j:],ell,True)[0]
        rem=prime_integral(edges[j:],absolute[j:],ell,True)[0]+sum(bilinear[j:])
        if witness is not None or (base-rem).mid()>(best[0]-best[1]).mid():
            best=(base,rem,c,plans[j:])
    out=ball(W)*best[0],ball(W)*best[1],best[2]
    return (*out,{'c':str(best[2]),'levels':best[3]}) if details else out

if __name__=='__main__':
    import sys
    ctx.prec=144
    L=int(sys.argv[1]); tau,b,c=map(Q,sys.argv[2:5])
    Tbase=Q(1,2)-Q(10,L)
    _,_,W=weight_params(tau)
    base=ball(W)*lower(b,Tbase/tau,tau*L)
    for grid in (400,800,1600,2400,3200):
        aa,rr,s=base_buchstab(tau,L,b,Tbase,c,grid)
        print(L,tau,b,grid,'split',s,aa.str(12),rr.str(12),'net gain',float(aa-rr-base), flush=True)

