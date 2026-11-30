"""Refine each frozen cell level and its sieve cutoff, keeping exact rational witnesses."""
import argparse,json
from pathlib import Path
from engine_s5 import *
from positive_buchstab import base_buchstab
from replay_s5 import replay

def improve(data,L,stop):
    tau,a,b=map(Q,data['exponents'][:3])
    half=Q(1,2)
    Tbase=half-Q(10,L);Tpos=Tbase;H=half-Q(2,L)
    ell=tau*L;U,V,W=weight_params(tau)
    pg,fg,mg,mp,bg=data['grids']
    data['exponents'][3:]=list(map(str,(Tbase,Tpos,H)))
    pos=positive_select(tau,L,a,b,mg,Tbase,Tpos,mp)
    data['marked']=pos['marked_plan']
    data['root']=base_buchstab(tau,L,b,Tbase,Q('.15'),bg,details=True)[3]
    weight=lambda u:s5_weight(u,U,V)
    t=b
    for row in data['rows']:
        t1,old,T0=Q(row[0]),row[1],Q(row[2])
        sub=mesh(t,t1,fg)
        wsteps=[ball(W-weight(s)) for s in sub[:-1]]
        wmass=prime_integral(sub,wsteps,ell,True)[0]
        dweights=[w*(-ball((t1-v)*ell)).exp() for w,v in zip(wsteps,sub[1:])]
        dmass=prime_integral(sub,dweights,ell,True)[0]
        mass=prime_integral([t,t1],[arb(1)],ell,True)[0]
        best=[float('inf'),None,None]
        trials=[]
        for T in sorted({T0+Q(i,2000) for i in (-12,-8,-4,-2,0,2,4,8,12)}|{half-Q(i,2*L) for i in (2,4,6,8)}):
            if T<=t1*tau:continue
            r=(T/tau-t1)/2
            cmax=min(t,r,(1-t1)/2)
            if 0<r<=2*cmax:
                for ratio in (Q(1),Q(0),Q(1,2)):
                    lo=min(cmax,max(a,r/2))
                    if lo==cmax and ratio!=1:continue
                    c=lo+ratio*(cmax-lo)
                    g,d=gram(r,c,ell)
                    j=1/(g if stop is None else g+d/ball(tau*stop))
                    if float(wmass*j)>best[0]:continue
                    absval=arb.pos_inf() if T>half else direct_square(r,ell,g,d,half-T,L)*dmass
                    bv=ball(tau*(W-weight(t)))*joint_bilinear(t*tau,t1*tau,r*tau,c*tau,L)
                    m,charge=('B',bv) if bv<absval else ('abs',absval)
                    if not charge.is_finite() or float(wmass*j+charge)>best[0]:continue
                    try:pm,pe=pair_cell(t,t1,r,c,ell,tau,H,a,pg,g,d,weight,W,stop)
                    except ValueError:continue
                    score=float(wmass*j+charge+mass*(pm+pe))
                    if score<best[0]:
                        best=[score,m+('@'+str(ratio) if ratio!=1 else ''),T]
            for ratio in (Q(0),Q(1,3),Q(2,3),Q(1)):
                try:j,pm,pe,osc=direct_rosser_cell(t,t1,ell,tau,T,H,a,pg,weight,W,stop,cap_ratio=ratio)
                except ValueError:continue
                score=float(j*wmass+(pm+pe)*mass+osc)
                if score<best[0]:
                    best=[score,'Rosser'+(str(ratio) if ratio!=1 else ''),T]
        assert best[1] is not None
        row[1:]=[best[1],str(best[2])]
        t=t1
    return data

if __name__=='__main__':
    import sys
    ctx.prec=160
    L=int(sys.argv[1])
    data=improve(json.loads(Path(sys.argv[2]).read_text()),L,L+1)
    Path(sys.argv[3]).write_text(json.dumps(data,separators=(',',':')))
    replay(data,L,L+1)
