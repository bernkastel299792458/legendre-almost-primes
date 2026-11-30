"""Search and replay Greaves ledgers. Cell edges and sieve levels are rational."""
import argparse
import csv
from collections import Counter
from pathlib import Path
from main_s5 import *
from pair_s5 import pair_cell
from direct_rosser_s5 import direct_rosser_cell,direct_rosser_levels
from positive_bplus import positive_select
from positive_buchstab import base_buchstab
try:
    from ledger_s5 import joint_bilinear
except ImportError:
    joint_bilinear = None

def direct_square(r, ell, g, d, gap, length):
    """Normalized upper coefficient per reciprocal outer prime, before C_q."""
    assert gap >= 0
    logR = ball(r*ell)
    numerator = arb('3.335677').min(arb('1.599904')+arb('38.15809')*(-logR/2).exp())
    # Exact finite numerator maximum at small radii can be used as well.
    if logR < 14:
        numerator = numerator.min(small_numerator(logR))
    surplus = d.min(g*ball(ell))
    return (numerator/(g+surplus/ball(ell)))**2 * (-ball(gap*length)).exp()/ball(2*ell)

@lru_cache(maxsize=1)
def small_caps():
    height = 1<<14
    phi = list(range(height+1))
    sigma = [1]*(height+1)
    sf = bytearray([1])*(height+1)
    for p in range(2,height+1):
        if phi[p] != p:
            continue
        for i in range(p,height+1,p):
            phi[i] -= phi[i]//p
            sigma[i] *= p+1
        if p*p<=height:
            sf[p*p::p*p]=bytes(height//(p*p))
    total, scale = 0,1<<36
    maxima=[Q(0)]*height.bit_length()
    for k in range(1,height+1):
        if sf[k]:
            total += (scale*sigma[k]+phi[k]-1)//phi[k]
        j=k.bit_length()-1
        maxima[j]=max(maxima[j],Q(total,k*scale))
    cap=Q('1.599904')+Q('38.15809')/math.isqrt(height)
    result=[]
    for j in reversed(range(len(maxima))):
        cap=max(cap,maxima[j])
        result.append((1<<j,ball(cap)))
    return result

def small_numerator(logR):
    for lo,val in small_caps():
        if logR.exp()>=lo:
            return val
    return arb('3.335677')

def levels(t, t1, tau, length, direct_only):
    # All values are exponent levels to base x.
    half=Q(1,2)
    direct=[half-Q(i,length) for i in (0,1,2,3,4,5,6,8)]
    pairs=[('abs',T) for T in direct]
    if not direct_only:
        for j in (8,12,16,20,24,28,32,36,40):
            c=Q(j,length)
            limit=min(Q(57,100),(2-t1*tau-4*c)/3,(Q(3,2)+tau*t-5*c)/3)
            T=Q(int(limit*1000),1000)
            if T>Q('.49'):
                pairs.append(('B',T))
    if not direct_only:
        # The unfactored lcm axis also allows the short axis to be q or the whole lcm.
        pairs.extend(('B',T) for T in direct_rosser_levels(t,t1,tau,length,Tmax=Q(57,100)))
    return list(dict.fromkeys((kind,T) for kind,T in pairs if tau*t1<T))

def compute(args,length,stop,witness=None):
    tau,a,b=args.tau,args.a,args.b
    U,V,W=weight_params(tau)
    ell=tau*length
    def weight(s): return s5_weight(s,U,V)
    half=Q(1,2)
    chosen_b=Q(1,2)-Q(args.root,length) if args.Tbase is None else args.Tbase
    chosen_p=Q(1,2)-Q(args.mark,length) if args.Tpos is None else args.Tpos
    H=half-Q(args.pair,length) if args.H is None else args.H
    pos=positive_select(tau,length,a,b,args.positive_grid,chosen_b,chosen_p)
    cmin=Q(15,100)
    if cmin<b and ball(cmin*ell)>arb(S5_END).log():
        pos['base'], extra, cbase=base_buchstab(tau,length,b,chosen_b,cmin,1600)
        pos['rem_base']+=extra
    else:
        cbase=b
    qedges=mesh(b,U,args.qgrid)
    collection={k:[] for k in ('joint_main','pair_main','joint_direct','pair_rem')}
    bilinear=arb(0)
    rosser_rem=arb(0)
    rows=[]
    fine_edges=[b]
    for idx,(t,t1) in enumerate(zip(qedges,qedges[1:])):
        sub=mesh(t,t1,args.fine_grid) if args.fine_grid>args.qgrid else [t,t1]
        wsteps=[ball(W-weight(s)) for s in sub[:-1]]
        wmass=prime_integral(sub,wsteps,ell,True)[0]
        dweights=[w*(-ball((t1-hi)*ell)).exp() for w,hi in zip(wsteps,sub[1:])]
        dmass=prime_integral(sub,dweights,ell,True)[0]
        mass, _ = prime_integral([t,t1],[arb(1)],ell,True)
        choices=levels(t,t1,tau,length,args.direct_only) if witness is None else [witness[idx]]
        options=[]
        for kind,T in choices:
            if kind.startswith('Rosser'):
                continue
            r=(T/tau-t1)/2
            c=min(t,r,(1-t1)/2)
            if not (0<r<=2*c):
                continue
            g,d=gram(r,c,ell)
            joint=1/(g if stop is None else g+d/ball(tau*stop))
            absolute,osc=arb(0),arb(0)
            if kind=='abs':
                absolute=direct_square(r,ell,g,d,half-T,length)
            else:
                osc=ball(tau*(W-weight(t)))*joint_bilinear(t*tau,t1*tau,r*tau,c*tau,length)
                if not osc.is_finite():
                    continue
            options.append((joint*wmass+absolute*dmass+osc,kind,T,r,c,g,d,joint,absolute,osc))
        options.sort(key=lambda opt:float(opt[0]))
        best=None
        # Evaluate pair residuals for the leading candidates. Any winner gives a valid bound.
        for partial,kind,T,r,c,g,d,joint,absolute,osc in options[:args.shortlist]:
            try:
                pm,pe=pair_cell(t,t1,r,c,ell,tau,H,a,args.pgrid,g,d,weight,W,stop=stop)
            except ValueError:
                continue
            estimated=partial+(pm+pe)*mass
            if best is None or estimated.mid()<best[0].mid():
                best=(estimated,kind,T,r,joint,absolute,osc,pm,pe)
        # A pointwise joint upper Rosser also pays for singletons whose
        # first cubical test fails; smaller p get their own square majorant.
        if witness is None:
            ropt=[] if args.direct_only else direct_rosser_levels(t,t1,tau,length,Tmax=Q(57,100))
        else:
            ropt=[witness[idx][1]] if witness[idx][0].startswith('Rosser') else []
        rank_ros=[]
        for T in ropt:
            try:
                j,pm,pe,osc=direct_rosser_cell(t,t1,ell,tau,T,H,a,args.pgrid,weight,W,stop)
            except ValueError:
                continue
            val=j*wmass+(pm+pe)*mass+osc
            rank_ros.append((float(val),T))
            if val.is_finite() and (best is None or val.mid()<best[0].mid()):
                best=(val,'Rosser',T,Q(0),j,arb(0),osc,pm,pe)
        # Vary the Rosser sifting endpoint; survivors of the original joint
        # events are still covered. A cap at the presieve edge pays all p.
        for _,T in sorted(rank_ros)[:3]:
            ratios=(Q(0),Q(1,3),Q(2,3)) if witness is None else ((Q(witness[idx][0][6:]),) if len(witness[idx][0])>6 else ())
            for ratio in ratios:
                try:
                    j,pm,pe,osc=direct_rosser_cell(t,t1,ell,tau,T,H,a,args.pgrid,weight,W,stop,cap_ratio=ratio)
                except ValueError:
                    continue
                val=j*wmass+(pm+pe)*mass+osc
                if val.is_finite() and (best is None or val.mid()<best[0].mid()):
                    best=(val,'Rosser'+str(ratio),T,Q(0),j,arb(0),osc,pm,pe)
        if best is None:
            raise ValueError(f'no certified rectangle at {idx} {t} {t1}')
        _,kind,T,r,joint,absolute,osc,pm,pe=best
        if kind.startswith("Rosser"):
            rosser_rem+=osc
        else:
            bilinear+=osc
        fine_edges.extend(sub[1:])
        for i,w in enumerate(wsteps):
            collection['joint_main'].append(w*joint)
            collection['joint_direct'].append(dweights[i]*absolute)
            collection['pair_main'].append(pm)
            collection['pair_rem'].append(pe)
        rows.append((idx,str(t),str(t1),kind,str(T),str(r),float(joint*wmass),float(absolute*dmass+osc),float(pm*mass),float(pe*mass)))
    costs={}
    for k,heights in collection.items():
        costs[k]=prime_integral(fine_edges,heights,ell,True)[0]
    costs['joint_B']=bilinear
    costs['rosser_B']=rosser_rem
    main=pos['base']+pos['positive']-costs['joint_main']-costs['pair_main']-pos['square']
    rem=pos['rem_base']+pos['rem_positive']+costs['joint_direct']+bilinear+rosser_rem+costs['pair_rem']
    print('range',length,stop,'tau,a,b',tau,a,b,'Tbase,Tpos,H',chosen_b,chosen_p,H,flush=True)
    print(' '.join(f'{k}={v.str(12)}' for k,v in {**{k:pos[k] for k in ('base','positive','rem_base','rem_positive','square')},**costs}.items()))
    print('root cut',cbase,'positive types',Counter(s[2] for s in pos['marked_choices']))
    print('types',Counter(r[3] for r in rows),'main',main.str(15),'remainder',rem.str(15),'net',(main-rem).str(16),flush=True)
    if args.csv:
        with open(args.csv,'w',newline='',encoding='utf8') as out:
            wr=csv.writer(out)
            wr.writerow(['cell','t','t1','type','T','r','joint_main_diagnostic','joint_rem_diagnostic','pair_main_diagnostic','pair_rem_diagnostic'])
            wr.writerows(rows)
    return main-rem,rows

def driver():
    p=argparse.ArgumentParser()
    p.add_argument('L',type=int)
    p.add_argument('--stop',type=int)
    for k,v in [('tau','.54'),('a','.055'),('b','.21'),('Tbase',None),('Tpos',None),('H',None)]:
        p.add_argument('--'+k,type=Q,default=None if v is None else Q(v))
    for k,v in [('qgrid',180),('fine_grid',2000),('pgrid',160),('positive_grid',1200),('shortlist',2),('root',8),('mark',8),('pair',3)]:
        p.add_argument('--'+k,type=int,default=v)
    p.add_argument('--direct-only',action='store_true')
    p.add_argument('--csv')
    args=p.parse_args()
    ctx.prec=144
    compute(args,args.L,args.stop)

if __name__=='__main__':
    driver()


