"""Floating search including both Fourier axes, direct upper Rosser and wheel.

The drawing uses a finite candidate family; all threshold assertions use a separate
Arb replay. q and marked-p integrals here are numerical quadratures.
"""
from functools import lru_cache
from pathlib import Path
from fractions import Fraction as Q
import csv
import json
import math
import argparse
import numpy as np
import level_profile as m
import finite_fourier as fourier
from extension_wheel import candidates as wheel_hull

HERE=Path(__file__).resolve().parent
P=(1.,.5,1.5,.25)
S=(.5,1.,1.5,.75)
PH=(0.,0.,-.5,.25)

@lru_cache(maxsize=1)
def tables():
    m.s5.ctx.prec=144
    bounds=[]
    moments=[]
    for i in range(1,130):
        bounds.append(list(map(float,fourier.numerator_bounds(i,144))))
        row,tail=fourier.ledger._j_divprofiles(Q(i),1,144)
        moments.append([*map(float,row),float(tail)])
    return np.array([bounds[0],*bounds]),np.array([moments[0],*moments])

@lru_cache(maxsize=1)
def upper_table():
    x,tail=m.s5.s5_envelope(144)
    return np.array(x[1],dtype=float)/float(m.s5.S5_SCALE)+1

def minfour(dc,aa,bb,neg,pos):
    f=aa+bb
    k=np.maximum(1,np.minimum(dc/np.maximum(f/math.pi,1e-200),
                               (dc/np.maximum(.36*pos,1e-200))**.8))
    w=np.minimum(.5+(1+np.log(k))/math.pi,.43+np.log(k)/math.pi+.25*(1-1/k))
    return dc/(k+1)+f*w+neg*1.2+pos*np.maximum(.409,1.44*k**.25-1.04)

def oscillation(L,tau,outer,levels,r,c,den,W,w,H):
    lo,hi=outer[:-1,None]*tau,outer[1:,None]*tau
    rx=r*tau
    top=hi+2*rx
    logR=rx*L
    ix=np.clip(np.ceil(logR).astype(int),0,129)
    bounds,mom=tables()
    ws=np.minimum(1,bounds[ix]/den[:,:,None])
    mat=mom[ix]
    rho=np.minimum(np.log(hi/lo)+.21/(lo*L)**3,.25)
    ud=np.minimum(rho,.5/(lo*L-np.log(2))+.42/(lo*L-np.log(2))**3)
    span=1+np.floor((hi-lo)*L/np.log(2))
    cap2=np.interp(np.maximum(0,logR),*m.signed_table())
    unsigned=np.minimum(3.335677,1.599904+38.15809*np.exp(-logR/2))**2
    dc=np.minimum(rho,1.26/(hi*L))*L/(2*den**2)*np.exp((top-.5)*L)
    amps=(W-w(lo/tau))*tau
    def geom(p):
        z=2**-p
        factors=z**np.arange(1,13)
        return ws@factors+z**13/(1-z)
    def lcm(p):
        z=2**-p
        A=ws**2*mat[:,:,:12]
        return A@(z**np.arange(1,13))+mat[:,:,12:48]@(z**np.arange(13,49))+mat[:,:,48]*z**49/(1-z)
    geo={p:geom(p) for p in set(P+S)}
    lg={p:lcm(p) for p in set(P+S)}
    constants=(4*np.sqrt(2),4*np.sqrt(5),16*np.sqrt(2/np.pi),2*np.sqrt(8*np.sqrt(2)*2.5/15)*4**1.25)
    options=[]
    for mode in ('ge','outer','inner'):
        vals=[]
        for j,(p,s,h) in enumerate(zip(P,S,PH)):
            if mode=='ge':
                product=float(fourier.ledger._j_smooth_gcd(Q(p+s+h),Q(p+s+2*h),144))
                space=geo[p]*geo[s]*product*np.sqrt(rho)
                power=p*(hi+rx)+s*rx+h-.5
            else:
                pq,pl=(p,s) if mode=='outer' else (s,p)
                z=2**-pq
                sparse=np.sqrt(ud)
                if j==3:
                    sparse=sparse*np.sqrt(15/8) if mode=='outer' else np.minimum(1,ud*np.sqrt(15/8))
                if mode=='inner' and j==1:
                    sparse=ud
                space=z*(1-z**span)/(1-z)*lg[pl]*sparse
                power=pq*hi+pl*2*rx+h-.5
            vals.append(L/2*space*constants[j]*(np.sqrt(L) if j==2 else 1)*np.exp(power*L))
        options.append(amps*minfour(dc*(unsigned if mode=='ge' else np.minimum(unsigned,cap2)),*vals))
    # Direct tagged Rosser with finite integer cutoff and shortened sieve endpoint.
    sigma=levels-hi
    rcap=np.minimum(sigma/tau,np.minimum(lo/tau,(1-hi/tau)/2))
    prime=[]
    for qouter in (True,False):
        a,b=(ud,33/128) if qouter else (33/128,ud)
        co=(a*b,2*np.sqrt(a*(33/128)*b),2*b*np.sqrt(a*(4+3/np.pi*(L+12))),
            2*np.sqrt(a*b*L/np.pi),2*b*np.sqrt(16*np.sqrt(2/np.pi)*a)*2**(-.25))
        terms=[]
        for p,s,e,con in zip((1.,*P),(1.,*S),(0.,*PH),co):
            pq,pd=(p,s) if qouter else (s,p)
            z=2**-pq
            terms.append(con*L/2*(1-z**span)/(1-z)/(1-2**-pd)*.10331**pd*
                         np.exp((pq*hi+pd*sigma+e-.5)*L))
        prime.append(amps*(minfour(*terms)+64*L*rho*np.exp((hi-.5)*L)))
    return np.minimum.reduce(options),np.minimum(*prime),rcap

@lru_cache(maxsize=4)
def wheel(smooth):
    hull,cross=wheel_hull(smooth,500000)
    return np.array([float(r[0]) for r in hull]),np.array([float(r[1]) for r in hull]),cross

def choose_mixed(L,tau,a,b,edges,levels,fixed,direct,osc,grant,W,w):
    t,t1=edges[:-1,None],edges[1:,None]
    mass=np.log(t1/t)
    ell=tau*L
    B,Ros,rcap=osc
    error=np.minimum(direct,B)
    raw=fixed+error
    ids=raw.argmin(axis=1)
    ind=np.arange(len(ids))
    height=fixed[ind,ids].copy()
    fee=error[ind,ids].copy()
    methods=np.where(direct[ind,ids]<=B[ind,ids],'abs','B').astype(object)
    ts=levels[ids].copy()
    s=levels[None,:]/tau-t1
    for scale in (1.,.5):
        cap=np.maximum(.001,np.minimum(s,a+scale*np.maximum(0,rcap-a)))
        valid=(s>=cap)&(cap*ell>math.log(463181))&(s/cap<=16)&(s*ell>12)
        hi=np.minimum(cap,s/3)
        # Use a midpoint p quadrature for the unpaid marked primes.
        p=a+(np.arange(8)+.5)/8*(np.maximum(hi,a)-a)[:,:,None]
        pr=(.5-2.2/L-t1[:,:,None]*tau-p*tau)/(2*tau)
        g=m.gram(pr,np.minimum(t[:,:,None],pr),ell)
        residual=(np.maximum(0,hi-a)/8*np.sum(w(p)/p*(ell/g+
               np.minimum(3.335677,1.6+38.16*np.exp(-pr*ell/2))**2*ell/(2*g**2)*np.exp(-2.2)),axis=2))
        residual+=np.where(np.any((pr<=0)&(hi[:,:,None]>a),axis=2),1e6,0)
        upper=upper_table()[np.clip((2048*s/cap).astype(int),0,16*2048)]
        fix=mass*((W-w((t+t1)/2))*np.exp(-np.euler_gamma)/cap*upper*(1+1/(2*(cap*ell)**2))+residual)
        rr=np.where(valid,fix+Ros,np.inf)
        ii=rr.argmin(axis=1)
        take=rr[ind,ii]<height+fee
        height[take]=fix[ind,ii][take];fee[take]=Ros[ind,ii][take]
        methods[take]=('Rosser' if scale==1 else 'Rosser1/2')
        ts[take]=levels[ii][take]
    sm=500000 if a*ell>math.log(500001) else (10000 if a*ell>math.log(10001) else 1000)
    wm,we,cut=wheel(sm)
    qi=np.exp((tau*(t+t1)/2-.5)*L)/2
    ii=np.maximum(0,np.searchsorted(cut,qi.ravel(),side='right')-1)
    wh=(mass*(W-w((t+t1)/2))*ell).ravel()
    wm, we = wh*wm[ii],wh*qi.ravel()*we[ii]
    take=wm+we<height+fee
    height[take]=wm[take];fee[take]=we[take];methods[take]='wheel';ts[take]=0
    return grant-height.sum()-fee.sum(),grant-height.sum(),fee.sum(),list(zip(methods,ts))

def search():
    parser=argparse.ArgumentParser()
    parser.add_argument('lengths',nargs='*',type=int,default=[130,150,180,220,260,300,340,380,410,435,468])
    args=parser.parse_args()
    output=[]
    for L in args.lengths:
        winners=[]
        for tau in (.512,.515,.52,.525,.53,.535,.54,.545,.55):
            res=[]
            low=math.ceil(1000*13.047/(L*tau))/1000
            alow=math.ceil(7000/(L*tau))/1000
            alist=sorted(set([alow,.07,.09,.105,.12]))
            for b in sorted(set([low,.175,.185,.195,.205,.215])):
                if b*L*tau<=math.log(463181) or 3*b*tau>.5-12/L or b<.15: continue
                res.extend(m.candidates(L,tau,b,alist,160,True))
            if res:
                best=max(res,key=lambda x:x[0])
                winners.append((best,tau))
                output.append([L,tau,*best[:3],*best[4:8]])
        best,tau=max(winners,key=lambda x:x[0][0])
        print('mixed',L,tau,*best[:3],*best[4:8],flush=True)
        design=dict(L=L,tau=tau,best_net=best[0],a=best[4],b=best[5],root_gap=best[6],mark_gap=best[7],
                    rows=[[x,round(float(y),3)] for x,y in best[3]])
        path=HERE/f'mixed_design_{L}.json'
        path.write_text(json.dumps(design,separators=(',',':')),encoding='utf8')
    with (HERE/'mixed_profile.csv').open('w',newline='',encoding='utf8') as out:
        writer=csv.writer(out)
        writer.writerow(['L','tau','net','net_main','remainder','a','b','root_gap','marked_gap'])
        writer.writerows(output)

if __name__=='__main__':
    search()
