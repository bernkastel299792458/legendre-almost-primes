"""Recompute the S5 Ray inputs and new S7 finite intervals."""
import argparse
import json
import sys
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from flint import arb
from extension_wheel import upper, smooth_limit, MAX_K
HERE = Path(__file__).resolve().parent
S5 = HERE.parent/'S5_greaves_end_to_end'
spec = spec_from_file_location('s5_standalone', S5/'certificate_s5.py')
s = module_from_spec(spec)
spec.loader.exec_module(s)
ball = s.ball


def score(edges, heights, ell):
    return s.prime_integral(edges,heights,ell,True)[0]


def load_plan(name):
    if name.startswith('design'):
        _,raw,gnum,*cuts=name.split('_')
        tau=Q(int(raw),1000)
        base=load_plan('refinedC')
        prev,olda,oldb,Tb,Tp,H=map(Q,base['exponents'])
        a,b=map(lambda v:Q(int(v),1000),cuts) if cuts else (olda,oldb)
        u,_,_=s.weight_params(tau)
        old_u,_,_=s.weight_params(prev)
        rows=base['rows']
        # Preserve proportional position within the full q-axis.
        shifted=[(b+(Q(edge)-oldb)*(u-b)/(old_u-oldb),kind,T) for edge,kind,T in rows]
        if int(gnum):
            i=0
            out=[]
            for end in s.mesh(b,u,int(gnum))[1:]:
                while i+1<len(shifted) and shifted[i][0]<end: i+=1
                out.append((str(end),shifted[i][1],shifted[i][2]))
        else:
            out=[(str(e),kind,T) for e,kind,T in shifted]
        base['exponents'][:3]=[str(tau),str(a),str(b)]
        base['rows']=out
        return base
    p=HERE/(name+'.json')
    return json.loads((p if p.is_file() else S5/(name+'.json')).read_text(encoding='utf8'))


@lru_cache(maxsize=12)
def positive(name, L):
    data=load_plan(name)
    tau,a,b,tbase,tpos,H=map(Q,data['exponents'])
    _,_,grid,coarse,root_grid=data['grids']
    U,V,W=s.weight_params(tau)
    marked=[]
    for t,t1,plan in zip(s.mesh(a,b,coarse),s.mesh(a,b,coarse)[1:],data['marked']):
        ok=plan[0]=='B+' and s.positive_b_bound(t*tau,t1*tau,Q(plan[1])-t1*tau,L,fourier=plan[2]).is_finite()
        marked.append(plan if ok else ['abs',str(tpos),None])
    pos=s.positive_select(tau,L,a,b,grid,tbase,tpos,coarse,witness=marked)
    root=data['root'].copy()
    c=Q(root['c'])
    if not ball(c*tau*L)>arb(s.S5_END).log():
        root={'c':str(b),'levels':[]}
    else:
        edges=s.mesh(c,b,root_grid) if c<b else []
        levels=[]
        for t,t1,plan in zip(edges,edges[1:],root['levels']):
            ok=plan[0]=='B+' and s.positive_b_bound(t*tau,t1*tau,Q(plan[1])-t1*tau,L,fourier=plan[2]).is_finite()
            levels.append(plan if ok or plan[0]=='abs' else ['abs',str(tbase),None])
        root['levels']=levels
    base,extra,c=s.base_buchstab(tau,L,b,tbase,Q('.15'),root_grid,witness=root)
    return base+pos['positive']-pos['square']-pos['rem_base']-extra-pos['rem_positive']


def finite_positive(name,L,stop):
    from finite_fourier import odd_rosser
    data=load_plan(name)
    tau,a,b,Tbase,Tpos,_=map(Q,data['exponents'])
    _,_,fg,cg,bg=data['grids']
    original=s.positive_b_bound
    def finite(t,t1,sigma,length,fourier=None,details=False):
        bound,K,_,_,direction=odd_rosser(t,t1,sigma,length,stop,s.ctx.prec)
        return (bound,(direction,K)) if details else bound
    s.positive_b_bound=finite
    try:
        # Finite Fourier is a valid choice for any candidate in both S5 trees.
        # Vary the directly counted root level; recompute its actual cost each time.
        out=[]
        for g in (7,9,11):
            tb=max(2*b*tau, Q(1,2)-Q(g,L))
            tp=max(3*b*tau, Q(1,2)-Q(g,L))
            if max(tb,tp)>tau or (Q(1,2)-max(tb,tp))*L<1: continue
            pos=s.positive_select(tau,L,a,b,fg,tb,tp,cg)
            c=max(Q('.15'),(Q(131,10)/(tau*L)))
            if c>b: c=b
            base,extra,_=s.base_buchstab(tau,L,b,tb,c,bg)
            out.append(base+pos['positive']-pos['square']-pos['rem_base']-extra-pos['rem_positive'])
        return max(out,key=lambda v:v.mid())
    finally:
        s.positive_b_bound=original


def evaluate(name,L,stop,limit=MAX_K,finite_B=False,capture=False,large=False,tune=False,merge=False):
    from joint_signed import install_pair, signed_cap
    install_pair(s)
    assert isinstance(L,int) and L<=stop
    data=load_plan(name)
    tau,a,b,tbase,tpos,H=map(Q,data['exponents'])
    pg,fg,*_=data['grids']
    ell=tau*L
    U,V,W=s.weight_params(tau)
    def w(t): return s.s5_weight(t,U,V)
    smooth=smooth_limit(ball(a*ell),limit)
    assert smooth>19 and a<=b and tau*U<Q(1,2)
    if name.startswith('design'):
        assert finite_B and tune
        granted=finite_positive(name,L,stop)
    else:
        granted=positive(name,L)
        if finite_B and tune: granted=granted.max(finite_positive(name,L,stop))
    cols=[]
    edges=[b]
    oscillation=arb(0)
    picks=Counter()
    alt_gain=arb(0)
    info=[]
    def choose(t,end,kind,level):
        t1,T=Q(end),Q(level)
        assert t<t1<=U and T>tau*t1
        sub=s.mesh(t,t1,fg)
        amps=[ball(W-w(u)) for u in sub[:-1]]
        choices=[]
        def add(tag,col,extra):
            if extra.is_finite():
                choices.append((score(sub,col,ell)+extra,tag,col,extra))
        for shift in ((0,-4,-8,4,-12,-16,8) if tune else (0,)):
            T=Q(level)+Q(shift,1000)
            if kind.startswith('Rosser'):
                capratio=Q(kind[6:]) if len(kind)>6 else Q(1)
                try:
                    j,m,e,delta=s.direct_rosser_cell(t,t1,ell,tau,T,H,a,pg,w,W,stop,cap_ratio=capratio)
                    if ball(t*tau*L)-arb(2).log()>23:
                        add('Rosser',[h*j+m+e for h in amps],delta)
                    if finite_B:
                        from finite_fourier import odd_rosser
                        fee=odd_rosser(t*tau,t1*tau,T-tau*t1,L,stop,s.ctx.prec)[0]
                        add('finite-Rosser',[h*j+m+e for h in amps],ball(tau*(W-w(t)))*fee)
                except ValueError:
                    pass
            if tune or not kind.startswith('Rosser'):
                family,*cut=kind.split('@')
                r=(T/tau-t1)/2
                c=min(t,r,(1-t1)/2)
                if cut:
                    lower=min(c,max(a,r/2))
                    c=lower+Q(cut[0])*(c-lower)
                if not (0<c<=min(t,r) and 2*c+t1<=1 and r<=2*c): continue
                if r>c and c*ell<7: continue
                g,d=s.gram(r,c,ell)
                j=1/(g+d/ball(tau*stop))
                try:
                    m,e=s.pair_cell(t,t1,r,c,ell,tau,H,a,pg,g,d,w,W,stop)
                except ValueError:
                    continue
                if family=='B' and shift==0:
                    met,total,_,_,_=s.joint_method_detail(t*tau,t1*tau,r*tau,c*tau,L)
                    add(met,[h*j+m+e for h in amps],ball(tau*(W-w(t)))*total)
                if finite_B:
                    from finite_fourier import select
                    met,total,*_=select(t*tau,t1*tau,r*tau,c*tau,L,stop)
                    add(met,[h*j+m+e for h in amps],ball(tau*(W-w(t)))*total)
                gap=Q(1,2)-T
                absolute=s.direct_square(r,ell,g,d,max(gap,0),L)
                den=g+d.min(g*ball(ell))/ball(ell)
                signed=signed_cap(ball(r*ell))*ball(-max(gap,0)*L).exp()/(2*ball(ell)*den**2)
                absolute=absolute.min(signed)
                if gap<0: absolute*=(-ball(gap*stop)).exp()
                add('abs',[h*(j+absolute*(-ball((t1-hi)*ell)).exp())+m+e for hi,h in zip(sub[1:],amps)],arb(0))
        if tune:
            from finite_fourier import odd_rosser
            for actual in [Q(k,1000) for k in (500,515,525,535,545,555,565)]:
                sigma=actual/tau-t1
                if sigma<=0 or not ball(sigma*ell)>arb(100000).log(): continue
                capmax=min(sigma,max(a,min(t,(1-t1)/2)))
                for cap in set((capmax,min(capmax,max(a,Q(131,10)/ell)))):
                    if not 1<=sigma/cap<=16 or not ball(cap*ell)>arb(s.S5_END).log(): continue
                    j=s._rosser(True,cap,sigma,ell)
                    delta=ball(tau*(W-w(t)))*odd_rosser(t*tau,t1*tau,actual-tau*t1,L,stop,s.ctx.prec)[0]
                    cut=min(cap,sigma/3)
                    m=e=arb(0)
                    if cut>a:
                        assert cut<=t and 2*cut+t1<=1
                        ps=s.mesh(a,cut,pg)
                        parts=[s.pair_factor(t,t1,v,ell,tau,H,ball(w(v)),stop) for v in ps[1:]]
                        m=score(ps,[p[0] for p in parts],ell)
                        e=score(ps,[p[1] for p in parts],ell)
                    add('free-Rosser',[h*j+m+e for h in amps],delta)
        if large:
            from extension_large import fixed_row
            entry=fixed_row(s,t,t1,tau,L,stop,a,H,pg,fg,w,W,sub,amps,score)
            if entry is not None: choices.append(entry)
        old=min((item[0] for item in choices),key=lambda q:q.mid(),default=arb.pos_inf())
        hs=[]
        for hi,h in zip(sub[1:],amps):
            val,param=upper(smooth,limit,tau,L,stop,hi)
            hs.append(h*val)
        add('wheel',hs,arb(0))
        best,tag,col,osc=min(choices,key=lambda item:item[0].mid())
        return sub,col,osc,tag,old,best
    rows=data['rows']
    qedges=[b]+[Q(row[0]) for row in rows]
    path={0:(arb(0),None,None)}
    for i,t in enumerate(qedges[:-1]):
        prev=path[i][0]
        for step in ((1,2,4,8) if merge else (1,)):
            j=i+step
            if j>len(rows): continue
            _,kind,level=rows[i+(step-1)//2]
            result=choose(t,qedges[j],kind,level)
            total=prev+result[-1]
            if j not in path or total.mid()<path[j][0].mid():
                path[j]=(total,i,result)
    order=[]
    j=len(rows)
    while j:
        _,j,result=path[j]
        order.append(result)
    for sub,col,osc,tag,old,best in reversed(order):
        if tag=='wheel' and old.is_finite(): alt_gain+=old-best
        picks[tag]+=1
        assert sub[0]==edges[-1]
        edges.extend(sub[1:]);cols.extend(col)
        oscillation+=osc
        if capture: info.append((str(sub[0]),str(sub[-1]),tag,best.str(12),old.str(12)))
    assert edges[-1]==U
    cost=score(edges,cols,ell)+oscillation
    margin=granted-cost
    print('slab',L,stop,name,'positive net',granted.str(13),'cost',cost.str(13),
          'wheel finite old row gain',alt_gain.str(10),'methods',dict(picks),'margin',margin.str(17),flush=True)
    return margin,info


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--name',default='refinedC')
    p.add_argument('--run',action='append',nargs=2,type=int,default=[])
    p.add_argument('--limit',type=int,default=MAX_K)
    p.add_argument('--verify',type=Path)
    p.add_argument('--tune',action='store_true')
    p.add_argument('--merge',action='store_true')
    p.add_argument('--large',action='store_true')
    p.add_argument('--finite-b',action='store_true')
    args=p.parse_args()
    if args.verify:
        s.verify_gram_constants()
        s.constants(s.ctx.prec)
        plan=json.loads(args.verify.read_text(encoding='utf8'))
        next_left=plan['start']
        for p0,p1,name,*options in plan['slabs']:
            assert p0==next_left and p1>p0
            margin,_=evaluate(name,p0,p1,plan['limit'],plan.get('finite_B',False),large=plan.get('large',False),tune=plan.get('tune',False),merge=(options[0] if options else plan.get('merge',False)))
            assert margin>0
            next_left=p1
        assert next_left==468
        print('VERIFIED extension to S5 ray, L >=',plan['start'])
    for left,right in args.run:
        evaluate(args.name,left,right,args.limit,args.finite_b,large=args.large,tune=args.tune,merge=args.merge)



