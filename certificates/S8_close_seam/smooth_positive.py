"""Uniform Rosser support counts from the largest allowed prime and log d."""
from fractions import Fraction as Q
from functools import lru_cache

from flint import arb
from smooth_window import opt, ball, mesh

SCALE = 10**10
STEP = Q(1, 2)


def up(x):
    return int((x.upper()*SCALE).ceil().unique_fmpz())


@lru_cache(maxsize=1)
def small_weights():
    # Bins ((j-1)/2,j/2] of log p. The last exact endpoint is exp(11).
    buckets=[arb(0) for _ in range(23)]
    for p,flag in enumerate(opt.f.sieve(60001)):
        if flag and p>=3:
            lp=arb(p).log()
            j=int((2*lp).ceil().unique_fmpz())
            if j<=22:
                buckets[j]+=lp/p
    return [up(v) for v in buckets]


@lru_cache(maxsize=400)
def density_table(maxj, maxi):
    small=small_weights()
    weights=[]
    for j in range(1,maxj+1):
        t=(j-1)*STEP
        upper=j*STEP
        if j<len(small):
            weight=small[j]
        else:
            vals=ball(upper/t).log()+ball(opt.s.mertens_pair(t))
            weight=up(ball(upper)*vals)
        if weight:
            weights.append((j,weight))
    caps=[SCALE]
    exp_upper=[up(ball(-k*STEP).exp()) for k in range(21)]
    for i in range(1,maxi+1):
        # C_i bounds Psi(Y)/Y on the entire ray log Y >= i/2.
        t=i*STEP
        integ=min([SCALE]+[exp_upper[k]+caps[i-k] for k in range(1,min(i,20)+1)])
        total=integ*SCALE+sum(w*caps[max(0,i-j)] for j,w in weights)
        den=i*SCALE
        cap=(2*total+den-1)//den
        odd=up((1+ball(-t).exp())/2)
        caps.append(min(caps[-1],cap,odd))
    return caps


def density(log_min, logz):
    i=int((2*log_min).lower().floor().unique_fmpz())
    assert i>=0
    j=(2*logz).__ceil__()
    return ball(Q(density_table(j,((i+19)//20)*20)[i],SCALE))


def candidates(tau,a,b,L,stop,delta):
    import smooth_general as gen
    s=opt.s
    ell,top=tau*L,tau*stop
    U,V,W=opt.weight_params(tau)
    assert 0<V<a<b<Q(1,3)<U<1 and ball(b*ell)>arb(s.S5_END).log()
    assert 2*ball(Q(-L,2)).exp()<ball(s.DEGREE_SLACK*L)
    A=ball(s.S5_TAG)
    es=mesh(a,b,1600)
    weights=[ball(opt.s5_weight(u,U,V)) for u in es[:-1]]
    assert all(w>=0 for w in weights)
    mass=s.prime_integral(es,weights,ell,True)[0]
    improvement=((-s.endpoint_error(b,ell)).exp()/(1-1/(2*ball(b*ell)**2))).max(1)
    root=[]
    marked=[]
    def fee(T,small):
        ratio=ball((T-Q(1,2))*(stop if T>Q(1,2) else L)).exp()
        assert ball(small*L)>arb(100000).log()
        cap=density(ball(small*L)+A.log(),b*top)
        discount=(A*ratio/(4*ball(delta))).min(1)
        return ball(top)*ratio/2*A*cap*discount/ball(1-delta)
    for g in (-2,-1,0,1,2,3,4):
        T=Q(1,2)-Q(g,L)
        if T>tau or T<3*b*tau or T>16*b*tau:
            continue
        root.append((ball(W)*(improvement*s.lower(b,T/tau,ell)-fee(T,T)),g))
        term=[w*s.lower(b,T/tau-v,ell) for w,v in zip(weights,es[1:])]
        marked.append((improvement*s.prime_integral(es,term,ell,False)[0]-mass*fee(T,T-tau*b),g))
    best1,g1=max(root,key=lambda t:float(t[0]))
    best2,g2=max(marked,key=lambda t:float(t[0]))
    return best1+best2-gen.bad_square(tau,a,U,W,L,stop)/ball(1-delta),g1,g2


if __name__=='__main__':
    import sys
    import smooth_general as gen
    for row in sys.argv[1:]:
        L,stop,tau,a,b,delta=map(Q,row.split(','))
        L,stop=int(L),int(stop)
        args=(tau,a,b,L,stop,delta)
        old=gen.positive_candidates(*args)
        new=candidates(*args)
        print(L,stop,'old',old,'new',new,'gain',new[0]-old[0],flush=True)
