"""S5 reciprocal-phase budget for a joint Selberg square on a frozen prime cell.

joint_bilinear(t0,t1,r,c,L) uses x-exponents and returns a charge in h/L
units. All analytic estimates hold for every log x >= L. Callers multiply
by tau to convert to h/log D units and by the frozen outer amplitude.
"""
import math as _jmath
from fractions import Fraction as _JQ
from functools import lru_cache as _jcache
from flint import arb, ctx, fmpq as _jfmpq, fmpz as _jfmpz


def _jb(x):
    x = _JQ(x)
    return arb(_jfmpq(x.numerator, x.denominator))


@_jcache(maxsize=1)
def _j_phi_sums(precision):
    # Squarefree harmonic sums up to 4095, including k=1.
    limit = 2**12
    phi = list(range(limit))
    free = bytearray([1])*limit
    for p in range(2, limit):
        if phi[p] == p:
            for k in range(p, limit, p):
                phi[k] -= phi[k]//p
            for k in range(p*p, limit, p*p):
                free[k] = 0
    total = arb(0)
    result = []
    for k in range(1, limit):
        if free[k]:
            total += arb(1)/phi[k]
        if (k+1) & k == 0:
            result.append(total)
    assert len(result) == 12
    return result


@_jcache(maxsize=512)
def _j_smooth_gcd(A, B, precision):
    assert min(A,B) > 1
    result = _jb(A).zeta()*_jb(B).zeta()
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        a,b = arb(p)**_jb(-A), arb(p)**_jb(-B)
        result *= (1+a+b)*(1-a)*(1-b)
    return result


@_jcache(maxsize=8192)
def _j_primorial_ratio(radius_log, precision):
    """Uniform upper bound on (d/phi(d))/(L'/L) for d < exp(r L')."""
    cap = _jb(radius_log)
    prod, ratio, p = 1,_JQ(1),2
    while True:
        while not _jfmpz(p).is_prime():
            p += 1
        prod *= p
        new = ratio*_JQ(p,p-1)
        logprod = arb(prod).log()
        if logprod > cap:
            return _jb(ratio).max(_jb(new)*cap/logprod)
        ratio = new
        p += 1


def _j_mertens(loglo):
    assert loglo >= 7
    return (_JQ(42,100) if loglo>=23 else 2 if loglo>=11 else 5)/loglo**3


@_jcache(maxsize=8192)
def _j_weight_series(r,c,L,precision):
    den = _jb(min(r,c))
    if r>c:
        err = _jb(_j_mertens(c*L))
        den = den.max(_jb(2*r-c)-(_jb(r)+arb(1)/L)*_jb(r/c).log()
                      -err*(_jb(r-c)+arb(1)/L))
    ratio = _j_primorial_ratio(r*L,precision)/(den*L)
    return [arb(1).min(ratio*s) for s in _j_phi_sums(precision)]


@_jcache(maxsize=100000)
def _j_geom(p,r,c,L,precision):
    b = arb(2)**_jb(-p)
    acc = 1/(1-b)
    for w in reversed(_j_weight_series(r,c,L,precision)):
        acc = w+b*acc
    # All box powers refer to LOWER dyadic endpoints.
    return b*acc


_JHALF = _JQ(1,2)
_JQUARTER = _JQ(1,4)


@_jcache(maxsize=16000)
def _j_original_dc(t0,t1,r,c,L,prec):
    """S3 Fejer DC on the original support; multiply by exp(-gap*L)."""
    den=_jb(min(r,c))
    if r>c:
        den=den.max(_jb(2*r-c)-(_jb(r)+arb(1)/L)*_jb(r/c).log()
                    -_jb(_j_mertens(c*L))*(_jb(r-c)+arb(1)/L))
    const=arb('3.335677').min(arb('1.599904')+arb('38.15809')*_jb(-r*L/2).exp())
    density=(_jb(t1/t0).log()+_jb(_j_mertens(t0*L))).min(_jb(_JQ(63,50)/(t1*L)))
    return density*(const/den)**2/(2*L)


def _j_dc_cutoffs(kapset, raw, slope, stationary, total,L):
    # Numerics suggest a rational cutoff; the chosen row is fully rechecked.
    dc0=raw*_jb((total-_JHALF)*L).exp()
    at_slope=(dc0/slope).log()
    at_stationary=_jb(_JQ(4,5))*(4*dc0/stationary).log()
    y=at_slope.min(at_stationary)
    tick=int((8*y).mid().floor().unique_fmpz())
    lower=max(_JQ(0),total-_JHALF)
    kapset.update(max(lower,_JQ(tick+i,8*L)) for i in (-8,0,8))


def joint_ge(t0,t1,r,c,L):
    t0,t1,r,c=map(_JQ,(t0,t1,r,c))
    assert 0<t0<t1 and 0<c<=min(r,t0) and r>0 and L>=16
    assert (1-r-t1)*L>=1 and t0*L>=7
    # The Cauchy outer axis is the longer merged axis m=q*a.
    delta = arb(1).min(_jb(t1/t0).log()+_jb(_j_mertens(t0*L)))
    sdelta = delta.sqrt()
    pi, half, quarter = arb.pi(), _JHALF, _JQUARTER
    diagonal = ((1,half,0,0,0),(half,1,0,0,0))
    template = ((1,1,0,0,0),*diagonal,(_JQ(3,2),_JQ(3,2),-half,-half,half),
                (quarter,3*quarter,quarter,quarter,0))
    fixed=[]
    for p,q,phase,xpo,j in template:
        geom = _j_geom(p,r,c,L,ctx.prec)*_j_geom(q,r,c,L,ctx.prec)
        gcd = _j_smooth_gcd(p+q+phase,p+q+2*phase,ctx.prec)
        sparse = delta if p==q==1 else sdelta
        fixed.append(geom*gcd*sparse*(arb(L)**_jb(1+j))/2)
    total=t1+2*r
    # Endpoint derivative estimate (D),(H) of S2 with the actual displacement
    # 2 sqrt(x)/(ge^2). Its low-frequency piece has (g,e) exponents 3/2-s,3/2.
    diff_choices = {1: [], 2: []}
    for idx in (1,2):
        p,q,_,_,_=template[idx]
        raw = 4*(arb(2) if idx==1 else arb(5)).sqrt()
        gap = half-p*(t1+r)-q*r
        for off in (3,8,16):
            lam = total-half-_JQ(off,L)
            if lam<=0:
                continue
            lows=[]
            for s in (quarter, _JQ(1,8)):
                low_gap = gap+s*(total-half-lam)
                if low_gap*L<1:
                    continue
                series = _j_geom(p-s,r,c,L,ctx.prec)*_j_geom(q-s,r,c,L,ctx.prec)
                gcd = _j_smooth_gcd(p+q-s,p+q,ctx.prec)
                coeff = raw*(2*pi)**_jb(s)/(_jb(s)*pi)
                lows.append(series*gcd*sdelta*(L*coeff/2)*_jb(-low_gap*L).exp())
            if lows and gap*L>=2:
                low=min(lows,key=lambda x:x.mid())
                high0 = fixed[idx]*raw*_jb(-gap*L).exp()
                diff_choices[idx].append((lam,low+high0*(arb(1)/2+arb(4).log()/pi),high0))
    # Balancing the DC and positive-resonance powers. Neighbouring candidates
    # absorb the different constants. Each candidate is separately certified.
    centre = max(_JQ(0), (3*total-1-2*r)/5)
    offsets = (-6,-3,0,3,6)
    kapset = {max(_JQ(0),centre+_JQ(i,L)) for i in offsets}
    # When one of the two zero-order harmonics dominates, the radius which
    # balances DC against that term's slope can be much smaller.
    dc0 = 4*fixed[0]*_jb((total-half)*L).exp()
    slope = sum(fixed[i]*k/pi*_jb((p*(t1+r)+q*r-half)*L).exp()
                for i,k,(p,q,_,_,_) in zip((1,2),(4*arb(2).sqrt(),4*arb(5).sqrt()),diagonal))
    ymid = int(((dc0/slope).log()*8).mid().floor().unique_fmpz())
    kapset.update(max(_JQ(0),_JQ(ymid+i,8*L)) for i in (-8,0,8))
    rawdc=_j_original_dc(t0,t1,r,c,L,ctx.prec)
    stat_guess=32*fixed[4]*_jb((quarter*(t1+r)+3*quarter*r-quarter)*L).exp()
    _j_dc_cutoffs(kapset,rawdc,slope,stat_guess,total,L)
    kapset = sorted(kapset)
    best=None
    for kap in kapset:
        eps = _jb(-kap*L).exp()
        if kap:
            w0 = arb(1)/2+(1+(1+eps).log()+_jb(kap*L))/pi
            wneg = _jb(_JQ(3,2)).zeta()/pi+(2*eps.sqrt()).min(arb(1)/2)
            wpos = (1+eps)**_jb(quarter)*(4/pi+arb(1)/2)
            dc = 4
        else:
            w0 = wneg = wpos = 1/(2*pi)+arb(1)/4
            dc=2
        coeffs=(dc, 4*arb(2).sqrt()*w0,4*arb(5).sqrt()*w0,
                16*(2/pi).sqrt()*wneg,
                2*wpos*(8*arb(2).sqrt()*_jb(_JQ(5,2))/15).sqrt()
                *arb(4)**_jb(1+quarter)*(1+2*_jb(-_JQ(L,2)).exp())**_jb(quarter))
        values=[]; gaps=[]
        for idx,((p,q,phase,xpo,j),cnst,cf) in enumerate(zip(template,fixed,coeffs)):
            if idx==0:
                xpo=-kap
            elif idx==4:
                xpo+=kap/4
            gap=half-p*(t1+r)-q*r-xpo
            degree = 1+j+int(bool(kap) and idx in (1,2))
            if idx==0 and gap>=0:
                raw=rawdc*_jb(-gap*L).exp()
                if gap*L>=degree:
                    raw=raw.min(cnst*cf*_jb(-gap*L).exp())
                values.append(raw)
                gaps.append(gap)
                continue
            if gap<=0 or gap*L<degree:
                break
            paid=cnst*cf*_jb(-gap*L).exp()
            for lam,base,slope0 in diff_choices.get(idx,()):
                if kap>=lam:
                    paid=paid.min(base+slope0*_jb((kap-lam)*L)/pi)
            values.append(paid)
            gaps.append(gap)
        if len(values)==len(template):
            value=sum(values,arb(0))
            if best is None or value.mid()<best[0].mid():
                best=value,kap,min(gaps),values
    return (arb.pos_inf(),None,None,[]) if best is None else best


@_jcache(maxsize=10000)
def _j_divmoment(r,L,prec):
    y=_jb(2*r*L)
    # majorizes sum_{n<=e^y} d_9(n)/e^y by induction on log-harmonic measures
    poly=sum(_jmath.comb(8,k)*y**k/_jmath.factorial(k) for k in range(9))
    # 9^omega(n)=sum_{d|n} mu^2(d)8^omega(d); keep the small prime Euler factors.
    s=1+8/y
    correction=arb(1)
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        z=arb(p)**(-s)
        correction*=(1+8*z)*(1-z)**8
    rankin=arb(8).exp()*(1+y/8)**8*correction
    return poly.min(rankin).sqrt()

@_jcache(maxsize=4096)
def _j_divprofiles(r,L,prec):
    y=_jb(2*r*L)
    M=_j_divmoment(r,L,prec)
    # gcd(d1,d2)<2^(j+1). Mark its prime factors with p^(-alpha).
    bounds=[M for j in range(48)]
    s=1+3/y
    for alpha in (_JQ(1,8),_JQ(1,4),_JQ(1,2),_JQ(1)):
        al=_jb(alpha)
        correction=arb(1)
        for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
            z=arb(p)**(-s)
            v=arb(p)**(-al)
            correction*=(1+(3+4*v+v*v)*z)*(1-z)**3*(1-v*z)**4*(1-v*v*z)
        sq=arb(3).exp()*(1+y/3)**3*(1+al).zeta()**4*(1+2*al).zeta()*correction
        step=arb(2)**al
        val=sq.sqrt()
        for j in range(len(bounds)):
            val*=step
            bounds[j]=bounds[j].min(val)
    return bounds,M


@_jcache(maxsize=30000)
def _j_lcmseries(p,r,c,L,prec):
    b=arb(2)**_jb(-p)
    bounds,M=_j_divprofiles(r,L,prec)
    weights=_j_weight_series(r,c,L,prec)
    acc=M/(1-b)
    for j in reversed(range(len(bounds))):
        w=weights[j] if j<len(weights) else 1
        acc=w*w*bounds[j]+b*acc
    return b*acc

def joint_lcm(t0,t1,r,c,L):
    t0,t1,r,c=map(_JQ,(t0,t1,r,c))
    assert t0*L>=7 and L*(1-max(2*r,t1))>=1 and c<=min(r,t0)
    total = 2*r+t1
    # Long q when its exponent dominates; orient long axis outside Schwarz.
    q_out = t1>=2*r
    a,b = (t1,2*r) if q_out else (2*r,t1)
    half,quarter,pi=_JHALF,_JQUARTER,arb.pi()
    delta = arb(1).min(_jb(t1/t0).log()+_jb(_j_mertens(t0*L)))
    loglo=_jb(t0*L)-arb(2).log()
    if loglo>23:
        delta=delta.min(1/(2*loglo)+arb('0.42')/loglo**3)
    sdelta=delta.sqrt()
    rows=((1,1,0,0),(1,half,0,0),(half,1,0,0),(_JQ(3,2),_JQ(3,2),-half,half),
          (quarter,3*quarter,quarter,0))
    geos=[]
    for i,(p,q,xpo,j) in enumerate(rows):
        pq,pl=(p,q) if q_out else (q,p)
        ratio=arb(2)**_jb(-pq)
        # Extend q dyadic series to infinity; all terms have positive p.
        geo=ratio/(1-ratio)*_j_lcmseries(pl,r,c,L,ctx.prec)
        if i==0:
            sparse=delta
        elif not q_out and i==2:
            sparse=delta
        elif not q_out and i==4:
            sparse=arb(1).min(_jb(_JQ(15,8)).sqrt()*delta)
        else:
            sparse=sdelta
        if q_out and i==4:
            sparse*=_jb(_JQ(15,8)).sqrt()
        geos.append(geo*sparse*arb(L)**_jb(1+j)/2)
    centre=max(_JQ(0),(3*total-1-2*b)/5)
    kapset={max(_JQ(0),centre+_JQ(off,L)) for off in (-8,-4,0,4,8)}
    rawdc=_j_original_dc(t0,t1,r,c,L,ctx.prec)
    slope=sum(geos[i]*cn/pi*_jb((p*a+q*b-half)*L).exp()
              for i,cn,(p,q,_,_) in zip((1,2),(4*arb(2).sqrt(),4*arb(5).sqrt()),rows[1:3]))
    stat_guess=32*geos[4]*_jb((quarter*a+3*quarter*b-quarter)*L).exp()
    _j_dc_cutoffs(kapset,rawdc,slope,stat_guess,total,L)
    best=None
    for k in kapset:
        e=_jb(-k*L).exp()
        if k:
            w0=arb(1)/2+(1+(1+e).log()+_jb(k*L))/pi
            wneg=_jb(_JQ(3,2)).zeta()/pi+(2*e.sqrt()).min(arb(1)/2)
            wpos=(1+e)**_jb(quarter)*(4/pi+arb(1)/2)
            dc=4
        else:
            dc=2
            w0=wneg=wpos=1/(2*pi)+arb(1)/4
        coeffs=(dc,4*arb(2).sqrt()*w0,4*arb(5).sqrt()*w0,16*(2/pi).sqrt()*wneg,
                2*wpos*(8*arb(2).sqrt()*_jb(_JQ(5,2))/15).sqrt()*arb(4)**_jb(1+quarter)*(1+2*_jb(-_JQ(L,2)).exp())**_jb(quarter))
        vals=[]; gaps=[]
        for i,((p,q,xpo,j),cf,geo) in enumerate(zip(rows,coeffs,geos)):
            xpo=-k if i==0 else xpo+k/4 if i==4 else xpo
            gap=half-p*a-q*b-xpo
            degree=5+j+int(bool(k) and i in (1,2))
            if i==0 and gap>=0:
                raw=rawdc*_jb(-gap*L).exp()
                if gap*L>=degree:
                    raw=raw.min(geo*cf*_jb(-gap*L).exp())
                vals.append(raw)
                gaps.append(gap)
                continue
            if gap<=0 or gap*L<degree: break
            vals.append(geo*cf*_jb(-gap*L).exp()); gaps.append(gap)
        if len(vals)==5:
            value=sum(vals,arb(0))
            if best is None or value.mid()<best[0].mid():
                best=value,k,min(gaps),vals
    return (arb.pos_inf(),None,None,[]) if best is None else best


def joint_method_detail(t0,t1,r,c,L):
    ge=joint_ge(t0,t1,r,c,L)
    lcm=joint_lcm(t0,t1,r,c,L)
    if lcm[0].is_finite() and (not ge[0].is_finite() or lcm[0].mid()<ge[0].mid()):
        return ('q-lcm', *lcm)
    return ('g-e', *ge)


def joint_bilinear_detail(t0,t1,r,c,L):
    return joint_method_detail(t0,t1,r,c,L)[1:]


def joint_bilinear(t0,t1,r,c,L):
    return joint_bilinear_detail(t0,t1,r,c,L)[0]
