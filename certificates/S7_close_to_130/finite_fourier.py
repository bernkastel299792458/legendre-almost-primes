"""Finite-slab S2/S5 Fourier bounds. All returned costs are in h/log(x) units."""
from functools import lru_cache
from fractions import Fraction as Q
from pathlib import Path
import math
import sys

S5 = Path(__file__).resolve().parents[1] / 'S5_greaves_end_to_end'
sys.path.insert(0, str(S5))
from flint import arb, ctx, fmpz
import main_s5 as main
import ledger_s5 as ledger

ball = main.ball
PRIMES = (2, 3, 5, 7, 11)
DEPTH = 12
HALF, QUARTER = Q(1, 2), Q(1, 4)
POWERS = ((1, HALF, 0), (HALF, 1, 0), (3*HALF, 3*HALF, -HALF),
          (QUARTER, 3*QUARTER, QUARTER))


@lru_cache(maxsize=4)
def coprime_sums(precision):
    n = 1 << DEPTH
    phi = list(range(n))
    free = bytearray([1])*n
    for p in range(2, n):
        if phi[p] == p:
            for j in range(p, n, p):
                phi[j] -= phi[j] // p
            for j in range(p*p, n, p*p):
                free[j] = 0
    rows = []
    for mask in range(1 << len(PRIMES)):
        modulus = math.prod(p for i, p in enumerate(PRIMES) if mask >> i & 1)
        value = arb(0)
        row = []
        for j in range(1, n):
            if free[j] and math.gcd(modulus, j) == 1:
                value += arb(1)/phi[j]
            if not (j & (j+1)):
                row.append(value)
        rows.append((modulus, row))
    return rows


@lru_cache(maxsize=350)
def numerator_bounds(log_upper, precision):
    # An integer upper bound on log R makes the table reusable across q-cells.
    ceiling = arb(log_upper).exp()
    values = [arb(0) for _ in range(DEPTH)]
    for modulus, row in coprime_sums(precision):
        if modulus > ceiling:
            continue
        product = modulus
        norm = math.prod(Q(p, p-1) for p in PRIMES if modulus % p == 0)
        p = PRIMES[-1]+1
        while True:
            while not fmpz(p).is_prime():
                p += 1
            product *= p
            if product > ceiling:
                break
            norm *= Q(p, p-1)
            p += 1
        for i, v in enumerate(row):
            values[i] = values[i].max(ball(norm)*v)
    return values


@lru_cache(maxsize=8192)
def amplitudes(r, c, left, right, precision):
    g, d = main.gram(r, c, left)
    den = g*ball(left)+d
    assert den > 0
    return [arb(1).min(v/den) for v in numerator_bounds(math.ceil(r*right), precision)]


@lru_cache(maxsize=512)
def factor(k, precision):
    # A few small K are summed exactly. For large K use dyadic frequency
    # subintervals and the decreasing power k^(a-1) in the Vaaler part.
    pi = arb.pi()
    J = k+1
    if k <= 128:
        vals = [arb(0), arb(0), arb(0)]
        for i in range(1, J):
            u = arb(i)/J
            phi = u+pi*u*(1-u)*(pi*u).cot()
            w = phi/(pi*i)+(1-u)/J
            vals[0] += w
            vals[1] += w/arb(i).sqrt()
            vals[2] += w*arb(i).root(4)
        return vals
    # Split the Vaaler sum at exact integer endpoints k/J in [i/32,(i+1)/32).
    vals = [arb(k)/(2*J), (arb(1)/2).min(2/arb(J).sqrt()),
            arb(J).root(4)*((arb(1)/2).min(arb(16)/45+arb(4)/(5*J)))]
    for i in range(32):
        lo = max(1, (i*J+31)//32)
        hi = min(k, ((i+1)*J-1)//32)
        if lo > hi:
            continue
        a, b = arb(i)/32, arb(i+1)/32
        cap = arb(1)
        if i:
            prod = b*(1-a) if i<16 else a*(1-b)
            cap = cap.min(b+pi*prod*(pi*a).cot())
        for j, exponent in enumerate((0, -HALF, QUARTER)):
            power = ball(exponent)
            integral = (arb(hi)/lo).log() if exponent == 0 else (
                       arb(hi)**power-arb(lo)**power)/power
            vals[j] += cap*(arb(lo)**(power-1)+integral)/pi
    return vals


@lru_cache(maxsize=32768)
def bound(t0, t1, r, c, left, right, precision):
    assert 0 < t0 < t1 and 0 < c <= min(t0, r) and 7 <= t0*left
    assert left <= right and (1-max(t1+r, 2*r))*left>=1
    left, right = Q(left), Q(right)
    weights = amplitudes(r, c, left, right, precision)
    def series(p, ws, tail):
        u = arb(2)**ball(-p)
        value = tail/(1-u)
        for w in reversed(ws):
            value = w+u*value
        return u*value
    loglo = ball(t0*left)-arb(2).log()
    reciprocal_mass = ball(t1/t0).log()+ball(ledger._j_mertens(t0*left))
    delta = arb(1).min(reciprocal_mass)
    q_density = delta
    if loglo > 23:
        q_density = delta.min(1/(2*loglo)+arb('.42')/loglo**3)
    # A signed LCM square can be used for the entire positive Fejer error
    # in the q-lcm branch. The g-e branch retains the unsigned raw DC norm.
    g, d = main.gram(r, c, left)
    den = g*ball(left)+d
    old_cap = arb('3.335677').min(arb('1.599904')+arb('38.15809')*ball(-r*left/2).exp())**2
    from joint_signed import signed_cap
    signed = old_cap.min(signed_cap(ball(r*left)))
    q_count = delta.min(ball(Q('1.26')/(t1*left)))
    def scaled(e):
        return ball(e*(right if e>0 else left)).exp()
    rawdc = q_count * ball(right)/(2*den**2) * scaled(t1+2*r-HALF)
    moment, tail = ledger._j_divprofiles(r, left, precision)
    growth = ball(right/left)**4
    lcm_weights = [(weights[j]**2 if j<len(weights) else arb(1))*m*growth
                   for j, m in enumerate(moment)]
    from joint_lcm_moment import bounds as lcm_moments, finite_tail
    lcm_weights=[old.min(new) for old,new in zip(lcm_weights,lcm_moments(r,c,left,right,precision))]
    lcm_weights=finite_tail(r,left,right,weights,lcm_weights,tail*growth,precision)
    # Right endpoint exactly on a dyadic boundary may have one extra box.
    count = 1+int((ball((t1-t0)*right)/arb(2).log()).upper().floor().unique_fmpz())
    patterns = []
    pi = arb.pi()
    constants = [4*arb(2).sqrt(), 4*arb(5).sqrt(), 16*(2/pi).sqrt(),
                 2*(8*arb(2).sqrt()*ball(Q(5,2))/15).sqrt()*arb(4)**ball(Q(5,4))
                 *(1+2*ball(-left/2).exp()).root(4)]
    for mode in ('g-e', 'q-out', 'lcm-out'):
        parts = []
        for i, (p, q, phase) in enumerate(POWERS):
            if mode == 'g-e':
                from joint_mean import geometry
                geo = geometry(p,q,phase,weights,den,precision)
                geo *= reciprocal_mass.sqrt()
                e = p*(t1+r)+q*r+phase-HALF
            else:
                pq, pl = (p,q) if mode == 'q-out' else (q,p)
                u = arb(2)**ball(-pq)
                geo = u*(1-u**count)/(1-u)*series(pl,lcm_weights,arb(0))
                sparse = q_density.sqrt()
                if i == 3:
                    if mode == 'q-out':
                        sparse *= ball(Q(15,8)).sqrt()
                    else:
                        sparse = arb(1).min(ball(Q(15,8)).sqrt()*q_density)
                if mode == 'lcm-out' and i == 1:
                    sparse = q_density
                geo *= sparse
                e = pq*t1+pl*2*r+phase-HALF
            value = geo*constants[i]*ball(right)/2*scaled(e)
            if i == 2:
                value *= ball(right).sqrt()
            parts.append(value)
        dc = rawdc*(old_cap if mode == 'g-e' else signed)
        patterns.append((mode, dc, parts))
    # Floating ranking proposes K only. Evaluate the accepted integers in Arb.
    best = None
    for mode, dc, parts in patterns:
        flat, cusp = float(parts[0]+parts[1]), float(parts[3])
        trial = max(1., min(1e22, float(dc)/max(flat/math.pi,1e-270),
                             (max(1e-200,float(dc))/max(.36*cusp,1e-240))**.8))
        powers = {1, 2, 4, 8} | {2**max(0, int(math.log2(trial))+j) for j in (-2,-1,0,1,2)}
        for k in sorted(powers):
            w0, wn, wp = factor(k, precision)
            paid = [dc/(k+1), parts[0]*w0, parts[1]*w0, parts[2]*wn, parts[3]*wp]
            total = sum(paid)
            if best is None or total.mid() < best[1].mid():
                best = (mode, total, k, Q(0), paid)
    return best

def select(t0, t1, r, c, left, right):
    mode, total, k, gap, vals = bound(t0,t1,r,c,left,right,ctx.prec)
    return 'finite-'+mode, total, k, gap, vals


@lru_cache(maxsize=24000)
def odd_rosser(t0,t1,sigma,left,right,precision):
    """S2 PRIME finite-slab version; no weight amplitude or tau included."""
    assert 0<t0<t1 and sigma>0 and t0*left>=7 and 1+max(t1,sigma)*left<=left
    assert right>=left
    L=arb(right)
    pi=arb.pi()
    eta=ball(Q(33,128))
    density=eta.min(ball(t1/t0).log()+ball(ledger._j_mertens(t0*left)))
    loglo=ball(t0*left)-arb(2).log()
    if loglo>23:
        density=density.min(1/(2*loglo)+arb('.42')/loglo**3)
    nbox=1+int((ball((t1-t0)*right)/arb(2).log()).upper().floor().unique_fmpz())
    def scaled(e):
        return ball(e*(right if e>0 else left)).exp()
    # #I <= Q*sum(1/q). The dyadic density bound alone needs summing
    # over dyadic q boxes for this tail; we instead use the whole interval.
    taildensity=(ball(t1/t0).log()+ball(ledger._j_mertens(t0*left))).min(ball(Q('1.26')/(t1*left)))
    small=128*taildensity*scaled(t1-HALF)*L/2
    best=None
    for qouter in (True,False):
        a,b=(density,eta) if qouter else (eta,density)
        geo=[]
        for p,q,e in ((1,1,0),*POWERS):
            pq,pd=(p,q) if qouter else (q,p)
            z=arb(2)**ball(-pq)
            term=(1-z**nbox)/(1-z)/(1-arb(2)**ball(-pd))
            geo.append(term*ball(main.S5_TAG)**ball(pd)*scaled(pq*t1+pd*sigma+e-HALF)*L/2)
        dc=geo[0]*a*b
        fixed=(geo[1]*2*(a*eta*b).sqrt(),geo[2]*2*b*a.sqrt(),
               geo[3]*2*(a*b*L/pi).sqrt(),
               geo[4]*2*b*(16*(2/pi).sqrt()*a).sqrt()*((1+2*ball(-Q(left)/2).exp())/2).root(4))
        flat, cusp = float(fixed[0]+fixed[1]*L.sqrt()), float(fixed[3])
        trial=max(1.,min(1e22,float(dc)/max(flat/math.pi,1e-270),
                          (max(1e-200,float(dc))/max(.36*cusp,1e-240))**.8))
        ks={1,2,4,8} | {2**max(0,int(math.log2(trial))+j) for j in (-2,-1,0,1,2)}
        for k in ks:
            w0,wn,wp=factor(k,precision)
            poisson=4+3/pi*(L+arb(34*k).log())
            paid=(dc/(k+1),fixed[0]*w0,fixed[1]*w0*poisson.sqrt(),fixed[2]*wn,fixed[3]*wp,small)
            value=sum(paid)
            if best is None or value.mid()<best[0].mid():
                best=value,k,Q(0),paid,('q-outer' if qouter else 'q-inner')
    return best
