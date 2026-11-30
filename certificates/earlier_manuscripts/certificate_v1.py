"""P1 certificate. Run with Python, python-flint and numpy. No data files are read."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import isqrt, comb
import math
import numpy as np
from flint import arb, acb, ctx

ctx.prec = 200
if not __debug__:
    raise RuntimeError("Run the verifier with assertions enabled.")
BASE = 20000
START = 60000
END = 3000000
ALPHA, BETA, ZETA = F(3,25), F(12,25), F(1,125)
LOW = F(-3,2000)
L0 = arb(BASE)
HALF = arb(1)/2
# (last block, level sigma, integer 5*mu/sigma)
RUNS = [
    (14,'1053/2500',0),(20,'301/750',0),(23,'2861/7500',0),(27,'226/625',0),
    (29,'226/625',3),(32,'2563/7500',2),(33,'2563/7500',3),(36,'1207/3750',2),
    (37,'1207/3750',3),(40,'151/500',2),(41,'151/500',3),(43,'529/1875',2),
    (46,'529/1875',3),(50,'1967/7500',2),(52,'1967/7500',3),(56,'303/1250',2),
    (58,'1669/7500',2),(59,'76/375',0),(60,'76/375',1),(62,'76/375',4),
    (66,'457/2500',0),(71,'611/3750',0),(73,'1073/7500',0),(74,'77/625',0),
    (75,'31/300',0),(77,'313/3750',0),(78,'159/2500',0),(79,'82/1875',0),
    (80,'169/5000',0),
]

def ball(x):
    if isinstance(x, F):
        return arb(x.numerator)/x.denominator
    return arb(x)

def parameters():
    cuts = []
    for j in range(81):
        value = 12*10**12 * arb(4)**(arb(j)/80)
        nearest = (value+HALF).floor().unique_fmpz()
        assert nearest is not None
        cuts.append(F(int(nearest),10**14))
    assert cuts[0] == ALPHA and cuts[-1] == BETA and all(a<b for a,b in zip(cuts,cuts[1:]))
    yield None, F(111,200), F(333,2000)
    start = 0
    for end, level, fifths in RUNS:
        sigma = F(level)
        for j in range(start,end):
            yield (cuts[j],cuts[j+1]), sigma, sigma*fifths/5
        start = end
    assert start == 80

PI = arb.pi()
GAM = arb.const_euler()
EG = GAM.exp()
LOG2 = arb(2).log()
KER = arb("1.344")          # Section 6: 2/sqrt(pi) < C and 4/sqrt(pi) < r_v*C
EPS = arb("2.8e-4")
C1 = arb(109)
C2 = arb(110)

def I_(t):
    t = acb(t)
    return ((t - 2).log() * (t - 1).log() + (2 - t).polylog(2) + PI * PI / 12)


def F_up(s):
    s = arb(s)
    if s <= 3:
        return 2 * EG / s
    assert s <= 5
    return 2 * EG / s * (1 + I_(s).real)

def hB(s):
    s = arb(s)
    if s <= 2:
        return arb(-2).exp()
    if s <= 3:
        return (-s).exp()
    return 3 / s * (-s).exp()

def lower_sieve(s):
    # I(t)=int_2^{t-1} log(v-1)/v dv increases for t>=3.
    # Use simple left rectangle bounds wrt dt/t. No complex quadrature.
    assert 4 < s < 6
    nodes = [3+(s-4)*i/256 for i in range(257)]
    extra = sum(I_(t).real*(u/t).log() for t,u in zip(nodes,nodes[1:]))
    return 2*EG/s*((s-1).log()+extra)

def pattern_count():
    bounds = [1] + [0]*5799
    for w in range(81,1201):
        for j in range(w,5800):
            bounds[j] += bounds[j-w]
    return sum(bounds)

Q = 1 << 45
W_DEN = 1 << 20
LAST = 18
MAX_I64 = int(np.iinfo(np.int64).max)
V_FACTOR = F(25007, 25000)  # 1 + 0.00028


def weight_units(b):
    # JSTW Lemma 3.8, log(1+1/b) <= 1/b, log(box lower end) >= 2 b.
    return math.ceil(W_DEN * F(8 * b * b + 5, 8 * b**3))


def shell_units(sigma, upper):
    cut = math.ceil(10000 * sigma)
    states = np.zeros((LAST + 1, cut), dtype=np.int64)
    states[0, 0] = Q
    accumulated = 0
    for b in range(1199, 79, -1):
        wb = weight_units(b)
        at_box = 0
        for k in range(LAST):
            constrained = ((k + 1) % 2 == 1) == upper
            # S+3b < 10000 sigma at a constrained index.
            limit = cut - (3 if constrained else 1) * b
            first = k * b
            if limit <= first:
                continue
            # k ascending includes arbitrary multiplicity in the current bin.
            source = states[k, first:limit]
            largest = int(source.max())
            if largest == 0:
                continue
            assert largest * wb + W_DEN - 1 <= MAX_I64
            delta = (source * wb + (W_DEN - 1)) // W_DEN
            if constrained:
                start = max(0, cut - k - 3 * (b + 1) - first)
                shell_part = delta[start:]
                assert len(shell_part) * int(delta.max()) <= MAX_I64
                at_box += int(shell_part.sum())
            target = states[k + 1, first + b:limit + b]
            assert int(target.max()) + int(delta.max()) <= MAX_I64
            target += delta
        accumulated += math.ceil(at_box * V_FACTOR * 1200 / b)
    # Distinct primes in decreasing order provide 1/r! for the true tail.
    assert sum(weight_units(b) for b in range(80, 1200)) <= 3 * W_DEN
    tail = (15 * V_FACTOR * F(3**(LAST + 1), math.factorial(LAST + 1))
            / (1 - F(3, LAST + 2)))
    return accumulated, math.ceil(Q * tail)

GRID = 2048
SCALE = 2**180
NUM, DEN = 100027, 100000
DEPTH = 64


def ceiling(a, b):
    return (a+b-1)//b


def boundary_one():
    vals = [0]*(3*GRID+1)
    for j in range(GRID, 3*GRID):
        vals[j] = ceiling(SCALE*(3*NUM*GRID-DEN*j), DEN*j)
    return vals


def next_boundary(prev, n):
    # At j/GRID the integrand starts at (j-GRID)/GRID.
    # prev[-1]=0 permits including the support endpoint in the upper sum.
    assert prev[-1] == 0
    vals = [0]*((n+2)*GRID+1)
    running = 0
    first = (2 if n%2 == 0 else 3)*GRID
    for j in range(len(vals)-1, first-1, -1):
        now = prev[j-GRID]
        running += now
        vals[j] = ceiling((NUM-DEN)*now*j + NUM*running, DEN*j)
    if n%2:
        base = vals[3*GRID]
        for j in range(GRID, 3*GRID):
            vals[j] = ceiling(3*GRID*NUM*base, DEN*j)
    return vals

def check_envelope():
    positions = {(qr is None,sig/min(ALPHA,sig)) for qr,sig,_ in parameters()}
    e = arb(1).exp()
    K = arb(NUM)/DEN
    direct = (K-1)*4*e/3 + K*(1-1/(18*e))
    clipped = 3*K*(K-1) + K*K*(1-1/(9*e))
    assert e/3 < 1-1/(18*e) and direct < arb('.99') and clipped < arb('.99')
    sums = dict.fromkeys(positions,0)
    layer = boundary_one()
    for n in range(1,DEPTH+1):
        if n>1:
            layer = next_boundary(layer,n)
        for low,s in sums:
            j = math.floor(s*GRID)
            if low == (n%2==0) and j < len(layer):
                sums[low,s] += layer[j]
    norm = arb(0)
    for i in range(2,DEPTH+2):
        norm = norm.max(arb(layer[i*GRID])/(SCALE*hB(arb(i+1))))
    slack = arb(1)
    for (low,s),amount in sums.items():
        s = ball(s)
        bound = arb(amount)/SCALE + 99*norm*hB(s)
        penalty = EPS*(C2 if low else C1)*arb(2).exp()*hB(s)
        diff = 1-bound-lower_sieve(s)+penalty if low else F_up(s)+penalty-1-bound
        slack = slack.min(diff)
    assert len(positions)==18 and slack>arb('.00138315')
    print('envelope slack',slack)

def odd_primes(limit):
    composite = bytearray(limit)
    for prime in range(3, isqrt(limit - 1) + 1, 2):
        if not composite[prime]:
            for multiple in range(prime * prime, limit, 2 * prime):
                composite[multiple] = 1
    return [n for n in range(3, limit, 2) if not composite[n]]

def check_record():
    primes = odd_primes(463182)
    assert len(primes)==38684 and primes[-1]==463181
    running, peak = arb(1), arb(0)
    for p in primes[:-1]:
        value = running * arb(p).log()
        if value > peak:
            peak, maximizer = value, p
        else:
            assert value < peak
        running *= arb(p-1)/p
    gap = running*arb(primes[-1]).log()-peak
    assert maximizer==302831 and arb('9.89544699e-7')<gap<arb('9.89544701e-7')
    print('tag record gap',gap)

LIMIT, ORDER = 350000, 20
def choose_primes():
    # P_j = product_{k<=j} r_k/(r_k-1), M_j=max_{i<=j} log(r_i)/P_{i-1}.
    # An accepted candidate must satisfy P_j M_j / log(r_j) < K.
    product, max_start, worst = arb(1), arb(0), arb(0)
    bound = arb(100027) / 100000
    exceptions = []
    for p in odd_primes(LIMIT):
        lp = arb(p).log()
        candidate = product * p / (p - 1)
        new_max = max_start.max(lp / product)
        ratio = new_max * candidate / lp
        if ratio < bound:
            max_start, product = new_max, candidate
            worst = worst.max(ratio)
        else:
            assert ratio > bound
            exceptions.append(p)
    assert worst < bound
    print("maximum retained worst-case ratio:", worst.str(22))
    return exceptions


def moments(values):
    # Newton identities, independent of coefficient multiplication by reverse degree.
    powers = [arb(0) for _ in range(ORDER + 1)]
    for value in values:
        current = value
        for k in range(1, ORDER + 1):
            powers[k] += current
            current *= value
    symmetric = [arb(1)]
    for index in range(1, ORDER + 1):
        e = sum((-1)**(k-1) * symmetric[index-k] * powers[k]
                for k in range(1, index + 1)) / index
        assert e > 0
        symmetric.append(e)
    return symmetric

def W_terms(th, kap):
    kap = arb(kap)
    if th == 0:
        return [((1 + LOG2) / PI + 1, arb(0), 0), (kap / PI, arb(0), 1)]
    if th == 0.25:
        return [((4 / PI + 1) * arb(2) ** arb("0.25"), kap / 4, 0)]
    if th == -0.25:
        return [(5 / PI + arb(4) / 3, arb(0), 0)]
    if th == -0.5:
        return [(3 / PI + 1, arb(0), 0)]


def box_terms(ru, rv, kap, L0, form):
    ru, rv, kapa = arb(ru), arb(rv), arb(kap)
    out = [(ru * rv / 2, 1, 1, -kapa, 0)]
    for (c, e, k) in W_terms(0, kap):
        out.append((c * ru * rv.sqrt(), 1, arb("0.5"), e, k))
    g1 = 3 / PI * (1 + kapa) + (3 / PI * arb("4.2") + 4) / L0   # log(64 x^{1+kappa}+2) <= (1+kappa)L + 4.2 (U0,V0 >= 1/2)
    for (c, e, k) in W_terms(0, kap):
        out.append((c * (ru * g1).sqrt() * rv, arb("0.5"), 1, e, k + 0.5))
    if form == 'a':
        for (c, e, k) in W_terms(-0.5, kap):
            out.append((c * (2 / PI).sqrt() * (ru * rv) ** arb("1.5"), arb("1.5"), arb("1.5"), e - arb("0.5"), k + 0.5))
    else:
        for (c, e, k) in W_terms(-0.25, kap):
            out.append((c * (2 * KER * arb(2).sqrt()).sqrt() * (ru * rv) ** arb("1.25"),
                        arb("1.25"), arb("1.25"), e - arb("0.25"), k))
    for (c, e, k) in W_terms(0.25, kap):
        out.append((c * (2 * arb(2).sqrt() * KER * 4 / 15).sqrt() * ru ** arb("1.25") * rv ** arb("1.75")
                    * arb("1.000001"), arb("0.25"), arb("0.75"), e + arb("0.25"), k))
    # At kappa=0 one linear term is exactly zero; never drop an ambiguous ball.
    assert all(c == 0 or c > 0 for c, pu, pv, e, k in out)
    return [(2 * c, pu, pv, e, k) for (c, pu, pv, e, k) in out if c > 0]


OPT_TRI = {'v=m': ((1, 0, 1), (0, 1, 0), 4, 2), 'v=n': ((1, 1, 0), (0, 0, 1), 4, 2),
           'v=qm': ((0, 0, 1), (1, 1, 0), 2, 4), 'v=qn': ((0, 1, 0), (1, 0, 1), 2, 4)}
OPT_BI = {'v=m': ((0, 0, 1), (0, 1, 0), 2, 2), 'v=n': ((0, 1, 0), (0, 0, 1), 2, 2)}


def monos(tri, name, kap, form, L0):
    if name == 'triv':
        return [(arb(8), 1, 1, 1, arb(0), 0)] if tri else [(arb(4), 0, 1, 1, arb(0), 0)]
    (uq, um, un), (vq, vm, vn), ru, rv = (OPT_TRI if tri else OPT_BI)[name]
    return [(c, pu * uq + pv * vq, pu * um + pv * vm, pu * un + pv * vn, e, k)
            for (c, pu, pv, e, k) in box_terms(ru, rv, kap, L0, form)]


def geo(p, lo_, hi_, L0):
    """Bound for a ratio-2 progression, including a closed last cell; returns (C, e, k),
    choosing (at L0) the smaller of the geometric form and the count*max form."""
    p = arb(p)
    cnt = [((arb(hi_) - arb(lo_)) / LOG2, 1), (arb(1), 0)]
    if p > 0:
        e = p * arb(hi_)
        g = [(1 / (1 - arb(2) ** (-p)), e, 0)]
    elif p < 0:
        e = p * arb(lo_)
        g = [(1 / (1 - arb(2) ** p), e, 0)]
    else:
        return [(c, arb(0), k) for (c, k) in cnt]
    c_ = [(c, e, k) for (c, k) in cnt]
    val = lambda T: sum((C * arb(L0) ** k for (C, ee, k) in T), arb(0))
    return g if val(g).mid() < val(c_).mid() else c_      # both forms are valid upper bounds

def exact_grid(lo,hi):
    count = max(1,math.ceil(200*(hi-lo)))
    ends = [ball(lo+(hi-lo)*i/count) for i in range(count+1)]
    return list(zip(ends,ends[1:]))

@lru_cache(None)
def options(tri):
    names = OPT_TRI if tri else OPT_BI
    choices = [('triv',None,None)]
    for name in names:
        for i in range(16):
            for form in ('a','b'):
                choices.append((name,format(i*8,'03d'),form))
    result = []
    for name,digits,form in choices:
        kap = '0.'+digits if digits is not None else None
        terms = monos(tri,name,kap,form,L0)
        result.append((terms, [tuple(map(float,row)) for row in terms]))
    return result

def propose(cells,opts,tri):
    # Choose a legal witness. Floating values never enter the certificate.
    dims = [0,1,2] if tri else [1,2]
    ends = {i:np.array([[float(c[i][0]),float(c[i][1])] for c in cells]).T for i in dims}
    best = np.full(len(cells),np.inf)
    witness = np.zeros(len(cells),dtype=int)
    for index,(_,terms) in enumerate(opts):
        costs = []
        for c,pq,pm,pn,e,k in terms:
            v = math.log(c)+e*BASE+k*math.log(BASE)
            for i in dims:
                p = (pq,pm,pn)[i]
                a,b = ends[i]
                count = np.log1p((b-a)*BASE/math.log(2))
                if p:
                    factor = -math.log1p(-2**(-abs(p)))
                    v = v + p*(b if p>0 else a)*BASE+np.minimum(count,factor)
                else:
                    v = v+count
            costs.append(v)
        total = np.logaddexp.reduce(np.array(costs),axis=0)
        use = total<best
        witness[use] = index
        best = np.minimum(best,total)
    return witness

def local_costs():
    excluded = choose_primes()
    assert len(excluded)==808 and max(excluded)==96017
    delta = moments([1/arb(p) for p in excluded])[ORDER]
    density, full = arb(1), arb(0)
    for p in excluded:
        density *= arb(p-1)/p
        full += (1+arb(p).sqrt()).log()
    factors = {i:sum(moments([arb(p)**(arb(i)/4) for p in excluded]))
               for i in (0,1,2,-1)}
    return delta,density,full,factors

def expanded(terms,cell,tri):
    for coeff,pq,pm,pn,exponent,degree in terms:
        powers = pm+pn
        if powers == 3:
            category = 2
        elif powers == arb('2.5'):
            category = 1
        elif powers == 1:
            category = -1
        else:
            assert powers in (arb('1.5'),2)
            category = 0
        pieces = [(coeff,exponent,degree)]
        dims = zip((pq,pm,pn),cell) if tri else zip((pm,pn),cell[1:])
        for p,(a,b) in dims:
            factors = geo(p,a,b,L0)
            pieces = [(c*u,e+v,k+j) for c,e,k in pieces for u,v,j in factors]
        for c,e,k in pieces:
            yield c,e,k,category

def main():
    # The following identities bind the specialized shell and geometry budgets
    # to the parameter table. Changing a scale requires checking these inputs.
    assert BASE >= 20000 and BASE <= START <= END
    assert 10000*ALPHA == 1200 and 10000*ZETA == 80
    assert F(1,3) < BETA < F(1,2) and ALPHA < BETA
    assert (ball(ZETA)*L0).exp() > 463181
    assert (ball(LOW)*L0).exp() < HALF
    assert (1+2*(-L0/2).exp())**(arb(1)/4) < arb('1.000001')
    check_record()
    check_envelope()
    delta,density,full,factors = local_costs()
    pat = pattern_count()
    alpha,beta,zeta = map(ball,(ALPHA,BETA,ZETA))
    lam = 3-1/beta
    nc = 2/EG*(1-1/(2*(alpha*L0)**2))/alpha
    eFactor = 1+3*(-zeta*L0/2).exp()
    shell = {}
    lower,upper,rem,finite = [arb(0) for _ in range(4)]
    ncell = nterm = boxed = 0
    for qr,sig,mu in parameters():
        tri = qr is not None
        aj = min(ALPHA,sig)
        s = ball(sig/aj)
        assert aj*BASE >= 676 and sig < F(58,100)
        assert (not tri and sig>=2*ALPHA) or (tri and qr[1]+sig<F(575,1000))
        assert 0 <= mu <= sig and (not tri or qr[0]>=ALPHA)
        nu = sig-mu+(ZETA if mu else 0)
        cost,rank,eta = arb(1),0,arb(0)
        if mu:
            assert aj==ALPHA
            if (tri,sig) not in shell:
                shell[tri,sig] = sum(shell_units(sig,tri))
            eta = arb(shell[tri,sig])/Q
            rank = 4
            shortlog = (ball(mu)*L0).min(ball(nu)*L0+LOG2)
            cost = 8*pat*eFactor*(arb('1.5')+(LOG2+shortlog)/2)**4
            boxed += int(tri)
        if tri:
            a,b = map(ball,qr)
            weight = (b/a).log()-(b-a)/beta+5/(a*L0)**3*(1-a/beta)+arb('1e-100')
            rho = alpha/ball(aj)*(1+1/(2*(ball(aj)*L0)**2))/(1-1/(2*(alpha*L0)**2))
            upper += weight*rho*(F_up(s)+EPS*C1*arb(2).exp()*hB(s)+eta)
        else:
            lower = lam*(lower_sieve(s)-EPS*C2*arb(2).exp()*hB(s)-eta)
            cost *= lam
        cells = list(product(exact_grid(*qr) if tri else [(None,None)],
                             exact_grid(LOW,mu),exact_grid(LOW,nu)))
        opts = options(tri)
        choices = propose(cells,opts,tri)
        ncell += len(cells)
        for cell,index in zip(cells,choices):
            for c,e,k,i in expanded(opts[index][0],cell,tri):
                gap, power = HALF-e, k+1+rank
                assert c>0 and power>=1 and 861*gap>power
                value = c*cost*L0**(k+1)*(-gap*L0).exp()/nc
                rem += value
                finite += value*factors[i]*(arb(START)/L0)**power*(-gap*(START-L0)).exp()
                nterm += 1
    assert 2*(beta+1/L0)*(-L0/2).exp()<arb('1e-100')
    assert 2*beta*((beta-HALF)*L0).exp()<1
    small = arb(0)
    for c,e in [(4*lam,HALF-alpha),(2*lam,beta),(2,HALF-beta),(1,0)]:
        assert (HALF-e)*L0 >= 1
        small += c*L0*((e-HALF)*L0).exp()/nc
    margin = lower-upper-rem-small
    extra_up = delta/density
    extra_low = lam*(2*END*delta+comb(808,20)*START*(-arb(START)/2).exp())/nc
    extra = extra_up + extra_low
    drop = (END-L0)/861-(END/L0).log()
    tail = rem*(full-drop).exp()
    assert upper<1 and lower>0 and len(shell)==10 and boxed==34
    assert ncell==40631 and nterm==216455
    assert delta<arb('1.678444e-16') and density>arb('.13146648')
    assert extra_up<arb('1.277e-15') and extra_low<arb('9.866e-11')
    assert full<arb('3189.803') and drop>arb('3456.081')
    assert lower>arb('.9108682202681082') and upper<arb('.9039241508023624')
    assert rem<arb('.000003120856354') and small<arb('7.505e-171')
    assert margin>arb('.00694094') and finite<arb('2.056e-12') and tail<arb('7.092e-122')
    assert lower-upper-finite-extra-small>arb('.00694406')
    assert lower-upper-tail-small>arb('.00694406') and drop>full
    print('patterns, cells, terms',pat,ncell,nterm)
    print('shell units',sorted(shell.items()))
    print('lower, upper, remainder, squares/end',lower,upper,rem,small)
    print('hybrid',margin)
    print('deterministic extra upper/lower, finite/tail remainder',extra_up,extra_low,finite,tail)
    print('finite deterministic',lower-upper-finite-extra-small)
    print('infinite deterministic',lower-upper-tail-small)

if __name__ == '__main__':
    main()
