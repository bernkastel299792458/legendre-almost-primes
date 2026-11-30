"""Independent exact rational audit of the first slab's Rosser main term."""
from fractions import Fraction as Q
from math import isqrt, prod
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'S8_close_seam'))
import smooth_general
from tag9 import ball, factor
from flint import ctx


def run():
    assert __debug__
    ctx.prec = 144
    lo,hi,tau,a,b = map(Q,('18.75','19','.535','.318','.322'))
    c = Q(1123,1000)
    assert ball(tau*a*lo).exp()>23 and ball(tau*b*hi).exp()<29
    ps = [p for p in range(3,29,2) if all(p%i for i in range(2,isqrt(p)+1))]
    assert ps[-1]==23
    vo, lower, upper = Q(1),[],[]
    for p in ps:
        lower.append(c/vo)
        assert ball(lower[-1])>ball(p).log()
        vo *= Q(p-1,p)
        upper.append(c/vo)
    T = Q(1,2)+Q(1,2)/lo
    coeffs = []
    main = Q(0)
    for mask in range(1<<len(ps)):
        seq = [i for i in reversed(range(len(ps))) if mask&(1<<i)]
        sign = (-1)**len(seq)
        # To credit a positive coefficient, require passage for every sample.
        # Charge a negative coefficient unless passage is proved impossible.
        tags = upper if sign>0 else lower
        L = lo if sign>0 else hi
        present = all(sum(tags[i] for i in seq[:j])+3*tags[seq[j]] < T*L
                      for j in range(1,len(seq),2))
        coeffs.append(sign*present)
        main += Q(sign*present,prod(ps[i] for i in seq))
    for mask in range(len(coeffs)):
        total = sum(v for sub,v in enumerate(coeffs) if sub&mask==sub)
        assert total <= (mask==0)
    # All eight odd primes are active throughout. Using the larger endpoint
    # s gives an upper bound for the certificate's finite-envelope credit.
    comparison = ball(vo)*factor(T*hi*vo/c)
    assert ball(main) > comparison
    print('All 256 prime masks verified for every tag and L in [18.75,19].')
    print('Exact uniform odd-density lower bound',main,'=',ball(main).str(22))
    print('S9 normalized envelope before odd-lattice factor, upper comparison',comparison.str(22))


if __name__=='__main__':
    run()
