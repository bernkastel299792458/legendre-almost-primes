"""Small exact cross-checks of S7's wheel-normalized Selberg quadratic."""
from fractions import Fraction as Q
from math import gcd,lcm
from extension_wheel import sieve,oscillation,diameter_table

def check_square(wheel,B):
    data={k:(phi,sig) for k,phi,prime,sig in sieve(B)
          if gcd(k,wheel)==1 and sig<B}
    signs={1:1}
    for k in sorted(data):
        if k>1:
            signs[k]=-signs[k//next(p for p in range(2,k+1) if k%p==0)]
    raw={k:Q(B-sig,phi) for k,(phi,sig) in data.items()}
    den=sum(raw.values())
    a={k:v/den for k,v in raw.items()}
    lam={d:d*sum(signs[k//d]*signs[k]*coef for k,coef in a.items() if k%d==0)
         for d in data}
    main=sum(v*w/lcm(d,e) for d,v in lam.items() for e,w in lam.items())
    absolute=sum(abs(v) for v in lam.values())
    assert lam[1]==1 and main==sum(data[k][0]*v*v for k,v in a.items())
    assert absolute==sum(data[k][1]*v for k,v in a.items())
    v,osc=oscillation(wheel)
    for upper in range(180,225):
        lower=Q(upper-60,2)
        total=sum(sum(coef for d,coef in lam.items() if n%d==0)**2
                  for n in range(int(lower)+1,upper+1) if gcd(n,wheel)==1)
        assert abs(total-(upper-lower)*v*main)<=osc*absolute**2
    return len(lam)

if __name__=='__main__':
    cells=[check_square(w,b) for w in (1,2,6,30,210) for b in (5,10,24)]
    print('exact squares and 45 intervals per square:',len(cells),'max support',max(cells))
    for wheel in (510510,9699690):
        ds,fees,d=diameter_table(wheel)
        assert ds[:7]==[0,0,2,6,8,12,16]
        print('wheel, exact density, minimal span of 6 and 601 survivors',wheel,d,ds[6],ds[601])
