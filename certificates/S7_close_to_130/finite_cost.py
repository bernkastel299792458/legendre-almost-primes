"""X2 ladder forecasting with exact cell counts; elapsed machine-years are extrapolations."""
from pathlib import Path
from fractions import Fraction
import csv
import json
import sys

from flint import arb, ctx

HERE = Path(__file__).resolve().parent
X2 = HERE.parent/'X2_compute_frontier'
sys.path.insert(0, str(X2))
from ladders import parameters, ceildiv


def forecast(n_end):
    rates = {r['N']:r['rate'] for r in json.loads((X2/'timing.json').read_text())
             ['rows'] if r['kind']=='ladder'}
    u = n_end
    cells = 0
    seconds = 0
    max_h = 0
    while u>10**23:
        l = max(10**23+1, ceildiv(2*u,3))
        param = parameters(l,u,142*10**18)
        k = next((n for n in sorted(rates) if n>=u),max(rates))
        cells += param['cells']
        seconds += param['cells']/rates[k]
        max_h = max(max_h,param['H'])
        u = l-1
    return cells,seconds/(86400*365.25),max_h


if __name__=='__main__':
    ctx.prec = 1024
    # Cross-check the exact integer grid against every r=3/2 row from X2.
    for row in json.loads((X2/'forecast.json').read_text()):
        if Fraction(row['ratio'])==Fraction(3,2):
            cells,yrs,_=forecast(row['N'])
            assert cells==row['cells'] and abs(yrs*365.25-row['days'])<1e-8
    print('X2 reference grids match; time unit = one 32-worker machine-year of 365.25 days')
    rows=[]
    for l in sorted(set([130,140,150,180,200,260,339,350,450,468]+[int(a) for a in sys.argv[1:]])):
        N=int((arb(l)/2).exp().ceil().unique_fmpz())-1
        cells,years,max_h=forecast(N)
        print(f'L={l} n={N:.7g} log10(n)={l/(2*2.302585092994046):.5f} '
              f'cells={cells:.7g} years={years:.7g} Hbits={max_h.bit_length()}')
        rows.append((l,N,cells,years,max_h.bit_length()))
    with (HERE/'finite_cost.csv').open('w',newline='',encoding='utf8') as f:
        w=csv.writer(f)
        w.writerow(('L0','largest_n_before_sieve','exact_grid_cells','extrapolated_machine_years','max_H_bits'))
        w.writerows(rows)
    # These two bracketing trials require no monotonicity extrapolation.
    for n in [9*10**27,95*10**26,9547*10**24,9548*10**24,10**28]:
        cells,y,_=forecast(n)
        print('n',n,'L',float(2*arb(n).log()),'cells',cells,'years',y)
