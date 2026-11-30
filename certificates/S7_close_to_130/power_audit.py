"""Exact rational positive-power gaps of the unsmoothed S5 spacing template."""
import csv
import json
from fractions import Fraction as Q
from pathlib import Path

S5=Path(__file__).resolve().parents[1]/'S5_greaves_end_to_end'


def gap(long,short):
    t=long+short
    k=max(Q(0),(3*t-1-2*short)/5)
    return min(Q(1,2)-t+k,Q(1,2)-long-short/2,Q(1,2)-long/2-short,
               1-Q(3,2)*t,(1-long-3*short-k)/4)


def test(data,uniform=None):
    tau,a,b,*_=map(Q,data['exponents'])
    cells=[]
    for end,_,tv in data['rows']:
        u=Q(end)*tau
        level=Q(tv) if uniform is None else uniform
        r=(level-u)/2
        g=gap(u+r,r)
        l=gap(max(u,2*r),min(u,2*r))
        cells.append((g,l,max(g,l)))
    for i,title in enumerate(['g-e','q-lcm','better']):
        arr=sorted(row[i] for row in cells)
        print(title,'min median max',*[float(v) for v in (arr[0],arr[len(arr)//2],arr[-1])],
              'strictly positive rows',sum(v>0 for v in arr),'of',len(arr))

if __name__=='__main__':
    T=Q(2087,4000)
    print('uniform T',T,'G2 ceiling',float((1-T)/4),
          'best S5 spacing powers over freely chosen axes',float(Q(7,18)-Q(2,3)*T))
    test(json.loads((S5/'repair130.json').read_text()),T)
    print('varying levels: profile130')
    test(json.loads(Path(__file__).with_name('profile130.json').read_text()))
    with (S5/'q_ledger.csv').open() as f:
        rows=[row for row in csv.DictReader(f) if row['L']=='468']
    for method in ('Rosser','g-e','q-lcm','abs'):
        gs=[Q(row['min_gap']) for row in rows if row['method']==method]
        print('468 actual selected',method,'min/max gaps',float(min(gs)),float(max(gs)))
