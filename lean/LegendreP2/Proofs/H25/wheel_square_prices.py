"""Seek full dyadic price receipts for the original frozen square with one fixed support."""
import argparse
from fractions import Fraction as Q
from math import ceil, floor
from pathlib import Path

from cost_rows import read_rows, exp_bound
from wheel_square_merged import integer_square, merged, ceil_k
from wheel_square_supports import lean_literal, support_src
from wheel_square_buckets import write_checked, module

DEFAULTS = [(38,974,1600),(38,975,1600),(38,976,1600),(36,934,1400)]


def find(row,j,R):
    par,_,cells=read_rows()[row-1]
    l,h,t,a,_,delta,eps,_,_=par
    ell=l*t
    U=(2*(1+eps)/t-1)/3
    V=(1-U)/2
    z=floor(exp_bound(ell*a,16,False))
    G,M,caps,*_=merged(R)
    g=Q(floor(G*100000),100000)
    e=cells[j]
    amp=U-V-min(U-V,e.lo-V,9*(U-Q(1,3))*e.lo**2)
    costs=[]
    for p,exact in caps.items():
        if p<z: continue
        cap=exact*G/g
        if cap>=1: return
        k=p.bit_length()-1
        w=(Q(7,10)*k+Q(p,2**k)-1)/ell-V
        costs.append(w/(1-cap)**2)
    K=ceil_k(max([amp,*costs]))
    assert e.recipe and t*e.hi<=Q(1,2)
    if R>exp_bound(ell*e.lo,16,False) or R>exp_bound(ell*(1-e.hi)/2,16,False): return
    for depth in range(7):
        N=2**depth
        margins=[]
        for k in range(N):
            lo=l+(h-l)*k/N
            hi=l+(h-l)*(k+1)/N
            width=floor(2*(1-delta)*exp_bound((Q(1,2)-t*e.hi)*lo,16,False))
            if width<1: return
            margins.append(e.height-K*(1/g+(1-delta)*M**2/(4*delta*width**2))*t*hi)
        if min(margins)>=0:
            return (R,R,z,g,sum(integer_square(R)[2]),K,ell,V),M,depth,min(margins)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--cell',type=int,nargs=3,action='append',metavar=('ROW','J','R'))
    cli.add_argument('--emit-dir',type=Path)
    cli.add_argument('--support',action='store_true',help='also generate each distinct radius support at its smallest amplitude')
    args=cli.parse_args()
    rows={}
    for row,j,R in args.cell or DEFAULTS:
        data=find(row,j,R)
        if data is None:
            print('no verified fixed-price slabs',row,j,R)
            continue
        d,M,depth,margin=data
        print('row',row,'cell',j,'radius',R,'subdivisions',2**depth,'minimum exact margin',margin)
        rows.setdefault(row,[]).append((j,d,M,depth))
    if args.emit_dir is None: return
    args.emit_dir.mkdir(exist_ok=True,parents=True)
    for row,entries in rows.items():
        statements=[]
        for j,d,M,depth in entries:
            k=f'signedRow{row}Cell{j}'
            literal='⟨'+', '.join(map(lean_literal,d))+'⟩'
            statements.extend([f'def {k}Data : SquareData := {literal}',
                f'theorem {k}PriceTest : squarePhaseSlabAt {k}Data {M} {depth} {row-1} {j} = true := by\n'
                f'  decide +kernel',f"""theorem {k}_of_support (valid : {k}Data.check = true) {{T : ℕ}} {{a : Array ℤ}}
    (weights : integerWeightCheck {d[0]} {d[1]} T a = true) (phase : LcmPrice {d[0]} {d[1]} T {M} a) :
    ∃ c, (packedRow {row-1}).codes[{j}]? = some c ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow {row-1}).band.Contains (logX n) →
      singletonPaid (frozenRow {row-1}).band n (rowStep {row-1} c) :=
  squarePhaseSlabAt_paid squareAPI {k}Data valid T {M} a weights phase {depth} {row-1} {j} {k}PriceTest"""])
        statements.insert(0,'open LegendreP2.Skeleton LegendreP2.Proofs.G25')
        write_checked(args.emit_dir/(f'WheelSquareSignedRow{row}.lean'), module(
            ['WheelSquarePhaseSlabs','WheelSquareAPI'], f'Original row {row} prices under the indicated finite support certificates.',
            statements).replace('wheel_square_buckets.py','wheel_square_prices.py'))
        if args.support:
            bands={}
            for j,d,M,depth in entries:
                key=d[:5]+d[6:]
                if key not in bands or d[5]<bands[key][5]: bands[key]=d
            for ix,d in enumerate(bands.values()):
                tag=f'Signed{row}{chr(65+ix)}'
                write_checked(args.emit_dir/(f'WheelSquare{tag}.lean'),support_src(tag,d))


if __name__=='__main__':
    main()