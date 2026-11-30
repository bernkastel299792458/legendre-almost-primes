"""Recompute each actual boxed-row multiplier in the reviewed P2 hybrid ledger."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'P2_manuscript_v2'))
import certificate_v2 as p2
rows=p2.read_parameters('hybrid')
print('row pattern_upper_bound log_patterns rank_multiplier log_separated_total')
for i,row in enumerate([rows['lower'],*rows['blocks']]):
    if row['radius'] is not None or not row['mu']:
        continue
    sig,mu,z,cap,step=(row[k] for k in ('sigma','mu','zeta','cap','step'))
    total,count=p2.separated(sig,mu,z,cap,step,bool(i),1290)
    axis=min(mu,sig-mu+z)
    v,V=p2.rank_bound(min(z,axis),1290),p2.rank_bound(axis,1290)
    rank=2+4*V+2*v*V+8*v*V**2
    print(i,count,p2.arb(count).log().str(12),rank.str(12),total.log().str(12))
