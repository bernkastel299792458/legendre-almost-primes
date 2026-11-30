"""Compare frozen parameter proposals under rigorous bounds on eleven unit slabs."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout
from pathlib import Path
from fractions import Fraction as Q
import csv
import io
import json
import subprocess
import sys
from flint import ctx, arb
import level_profile as search
import design_replay as replay

HERE = Path(__file__).resolve().parent


def run_level(group):
    ctx.prec=144
    replay.install_pair()
    rows=[]
    for params in group:
        L=int(params['L'])
        tau,a,b=(float(params[k]) for k in ('tau','a','b'))
        # The csv search selected b inside candidates() with exact comparisons
        # on the model grid. Reconstruct the row types and positions.
        choice=search.candidates(L,tau,b,[a],160,True)[0]
        proposals=[(k,round(float(t),3)) for k,t in choice[3]]
        true_edges=replay.mesh(Q(params['b']),replay.weight_params(Q(params['tau']))[0],160)
        # S5 adds a strict multiplicity margin to U. When the model's U
        # lies on the mesh, a tiny final rational cell needs its own bound.
        if len(true_edges)==len(proposals)+2:
            assert abs(float(true_edges[-2])-choice[-1][-1]) < 1e-13
            proposals.append(('wheel',0))
        design={'tau':tau,'a':a,'b':b,'rows':proposals}
        with redirect_stdout(io.StringIO()):
            room,fee,net=replay.evaluate(design,L,L+1,False,return_parts=True)
        rows.append([L,tau,a,b,room.str(22),fee.str(22),net.str(22)])
    return rows


def main():
    ctx.prec=144
    with (HERE/'mixed_profile.csv').open() as f:
        inp=list(csv.DictReader(f))
    lengths=sorted(set(int(r['L']) for r in inp))
    if len(sys.argv) == 2:
        group=[r for r in inp if int(r['L'])==int(sys.argv[1])]
        print(json.dumps(run_level(group)))
        return
    def isolated(L):
        data=subprocess.check_output([sys.executable,'-B','-X','utf8',__file__,str(L)],encoding='utf8')
        return json.loads(data.splitlines()[-1])
    with ThreadPoolExecutor(max_workers=4) as pool, (HERE/'sampled_levels.csv').open(
            'w',newline='',encoding='utf8') as out:
        writer=csv.writer(out)
        writer.writerow(['L','tau','a','b','room','fee','net','best_in_group'])
        for rows in pool.map(isolated,lengths):
            scores=[arb(r[6]) for r in rows]
            best=max(range(len(rows)),key=lambda i:scores[i].mid())
            assert all(i==best or scores[best]>x for i,x in enumerate(scores))
            for i,row in enumerate(rows):
                writer.writerow(row+[int(i==best)])
            out.flush()
            print('best',*rows[best],flush=True)


if __name__=='__main__':
    main()
