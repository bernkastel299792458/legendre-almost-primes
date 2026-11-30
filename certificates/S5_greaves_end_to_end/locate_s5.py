"""Locate the adjacent change of sign for a frozen sieve design."""
import argparse,json
from pathlib import Path
from replay_s5 import ctx,replay
p=argparse.ArgumentParser()
p.add_argument('records',nargs='+')
p.add_argument('--lo',type=int,default=450)
p.add_argument('--hi',type=int,default=520)
arg=p.parse_args();ctx.prec=144
for name in arg.records:
    data=json.loads(Path(name).read_text(encoding='utf8'))
    a,b=arg.lo,arg.hi
    while b-a>1:
        m=(a+b)//2
        try: s=replay(data,m,m+1,verbose=False)
        except AssertionError: a=m;continue
        print(name,m,s.str(12),flush=True)
        if s>0:b=m
        else:a=m
    print('adjacent',name,a,b,flush=True)
