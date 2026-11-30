"""Freeze the S7 row choices so S8 can evaluate modified positive and negative weights."""
import sys,json,inspect,argparse
from pathlib import Path
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent
S7=HERE.parent/'S7_close_to_130'
S5=HERE.parent/'S5_greaves_end_to_end'
sys.path[:0]=[str(S7),str(S5)]
import extension_certificate as ext
source=inspect.getsource(ext.evaluate)
source=source.replace("choices.append((score(sub,col,ell)+extra,tag,col,extra))","choices.append((score(sub,col,ell)+extra,[tag,str(T),kind],col,extra))")
source=source.replace("add('free-Rosser',[h*j+m+e for h in amps],delta)","add('free-Rosser',[h*j+m+e for h in amps],delta)\n                    choices[-1][1][1:]=[str(actual),str(cap)]")
source=source.replace("if tag=='wheel'","if tag[0]=='wheel'").replace("picks[tag]+=1","picks[tag[0]]+=1")
exec(source,ext.__dict__)
parser=argparse.ArgumentParser()
parser.add_argument('L',type=int)
parser.add_argument('--max',type=int,default=None)
parser.add_argument('--a',default='70')
parser.add_argument('--b',default='185')
args=parser.parse_args()
L=args.L
data=ext.load_plan(f'design_520_0_{args.a}_{args.b}')
v,info=ext.evaluate(f'design_520_0_{args.a}_{args.b}',L,args.max or L+1,finite_B=True,capture=True,tune=True,merge=True)
out={'exponents':data['exponents'],'grids':data['grids'],'rows':[[a,b,tag] for a,b,tag,*rest in info]}
(HERE/f'tune_s8_witness_{L}.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
