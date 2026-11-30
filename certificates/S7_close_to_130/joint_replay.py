"""Recheck the S5 entry plan using the two explicit S7 Selberg bounds."""
import argparse
import json
import sys
from pathlib import Path

from flint import ctx
import joint_envelope
import joint_signed

S5=Path(__file__).resolve().parent.parent/'S5_greaves_end_to_end'
sys.path.insert(0,str(S5))
import replay_s5


def install():
    joint_envelope.install()
    joint_signed.install_lcm_dc()
    joint_signed.install_pair()
    replay_s5.direct_square=joint_signed.direct_square


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('edges',nargs='*',type=int,default=[468,469])
    args=parser.parse_args()
    ctx.prec=144
    install()
    data=json.loads((S5/'refinedC.json').read_text(encoding='utf8'))
    print('S5 original first family, changed only square absolute/weights/DC and pair absolute',flush=True)
    for l,r in zip(args.edges,args.edges[1:]):
        replay_s5.replay(data,l,r)
