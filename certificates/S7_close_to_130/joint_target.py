"""Compare S5 and signed-LCM charges with the quoted target130 inputs frozen."""
import json
import sys
from pathlib import Path
from fractions import Fraction as Q
from flint import ctx

import joint_signed

TASKS = Path(__file__).resolve().parent.parent
S5 = TASKS / 'S5_greaves_end_to_end'
sys.path.insert(0, str(S5))
import target130_s5 as target


if __name__ == '__main__':
    ctx.prec = 144
    data = json.loads((S5/'repair130.json').read_text(encoding='utf8'))
    H = Q(data['exponents'][-1])
    T = Q('0.52175')
    room, original = target.test(data, T, H)
    target.direct_square = joint_signed.direct_square
    room2, improved = target.test(data, T, H)
    assert room.overlaps(room2) and 0 < room and improved < original
    print('T, budget, old absolute, new absolute, old/new, new/budget:', T,
          *[x.str(18) for x in (room,original,improved,original/improved,improved/room)])
