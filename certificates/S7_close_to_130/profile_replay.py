"""Verify the low-L tuple selected by the floating search on the whole [130,131]."""
import json
from pathlib import Path
from finite_130 import Q, verify

if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('profile130.json').read_text(encoding='utf8'))
    levels = [row[2] for row in data['rows']]
    print('optimized exponents',data['exponents'],'range of T',min(map(Q,levels)),max(map(Q,levels)))
    room, fee = verify(True,data,levels)
    assert room > 0 and fee > room
    print('extra exponent at L=130',((fee/room).log()/130).str(17))
