"""L=130 sensitivity: actual lower/pair charges with a hypothetical joint charge."""
import json
from main_s5 import *
from pair_s5 import pair_cell
from positive_bplus import positive_select
from positive_buchstab import base_buchstab
from engine_s5 import direct_square
from ledger_s5 import joint_bilinear

def test(data,T,H,display=False):
    tau,a,b,Tbase,Tpos,_=map(Q,data['exponents'])
    L,stop=130,131
    ell=tau*L
    U,V,W=weight_params(tau)
    pg,fg,mg,mp,bg=data['grids']
    pos=positive_select(tau,L,a,b,mg,Tbase,Tpos,mp,witness=data['marked'])
    root,xr,c=base_buchstab(tau,L,b,Tbase,Q('.15'),bg,witness=data['root'])
    def weight(u): return s5_weight(u,U,V)
    granted=root+pos['positive']-pos['square']-pos['rem_base']-xr-pos['rem_positive']
    edges=[b]
    hi_cols=[[] for _ in range(4)]
    grouped={}
    b_valid=b_better=0
    for t1,kind,real_T in data['rows']:
        t,t1=edges[-1],Q(t1)
        take=Q(real_T) if T is None else T
        r=(take/tau-t1)/2
        cap=min(t,r,(1-t1)/2)
        assert 0<cap<=r<=2*cap and 2*cap+t1<=1 and take>tau*t1
        g,d=gram(r,cap,ell)
        main=1/(g+d/ball(tau*stop))
        m,e=pair_cell(t,t1,r,cap,ell,tau,H,a,pg,g,d,weight,W,stop)
        # Direct |E| bound, also valid at supercritical T on finite [130,131].
        # At positive gap choose the left endpoint, at negative gap use L*=131.
        gap=Q(1,2)-take
        direct=direct_square(r,ell,g,d,max(gap,0),L)
        if gap<0:
            direct*=(-ball(gap*stop)).exp()
        sub=mesh(t,t1,fg)
        amp=[ball(W-weight(u)) for u in sub[:-1]]
        entries=([w*main for w in amp],[m]*len(amp),[e]*len(amp),
                 [w*direct*(-ball((t1-hi)*ell)).exp() for hi,w in zip(sub[1:],amp)])
        for c0,col in zip(hi_cols,entries): c0.extend(col)
        edges.extend(sub[1:])
        # Conservative upper local fee; only diagnostics, never add to the certified total.
        u=t*tau
        gkey=sum(u>=x for x in map(Q,('.16','.25','.35','.42')))
        piece=[prime_integral(sub,col,ell,True)[0] for col in entries]
        if display:
            bcost=ball(tau*(W-weight(t)))*joint_bilinear(t*tau,t1*tau,r*tau,cap*tau,L)
            if bcost.is_finite():
                b_valid+=1
                b_better+=int(bcost<piece[-1])
        if gkey not in grouped: grouped[gkey]=[arb(0)]*4
        grouped[gkey]=[a0+b0 for a0,b0 in zip(grouped[gkey],piece)]
    joint,pair,pairfee,allabs=(prime_integral(edges,col,ell,True)[0] for col in hi_cols)
    room=granted-joint-pair-pairfee
    print('T',T,'H',H,'base+positive after square and both actual lower charges',granted.str(12),
          'joint main',joint.str(12),'pair main',pair.str(12),'pair fee',pairfee.str(12),
          'actual budget for joint remainder',room.str(15),'direct upper',allabs.str(12),
          'net after direct upper',(room-allabs).str(12),flush=True)
    if display:
        print('B or q-lcm finite rows:',b_valid,'rows beating local abs budget:',b_better)
        for key,p in grouped.items():
            print('q-band',key,'joint,pair,pairfee,absfee',*[v.str(9) for v in p])
    return room,allabs

if __name__=='__main__':
    from pathlib import Path
    ctx.prec=144
    data=json.loads((Path(__file__).parent/'repair130.json').read_text(encoding='utf8'))
    print('L=130..131 exact stored coarse q intervals=',len(data['rows']))
    H=Q(data['exponents'][-1])
    for T in (None,Q('.50'),Q('.505'),Q('.51'),Q('.5135'),Q('.514'),Q('.515'),Q('.52'),Q('.525'),Q('.53'),Q('.535'),Q('.54')):
        try:
            test(data,T,H,T in (None,Q('.54')))
        except ValueError as err:
            print('candidate unavailable:',err)
    for h in ('.49','.495','.5'):
        test(data,Q('.54'),Q(h))
    test(data,Q(2087,4000),H,display=True)
    import contextlib,io
    best=None
    for i in range(2076,2101):
        t=Q(i,4000)
        with contextlib.redirect_stdout(io.StringIO()):
            room,absolute=test(data,t,H)
        if room>0:
            ratio=absolute/room
            if best is None or ratio.mid()<best[0].mid():
                best=ratio,t,room,absolute
    ratio,t,room,absolute=best
    print('best ratio in T=.519..525 at .00025 spacing, H=',H,'is',ratio.str(16),'T=',t,
          'room=',room.str(16),'absolute=',absolute.str(16),'missing exponential exponent=',(ratio.log()/130).str(16))
