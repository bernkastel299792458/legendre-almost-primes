from pathlib import Path
p=Path('cert_build_window.py')
s=p.read_text(encoding='utf-8-sig')
s=s.replace('block_density=None,supplied=None):','block_density=None,supplied=None,merge=False):')
first=s.index('    for f,h,(met,lev,kind) in data[\'rows\']:')
last=s.index('    assert edges[-1]==U and len(cols)+1==len(edges)',first)
part=s[first:last]
part=part.replace("    for f,h,(met,lev,kind) in data['rows']:\n        t,t1=shift(Q(f)),shift(Q(h))\n        assert edges[-1]==t and t<t1<=U","    def one(t,t1,met,lev,kind,wide):\n        assert b<=t<t1<=U")
start=part.index('        for T in {Q(lev),*(')
end=part.index('            r=(T/tau-t1)/2',start)
orig=part[start:end]
expr=orig.split(' in ',1)[1].rstrip()[:-1]
part=part[:start]+'        levels='+expr+'\n        if wide:\n            levels={Q(lev)+Q(j,1000) for j in (-4,0,4)} | {Q(".510"),Q(".520")}\n        for T in levels:\n'+part[end:]
part=part.replace("        _,pick,err,method=min(blocks,key=lambda x:float(x[0]))\n        counts[method]+=1; edges.extend(sub[1:]);cols.extend(pick);oscill+=err","        cost,pick,err,method=min(blocks,key=lambda x:float(x[0]))\n        return cost,sub,pick,err,method")
part+="""
    raw=data['rows']
    qq=[shift(Q(raw[0][0]))]+[shift(Q(h)) for _,h,_ in raw]
    assert qq[0]==b and qq[-1]==U
    path={0:(arb(0),None,None)}
    for i,t in enumerate(qq[:-1]):
        for step in ((1,2,4,8) if merge else (1,)):
            j=i+step
            if j>len(raw):continue
            if step>1 and qq[j]-t>Q('.037'):continue
            met,lev,kind=raw[i+(step-1)//2][2]
            if step>1 and met=='wheel':continue
            take=one(t,qq[j],met,lev,kind,step>1)
            cost=path[i][0]+take[0]
            if j not in path or float(cost)<float(path[j][0]):path[j]=(cost,i,take)
    j=len(raw);selected=[]
    while j:
        _,j,take=path[j];selected.append(take)
    for _,sub,pick,err,method in reversed(selected):
        assert edges[-1]==sub[0]
        counts[method]+=1;edges.extend(sub[1:]);cols.extend(pick);oscill+=err
"""
s=s[:first]+part+s[last:]
s=s.replace("p.add_argument('--mix',type=int);","p.add_argument('--merge',action='store_true');p.add_argument('--mix',type=int);")
s=s.replace('ap.full,density,supplied)','ap.full,density,supplied,ap.merge)')
p.write_text(s,encoding='utf8')
