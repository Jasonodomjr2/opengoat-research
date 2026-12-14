"""Verify the six short contradictions for the main array ordering."""
from pathlib import Path
from sys import argv

def check(line,a,b,r):
    types,word=line.split()
    assert types=='012333'*4+'033333'+'133333'+'233333'
    assert len(word)==147 and set(word)<=set('012345')
    rows=[{6*g+int(word[7*i+g]) for g in range(7)} for i in range(21)]
    assert [i for i,R in enumerate(rows) if 0 in R]==[0,1,2,3]
    free=[{x for x in range(g*6,g*6+6)
           if types[x]=='3' and not any(x in R for R in rows[:4])} for g in range(7)]
    assert not free[3]
    assert a//6 in (1,2) and b//6==4
    assert free[a//6]=={a} and free[b//6]=={b}
    assert {a,b}<=rows[r]
    print('No partner in group 3. Required points',a,'and',b,'already meet on plain row',r)

cert=[(10,26,12),(16,26,4),(10,26,8),(16,28,8),(10,28,12),(16,28,4)]
lines=Path(argv[1]).read_text().splitlines()
assert __debug__ and len(lines)==len(cert)
for s,t in zip(lines,cert):check(s,*t)
