import csv
from pathlib import Path
records={}
def accept(filename,lo,hi,source):
    with Path(filename).open() as f: rows=list(csv.DictReader(f))
    for r in rows:
        n=int(r["n"])
        if not lo<=n<=hi:continue
        assert r["status"]=="NO" and n%2==0 and int(r["target_size"] if "target_size" in r else r["threshold"])==(n+5)//6+2
        m=n//2;a=n//3
        assert a>=1 and (m-a+1)==(n+5)//6+1
        if m-a+1>=2: assert m+(m-1)<n
        if m-a+1>=3: assert a+(a+1)+(a+2)>n
        if n in records: raise ValueError("duplicate scope")
        records[n]=(m-a+1,source,r["nodes"])
accept("carried/gaps-ascending.csv",32,148,"earlier gap search")
accept("carried/first-fast.csv",150,160,"interval search plus quarter gate")
accept("carried/extended.csv",162,178,"interval search plus quarter gate")
for n in range(180,218,2):
    assert Path(f"results/{n}.exit").read_text().strip()=="0"
    accept(f"results/{n}.csv",n,n,"no-quarter interval search")
accept("carried/base218-no-quarter.csv",218,218,"no-quarter interval search")
assert sorted(records)==list(range(32,220,2))
w=csv.writer(__import__('sys').stdout)
w.writerow(("even_target","exact_maximum","supporting_run","recursive_calls"))
for n in sorted(records):w.writerow((n,*records[n]))
