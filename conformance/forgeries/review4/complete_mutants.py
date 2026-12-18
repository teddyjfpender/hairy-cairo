"""Review 4 A: single-word and hint mutants of the 13 complete corpus programs, checked against the
oracle registry certificate with upstream gas metadata. Any acceptance prints and exits 1.

    python3 -I conformance/forgeries/review4/complete_mutants.py [workdir]
"""
import json, sys, subprocess, os, copy, concurrent.futures as cf
REPO = str(__import__("pathlib").Path(__file__).resolve().parents[3]); out = sys.argv[1] if len(sys.argv) > 1 else REPO + "/build/review4-complete"
O = f"{REPO}/rs/target/release/hc-oracle"; C = f"{REPO}/checker/.lake/build/bin/hc-check"
progs = "closures conversions felt_arith felt_div loop_break loop_sum match_enum mutual_recursion panic_path recursion_fib u16_math u32_math u64_math".split()
os.makedirs(out, exist_ok=True)
jobs = []
for p in progs:
    d = f"{REPO}/conformance/corpus/{p}"; od = f"{out}/{p}"; os.makedirs(od, exist_ok=True)
    subprocess.run([O,"cert","--claims","registry","-o",f"{od}/cert.json",f"{d}/program.sierra.json"],check=True)
    subprocess.run([O,"gas-meta","-o",f"{od}/meta.json",f"{d}/program.sierra.json"],check=True)
    casm = json.load(open(f"{d}/program.casm.json"))
    muts = []
    for i,w in enumerate(casm["bytecode"]):
        w = int(w)
        for nw in {w+1, w-1 if w>0 else w+2, w ^ (1<<16), w ^ (1<<32), w ^ (1<<48), w ^ (1<<0), w ^ (1<<55), w ^ (1<<60)}:
            muts.append(("word", i, str(nw)))
    for k,ins in enumerate(casm["instructions"]):
        for j,h in enumerate(ins["hints"]):
            for a,b in [("offset: 0","offset: 1"),("offset: -1","offset: -2"),("AP","FP"),("value: ","value: 1")]:
                if a in h: muts.append(("hint", k, (j, h.replace(a,b,1))))
        if ins["hints"]: muts.append(("drophint", k, None))
    for n,(kind,i,v) in enumerate(muts):
        jobs.append((p, n, kind, i, v))
def run(job):
    p,n,kind,i,v = job
    d = f"{REPO}/conformance/corpus/{p}"; od = f"{out}/{p}"
    casm = json.load(open(f"{d}/program.casm.json"))
    if kind=="word": casm["bytecode"][i]=v
    elif kind=="hint": casm["instructions"][i]["hints"][v[0]]=v[1]
    else: casm["instructions"][i]["hints"]=[]
    f=f"{od}/m{n}.casm.json"; json.dump(casm,open(f,"w"))
    r = subprocess.run([C,"sierra-casm",f"{d}/program.sierra.json",f,f"{od}/cert.json","--meta",f"{od}/meta.json"],capture_output=True,text=True)
    os.remove(f)
    return (p,n,kind,i,v,r.returncode,(r.stdout+r.stderr)[-200:])
acc=[]; tot=0
with cf.ThreadPoolExecutor(16) as ex:
    for res in ex.map(run, jobs):
        tot+=1
        if res[5]==0: acc.append(res)
print("mutants", tot, "accepted", len(acc))
for a in acc[:50]: print(a)
json.dump(acc, open(f"{out}/accepted.json","w"))
sys.exit(1 if acc else 0)
