import sys, re, collections
ok=[]; fail=[]; sat=0; satms=[]; kernms=[]
for l in open(sys.argv[1], errors="replace"):
    m=re.search(r"ixcc_(ok|fail|sat|arrow)\t(.*)", l)
    if not m: continue
    kind, rest = m.group(1), m.group(2).split("\t")
    if kind=="ok": ok.append(rest[0])
    elif kind=="fail":
        msg = rest[2] if len(rest)>2 else ""
        fail.append((rest[0], msg))
    elif kind=="sat":
        sat+=1
        d=dict(x.split("=") for x in rest[1:] if "=" in x)
        satms.append(int(d.get("elab_ms",0))); kernms.append(int(d.get("kernel_ms",0)))
print("ok", len(ok), "fail", len(fail), "sat theorems", sat)
if satms:
    s=sorted(satms); print("elab_ms: sum", sum(s), "median", s[len(s)//2], "p90", s[len(s)*9//10], "max", s[-1], "| kernel_ms sum", sum(kernms), "max", max(kernms))
direct=collections.defaultdict(list); dep=collections.Counter(); depcls=collections.Counter()
for n,msg in fail:
    m=re.match(r"\[dep\] via (\S+?): \[(\w+)\]", msg)
    if m: dep[m.group(1)]+=1; depcls[m.group(2)]+=1; continue
    if msg.startswith("[dep]"): dep["(earlier)"]+=1; continue
    c=re.match(r"\[(\w+)\]", msg); direct[c.group(1) if c else "?"].append((n,msg))
print("direct failures", sum(len(v) for v in direct.values()), "dependent", sum(dep.values()))
for c,v in sorted(direct.items(), key=lambda kv:-len(kv[1])):
    print(f"[{c}] {len(v)}")
    sub=collections.Counter(re.sub(r"\s+"," ",re.sub(r"⟪.*","",m))[:int(sys.argv[2]) if len(sys.argv)>2 else 70] for _,m in v)
    for k,cnt in sub.most_common(int(sys.argv[3]) if len(sys.argv)>3 else 6): print("     ", cnt, k)
    print("      e.g.", [n for n,_ in v[:3]])
print("top blockers (origin -> dependents):", dep.most_common(15))
