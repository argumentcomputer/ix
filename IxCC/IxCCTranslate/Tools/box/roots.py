import re, collections, sys
# roots.py LOG [nroots] [width]: attribute every failed function to the failure it is blocked by.
fail={}; cur=None; via={}
for l in open(sys.argv[1], errors="replace"):
    m=re.match(r".*ixcc_fail\t([^\t]*)\t[^\t]*\t(.*)", l)
    if m:
        cur=m.group(1); fail[cur]=m.group(2)
    elif cur and not re.search(r"ixcc_(ok|sat|arrow|note|prim|rel|cycle)\t", l) and not l.startswith("IxCCAiur/"):
        fail[cur]+= " "+l.strip()
    else: cur=None
# a root that has no line of its own (an alias of the constant): take the message its first dependent carries
for n,msg in list(fail.items()):
    m=re.match(r"\[dep\] via (\S+?): (.*)", msg)
    if m and m.group(1) not in fail and not m.group(2).startswith("[dep]"): via.setdefault(m.group(1), m.group(2))
def root(n, seen=()):
    msg=fail.get(n)
    if msg is None: return n
    m=re.match(r"\[dep\] via (\S+?):", msg)
    if m and m.group(1)!=n and m.group(1) not in seen: return root(m.group(1), seen+(n,))
    m=re.search(r"⟪([^⟫]*)⟫", msg)
    if msg.startswith("[dep]") and m and m.group(1)!=n and m.group(1) not in seen: return root(m.group(1), seen+(n,))
    return n
def msgof(r): return fail.get(r) or via.get(r) or "[?]"
def clsof(r):
    c=re.match(r"\[(\w+)\]", msgof(r)); return c.group(1) if c else ("timeout" if "heartbeats" in msgof(r) else "error")
cnt=collections.Counter(); cls=collections.Counter(); clsroots=collections.defaultdict(set)
for n in fail:
    r=root(n); cnt[r]+=1; c=clsof(r); cls[c]+=1; clsroots[c].add(r)
print("failed", len(fail), "| by root class: class roots blocked(incl. roots) examples")
for c,k in cls.most_common():
    ex=sorted(clsroots[c], key=lambda r:-cnt[r])[:3]
    print("  ", c, len(clsroots[c]), k, ex)
print("roots by blocked count:")
for r,k in cnt.most_common(int(sys.argv[2]) if len(sys.argv)>2 else 30):
    print("  ", k, r, "::", re.sub(r"\s+"," ",msgof(r))[:int(sys.argv[3]) if len(sys.argv)>3 else 150])
