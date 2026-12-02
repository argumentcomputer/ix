import sys, re
# gaps.py LOG [min_ms]: the largest gaps between consecutive trace lines, and the slow phases.
last=None; gaps=[]; n=0; lastline=""
slow=[]
start=None
for l in open(sys.argv[1], errors="replace"):
    if l.startswith("ixcc_slow"): slow.append(l.rstrip()[:220]); continue
    if l.startswith("ixcc_progress"):
        print(l.rstrip()[:200]); continue
    m=re.match(r"ixcc_at\t(\d+)\t(.*)", l)
    if not m: continue
    t=int(m.group(1)); n+=1
    if start is None: start=t
    if last is not None and t-last >= int(sys.argv[2]) if len(sys.argv)>2 else 1000:
        gaps.append((t-last, last-start, lastline[:150], m.group(2)[:120]))
    last=t; lastline=m.group(2)
print("trace lines", n, "span ms", (last-start) if last else 0)
print("last line:", lastline[:200])
for g in sorted(gaps, reverse=True)[:25]: print("gap ms", g[0], "at", g[1], "| after:", g[2], "| before:", g[3])
print("slow phases:", len(slow))
import collections
agg=collections.Counter(); cnt=collections.Counter()
for s in slow:
    p=s.split("\t"); lab=re.sub(r" (of|for) .*","",p[1]); ms=int(p[2].split("=")[1]); agg[lab]+=ms; cnt[lab]+=1
for k,v in agg.most_common(): print("  ", k, "count", cnt[k], "total ms", v)
for s in sorted(slow, key=lambda s:-int(s.split("\t")[2].split("=")[1]))[:14]: print("  ", s[:200])
