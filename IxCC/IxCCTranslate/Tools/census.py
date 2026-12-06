import csv, collections, re, sys
rows=list(csv.DictReader(open(sys.argv[1]+"/consts.tsv"),delimiter="\t",quoting=csv.QUOTE_NONE))
byid={int(r["cid"]):r for r in rows}
R=[r for r in rows if r["reached"]=="1"]
I=lambda r,k:int(r[k])
edges=collections.defaultdict(set)
for l in open(sys.argv[1]+"/edges.tsv"):
    p=l.rstrip("\n").split("\t")
    if len(p)==2 and p[0]: edges[int(p[0])].add(int(p[1]))
idx={};low={};st=[];on=set();scc={};n=[0]
def strong(v):
    stack=[(v,iter(edges[v]))]; idx[v]=low[v]=n[0]; n[0]+=1; st.append(v); on.add(v)
    while stack:
        u,it=stack[-1]
        for w in it:
            if w not in idx:
                idx[w]=low[w]=n[0]; n[0]+=1; st.append(w); on.add(w); stack.append((w,iter(edges[w]))); break
            elif w in on: low[u]=min(low[u],idx[w])
        else:
            stack.pop()
            if stack: low[stack[-1][0]]=min(low[stack[-1][0]],low[u])
            if low[u]==idx[u]:
                comp=[]
                while True:
                    w=st.pop(); on.discard(w); comp.append(w)
                    if w==u: break
                for w in comp: scc[w]=len(comp)
for r in R:
    v=int(r["cid"])
    if v not in idx: strong(v)
print("program constants",len(rows),"reached at run time",len(R))
print("reached by class",dict(collections.Counter(r["class"] for r in R)))
F=[r for r in R if r["class"] in("def","eqn")]
print("functions (def+eqn):",len(F))
def cnt(name,pred,S=F,show=0):
    xs=[r for r in S if pred(r)]
    print(f"{name}: {len(xs)}", [x["name"] for x in xs[:show]] if show else "")
    return xs
isM=lambda r: ".match_" in r["name"]
isS=lambda r: "_sparseCasesOn_" in r["name"]
cnt("matchers",isM); cnt("sparse casesOn",isS)
cnt("self-recursive",lambda r:r["selfrec"]=="1")
m=cnt("in a mutual cycle",lambda r:scc.get(int(r["cid"]),1)>1)
print("  cycle sizes",sorted(collections.Counter(scc[int(r["cid"])] for r in m).items()))
cnt("well-founded (value names WellFounded/_unary/_mutual)",lambda r:r["recstyle"]=="wf",show=45)
cnt("structural (value names brecOn/rec/below)",lambda r:r["recstyle"]=="structural")
cnt("  of which without an equation row",lambda r:r["recstyle"]=="structural" and r["class"]=="def",show=12)
other=lambda r: not isM(r) and not isS(r)
cnt("function-typed binder, not matcher/sparse",lambda r:I(r,"b_fn")>0 and other(r),show=60)
cnt("dictionary-like binder",lambda r:I(r,"b_dict")>0,show=40)
cnt("type binder",lambda r:I(r,"b_type")>0)
cnt("  not matcher/sparse",lambda r:I(r,"b_type")>0 and other(r),show=50)
cnt("proof binder",lambda r:I(r,"b_proof")>0)
cnt("  not matcher/sparse",lambda r:I(r,"b_proof")>0 and other(r),show=30)
cnt("level-conditional binder",lambda r:I(r,"b_cond")>0)
cnt("  not matcher/sparse",lambda r:I(r,"b_cond")>0 and other(r),show=40)
cnt("level-conditional argument in body, not matcher/sparse",lambda r:I(r,"condrel")>0 and other(r))
s=cnt("string literal in body",lambda r:I(r,"strs")>0)
print("  string literals",sum(I(r,"strs") for r in F),"in Ix.Kernel",sum(1 for r in s if r["name"].startswith("Ix.Kernel")),"others",[r["name"] for r in s if not r["name"].startswith("Ix.Kernel")])
cnt("projection in body",lambda r:I(r,"projs")>0)
cnt("let in body",lambda r:I(r,"lets")>0)
cnt("inner lambdas beyond leading (lams > binders)",lambda r:I(r,"lams")>I(r,"b_type")+I(r,"b_proof")+I(r,"b_cond")+I(r,"b_rel") and other(r))
lz=cnt("lazy constants reached",lambda r:r["lazy"]!="-",S=R)
print("  lazy, not sparse casesOn:",[(r["name"],r["lazy"]) for r in lz if not isS(r)])
cnt("level-polymorphic",lambda r:I(r,"lvls")>0)
cnt("  not matcher/sparse",lambda r:I(r,"lvls")>0 and other(r),show=0)
cnt("more than one level instance",lambda r:I(r,"ninst")>1,S=R,show=10)
nd=sorted(I(r,"nodes") for r in F)
print("nodes: total",sum(nd),"median",nd[len(nd)//2],"p90",nd[len(nd)*9//10],"max",nd[-1])
recU=[r for r in F if any(byid[x]["class"]=="recr" for x in edges[int(r["cid"])])]
print("apply a recursor directly:",len(recU),"sparse",sum(isS(r) for r in recU),"other",[r["name"] for r in recU if not isS(r)])
recs=[r for r in R if r["class"]=="recr"]; print("recursors reached:",[(r["name"],r["reckind"]) for r in recs])
cs=[r for r in R if r["class"]=="case"]; print("casesOn rows:",len(cs),dict(collections.Counter(byid[next(iter(edges[int(r["cid"])]),int(r["cid"]))]["reckind"] if edges[int(r["cid"])] else "?" for r in cs)))
def ns(nm):
    m=re.match(r"_private\.(.*?)\.0\.(.*)",nm)
    if m: nm=m.group(2)
    if nm.startswith("Ix.Kernel"): return "Ix.Kernel"
    if nm.startswith("IxCCAiur.IxVM.IxonWire"): return "IxVM.IxonWire"
    if nm.startswith("IxCCAiur.IxVM.ClaimVerify"): return "IxVM.ClaimVerify"
    if nm.startswith("IxCCAiur.IxVM"): return "IxVM.other"
    return "Init/Std/other"
for nm,S in [("functions",F),("  matchers",[r for r in F if isM(r)]),("  recursive",[r for r in F if r["selfrec"]=="1" or scc.get(int(r["cid"]),1)>1])]:
    print(nm,"by namespace:",dict(collections.Counter(ns(r["name"]) for r in S)))
monre=re.compile(r"^(Bind\.bind|Pure\.pure|Monad\.|instMonad|Except\.(bind|pure|map|tryCatch)|Option\.(bind|map|pure)$|ExceptT\.|StateT\.|ReaderT\.|EStateM\.|Functor\.|Seq\.|SeqLeft|SeqRight|forIn|ForIn|List\.forM|List\.mapM|List\.foldlM|Id\.|liftM|MonadExcept|throw|instPure|instBind)")
mon=[r for r in R if monre.search(r["name"])]
print("monad constants reached:",len(mon),[r["name"] for r in mon[:40]])
ms=set(int(r["cid"]) for r in mon)
print("functions referencing them:",sum(1 for r in F if edges[int(r["cid"])]&ms))
ho=[r for r in R if re.match(r"^(List|Array|Option)\.(map|foldl|foldr|filter|any|all|find\?|filterMap|foldlM|forIn|zipWith|bind|flatMap|mapIdx|attach)",r["name"])]
print("higher-order library functions reached:",[r["name"] for r in ho])
