import IxCC.Cfg.Rc.ArrayNative
import IxCC.Cfg.Rc.Inline
import IxCC.Cfg.Rc.Public

/-! # Certified Inline Fast Paths for RC Arrays (`IxCC.Cfg.Rc.ArrayInline`)

A pure LIR-to-LIR pass over the source functions (`f < l.sourceCount`) of the
certified RC array program (`ArrayNative.rawProgram`), applied right before
`splitCriticalEdges`:

* **Inline `inc` (`l.incWrapper`):** tag-bit skip for immediates + inline `rc += 1`
  on `< maxCount - 1`, cold overflow/static check (0 calls).
* **Inline `dec` (`l.decWrapper`):** tag-bit skip for immediates + single signed
  `rc ≤ 0` branch so shared `rc -= 1` falls straight through, with `rc == 0`
  (`l.decProc` = `Gen.decArr`) and static skip on cold blocks.
* **Inline `alloc` (`l.allocWrapper i`):** free-list pop fast path, cold bump-pointer
  refill fallback, cold `fail .heap`, header store, and field stores (0 calls).
* **Inline `Array.empty` (`arrOpWrapperId l 0`):** evaluates `cap` into a dead temp
  and binds `dst := 1` (0 calls, 0 extra blocks).
* **Inline `Array.size` (`arrOpWrapperId l 2`):** 1-instruction odd-immediate check
  returning `1`, else `load64 [arr + 8]` retagged `(sz <<< 1) ||| 1` (0 calls, 2 extra blocks).
* **Static `ElemKind`-specialized hot-path `Array.get` / `Array.set` / `Array.push`:**
  an untrusted inter-procedural value-range dataflow pass (`inferProgramHints`) infers
  the expected element kind(s) `(k0, ks)` at each array site. Each kind check uses
  `.ne` polarity so the primary kind falls straight through (zero taken branches!),
  and any mismatch falls back safely to a cold runtime wrapper call so semantic
  preservation (`IxCC.Cfg.Rc.Proof.Array.Inline`) holds unconditionally for arbitrary
  hints and arbitrary memory.
* **Fused `arrGet + inc` peephole (`classifyPair`):** adjacent `arrGet dst arr idx` +
  `inc incDst dst` skips the redundant `test $1` / `inc` entirely on packed `.w8`/`.w32`
  loads (whose retagged result `(x <<< 1) ||| 1` is always an odd immediate).

Every expanded block keeps its original chunk order (`newLabel` strictly monotone), every
internal edge is strictly forward (zero clock charge), every fresh temporary register lies
strictly above `Inline.freshBase F`, and all runtime procedures (`f ≥ l.sourceCount`) are
untouched. Semantic preservation is proved in `IxCC.Cfg.Rc.Proof.Array.Inline`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.ArrayInline

open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.ArrayNative
open IxCC.Cfg.Rc.Inline (cellAddr ctxAddr mkFieldStores argsContainVReg
  relabelEdge relabelTerm freshBase)

/-! ## Supported element kinds & inter-procedural hint inference (untrusted) -/

/-- The 3 runtime array element representations supported by inline fast paths. -/
inductive ArrKind where
  | u8
  | u32
  | boxed
  deriving DecidableEq, Repr, Inhabited

def ArrKind.toElemKind : ArrKind → Rt.Rc.Array.ElemKind
  | .u8 => .packed .w8
  | .u32 => .packed .w32
  | .boxed => .boxed

def tagBoxedWord : Lir.Word := UInt64.ofNat Rt.Rc.Array.ElemKind.boxed.tag

def ArrKind.tagWord : ArrKind → UInt64
  | .u8 => Rt.Rc.Array.tagU8Word
  | .u32 => Rt.Rc.Array.tagU32Word
  | .boxed => tagBoxedWord

def ArrKind.fitMask : ArrKind → UInt64
  | .u8 => Rt.Rc.Array.maskNotU8
  | .u32 => Rt.Rc.Array.maskNotU32
  | .boxed => 0

def ArrKind.width : ArrKind → Lir.Width
  | .u8 => .w8
  | .u32 => .w32
  | .boxed => .w64

/-- Abstract value-range lattice for element kind inference (completely untrusted:
any result is 100% sound thanks to the cold wrapper fallback on tag mismatch). -/
inductive ValKind where
  | bot
  | u8
  | smallU32
  | wideU32
  | boxed
  | top
  deriving DecidableEq, Repr, Inhabited

def ValKind.join : ValKind → ValKind → ValKind
  | .bot, k => k
  | k, .bot => k
  | .top, _ => .top
  | _, .top => .top
  | .u8, .u8 => .u8
  | .u8, .smallU32 | .smallU32, .u8 | .smallU32, .smallU32 => .smallU32
  | .u8, .wideU32 | .wideU32, .u8
  | .smallU32, .wideU32 | .wideU32, .smallU32
  | .wideU32, .wideU32 => .wideU32
  | .boxed, .boxed => .boxed
  | _, _ => .top

/-- Map an inferred element `ValKind` to an ordered nonempty dispatch list `(k0, ks)`. -/
def ValKind.toKinds : ValKind → ArrKind × List ArrKind
  | .u8 => (.u8, [])
  | .smallU32 => (.u8, [.u32])
  | .wideU32 => (.u32, [])
  | .boxed => (.boxed, [])
  | .bot => (.u8, [.u32, .boxed])
  | .top => (.u8, [.u32, .boxed])

/-- Depth-bounded structural tree tracking both scalar value kinds (`val`) and array element
kinds (`arr`) across nested constructors/tuples/structs up to arity 16 (completely untrusted).
Scalar-only subtrees are capped more tightly than array-bearing subtrees so recursive
non-array inductive types stay O(1) while nested `Option`/`Prod`/struct scalar fields preserve
exact value ranges. -/
inductive FieldTree where
  | leaf (val : ValKind) (arr : ValKind)
  | node (val : ValKind) (arr : ValKind) (kids : List FieldTree) (defVal defArr : ValKind)
  deriving BEq, Inhabited

def FieldTree.valOf : FieldTree → ValKind
  | .leaf v _ => v
  | .node v _ _ _ _ => v

def FieldTree.arrOf : FieldTree → ValKind
  | .leaf _ a => a
  | .node _ a _ _ _ => a

mutual
def FieldTree.hasArr : FieldTree → Bool
  | .leaf _ a => a != .bot
  | .node _ a kids _ da => a != .bot || da != .bot || FieldTree.hasArrList kids

def FieldTree.hasArrList : List FieldTree → Bool
  | [] => false
  | k :: ks => k.hasArr || FieldTree.hasArrList ks
end

def FieldTree.proj (t : FieldTree) (i : Nat) : FieldTree :=
  match t with
  | .leaf _ _ => .leaf .bot .bot
  | .node _ _ kids dv da => kids.getD i (.leaf dv da)

def FieldTree.trimKids (dv da : ValKind) (kids : List FieldTree) : List FieldTree :=
  (kids.reverse.dropWhile (· == .leaf dv da)).reverse

def FieldTree.mkNode (v a : ValKind) (kids : List FieldTree) (dv da : ValKind) : FieldTree :=
  let kids' := FieldTree.trimKids dv da kids
  if kids'.isEmpty && dv == .bot && da == .bot then .leaf v a
  else .node v a kids' dv da

def FieldTree.cap : Nat → FieldTree → FieldTree
  | 0, .leaf v a => .leaf v a
  | 0, t@(.node v a _ _ _) => FieldTree.mkNode v a [] .top (if t.hasArr then .top else .bot)
  | _, .leaf v a => .leaf v a
  | d + 1, .node v a kids dv da => FieldTree.mkNode v a (kids.map (FieldTree.cap d)) dv da

private def FieldTree.zipJoin (f : FieldTree → FieldTree → FieldTree)
    (dva daa dvb dab : ValKind) :
    List FieldTree → List FieldTree → List FieldTree
  | [], [] => []
  | x :: xs, [] => f x (.leaf dvb dab) :: zipJoin f dva daa dvb dab xs []
  | [], y :: ys => f (.leaf dva daa) y :: zipJoin f dva daa dvb dab [] ys
  | x :: xs, y :: ys => f x y :: zipJoin f dva daa dvb dab xs ys

def FieldTree.joinAux : Nat → FieldTree → FieldTree → FieldTree
  | 0, .leaf va aa, .leaf vb ab => .leaf (va.join vb) (aa.join ab)
  | 0, a, b =>
    FieldTree.mkNode (a.valOf.join b.valOf) (a.arrOf.join b.arrOf) [] .top
      (if a.hasArr || b.hasArr then .top else .bot)
  | _, .leaf va aa, .leaf vb ab => .leaf (va.join vb) (aa.join ab)
  | d + 1, .leaf va aa, .node vb ab kids dvb dab =>
    FieldTree.mkNode (va.join vb) (aa.join ab) (kids.map (FieldTree.cap d)) dvb dab
  | d + 1, .node va aa kids dva daa, .leaf vb ab =>
    FieldTree.mkNode (va.join vb) (aa.join ab) (kids.map (FieldTree.cap d)) dva daa
  | d + 1, .node va aa ka dva daa, .node vb ab kb dvb dab =>
    let kids := FieldTree.zipJoin (FieldTree.joinAux d) dva daa dvb dab ka kb
    FieldTree.mkNode (va.join vb) (aa.join ab) kids (dva.join dvb) (daa.join dab)

def FieldTree.join (a b : FieldTree) : FieldTree := FieldTree.joinAux 4 a b

/-- Flat per-register abstract summary tracking scalar value kind, array element kind,
list element kind, and depth-bounded nested struct/tuple/CAF-bundle field trees. -/
structure AbsVal where
  val : ValKind := .bot
  arr : ValKind := .bot
  list : ValKind := .bot
  tree : FieldTree := .leaf .bot .bot
  deriving BEq, Inhabited

def AbsVal.join (a b : AbsVal) : AbsVal where
  val := a.val.join b.val
  arr := a.arr.join b.arr
  list := a.list.join b.list
  tree := a.tree.join b.tree

def AbsVal.topAll : AbsVal where
  val := .top
  arr := .top
  list := .top
  tree := FieldTree.mkNode .top .top [] .top .top

def litValKind (w : UInt64) : ValKind :=
  if (w &&& 1) == 0 then .boxed
  else if (w &&& Rt.Rc.Array.maskNotU8) == 1 then .u8
  else if (w &&& Rt.Rc.Array.maskNotU32) == 1 then .wideU32
  else .boxed

/-- Per-function hint environment: abstract summaries indexed by `Lir.VReg`. -/
abbrev FuncHints := Array AbsVal

def defaultHints : FuncHints := #[]

def getAbs (env : FuncHints) (x : Lir.VReg) : AbsVal :=
  env.getD x {}

def argAbs (env : FuncHints) : Lir.Arg → AbsVal
  | .v x => getAbs env x
  | .imm w => { val := litValKind w }

def joinAt (env : FuncHints) (x : Lir.VReg) (v : AbsVal) : FuncHints :=
  if h : x < env.size then
    let old := env[x]
    let joined := old.join v
    if joined == old then env else env.set x joined
  else env

private def binValKind (op : Lir.BinOp) (a b : Lir.Arg) (env : FuncHints) : ValKind :=
  match op with
  | .and =>
    match a, b with
    | .imm m, other | other, .imm m =>
      if m ≤ 0x1ff then .u8
      else if m ≤ 0x1ffffffff then
        match (argAbs env other).val with
        | .u8 => .u8
        | .wideU32 => .wideU32
        | _ => .smallU32
      else (argAbs env a).val.join (argAbs env b).val
    | _, _ => (argAbs env a).val.join (argAbs env b).val
  | .or | .xor => (argAbs env a).val.join (argAbs env b).val
  | .shr =>
    match (argAbs env a).val with
    | .u8 => .u8
    | .smallU32 => .smallU32
    | k => k
  | .shl =>
    match b with
    | .imm 1 => (argAbs env a).val
    | .imm s =>
      if s ≥ 8 then .wideU32
      else match (argAbs env a).val with
        | .u8 | .smallU32 => .smallU32
        | k => k
    | _ =>
      match (argAbs env a).val with
      | .top | .boxed => .top
      | _ => .wideU32
  | .urem =>
    match b with
    | .imm m => if m ≤ 512 then .u8 else (argAbs env a).val.join (argAbs env b).val
    | _ =>
      match (argAbs env b).val with
      | .u8 => .u8
      | _ => (argAbs env a).val.join (argAbs env b).val
  | .udiv =>
    match (argAbs env a).val with
    | .u8 => .u8
    | .smallU32 => .smallU32
    | k => k
  | .add | .sub | .mul =>
    match (argAbs env a).val.join (argAbs env b).val with
    | .u8 => .smallU32
    | k => k
  | _ => (argAbs env a).val.join (argAbs env b).val

private def addrValKind (m : Lir.Addr) (env : FuncHints) : ValKind :=
  let bv := match m.base with
    | some (.v x) => (getAbs env x).val
    | _ => .bot
  let iv := match m.index with
    | some (x, _) => (getAbs env x).val
    | none => .bot
  match bv.join iv with
  | .u8 => .smallU32
  | k => k

private def rhsAbs (env : FuncHints) : Lir.Rhs → AbsVal
  | .arg a => argAbs env a
  | .bin op _ a b => { val := binValKind op a b env }
  | .addr m => { val := addrValKind m env }
  | .select _ _ _ _ t f => (argAbs env t).join (argAbs env f)
  | .test .. => { val := .u8 }
  | .bsr64 _ => { val := .u8 }
  | .load .w64 .zero { base := some (.v p), index := none, disp := off } =>
    let pv := getAbs env p
    if off ≥ 8 && off ≤ 128 && off % 8 == 0 then
      let idx := ((off - 8) / 8).toNat
      let sub := pv.tree.proj idx
      { val := sub.valOf, arr := sub.arrOf, tree := sub }
    else { val := .top }
  | .load .w8 .zero _ => { val := .u8 }
  | .load .w16 .zero _ => { val := .wideU32 }
  | .load .w32 .zero _ => { val := .wideU32 }
  | _ => { val := .top }

private def callAbs (l : Layout) (fnRets : Array AbsVal) (env : FuncHints)
    (f : Lir.FunId) (as : List Lir.Arg) : AbsVal :=
  if f == l.incWrapper || f == l.decWrapper then
    { val := .u8 }
  else if l.allocWrapper 0 ≤ f && f < l.allocWrapper l.ctors.length then
    let listElem := match as with
      | [hd, tl] => (argAbs env hd).val.join (argAbs env tl).list
      | _ => .bot
    let kids := (as.take 16).map fun a =>
      let av := argAbs env a
      match av.tree with
      | .leaf v' a' => .leaf (v'.join av.val) (a'.join av.arr)
      | .node v' a' ks dv da =>
        let t := FieldTree.mkNode (v'.join av.val) (a'.join av.arr) ks dv da
        t.cap (if t.hasArr then 3 else 1)
    { val := .boxed, list := listElem, tree := FieldTree.mkNode .boxed .bot kids .bot .bot }
  else if f == arrOpWrapperId l 0 then
    { val := .boxed, arr := .bot }
  else if f == arrOpWrapperId l 1 then
    match as with
    | [_, v] => { val := .boxed, arr := (argAbs env v).val }
    | _ => { val := .boxed }
  else if f == arrOpWrapperId l 2 then
    { val := .smallU32 }
  else if f == arrOpWrapperId l 3 then
    match as with
    | [a, _] =>
      let elemK := (argAbs env a).arr
      let elemTree :=
        if elemK == .boxed || elemK == .top then FieldTree.mkNode .top .top [] .top .top
        else .leaf .bot .bot
      { val := elemK, tree := elemTree }
    | _ => { val := .top, tree := FieldTree.mkNode .top .top [] .top .top }
  else if f == arrOpWrapperId l 4 then
    match as with
    | [a, _, v] => { val := .boxed, arr := (argAbs env a).arr.join (argAbs env v).val }
    | _ => { val := .boxed }
  else if f == arrOpWrapperId l 5 then
    match as with
    | [a, v] => { val := .boxed, arr := (argAbs env a).arr.join (argAbs env v).val }
    | _ => { val := .boxed }
  else if f == arrOpWrapperId l 6 then
    match as with
    | [a] => { val := .boxed, arr := (argAbs env a).arr }
    | _ => { val := .boxed }
  else if f == arrOpWrapperId l 7 then
    match as with
    | [a, b] => { val := .boxed, arr := (argAbs env a).arr.join (argAbs env b).arr }
    | _ => { val := .boxed }
  else if f == arrOpWrapperId l 8 then
    match as with
    | [a, _, _] => { val := .boxed, arr := (argAbs env a).arr }
    | _ => { val := .boxed }
  else if f == arrOpWrapperId l 9 then
    match as with
    | [src, _, dst, _, _] => { val := .boxed, arr := (argAbs env src).arr.join (argAbs env dst).arr }
    | _ => { val := .boxed }
  else if f == arrOpWrapperId l 10 then
    match as with
    | [xs] => { val := .boxed, arr := (argAbs env xs).list }
    | _ => { val := .boxed }
  else if f == arrOpWrapperId l 11 then
    match as with
    | [a] => { val := .boxed, list := (argAbs env a).arr }
    | _ => { val := .boxed }
  else if f < l.sourceCount then
    fnRets.getD f {}
  else
    { val := .top }

private def propEdge (F : Lir.Func) (env : FuncHints) (e : Lir.Edge) : FuncHints :=
  match F.blocks[e.target]? with
  | none => env
  | some tb =>
    (tb.params.zip e.args).foldl (fun acc (p, a) => joinAt acc p (argAbs acc a)) env

private def propCallArgs (l : Layout) (fnParams : Array (Array AbsVal))
    (env : FuncHints) (g : Lir.FunId) (as : List Lir.Arg) : Array (Array AbsVal) :=
  if h : g < l.sourceCount ∧ g < fnParams.size then
    let ps := fnParams[g]'h.2
    let ps' := as.zipIdx.foldl (fun acc (a, idx) => joinAt acc idx (argAbs env a)) ps
    fnParams.set g ps' h.2
  else fnParams

private def analyzeFuncPass (l : Layout) (fnIdx : Lir.FunId) (F : Lir.Func)
    (env : FuncHints) (fnParams : Array (Array AbsVal)) (fnRets : Array AbsVal) :
    FuncHints × Array (Array AbsVal) × Array AbsVal :=
  let env :=
    if h : fnIdx < fnParams.size then
      let ps := fnParams[fnIdx]
      F.params.zipIdx.foldl (fun acc (r, idx) => joinAt acc r (ps.getD idx {})) env
    else env
  F.blocks.foldl (init := (env, fnParams, fnRets)) fun (env, fnParams, fnRets) blk =>
    if blk.cold then (env, fnParams, fnRets) else
    let (env, fnParams) := blk.body.foldl (init := (env, fnParams)) fun (env, fnParams) s =>
      match s with
      | .assign x r => (joinAt env x (rhsAbs env r), fnParams)
      | .limb r1 r2 _ =>
        (joinAt (joinAt env r1 { val := .top }) r2 { val := .top }, fnParams)
      | .store .. => (env, fnParams)
      | .call rs f as =>
        let fnParams := propCallArgs l fnParams env f as
        let env := match rs with
          | [dst] => joinAt env dst (callAbs l fnRets env f as)
          | _ => rs.foldl (fun acc r => joinAt acc r { val := .top }) env
        (env, fnParams)
    match blk.term with
    | .jump e => (propEdge F env e, fnParams, fnRets)
    | .br _ _ _ _ t f => (propEdge F (propEdge F env t) f, fnParams, fnRets)
    | .brOvf _ x a b ok ovf =>
      let j := (argAbs env a).val.join (argAbs env b).val
      let xv := match j with | .u8 => .smallU32 | k => k
      let env := joinAt env x { val := xv }
      (propEdge F (propEdge F env ok) ovf, fnParams, fnRets)
    | .ret as =>
      let fnRets :=
        match as with
        | [a] => joinAt fnRets fnIdx (argAbs env a)
        | _ => fnRets
      (env, fnParams, fnRets)
    | .tail g as =>
      let fnParams := propCallArgs l fnParams env g as
      let fnRets :=
        if g < l.sourceCount then joinAt fnRets fnIdx (fnRets.getD g {})
        else fnRets
      (env, fnParams, fnRets)
    | .fail _ | .trap => (env, fnParams, fnRets)

private def hasCallersMask (l : Layout) (funcs : Array Lir.Func) : Array Bool :=
  let init := Array.replicate l.sourceCount false
  (List.range l.sourceCount).foldl (init := init) fun acc i =>
    match funcs[i]? with
    | none => acc
    | some F =>
      F.blocks.foldl (init := acc) fun acc blk =>
        let acc := blk.body.foldl (init := acc) fun acc s =>
          match s with
          | .call _ g _ => if h : g < acc.size then acc.set g true else acc
          | _ => acc
        match blk.term with
        | .tail g _ => if h : g < acc.size then acc.set g true else acc
        | _ => acc

private def reachableFromRoots (l : Layout) (src : Array Lir.Func) : Array Bool × Bool :=
  let n := l.sourceCount
  let hasExport := (List.range n).any fun i =>
    match src[i]? with | some F => F.conv != .internal | none => false
  let called := hasCallersMask l src
  let init : Array Bool := Array.ofFn fun (i : Fin n) =>
    match src[i.val]? with
    | some F => if hasExport then F.conv != .internal else !(called.getD i.val false)
    | none => false
  let rec bfs (fuel : Nat) (vis : Array Bool) : Array Bool :=
    match fuel with
    | 0 => vis
    | fuel' + 1 =>
      let vis' := (List.range n).foldl (init := vis) fun acc i =>
        if !(acc.getD i false) then acc
        else match src[i]? with
          | none => acc
          | some F =>
            F.blocks.foldl (init := acc) fun acc blk =>
              let acc := blk.body.foldl (init := acc) fun acc s =>
                match s with
                | .call _ g _ => if h : g < acc.size then acc.set g true else acc
                | _ => acc
              match blk.term with
              | .tail g _ => if h : g < acc.size then acc.set g true else acc
              | _ => acc
      if vis' == vis then vis' else bfs fuel' vis'
  (bfs n init, hasExport)

private def inferProgramHintsCore (l : Layout) (src : Array Lir.Func) : Lir.FunId → FuncHints :=
  let n := l.sourceCount
  let (reachable, hasExport) := reachableFromRoots l src
  let called := hasCallersMask l src
  let initEnvs : Array FuncHints := Array.ofFn fun (i : Fin n) =>
    match src[i.val]? with
    | some F => Array.replicate (freshBase F) {}
    | none => #[]
  let initParams : Array (Array AbsVal) := Array.ofFn fun (i : Fin n) =>
    match src[i.val]? with
    | some F =>
      let isRoot := if hasExport then F.conv != .internal else !(called.getD i.val false)
      Array.replicate F.params.length (if isRoot then AbsVal.topAll else {})
    | none => #[]
  let initRets : Array AbsVal := Array.replicate n {}
  let rec loop (fuel : Nat) (envs : Array FuncHints)
      (fnParams : Array (Array AbsVal)) (fnRets : Array AbsVal) : Array FuncHints :=
    match fuel with
    | 0 => envs
    | fuel' + 1 =>
      let (envs', fnParams', fnRets') :=
        (List.range n).foldl (init := (envs, fnParams, fnRets)) fun (envs, fnParams, fnRets) i =>
          if !(reachable.getD i false) then (envs, fnParams, fnRets)
          else match src[i]? with
          | none => (envs, fnParams, fnRets)
          | some F =>
            let e0 := envs.getD i #[]
            let (e1, fp1, fr1) := analyzeFuncPass l i F e0 fnParams fnRets
            let (e2, fp2, fr2) := analyzeFuncPass l i F e1 fp1 fr1
            let envs := if h : i < envs.size then envs.set i e2 else envs
            (envs, fp2, fr2)
      if envs' == envs && fnParams' == fnParams && fnRets' == fnRets then envs'
      else loop fuel' envs' fnParams' fnRets'
  let finalEnvs := loop 32 initEnvs initParams initRets
  fun f => finalEnvs.getD f #[]

/-- Inter-procedural element-kind inference over all source functions `f < l.sourceCount`.
Depends only on `funcs.extract 0 l.sourceCount` (independent of `main` and runtime funcs). -/
def inferProgramHints (l : Layout) (funcs : Array Lir.Func) : Lir.FunId → FuncHints :=
  inferProgramHintsCore l (funcs.extract 0 l.sourceCount)

/-- Intra-procedural hint inference for a single function `F`. -/
def inferFuncHints (l : Layout) (F : Lir.Func) : FuncHints :=
  let e0 := Array.replicate (freshBase F) {}
  let ps := #[Array.replicate F.params.length AbsVal.topAll]
  let rs := #[({} : AbsVal)]
  let (e1, _, _) := analyzeFuncPass l 0 F e0 ps rs
  let (e2, _, _) := analyzeFuncPass l 0 F e1 ps rs
  let (e3, _, _) := analyzeFuncPass l 0 F e2 ps rs
  e3

def hintGetKinds (hints : FuncHints) (arr : Lir.VReg) : ArrKind × List ArrKind :=
  (getAbs hints arr).arr.toKinds

def hintMutKinds (hints : FuncHints) (arr : Lir.VReg) (val : Lir.Arg) : ArrKind × List ArrKind :=
  ((getAbs hints arr).arr.join (argAbs hints val).val).toKinds

/-! ## Classifying inlinable array-route call statements and pairs -/

inductive ArrSite where
  | inc (dst x : Lir.VReg)
  | dec (dst x : Lir.VReg)
  | alloc (dst : Lir.VReg) (ctorIdx : Nat) (layout : Rt.Rc.CellLayout) (cls : Nat) (args : List Lir.Arg)
  | arrEmpty (dst : Lir.VReg) (cap : Lir.Arg)
  | arrSize (dst arr : Lir.VReg)
  | arrGet (dst arr : Lir.VReg) (idx : Lir.Arg) (k0 : ArrKind) (ks : List ArrKind)
  | arrSet (dst arr : Lir.VReg) (idx val : Lir.Arg) (k0 : ArrKind) (ks : List ArrKind)
  | arrPush (dst arr : Lir.VReg) (val : Lir.Arg) (k0 : ArrKind) (ks : List ArrKind)
  deriving DecidableEq, Repr

inductive ArrPair where
  | arrGetInc (dst incDst arr : Lir.VReg) (idx : Lir.Arg) (k0 : ArrKind) (ks : List ArrKind)
  deriving DecidableEq, Repr

/-- Classify a LIR statement in an array-route source function as an inlinable RC or array
fast-path site, using `hints` to specialize array tag dispatch order. -/
def classify (l : Layout) (hints : FuncHints) (s : Lir.Stmt) : Option ArrSite :=
  match s with
  | .call [dst] f as =>
    if f == l.incWrapper then
      match as with
      | [.v x, .imm _] => some (.inc dst x)
      | _ => none
    else if f == l.decWrapper then
      match as with
      | [.v x] => some (.dec dst x)
      | _ => none
    else if l.allocWrapper 0 ≤ f && f < l.allocWrapper l.ctors.length then
      let idx := f - l.allocWrapper 0
      match l.ctors[idx]? with
      | some c =>
        let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
        match lay.cls? with
        | some cls =>
          if as.length == c.arity && lay.ok && !argsContainVReg dst as then
            some (.alloc dst idx lay cls as)
          else none
        | none => none
      | none => none
    else if f == arrOpWrapperId l 0 then
      match as with
      | [cap] => some (.arrEmpty dst cap)
      | _ => none
    else if f == arrOpWrapperId l 2 then
      match as with
      | [.v arr] => some (.arrSize dst arr)
      | _ => none
    else if f == arrOpWrapperId l 3 then
      match as with
      | [.v arr, idx] =>
        let (k0, ks) := hintGetKinds hints arr
        some (.arrGet dst arr idx k0 ks)
      | _ => none
    else if f == arrOpWrapperId l 4 then
      match as with
      | [.v arr, idx, val] =>
        let (k0, ks) := hintMutKinds hints arr val
        some (.arrSet dst arr idx val k0 ks)
      | _ => none
    else if f == arrOpWrapperId l 5 then
      match as with
      | [.v arr, val] =>
        let (k0, ks) := hintMutKinds hints arr val
        some (.arrPush dst arr val k0 ks)
      | _ => none
    else none
  | _ => none

/-- Peephole classifier for adjacent `arrGet dst arr idx` + `inc incDst dst`: skips the
redundant immediate tag check & `inc` on packed `.w8`/`.w32` loads. -/
def classifyPair (l : Layout) (hints : FuncHints) (s1 s2 : Lir.Stmt) : Option ArrPair :=
  match classify l hints s1, classify l hints s2 with
  | some (.arrGet dst arr idx k0 ks), some (.inc incDst x) =>
    if x == dst && incDst != dst then
      some (.arrGetInc dst incDst arr idx k0 ks)
    else none
  | _, _ => none

def getIncKindBlocks : ArrKind → Nat
  | .u8 => 2
  | .u32 => 2
  | .boxed => 6

def getIncDispatchBlocks : List ArrKind → Nat
  | [] => 0
  | k :: rest => getIncKindBlocks k + getIncDispatchBlocks rest

def pushKindBlocks : ArrKind → Nat
  | .u8 => 5
  | .u32 => 5
  | .boxed => 4

def pushDispatchBlocks : List ArrKind → Nat
  | [] => 0
  | k :: rest => pushKindBlocks k + pushDispatchBlocks rest

def siteExtra : ArrSite → Nat
  | .inc .. => 5
  | .dec .. => 5
  | .alloc .. => 6
  | .arrEmpty .. => 0
  | .arrSize .. => 2
  | .arrGet _ _ _ _ ks => 6 + 2 * ks.length
  | .arrSet _ _ _ _ _ ks => 8 + 4 * ks.length
  | .arrPush _ _ _ k0 ks => 2 + pushDispatchBlocks (k0 :: ks)

def pairExtra : ArrPair → Nat
  | .arrGetInc _ _ _ _ k0 ks => 4 + getIncDispatchBlocks (k0 :: ks)

def siteTemps : ArrSite → Nat
  | .inc .. => 2
  | .dec .. => 2
  | .alloc .. => 5
  | .arrEmpty .. => 1
  | .arrSize .. => 3
  | .arrGet _ _ _ _ ks => 7 + 3 * ks.length
  | .arrSet _ _ _ _ _ ks => 8 + 3 * ks.length
  | .arrPush _ _ _ _ ks => 9 + 6 * ks.length

def pairTemps : ArrPair → Nat
  | .arrGetInc _ _ _ _ _ ks => 8 + 3 * ks.length

def stmtExtra (l : Layout) (hints : FuncHints) (s : Lir.Stmt) : Nat :=
  match classify l hints s with
  | none => 0
  | some site => siteExtra site

def stmtsExtra (l : Layout) (hints : FuncHints) : List Lir.Stmt → Nat
  | [] => 0
  | s1 :: s2 :: rest =>
    match classifyPair l hints s1 s2 with
    | some fp => pairExtra fp + stmtsExtra l hints rest
    | none => stmtExtra l hints s1 + stmtsExtra l hints (s2 :: rest)
  | [s] => stmtExtra l hints s

def blockExtra (l : Layout) (hints : FuncHints) (b : Lir.Block) : Nat :=
  stmtsExtra l hints b.body.toList

def stmtTemps (l : Layout) (hints : FuncHints) (s : Lir.Stmt) : Nat :=
  match classify l hints s with
  | none => 0
  | some site => siteTemps site

def stmtsTemps (l : Layout) (hints : FuncHints) : List Lir.Stmt → Nat
  | [] => 0
  | s1 :: s2 :: rest =>
    match classifyPair l hints s1 s2 with
    | some fp => pairTemps fp + stmtsTemps l hints rest
    | none => stmtTemps l hints s1 + stmtsTemps l hints (s2 :: rest)
  | [s] => stmtTemps l hints s

def blockTemps (l : Layout) (hints : FuncHints) (b : Lir.Block) : Nat :=
  stmtsTemps l hints b.body.toList

/-- New entry label of original block `i` in `F`. -/
def newLabel (l : Layout) (hints : FuncHints) (F : Lir.Func) (i : Nat) : Nat :=
  i + ((F.blocks.toList.map (blockExtra l hints)).take i).sum

/-! ## Expanding specialized dispatch chains, statements, and pairs -/

def elemAddrK (k : Rt.Rc.Array.ElemKind) (arr idx : Lir.VReg) : Lir.Addr :=
  { base := some (.v arr), index := some (idx, k.scale), disp := 24 }

def elemAddr (arr idx : Lir.VReg) : Lir.Addr :=
  elemAddrK .boxed arr idx

/-- Emit a single-kind check + fast block pair (`2` blocks, `3` temps) for `arrGet`. -/
def mkGetKindBlocks (arr t0 tTag : Lir.VReg) (cold : Bool) (pre : Array Lir.Stmt)
    (cur tmp : Nat) (nextLbl joinLbl : Lir.Label) (k : ArrKind) : List Lir.Block :=
  let bCheck : Lir.Block :=
    { body := pre
      term := .br .ne .w64 (.v tTag) (.imm k.tagWord) ⟨nextLbl, []⟩ ⟨cur + 1, []⟩
      cold }
  let bFast : Lir.Block :=
    match k with
    | .u8 =>
      { body := #[
          Lir.Stmt.assign tmp (.load .w8 .zero (elemAddrK (.packed .w8) arr t0)),
          Lir.Stmt.assign (tmp + 1) (.bin .shl .w64 (.v tmp) (.imm 1)),
          Lir.Stmt.assign (tmp + 2) (.bin .or .w64 (.v (tmp + 1)) (.imm 1))]
        term := .jump ⟨joinLbl, [.v (tmp + 2)]⟩
        cold }
    | .u32 =>
      { body := #[
          Lir.Stmt.assign tmp (.load .w32 .zero (elemAddrK (.packed .w32) arr t0)),
          Lir.Stmt.assign (tmp + 1) (.bin .shl .w64 (.v tmp) (.imm 1)),
          Lir.Stmt.assign (tmp + 2) (.bin .or .w64 (.v (tmp + 1)) (.imm 1))]
        term := .jump ⟨joinLbl, [.v (tmp + 2)]⟩
        cold }
    | .boxed =>
      { body := #[Lir.Stmt.assign tmp (.load .w64 .zero (elemAddr arr t0))]
        term := .jump ⟨joinLbl, [.v tmp]⟩
        cold }
  [bCheck, bFast]

/-- Emit the ordered dispatch chain for `arrGet` (`2 * ks.length` blocks). -/
def mkGetDispatch (arr t0 tTag : Lir.VReg) (cold : Bool) (joinLbl : Lir.Label)
    (pre : Array Lir.Stmt) (cur tmp : Nat) : List ArrKind → List Lir.Block
  | [] => []
  | k :: rest =>
    let nextLbl := cur + 2
    mkGetKindBlocks arr t0 tTag cold pre cur tmp nextLbl joinLbl k ++
      mkGetDispatch arr t0 tTag cold joinLbl #[] nextLbl (tmp + 3) rest

/-- Emit a single-kind check + fast block(s) for fused `arrGet + inc` (`getIncKindBlocks k` blocks,
`3` temps). Packed `.u8`/`.u32` jump directly to `joinLbl` with zero `inc` overhead. -/
def mkGetIncKindBlocks (arr t0 tTag : Lir.VReg) (cold : Bool) (pre : Array Lir.Stmt)
    (cur tmp : Nat) (nextLbl joinLbl : Lir.Label) (k : ArrKind) : List Lir.Block :=
  let bCheck : Lir.Block :=
    { body := pre
      term := .br .ne .w64 (.v tTag) (.imm k.tagWord) ⟨nextLbl, []⟩ ⟨cur + 1, []⟩
      cold }
  match k with
  | .u8 =>
    let bFast : Lir.Block :=
      { body := #[
          Lir.Stmt.assign tmp (.load .w8 .zero (elemAddrK (.packed .w8) arr t0)),
          Lir.Stmt.assign (tmp + 1) (.bin .shl .w64 (.v tmp) (.imm 1)),
          Lir.Stmt.assign (tmp + 2) (.bin .or .w64 (.v (tmp + 1)) (.imm 1))]
        term := .jump ⟨joinLbl, [.v (tmp + 2)]⟩
        cold }
    [bCheck, bFast]
  | .u32 =>
    let bFast : Lir.Block :=
      { body := #[
          Lir.Stmt.assign tmp (.load .w32 .zero (elemAddrK (.packed .w32) arr t0)),
          Lir.Stmt.assign (tmp + 1) (.bin .shl .w64 (.v tmp) (.imm 1)),
          Lir.Stmt.assign (tmp + 2) (.bin .or .w64 (.v (tmp + 1)) (.imm 1))]
        term := .jump ⟨joinLbl, [.v (tmp + 2)]⟩
        cold }
    [bCheck, bFast]
  | .boxed =>
    let maxMinus1 := UInt64.ofNat (Rt.Rc.maxCount - 1)
    let bLoad : Lir.Block :=
      { body := #[Lir.Stmt.assign tmp (.load .w64 .zero (elemAddr arr t0))]
        term := .br .tnz .w64 (.v tmp) (.imm 1) ⟨joinLbl, [.v tmp]⟩ ⟨cur + 2, []⟩
        cold }
    let bRc : Lir.Block :=
      { body := #[Lir.Stmt.assign (tmp + 1) (.load .w32 .zero (cellAddr tmp 4))]
        term := .br .ult .w32 (.v (tmp + 1)) (.imm maxMinus1) ⟨cur + 3, []⟩ ⟨cur + 4, []⟩
        cold }
    let bInc : Lir.Block :=
      { body := #[
          Lir.Stmt.assign (tmp + 2) (.bin .add .w32 (.v (tmp + 1)) (.imm 1)),
          Lir.Stmt.store .w32 (cellAddr tmp 4) (.v (tmp + 2))]
        term := .jump ⟨joinLbl, [.v tmp]⟩
        cold }
    let bOvf : Lir.Block :=
      { body := #[]
        term := .br .eq .w32 (.v (tmp + 1)) (.imm maxMinus1) ⟨cur + 5, []⟩ ⟨joinLbl, [.v tmp]⟩
        cold := true }
    let bFail : Lir.Block :=
      { body := #[]
        term := .fail .heap
        cold := true }
    [bCheck, bLoad, bRc, bInc, bOvf, bFail]

/-- Emit the ordered dispatch chain for fused `arrGet + inc`. -/
def mkGetIncDispatch (arr t0 tTag : Lir.VReg) (cold : Bool) (joinLbl : Lir.Label)
    (pre : Array Lir.Stmt) (cur tmp : Nat) : List ArrKind → List Lir.Block
  | [] => []
  | k :: rest =>
    let nextLbl := cur + getIncKindBlocks k
    mkGetIncKindBlocks arr t0 tTag cold pre cur tmp nextLbl joinLbl k ++
      mkGetIncDispatch arr t0 tTag cold joinLbl #[] nextLbl (tmp + 3) rest

/-- Emit a single-kind check + fast blocks (`4` blocks, `3` temps) for `arrSet`. -/
def mkSetKindBlocks (l : Layout) (arr t0 tVal tTag : Lir.VReg) (cold : Bool) (pre : Array Lir.Stmt)
    (cur tmp : Nat) (nextLbl slowLbl joinLbl : Lir.Label) (k : ArrKind) : List Lir.Block :=
  let bCheck : Lir.Block :=
    { body := pre
      term := .br .ne .w64 (.v tTag) (.imm k.tagWord) ⟨nextLbl, []⟩ ⟨cur + 1, []⟩
      cold }
  match k with
  | .u8 | .u32 =>
    let bChk : Lir.Block :=
      { body := #[Lir.Stmt.assign tmp (.bin .and .w64 (.v tVal) (.imm k.fitMask))]
        term := .br .ne .w64 (.v tmp) (.imm 1) ⟨slowLbl, []⟩ ⟨cur + 2, []⟩
        cold }
    let bRc : Lir.Block :=
      { body := #[Lir.Stmt.assign (tmp + 1) (.load .w32 .zero (cellAddr arr 4))]
        term := .br .ne .w32 (.v (tmp + 1)) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 3, []⟩
        cold }
    let bStore : Lir.Block :=
      { body := #[
          Lir.Stmt.assign (tmp + 2) (.bin .shr .w64 (.v tVal) (.imm 1)),
          Lir.Stmt.store k.width (elemAddrK k.toElemKind arr t0) (.v (tmp + 2))]
        term := .jump ⟨joinLbl, [.v arr]⟩
        cold }
    [bCheck, bChk, bRc, bStore]
  | .boxed =>
    let bRc : Lir.Block :=
      { body := #[Lir.Stmt.assign tmp (.load .w32 .zero (cellAddr arr 4))]
        term := .br .ne .w32 (.v tmp) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 2, []⟩
        cold }
    let bStore : Lir.Block :=
      { body := #[
          Lir.Stmt.assign (tmp + 1) (.load .w64 .zero (elemAddr arr t0)),
          Lir.Stmt.store .w64 (elemAddr arr t0) (.v tVal)]
        term := .br .tnz .w64 (.v (tmp + 1)) (.imm 1) ⟨joinLbl, [.v arr]⟩ ⟨cur + 3, []⟩
        cold }
    let bDec : Lir.Block :=
      { body := #[Lir.Stmt.call [] l.decProc [.v (tmp + 1)]]
        term := .jump ⟨joinLbl, [.v arr]⟩
        cold := true }
    [bCheck, bRc, bStore, bDec]

/-- Emit the ordered dispatch chain for `arrSet` (`4 * ks.length` blocks). -/
def mkSetDispatch (l : Layout) (arr t0 tVal tTag : Lir.VReg) (cold : Bool)
    (slowLbl joinLbl : Lir.Label) (pre : Array Lir.Stmt) (cur tmp : Nat) :
    List ArrKind → List Lir.Block
  | [] => []
  | k :: rest =>
    let nextLbl := cur + 4
    mkSetKindBlocks l arr t0 tVal tTag cold pre cur tmp nextLbl slowLbl joinLbl k ++
      mkSetDispatch l arr t0 tVal tTag cold slowLbl joinLbl #[] nextLbl (tmp + 3) rest

/-- Emit a single-kind check + fast blocks (`pushKindBlocks k` blocks, `6` temps) for `arrPush`. -/
def mkPushKindBlocks (arr tVal tTag : Lir.VReg) (cold : Bool) (pre : Array Lir.Stmt)
    (cur tmp : Nat) (nextLbl slowLbl joinLbl : Lir.Label) (k : ArrKind) : List Lir.Block :=
  let bCheck : Lir.Block :=
    { body := pre
      term := .br .ne .w64 (.v tTag) (.imm k.tagWord) ⟨nextLbl, []⟩ ⟨cur + 1, []⟩
      cold }
  match k with
  | .u8 | .u32 =>
    let tChk := tmp
    let tSz := tmp + 1
    let tCap := tmp + 2
    let tRc := tmp + 3
    let tRaw := tmp + 4
    let tNewSz := tmp + 5
    let bChk : Lir.Block :=
      { body := #[Lir.Stmt.assign tChk (.bin .and .w64 (.v tVal) (.imm k.fitMask))]
        term := .br .ne .w64 (.v tChk) (.imm 1) ⟨slowLbl, []⟩ ⟨cur + 2, []⟩
        cold }
    let bRc : Lir.Block :=
      { body := #[
          Lir.Stmt.assign tSz (.load .w64 .zero (cellAddr arr 8)),
          Lir.Stmt.assign tCap (.load .w64 .zero (cellAddr arr 16)),
          Lir.Stmt.assign tRc (.load .w32 .zero (cellAddr arr 4))]
        term := .br .ne .w32 (.v tRc) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 3, []⟩
        cold }
    let bCap : Lir.Block :=
      { body := #[]
        term := .br .uge .w64 (.v tSz) (.v tCap) ⟨slowLbl, []⟩ ⟨cur + 4, []⟩
        cold }
    let bStore : Lir.Block :=
      { body := #[
          Lir.Stmt.assign tRaw (.bin .shr .w64 (.v tVal) (.imm 1)),
          Lir.Stmt.store k.width (elemAddrK k.toElemKind arr tSz) (.v tRaw),
          Lir.Stmt.assign tNewSz (.bin .add .w64 (.v tSz) (.imm 1)),
          Lir.Stmt.store .w64 (cellAddr arr 8) (.v tNewSz)]
        term := .jump ⟨joinLbl, [.v arr]⟩
        cold }
    [bCheck, bChk, bRc, bCap, bStore]
  | .boxed =>
    let tSz := tmp
    let tCap := tmp + 1
    let tRc := tmp + 2
    let tNewSz := tmp + 3
    let bRc : Lir.Block :=
      { body := #[
          Lir.Stmt.assign tSz (.load .w64 .zero (cellAddr arr 8)),
          Lir.Stmt.assign tCap (.load .w64 .zero (cellAddr arr 16)),
          Lir.Stmt.assign tRc (.load .w32 .zero (cellAddr arr 4))]
        term := .br .ne .w32 (.v tRc) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 2, []⟩
        cold }
    let bCap : Lir.Block :=
      { body := #[]
        term := .br .uge .w64 (.v tSz) (.v tCap) ⟨slowLbl, []⟩ ⟨cur + 3, []⟩
        cold }
    let bStore : Lir.Block :=
      { body := #[
          Lir.Stmt.store .w64 (elemAddr arr tSz) (.v tVal),
          Lir.Stmt.assign tNewSz (.bin .add .w64 (.v tSz) (.imm 1)),
          Lir.Stmt.store .w64 (cellAddr arr 8) (.v tNewSz)]
        term := .jump ⟨joinLbl, [.v arr]⟩
        cold }
    [bCheck, bRc, bCap, bStore]

/-- Emit the ordered dispatch chain for `arrPush`. -/
def mkPushDispatch (arr tVal tTag : Lir.VReg) (cold : Bool)
    (slowLbl joinLbl : Lir.Label) (pre : Array Lir.Stmt) (cur tmp : Nat) :
    List ArrKind → List Lir.Block
  | [] => []
  | k :: rest =>
    let nextLbl := cur + pushKindBlocks k
    mkPushKindBlocks arr tVal tTag cold pre cur tmp nextLbl slowLbl joinLbl k ++
      mkPushDispatch arr tVal tTag cold slowLbl joinLbl #[] nextLbl (tmp + 6) rest

/-- Expand one statement into emitted closed blocks plus updated open-block state
`(prefixBlocks, cur', nextTmp', params', acc')`. -/
def stepSingle (l : Layout) (hints : FuncHints) (cold : Bool) (s : Lir.Stmt)
    (cur : Lir.Label) (nextTmp : Lir.VReg) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    List Lir.Block × Lir.Label × Lir.VReg × List Lir.VReg × List Lir.Stmt :=
  match classify l hints s with
  | none => ([], cur, nextTmp, params, s :: acc)
  | some (.inc dst x) =>
    let t0 := nextTmp
    let t1 := nextTmp + 1
    let joinLbl := cur + 5
    let maxMinus1 := UInt64.ofNat (Rt.Rc.maxCount - 1)
    let b0 : Lir.Block :=
      { params, body := acc.reverse.toArray
        term := .br .tnz .w64 (.v x) (.imm 1) ⟨joinLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign t0 (.load .w32 .zero (cellAddr x 4))]
        term := .br .ult .w32 (.v t0) (.imm maxMinus1) ⟨cur + 2, []⟩ ⟨cur + 3, []⟩
        cold }
    let b2 : Lir.Block :=
      { body := #[Lir.Stmt.assign t1 (.bin .add .w32 (.v t0) (.imm 1)),
          Lir.Stmt.store .w32 (cellAddr x 4) (.v t1)]
        term := .jump ⟨joinLbl, []⟩
        cold }
    let b3 : Lir.Block :=
      { body := #[]
        term := .br .eq .w32 (.v t0) (.imm maxMinus1) ⟨cur + 4, []⟩ ⟨joinLbl, []⟩
        cold := true }
    let b4 : Lir.Block :=
      { body := #[]
        term := .fail .heap
        cold := true }
    ([b0, b1, b2, b3, b4], joinLbl, nextTmp + 2, [], [Lir.Stmt.assign dst (.arg (.imm 1))])
  | some (.dec dst x) =>
    let t0 := nextTmp
    let t1 := nextTmp + 1
    let joinLbl := cur + 5
    let b0 : Lir.Block :=
      { params, body := acc.reverse.toArray
        term := .br .tnz .w64 (.v x) (.imm 1) ⟨joinLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign t0 (.load .w32 .zero (cellAddr x 4))]
        term := .br .sle .w32 (.v t0) (.imm 0) ⟨cur + 3, []⟩ ⟨cur + 2, []⟩
        cold }
    let b2 : Lir.Block :=
      { body := #[Lir.Stmt.assign t1 (.bin .sub .w32 (.v t0) (.imm 1)),
          Lir.Stmt.store .w32 (cellAddr x 4) (.v t1)]
        term := .jump ⟨joinLbl, []⟩
        cold }
    let b3 : Lir.Block :=
      { body := #[]
        term := .br .eq .w32 (.v t0) (.imm 0) ⟨cur + 4, []⟩ ⟨joinLbl, []⟩
        cold := true }
    let b4 : Lir.Block :=
      { body := #[Lir.Stmt.call [] l.decProc [.v x]]
        term := .jump ⟨joinLbl, []⟩
        cold := true }
    ([b0, b1, b2, b3, b4], joinLbl, nextTmp + 2, [], [Lir.Stmt.assign dst (.arg (.imm 1))])
  | some (.alloc dst _ lay cls args) =>
    let t0 := nextTmp
    let t1 := nextTmp + 1
    let t2 := nextTmp + 2
    let t3 := nextTmp + 3
    let t4 := nextTmp + 4
    let pubLbl := cur + 6
    let headOff := Int.ofNat (8 * cls)
    let bytes := UInt64.ofNat (Rt.Rc.classBytes cls)
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    let b0 : Lir.Block :=
      { params
        body := (Lir.Stmt.assign t0 (.load .w64 .zero (ctxAddr headOff)) :: acc).reverse.toArray
        term := .br .eq .w64 (.v t0) (.imm 0) ⟨cur + 2, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr t0)),
          Lir.Stmt.store .w64 (ctxAddr headOff) (.v t1)]
        term := .jump ⟨pubLbl, [.v t0]⟩
        cold }
    let b2 : Lir.Block :=
      { body := #[Lir.Stmt.assign t2 (.load .w64 .zero (ctxAddr Rt.bumpOff)),
          Lir.Stmt.assign t3 (.load .w64 .zero (ctxAddr Rt.limitOff))]
        term := .brOvf .addC t4 (.v t2) (.imm bytes) ⟨cur + 3, []⟩ ⟨cur + 5, []⟩
        cold := true }
    let b3 : Lir.Block :=
      { body := #[]
        term := .br .ule .w64 (.v t4) (.v t3) ⟨cur + 4, []⟩ ⟨cur + 5, []⟩
        cold := true }
    let b4 : Lir.Block :=
      { body := #[Lir.Stmt.store .w64 (ctxAddr Rt.bumpOff) (.v t4)]
        term := .jump ⟨pubLbl, [.v t2]⟩
        cold := true }
    let b5 : Lir.Block :=
      { body := #[]
        term := .fail .heap
        cold := true }
    let pubInit := Lir.Stmt.store .w64 (cellAddr dst) (.imm hdr) :: mkFieldStores dst 0 args
    ([b0, b1, b2, b3, b4, b5], pubLbl, nextTmp + 5, [dst], pubInit.reverse)
  | some (.arrEmpty dst cap) =>
    let t0 := nextTmp
    ([], cur, nextTmp + 1, params,
      Lir.Stmt.assign dst (.arg (.imm 1)) :: Lir.Stmt.assign t0 (.arg cap) :: acc)
  | some (.arrSize dst arr) =>
    let t0 := nextTmp
    let t1 := nextTmp + 1
    let t2 := nextTmp + 2
    let joinLbl := cur + 2
    let b0 : Lir.Block :=
      { params, body := acc.reverse.toArray
        term := .br .tnz .w64 (.v arr) (.imm 1) ⟨joinLbl, [.imm 1]⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[
          Lir.Stmt.assign t0 (.load .w64 .zero (cellAddr arr 8)),
          Lir.Stmt.assign t1 (.bin .shl .w64 (.v t0) (.imm 1)),
          Lir.Stmt.assign t2 (.bin .or .w64 (.v t1) (.imm 1))]
        term := .jump ⟨joinLbl, [.v t2]⟩
        cold }
    ([b0, b1], joinLbl, nextTmp + 3, [dst], [])
  | some (.arrGet dst arr idx k0 ks) =>
    let t0 := nextTmp
    let t1 := nextTmp + 1
    let tTag := nextTmp + 2
    let tRes := nextTmp + 3
    let dispLen := 2 + 2 * ks.length
    let slowLbl := cur + 2 + dispLen
    let trapLbl := slowLbl + 1
    let joinLbl := trapLbl + 1
    let b0 : Lir.Block :=
      { params, body := (Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray
        term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr arr 8))]
        term := .br .uge .w64 (.v t0) (.v t1) ⟨trapLbl, []⟩ ⟨cur + 2, []⟩
        cold }
    let disp := mkGetDispatch arr t0 tTag cold joinLbl
      #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))]
      (cur + 2) (nextTmp + 4) (k0 :: ks)
    let bSlow : Lir.Block :=
      { body := #[Lir.Stmt.call [tRes] (arrOpWrapperId l 3) [.v arr, idx]]
        term := .jump ⟨joinLbl, [.v tRes]⟩
        cold := true }
    let bTrap : Lir.Block :=
      { body := #[]
        term := .trap
        cold := true }
    ([b0, b1] ++ disp ++ [bSlow, bTrap], joinLbl, nextTmp + 7 + 3 * ks.length, [dst], [])
  | some (.arrSet dst arr idx val k0 ks) =>
    let t0 := nextTmp
    let tVal := nextTmp + 1
    let t1 := nextTmp + 2
    let tTag := nextTmp + 3
    let tRes := nextTmp + 4
    let dispLen := 4 + 4 * ks.length
    let slowLbl := cur + 2 + dispLen
    let trapLbl := slowLbl + 1
    let joinLbl := trapLbl + 1
    let b0 : Lir.Block :=
      { params
        body := (Lir.Stmt.assign tVal (.arg val) ::
          Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray
        term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr arr 8))]
        term := .br .uge .w64 (.v t0) (.v t1) ⟨trapLbl, []⟩ ⟨cur + 2, []⟩
        cold }
    let disp := mkSetDispatch l arr t0 tVal tTag cold slowLbl joinLbl
      #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))]
      (cur + 2) (nextTmp + 5) (k0 :: ks)
    let bSlow : Lir.Block :=
      { body := #[Lir.Stmt.call [tRes] (arrOpWrapperId l 4) [.v arr, idx, .v tVal]]
        term := .jump ⟨joinLbl, [.v tRes]⟩
        cold := true }
    let bTrap : Lir.Block :=
      { body := #[]
        term := .trap
        cold := true }
    ([b0, b1] ++ disp ++ [bSlow, bTrap], joinLbl, nextTmp + 8 + 3 * ks.length, [dst], [])
  | some (.arrPush dst arr val k0 ks) =>
    let tVal := nextTmp
    let tTag := nextTmp + 1
    let tRes := nextTmp + 2
    let dispLen := pushDispatchBlocks (k0 :: ks)
    let slowLbl := cur + 1 + dispLen
    let joinLbl := slowLbl + 1
    let b0 : Lir.Block :=
      { params
        body := (Lir.Stmt.assign tVal (.arg val) :: acc).reverse.toArray
        term := .br .tnz .w64 (.v arr) (.imm 1) ⟨slowLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let disp := mkPushDispatch arr tVal tTag cold slowLbl joinLbl
      #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))]
      (cur + 1) (nextTmp + 3) (k0 :: ks)
    let bSlow : Lir.Block :=
      { body := #[Lir.Stmt.call [tRes] (arrOpWrapperId l 5) [.v arr, .v tVal]]
        term := .jump ⟨joinLbl, [.v tRes]⟩
        cold := true }
    ([b0] ++ disp ++ [bSlow], joinLbl, nextTmp + 9 + 6 * ks.length, [dst], [])

/-- Expand a fused statement pair (`arrGet + inc`). -/
def stepPair (l : Layout) (cold : Bool) (fp : ArrPair) (cur : Lir.Label) (nextTmp : Lir.VReg)
    (params : List Lir.VReg) (acc : List Lir.Stmt) :
    List Lir.Block × Lir.Label × Lir.VReg × List Lir.VReg × List Lir.Stmt :=
  match fp with
  | .arrGetInc dst incDst arr idx k0 ks =>
    let t0 := nextTmp
    let t1 := nextTmp + 1
    let tTag := nextTmp + 2
    let tRes := nextTmp + 3
    let tInc := nextTmp + 4
    let dispLen := getIncDispatchBlocks (k0 :: ks)
    let slowLbl := cur + 2 + dispLen
    let trapLbl := slowLbl + 1
    let joinLbl := trapLbl + 1
    let b0 : Lir.Block :=
      { params, body := (Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray
        term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨cur + 1, []⟩
        cold }
    let b1 : Lir.Block :=
      { body := #[Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr arr 8))]
        term := .br .uge .w64 (.v t0) (.v t1) ⟨trapLbl, []⟩ ⟨cur + 2, []⟩
        cold }
    let disp := mkGetIncDispatch arr t0 tTag cold joinLbl
      #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))]
      (cur + 2) (nextTmp + 5) (k0 :: ks)
    let bSlow : Lir.Block :=
      { body := #[
          Lir.Stmt.call [tRes] (arrOpWrapperId l 3) [.v arr, idx],
          Lir.Stmt.call [tInc] l.incWrapper [.v tRes, .imm 1]]
        term := .jump ⟨joinLbl, [.v tRes]⟩
        cold := true }
    let bTrap : Lir.Block :=
      { body := #[]
        term := .trap
        cold := true }
    ([b0, b1] ++ disp ++ [bSlow, bTrap], joinLbl, nextTmp + 8 + 3 * ks.length,
      [dst], [Lir.Stmt.assign incDst (.arg (.imm 1))])

def expandStmts (l : Layout) (hints : FuncHints) (rel : Lir.Label → Lir.Label) (term : Lir.Term)
    (cold : Bool) (stmts : List Lir.Stmt) (cur : Lir.Label) (nextTmp : Lir.VReg)
    (params : List Lir.VReg) (acc : List Lir.Stmt) : List Lir.Block × Lir.VReg :=
  match stmts with
  | [] =>
    ([{ params, body := acc.reverse.toArray, term := relabelTerm rel term, cold }], nextTmp)
  | s1 :: s2 :: rest =>
    match classifyPair l hints s1 s2 with
    | some fp =>
      let (pre, cur', nextTmp', params', acc') := stepPair l cold fp cur nextTmp params acc
      let (tail, finalTmp) := expandStmts l hints rel term cold rest cur' nextTmp' params' acc'
      (pre ++ tail, finalTmp)
    | none =>
      let (pre, cur', nextTmp', params', acc') := stepSingle l hints cold s1 cur nextTmp params acc
      let (tail, finalTmp) := expandStmts l hints rel term cold (s2 :: rest) cur' nextTmp' params' acc'
      (pre ++ tail, finalTmp)
  | [s] =>
    let (pre, cur', nextTmp', params', acc') := stepSingle l hints cold s cur nextTmp params acc
    let (tail, finalTmp) := expandStmts l hints rel term cold [] cur' nextTmp' params' acc'
    (pre ++ tail, finalTmp)

def expandBlock (l : Layout) (hints : FuncHints) (rel : Lir.Label → Lir.Label)
    (cur : Lir.Label) (nextTmp : Lir.VReg) (b : Lir.Block) : List Lir.Block × Lir.VReg :=
  expandStmts l hints rel b.term b.cold b.body.toList cur nextTmp b.params []

def expandBlocks (l : Layout) (hints : FuncHints) (rel : Lir.Label → Lir.Label) :
    List Lir.Block → Lir.Label → Lir.VReg → List Lir.Block
  | [], _, _ => []
  | b :: bs, cur, nextTmp =>
    let (emitted, nextTmp') := expandBlock l hints rel cur nextTmp b
    emitted ++ expandBlocks l hints rel bs (cur + 1 + blockExtra l hints b) nextTmp'

/-- Inline all RC and array fast paths in one LIR function using explicit `hints`. -/
def inlineFuncWith (l : Layout) (hints : FuncHints) (F : Lir.Func) : Lir.Func :=
  let rel := newLabel l hints F
  { F with blocks := (expandBlocks l hints rel F.blocks.toList 0 (freshBase F)).toArray }

/-- Inline all RC and array fast paths in one LIR function using intra-procedural hints. -/
def inlineFunc (l : Layout) (F : Lir.Func) : Lir.Func :=
  inlineFuncWith l (inferFuncHints l F) F

/-- Inline RC and array fast paths in all source functions (`f < l.sourceCount`) using
explicit per-function hints, leaving all runtime wrappers and procedures (`f ≥ l.sourceCount`)
untouched. -/
def inlineProgramWith (l : Layout) (hints : Lir.FunId → FuncHints) (p : Lir.Program) : Lir.Program :=
  { p with
    funcs := p.funcs.mapIdx fun i F =>
      if i < l.sourceCount then inlineFuncWith l (hints i) F else F }

@[simp] theorem inlineProgramWith_funcs_size (l : Layout) (hints : Lir.FunId → FuncHints)
    (p : Lir.Program) : (inlineProgramWith l hints p).funcs.size = p.funcs.size := by
  simp [inlineProgramWith]

/-- Inline RC and array fast paths in all source functions (`f < l.sourceCount`) using
inter-procedural element-kind inference, leaving all runtime wrappers and procedures untouched. -/
def inlineProgram (l : Layout) (p : Lir.Program) : Lir.Program :=
  inlineProgramWith l (inferProgramHints l p.funcs) p

/-- Certified RC array native lowering with inline RC and array fast paths (`inc`, `dec`,
`alloc`, `Array.empty`, `Array.size`, element-kind-specialized `Array.get`/`Array.set`/
`Array.push`, and fused `arrGet + inc`) applied right before `splitCriticalEdges`. -/
def lowerNative (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except String Rt.Lowered := do
  unless checkScopedProgram F bodies P borrows uniqs do
    throw "unchecked RC Cfg candidate"
  unless P.raw.vars.toList.isEmpty && P.raw.rets.isEmpty do
    throw "certified RC array lowering requires tagged registers (empty raw layout)"
  unless !P.base.ctors.any (·.key == .arr) do
    throw "constructor table must not contain the reserved array key"
  unless P.base.known.natZero != some .arr && P.base.known.natSucc != some .arr do
    throw "known Nat constructors must not use the reserved array key"
  unless ll.ok do
    throw "list layout tags exceed physical header"
  unless (!F.hasToList && (Fir.listCtors P.base.ctors P.base.known).isNone) ||
      listLayoutMatches P.base.ctors P.base.known ll do
    throw "list constructor pins must match list layout when toList or pinned List is used"
  (Rt.checkSwitches P.base).mapError (·.render)
  let some main := P.base.exports.head? | throw "no exports"
  let l : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  unless l.ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) do
    throw "constructor table has a layout the counted heap does not allocate"
  let pairs ← consumeAll P
  let consumed : Cfg.Program := { P.base with funs := Src.NatMap.ofList pairs }
  let named := P.base.exports.zipIdx.map fun (f, i) =>
    (f, Rt.Lower.symbolOf ((config.names[i]?).getD s!"root{i}"))
  let roots := named.map fun (f, symbol) => (f, (named.lookup f).getD symbol)
  let tables : Rt.Lower.Tables :=
    { Rt.Lower.tables consumed with natPow := l.init + 1, natGcd := l.init + 2 }
  let funcs ← (Rt.Lower.functions tables consumed roots (List.range P.base.size)).mapError
    Rt.Error.render
  let program : Lir.Program := (inlineProgram l (rawProgram l funcs main ll)).splitCriticalEdges
  program.check
  return {
    program
    init := l.init
    natPow := l.init + 1
    natGcd := l.init + 2
    roots }

/-- Public wrapper around `ArrayInline.lowerNative` installing `cx_drop` (`Gen.decArr`). -/
def lowerPublic (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except String Public.Lowered := do
  let original ← lowerNative config F bodies P borrows uniqs ll
  let layout : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let drop := original.program.funcs.size
  let program : Lir.Program :=
    { original.program with funcs := original.program.funcs.push (Public.dropWrapper layout.decProc) }
  program.check
  return { runtime := { original with program }, drop }

end IxCC.Cfg.Rc.ArrayInline
