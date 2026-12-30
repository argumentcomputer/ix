import IxCC.Cfg.Rc.NatCells
import IxCC.Own.Plain.AlphaRename
import IxCC.Own.Plain.NatDemand
import IxCC.Own.Plain.Check

/-! # Explicit word boxing and big literals under cells (`IxCC.Cfg.Rc.NatCells.Box`)

An untrusted producer step of the cells route, run on the optimized `Fir` program before the
ownership analysis. Under `NatCells.cellsLayout` a word-defined register (`WordDefs`) holds a raw
64-bit word, and the source holds a literal below `2^64` there. A tagged position holds a natural
from `2^63` on only as a cell, which the model holds as a counted `.loc` unless the value is a
program literal. So every tagged use of a word-defined register gets an explicit coercion
`y := UInt64.toNat x`: the model places its result with `placeNat`, and the lowering builds the
matching counted cell. Every store into a `.packed .w64` array of a value that is neither a word
source nor certified below `2^64` gets the inverse `y := UInt64.ofNat v`, a word result that the
array stores raw. Both coercions are the identity on every value the shape certificate admits
there (a natural below `2^64`).

A natural literal from `2^63` on (`bigLit`) at a position the cells lowering may coerce tagged
gets `y := n + 0` (`litRhs`, by `litCode`): the model places that sum with `placeNat` as a counted
natural, the ownership analysis treats it as any owned primitive result, and the lowering folds
the all-literal sum into a counted leaf cell (`Rt.NatCells.litFold`). So no register and no heap
field holds a big literal. `n + 0` is `n` on every value, so this rewrite needs no certificate;
where a position cannot be told raw, it is rewritten.

The word-defined registers are found here by a transcription of `WordDefs.wordDefs` on `Fir`; the
gates on the consumed program (`NatCells.wordBoxingRefusal`, the big-literal gate) and
`WordDefs.checkPackedStores` (on the lowered `Fir`) check the outcome, and nothing here is
trusted. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells.Box

open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt)
open IxCC.Cfg.Rc.WordDefs (WordDefs wordArg wordResult)

/-! ## The word-defined registers on `Fir` -/

/-- `WordDefs.wordRhs` on a `Fir` right-hand side: a word-result operation, a packed element
read, a copy of a word source, or a call of a function in `W.rets`. -/
def wordRhs (L : Raw.ArrLayout) (W : WordDefs) (f : FunId) : Rhs → Bool
  | .prim (.word _ op) _ => wordResult op
  | .prim (.arr .get) (a :: _) => !(L.argArrKind f a).isBoxed
  | .arg a => wordArg W f a
  | .call g _ => W.ret g
  | _ => false

/-- The member parameters of `g` that a call from `f` passes something other than a word
source. -/
def callBad (F : Fir.Program) (W : WordDefs) (f g : FunId) (as : List Arg) :
    List (Nat × Nat) :=
  match F.fun? g with
  | some gd => (((gd.params.map (·.1)).zip as).filter fun (p, a) =>
      W.mem g p && !wordArg W f a).map fun (p, _) => (g, p)
  | none => []

/-- Members to drop, and functions to drop from `W.rets`. -/
abbrev Drops := List (Nat × Nat) × List Nat

def Drops.join (a b : Drops) : Drops := (a.1 ++ b.1, a.2 ++ b.2)

/-- O(1)-amortized `Array`-backed drop accumulator (eliminates quadratic `++` in `violations`). -/
private abbrev DropsAcc := Array (Nat × Nat) × Array Nat

private def pushCallBad (F : Fir.Program) (W : WordDefs) (f g : FunId) (as : List Arg)
    (acc : DropsAcc) : DropsAcc :=
  match F.fun? g with
  | some gd =>
    let vs' := (gd.params.zip as).foldl (init := acc.1) fun vs ((p, _), a) =>
      if W.mem g p && !wordArg W f a then vs.push (g, p) else vs
    (vs', acc.2)
  | none => acc

private def pushJmpBad (W : WordDefs) (f : FunId) (ps : List Var) (as : List Arg)
    (acc : DropsAcc) : DropsAcc :=
  let vs' := (ps.zip as).foldl (init := acc.1) fun vs (p, a) =>
    if W.mem f p && !wordArg W f a then vs.push (f, p) else vs
  (vs', acc.2)

mutual
/-- `WordDefs.violations` of one body of `f` (`jps`: the join points in scope with their
parameters). -/
def dropsCode (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : FunId)
    (jps : List (JoinId × List Var)) : Code → Drops
  | .bind x rhs k =>
    let here := (if W.mem f x && !wordRhs L W f rhs then [(f, x)] else []) ++
      match rhs with
      | .call g as => callBad F W f g as
      | _ => []
    Drops.join (here, []) (dropsCode F L W f jps k)
  | .jp j ps _ b k =>
    Drops.join (dropsCode F L W f ((j, ps) :: jps) b) (dropsCode F L W f ((j, ps) :: jps) k)
  | .jmp j as =>
    match jps.lookup j with
    | some ps => (((ps.zip as).filter fun (p, a) => W.mem f p && !wordArg W f a).map
        fun (p, _) => (f, p), [])
    | none => ([], [])
  | .case _ alts d => Drops.join (dropsAlts F L W f jps alts) (dropsOpt F L W f jps d)
  | .ret a => ([], if W.ret f && !wordArg W f a then [f] else [])
  | .tcall g as => (callBad F W f g as, if W.ret f && !W.ret g then [f] else [])
  | .trap => ([], [])
def dropsAlts (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : FunId)
    (jps : List (JoinId × List Var)) : List Alt → Drops
  | [] => ([], [])
  | .mk _ b :: rest => Drops.join (dropsCode F L W f jps b) (dropsAlts F L W f jps rest)
def dropsOpt (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : FunId)
    (jps : List (JoinId × List Var)) : Option Code → Drops
  | none => ([], [])
  | some c => dropsCode F L W f jps c
end

mutual
private def dropsCodeAcc (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : FunId)
    (jps : List (JoinId × List Var)) (acc : DropsAcc) : Code → DropsAcc
  | .bind x rhs k =>
    let acc1 :=
      if W.mem f x && !wordRhs L W f rhs then (acc.1.push (f, x), acc.2) else acc
    let acc2 := match rhs with
      | .call g as => pushCallBad F W f g as acc1
      | _ => acc1
    dropsCodeAcc F L W f jps acc2 k
  | .jp j ps _ b k =>
    let jps' := (j, ps) :: jps
    let acc1 := dropsCodeAcc F L W f jps' acc b
    dropsCodeAcc F L W f jps' acc1 k
  | .jmp j as =>
    match jps.lookup j with
    | some ps => pushJmpBad W f ps as acc
    | none => acc
  | .case _ alts d =>
    let acc1 := dropsAltsAcc F L W f jps acc alts
    dropsOptAcc F L W f jps acc1 d
  | .ret a => if W.ret f && !wordArg W f a then (acc.1, acc.2.push f) else acc
  | .tcall g as =>
    let acc1 := pushCallBad F W f g as acc
    if W.ret f && !W.ret g then (acc1.1, acc1.2.push f) else acc1
  | .trap => acc
private def dropsAltsAcc (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : FunId)
    (jps : List (JoinId × List Var)) (acc : DropsAcc) : List Alt → DropsAcc
  | [] => acc
  | .mk _ b :: rest => dropsAltsAcc F L W f jps (dropsCodeAcc F L W f jps acc b) rest
private def dropsOptAcc (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : FunId)
    (jps : List (JoinId × List Var)) (acc : DropsAcc) : Option Code → DropsAcc
  | none => acc
  | some c => dropsCodeAcc F L W f jps acc c
end

/-- The members dropped in one round: the roots' parameters and results, and every violation of
a body (O(1) array accumulator; parallel chunked scan on large programs). -/
def violations (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) : Drops :=
  let roots : Array (Nat × Nat) := F.exports.foldl (init := #[]) fun acc r =>
    match F.fun? r with
    | some rd => rd.params.foldl (init := acc) fun a p =>
        if W.mem r p.1 then a.push (r, p.1) else a
    | none => acc
  let rootRets : Array Nat := F.exports.foldl (init := #[]) fun acc r =>
    if W.ret r then acc.push r else acc
  let funsArr := F.funs.toList.toArray
  let (vs, rs) :=
    if funsArr.size < 64 then
      funsArr.foldl (init := (roots, rootRets)) fun acc (f, fd) =>
        dropsCodeAcc F L W f [] acc fd.body
    else
      let n := funsArr.size
      let nChunks := 16
      let chunkSize := max 1 ((n + nChunks - 1) / nChunks)
      let tasks := (List.range nChunks).filterMap fun ci =>
        let lo := ci * chunkSize
        if lo ≥ n then none
        else
          let hi := min n (lo + chunkSize)
          some (Task.spawn fun _ => Id.run do
            let mut acc : DropsAcc := (#[], #[])
            for i in [lo:hi] do
              let (f, fd) := funsArr[i]!
              acc := dropsCodeAcc F L W f [] acc fd.body
            return acc)
      tasks.foldl (init := (roots, rootRets)) fun (va, ra) t =>
        let (v, r) := t.get
        (va ++ v, ra ++ r)
  (vs.toList, rs.toList)

/-- `WordDefs.wordDefs` on `Fir`: the greatest set the rounds reach from the candidates of `L`. -/
def wordDefs (F : Fir.Program) (L : Raw.ArrLayout) : WordDefs :=
  let W₀ := WordDefs.candidates L
  go (W₀.vars.toList.foldl (fun n (_, s) => n + s.toList.length) W₀.rets.toList.length + 1) W₀
where
  go : Nat → WordDefs → WordDefs
    | 0, _ => {}
    | fuel + 1, W =>
      let (vs, rs) := violations F L W
      let vs := vs.filter fun (f, x) => W.mem f x
      let rs := rs.filter W.ret
      if vs.isEmpty && rs.isEmpty then W else go fuel (W.drop vs rs)

/-! ## Promoting non-export `w64` loop/worker parameters to raw words

When an internal function `g` has a `w64` (`nat<2^64`, `¬ nat<2^63`) parameter `p` (or join
parameter `p`) that is used in word arithmetic, some callers may pass a non-`wordArg` value
(such as a constructor field projection `.proj h ci i`) that is still certified `< 2^64`, while
hot recursive callers pass `wordResult`s. Without coercing the cold non-word caller via
`UInt64.ofNat`, `wordDefs` drops `(g, p)` and forces every hot caller to allocate a 1-limb
`UInt64.toNat` leaf cell on every call/iteration. `optWordDefs` computes the optimistic word set
that allows any `< 2^64`-certified argument at internal call/jump sites, and `promoteWordParams`
picks the parameters in `W_opt \ W` used in word operations so a pre-pass inserts `UInt64.ofNat`
only at the cold non-word call/jump sites. -/

/-- Whether `a` is already a word source in `W` or certified `< 2^64` in `L.cert` (hence safely
coercible via `UInt64.ofNat`). -/
def optWordArg (L : Raw.ArrLayout) (W : WordDefs) (f : FunId) (a : Arg) : Bool :=
  wordArg W f a || (Fir.Shape.argShape (L.cert.fn f) a).le (.natLt (2 ^ 64))

def optCallBad (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f g : FunId)
    (as : List Arg) : List (Nat × Nat) :=
  match F.fun? g with
  | some gd => (((gd.params.map (·.1)).zip as).filter fun (p, a) =>
      W.mem g p && !optWordArg L W f a).map fun (p, _) => (g, p)
  | none => []

mutual
def optDropsCode (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : FunId)
    (jps : List (JoinId × List Var)) : Code → Drops
  | .bind x rhs k =>
    let here := (if W.mem f x && !wordRhs L W f rhs then [(f, x)] else []) ++
      match rhs with
      | .call g as => optCallBad F L W f g as
      | _ => []
    Drops.join (here, []) (optDropsCode F L W f jps k)
  | .jp j ps _ b k =>
    Drops.join (optDropsCode F L W f ((j, ps) :: jps) b)
      (optDropsCode F L W f ((j, ps) :: jps) k)
  | .jmp j as =>
    match jps.lookup j with
    | some ps => (((ps.zip as).filter fun (p, a) => W.mem f p && !optWordArg L W f a).map
        fun (p, _) => (f, p), [])
    | none => ([], [])
  | .case _ alts d => Drops.join (optDropsAlts F L W f jps alts) (optDropsOpt F L W f jps d)
  | .ret a => ([], if W.ret f && !wordArg W f a then [f] else [])
  | .tcall g as => (optCallBad F L W f g as, if W.ret f && !W.ret g then [f] else [])
  | .trap => ([], [])
def optDropsAlts (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : FunId)
    (jps : List (JoinId × List Var)) : List Alt → Drops
  | [] => ([], [])
  | .mk _ b :: rest => Drops.join (optDropsCode F L W f jps b) (optDropsAlts F L W f jps rest)
def optDropsOpt (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : FunId)
    (jps : List (JoinId × List Var)) : Option Code → Drops
  | none => ([], [])
  | some c => optDropsCode F L W f jps c
end

private def pushOptCallBad (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f g : FunId)
    (as : List Arg) (acc : DropsAcc) : DropsAcc :=
  match F.fun? g with
  | some gd =>
    let vs' := (gd.params.zip as).foldl (init := acc.1) fun vs ((p, _), a) =>
      if W.mem g p && !optWordArg L W f a then vs.push (g, p) else vs
    (vs', acc.2)
  | none => acc

private def pushOptJmpBad (L : Raw.ArrLayout) (W : WordDefs) (f : FunId) (ps : List Var)
    (as : List Arg) (acc : DropsAcc) : DropsAcc :=
  let vs' := (ps.zip as).foldl (init := acc.1) fun vs (p, a) =>
    if W.mem f p && !optWordArg L W f a then vs.push (f, p) else vs
  (vs', acc.2)

mutual
private def optDropsCodeAcc (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : FunId)
    (jps : List (JoinId × List Var)) (acc : DropsAcc) : Code → DropsAcc
  | .bind x rhs k =>
    let acc1 :=
      if W.mem f x && !wordRhs L W f rhs then (acc.1.push (f, x), acc.2) else acc
    let acc2 := match rhs with
      | .call g as => pushOptCallBad F L W f g as acc1
      | _ => acc1
    optDropsCodeAcc F L W f jps acc2 k
  | .jp j ps _ b k =>
    let jps' := (j, ps) :: jps
    let acc1 := optDropsCodeAcc F L W f jps' acc b
    optDropsCodeAcc F L W f jps' acc1 k
  | .jmp j as =>
    match jps.lookup j with
    | some ps => pushOptJmpBad L W f ps as acc
    | none => acc
  | .case _ alts d =>
    let acc1 := optDropsAltsAcc F L W f jps acc alts
    optDropsOptAcc F L W f jps acc1 d
  | .ret a => if W.ret f && !wordArg W f a then (acc.1, acc.2.push f) else acc
  | .tcall g as =>
    let acc1 := pushOptCallBad F L W f g as acc
    if W.ret f && !W.ret g then (acc1.1, acc1.2.push f) else acc1
  | .trap => acc
private def optDropsAltsAcc (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : FunId)
    (jps : List (JoinId × List Var)) (acc : DropsAcc) : List Alt → DropsAcc
  | [] => acc
  | .mk _ b :: rest => optDropsAltsAcc F L W f jps (optDropsCodeAcc F L W f jps acc b) rest
private def optDropsOptAcc (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : FunId)
    (jps : List (JoinId × List Var)) (acc : DropsAcc) : Option Code → DropsAcc
  | none => acc
  | some c => optDropsCodeAcc F L W f jps acc c
end

def optViolations (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) : Drops :=
  let roots : Array (Nat × Nat) := F.exports.foldl (init := #[]) fun acc r =>
    match F.fun? r with
    | some rd => rd.params.foldl (init := acc) fun a p =>
        if W.mem r p.1 then a.push (r, p.1) else a
    | none => acc
  let rootRets : Array Nat := F.exports.foldl (init := #[]) fun acc r =>
    if W.ret r then acc.push r else acc
  let funsArr := F.funs.toList.toArray
  let (vs, rs) :=
    if funsArr.size < 64 then
      funsArr.foldl (init := (roots, rootRets)) fun acc (f, fd) =>
        optDropsCodeAcc F L W f [] acc fd.body
    else
      let n := funsArr.size
      let nChunks := 16
      let chunkSize := max 1 ((n + nChunks - 1) / nChunks)
      let tasks := (List.range nChunks).filterMap fun ci =>
        let lo := ci * chunkSize
        if lo ≥ n then none
        else
          let hi := min n (lo + chunkSize)
          some (Task.spawn fun _ => Id.run do
            let mut acc : DropsAcc := (#[], #[])
            for i in [lo:hi] do
              let (f, fd) := funsArr[i]!
              acc := optDropsCodeAcc F L W f [] acc fd.body
            return acc)
      tasks.foldl (init := (roots, rootRets)) fun (va, ra) t =>
        let (v, r) := t.get
        (va ++ v, ra ++ r)
  (vs.toList, rs.toList)

def optWordDefs (F : Fir.Program) (L : Raw.ArrLayout) : WordDefs :=
  let W₀ := WordDefs.candidates L
  go (W₀.vars.toList.foldl (fun n (_, s) => n + s.toList.length) W₀.rets.toList.length + 1) W₀
where
  go : Nat → WordDefs → WordDefs
    | 0, _ => {}
    | fuel + 1, W =>
      let (vs, rs) := optViolations F L W
      let vs := vs.filter fun (f, x) => W.mem f x
      let rs := rs.filter W.ret
      if vs.isEmpty && rs.isEmpty then W else go fuel (W.drop vs rs)

def insertArgVars (s : Src.NatSet) (as : List Arg) : Src.NatSet :=
  as.foldl (fun s a => match a with | .var x => Src.NatSet.insert s x | _ => s) s

mutual
/-- Variables used as operands of a non-`toNat` word primitive in a body. -/
def wordUsedCode (s : Src.NatSet) : Code → Src.NatSet
  | .bind _ (.prim (.word _ op) as) k =>
    let s' := if op != .toNat then insertArgVars s as else s
    wordUsedCode s' k
  | .bind _ _ k => wordUsedCode s k
  | .jp _ _ _ b k => wordUsedCode (wordUsedCode s b) k
  | .case _ alts d => wordUsedOpt (wordUsedAlts s alts) d
  | .jmp .. | .ret _ | .tcall .. | .trap => s
def wordUsedAlts (s : Src.NatSet) : List Alt → Src.NatSet
  | [] => s
  | .mk _ b :: rest => wordUsedAlts (wordUsedCode s b) rest
def wordUsedOpt (s : Src.NatSet) : Option Code → Src.NatSet
  | none => s
  | some c => wordUsedCode s c
end

/-- Pointwise union of two `WordDefs` sets. -/
def unionWordDefs (a b : WordDefs) : WordDefs :=
  { vars := b.vars.toList.foldl (fun m (f, sb) =>
      let sa := m.getD f .leaf
      m.insert f (sb.toList.foldl (fun s (x, _) =>
        if b.mem f x then Src.NatSet.insert s x else s) sa)) a.vars
    rets := b.rets.toList.foldl (fun s (f, _) =>
      if b.ret f then Src.NatSet.insert s f else s) a.rets }

/-- Parameters (function or join) in `Wopt \ W` that are used in word primitives inside their
function and therefore benefit from `UInt64.ofNat` coercion at cold non-word call/jump sites. -/
def promoteWordParams (F : Fir.Program) (W Wopt : WordDefs) : WordDefs :=
  let entries := Wopt.vars.toList.filterMap fun (f, s) =>
    match F.fun? f with
    | none => none
    | some fd =>
      let used := wordUsedCode .leaf fd.body
      let params := Src.NatSet.ofList
        (fd.params.map (·.1) ++ (Raw.joinParams fd.body).flatMap (·.2))
      let kept := (s.toList.map (·.1)).filter fun x =>
        Wopt.mem f x && !W.mem f x && params.contains x && used.contains x
      if kept.isEmpty then none else some (f, Src.NatSet.ofList kept)
  { vars := Src.NatMap.ofList entries, rets := .leaf }

/-! ## Hoisted multi-use projection unboxing (`hoistUnboxVars`) -/

private def countPromotedArgs (W : WordDefs) (f : FunId) (fs : Fir.Shape.FunShapes) :
    List Bool → List Arg → Src.NatMap Nat → Src.NatMap Nat
  | _, [], m => m
  | us, a :: as, m =>
    let m' :=
      if us.headD false && !wordArg W f a && (Fir.Shape.argShape fs a).le (.natLt (2 ^ 64)) then
        match a with
        | .var x => m.insert x (m.getD x 0 + 1)
        | _ => m
      else m
    countPromotedArgs W f fs us.tail as m'

mutual
private def countPromotedCode (F : Fir.Program) (W U : WordDefs) (f : FunId)
    (fs : Fir.Shape.FunShapes) (jps : List (JoinId × List Var)) :
    Code → Src.NatMap Nat → Src.NatMap Nat
  | .bind _ (.call g as) k, m =>
    let us := match F.fun? g with
      | some gd => gd.params.map fun p => U.mem g p.1
      | none => []
    countPromotedCode F W U f fs jps k (countPromotedArgs W f fs us as m)
  | .bind _ _ k, m => countPromotedCode F W U f fs jps k m
  | .jp j ps _ b k, m =>
    let jps' := (j, ps) :: jps
    countPromotedCode F W U f fs jps' k (countPromotedCode F W U f fs jps' b m)
  | .jmp j as, m =>
    let us := ((jps.lookup j).getD []).map (U.mem f)
    countPromotedArgs W f fs us as m
  | .case _ alts d, m =>
    countPromotedOpt F W U f fs jps d (countPromotedAlts F W U f fs jps alts m)
  | .tcall g as, m =>
    let us := match F.fun? g with
      | some gd => gd.params.map fun p => U.mem g p.1
      | none => []
    countPromotedArgs W f fs us as m
  | .ret _, m | .trap, m => m
private def countPromotedAlts (F : Fir.Program) (W U : WordDefs) (f : FunId)
    (fs : Fir.Shape.FunShapes) (jps : List (JoinId × List Var)) :
    List Alt → Src.NatMap Nat → Src.NatMap Nat
  | [], m => m
  | .mk _ b :: rest, m =>
    countPromotedAlts F W U f fs jps rest (countPromotedCode F W U f fs jps b m)
private def countPromotedOpt (F : Fir.Program) (W U : WordDefs) (f : FunId)
    (fs : Fir.Shape.FunShapes) (jps : List (JoinId × List Var)) :
    Option Code → Src.NatMap Nat → Src.NatMap Nat
  | none, m => m
  | some c, m => countPromotedCode F W U f fs jps c m
end

/-- Non-word `< 2^64` variables passed at ≥ 2 promoted `w64` call/jump sites in their function:
unboxing them once at their `.proj` binding avoids duplicating `UInt64.ofNat` across multi-arm
switches. -/
def hoistUnboxVars (F : Fir.Program) (L : Raw.ArrLayout) (W U : WordDefs) : WordDefs :=
  let entries := F.funs.toList.filterMap fun (f, fd) =>
    let fs := L.cert.fn f
    let cnt := countPromotedCode F W U f fs [] fd.body .leaf
    let kept := cnt.toList.filterMap fun (x, n) =>
      if n ≥ 2 && !W.mem f x && (fs.var x).le (.natLt (2 ^ 64)) then some x else none
    if kept.isEmpty then none else some (f, Src.NatSet.ofList kept)
  { vars := Src.NatMap.ofList entries, rets := .leaf }

/-! ## The coercions -/

/-- `y := UInt64.toNat a`: the natural of a word, placed as a counted natural. -/
def toNatRhs (a : Arg) : Rhs := .prim (.word .w64 .toNat) [a]

/-- `y := UInt64.ofNat a`: the word of a natural below `2^64`. -/
def ofNatRhs (a : Arg) : Rhs := .prim (.word .w64 .ofNat) [a]

/-- What the rewrite of function `f` reads: the program, the cells layout `L` over `W`, the
certified shapes of `f`'s registers, and optionally promoted parameters `U` when running the
pre-unboxing round (`promote := true`). -/
structure Ctx where
  F : Fir.Program
  L : Raw.ArrLayout
  W : WordDefs
  f : FunId
  shapes : Src.NatMap IxCC.Shape.Shape
  U : WordDefs := {}
  H : WordDefs := {}
  promote : Bool := false

namespace Ctx

def isW (c : Ctx) : Arg → Bool
  | .var y => c.W.mem c.f y
  | _ => false

def tagged (c : Ctx) (x : Var) : Bool := (c.L.varWidth c.f x).isNone

/-- Which parameters of `g` are tagged. -/
def paramsTagged (c : Ctx) (g : FunId) : List Bool :=
  match c.F.fun? g with
  | some gd => gd.params.map fun p => (c.L.varWidth g p.1).isNone
  | none => []

/-- Which parameters of `g` are promoted to raw `w64` words in `c.U`. -/
def paramsPromoted (c : Ctx) (g : FunId) : List Bool :=
  match c.F.fun? g with
  | some gd => gd.params.map fun p => c.U.mem g p.1
  | none => []

/-- Whether a value stored into a `.packed .w64` array needs `ofNat`: it is not
`WordDefs.packedValueOk`, and its certified shape is below `2^64`. -/
def needsUnbox (c : Ctx) (v : Arg) : Bool :=
  let fs := c.L.cert.fn c.f
  !WordDefs.packedValueOk fs c.W c.f v && (Fir.Shape.argShape fs v).le (.natLt (2 ^ 64))

/-- Whether an argument passed to a promoted `w64` parameter needs `ofNat`: it is not already a
word source in `c.W` (which holds `W ∪ U` during a promote round), and its certified shape is
below `2^64`. -/
def needsParamUnbox (c : Ctx) (v : Arg) : Bool :=
  let fs := c.L.cert.fn c.f
  !wordArg c.W c.f v && (Fir.Shape.argShape fs v).le (.natLt (2 ^ 64))

/-- Whether a `.proj` binding `x` should be unboxed once at its definition (`x' := UInt64.ofNat x`). -/
def shouldHoist (c : Ctx) (x : Var) : Bool :=
  c.H.mem c.f x && ((c.L.cert.fn c.f).var x).le (.natLt (2 ^ 64))

end Ctx

/-- Bindings, in order, then `k`. -/
def wrap (bs : List (Var × Rhs)) (k : Code) : Code :=
  bs.foldr (fun (y, r) k => .bind y r k) k

/-- `a` as it reaches a position that needs `rhs a` exactly when `need a` (the next fresh
variable `n`): the binding to emit, the operand, and the next fresh variable. -/
def coerceIf (need : Bool) (rhs : Arg → Rhs) (a : Arg) (n : Nat) :
    List (Var × Rhs) × Arg × Nat :=
  if need then ([(n, rhs a)], .var n, n + 1) else ([], a, n)

/-- `as` with each word-defined operand at a tagged position (`tagged`, by position; an operand
past its end is left as it is) coerced by `toNat`. -/
def boxArgs (c : Ctx) : List Bool → List Arg → Nat → List (Var × Rhs) × List Arg × Nat
  | _, [], n => ([], [], n)
  | ts, a :: as, n =>
    let (b, a', n) := coerceIf (ts.headD false && c.isW a) toNatRhs a n
    let (bs, as', n) := boxArgs c ts.tail as n
    (b ++ bs, a' :: as', n)

/-- `as` with each non-word `< 2^64` operand at a promoted parameter position (`us`, by position)
coerced by `UInt64.ofNat`, reusing any hoisted unboxed copy in `hoisted`. -/
def unboxArgs (c : Ctx) (hoisted : Src.NatMap Var) :
    List Bool → List Arg → Nat → List (Var × Rhs) × List Arg × Nat
  | _, [], n => ([], [], n)
  | us, a :: as, n =>
    let (b, a', n) :=
      if us.headD false && c.needsParamUnbox a then
        match a with
        | .var x =>
          match hoisted.get? x with
          | some u => ([], .var u, n)
          | none => coerceIf true ofNatRhs a n
        | _ => coerceIf true ofNatRhs a n
      else ([], a, n)
    let (bs, as', n) := unboxArgs c hoisted us.tail as n
    (b ++ bs, a' :: as', n)

/-- Which operand positions of the array operation `x := op as` are tagged in the cells wrapper of
element kind `k`: every position when `k` is boxed or for `empty`/`size`/`toLimbs`/`ofLimbs`
(whose wrapper width list is empty), and the `none` positions of the packed wrapper otherwise
(`get`, `set`, `push`, `pop`, `append`, `extract`, `copySlice`, `ofList`, `toList`, `replicate`). -/
def arrOpTagged (k : Rt.Rc.Array.ElemKind) (op : Src.ArrOp) (as : List Arg) : List Bool :=
  match k with
  | .boxed => as.map fun _ => true
  | .packed _ =>
    match op with
    | .empty | .size | .toLimbs | .ofLimbs => as.map fun _ => true
    | .replicate => [false, false]
    | .get => [true, false]
    | .set => [true, false, false]
    | .push => [true, false]
    | .pop => [true]
    | .append => [true, true]
    | .extract => [true, false, false]
    | .copySlice => [true, false, true, false, false]
    | .ofList => [true]
    | .toList => [true]

/-- For a `.packed .w64` store (`set`, `push`, `replicate`), coerce the stored element by
`UInt64.ofNat` when `c.needsUnbox`; leave every other array operation unchanged. -/
def arrUnbox (c : Ctx) (k : Rt.Rc.Array.ElemKind) (op : Src.ArrOp) (as : List Arg) (n : Nat) :
    List (Var × Rhs) × List Arg × Nat :=
  if k == .packed .w64 then
    match op, as with
    | .set, [a, i, v] =>
      let (bs, v', n) := coerceIf (c.needsUnbox v) ofNatRhs v n
      (bs, [a, i, v'], n)
    | .push, [a, v] =>
      let (bs, v', n) := coerceIf (c.needsUnbox v) ofNatRhs v n
      (bs, [a, v'], n)
    | .replicate, [m, v] =>
      let (bs, v', n) := coerceIf (c.needsUnbox v) ofNatRhs v n
      (bs, [m, v'], n)
    | _, _ => ([], as, n)
  else ([], as, n)

/-- The bindings replacing `x := rhs` of `c.f`. For `.prim (.arr op) as`, derives the element kind
`k` from `ArrayNative.arrOpKind c.L c.f x op as true`, coerces every word-defined operand at a
tagged wrapper position (`arrOpTagged k op as`: all positions for boxed ops and for
`empty`/`size`/`toLimbs`/`ofLimbs`, and the `none` positions of `runtimeParamWidths` otherwise) by
`UInt64.toNat`, and then coerces the stored element of `.packed .w64` `set`/`push`/`replicate` by
`UInt64.ofNat` when `c.needsUnbox`. -/
def boxBind (c : Ctx) (x : Var) (rhs : Rhs) (n : Nat) : List (Var × Rhs) × Nat :=
  let all (as : List Arg) : List Bool := as.map fun _ => true
  match rhs with
  | .ctor ci as =>
    let (bs, as', n) := boxArgs c (all as) as n
    (bs ++ [(x, .ctor ci as')], n)
  | .prim (.arr op) as =>
    let k := ArrayNative.arrOpKind c.L c.f x op as true
    let (bs1, as1, n) := boxArgs c (arrOpTagged k op as) as n
    let (bs2, as2, n) := arrUnbox c k op as1 n
    (bs1 ++ bs2 ++ [(x, .prim (.arr op) as2)], n)
  | .prim (.word ..) _ => ([(x, rhs)], n)
  | .prim op as =>
    if rawLowered c.L c.shapes c.f x op as then ([(x, rhs)], n)
    else
      let (bs, as', n) := boxArgs c (all as) as n
      (bs ++ [(x, .prim op as')], n)
  | .arg a =>
    let (bs, a', n) := coerceIf (c.tagged x && c.isW a) toNatRhs a n
    (bs ++ [(x, .arg a')], n)
  | .call g as =>
    let (bs, as', n) := boxArgs c (c.paramsTagged g) as n
    if c.tagged x && c.W.ret g then (bs ++ [(n, .call g as'), (x, toNatRhs (.var n))], n + 1)
    else (bs ++ [(x, .call g as')], n)
  | .proj .. => ([(x, rhs)], n)

mutual
/-- A body of `c.f` with every `toNat`/`arrUnbox` coercion in place (`jps`: the join points in
scope with their parameters; `n`: the next fresh variable). -/
def boxCodeCore (c : Ctx) (jps : List (JoinId × List Var)) : Code → Nat → Code × Nat
  | .bind x rhs k, n =>
    let (bs, n) := boxBind c x rhs n
    let (k', n) := boxCodeCore c jps k n
    (wrap bs k', n)
  | .jp j ps r b k, n =>
    let (b', n) := boxCodeCore c ((j, ps) :: jps) b n
    let (k', n) := boxCodeCore c ((j, ps) :: jps) k n
    (.jp j ps r b' k', n)
  | .jmp j as, n =>
    let ts := ((jps.lookup j).getD []).map c.tagged
    let (bs, as', n) := boxArgs c ts as n
    (wrap bs (.jmp j as'), n)
  | .case x alts d, n =>
    let (alts', n) := boxAlts c jps alts n
    let (d', n) := boxOpt c jps d n
    (.case x alts' d', n)
  | .ret a, n =>
    let (bs, a', n) := coerceIf ((c.L.retWidth c.f).isNone && c.isW a) toNatRhs a n
    (wrap bs (.ret a'), n)
  | .tcall g as, n =>
    let (bs, as', n) := boxArgs c (c.paramsTagged g) as n
    if (c.L.retWidth c.f).isNone && c.W.ret g then
      (wrap (bs ++ [(n, .call g as'), (n + 1, toNatRhs (.var n))]) (.ret (.var (n + 1))), n + 2)
    else (wrap bs (.tcall g as'), n)
  | .trap, n => (.trap, n)
def boxAlts (c : Ctx) (jps : List (JoinId × List Var)) : List Alt → Nat → List Alt × Nat
  | [], n => ([], n)
  | .mk key b :: rest, n =>
    let (b', n) := boxCodeCore c jps b n
    let (rest', n) := boxAlts c jps rest n
    (.mk key b' :: rest', n)
def boxOpt (c : Ctx) (jps : List (JoinId × List Var)) : Option Code → Nat → Option Code × Nat
  | none, n => (none, n)
  | some b, n =>
    let (b', n) := boxCodeCore c jps b n
    (some b', n)
end

mutual
/-- A body of `c.f` with `UInt64.ofNat` coercions inserted once at multi-use `.proj` bindings in
`c.H` and at remaining call/tcall/jump arguments targeting promoted `w64` parameters in `c.U`. -/
def unboxCode (c : Ctx) (jps : List (JoinId × List Var)) (hoisted : Src.NatMap Var) :
    Code → Nat → Code × Nat
  | .bind x (.call g as) k, n =>
    let (bs, as', n) := unboxArgs c hoisted (c.paramsPromoted g) as n
    let (k', n) := unboxCode c jps (hoisted.erase x) k n
    (wrap (bs ++ [(x, .call g as')]) k', n)
  | .bind x (.proj y ck i) k, n =>
    if c.shouldHoist x then
      let (k', n') := unboxCode c jps (hoisted.insert x n) k (n + 1)
      (.bind x (.proj y ck i) (.bind n (ofNatRhs (.var x)) k'), n')
    else
      let (k', n) := unboxCode c jps (hoisted.erase x) k n
      (.bind x (.proj y ck i) k', n)
  | .bind x rhs k, n =>
    let (k', n) := unboxCode c jps (hoisted.erase x) k n
    (.bind x rhs k', n)
  | .jp j ps r b k, n =>
    let (b', n) := unboxCode c ((j, ps) :: jps) .leaf b n
    let (k', n) := unboxCode c ((j, ps) :: jps) hoisted k n
    (.jp j ps r b' k', n)
  | .jmp j as, n =>
    let us := ((jps.lookup j).getD []).map (c.U.mem c.f)
    let (bs, as', n) := unboxArgs c hoisted us as n
    (wrap bs (.jmp j as'), n)
  | .case x alts d, n =>
    let (alts', n) := unboxAlts c jps hoisted alts n
    let (d', n) := unboxOpt c jps hoisted d n
    (.case x alts' d', n)
  | .ret a, n => (.ret a, n)
  | .tcall g as, n =>
    let (bs, as', n) := unboxArgs c hoisted (c.paramsPromoted g) as n
    (wrap bs (.tcall g as'), n)
  | .trap, n => (.trap, n)
def unboxAlts (c : Ctx) (jps : List (JoinId × List Var)) (hoisted : Src.NatMap Var) :
    List Alt → Nat → List Alt × Nat
  | [], n => ([], n)
  | .mk key b :: rest, n =>
    let (b', n) := unboxCode c jps hoisted b n
    let (rest', n) := unboxAlts c jps hoisted rest n
    (.mk key b' :: rest', n)
def unboxOpt (c : Ctx) (jps : List (JoinId × List Var)) (hoisted : Src.NatMap Var) :
    Option Code → Nat → Option Code × Nat
  | none, n => (none, n)
  | some b, n =>
    let (b', n) := unboxCode c jps hoisted b n
    (some b', n)
end

/-- Body rewrite: parameter unboxing (`unboxCode`) when `c.promote` is active, otherwise standard
word boxing and packed-store unboxing (`boxCodeCore`). -/
def boxCode (c : Ctx) (jps : List (JoinId × List Var)) (code : Code) (n : Nat) : Code × Nat :=
  if c.promote then unboxCode c jps .leaf code n else boxCodeCore c jps code n

/-- Function `f` with every coercion in place, and whether it changed. Fresh variables start
above every variable of `fd` (`NatDemand.freshBase`) and `fd.vars`. -/
def boxFun (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : FunId) (fd : Fir.Fun)
    (U : WordDefs := {}) (H : WordDefs := {}) (promote : Bool := false) :
    Fir.Fun × Bool :=
  let c : Ctx := { F, L, W, f, shapes := regShapes L f fd, U, H, promote }
  let base := max fd.vars (Own.Plain.NatDemand.freshBase fd)
  let (body, n) := boxCode c [] fd.body base
  if n == base then (fd, false) else ({ fd with body, vars := n }, true)

/-! ## Big literals -/

/-- `y := n + 0`: the natural `n`, placed by the model as a counted natural and folded by the
lowering into the counted leaf cell of `n`. -/
def litRhs (n : Nat) : Rhs := .prim .natAdd [.lit (.nat n), .lit (.nat 0)]

/-- Whether `a` is a natural literal with no immediate word (from `2^63` on). -/
def bigLit : Arg → Bool
  | .lit (.nat n) => (Rt.natWord n).isNone
  | _ => false

/-- The binding that replaces an operand: `litRhs` of a natural literal, a copy of any other
operand. -/
def litOf : Arg → Rhs
  | .lit (.nat n) => litRhs n
  | a => .arg a

/-- `as` with each big literal at a tagged position (`ts`, by position; an operand past its end is
left as it is) bound first by `litOf`. -/
def litArgs : List Bool → List Arg → Nat → List (Var × Rhs) × List Arg × Nat
  | _, [], n => ([], [], n)
  | ts, a :: as, n =>
    let (b, a', n) := coerceIf (ts.headD false && bigLit a) litOf a n
    let (bs, as', n) := litArgs ts.tail as n
    (b ++ bs, a' :: as', n)

/-- Which arguments of the array operation `x := op as` of `c.f` may reach the lowering tagged:
every one (array, index, size or boxed element), except the element of a store into an array
whose elements are not boxed, which is raw. -/
def arrTagged (c : Ctx) (x : Var) (op : Src.ArrOp) (as : List Arg) : List Bool :=
  match op, as with
  | .set, [a, _, _] => [true, true, (c.L.argArrKind c.f a).isBoxed]
  | .push, [a, _] => [true, (c.L.argArrKind c.f a).isBoxed]
  | .replicate, [_, _] => [true, (c.L.arrKind c.f x).isBoxed]
  | _, _ => as.map fun _ => true

/-- The bindings replacing `x := rhs` of `c.f`: every big literal the lowering may coerce tagged
bound first. The operands of a primitive the lowering reads raw (`rawLowered`) or folds
(`Rt.NatCells.litFold`) and of a word operation are raw or folded, and stay. -/
def litBind (c : Ctx) (x : Var) (rhs : Rhs) (n : Nat) : List (Var × Rhs) × Nat :=
  let all (as : List Arg) : List Bool := as.map fun _ => true
  match rhs with
  | .ctor ci as =>
    let (bs, as', n) := litArgs (all as) as n
    (bs ++ [(x, .ctor ci as')], n)
  | .prim (.arr op) as =>
    let (bs, as', n) := litArgs (arrTagged c x op as) as n
    (bs ++ [(x, .prim (.arr op) as')], n)
  | .prim (.word ..) _ => ([(x, rhs)], n)
  | .prim op as =>
    if (Rt.NatCells.litFold op as).isSome || rawLowered c.L c.shapes c.f x op as then
      ([(x, rhs)], n)
    else
      let (bs, as', n) := litArgs (all as) as n
      (bs ++ [(x, .prim op as')], n)
  | .arg a =>
    let (bs, a', n) := coerceIf (c.tagged x && bigLit a) litOf a n
    (bs ++ [(x, .arg a')], n)
  | .call g as =>
    let (bs, as', n) := litArgs (c.paramsTagged g) as n
    (bs ++ [(x, .call g as')], n)
  | .proj .. => ([(x, rhs)], n)

mutual
/-- A body of `c.f` with every big literal at a tagged position bound first (`jps`: the join
points in scope with their parameters; `n`: the next fresh variable). -/
def litCode (c : Ctx) (jps : List (JoinId × List Var)) : Code → Nat → Code × Nat
  | .bind x rhs k, n =>
    let (bs, n) := litBind c x rhs n
    let (k', n) := litCode c jps k n
    (wrap bs k', n)
  | .jp j ps r b k, n =>
    let (b', n) := litCode c ((j, ps) :: jps) b n
    let (k', n) := litCode c ((j, ps) :: jps) k n
    (.jp j ps r b' k', n)
  | .jmp j as, n =>
    let ts := ((jps.lookup j).getD []).map c.tagged
    let (bs, as', n) := litArgs ts as n
    (wrap bs (.jmp j as'), n)
  | .case x alts d, n =>
    let (alts', n) := litAlts c jps alts n
    let (d', n) := litOpt c jps d n
    (.case x alts' d', n)
  | .ret a, n =>
    let (bs, a', n) := coerceIf ((c.L.retWidth c.f).isNone && bigLit a) litOf a n
    (wrap bs (.ret a'), n)
  | .tcall g as, n =>
    let (bs, as', n) := litArgs (c.paramsTagged g) as n
    (wrap bs (.tcall g as'), n)
  | .trap, n => (.trap, n)
def litAlts (c : Ctx) (jps : List (JoinId × List Var)) : List Alt → Nat → List Alt × Nat
  | [], n => ([], n)
  | .mk key b :: rest, n =>
    let (b', n) := litCode c jps b n
    let (rest', n) := litAlts c jps rest n
    (.mk key b' :: rest', n)
def litOpt (c : Ctx) (jps : List (JoinId × List Var)) : Option Code → Nat → Option Code × Nat
  | none, n => (none, n)
  | some b, n =>
    let (b', n) := litCode c jps b n
    (some b', n)
end

/-- Function `f` with its big literals bound (`litCode`), and whether any was (otherwise the body
is `fd`'s). Fresh variables start above every variable of `fd` (`NatDemand.freshBase`) and
`fd.vars`, which becomes the next fresh variable. -/
def litFun (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs) (f : FunId) (fd : Fir.Fun) :
    Fir.Fun × Bool :=
  let c : Ctx := { F, L, W, f, shapes := regShapes L f fd }
  let base := max fd.vars (Own.Plain.NatDemand.freshBase fd)
  let (body, n) := litCode c [] fd.body base
  ({ fd with body, vars := n }, n != base)

/-! ## Rounds -/

/-- Whether running `unboxCode` for `(U, H)` actually inserts at least one `UInt64.ofNat` coercion
in some function of `P` (16-chunk parallel scan on large programs). -/
def hasUnboxChange (F : Fir.Program) (L : Raw.ArrLayout) (Wctx U H : WordDefs)
    (P : Fir.Program) : Bool :=
  let funs := P.funs.toList.toArray
  let n := funs.size
  let checkSlice (lo hi : Nat) : Bool := Id.run do
    for i in [lo:hi] do
      let (f, fd) := funs[i]!
      let c : Ctx := { F, L, W := Wctx, f, shapes := regShapes L f fd, U, H, promote := true }
      let base := max fd.vars (Own.Plain.NatDemand.freshBase fd)
      if (unboxCode c [] .leaf fd.body base).2 != base then
        return true
    return false
  if n < 64 then
    checkSlice 0 n
  else
    let chunks := 16
    let step := (n + chunks - 1) / chunks
    let tasks := (List.range chunks).filterMap fun c =>
      let lo := c * step
      let hi := min n (lo + step)
      if lo < hi then some (Task.spawn fun _ => checkSlice lo hi) else none
    tasks.any fun t => t.get

/-- Apply `boxFun` followed by `litFun` to every function in `P` in 16 parallel chunks,
preserving the exact trie shape of `P.funs`. -/
private def boxAndLitPar (F : Fir.Program) (L' : Raw.ArrLayout) (Wctx U H : WordDefs)
    (promote : Bool) (P : Fir.Program) : Fir.Program × Bool :=
  let funs := P.funs.toList.toArray
  let n := funs.size
  let runSlice (lo hi : Nat) : Array (FunId × Fir.Fun) × Bool := Id.run do
    let mut out : Array (FunId × Fir.Fun) := Array.mkEmpty (hi - lo)
    let mut ch := false
    for i in [lo:hi] do
      let (f, fd) := funs[i]!
      let (fd1, ch1) := boxFun F L' Wctx f fd U H promote
      let (fd2, ch2) := litFun F L' Wctx f fd1
      out := out.push (f, fd2)
      if ch1 || ch2 then ch := true
    return (out, ch)
  let (pairs, changed) :=
    if n < 64 then
      let (arr, ch) := runSlice 0 n
      (#[arr], ch)
    else
      let chunks := 16
      let step := (n + chunks - 1) / chunks
      let tasks := (List.range chunks).filterMap fun c =>
        let lo := c * step
        let hi := min n (lo + step)
        if lo < hi then some (Task.spawn fun _ => runSlice lo hi) else none
      tasks.foldl (init := (#[], false)) fun (acc, ch) t =>
        let (arr, ch') := t.get
        (acc.push arr, ch || ch')
  let mapped : Std.HashMap FunId Fir.Fun :=
    pairs.foldl (init := Std.HashMap.emptyWithCapacity n) fun m arr =>
      arr.foldl (init := m) fun m (f, fd) => m.insert f fd
  let funs' := Own.Plain.AlphaRename.mapWithKeyAux
    (fun f fd => mapped.getD f fd) 0 1 P.funs
  ({ P with funs := funs' }, changed)

/-- Layout, active word set, promoted parameters, hoisted projections, and whether this round runs
the pre-unboxing step (`promote = true`) or the standard boxing step (`promote = false`). -/
def roundState (F : Fir.Program) (L : Raw.ArrLayout) (P : Fir.Program) :
    Raw.ArrLayout × WordDefs × WordDefs × WordDefs × Bool :=
  let W := wordDefs F L
  let Wopt := optWordDefs F L
  let U := promoteWordParams F W Wopt
  let Wunion := unionWordDefs W U
  let Lunion := cellsLayout Wunion L
  let H := hoistUnboxVars F Lunion Wunion U
  let promote := !U.vars.toList.isEmpty && hasUnboxChange F Lunion Wunion U H P
  if promote then (Lunion, Wunion, U, H, true) else (cellsLayout W L, W, {}, {}, false)

/-- One round: the layout of `P` as `ArrayInline.lowerNative` computes it and its word-defined
registers; every function with its coercions (`boxFun`, running parameter pre-unboxing first if
any promoted `w64` parameters exist), then with its big literals bound (`litFun`, under the same
layout); and whether anything changed. The function tables are mapped in place, so each function
id keeps exactly its own entry whatever the shape of the table's trie. -/
def round (P : Fir.Program) : Fir.Program × Bool :=
  let F := Own.Plain.plainLowerFirPar 12 P
  let L := ArrayNative.verifiedArrLayoutCells F
  let (L', Wctx, U, H, promote) := roundState F L P
  boxAndLitPar F L' Wctx U H promote P

/-- Like `round`, also returning the lowered `F` and checked `(L, arrOk)` computed on `P`
so callers can reuse `(F, L, arrOk)` when the final round makes no changes. -/
def roundWithLayout (P : Fir.Program) :
    Fir.Program × Bool × Fir.Program × Raw.ArrLayout × Bool :=
  let F := Own.Plain.plainLowerFirPar 12 P
  let (L, arrOk) := ArrayNative.verifiedArrLayoutCellsChecked F
  let (L', Wctx, U, H, promote) := roundState F L P
  let (P', ch) := boxAndLitPar F L' Wctx U H promote P
  (P', ch, F, L, arrOk)

/-- **The pass** (`run`), also returning `some (F, L, arrOk)` from the final fixed-point round
when `roundWithLayout` terminates with `changed = false` (`F = plainLowerFirPar 12 P`,
`(L, arrOk) = verifiedArrLayoutCellsChecked F`), avoiding a redundant full `ShapeInfer.runCells`
recomputation in `ArrayInline.lowerPublic`. -/
def runWithLayout (P : Fir.Program) :
    Fir.Program × Option (Fir.Program × Raw.ArrLayout × Bool) := go 4 P
where
  go : Nat → Fir.Program → Fir.Program × Option (Fir.Program × Raw.ArrLayout × Bool)
    | 0, P => (P, none)
    | fuel + 1, P =>
      let (P', changed, F, L, arrOk) := roundWithLayout P
      if changed then go fuel (Own.Plain.AlphaRename.run P') else (P, some (F, L, arrOk))

/-- **The pass**: rounds until one changes nothing (each round only adds coercions; a round can
change the layout, and so the word-defined registers, of the next), binders renumbered after
each round that changed something (`AlphaRename.run`). -/
def run (P : Fir.Program) : Fir.Program := go 4 P
where
  go : Nat → Fir.Program → Fir.Program
    | 0, P => P
    | fuel + 1, P =>
      let (P', changed) := round P
      if changed then go fuel (Own.Plain.AlphaRename.run P') else P

/-- Parameterized round for typed export boundaries (`StreamShell` packed `ByteArray`, multi-root
packed exports). No-op when `verifiedArrLayoutCellsWith` fails `arrLayoutOkWith expParams`. -/
def roundWith (expParams : Raw.ExportParamShapes)
    (rootParams : Src.NatMap (List Shape.Shape))
    (seedDynDatas : List Fir.ShapeInfer.DynData := [])
    (P : Fir.Program) : Fir.Program × Bool :=
  let F := Own.Plain.plainLowerFirPar 12 P
  let L := ArrayNative.verifiedArrLayoutCellsWith expParams rootParams seedDynDatas F
  if Raw.arrLayoutOkWith expParams F L then
    let (L', Wctx, U, H, promote) := roundState F L P
    boxAndLitPar F L' Wctx U H promote P
  else (P, false)

/-- Parameterized `Box.run` for typed export boundaries. -/
def runWith (expParams : Raw.ExportParamShapes)
    (rootParams : Src.NatMap (List Shape.Shape))
    (seedDynDatas : List Fir.ShapeInfer.DynData := [])
    (P : Fir.Program) : Fir.Program := go 4 P
where
  go : Nat → Fir.Program → Fir.Program
    | 0, P => P
    | fuel + 1, P =>
      let (P', changed) := roundWith expParams rootParams seedDynDatas P
      if changed then go fuel (Own.Plain.AlphaRename.run P') else P

end IxCC.Cfg.Rc.NatCells.Box
