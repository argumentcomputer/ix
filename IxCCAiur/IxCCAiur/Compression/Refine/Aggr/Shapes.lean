import IxCCAiur.Compression.Refine.Aggr.Cced
import Ix.Cert.MultiStarkSource.Obs.MAggrHint2
import Ix.Cert.MultiStarkSource.Obs.MAggrHint3

/-! # The shapes that check 64-byte `B2M16` pinned children (`Refine.Aggr.Shapes`)

Every aggregation shape except the dynamic link checks its children only through
`aggr_child_check_env_digest`, directly or through `aggr_child_range` and
`aggr_verify_bridge_cert`, and passes its own 64-byte IxVM and aggregator key addresses
(`B2M16::Address64Ref`) on unchanged. So its calls are 64-byte good (`Good64 R aV aA`) for those
two addresses: they consist of records of non-checking functions with calls without child checks
(`InnerSeg`), and of records of checking functions with good calls. The tactic `good_seg`
assembles this from a shape's path lemma, one shape per lemma, bottom-up, threading `RepAddr64`
through heap extensions via `rep_addr64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Refine.Aggr.B2M16 (Addr64 RepAddr64)

theorem ne_avc_of_beq_false {n : String} (h : (n == avcName) = false) : n ≠ avcName :=
  fun he => by simp [he] at h

theorem Good.cons_ne {R : RepIface} {dV dA : SourceValue F} {n : String}
    {args : List (SourceValue F)} {h : Heap F} {cs : List (Call F)} (hn : n ≠ avcName)
    (hg : Good R dV dA cs) : Good R dV dA (⟨n, args, h⟩ :: cs) :=
  Good.cons hn hg

theorem good_append_fab {R : RepIface} {dV dA : SourceValue F} {l r : List (Call F)}
    (hb : FieldArgsBounded (l ++ r) callBound)
    (hl : FieldArgsBounded l callBound → Good R dV dA l)
    (hr : FieldArgsBounded r callBound → Good R dV dA r) : Good R dV dA (l ++ r) :=
  Good.append (hl (hb.mono fun _ h => List.mem_append_left _ h))
    (hr (hb.mono fun _ h => List.mem_append_right _ h))

theorem good_cons_fab {R : RepIface} {dV dA : SourceValue F} {n : String}
    {args : List (SourceValue F)} {h : Heap F} {cs : List (Call F)}
    (hb : FieldArgsBounded (⟨n, args, h⟩ :: cs) callBound) (hn : n ≠ avcName)
    (hcs : FieldArgsBounded cs callBound → Good R dV dA cs) :
    Good R dV dA (⟨n, args, h⟩ :: cs) :=
  Good.cons hn (hcs (hb.mono fun _ hm => List.mem_cons_of_mem _ hm))

theorem good64_append_fab {R : RepIface} {aV aA : Addr64} {l r : List (Call F)}
    (hb : FieldArgsBounded (l ++ r) callBound)
    (hl : FieldArgsBounded l callBound → Good64 R aV aA l)
    (hr : FieldArgsBounded r callBound → Good64 R aV aA r) : Good64 R aV aA (l ++ r) :=
  Good64.append (hl (hb.mono fun _ h => List.mem_append_left _ h))
    (hr (hb.mono fun _ h => List.mem_append_right _ h))

theorem good64_cons_fab {R : RepIface} {aV aA : Addr64} {n : String}
    {args : List (SourceValue F)} {h : Heap F} {cs : List (Call F)}
    (hb : FieldArgsBounded (⟨n, args, h⟩ :: cs) callBound) (hn : n ≠ avcName)
    (hcs : FieldArgsBounded cs callBound → Good64 R aV aA cs) :
    Good64 R aV aA (⟨n, args, h⟩ :: cs) :=
  Good64.cons hn (hcs (hb.mono fun _ hm => List.mem_cons_of_mem _ hm))

theorem heap_extends_of_eq {h₁ h₂ : Heap F} (e : h₁ = h₂) : Heap.Extends h₁ h₂ :=
  e ▸ Heap.Extends.refl h₁

theorem heap_extends_of_eq_symm {h₁ h₂ : Heap F} (e : h₁ = h₂) : Heap.Extends h₂ h₁ :=
  e ▸ Heap.Extends.refl h₁

theorem heap_extends_snoc_eq {h₁ h₂ : Heap F} {v : SourceValue F} (e : h₂ = h₁ ++ [v]) :
    Heap.Extends h₁ h₂ :=
  e ▸ Heap.Extends.snoc h₁ v

theorem heap_extends_snoc_eq_symm {h₁ h₂ : Heap F} {v : SourceValue F} (e : h₁ ++ [v] = h₂) :
    Heap.Extends h₁ h₂ :=
  e ▸ Heap.Extends.snoc h₁ v

section HeapExtTactic
open Lean Meta Elab Tactic

private def matchSnoc (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``HAppend.hAppend, #[_, _, _, _, a, b] =>
    match b.getAppFn.constName?, b.getAppArgs with
    | some ``List.cons, #[_, v, tl] =>
      if tl.getAppFn.constName? == some ``List.nil then some (a, v) else none
    | _, _ => none
  | some ``List.append, #[_, a, b] =>
    match b.getAppFn.constName?, b.getAppArgs with
    | some ``List.cons, #[_, v, tl] =>
      if tl.getAppFn.constName? == some ``List.nil then some (a, v) else none
    | _, _ => none
  | _, _ => none

/-- Prove `RepAddr64 t a v` from a local `RepAddr64 h a v` by chaining `ObsFn.heap_extends`,
`Heap.Extends`, heap equalities, and `Heap.Extends.snoc` steps present in the local context. -/
elab "rep_addr64" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some (_, t, a, v) :=
    (if tgt.isAppOfArity ``Refine.Aggr.B2M16.RepAddr64 3 then
      let args := tgt.getAppArgs
      some ((), args[0]!, args[1]!, args[2]!)
    else none) | throwError "rep_addr64: target is not `RepAddr64`, got {tgt}"
  let lctx ← getLCtx
  let mut srcs : Array (Expr × Expr) := #[]
  let mut edges : Array (Expr × Expr × Expr) := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Refine.Aggr.B2M16.RepAddr64 3 then
      let args := ty.getAppArgs
      if (args[1]! == a && args[2]! == v) ||
          (← withReducible (isDefEq args[1]! a) <&&> withReducible (isDefEq args[2]! v)) then
        srcs := srcs.push (args[0]!, d.toExpr)
    else if ty.isAppOfArity ``Aiur.Generic.SourceSemantics.ObsFn 10 then
      let args := ty.getAppArgs
      let pf ← mkAppM ``Aiur.Generic.SourceSemantics.ObsFn.heap_extends #[d.toExpr]
      edges := edges.push (args[6]!, args[8]!, pf)
    else if ty.isAppOfArity ``Aiur.Heap.Extends 3 then
      let args := ty.getAppArgs
      edges := edges.push (args[1]!, args[2]!, d.toExpr)
    else if ty.isAppOfArity ``Eq 3 then
      let args := ty.getAppArgs
      let eqTy := args[0]!
      if eqTy.isAppOf ``Aiur.Heap then
        let lhs := args[1]!
        let rhs := args[2]!
        edges := edges.push (lhs, rhs, ← mkAppM ``heap_extends_of_eq #[d.toExpr])
        edges := edges.push (rhs, lhs, ← mkAppM ``heap_extends_of_eq_symm #[d.toExpr])
        if let some (pre, _) := matchSnoc rhs then
          edges := edges.push (pre, lhs, ← mkAppM ``heap_extends_snoc_eq #[d.toExpr])
        if let some (pre, _) := matchSnoc lhs then
          edges := edges.push (pre, rhs, ← mkAppM ``heap_extends_snoc_eq_symm #[d.toExpr])
  -- Backward BFS from `t` to any source heap `h` in `srcs`.
  let initPf ← mkAppM ``Aiur.Heap.Extends.refl #[t]
  let mut visited : Array (Expr × Expr) := #[(t, initPf)]
  let mut qIdx : Nat := 0
  let mut found : Option Expr := none
  while qIdx < visited.size && found.isNone do
    let (cur, pfCur) := visited[qIdx]!
    qIdx := qIdx + 1
    for (srcH, hRep) in srcs do
      if cur == srcH || (← withReducible (isDefEq cur srcH)) then
        found := some (← mkAppM ``Refine.Aggr.B2M16.RepAddr64.mono #[pfCur, hRep])
        break
    if found.isSome then break
    if let some (pre, val) := matchSnoc cur then
      let mut seen := false
      for (n, _) in visited do
        if n == pre then seen := true; break
      if !seen then
        let step ← mkAppM ``Aiur.Heap.Extends.snoc #[pre, val]
        let pfNew ← mkAppM ``Aiur.Heap.Extends.trans #[step, pfCur]
        visited := visited.push (pre, pfNew)
    for (u, w, ePf) in edges do
      if w == cur then
        let mut seen := false
        for (n, _) in visited do
          if n == u then seen := true; break
        if !seen then
          let pfNew ← mkAppM ``Aiur.Heap.Extends.trans #[ePf, pfCur]
          visited := visited.push (u, pfNew)
  match found with
  | some pf => (← getMainGoal).assign pf
  | none => throwError "rep_addr64: no heap-extension chain to {t} for {a} / {v}"

end HeapExtTactic

/-- Assemble `Good64` of a call list using only `cced_good` and inner calls, threading
`FieldArgsBounded` in `O(1)` per list node without `simp`. -/
macro "good_seg_cced" L:term "," hb:ident : tactic =>
  `(tactic| (revert $hb; repeat (first
    | (intro _; exact Good64.nil _ _ _)
    | (intro hb'; refine good64_append_fab hb' ?_ ?_)
    | (intro hb'; refine good64_cons_fab hb' (by first | exact ne_avc_of_beq_false rfl | (dsimp only [avcName]; decide +kernel)) ?_)
    | (intro hb'; refine cced_good $L ?_ ?_ (by assumption) hb' <;> rep_addr64)
    | (intro _; exact (InnerSeg.of_obs (by assumption) (by decide +kernel)).good64))))

theorem child_range_good {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {key dv da vi ai ad r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_child_range" [key, dv, da, vi, ai, ad] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good64 R aV aA cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_child_range».obs ob
  subst cs
  good_seg_cced L, hb

theorem bridge_cert_good {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {sp bd cc dv da vi ai ad r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_verify_bridge_cert" [sp, bd, cc, dv, da, vi, ai, ad] h r h'
      cs)
    (hb : FieldArgsBounded cs callBound) : Good64 R aV aA cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_bridge_cert».obs ob
  all_goals subst cs
  all_goals good_seg_cced L, hb

/-- Assemble `Good64` of a call list from `cced_good`, `child_range_good`, `bridge_cert_good`,
and inner calls, threading `FieldArgsBounded` in `O(1)` per list node. -/
macro "good_seg" L:term "," hb:ident : tactic =>
  `(tactic| (revert $hb; repeat (first
    | (intro _; exact Good64.nil _ _ _)
    | (intro hb'; refine good64_append_fab hb' ?_ ?_)
    | (intro hb'; refine good64_cons_fab hb' (by first | exact ne_avc_of_beq_false rfl | (dsimp only [avcName]; decide +kernel)) ?_)
    | (intro hb'; refine cced_good $L ?_ ?_ (by assumption) hb' <;> rep_addr64)
    | (intro hb'; refine child_range_good $L ?_ ?_ (by assumption) hb' <;> rep_addr64)
    | (intro hb'; refine bridge_cert_good $L ?_ ?_ (by assumption) hb' <;> rep_addr64)
    | (intro _; exact (InnerSeg.of_obs (by assumption) (by decide +kernel)).good64))))

theorem wrap_good {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {kd dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_wrap" [kd, dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good64 R aV aA cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_wrap».obs ob
  subst cs
  good_seg L, hb

theorem pair_good {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {lk rk dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good64 R aV aA cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_pair».obs ob
  subst cs
  good_seg L, hb

theorem pair_structural_good {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {lk rk dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good64 R aV aA cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_pair_structural».obs ob
  subst cs
  good_seg L, hb

theorem discharge_binding_good {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {kd dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_discharge_binding" [kd, dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good64 R aV aA cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_discharge_binding».obs ob
  subst cs
  good_seg L, hb

theorem cross_binding_good {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_cross_binding" [dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good64 R aV aA cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_cross_binding».obs ob
  subst cs
  good_seg L, hb

theorem catalog_join_good {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_catalog_join" [dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good64 R aV aA cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_catalog_join».obs ob
  subst cs
  good_seg L, hb

theorem discharge_eval_good {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good64 R aV aA cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_discharge_eval».obs ob
  all_goals subst cs
  all_goals good_seg L, hb

theorem range_join_good {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_range_join" [dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good64 R aV aA cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_range_join».obs ob
  subst cs
  good_seg L, hb

theorem range_root_good {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_range_root" [dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good64 R aV aA cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_range_root».obs ob
  subst cs
  good_seg L, hb

end Refine.Aggr
