import IxCCAiur.Compression.Refine.Aggr.Cced
import Ix.Cert.MultiStarkSource.Obs.MAggrHint2
import Ix.Cert.MultiStarkSource.Obs.MAggrHint3

/-! # The shapes that check pinned children (`Refine.Aggr.Shapes`)

Every aggregation shape except the dynamic link checks its children only through
`aggr_child_check_env_digest`, directly or through `aggr_child_range` and
`aggr_verify_bridge_cert`, and passes its own IxVM and aggregator key digests on unchanged. So
its calls are good for those two digests: they consist of records of non-checking functions
with calls without child checks (`InnerSeg`), and of records of checking functions with good
calls. The tactic `good_seg` assembles this from a shape's path lemma, one shape per lemma,
bottom-up. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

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

/-- Assemble `Good` of a call list using only `cced_good` and inner calls, threading
`FieldArgsBounded` in `O(1)` per list node without `simp`. -/
macro "good_seg_cced" L:term "," hb:ident : tactic =>
  `(tactic| (revert $hb; repeat (first
    | (intro _; exact Good.nil _ _ _)
    | (intro hb'; refine good_append_fab hb' ?_ ?_)
    | (intro hb'; refine good_cons_fab hb' (by first | exact ne_avc_of_beq_false rfl | (dsimp only [avcName]; decide +kernel)) ?_)
    | (intro hb'; exact cced_good $L (by assumption) hb')
    | (intro _; exact (InnerSeg.of_obs (by assumption) (by decide +kernel)).good))))

theorem child_range_good {R : RepIface} (L : SliceLeaves R)
    {key dv da vi ai ad r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_child_range" [key, dv, da, vi, ai, ad] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good R dv da cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_child_range».obs ob
  all_goals try subst cs
  all_goals good_seg_cced L, hb

theorem bridge_cert_good {R : RepIface} (L : SliceLeaves R)
    {sp bd cc dv da vi ai ad r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_verify_bridge_cert" [sp, bd, cc, dv, da, vi, ai, ad] h r h'
      cs)
    (hb : FieldArgsBounded cs callBound) : Good R dv da cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_bridge_cert».obs ob
  all_goals try subst cs
  all_goals good_seg_cced L, hb

/-- Assemble `Good` of a call list from `cced_good`, `child_range_good`, `bridge_cert_good`,
and inner calls, threading `FieldArgsBounded` in `O(1)` per list node. -/
macro "good_seg" L:term "," hb:ident : tactic =>
  `(tactic| (revert $hb; repeat (first
    | (intro _; exact Good.nil _ _ _)
    | (intro hb'; refine good_append_fab hb' ?_ ?_)
    | (intro hb'; refine good_cons_fab hb' (by first | exact ne_avc_of_beq_false rfl | (dsimp only [avcName]; decide +kernel)) ?_)
    | (intro hb'; exact cced_good $L (by assumption) hb')
    | (intro hb'; exact child_range_good $L (by assumption) hb')
    | (intro hb'; exact bridge_cert_good $L (by assumption) hb')
    | (intro _; exact (InnerSeg.of_obs (by assumption) (by decide +kernel)).good))))

theorem wrap_good {R : RepIface} (L : SliceLeaves R)
    {kd dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_wrap" [kd, dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good R dv da cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_wrap».obs ob
  all_goals try subst cs
  all_goals good_seg L, hb

theorem pair_good {R : RepIface} (L : SliceLeaves R)
    {lk rk dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good R dv da cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_pair».obs ob
  all_goals try subst cs
  all_goals good_seg L, hb

theorem pair_structural_good {R : RepIface} (L : SliceLeaves R)
    {lk rk dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good R dv da cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_pair_structural».obs ob
  all_goals try subst cs
  all_goals good_seg L, hb

theorem discharge_binding_good {R : RepIface} (L : SliceLeaves R)
    {kd dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_discharge_binding" [kd, dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good R dv da cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_discharge_binding».obs ob
  all_goals try subst cs
  all_goals good_seg L, hb

theorem cross_binding_good {R : RepIface} (L : SliceLeaves R)
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_cross_binding" [dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good R dv da cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_cross_binding».obs ob
  all_goals try subst cs
  all_goals good_seg L, hb

theorem catalog_join_good {R : RepIface} (L : SliceLeaves R)
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_catalog_join" [dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good R dv da cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_catalog_join».obs ob
  all_goals try subst cs
  all_goals good_seg L, hb

theorem discharge_eval_good {R : RepIface} (L : SliceLeaves R)
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_discharge_eval" [dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good R dv da cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_discharge_eval».obs ob
  all_goals try subst cs
  all_goals good_seg L, hb

theorem range_join_good {R : RepIface} (L : SliceLeaves R)
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_range_join" [dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good R dv da cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_range_join».obs ob
  all_goals try subst cs
  all_goals good_seg L, hb

theorem range_root_good {R : RepIface} (L : SliceLeaves R)
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_range_root" [dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) : Good R dv da cs := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_range_root».obs ob
  all_goals try subst cs
  all_goals good_seg L, hb

end Refine.Aggr
