import IxCCAiur.Compression.Refine.Aggr.Dyn
import Ix.Cert.MultiStarkSource.Obs.MEntry
import IxCCAiur.Compression.Refine.Aggr.FixedAllowed
import IxCCAiur.Compression.Refine.Aggr.KeyHeaps

/-! # Binding every historical aggregation child to the authenticated key addresses

`MultiStark::ix_aggr` authenticates the 144-byte allowed blob and passes the
two address pointers to its controller. Each checked load sees the cells
allocated during entry decoding. Dynamic linking also has a separate
external verification, identified by its actual position in the trace. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open B2M16 (Addr64 RepAddr64)

private theorem append_bounded {R : RepIface} {dV dA : Addr64} {l r : List (Call F)}
    (hb : FieldArgsBounded (l ++ r) callBound)
    (hl : FieldArgsBounded l callBound → Good R dV dA l)
    (hr : FieldArgsBounded r callBound → Good R dV dA r) : Good R dV dA (l ++ r) :=
  Good.append (hl (hb.mono fun _ h => List.mem_append_left _ h))
    (hr (hb.mono fun _ h => List.mem_append_right _ h))

private theorem cons_bounded {R : RepIface} {dV dA : Addr64} {n : String}
    {args : List (SourceValue F)} {h : Heap F} {cs : List (Call F)}
    (hb : FieldArgsBounded (⟨n, args, h⟩ :: cs) callBound) (hn : n ≠ avcName)
    (hcs : FieldArgsBounded cs callBound → Good R dV dA cs) :
    Good R dV dA (⟨n, args, h⟩ :: cs) :=
  Good.cons hn (hcs (hb.mono fun _ hm => List.mem_cons_of_mem _ hm))

/-- The two address witnesses come from the entry. Restrict the bound to
each subtrace and discharge the local scope only at the controller call. -/
macro "good_seg_entry" L:term "," hb:ident "," hv:ident "," ha:ident "," ctrl:ident : tactic =>
  `(tactic| (revert $hb; repeat (first
    | (intro _; exact Good.nil _ _ _)
    | (intro hb'; exact (dynamic_link_good $L $ctrl
        (hb'.mono fun _ h => List.mem_cons_of_mem _ h)).realizeCall $hv $ha $ctrl)
    | (intro hb'; refine append_bounded hb' ?_ ?_)
    | (intro hb'; refine cons_bounded hb' (by first
        | exact ne_avc_of_beq_false rfl
        | dsimp only [avcName]; decide +kernel) ?_)
    | (intro hb'; exact (wrap_good $L $ctrl hb').realize $hv $ha $ctrl)
    | (intro hb'; exact (pair_good $L $ctrl hb').realize $hv $ha $ctrl)
    | (intro hb'; exact (pair_structural_good $L $ctrl hb').realize $hv $ha $ctrl)
    | (intro hb'; exact (discharge_binding_good $L $ctrl hb').realize $hv $ha $ctrl)
    | (intro hb'; exact (cross_binding_good $L $ctrl hb').realize $hv $ha $ctrl)
    | (intro hb'; exact (catalog_join_good $L $ctrl hb').realize $hv $ha $ctrl)
    | (intro hb'; exact (discharge_eval_good $L $ctrl hb').realize $hv $ha $ctrl)
    | (intro hb'; exact (range_join_good $L $ctrl hb').realize $hv $ha $ctrl)
    | (intro hb'; exact (range_root_good $L $ctrl hb').realize $hv $ha $ctrl)
    | (intro _; exact (InnerSeg.of_obs (by assumption) (by decide +kernel)).good))))

/-- No caller-supplied key-address or loader-coverage premise is required.
Both pointers are recovered from the authenticated blob before dispatch. -/
theorem ix_aggr_good {R : RepIface} (L : SliceLeaves R) (E : EntryLeaves) : IxAggrGood R := by
  intro ad od r h cs ob hb
  cases MultiStarkSource.Aggregate.Obs.«MultiStark::ix_aggr».obs ob
  all_goals
    rename_i m _ calls _ _ alen stream hash pack digest addr1 idx1 addr2 idx2 _ vi ai
      _ _ _ hintStream hintRead _ hintToField shape trace
    subst alen
    obtain ⟨blob, size, pinned, vRep, aRep, _, _, _, _⟩ :=
      FixedAllowed.entry_blob_using E stream hash pack addr1 idx1 addr2 idx2 vi ai
    have ext := hintStream.heap_extends.trans (hintRead.heap_extends.trans hintToField.heap_extends)
    have hv := vRep.mono ext
    have ha := aRep.mono ext
    subst cs
    refine ⟨blob, size, digest.symm.trans pinned, ?_⟩
    good_seg_entry L, hb, hv, ha, shape

end Refine.Aggr
