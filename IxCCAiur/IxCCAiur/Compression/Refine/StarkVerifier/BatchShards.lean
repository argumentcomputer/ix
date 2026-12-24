import IxCCAiur.Compression.Refine.StarkVerifier.BatchShardLeaf
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier1
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier2
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier3

/-! # The shard loop (`Refine.StarkVerifier.BatchShards`)

`StarkVerifier::next_pins` splits the claimed values at `z₀` into the next shard's and the rest
(`nextPins`, `restPins`; a fresh empty list once they are exhausted), and
`StarkVerifier::verify_shards` runs `verify_shard` on every header and proof in turn, summing
the shards' last accumulators: it is `verifyShardsWithFloor 1`. The shard index stays
canonical because the shards after it are counted below the field order. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Refine.ProofDes (headersL proofsL messagesL roundL extssL extsL countBound)

/-- **`StarkVerifier::next_pins(pinned)`** returns the next shard's claimed values at `z₀`
(`nextPins`) and the rest (`restPins`). -/
theorem next_pins_refines {N : OpenedRound} {nv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hN : RepRound h N nv)
    (ob : ObsFn W "StarkVerifier::next_pins" [nv] h r h' cs) :
    Heap.Extends h h' ∧ ∃ pv rv, r = .tuple [pv, rv] ∧ RepExtListList h' (nextPins N) pv ∧
      RepRound h' (restPins N) rv := by
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::next_pins».obs ob with
    ⟨m, ld, hr, hm, hh, -⟩ | ⟨xp, xr, ld, hr, hh, -⟩
  · rw [← roundNodeEnum_eq] at ld
    have hN0 := round_eq_nil (repList_nil hN ld)
    subst hN0 hr hh hm
    have ext := Heap.Extends.snoc h
      (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 3]>>»
        "Nil" [])
    refine ⟨ext, _, _, rfl, ?_, repRound_mono ext hN⟩
    show Aiur.Library.List.RepList extListNodeEnum RepExtList _ [] _
    rw [extListNodeEnum_eq]
    exact .nil (by simp)
  · rw [← roundNodeEnum_eq] at ld
    obtain ⟨x, xs, e, hx, ht⟩ := repList_cons hN ld
    obtain ⟨Nr, rfl, hNr⟩ := round_eq_cons e
    subst hr hh
    refine ⟨Heap.Extends.refl _, xp, xr, rfl, hx, ?_⟩
    show Aiur.Library.List.RepList roundNodeEnum RepExtListList _ (roundL Nr) _
    rw [hNr]
    exact ht

/-- The next shard's claimed values are well formed when all of them are. -/
theorem nextPins_wf {N : OpenedRound}
    (wf : ∀ ess ∈ roundL N, ProofDes.ExtListListWf countBound ess) :
    ProofDes.ExtListListWf countBound (nextPins N) := by
  cases N with
  | nil => refine ⟨?_, ?_⟩ <;> simp [nextPins, extssL]
  | cons x _ => exact wf x (by simp [roundL])

theorem restPins_wf {N : OpenedRound}
    (wf : ∀ ess ∈ roundL N, ProofDes.ExtListListWf countBound ess) :
    ∀ ess ∈ roundL (restPins N), ProofDes.ExtListListWf countBound ess := by
  cases N with
  | nil => simp [restPins, roundL]
  | cons x rest => exact fun ess hm => wf ess (by simp [roundL, restPins] at hm ⊢; exact .inr hm)

/-- The hypotheses of the shard loop at one heap: the key, the headers and the proofs in the
layout of `Refine.Rep`. -/
structure ShardsCtx (S : SysKey) (H : ShardHeaderList) (P : ShardProofList) (N : OpenedRound)
    (inp : ByteList) (lch fch z0 : ExtGl) (h : Heap F)
    (sv hv pv nv iv lv fv zv : SourceValue F) : Prop where
  sys : Refine.RepSys h S sv
  sysOk : SysOk S
  headers : Refine.RepShardHeaderList h H hv
  headersWf : ∀ hd ∈ headersL H, ProofDes.ShardHeaderWf countBound hd
  proofs : Refine.RepProofList h P pv
  proofsWf : ∀ q ∈ proofsL P, ProofDes.ShardProofWf countBound q
  pinned : RepRound h N nv
  pinnedWf : ∀ ess ∈ roundL N, ProofDes.ExtListListWf countBound ess
  input : RepBytes h inp iv
  lch : RepExt h lch lv
  fch : RepExt h fch fv
  z0 : RepExt h z0 zv

theorem verify_shards_le {Q : ShardSide} (Lsh : VerifyShardLeaf Q) (Ladd : Eg3AddLeaf)
    (n : Nat) :
    ∀ {S : SysKey} {H : ShardHeaderList} {P : ShardProofList} {N : OpenedRound} {shard : Nat}
      {inp : ByteList} {lch fch z0 acc : ExtGl}
      {sv hv pv nv iv lv fv zv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    cs.length ≤ n →
    ShardsCtx S H P N inp lch fch z0 h sv hv pv nv iv lv fv zv →
    ShardsSide Q S H P N shard inp lch fch z0 →
    shard + (headersL H).length < p → RepExt h acc av →
    ObsFn W "StarkVerifier::verify_shards" [sv, hv, pv, nv, natV shard, iv, lv, fv, zv, av] h r h'
      cs → Bounded cs →
    Heap.Extends h h' ∧ (verifyShardsWithFloor 1 S H P N shard inp lch fch z0 acc).ok = 1 ∧
      RepExt h' (verifyShardsWithFloor 1 S H P N shard inp lch fch z0 acc).lastAcc r := by
  induction n with
  | zero =>
    intro S H P N shard inp lch fch z0 acc sv hv pv nv iv lv fv zv av r h h' cs hcs ctx _ hsh
      hacc ob hb
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shards».obs ob with
      ⟨ldH, ldP, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hcalls⟩
    · rw [← Refine.headerNodeEnum_eq] at ldH
      rw [← Refine.proofNodeEnum_eq] at ldP
      have e1 := headers_eq_nil (by rw [headersL_toL]; exact repList_nil ctx.headers ldH)
      have e2 := proofs_eq_nil (by rw [proofsL_toL]; exact repList_nil ctx.proofs ldP)
      subst e1 e2 hr hh
      exact ⟨Heap.Extends.refl _, by simp [verifyShardsWithFloor], by
        simpa [verifyShardsWithFloor] using hacc⟩
    · subst hcalls
      simp at hcs
  | succ n ih =>
    intro S H P N shard inp lch fch z0 acc sv hv pv nv iv lv fv zv av r h h' cs hcs ctx hside hsh
      hacc ob hb
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shards».obs ob with
      ⟨ldH, ldP, hr, hh, -⟩ |
      ⟨xh, xhr, xp, xpr, m1, csNP, xpins, xprest, vR, m2, csVS, csRec, vS, vA, m3, csAdd,
        ldH, ldP, eNP, eVS, hAdd, eAdd, eRec, hcalls⟩
    · rw [← Refine.headerNodeEnum_eq] at ldH
      rw [← Refine.proofNodeEnum_eq] at ldP
      have e1 := headers_eq_nil (by rw [headersL_toL]; exact repList_nil ctx.headers ldH)
      have e2 := proofs_eq_nil (by rw [proofsL_toL]; exact repList_nil ctx.proofs ldP)
      subst e1 e2 hr hh
      exact ⟨Heap.Extends.refl _, by simp [verifyShardsWithFloor], by
        simpa [verifyShardsWithFloor] using hacc⟩
    · rw [← Refine.headerNodeEnum_eq] at ldH
      rw [← Refine.proofNodeEnum_eq] at ldP
      obtain ⟨hd, hds, eH, hhd, hHr⟩ := repList_cons ctx.headers ldH
      obtain ⟨q, qs, eP, hq, hPr⟩ := repList_cons ctx.proofs ldP
      obtain ⟨Hr, rfl, eHr⟩ := headers_toL_cons eH
      obtain ⟨Pr, rfl, ePr⟩ := proofs_toL_cons eP
      have sub : ∀ {c : Call F} {l : List (Call F)}, c ∈ l →
          (l = csNP ∨ l = csVS ∨ l = csAdd ∨ l = csRec) → c ∈ cs := by
        intro c l hc hl
        rw [hcalls]
        rcases hl with rfl | rfl | rfl | rfl <;> simp [hc]
      have hlen : csRec.length ≤ n := by
        rw [hcalls] at hcs
        simp only [List.length_cons, List.length_append] at hcs
        omega
      -- `next_pins`
      obtain ⟨x1, pv1, rv1, hpr, hpins, hrest⟩ := next_pins_refines ctx.pinned eNP
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      -- `verify_shard`
      have hlenH : (headersL (.cons hd Hr)).length = hds.length + 1 := by
        simp [headersL, headersL_toL, eHr]
      have hcan : Canon shard := by
        unfold Canon
        omega
      obtain ⟨hQ, hside'⟩ := hside
      obtain ⟨x2, hok, hlast⟩ := Lsh (Refine.repSys_mono x1 ctx.sys) ctx.sysOk
        (repShardHeader_mono x1 hhd) (ctx.headersWf hd (by simp [headersL])) hcan
        (Refine.repProof_mono x1 hq) (ctx.proofsWf q (by simp [proofsL])) (RepBytes.mono x1 ctx.input)
        (repExt_mono x1 ctx.lch) (repExt_mono x1 ctx.fch) (repExt_mono x1 ctx.z0)
        (repExtListList_iff_rep.1 hpins) (nextPins_wf ctx.pinnedWf) hQ eVS
        (hb.mono fun c hc => sub hc (.inr (.inl rfl)))
      -- the next index and accumulator
      have hS := natV_add_one hAdd
      subst hS
      obtain ⟨x3, hsum⟩ := Ladd (repExt_mono (x1.trans x2) hacc) hlast eAdd
      have x123 := x1.trans (x2.trans x3)
      have ctx' : ShardsCtx S Hr Pr (restPins N) inp lch fch z0 m3 sv xhr xpr xprest iv lv fv zv :=
        { sys := Refine.repSys_mono x123 ctx.sys
          sysOk := ctx.sysOk
          headers := by
            show Aiur.Library.List.RepList Refine.headerNodeEnum Refine.RepShardHeader _ Hr.toL _
            rw [eHr]
            exact Aiur.Library.List.repList_heapMono₂ _ repShardHeader_mono x123 hHr
          headersWf := fun hd' hm => ctx.headersWf hd' (by simp [headersL]; exact .inr hm)
          proofs := by
            show Aiur.Library.List.RepList Refine.proofNodeEnum Refine.RepProof _ Pr.toL _
            rw [ePr]
            exact Aiur.Library.List.repList_heapMono₂ _ Refine.repProof_mono x123 hPr
          proofsWf := fun q' hm => ctx.proofsWf q' (by simp [proofsL]; exact .inr hm)
          pinned := repRound_mono (x2.trans x3) hrest
          pinnedWf := restPins_wf ctx.pinnedWf
          input := RepBytes.mono x123 ctx.input
          lch := repExt_mono x123 ctx.lch
          fch := repExt_mono x123 ctx.fch
          z0 := repExt_mono x123 ctx.z0 }
      have hsh' : shard + 1 + (headersL Hr).length < p := by
        rw [hlenH] at hsh
        rw [headersL_toL, eHr]
        omega
      obtain ⟨x4, hok', hlast'⟩ := ih hlen ctx' hside' hsh' hsum eRec
        (hb.mono fun c hc => sub hc (.inr (.inr (.inr rfl))))
      refine ⟨x123.trans x4, ?_, ?_⟩
      · simp only [verifyShardsWithFloor, hok]
        simpa using hok'
      · simp only [verifyShardsWithFloor, hok]
        simpa using hlast'

/-- **`StarkVerifier::verify_shards(sys, headers, proofs, pinned, shard, input, β, γ, z₀, acc)`**
is `verifyShardsWithFloor 1`: given the shard verifier's refinement under `Q` and `Q` at every
shard, the mirror accepts and the result is the summed accumulator. -/
theorem verify_shards_refines {Q : ShardSide} (Lsh : VerifyShardLeaf Q) (Ladd : Eg3AddLeaf)
    {S : SysKey} {H : ShardHeaderList} {P : ShardProofList} {N : OpenedRound} {shard : Nat}
    {inp : ByteList} {lch fch z0 acc : ExtGl}
    {sv hv pv nv iv lv fv zv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ctx : ShardsCtx S H P N inp lch fch z0 h sv hv pv nv iv lv fv zv)
    (hside : ShardsSide Q S H P N shard inp lch fch z0)
    (hsh : shard + (headersL H).length < p) (hacc : RepExt h acc av)
    (ob : ObsFn W "StarkVerifier::verify_shards" [sv, hv, pv, nv, natV shard, iv, lv, fv, zv, av]
      h r h' cs) (hb : Bounded cs) :
    Heap.Extends h h' ∧ (verifyShardsWithFloor 1 S H P N shard inp lch fch z0 acc).ok = 1 ∧
      RepExt h' (verifyShardsWithFloor 1 S H P N shard inp lch fch z0 acc).lastAcc r :=
  verify_shards_le Lsh Ladd cs.length (le_refl _) ctx hside hsh hacc ob hb

end Refine.StarkVerifier
