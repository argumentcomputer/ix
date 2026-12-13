import IxCCAiur.Compression.Refine.StarkVerifier.BatchShards
import IxCCAiur.Compression.Refine.ProofDes.Struct
import IxCCAiur.Compression.Refine.Range.Assembly
import Ix.Cert.MultiStarkSource.Obs.MAggregation1
import Ix.Cert.MultiStarkSource.Obs.MAggregation2
import Ix.Cert.MultiStarkSource.Obs.MAggregation3

/-! # The range loop of a leaf (`Refine.Range.VerifyRange`)

`Aggregation::aggr_verify_range(sys, headers, pinned, i, shard, n, input, β, γ, z₀, acc)` runs
`n` shards: for each it takes the next header, splits off the next shard's claimed values at
`z₀` (`StarkVerifier::next_pins`), reads the next shard proof from the proof stream at cursor
`i` (`ProofDeserialize::read_proof`), runs `StarkVerifier::verify_shard` with the batch's
challenges and adds the shard's last accumulator to `acc`. It returns the sum and the cursor
after the proofs.

The proofs are not arguments: they are read from the stream. `aggr_verify_range_refines` says
that a run reads `n` well-formed shard proofs `P` (the mirror list), returns the cursor after
their bytes, and, when the shard verifier's mirror-side condition `Q` holds at every shard the
mirror runs on `P` (`ShardsSide`), the mirror `aggrVerifyRangeWithFloor 1` accepts `P` and the
returned sum represents the mirror's residual. -/

set_option autoImplicit false

namespace Refine.Range

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure AggregatePure
open MultiStark (F)
open Refine.ProofDes (headersL proofsL roundL countBound sumSz szProof)
open Refine.StarkVerifier (W Bounded SysOk ShardSide ShardsSide VerifyShardLeaf Eg3AddLeaf
  next_pins_refines nextPins_wf restPins_wf repList_cons headers_toL_cons natV_add_one)

/-- `ProofDeserialize::read_proof(i)` in the layout of `Refine.Rep`: a well-formed shard proof
and the cursor after its bytes. -/
def ReadProofLeaf : Prop :=
  ProofDes.ElemShape "ProofDeserialize::read_proof" Refine.RepProof
    (ProofDes.ShardProofWf countBound) szProof

/-- The callees of `aggr_verify_range` proved elsewhere: the proof reader, the shard verifier
under the mirror-side condition `Q`, and the extension sum. -/
structure RangeLoopLeaves (Q : ShardSide) : Prop where
  readProof : ReadProofLeaf
  verifyShard : VerifyShardLeaf Q
  eg3Add : Eg3AddLeaf

/-- The hypotheses of the range loop at one heap: key, headers, claimed values, the transcript
the shards fork from and the batch challenges. -/
structure RangeCtx (S : SysKey) (H : ShardHeaderList) (N : OpenedRound) (inp : ByteList)
    (lch fch z0 : ExtGl) (h : Heap F) (sv hv nv iv lv fv zv : SourceValue F) : Prop where
  sys : Refine.RepSys h S sv
  sysOk : SysOk S
  headers : Refine.RepShardHeaderList h H hv
  headersWf : ∀ hd ∈ headersL H, ProofDes.ShardHeaderWf countBound hd
  pinned : StarkVerifier.RepRound h N nv
  pinnedWf : ∀ ess ∈ roundL N, ProofDes.ExtListListWf countBound ess
  input : RepBytes h inp iv
  lch : StarkVerifier.RepExt h lch lv
  fch : StarkVerifier.RepExt h fch fv
  z0 : StarkVerifier.RepExt h z0 zv

theorem RangeCtx.mono {S : SysKey} {H : ShardHeaderList} {N : OpenedRound} {inp : ByteList}
    {lch fch z0 : ExtGl} {h h' : Heap F} {sv hv nv iv lv fv zv : SourceValue F}
    (x : Heap.Extends h h') (c : RangeCtx S H N inp lch fch z0 h sv hv nv iv lv fv zv) :
    RangeCtx S H N inp lch fch z0 h' sv hv nv iv lv fv zv :=
  { sys := Refine.repSys_mono x c.sys
    sysOk := c.sysOk
    headers := Aiur.Library.List.repList_heapMono₂ _ Refine.repShardHeader_mono x c.headers
    headersWf := c.headersWf
    pinned := StarkVerifier.repRound_mono x c.pinned
    pinnedWf := c.pinnedWf
    input := RepBytes.mono x c.input
    lch := StarkVerifier.repExt_mono x c.lch
    fch := StarkVerifier.repExt_mono x c.fch
    z0 := StarkVerifier.repExt_mono x c.z0 }

theorem natV_succ_ne_zero {n : Nat} (hn : Canon (n + 1)) :
    (natV (n + 1) : SourceValue F) ≠ .field 0 := by
  intro e
  have := natCast_inj (a := n + 1) (b := 0) hn (by simp [Canon, p]) (by simpa using e)
  omega

theorem sub_one_natV {n : Nat} {v : SourceValue F}
    (e : evalBinOp BinOp.sub (natV (n + 1)) (.field 1) = .ok v) : v = natV n := by
  have : evalBinOp .sub (natV (n + 1) : SourceValue F) (.field 1) =
      .ok (.field (((n + 1 : Nat) : F) - 1)) := rfl
  rw [this] at e
  rw [← Except.ok.inj e]
  simp

theorem sumSz_cons {α : Type} (sz : α → Nat) (x : α) (xs : List α) :
    sumSz sz (x :: xs) = sz x + sumSz sz xs := by
  simp [sumSz]

theorem sumSz_nil {α : Type} (sz : α → Nat) : sumSz sz ([] : List α) = 0 := by
  simp [sumSz]

/-- **The range loop**, by induction on the count `n`. -/
theorem aggr_verify_range_le {Q : ShardSide} (L : RangeLoopLeaves Q) :
    ∀ (n : Nat) {S : SysKey} {H : ShardHeaderList} {N : OpenedRound} {shard : Nat}
      {inp : ByteList} {lch fch z0 acc : ExtGl} {i : F}
      {sv hv nv iv lv fv zv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RangeCtx S H N inp lch fch z0 h sv hv nv iv lv fv zv →
    Canon n → shard + n < p →
    ObsFn W "Aggregation::aggr_verify_range"
      [sv, hv, nv, .field i, natV shard, natV n, iv, lv, fv, zv, av] h r h' cs → Bounded cs →
    Heap.Extends h h' ∧ ∃ (P : ShardProofList) (tv : SourceValue F),
      (proofsL P).length = n ∧ (∀ q ∈ proofsL P, ProofDes.ShardProofWf countBound q) ∧
      r = .tuple [tv, .field (i + (sumSz szProof (proofsL P) : F))] ∧
      (ShardsSide Q S H P N shard inp lch fch z0 → StarkVerifier.RepExt h acc av →
        (aggrVerifyRangeWithFloor 1 S H P N shard n inp lch fch z0 acc).ok = 1 ∧
        StarkVerifier.RepExt h'
          (aggrVerifyRangeWithFloor 1 S H P N shard n inp lch fch z0 acc).residual tv) := by
  intro n
  induction n with
  | zero =>
    intro S H N shard inp lch fch z0 acc i sv hv nv iv lv fv zv av r h h' cs _ _ _ ob _
    rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_range».obs ob with
      ⟨_, hr, hh, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, _⟩
    · subst hr hh
      refine ⟨Heap.Extends.refl _, .nil, av, rfl, by simp [proofsL], by simp [proofsL, sumSz_nil],
        fun _ hacc => ?_⟩
      exact ⟨by simp [aggrVerifyRangeWithFloor], by simpa [aggrVerifyRangeWithFloor] using hacc⟩
    · exact absurd (by simp [natV]) hn
  | succ n ih =>
    intro S H N shard inp lch fch z0 acc i sv hv nv iv lv fv zv av r h h' cs ctx hn hsh ob hb
    rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_range».obs ob with
      ⟨hn0, _, _, _⟩ |
      ⟨xh, xhr, m1, csNP, xpins, xprest, m2, csRP, xp, xj, vR, m3, csVS, csRec, vS, vN, vA, m4,
        csAdd, _, ldH, eNP, eRP, eVS, hS, hN, eAdd, eRec, hcalls⟩
    · exact absurd hn0 (natV_succ_ne_zero hn)
    have sub : ∀ {c : Call F} {l : List (Call F)}, c ∈ l →
        (l = csNP ∨ l = csRP ∨ l = csVS ∨ l = csAdd ∨ l = csRec) → c ∈ cs := by
      intro c l hc hl
      rw [hcalls]
      rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp [hc]
    -- the next header
    rw [← Refine.headerNodeEnum_eq] at ldH
    obtain ⟨hd, hds, eH, hhd, hHr⟩ := repList_cons ctx.headers ldH
    obtain ⟨Hr, rfl, eHr⟩ := headers_toL_cons eH
    -- `next_pins`
    obtain ⟨x1, pv1, rv1, hpr, hpins, hrest⟩ := next_pins_refines ctx.pinned eNP
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpr
    obtain ⟨rfl, rfl⟩ := hpr
    -- `read_proof`
    obtain ⟨x2, q, qv, hqwf, hq, hrq⟩ := L.readProof eRP.erase
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrq
    obtain ⟨rfl, rfl⟩ := hrq
    -- the shard index and count
    have hS' := natV_add_one hS
    subst hS'
    have hN' := sub_one_natV hN
    subst hN'
    have x3 : Heap.Extends m2 m3 := eVS.heap_extends
    have x4 : Heap.Extends m3 m4 := eAdd.heap_extends
    have x14 := x1.trans (x2.trans (x3.trans x4))
    have ctx' : RangeCtx S Hr (restPins N) inp lch fch z0 m4 sv xhr xprest iv lv fv zv :=
      { sys := Refine.repSys_mono x14 ctx.sys
        sysOk := ctx.sysOk
        headers := by
          show Aiur.Library.List.RepList Refine.headerNodeEnum Refine.RepShardHeader _ Hr.toL _
          rw [eHr]
          exact Aiur.Library.List.repList_heapMono₂ _ Refine.repShardHeader_mono x14 hHr
        headersWf := fun hd' hm => ctx.headersWf hd' (by simp [headersL]; exact .inr hm)
        pinned := StarkVerifier.repRound_mono (x2.trans (x3.trans x4)) hrest
        pinnedWf := restPins_wf ctx.pinnedWf
        input := RepBytes.mono x14 ctx.input
        lch := StarkVerifier.repExt_mono x14 ctx.lch
        fch := StarkVerifier.repExt_mono x14 ctx.fch
        z0 := StarkVerifier.repExt_mono x14 ctx.z0 }
    have hcn : Canon n := by unfold Canon at hn ⊢; omega
    obtain ⟨x5, P, tv, hlen, hwf, hr, himp⟩ := ih ctx' hcn (by omega) eRec
      (hb.mono fun c hc => sub hc (.inr (.inr (.inr (.inr rfl)))))
    refine ⟨x14.trans x5, .cons q P, tv, by simp [proofsL, hlen], ?_, ?_, ?_⟩
    · intro q' hm
      simp only [proofsL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hqwf
      · exact hwf q' hm
    · rw [hr]
      simp only [proofsL, sumSz_cons]
      push_cast
      ring_nf
    · rintro ⟨hQ, hside'⟩ hacc
      have hcan : Canon shard := by unfold Canon; omega
      obtain ⟨-, hok, hlast⟩ := L.verifyShard (Refine.repSys_mono (x1.trans x2) ctx.sys)
        ctx.sysOk (Refine.repShardHeader_mono (x1.trans x2) hhd)
        (ctx.headersWf hd (by simp [headersL])) hcan hq hqwf
        (RepBytes.mono (x1.trans x2) ctx.input)
        (StarkVerifier.repExt_mono (x1.trans x2) ctx.lch)
        (StarkVerifier.repExt_mono (x1.trans x2) ctx.fch)
        (StarkVerifier.repExt_mono (x1.trans x2) ctx.z0)
        (StarkVerifier.repExtListList_iff_rep.1 (StarkVerifier.repExtListList_mono x2 hpins))
        (nextPins_wf ctx.pinnedWf) hQ eVS
        (hb.mono fun c hc => sub hc (.inr (.inr (.inl rfl))))
      obtain ⟨-, hsum⟩ := L.eg3Add (StarkVerifier.repExt_mono (x1.trans (x2.trans x3)) hacc)
        hlast eAdd
      obtain ⟨hok', hres'⟩ := himp hside' hsum
      refine ⟨?_, ?_⟩
      · simp only [aggrVerifyRangeWithFloor, hok]
        simpa using hok'
      · simp only [aggrVerifyRangeWithFloor, hok]
        simpa using hres'

/-- **`Aggregation::aggr_verify_range(sys, headers, pinned, i, shard, n, input, β, γ, z₀, acc)`**
reads `n` well-formed shard proofs `P` from cursor `i` and returns the cursor after them; when
the shard verifier's mirror-side condition holds at every shard of the mirror's run, the mirror
`aggrVerifyRangeWithFloor 1` accepts `P` and the returned sum represents its residual. -/
theorem aggr_verify_range_refines {Q : ShardSide} (L : RangeLoopLeaves Q) {n : Nat}
    {S : SysKey} {H : ShardHeaderList} {N : OpenedRound} {shard : Nat}
    {inp : ByteList} {lch fch z0 acc : ExtGl} {i : F}
    {sv hv nv iv lv fv zv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ctx : RangeCtx S H N inp lch fch z0 h sv hv nv iv lv fv zv) (hn : Canon n)
    (hsh : shard + n < p)
    (ob : ObsFn W "Aggregation::aggr_verify_range"
      [sv, hv, nv, .field i, natV shard, natV n, iv, lv, fv, zv, av] h r h' cs) (hb : Bounded cs) :
    Heap.Extends h h' ∧ ∃ (P : ShardProofList) (tv : SourceValue F),
      (proofsL P).length = n ∧ (∀ q ∈ proofsL P, ProofDes.ShardProofWf countBound q) ∧
      r = .tuple [tv, .field (i + (sumSz szProof (proofsL P) : F))] ∧
      (ShardsSide Q S H P N shard inp lch fch z0 → StarkVerifier.RepExt h acc av →
        (aggrVerifyRangeWithFloor 1 S H P N shard n inp lch fch z0 acc).ok = 1 ∧
        StarkVerifier.RepExt h'
          (aggrVerifyRangeWithFloor 1 S H P N shard n inp lch fch z0 acc).residual tv) :=
  aggr_verify_range_le L n ctx hn hsh ob hb

end Refine.Range
