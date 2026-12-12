import IxCCAiur.Compression.Refine.StarkVerifier.BatchBasic
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier1
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier2
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier3

/-! # The layout of the claimed values at `z₀` (`Refine.StarkVerifier.BatchPins`)

`StarkVerifier::pinned_width` is the number of values claimed at `z₀` for an active circuit
(`pinnedWidth`), `StarkVerifier::shard_pins_ok` checks one shard's claimed values against the
active circuits (`shardPinsOk`) and `StarkVerifier::pins_ok` every shard's (`pinsOk`). The
deployed functions compare lengths as field elements; the lengths are below `2^56` (the
reader's count bound) and the widths below `2^17` (the key's `u16` widths), so the comparison
is the mirror's comparison of naturals. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Refine.ProofDes (headersL proofsL messagesL roundL extssL extsL countBound)

/-! ## Mirror lists -/

theorem circuits_eq_cons {C : SysCircuitList} {x : SysCircuit} {xs : List SysCircuit}
    (e : circuitsL C = x :: xs) : ∃ Cr, C = .cons x Cr ∧ circuitsL Cr = xs := by
  cases C with
  | nil => simp [circuitsL] at e
  | cons y Cr =>
    simp only [circuitsL, List.cons.injEq] at e
    exact ⟨Cr, by rw [e.1], e.2⟩

theorem circuits_eq_nil {C : SysCircuitList} (e : circuitsL C = []) : C = .nil := by
  cases C with
  | nil => rfl
  | cons _ _ => simp [circuitsL] at e

theorem optIdxs_eq_cons {I : OptIdxList} {x : OptIdx} {xs : List OptIdx}
    (e : optIdxsL I = x :: xs) : ∃ Ir, I = .cons x Ir ∧ optIdxsL Ir = xs := by
  cases I with
  | nil => simp [optIdxsL] at e
  | cons y Ir =>
    simp only [optIdxsL, List.cons.injEq] at e
    exact ⟨Ir, by rw [e.1], e.2⟩

theorem natList_eq_cons {A : NatList} {x : Nat} {xs : List Nat}
    (e : A.toL = x :: xs) : ∃ Ar, A = .cons x Ar ∧ Ar.toL = xs := by
  cases A with
  | nil => simp [NatList.toL] at e
  | cons y Ar =>
    simp only [NatList.toL, List.cons.injEq] at e
    exact ⟨Ar, by rw [e.1], e.2⟩

theorem extss_eq_cons {E : ExtGlListList} {x : ExtGlList} {xs : List ExtGlList}
    (e : extssL E = x :: xs) : ∃ Er, E = .cons x Er ∧ extssL Er = xs := by
  cases E with
  | nil => simp [extssL] at e
  | cons y Er =>
    simp only [extssL, List.cons.injEq] at e
    exact ⟨Er, by rw [e.1], e.2⟩

theorem extss_eq_nil {E : ExtGlListList} (e : extssL E = []) : E = .nil := by
  cases E with
  | nil => rfl
  | cons _ _ => simp [extssL] at e

theorem extGlListLen_eq_pins : ∀ es : ExtGlList, extGlListLen es = (extsL es).length
  | .nil => rfl
  | .cons _ rest => by
    rw [extGlListLen, extGlListLen_eq_pins rest]
    simp [extsL]
    omega

/-! ## `pinned_width` -/

/-- **`StarkVerifier::pinned_width(circ, prep)`** is `pinnedWidth`, for a circuit whose widths
sum below the field order. -/
theorem pinned_width_refines {c : SysCircuit} {o : OptIdx} {cv ov r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hc : RepSysCircuit h c cv) (ho : RepOptIdx h o ov)
    (ob : ObsFn W "StarkVerifier::pinned_width" [cv, ov] h r h' cs) :
    h' = h ∧ r = natV (pinnedWidth c o) := by
  obtain ⟨nv, zv, lv, rfl, -⟩ := hc
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::pinned_width».obs ob with
    ⟨_, _, _, _, _, _, _, _, _, _, hcirc, hprep, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hcirc, -, hprep, hh, hadd, -⟩
  · simp only [Value.construct.injEq, List.cons.injEq, true_and] at hcirc
    cases o with
    | noIdx => exact ⟨hh, by rw [hr, ← hcirc.2.2.2.2.2.2.1]; rfl⟩
    | someIdx i =>
      obtain ⟨rfl, -⟩ := ho
      simp at hprep
  · simp only [Value.construct.injEq, List.cons.injEq, true_and] at hcirc
    cases o with
    | noIdx =>
      rw [ho] at hprep
      simp at hprep
    | someIdx i =>
      rw [← hcirc.2.2.2.2.2.2.1, ← hcirc.2.2.2.2.2.2.2.1] at hadd
      simp only [evalBinOp] at hadd
      cases hadd
      exact ⟨hh, by simp [pinnedWidth, natV]⟩

/-! ## `shard_pins_ok` -/

theorem natV_eq_one {n : Nat} (hn : n = 0 ∨ n = 1) (e : (natV n : SourceValue F) = .field 1) :
    n = 1 := by
  rcases hn with rfl | rfl
  · simp [natV] at e
  · rfl

theorem shardPinsOk_bit : ∀ (C : SysCircuitList) (I : OptIdxList) (A : NatList)
    (pins : ExtGlListList), shardPinsOk C I A pins = 0 ∨ shardPinsOk C I A pins = 1
  | .nil, _, _, pins => by cases pins <;> simp [shardPinsOk]
  | .cons c crest, I, A, pins => by
    cases I with
    | nil => cases A <;> simp [shardPinsOk]
    | cons prep prest =>
      cases A with
      | nil => simp [shardPinsOk]
      | cons b arest =>
        unfold shardPinsOk
        by_cases hb : b = 0
        · simpa [hb] using shardPinsOk_bit crest prest arest pins
        · cases pins with
          | nil => simp [hb]
          | cons row rows =>
            by_cases hl : extGlListLen row = pinnedWidth c prep
            · simpa [hb, hl] using shardPinsOk_bit crest prest arest rows
            · simp [hb, hl]

/-- **`StarkVerifier::shard_pins_ok(circuits, prep_indices, active, pins)`** is `shardPinsOk`:
the heap is unchanged and the result is the mirror's check. -/
theorem shard_pins_ok_refines
    (Llen : LengthLeaf MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 3]>»
      extNodeEnum) :
    ∀ (C : SysCircuitList) {I : OptIdxList} {A : NatList} {pins : ExtGlListList}
      {cv iv av nv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepSysCircuits h C cv → RepOptIdxs h I iv → RepNatList h A av → RepExtListList h pins nv →
    ProofDes.ExtListListWf countBound pins →
    (∀ c ∈ circuitsL C, c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16) →
    ObsFn W "StarkVerifier::shard_pins_ok" [cv, iv, av, nv] h r h' cs →
    h' = h ∧ r = natV (shardPinsOk C I A pins) := by
  intro C
  induction C with
  | nil =>
    intro I A pins cv iv av nv r h h' cs hC hI hA hP wf hw ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::shard_pins_ok».obs ob with
      ⟨-, ldP, hr, hh, -⟩ | ⟨_, _, _, _, _, _, ldC, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ldC, -⟩
    · rw [← extListNodeEnum_eq] at ldP
      have := extss_eq_nil (repList_nil hP ldP)
      subst this hr hh
      exact ⟨rfl, by simp [shardPinsOk, natV]⟩
    · rw [← circuitNodeEnum_eq] at ldC
      obtain ⟨_, _, e, -⟩ := repList_cons hC ldC
      simp [circuitsL] at e
    · rw [← circuitNodeEnum_eq] at ldC
      obtain ⟨_, _, e, -⟩ := repList_cons hC ldC
      simp [circuitsL] at e
  | cons c crest ih =>
    intro I A pins cv iv av nv r h h' cs hC hI hA hP wf hw ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::shard_pins_ok».obs ob with
      ⟨ldC, -⟩ | ⟨xc, xcr, xp, xpr, xar, _, ldC, ldI, ldA, eRec, -⟩ |
      ⟨xc, xcr, xp, xpr, xb, xar, xrow, xrows, vl, vw, m1, _, m2, _, _, ldC, ldI, ldA, hb0, ldP,
        eLen, ePw, heq, eRec, -⟩
    · rw [← circuitNodeEnum_eq] at ldC
      have := repList_nil hC ldC
      simp [circuitsL] at this
    · rw [← circuitNodeEnum_eq] at ldC
      rw [← optIdxNodeEnum_eq] at ldI
      rw [← fieldNodeEnum_eq] at ldA
      obtain ⟨c', cs', e, hc, hcr⟩ := repList_cons hC ldC
      simp only [circuitsL, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨o, os, eI, -, hIr⟩ := repList_cons hI ldI
      obtain ⟨Ir, rfl, eIr⟩ := optIdxs_eq_cons eI
      obtain ⟨b, bs, eA, hbr, hAr⟩ := repList_cons hA ldA
      obtain ⟨Ar, rfl, eAr⟩ := natList_eq_cons eA
      obtain ⟨hbv, hbc⟩ := hbr
      have hb : b = 0 := natCast_inj hbc (by simp [Canon, p]) (by simpa using (Value.field.inj hbv).symm)
      subst hb
      have hIr' : RepOptIdxs h Ir xpr := by unfold RepOptIdxs; rw [eIr]; exact hIr
      have hAr' : RepNatList h Ar xar := by unfold RepNatList; rw [eAr]; exact hAr
      have := ih hcr hIr' hAr' hP wf (fun c' hm => hw c' (by simp [circuitsL]; exact .inr hm)) eRec
      simpa [shardPinsOk] using this
    · rw [← circuitNodeEnum_eq] at ldC
      rw [← optIdxNodeEnum_eq] at ldI
      rw [← fieldNodeEnum_eq] at ldA
      rw [← extListNodeEnum_eq] at ldP
      obtain ⟨c', cs', e, hc, hcr⟩ := repList_cons hC ldC
      simp only [circuitsL, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨o, os, eI, ho, hIr⟩ := repList_cons hI ldI
      obtain ⟨Ir, rfl, eIr⟩ := optIdxs_eq_cons eI
      obtain ⟨b, bs, eA, hbr, hAr⟩ := repList_cons hA ldA
      obtain ⟨Ar, rfl, eAr⟩ := natList_eq_cons eA
      obtain ⟨hbv, hbc⟩ := hbr
      subst hbv
      have hb : b ≠ 0 := by
        rintro rfl
        exact hb0 (by simp [natV])
      obtain ⟨row, rows', eP, hrow, hrows⟩ := repList_cons hP ldP
      obtain ⟨Pr, rfl, ePr⟩ := extss_eq_cons eP
      obtain ⟨e1, rfl⟩ := Llen RepExt hrow eLen
      rw [e1] at ePw
      obtain ⟨e2, rfl⟩ := pinned_width_refines hc ho ePw
      rw [e2] at eRec
      have hwc := hw c (by simp [circuitsL])
      have hrowlen : (extsL row).length < countBound :=
        (wf.2 row (by simp [extssL])).1
      have hlen : (extsL row).length = pinnedWidth c o := by
        refine natCast_inj ?_ ?_ (Value.field.inj heq)
        · have hp : p = 18446744069414584321 := rfl
          have hcb : countBound = 2 ^ 56 := rfl
          unfold Canon; omega
        · have hp : p = 18446744069414584321 := rfl
          unfold Canon pinnedWidth; split <;> omega
      have hIr' : RepOptIdxs h Ir xpr := by unfold RepOptIdxs; rw [eIr]; exact hIr
      have hAr' : RepNatList h Ar xar := by unfold RepNatList; rw [eAr]; exact hAr
      have hPr' : RepExtListList h Pr xrows := by unfold RepExtListList; rw [ePr]; exact hrows
      have wf' : ProofDes.ExtListListWf countBound Pr :=
        ⟨by have := wf.1; simp [extssL] at this; omega,
          fun es hm => wf.2 es (by simp [extssL]; exact .inr hm)⟩
      have := ih hcr hIr' hAr' hPr' wf' (fun c' hm => hw c' (by simp [circuitsL]; exact .inr hm))
        eRec
      simpa [shardPinsOk, hb, extGlListLen_eq_pins, hlen] using this

/-! ## `pins_ok` -/

theorem pinsOk_bit (C : SysCircuitList) (I : OptIdxList) :
    ∀ (H : ShardHeaderList) (P : OpenedRound), pinsOk C I H P = 0 ∨ pinsOk C I H P = 1
  | .nil, P => by cases P <;> simp [pinsOk]
  | .cons hd rest, P => by
    cases P with
    | nil => simp [pinsOk]
    | cons pins prest =>
      by_cases hs : shardPinsOk C I hd.active pins = 0
      · simp [pinsOk, hs]
      · simpa [pinsOk, hs] using pinsOk_bit C I rest prest

/-- **`StarkVerifier::pins_ok(circuits, prep_indices, headers, pinned)`** is `pinsOk`. -/
theorem pins_ok_refines
    (Llen : LengthLeaf MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 3]>»
      extNodeEnum) :
    ∀ (H : ShardHeaderList) {C : SysCircuitList} {I : OptIdxList} {P : OpenedRound}
      {cv iv hv pv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepSysCircuits h C cv → RepOptIdxs h I iv → RepHeaders h H hv → RepRound h P pv →
    ProofDes.OpenedRoundWf countBound P →
    (∀ c ∈ circuitsL C, c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16) →
    ObsFn W "StarkVerifier::pins_ok" [cv, iv, hv, pv] h r h' cs →
    h' = h ∧ r = natV (pinsOk C I H P) := by
  intro H
  induction H with
  | nil =>
    intro C I P cv iv hv pv r h h' cs hC hI hH hP wf hw ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::pins_ok».obs ob with
      ⟨-, ldP, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ldH, -⟩
    · rw [← roundNodeEnum_eq] at ldP
      have := round_eq_nil (repList_nil hP ldP)
      subst this hr hh
      exact ⟨rfl, by simp [pinsOk, natV]⟩
    · rw [← headerNodeEnum_eq] at ldH
      obtain ⟨_, _, e, -⟩ := repList_cons hH ldH
      simp [headersL] at e
  | cons hd Hr ih =>
    intro C I P cv iv hv pv r h h' cs hC hI hH hP wf hw ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::pins_ok».obs ob with
      ⟨ldH, -⟩ |
      ⟨xhr, xpins, xpr, xact, _, _, _, v1, m1, _, _, ldH, ldP, eS, hv1, eRec, -⟩
    · rw [← headerNodeEnum_eq] at ldH
      have := repList_nil hH ldH
      simp [headersL] at this
    · rw [← headerNodeEnum_eq] at ldH
      rw [← roundNodeEnum_eq] at ldP
      obtain ⟨hd', hds, e, hhd, hHr⟩ := repList_cons hH ldH
      simp only [headersL, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨pins, ps, eP, hpins, hPr⟩ := repList_cons hP ldP
      obtain ⟨Pr, rfl, ePr⟩ := round_eq_cons eP
      obtain ⟨av, _, _, _, hmk, hact, -⟩ := hhd
      simp only [Value.construct.injEq, List.cons.injEq, true_and] at hmk
      obtain ⟨rfl, -⟩ := hmk
      have wfp : ProofDes.ExtListListWf countBound pins := wf.2 pins (by simp [roundL])
      obtain ⟨e1, rfl⟩ := shard_pins_ok_refines Llen C hC hI hact hpins wfp hw eS
      rw [e1] at eRec
      have hsp := natV_eq_one (shardPinsOk_bit _ _ _ _) hv1
      have hPr' : RepRound h Pr xpr := by unfold RepRound; rw [ePr]; exact hPr
      have wf' : ProofDes.OpenedRoundWf countBound Pr :=
        ⟨by have := wf.1; simp [roundL] at this; omega,
          fun es hm => wf.2 es (by simp [roundL]; exact .inr hm)⟩
      have := ih hC hI hHr hPr' wf' hw eRec
      simpa [pinsOk, hsp] using this

end Refine.StarkVerifier
