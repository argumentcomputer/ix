import IxCCAiur.Compression.Refine.StarkVerifier.OodComp
import IxCCAiur.Compression.Refine.StarkVerifier.OodSel
import IxCCAiur.Compression.Refine.StarkVerifier.OodQd
import IxCCAiur.Compression.Refine.StarkVerifier.OodU8

/-! # The out-of-domain checks of a shard (`Refine.StarkVerifier`)

`StarkVerifier::ood_loop` walks a shard's active circuits with their fixed-trace indices, log
heights, lookup sums and opened rows, and checks for each that the composition polynomial at
`ζ`, divided by the vanishing polynomial, is the quotient reassembled from its opened chunks
(`ood_loop_refines`, the mirror's `oodLoop`).

The deployed checks are the mirror's on the inputs a decoded key and proof have
(`OodKeyOk`, `RoundShort`, `PrepShort`): a log height is checked below `32` by the byte
table, row widths are compared in the field (rows shorter than `p`), and a circuit with a
fixed-trace index has a fixed trace of nonzero width, so the deployed function's empty fixed rows
for a proof without a fixed round fail the width check where the mirror rejects. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open IxVM.Refinement.Ingress (binop_add binop_sub binop_mul)

/-! ## Lists of the loop -/

theorem SysCircuitList.toL_eq_cons {ls : SysCircuitList} {a : SysCircuit} {l : List SysCircuit}
    (h : ls.toL = a :: l) : ∃ rest, ls = .cons a rest ∧ rest.toL = l := by
  cases ls with
  | nil => simp [SysCircuitList.toL] at h
  | cons x rest =>
    simp only [SysCircuitList.toL, List.cons.injEq] at h
    exact ⟨rest, by rw [h.1], h.2⟩

theorem SysCircuitList.toL_eq_nil {ls : SysCircuitList} (h : ls.toL = []) : ls = .nil := by
  cases ls with
  | nil => rfl
  | cons _ _ => simp [SysCircuitList.toL] at h

theorem OptIdxList.toL_eq_cons {ls : OptIdxList} {a : OptIdx} {l : List OptIdx}
    (h : ls.toL = a :: l) : ∃ rest, ls = .cons a rest ∧ rest.toL = l := by
  cases ls with
  | nil => simp [OptIdxList.toL] at h
  | cons x rest =>
    simp only [OptIdxList.toL, List.cons.injEq] at h
    exact ⟨rest, by rw [h.1], h.2⟩

theorem OptIdxList.toL_eq_nil {ls : OptIdxList} (h : ls.toL = []) : ls = .nil := by
  cases ls with
  | nil => rfl
  | cons _ _ => simp [OptIdxList.toL] at h

theorem roundShort_cons {m : ExtGlListList} {rest : OpenedRound} (h : RoundShort (.cons m rest)) :
    (∀ row ∈ m.toL, extGlListLen row < p) ∧ RoundShort rest :=
  ⟨h m (by simp [OpenedRound.toL]), fun m' hm' => h m' (by simp [OpenedRound.toL, hm'])⟩

/-! ## The loop's checks -/

/-- An asserted `Fields::is_zero(a - b) = 1` on canonical naturals is `a = b`. -/
theorem is_zero_sub {a b : Nat} {v w : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ha : Canon a) (hb : Canon b) (e1 : evalBinOp .sub (natV a) (natV b) = .ok v)
    (e2 : ObsFn W "Fields::is_zero" [v] h w h' cs) (e3 : w = .field 1) : a = b ∧ h' = h := by
  rw [binop_sub e1] at e2
  obtain ⟨rfl, rfl⟩ := Refine.Pcs.fields_is_zero_spec e2.erase
  refine ⟨natCast_inj ha hb ?_, rfl⟩
  by_cases hz : ((a : F) - (b : F)) = 0
  · exact sub_eq_zero.mp hz
  · simp [hz] at e3

theorem lt_p_of_lt {n : Nat} (h : n < 2 ^ 32) : n < p := by
  unfold p
  have : (2 : Nat) ^ 32 < Aiur.Library.U32.Goldilocks.modulus := by decide
  omega

theorem natV_eq_one {n : Nat} (hn : n = 0 ∨ n = 1) (e : natV n = .field 1) : n = 1 := by
  rcases hn with rfl | rfl
  · simp at e
  · rfl

theorem glPow2_canon (k : Nat) : Canon (glPow2 k) := by
  cases k with
  | zero => unfold Canon p; decide
  | succ k => exact Refine.Pcs.glAdd_canon _ _

theorem extOne_ok : ExtOk extOne := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold Canon p <;> decide

theorem quotientDegreeOf_canon (md : Nat) : Canon (quotientDegreeOf md) := by
  unfold Canon p quotientDegreeOf
  split_ifs <;> decide

/-- The fixed rows `oodPrepRows` hands a circuit are short, and so is the rest of the fixed
round. -/
theorem prepRows_short {po : PreprocessedOpt} {oi : OptIdx} (h : PrepShort po)
    (hok : (oodPrepRows po oi).ok = 1) :
    Canon (extGlListLen (oodPrepRows po oi).prep) ∧
      Canon (extGlListLen (oodPrepRows po oi).prepNext) ∧ PrepShort (oodPrepRows po oi).nextOpt := by
  cases oi with
  | noIdx => exact ⟨canon_zero, canon_zero, h⟩
  | someIdx j =>
    cases po with
    | noPreprocessed => simp [oodPrepRows] at hok
    | somePreprocessed rd =>
      match rd, h with
      | .cons (.cons p0 (.cons p1 .nil)) rest, h =>
        obtain ⟨hm, hr⟩ := roundShort_cons h
        exact ⟨hm p0 (by simp [ExtGlListList.toL]), hm p1 (by simp [ExtGlListList.toL]), hr⟩
      | .nil, _ => simp [oodPrepRows] at hok
      | .cons .nil _, _ => simp [oodPrepRows] at hok
      | .cons (.cons _ .nil) _, _ => simp [oodPrepRows] at hok
      | .cons (.cons _ (.cons _ (.cons _ _))) _, _ => simp [oodPrepRows] at hok

/-- **One step of `oodLoop`**: when every check on the first circuit passes, the loop goes on
with the rest. -/
theorem oodLoop_cons_step {circ : SysCircuit} {crest : SysCircuitList} {oi : OptIdx}
    {pirest : OptIdxList} {ld : Nat} {ldrest : NatList} {naccp : ExtGl} {accrest : ExtGlList}
    {main mainNext s2row s2next qrow : ExtGlList} {s1rest s2rest qrest : OpenedRound}
    {po : PreprocessedOpt} {accp lch fch alpha zeta : ExtGl}
    (hld : ld < 32) (hprok : (oodPrepRows po oi).ok = 1)
    (hw1 : extGlListLen main = circ.mainWidth) (hw2 : extGlListLen mainNext = circ.mainWidth)
    (hw3 : extGlListLen s2row = circ.stage2Width) (hw4 : extGlListLen s2next = circ.stage2Width)
    (hw5 : extGlListLen (oodPrepRows po oi).prep = circ.prepWidth)
    (hw6 : extGlListLen (oodPrepRows po oi).prepNext = circ.prepWidth)
    (hzh : extIsZero (extSub (traceSelectors zeta ld).zetaPowN extOne) = 0)
    (hph : circ.prepHeight ≠ 0 → glPow2 ld = circ.prepHeight)
    (hq3 : extGlListLen qrow = quotientDegreeOf circ.maxDegree + quotientDegreeOf circ.maxDegree +
      quotientDegreeOf circ.maxDegree)
    (hEq : extEq (extMul (oodComposition circ.nodes circ.nodeCount circ.zeros circ.lookups
        circ.lookupGroupSize ⟨main, mainNext, (oodPrepRows po oi).prep, (oodPrepRows po oi).prepNext,
          s2row, s2next, buildPublics lch fch accp naccp, (traceSelectors zeta ld).isFirst,
          (traceSelectors zeta ld).isLast, (traceSelectors zeta ld).isTrans⟩
        lch fch accp naccp alpha (glInv (glMul (glPow2 ld) (traceSelectors zeta ld).gen)))
        (traceSelectors zeta ld).invVan)
      (quotientEval (reconstructExtRowFuel (quotientDegreeOf circ.maxDegree) qrow)
        (traceSelectors zeta ld).zetaPowN extOne) = 1) :
    oodLoop (.cons circ crest) (.cons oi pirest) (.cons ld ldrest) (.cons naccp accrest)
      (.cons (.cons main (.cons mainNext .nil)) s1rest) (.cons (.cons s2row (.cons s2next .nil)) s2rest)
      po (.cons (.cons qrow .nil) qrest) accp lch fch alpha zeta =
    oodLoop crest pirest ldrest accrest s1rest s2rest (oodPrepRows po oi).nextOpt qrest naccp lch
      fch alpha zeta := by
  have hld' : ¬ (ld ≥ 32) := by omega
  have hph' : (circ.prepHeight != 0 && glPow2 ld != circ.prepHeight) = false := by
    by_cases h0 : circ.prepHeight = 0
    · simp [h0]
    · simp [hph h0]
  have hzh' : (extIsZero (extSub (traceSelectors zeta ld).zetaPowN extOne) == 1) = false := by
    simp [hzh]
  have hEq' : (extEq (extMul (oodComposition circ.nodes circ.nodeCount circ.zeros circ.lookups
        circ.lookupGroupSize ⟨main, mainNext, (oodPrepRows po oi).prep, (oodPrepRows po oi).prepNext,
          s2row, s2next, buildPublics lch fch accp naccp, (traceSelectors zeta ld).isFirst,
          (traceSelectors zeta ld).isLast, (traceSelectors zeta ld).isTrans⟩
        lch fch accp naccp alpha (glInv (glMul (glPow2 ld) (traceSelectors zeta ld).gen)))
        (traceSelectors zeta ld).invVan)
      (quotientEval (reconstructExtRowFuel (quotientDegreeOf circ.maxDegree) qrow)
        (traceSelectors zeta ld).zetaPowN extOne) == 0) = false := by
    rw [hEq]; rfl
  simp only [oodLoop, hld', ↓reduceIte, hprok, hw1, hw2, hw3, hw4, hw5, hw6, bne_self_eq_false,
    Bool.or_false, Bool.false_eq_true, hzh', hph', hq3, hEq', Nat.reduceBEq]

/-! ## The loop -/

section Loop

variable {lch fch alpha zeta : ExtGl} (hlch : ExtOk lch) (hfch : ExtOk fch) (halpha : ExtOk alpha)
  (hzeta : ExtOk zeta)

/-- The refinement claim of `StarkVerifier::ood_loop` on the circuits `circs`. -/
def OodClaim (lch fch alpha zeta : ExtGl) (circs : SysCircuitList) : Prop :=
  ∀ {pis : OptIdxList} {lds : NatList} {accs : ExtGlList}
      {s1 s2 q : OpenedRound} {po : PreprocessedOpt} {accp : ExtGl}
      {vc vp vl va v1 v2 vpo vq r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepSysCircuitList h circs vc → RepOptIdxList h pis vp → RepNatList h lds vl →
    RepExtList h accs va → RepOpenedRound h s1 v1 → RepOpenedRound h s2 v2 → RepPrepOpt h po vpo →
    RepOpenedRound h q vq → ExtOk accp → OodKeyOk circs pis → RoundShort s1 → RoundShort s2 →
    RoundShort q → PrepShort po →
    ObsFn W "StarkVerifier::ood_loop"
      [vc, vp, vl, va, v1, v2, vpo, vq, extV accp, extV lch, extV fch, extV alpha, extV zeta]
      h r h' cs →
    Heap.Extends h h' ∧ oodLoop circs pis lds accs s1 s2 po q accp lch fch alpha zeta = 1 ∧
      r = .field 1

/-- No circuit left: every list is empty, and so is the fixed round. -/
theorem ood_loop_nil : OodClaim lch fch alpha zeta .nil := by
    intro pis lds accs s1 s2 q po accp vc vp vl va v1 v2 vpo vq r h h' cs hc hp hl ha h1 h2 hpo hq
      haccp key sh1 sh2 shq shp ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::ood_loop».obs ob with
      ⟨_, _, _, C0, C1, C2, C3, C4, C5, C6, C7, C8, C9, C10⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, C0, C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, C12, C13, C14, C15, C16, C17, C18, C19, C20, C21, C22, C23, C24, C25, C26, C27, C28, C29, C30, C31, C32, C33, C34, C35, C36, C37, C38, C39, C40, C41, C42, C43, C44, C45, C46, C47, C48, C49, C50, C51, C52, C53, C54, C55, C56, C57, C58, C59, C60, C61, C62, C63, C64, C65⟩
    · subst C8 C9
      obtain rfl := OptIdxList.toL_eq_nil (repList_load_nil hp C1)
      obtain rfl := natL_eq_nil (repList_load_nil hl C2)
      obtain rfl := extsL_eq_nil (repList_load_nil ha C3)
      obtain rfl := roundL_eq_nil (repList_load_nil h1 C4)
      obtain rfl := roundL_eq_nil (repList_load_nil h2 C5)
      obtain rfl := roundL_eq_nil (repList_load_nil hq C6)
      rcases C7 with ⟨hpo', rfl, rfl, -⟩ | ⟨x_rem, -, hpo', ld, rfl, rfl, -⟩
      · cases po with
        | noPreprocessed => exact ⟨Heap.Extends.refl _, rfl, rfl⟩
        | somePreprocessed rd =>
          obtain ⟨rv, hv, -⟩ := hpo
          rw [hpo'] at hv
          simp at hv
      · cases po with
        | noPreprocessed =>
          simp only [RepPrepOpt] at hpo
          rw [hpo'] at hpo
          simp at hpo
        | somePreprocessed rd =>
          obtain ⟨rv, hv, hrd⟩ := hpo
          rw [hpo'] at hv
          simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          subst hv
          obtain rfl := roundL_eq_nil (repList_load_nil hrd ld)
          exact ⟨Heap.Extends.refl _, rfl, rfl⟩
    · obtain ⟨_, _, hxs, -, -⟩ := repList_load_cons hc C0
      obtain ⟨_, hce, -⟩ := SysCircuitList.toL_eq_cons hxs
      cases hce

include hlch hfch halpha hzeta in
/-- A circuit: its rows, its checks, and the rest of the loop. -/
theorem ood_loop_cons {circ : SysCircuit} {crest : SysCircuitList}
    (ih : OodClaim lch fch alpha zeta crest) :
    OodClaim lch fch alpha zeta (.cons circ crest) := by
    intro pis lds accs s1 s2 q po accp vc vp vl va v1 v2 vpo vq r h h' cs hc hp hl ha h1 h2 hpo hq
      haccp key sh1 sh2 shq shp ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::ood_loop».obs ob with
      ⟨_, _, _, C0, C1, C2, C3, C4, C5, C6, C7, C8, C9, C10⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, C0, C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, C12, C13, C14, C15, C16, C17, C18, C19, C20, C21, C22, C23, C24, C25, C26, C27, C28, C29, C30, C31, C32, C33, C34, C35, C36, C37, C38, C39, C40, C41, C42, C43, C44, C45, C46, C47, C48, C49, C50, C51, C52, C53, C54, C55, C56, C57, C58, C59, C60, C61, C62, C63, C64, C65⟩
    · cases SysCircuitList.toL_eq_nil (repList_load_nil hc C0)
    · obtain ⟨circ', cs', hxs, hcirc, hcrest⟩ := repList_load_cons hc C0
      obtain ⟨crest', hce, rfl⟩ := SysCircuitList.toL_eq_cons hxs
      injection hce with e1 e2
      subst e1 e2
      obtain ⟨vn, vz, vlk, hcv, hn, hz, hlk, hcn, hcmd, hck, hcmw, hcpw, hcph, hcs2w⟩ := hcirc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hcv
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcv
      obtain ⟨oi, ois, hxs, hoi, hprest⟩ := repList_load_cons hp C1
      obtain ⟨pirest, rfl, rfl⟩ := OptIdxList.toL_eq_cons hxs
      obtain ⟨kw, kpi, krest⟩ := key
      obtain ⟨ld, lds', hxs, ⟨rfl, hldc⟩, hlrest⟩ := repList_load_cons hl C2
      obtain ⟨ldrest, rfl, rfl⟩ := natL_eq_cons hxs
      obtain ⟨rfl, a, b, ha8, hb8, hxa, hyb, rfl⟩ := less_than_spec C3
      have hb32 : b = 32 :=
        natCast_inj (a := b) (b := 32) (canon_lt (by omega)) (canon_lt (by omega))
          (by simpa using (Value.field.inj hyb).symm)
      have hla : ld = a := natV_eq_lit hldc (canon_lt (by omega)) hxa
      subst hla hb32
      have hld32 : ld < 32 := by
        by_contra hge
        simp [hge] at C4
      obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Rows.u8_toField_spec C5.erase
      obtain ⟨rfl, rfl⟩ := quotient_degree_of_refines hcmd C6.erase
      obtain ⟨naccp, accs', hxs, ⟨rfl, hnaccok⟩, harest⟩ := repList_load_cons ha C7
      obtain ⟨accrest, rfl, rfl⟩ := extsL_eq_cons hxs
      -- stage 1: the main rows at ζ and ζ·g
      obtain ⟨m1, ms1, hxs, hm1, hs1rest⟩ := repList_load_cons h1 C8
      obtain ⟨s1rest, rfl, rfl⟩ := roundL_eq_cons hxs
      obtain ⟨main, r1, hxs, hmain, hr1⟩ := repList_load_cons hm1 C9
      obtain ⟨m1', rfl, rfl⟩ := extssL_eq_cons hxs
      obtain ⟨mainNext, r2, hxs, hmainN, hr2⟩ := repList_load_cons hr1 C10
      obtain ⟨m1'', rfl, rfl⟩ := extssL_eq_cons hxs
      obtain rfl := extssL_eq_nil (repList_load_nil hr2 C11)
      -- stage 2: the lookup rows at ζ and ζ·g
      obtain ⟨m2, ms2, hxs, hm2, hs2rest⟩ := repList_load_cons h2 C12
      obtain ⟨s2rest, rfl, rfl⟩ := roundL_eq_cons hxs
      obtain ⟨s2row, r3, hxs, hs2row, hr3⟩ := repList_load_cons hm2 C13
      obtain ⟨m2', rfl, rfl⟩ := extssL_eq_cons hxs
      obtain ⟨s2next, r4, hxs, hs2next, hr4⟩ := repList_load_cons hr3 C14
      obtain ⟨m2'', rfl, rfl⟩ := extssL_eq_cons hxs
      obtain rfl := extssL_eq_nil (repList_load_nil hr4 C15)
      obtain ⟨sh1m, sh1r⟩ := roundShort_cons sh1
      obtain ⟨sh2m, sh2r⟩ := roundShort_cons sh2
      have lmain : Canon (extGlListLen main) := sh1m main (by simp [ExtGlListList.toL])
      have lmainN : Canon (extGlListLen mainNext) := sh1m mainNext (by simp [ExtGlListList.toL])
      have ls2 : Canon (extGlListLen s2row) := sh2m s2row (by simp [ExtGlListList.toL])
      have ls2n : Canon (extGlListLen s2next) := sh2m s2next (by simp [ExtGlListList.toL])
      -- the fixed rows, and the widths of the rows
      obtain ⟨ext1, hpr⟩ := ood_prep_rows_refines hpo hoi C16.erase
      obtain ⟨rfl, rfl⟩ := length_ext_refines (repExtList_mono ext1 hmain) C17
      obtain ⟨hw1, rfl⟩ := is_zero_sub lmain hcmw C18 C19 C20
      obtain ⟨rfl, rfl⟩ := length_ext_refines (repExtList_mono ext1 hmainN) C21
      obtain ⟨hw2, rfl⟩ := is_zero_sub lmainN hcmw C22 C23 C24
      obtain ⟨rfl, rfl⟩ := length_ext_refines (repExtList_mono ext1 hs2row) C25
      obtain ⟨hw3, rfl⟩ := is_zero_sub ls2 hcs2w C26 C27 C28
      obtain ⟨rfl, rfl⟩ := length_ext_refines (repExtList_mono ext1 hs2next) C29
      obtain ⟨hw4, rfl⟩ := is_zero_sub ls2n hcs2w C30 C31 C32
      rcases hpr with ⟨hprok, vp0, vpn0, vo0, hv0, hp0, hpn0, ho0⟩ |
        ⟨⟨j, rfl⟩, rfl, vp0, vpn0, vo0, hv0, hp0, -, -⟩
      swap
      · -- an index without a fixed round: the empty fixed rows fail the width check
        obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hv0
        obtain ⟨rfl, rfl⟩ := length_ext_refines hp0 C33
        obtain ⟨hpw0, -⟩ := is_zero_sub canon_zero hcpw C34 C35 C36
        rcases kpi with hn0 | hph
        · cases hn0
        · exact absurd (kw.2.2.2.2.2.mp (by simpa [extGlListLen] using hpw0.symm)) hph
      obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hv0
      obtain ⟨lp, lpn, shpo'⟩ := prepRows_short shp hprok
      obtain ⟨rfl, rfl⟩ := length_ext_refines hp0 C33
      obtain ⟨hw5, rfl⟩ := is_zero_sub lp hcpw C34 C35 C36
      obtain ⟨rfl, rfl⟩ := length_ext_refines hpn0 C37
      obtain ⟨hw6, rfl⟩ := is_zero_sub lpn hcpw C38 C39 C40
      -- the selectors, the public values, the height
      obtain ⟨rfl, hzh, hsel⟩ := trace_selectors_refines (by omega) ⟨rfl, hzeta⟩ C41.erase
      simp only [selV, Value.tuple.injEq, List.cons.injEq, and_true] at hsel
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hsel
      obtain ⟨okf, okl, okt, oki, okz⟩ := traceSelectors_ok hzeta ld
      obtain ⟨ext2, hpub⟩ := build_publics_refines ⟨rfl, hlch⟩ ⟨rfl, hfch⟩ ⟨rfl, haccp⟩
        ⟨rfl, hnaccok⟩ C42.erase
      obtain ⟨rfl, rfl⟩ := pow2_refines hldc C43.erase
      obtain ⟨rfl, rfl⟩ := Refine.Pcs.fields_is_zero_spec C44.erase
      rw [binop_sub C45, binop_sub C46] at C47
      rw [binop_mul C47] at C48
      have hheight : circ.prepHeight ≠ 0 → glPow2 ld = circ.prepHeight := by
        intro hph0
        have hphF : ((circ.prepHeight : Nat) : F) ≠ 0 := fun e =>
          hph0 (natCast_inj (b := 0) hcph canon_zero (by simpa using e))
        simp only [hphF, ↓reduceIte, sub_zero, one_mul, Value.field.injEq] at C48
        exact natCast_inj (glPow2_canon ld) hcph (sub_eq_zero.mp C48)
      obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.gl_mul_spec C49.erase
      obtain ⟨-, rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.gl_inv_nonzero_spec C50.erase
      rw [← castF_glMul, ← castF_glInv] at C51
      -- the composition polynomial
      have hctx : RepCtx _ ⟨main, mainNext, (oodPrepRows po oi).prep, (oodPrepRows po oi).prepNext,
          s2row, s2next, buildPublics lch fch accp naccp, (traceSelectors zeta ld).isFirst,
          (traceSelectors zeta ld).isLast, (traceSelectors zeta ld).isTrans⟩
          [_, _, _, _, _, _, _, _, _, _] :=
        ⟨_, _, _, _, _, _, _, _, _, _, rfl, repExtList_mono (ext1.trans ext2) hmain,
          repExtList_mono (ext1.trans ext2) hmainN, repExtList_mono ext2 hp0,
          repExtList_mono ext2 hpn0, repExtList_mono (ext1.trans ext2) hs2row,
          repExtList_mono (ext1.trans ext2) hs2next, hpub, ⟨rfl, okf⟩, ⟨rfl, okl⟩, ⟨rfl, okt⟩⟩
      obtain ⟨rfl, hcomp⟩ := ood_composition_refines kw
        (repSysNodeList_mono (ext1.trans ext2) hn) (repNatList_mono (ext1.trans ext2) hz)
        (repSysLookupList_mono (ext1.trans ext2) hlk) hctx hfch halpha C51.erase
      obtain ⟨rfl, hcompok⟩ := hcomp
      -- the quotient
      obtain ⟨qm, qms, hxs, hqm, hqrest⟩ := repList_load_cons (repOpenedRound_mono (ext1.trans ext2) hq) C52
      obtain ⟨qrest, rfl, rfl⟩ := roundL_eq_cons hxs
      obtain ⟨qrow, qr, hxs, hqrow, hqr⟩ := repList_load_cons hqm C53
      obtain ⟨qm', rfl, rfl⟩ := extssL_eq_cons hxs
      obtain rfl := extssL_eq_nil (repList_load_nil hqr C54)
      obtain ⟨shqm, shqr⟩ := roundShort_cons shq
      have lq : extGlListLen qrow < p := shqm qrow (by simp [ExtGlListList.toL])
      obtain ⟨ext3, hsl, hl3⟩ := reconstruct_ext_row_refines (fuel := extGlListLen qrow) (by omega)
        hqrow C55.erase
      obtain ⟨rfl, rfl⟩ := length_ext_refines hsl C56
      obtain ⟨hqd, rfl⟩ := is_zero_sub (by unfold Canon; omega) (quotientDegreeOf_canon _)
        C57 C58 C59
      rw [← extV_one] at C60
      obtain ⟨rfl, hquot⟩ := quotient_eval_refines hsl ⟨rfl, okz⟩ ⟨rfl, extOne_ok⟩ C60.erase
      obtain ⟨rfl, hquotv, hquotok⟩ := hquot
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines C61.erase
      obtain ⟨rfl, ⟨heq, -⟩⟩ := Refine.Pcs.eg3_eq_refines C62.erase
      rw [heq] at C63
      have hEq := natV_eq_one (WireBridge.extEq_zero_or_one _ _) C63
      -- the rest of the loop
      have ext123 := ext1.trans (ext2.trans ext3)
      obtain ⟨ext4, hrec, rfl⟩ := ih
        (repSysCircuitList_mono ext123 hcrest) (repOptIdxList_mono ext123 hprest)
        (repNatList_mono ext123 hlrest) (repExtList_mono ext123 harest)
        (repOpenedRound_mono ext123 hs1rest) (repOpenedRound_mono ext123 hs2rest)
        (repPrepOpt_mono (ext2.trans ext3) ho0) (repOpenedRound_mono ext3 hqrest) hnaccok krest
        sh1r sh2r shqr shpo' C64
      refine ⟨ext123.trans ext4, ?_, rfl⟩
      have hfuel : reconstructExtRowFuel (quotientDegreeOf circ.maxDegree) qrow =
          reconstructExtRowFuel (extGlListLen qrow) qrow :=
        reconstruct_fuel_eq _ _ _ (by omega) (by omega)
      rw [oodLoop_cons_step hld32 hprok hw1 hw2 hw3 hw4 hw5 hw6 hzh hheight (by omega)
        (by rw [hfuel]; exact hEq)]
      exact hrec

include hlch hfch halpha hzeta in
theorem ood_loop_obs : ∀ circs : SysCircuitList, OodClaim lch fch alpha zeta circs
  | .nil => ood_loop_nil
  | .cons _ crest => ood_loop_cons hlch hfch halpha hzeta (ood_loop_obs crest)

end Loop

/-- **`StarkVerifier::ood_loop`** is `oodLoop`: every derivation extends the heap, returns `1`,
and the mirror accepts, for circuits and indices the key reader accepts (`OodKeyOk`) and
opened rows the proof reader accepts (`RoundShort`, `PrepShort`). -/
theorem ood_loop_refines {circs : SysCircuitList} {pis : OptIdxList} {lds : NatList}
    {accs : ExtGlList} {s1 s2 q : OpenedRound} {po : PreprocessedOpt}
    {accp lch fch alpha zeta : ExtGl}
    {vc vp vl va v1 v2 vpo vq vaccp vlch vfch valpha vzeta r : SourceValue F} {h h' : Heap F}
    (hc : RepSysCircuitList h circs vc) (hp : RepOptIdxList h pis vp) (hl : RepNatList h lds vl)
    (ha : RepExtList h accs va) (h1 : RepOpenedRound h s1 v1) (h2 : RepOpenedRound h s2 v2)
    (hpo : RepPrepOpt h po vpo) (hq : RepOpenedRound h q vq)
    (haccp : RepExt h accp vaccp) (hlch : RepExt h lch vlch) (hfch : RepExt h fch vfch)
    (halpha : RepExt h alpha valpha) (hzeta : RepExt h zeta vzeta)
    (key : OodKeyOk circs pis)
    (short : RoundShort s1 ∧ RoundShort s2 ∧ RoundShort q ∧ PrepShort po)
    (ev : EvalFn W "StarkVerifier::ood_loop"
      [vc, vp, vl, va, v1, v2, vpo, vq, vaccp, vlch, vfch, valpha, vzeta] h r h') :
    Heap.Extends h h' ∧
      oodLoop circs pis lds accs s1 s2 po q accp lch fch alpha zeta = 1 ∧ r = .field 1 := by
  obtain ⟨rfl, okaccp⟩ := haccp
  obtain ⟨rfl, oklch⟩ := hlch
  obtain ⟨rfl, okfch⟩ := hfch
  obtain ⟨rfl, okalpha⟩ := halpha
  obtain ⟨rfl, okzeta⟩ := hzeta
  obtain ⟨_, ob⟩ := ev.observe
  exact ood_loop_obs oklch okfch okalpha okzeta circs hc hp hl ha h1 h2 hpo hq okaccp key
    short.1 short.2.1 short.2.2.1 short.2.2.2 ob

end Refine.StarkVerifier
