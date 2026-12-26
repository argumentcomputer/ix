import IxCCAiur.Compression.Refine.Aggr.FixedMeta
import IxCCAiur.Compression.Refine.Aggr.FixedShard
import IxCCAiur.Compression.Refine.StarkVerifier.OodLoop

/-! # Out-of-domain checks for a fixed shard

Recover the circuit metadata by reading the active identifier in the
actual key table. The height, row, selector and quotient computations
are shared with the generic verifier. Only the fixed composition
polynomial is supplied separately.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let names := ["FixedIxvmKey::ood_loop_fixed"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => names.contains f.name
  unless selected.length == names.length do throwError "missing fixed out-of-domain loop function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedOodLoop.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] } [] .anonymous
  let _ : Target MultiStark.F := extTarget names
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let run := ObsExt.run nt src (names.contains ·)
  unless run.derived.size == names.length do throwError "missing fixed out-of-domain loop paths"
  let paths := (adapt (extText names run) names).replace
    "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedOodLoop."
  let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
  let paths := paths.replace "Refine.Aggr.FixedOodLoop.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
  let paths := paths.replace "Seg_hpptknex (s := s)" "Seg_hpptknex"
  -- This byte bound comes from a global in the prepared source.
  let paths := paths.replace ".obs (lookup :"
    (".obs (byte : s.world.constant \"UInt8::BYTE_32\" (Aiur.Generic.Ty.subst [] .field) " ++
      "= .ok (.literal (32 : F))) (lookup :")
  let paths := paths.replace ".global_literal_inv Names.c6664954207033374015"
    ".global_literal_inv byte"
  elabText "fixed out-of-domain loop paths" paths

namespace Refine.Aggr.FixedOodLoop

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure Refine.StarkVerifier
open MultiStarkSource.Transfer
open FixedDispatch (matchesFunction lookup_of_match)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

open MultiStark.FixedIxvmKey (FlatIxvmTables)
open MultiStarkSource.Aggregate.Obs.Names
open IxVM.Refinement.Ingress (binop_sub binop_mul)

private def helpers := ["UInt8::less_than", "UInt8::to_field", "StarkVerifier::quotient_degree_of",
  "StarkVerifier::ood_prep_rows", «Lists::length<[Field; 3]>», "Fields::is_zero",
  "StarkVerifier::trace_selectors", "StarkVerifier::build_publics", "StarkVerifier::pow2",
  "Goldilocks::gl_mul", "Goldilocks::gl_inv_nonzero", "StarkVerifier::reconstruct_ext_row",
  "StarkVerifier::quotient_eval", "Pcs::eg3_mul", "Pcs::eg3_eq"]

def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::ood_loop_fixed" Code.FixedIxvmKey.ood_loop_fixed &&
  isLiteral (s.world.constant "UInt8::BYTE_32" (Generic.Ty.subst [] .field)) (32 : F) &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)


private theorem shared {s : Source F} {name : String} {args : List (SourceValue F)}
    {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ok : check s = true) (ob : ObsFn s.world name args h r t cs) (mem : name ∈ helpers) :
    ObsFn MultiStarkSource.Aggregate.W name args h r t cs :=
  obs_of_sharedCalls (Bool.and_eq_true_iff.mp ok).2 (List.mem_append_left _ mem) ob

/-- The remaining computation on an active circuit uses offsets from
the same row that supplied the loop's widths and degree. -/
def Composition (s : Source F) (tbl : FlatIxvmTables) (C : SysCircuitList) : Prop :=
  ∀ {h t : Heap F} {cs : List (Call F)} {i : Nat} {c : SysCircuit} {row : Array Nat},
    C.toL[i]? = some c → tbl.circuits[i]? = some row → CircuitWf c →
    ∀ {ctx : EvalCtx} {lch fch accp naccp alpha : ExtGl} {inorm : Nat}
      {vm vmn vp vpn vs2 vs2n vpub vf vl vt r : SourceValue F},
    StarkVerifier.RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt] →
    ExtOk fch → ExtOk alpha →
    ObsFn s.world "FixedIxvmKey::ood_composition_fixed"
      [natV (row.getD 0 0), natV (row.getD 2 0), natV (natListLen c.zeros),
       natV (row.getD 5 0), natV (sysLookupListLen c.lookups), natV c.lookupGroupSize,
       vm, vmn, vp, vpn, vs2, vs2n, vpub, extV lch, extV fch, extV accp, extV naccp,
       vf, vl, vt, extV alpha, natV inorm] h r t cs →
    t = h ∧ Refine.RepExt h (oodComposition c.nodes c.nodeCount c.zeros c.lookups
      c.lookupGroupSize ctx lch fch accp naccp alpha inorm) r

variable {s : Source F} {tbl : FlatIxvmTables} {S : SysKey}

private theorem loop (ok : check s = true) (metadata : FixedMeta.check s tbl S.circuits = true)
    (comp : Composition s tbl S.circuits) {lch fch alpha zeta : ExtGl}
    (hlch : ExtOk lch) (hfch : ExtOk fch) (halpha : ExtOk alpha) (hzeta : ExtOk zeta)
    (circs : SysCircuitList) :
    ∀ {ids : NatList} {pis : OptIdxList} {lds : NatList} {accs : ExtGlList}
      {s1 s2 q : OpenedRound} {po : PreprocessedOpt} {accp : ExtGl}
      {vc vp vl va v1 v2 vpo vq r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    WireBridge.LRel (fun i c => S.circuits.toL[i]? = some c) ids.toL circs.toL →
    RepNatList h ids vc → Refine.RepOptIdxList h pis vp → RepNatList h lds vl →
    Refine.RepExtList h accs va → RepOpenedRound h s1 v1 → RepOpenedRound h s2 v2 →
    Refine.RepPrepOpt h po vpo → RepOpenedRound h q vq → ExtOk accp → OodKeyOk circs pis →
    RoundShort s1 → RoundShort s2 → RoundShort q → PrepShort po →
    ObsFn s.world "FixedIxvmKey::ood_loop_fixed"
      [vc, vp, vl, va, v1, v2, vpo, vq, extV accp, extV lch, extV fch, extV alpha, extV zeta]
      h r h' cs → oodLoop circs pis lds accs s1 s2 po q accp lch fch alpha zeta = 1 := by
  have stat := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1)
  have code := lookup_of_match stat.1
  have byte := eq_of_isLiteral stat.2
  induction circs with
  | nil =>
    intro ids pis lds accs s1 s2 q po accp vc vp vl va v1 v2 vpo vq r h h' cs rel hc hp hl ha h1 h2 hpo hq
      haccp key sh1 sh2 shq shp ob
    cases Paths.«FixedIxvmKey::ood_loop_fixed».obs byte code ob with
    | Nil =>
      rename_i _ C1 C2 C3 C4 C5 C6 C7 _ _ _
      obtain rfl := OptIdxList.toL_eq_nil (repList_load_nil hp C1)
      obtain rfl := natL_eq_nil (repList_load_nil hl C2)
      obtain rfl := extsL_eq_nil (repList_load_nil ha C3)
      obtain rfl := roundL_eq_nil (repList_load_nil h1 C4)
      obtain rfl := roundL_eq_nil (repList_load_nil h2 C5)
      obtain rfl := roundL_eq_nil (repList_load_nil hq C6)
      rcases C7 with ⟨hpo', rfl, rfl, -⟩ | ⟨x_rem, -, hpo', ld, rfl, rfl, -⟩
      · cases po with
        | noPreprocessed => rfl
        | somePreprocessed rd =>
          obtain ⟨rv, hv, -⟩ := hpo
          rw [hpo'] at hv
          simp at hv
      · cases po with
        | noPreprocessed =>
          simp only [Refine.RepPrepOpt] at hpo
          rw [hpo'] at hpo
          simp at hpo
        | somePreprocessed rd =>
          obtain ⟨rv, hv, hrd⟩ := hpo
          rw [hpo'] at hv
          simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          subst hv
          obtain rfl := roundL_eq_nil (repList_load_nil hrd ld)
          rfl
    | Cons =>
      rename_i C0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      obtain ⟨_, _, rfl, _⟩ := natL_cons hc C0
      cases rel
  | cons circ crest ih =>
    intro ids pis lds accs s1 s2 q po accp vc vp vl va v1 v2 vpo vq r h h' cs rel hc hp hl ha h1 h2 hpo hq
      haccp key sh1 sh2 shq shp ob
    cases Paths.«FixedIxvmKey::ood_loop_fixed».obs byte code ob with
    | Nil =>
      rename_i C0 _ _ _ _ _ _ _ _ _ _
      obtain rfl := natL_nil hc C0
      cases rel
    | Cons =>
      rename_i C0 keyCall p0 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
        C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 C12 C13 C14 C15
        C16 C17 C18 C19 C20 C21 C22 C23 C24 C25 C26 C27 C28 C29 C30
        C31 C32 C33 C34 C35 C36 C37 C38 C39 C40 C41 C42 C43 C44 C45
        C46 C47 C48 C49 C50 C51 C52 C53 C54 C55 C56 C57 C58 C59 C60
        C61 C62 C63 C64 C65
      obtain ⟨i, rest, rfl, rfl, _, hcrest⟩ := natL_cons hc C0
      have atCircuit : S.circuits.toL[i]? = some circ := rel.1
      obtain ⟨rfl, row, hit, canon, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
        FixedMeta.read metadata atCircuit keyCall p0 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
      obtain ⟨_, hcmd, _, hcmw, hcpw, hcph, hcs2w⟩ := canon
      replace C3 := shared ok C3 (by decide +kernel)
      replace C5 := shared ok C5 (by decide +kernel)
      replace C6 := shared ok C6 (by decide +kernel)
      replace C16 := shared ok C16 (by decide +kernel)
      replace C17 := shared ok C17 (by decide +kernel)
      replace C19 := shared ok C19 (by decide +kernel)
      replace C21 := shared ok C21 (by decide +kernel)
      replace C23 := shared ok C23 (by decide +kernel)
      replace C25 := shared ok C25 (by decide +kernel)
      replace C27 := shared ok C27 (by decide +kernel)
      replace C29 := shared ok C29 (by decide +kernel)
      replace C31 := shared ok C31 (by decide +kernel)
      replace C33 := shared ok C33 (by decide +kernel)
      replace C35 := shared ok C35 (by decide +kernel)
      replace C37 := shared ok C37 (by decide +kernel)
      replace C39 := shared ok C39 (by decide +kernel)
      replace C41 := shared ok C41 (by decide +kernel)
      replace C42 := shared ok C42 (by decide +kernel)
      replace C43 := shared ok C43 (by decide +kernel)
      replace C44 := shared ok C44 (by decide +kernel)
      replace C49 := shared ok C49 (by decide +kernel)
      replace C50 := shared ok C50 (by decide +kernel)
      replace C55 := shared ok C55 (by decide +kernel)
      replace C56 := shared ok C56 (by decide +kernel)
      replace C58 := shared ok C58 (by decide +kernel)
      replace C60 := shared ok C60 (by decide +kernel)
      replace C61 := shared ok C61 (by decide +kernel)
      replace C62 := shared ok C62 (by decide +kernel)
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
      obtain ⟨rfl, rfl⟩ := length_ext_refines (Refine.repExtList_mono ext1 hmain) C17
      obtain ⟨hw1, rfl⟩ := is_zero_sub lmain hcmw C18 C19 C20
      obtain ⟨rfl, rfl⟩ := length_ext_refines (Refine.repExtList_mono ext1 hmainN) C21
      obtain ⟨hw2, rfl⟩ := is_zero_sub lmainN hcmw C22 C23 C24
      obtain ⟨rfl, rfl⟩ := length_ext_refines (Refine.repExtList_mono ext1 hs2row) C25
      obtain ⟨hw3, rfl⟩ := is_zero_sub ls2 hcs2w C26 C27 C28
      obtain ⟨rfl, rfl⟩ := length_ext_refines (Refine.repExtList_mono ext1 hs2next) C29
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
      have hctx : StarkVerifier.RepCtx _ ⟨main, mainNext, (oodPrepRows po oi).prep, (oodPrepRows po oi).prepNext,
          s2row, s2next, buildPublics lch fch accp naccp, (traceSelectors zeta ld).isFirst,
          (traceSelectors zeta ld).isLast, (traceSelectors zeta ld).isTrans⟩
          [_, _, _, _, _, _, _, _, _, _] :=
        ⟨_, _, _, _, _, _, _, _, _, _, rfl, Refine.repExtList_mono (ext1.trans ext2) hmain,
          Refine.repExtList_mono (ext1.trans ext2) hmainN, Refine.repExtList_mono ext2 hp0,
          Refine.repExtList_mono ext2 hpn0, Refine.repExtList_mono (ext1.trans ext2) hs2row,
          Refine.repExtList_mono (ext1.trans ext2) hs2next, hpub, ⟨rfl, okf⟩, ⟨rfl, okl⟩, ⟨rfl, okt⟩⟩
      obtain ⟨rfl, hcomp⟩ := comp atCircuit hit kw hctx hfch halpha C51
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
      have hrec := ih rel.2
        (repNatList_mono ext123 hcrest) (repOptIdxList_mono ext123 hprest)
        (repNatList_mono ext123 hlrest) (Refine.repExtList_mono ext123 harest)
        (repOpenedRound_mono ext123 hs1rest) (repOpenedRound_mono ext123 hs2rest)
        (Refine.repPrepOpt_mono (ext2.trans ext3) ho0) (repOpenedRound_mono ext3 hqrest) hnaccok krest
        sh1r sh2r shqr shpo' C64
      have hfuel : reconstructExtRowFuel (quotientDegreeOf circ.maxDegree) qrow =
          reconstructExtRowFuel (extGlListLen qrow) qrow :=
        reconstruct_fuel_eq _ _ _ (by omega) (by omega)
      rw [oodLoop_cons_step hld32 hprok hw1 hw2 hw3 hw4 hw5 hw6 hzh hheight (by omega)
        (by rw [hfuel]; exact hEq)]
      exact hrec

/-- The fixed verifier discharges the out-of-domain loop on the
ordered active list returned by the same shard execution. -/
theorem result (ok : check s = true) (metadata : FixedMeta.check s tbl S.circuits = true)
    (comp : Composition s tbl S.circuits) : FixedShard.Ood s S := by
  intro ids circs pis lds accs s1 s2 q po accp lch fch alpha zeta vc vp vl va v1 v2 vpo vq
    vaccp vlch vfch valpha vzeta r h t calls rel hc hp hl ha h1 h2 hpo hq haccp hlch hfch
    halpha hzeta key short ob
  obtain ⟨rfl, okaccp⟩ := haccp
  obtain ⟨rfl, oklch⟩ := hlch
  obtain ⟨rfl, okfch⟩ := hfch
  obtain ⟨rfl, okalpha⟩ := halpha
  obtain ⟨rfl, okzeta⟩ := hzeta
  exact loop (S := S) ok metadata comp oklch okfch okalpha okzeta circs rel hc hp hl ha h1
    h2 hpo hq okaccp key short.1 short.2.1 short.2.2.1 short.2.2.2 ob

/-- info: 'Refine.Aggr.FixedOodLoop.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedOodLoop
