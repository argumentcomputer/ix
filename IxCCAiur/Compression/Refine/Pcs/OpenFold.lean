import IxCCAiur.Compression.Refine.Pcs.EntryLeaves
import IxCCAiur.Compression.Refine.Pcs.FriBetas

/-! # Reduced openings of one matrix (`Refine.Pcs.OpenFold`)

`Pcs::ro_fold_1pt(p_x, p_z, col_ws)` and `Pcs::ro_fold_2pt(p_x, pz0, pz1, col_ws)` sum, over the
columns of a matrix, the column weight times the opened value at a point minus the base row's
value (`Σ w_j · (p_z_j - p_x_j)`, the base value read off its word by `gl_val`): the mirror's
`roFold1pt` and `roFold2pt`. A derivation walks the base row, the opened values and the weights
together, so the opened values are exactly as long as the base row and the weights at least as
long. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-- The opened value minus the base value, as the deployed code builds it. -/
theorem sub_lane_ext (z : ExtGl) (lane : U64Bytes) :
    (Value.tuple [.field ((z.c0 : F) - (CompressWrapSpec.u64BytesToNat lane : F)), natV z.c1, natV z.c2] :
      SourceValue F) = extV ⟨glSub z.c0 (glValBytes lane), z.c1, z.c2⟩ := by
  have e1 : ((glSub z.c0 (glValBytes lane) : Nat) : F) = (z.c0 : F) - ((glValBytes lane : Nat) : F) :=
    WireBridge.cast_glSub _ _
  simp only [extV, natV, e1, castF_glValBytes']

theorem repExt_zero (h : Heap F) :
    RepExt h extZero (.tuple [.field 0, .field 0, .field 0]) :=
  ⟨by simp [extV, extZero, natV], extZero_ok⟩

/-- One column's term `w · (z - v)` added to the rest, as the deployed code computes it from
the base value `v` read off the word `lane`. -/
theorem fold_term {z w : ExtGl} {lane : U64Bytes} {s : ExtGl}
    {vp0 vsub vc1 vc2 vm r : SourceValue F} {m2 m4 m3 h' : Heap F}
    {cs5 cs4 cs3 : List (Call F)}
    (pj0 : projectValue (extV z : SourceValue F) 0 = .ok vp0)
    (esub : ObsFn W "Goldilocks::gl_sub" [vp0, .field (CompressWrapSpec.u64BytesToNat lane : F)] m2 vsub m4 cs5)
    (pj1 : projectValue (extV z : SourceValue F) 1 = .ok vc1)
    (pj2 : projectValue (extV z : SourceValue F) 2 = .ok vc2)
    (emul : ObsFn W "Pcs::eg3_mul" [extV w, .tuple [vsub, vc1, vc2]] m4 vm m3 cs4)
    (eadd : ObsFn W "Pcs::eg3_add" [vm, extV s] m3 r h' cs3) :
    h' = m2 ∧ RepExt h'
      (extAdd (extMul w ⟨glSub z.c0 (glValBytes lane), z.c1, z.c2⟩) s) r := by
  obtain ⟨q0, q1, q2⟩ := proj_extV z
  rw [q0] at pj0
  rw [q1] at pj1
  rw [q2] at pj2
  cases pj0; cases pj1; cases pj2
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.gl_sub_spec esub.erase
  rw [sub_lane_ext] at emul
  obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines emul.erase
  obtain ⟨rfl, hr⟩ := eg3_add_refines eadd.erase
  exact ⟨rfl, hr⟩

theorem ro_fold_1pt_obs : ∀ (px : U64List) {pz ws : ExtGlList} {vx vz vw r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepU64List h px vx → RepExtList h pz vz → RepExtList h ws vw →
    ObsFn W "Pcs::ro_fold_1pt" [vx, vz, vw] h r h' cs →
    h' = h ∧ u64ListLen px = extGlListLen pz ∧ u64ListLen px ≤ extGlListLen ws ∧
      RepExt h (roFold1pt px pz ws) r
  | px, pz, ws, vx, vz, vw, r, h, h', cs, hx, hz, hw, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::ro_fold_1pt».obs ev with
      ⟨ldx, ldz, rfl, rfl, -⟩ |
      ⟨xlane, xpxr, xpz, xpzr, xw, xwr, vs, m1, cs1, vv, m2, cs2, cs3, vm, m3, cs4, vsub, vc1, vc2,
        m4, cs5, vp0, ldx, ldz, ldw, erec, elf, pj0, esub, pj1, pj2, emul, eadd, -⟩
    · rcases u64List_inv hx ldx with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · rcases extList_inv hz ldz with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
        · exact ⟨rfl, rfl, by simp [u64ListLen], by simpa [roFold1pt] using repExt_zero _⟩
        · simp at he
      · simp at he
    · rcases u64List_inv hx ldx with ⟨-, he⟩ | ⟨lane, pxr, q, rfl, he, hlane, hpxr⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extList_inv hz ldz with ⟨-, he⟩ | ⟨z, pzr, q', rfl, he, hzok, hpzr⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extList_inv hw ldw with ⟨-, he⟩ | ⟨w, wr, q'', rfl, he, hwok, hwr⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, hl1, hl2, ⟨rfl, hsok⟩⟩ := ro_fold_1pt_obs pxr hpxr hpzr hwr erec
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.limb_to_field_spec elf.erase
      obtain ⟨rfl, hr⟩ := fold_term pj0 esub pj1 pj2 emul eadd
      refine ⟨rfl, by simp [u64ListLen, extGlListLen, hl1], by simp [u64ListLen, extGlListLen]; omega,
        ?_⟩
      simpa [roFold1pt] using hr

theorem ro_fold_2pt_obs : ∀ (px : U64List) {pz0 pz1 ws : ExtGlList}
    {vx vz0 vz1 vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepU64List h px vx → RepExtList h pz0 vz0 → RepExtList h pz1 vz1 → RepExtList h ws vw →
    ObsFn W "Pcs::ro_fold_2pt" [vx, vz0, vz1, vw] h r h' cs →
    h' = h ∧ u64ListLen px = extGlListLen pz0 ∧ u64ListLen px = extGlListLen pz1 ∧
      u64ListLen px ≤ extGlListLen ws ∧
      ∃ a b, r = .tuple [a, b] ∧ RepExt h (roFold2pt px pz0 pz1 ws).e0 a ∧
        RepExt h (roFold2pt px pz0 pz1 ws).e1 b
  | px, pz0, pz1, ws, vx, vz0, vz1, vw, r, h, h', cs, hx, hz0, hz1, hw, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::ro_fold_2pt».obs ev with
      ⟨ldx, ldz0, ldz1, rfl, rfl, -⟩ |
      ⟨xlane, xpxr, xz0, xr0, xz1, xr1, xw, xwr, m1, cs1, s0, s1, vv, m2, cs2, va, vb, m3, cs3, vm0,
        m4, cs4, vsub0, vc01, vc02, m5, cs5, vp0, m6, cs6, vm1, m7, cs7, vsub1, vc11, vc12, m8, cs8,
        vp1, ldx, ldz0, ldz1, ldw, erec, elf, hr, pj00, esub0, pj01, pj02, emul0, eadd0, pj10, esub1,
        pj11, pj12, emul1, eadd1, hh, -⟩
    · rcases u64List_inv hx ldx with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · rcases extList_inv hz0 ldz0 with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
        · rcases extList_inv hz1 ldz1 with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
          · exact ⟨rfl, rfl, rfl, by simp [u64ListLen], _, _, rfl,
              by simpa [roFold2pt] using repExt_zero _, by simpa [roFold2pt] using repExt_zero _⟩
          · simp at he
        · simp at he
      · simp at he
    · rcases u64List_inv hx ldx with ⟨-, he⟩ | ⟨lane, pxr, q, rfl, he, hlane, hpxr⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extList_inv hz0 ldz0 with ⟨-, he⟩ | ⟨z0, r0, q0, rfl, he, hz0ok, hr0⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extList_inv hz1 ldz1 with ⟨-, he⟩ | ⟨z1, r1, q1, rfl, he, hz1ok, hr1⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extList_inv hw ldw with ⟨-, he⟩ | ⟨w, wr, q2, rfl, he, hwok, hwr⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, hl0, hl1, hlw, a, b, hab, ⟨rfl, -⟩, ⟨rfl, -⟩⟩ :=
        ro_fold_2pt_obs pxr hpxr hr0 hr1 hwr erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hab
      obtain ⟨rfl, rfl⟩ := hab
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.limb_to_field_spec elf.erase
      obtain ⟨rfl, h0⟩ := fold_term pj00 esub0 pj01 pj02 emul0 eadd0
      obtain ⟨rfl, h1⟩ := fold_term pj10 esub1 pj11 pj12 emul1 eadd1
      subst hr hh
      refine ⟨rfl, by simp [u64ListLen, extGlListLen, hl0], by simp [u64ListLen, extGlListLen, hl1],
        by simp [u64ListLen, extGlListLen]; omega, _, _, rfl, ?_, ?_⟩
      · simpa [roFold2pt] using h0
      · simpa [roFold2pt] using h1

end Refine.Pcs
