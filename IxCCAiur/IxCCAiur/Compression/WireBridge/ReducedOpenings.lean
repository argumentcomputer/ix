import IxCCAiur.Compression.WireBridge.PcsQueriesAgree

/-! # The reduced openings, mirror against CertiFRI (`WireBridge.ReducedOpenings`)

Both sides reduce the openings of one height at the query point `x` to one element.

* **Column batching.** The mirror's `roFold1pt`, `roFold2pt`, `roFold3pt` and CertiFRI's
  `tensorColAcc` are the same column sum `Σ_c w_c · (z_c - v_c)` in the field model
  (`colAccModel`): over the columns that have a weight, a claimed value and an opened value
  (`toF3_roFold1pt`, `toF3_roFold2pt`, `toF3_roFold3pt`, `toModel_tensorColAcc`). CertiFRI sums
  over `min (claimed, opened)` columns with a zero weight past the weights, the mirror stops at
  the shortest of its three lists; the terms past the weights are zero.
* **Regrouping by point.** The mirror accumulates, per point slot `s` (`ζ`, `ζ·g`, `z₀`), the
  sum `ro_s` of `w_n · acc_n` over the openings `n` at that slot, each opening consuming the next
  opening weight; it then adds `ro_s / (P_s - x)`. CertiFRI sums `w_n · acc_n / (z_n - x)` over
  the openings in order. When every opening's point is the point of its slot the two agree
  (`regroup_by_slot`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Column batching -/

/-- The column sum `Σ_c w_c · (z_c - v_c)` over the columns present in all three lists. -/
def colAccModel : List Fp3Model → List Fp3Model → List ZP → Fp3Model
  | w :: ws, z :: zs, v :: vs => w * (z - Fp3Model.embed v) + colAccModel ws zs vs
  | _, _, _ => 0

theorem toF3_subBase (z : ExtGl) (v : Nat) :
    toF3 { c0 := glSub z.c0 v, c1 := z.c1, c2 := z.c2 } = toF3 z - Fp3Model.embed (v : ZP) := by
  have h : toF3 { c0 := glSub z.c0 v, c1 := z.c1, c2 := z.c2 } = toF3 (extSub z (extOfBase v)) := by
    apply toF3_ext
    · rfl
    · show ((z.c1 : Nat) : ZP) = ((glSub z.c1 0 : Nat) : ZP)
      rw [cast_glSub, Nat.cast_zero, sub_zero]
    · show ((z.c2 : Nat) : ZP) = ((glSub z.c2 0 : Nat) : ZP)
      rw [cast_glSub, Nat.cast_zero, sub_zero]
  rw [h, toF3_extSub, toF3_extOfBase]

theorem colAccModel_nil_left (zs : List Fp3Model) (vs : List ZP) : colAccModel [] zs vs = 0 := by
  cases zs <;> cases vs <;> rfl

/-- The model of the mirror's column values: each lane's Goldilocks value. -/
def laneModel (px : U64List) : List ZP := (u64ListToList px).map fun l => ((glValBytes l : Nat) : ZP)

theorem toF3_roFold1pt : ∀ (px : U64List) (pz colWs : ExtGlList),
    toF3 (roFold1pt px pz colWs) =
      colAccModel ((extGlListToList colWs).map toF3) ((extGlListToList pz).map toF3) (laneModel px)
  | .nil, pz, colWs => by
    cases pz <;> cases colWs <;> simp [roFold1pt, laneModel, u64ListToList, colAccModel, toF3_extZero,
      extGlListToList]
  | .cons _ _, .nil, colWs => by
    cases colWs <;> simp [roFold1pt, extGlListToList, colAccModel, toF3_extZero]
  | .cons _ _, .cons _ _, .nil => by
    simp [roFold1pt, extGlListToList, colAccModel_nil_left, toF3_extZero]
  | .cons lane pxr, .cons z pzr, .cons w wr => by
    simp only [roFold1pt, toF3_extAdd, toF3_extMul, toF3_subBase, toF3_roFold1pt pxr pzr wr,
      extGlListToList, List.map_cons, laneModel, u64ListToList, colAccModel]

theorem toF3_roFold2pt : ∀ (px : U64List) (pz0 pz1 colWs : ExtGlList),
    extGlListLen pz0 = u64ListLen px → extGlListLen pz1 = u64ListLen px →
    toF3 (roFold2pt px pz0 pz1 colWs).e0 =
        colAccModel ((extGlListToList colWs).map toF3) ((extGlListToList pz0).map toF3)
          (laneModel px) ∧
      toF3 (roFold2pt px pz0 pz1 colWs).e1 =
        colAccModel ((extGlListToList colWs).map toF3) ((extGlListToList pz1).map toF3)
          (laneModel px)
  | .nil, pz0, pz1, colWs, _, _ => by
    cases pz0 <;> cases pz1 <;> cases colWs <;>
      simp [roFold2pt, laneModel, u64ListToList, colAccModel, toF3_extZero, extGlListToList]
  | .cons _ _, .nil, _, _, h0, _ => by simp only [extGlListLen, u64ListLen] at h0; omega
  | .cons _ _, .cons _ _, .nil, _, _, h1 => by simp only [extGlListLen, u64ListLen] at h1; omega
  | .cons _ _, .cons _ _, .cons _ _, .nil, _, _ => by
    simp [roFold2pt, extGlListToList, colAccModel_nil_left, toF3_extZero]
  | .cons lane pxr, .cons z0 r0, .cons z1 r1, .cons w wr, h0, h1 => by
    simp only [extGlListLen, u64ListLen] at h0 h1
    obtain ⟨e0, e1⟩ := toF3_roFold2pt pxr r0 r1 wr (by omega) (by omega)
    simp only [roFold2pt, toF3_extAdd, toF3_extMul, toF3_subBase, e0, e1, extGlListToList,
      List.map_cons, laneModel, u64ListToList, colAccModel, and_self]

theorem toF3_roFold3pt : ∀ (px : U64List) (pz0 pz1 pz2 colWs : ExtGlList),
    extGlListLen pz0 = u64ListLen px → extGlListLen pz1 = u64ListLen px →
    extGlListLen pz2 = u64ListLen px →
    toF3 (roFold3pt px pz0 pz1 pz2 colWs).e0 =
        colAccModel ((extGlListToList colWs).map toF3) ((extGlListToList pz0).map toF3)
          (laneModel px) ∧
      toF3 (roFold3pt px pz0 pz1 pz2 colWs).e1 =
        colAccModel ((extGlListToList colWs).map toF3) ((extGlListToList pz1).map toF3)
          (laneModel px) ∧
      toF3 (roFold3pt px pz0 pz1 pz2 colWs).e2 =
        colAccModel ((extGlListToList colWs).map toF3) ((extGlListToList pz2).map toF3)
          (laneModel px)
  | .nil, pz0, pz1, pz2, colWs, _, _, _ => by
    cases pz0 <;> cases pz1 <;> cases pz2 <;> cases colWs <;>
      simp [roFold3pt, laneModel, u64ListToList, colAccModel, toF3_extZero, extGlListToList]
  | .cons _ _, .nil, _, _, _, h0, _, _ => by simp only [extGlListLen, u64ListLen] at h0; omega
  | .cons _ _, .cons _ _, .nil, _, _, _, h1, _ => by
    simp only [extGlListLen, u64ListLen] at h1; omega
  | .cons _ _, .cons _ _, .cons _ _, .nil, _, _, _, h2 => by
    simp only [extGlListLen, u64ListLen] at h2; omega
  | .cons _ _, .cons _ _, .cons _ _, .cons _ _, .nil, _, _, _ => by
    simp [roFold3pt, extGlListToList, colAccModel_nil_left, toF3_extZero]
  | .cons lane pxr, .cons z0 r0, .cons z1 r1, .cons z2 r2, .cons w wr, h0, h1, h2 => by
    simp only [extGlListLen, u64ListLen] at h0 h1 h2
    obtain ⟨e0, e1, e2⟩ := toF3_roFold3pt pxr r0 r1 r2 wr (by omega) (by omega) (by omega)
    simp only [roFold3pt, toF3_extAdd, toF3_extMul, toF3_subBase, e0, e1, e2, extGlListToList,
      List.map_cons, laneModel, u64ListToList, colAccModel, and_self]

/-! ### CertiFRI's column sum -/

theorem toModel_foldl_add {α : Type} (g : α → GoldilocksExt3) : ∀ (l : List α) (a : GoldilocksExt3),
    GoldilocksExt3.toModel (l.foldl (fun acc c => acc + g c) a) =
      l.foldl (fun acc c => acc + GoldilocksExt3.toModel (g c)) (GoldilocksExt3.toModel a)
  | [], _ => rfl
  | c :: l, a => by
    rw [List.foldl_cons, List.foldl_cons, toModel_foldl_add g l, GoldilocksExt3.toModel_add]

/-- `colAccModel` as a sum over the columns with a claimed and an opened value, a missing
weight counting as zero. -/
theorem colAccModel_eq_sum : ∀ (ws zs : List Fp3Model) (vs : List ZP),
    colAccModel ws zs vs = ∑ c ∈ Finset.range (min zs.length vs.length),
      ws.getD c 0 * (zs.getD c 0 - Fp3Model.embed (vs.getD c 0))
  | w :: ws, z :: zs, v :: vs => by
    rw [colAccModel, colAccModel_eq_sum ws zs vs]
    simp only [List.length_cons, Nat.add_min_add_right, Finset.sum_range_succ', List.getD_cons_succ,
      List.getD_cons_zero]
    rw [add_comm]
  | [], zs, vs => by
    rw [colAccModel_nil_left]
    symm
    apply Finset.sum_eq_zero
    intro c _
    simp
  | _ :: _, [], vs => by simp [colAccModel]
  | _ :: _, _ :: _, [] => by simp [colAccModel]

/-- **CertiFRI's column sum in the field model.** -/
theorem toModel_tensorColAcc (cw claimed : Array GoldilocksExt3) (opened : Array Goldilocks) :
    GoldilocksExt3.toModel (tensorColAcc cw claimed opened) =
      colAccModel (cw.toList.map GoldilocksExt3.toModel) (claimed.toList.map GoldilocksExt3.toModel)
        (opened.toList.map Goldilocks.toZMod) := by
  unfold tensorColAcc
  dsimp only
  rw [toModel_foldl_add, GoldilocksExt3.toModel_zero, foldl_range_add, zero_add,
    colAccModel_eq_sum]
  simp only [List.length_map, Array.length_toList]
  apply Finset.sum_congr rfl
  intro c hc
  rw [GoldilocksExt3.toModel_mul, GoldilocksExt3.toModel_sub, toModel_embed]
  simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map,
    Array.getElem?_toList]
  cases cw[c]? <;> cases claimed[c]? <;> cases opened[c]? <;>
    simp [GoldilocksExt3.toModel_zero, Goldilocks.toZMod_zero]

/-! ## Regrouping by point -/

/-- The sum, over the openings at slot `s`, of the opening weight times the column sum; the
openings take the weights `W off`, `W (off + 1)`, … in order. -/
def slotSum {K : Type} [Field K] (W : Nat → K) (s : Nat) : List (Nat × K) → Nat → K
  | [], _ => 0
  | (s', v) :: rest, off => (if s' = s then W off * v else 0) + slotSum W s rest (off + 1)

/-- **Regrouping by point.** Summing `W n · v_n / (P (slot n) - x)` over the openings in order
is summing `ro_s / (P s - x)` over the slots, `ro_s` the slot's sum. -/
theorem regroup_by_slot {K : Type} [Field K] (W P : Nat → K) (x : K) (S : Nat) :
    ∀ (ops : List (Nat × K)) (off : Nat), (∀ o ∈ ops, o.1 < S) →
      ((ops.zipIdx off).map fun (o, n) => W n * o.2 * (P o.1 - x)⁻¹).sum =
        ∑ s ∈ Finset.range S, slotSum W s ops off * (P s - x)⁻¹
  | [], _, _ => by simp [slotSum]
  | (s', v) :: rest, off, h => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons,
      regroup_by_slot W P x S rest (off + 1) (fun o ho => h o (List.mem_cons_of_mem _ ho))]
    simp only [slotSum, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq (Finset.range S) s' (fun s => W off * v * (P s - x)⁻¹)]
    rw [ite_eq_left (Finset.mem_range.mpr (h (s', v) List.mem_cons_self))]

end WireBridge
