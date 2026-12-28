import IxCC.X86.IxMP.LimbKernels
import IxMP.Mpn.NttFast

/-!
# Certified Scalar x86-64 BMI2 NTT Kernels (`IxCC.X86.IxMP.NttScalarKernels`)

Implements and formally proves machine-code refinement (over `X86.Spec.specRun`, strictly
`⊆ [propext, Classical.choice, Quot.sound]`, zero `sorry`) for all 6 hot scalar NTT kernels
matching `IxMP.Mpn.NttFast` **unconditionally bit-exact** (for every `UInt64` array):

1. **`ixmp_ntt_pointwise_mul_scalar`**: zero-prologue branchless sub-Montgomery pointwise
   multiplication refining `NttFast.pointwiseMulQLoop` and `pointwiseMulQLoopU32`.
2. **`ixmp_ntt_pointwise_sqr_scalar`**: zero-prologue branchless sub-Montgomery pointwise
   squaring refining `NttFast.pointwiseSqrQLoop` and `pointwiseSqrQLoopU32`.
3. **`ixmp_ntt_dif_last2_scalar`**: zero-spill fused 2-stage DIF butterfly (`half = 2, 1`)
   refining `NttFast.difFwdLast2` and `difFwdLast2U32`.
4. **`ixmp_ntt_dit_first2_scalar`**: zero-spill fused 2-stage DIT butterfly (`half = 1, 2`)
   refining `NttFast.ditInvFirst2` and `ditInvFirst2U32`.
5. **`ixmp_ntt_dif_r4_scalar`**: zero-spill radix-4 Harvey/Shoup DIF inner butterfly loop
   refining `NttFast.difFwdR4Inner` and `difFwdR4InnerU32`.
6. **`ixmp_ntt_dit_r4_scalar`**: zero-spill radix-4 Harvey/Shoup DIT inner butterfly loop
   refining `NttFast.ditInvR4Inner` and `ditInvR4InnerU32`.
-/

set_option autoImplicit false

namespace IxCC.X86.IxMP.NttScalarKernels

open IxCC.X86
open IxCC.X86.IxMP
open IxCC.X86.IxMP.Algs
open IxCC.X86.IxMP.LimbKernels
open IxMP.Word
open IxMP.Mpn.NttFast

local macro "step_seq " e:term : tactic =>
  `(tactic| (apply execScalarSeq_step; · exact $e))

/-! ## 1. Shared Arithmetic, Stack, & Composable Macro Lemmas -/

private theorem encodeRowsList_eq_rowsBytes (rs : List (Op × List Arg)) :
    Encode.encodeRowsList rs = rowsBytes rs := rfl

theorem mulWideLo_comm (a b : UInt64) : mulWideLo a b = mulWideLo b a := by
  apply UInt64.toNat_inj.mp; rw [mulWideLo_toNat, mulWideLo_toNat, Nat.mul_comm]

theorem mulWideHi_comm (a b : UInt64) : mulWideHi a b = mulWideHi b a := by
  apply UInt64.toNat_inj.mp; rw [mulWideHi_toNat, mulWideHi_toNat, Nat.mul_comm]

theorem core_ext {c1 c2 : Core} (hmem : c1.memory = c2.memory) (hx : c1.xmms = c2.xmms)
    (hz : c1.zmms = c2.zmms) (hr : ∀ r, c1.readReg r = c2.readReg r) : c1 = c2 := by
  cases c1; cases c2; simp only at hmem hx hz; subst hmem; subst hx; subst hz; congr 1
  funext r; exact hr r

theorem setReg_setReg_same (c : Core) (r : GPR) (a b : Word) :
    (c.setReg r a).setReg r b = c.setReg r b := by
  refine core_ext rfl rfl rfl (fun r' => ?_)
  by_cases h : r' = r
  · subst h; simp [readReg_setReg]
  · simp [readReg_setReg, h]

theorem add2Q_cmov_uncond (q2 a b : UInt64) :
    (if !(decide ((a + b).toNat < q2.toNat)) then (a + b) - q2 else a + b) = add2Q q2 a b := by
  unfold add2Q; dsimp only
  by_cases h : q2 ≤ a + b
  · have hle := UInt64.le_iff_toNat_le.mp h
    have hnot : ¬ ((a + b).toNat < q2.toNat) := by omega
    rw [ite_eq_left h, decide_eq_false hnot]; rfl
  · have hlt : (a + b).toNat < q2.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr h; omega
    rw [ite_eq_right h, decide_eq_true hlt]; rfl

theorem sub2Q_cmov_uncond (q2 a b : UInt64) :
    (if !(decide ((a + q2 - b).toNat < q2.toNat)) then (a + q2 - b) - q2 else a + q2 - b) =
      sub2Q q2 a b := by
  unfold sub2Q; dsimp only
  by_cases h : q2 ≤ a + q2 - b
  · have hle := UInt64.le_iff_toNat_le.mp h
    have hnot : ¬ ((a + q2 - b).toNat < q2.toNat) := by omega
    rw [ite_eq_left h, decide_eq_false hnot]; rfl
  · have hlt : (a + q2 - b).toNat < q2.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr h; omega
    rw [ite_eq_right h, decide_eq_true hlt]; rfl

theorem read64?_memArray_0 {m : Memory} {base : Word} {arr : Array UInt64}
    (hm : MemArray m base arr) (h0 : 0 < arr.size) :
    m.read64? base = .ok (arr[0]'h0) := by
  have h := read64?_of_memArray (i := 0) hm h0
  simpa only [Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using h

private theorem difFwdLast2_congr {q q2 J Jq : UInt64} {b1 b2 : Array UInt64} {j1 j2 rem : Nat}
    {hb1 : j1 + 4 * rem ≤ b1.size} {hb2 : j2 + 4 * rem ≤ b2.size}
    (hbEq : b1 = b2) (hjEq : j1 = j2) :
    difFwdLast2 q q2 J Jq b1 j1 rem hb1 = difFwdLast2 q q2 J Jq b2 j2 rem hb2 := by
  subst hbEq; subst hjEq; rfl

private theorem ditInvFirst2_congr {q q2 iJ iJq : UInt64} {b1 b2 : Array UInt64} {j1 j2 rem : Nat}
    {hb1 : j1 + 4 * rem ≤ b1.size} {hb2 : j2 + 4 * rem ≤ b2.size}
    (hbEq : b1 = b2) (hjEq : j1 = j2) :
    ditInvFirst2 q q2 iJ iJq b1 j1 rem hb1 = ditInvFirst2 q q2 iJ iJq b2 j2 rem hb2 := by
  subst hbEq; subst hjEq; rfl

private theorem difFwdR4Inner_congr {q q2 J Jq : UInt64} {b1 b2 pows : Array UInt64}
    {m j1 j2 i1 i2 step2 rem : Nat} {hs2 : 2 ≤ step2}
    {hb1 : j1 + 3 * m + rem ≤ b1.size} {hb2 : j2 + 3 * m + rem ≤ b2.size}
    {hp1 : 3 * (i1 + rem * step2) ≤ pows.size} {hp2 : 3 * (i2 + rem * step2) ≤ pows.size}
    (hbEq : b1 = b2) (hjEq : j1 = j2) (hiEq : i1 = i2) :
    difFwdR4Inner q q2 J Jq b1 pows m j1 i1 step2 rem hs2 hb1 hp1 =
      difFwdR4Inner q q2 J Jq b2 pows m j2 i2 step2 rem hs2 hb2 hp2 := by
  subst hbEq; subst hjEq; subst hiEq; rfl

private theorem ditInvR4Inner_congr {q q2 iJ iJq : UInt64} {b1 b2 pows : Array UInt64}
    {twoN m j1 j2 i1 i2 step2 rem : Nat}
    {hb1 : j1 + 3 * m + rem ≤ b1.size} {hb2 : j2 + 3 * m + rem ≤ b2.size}
    {hpHi : twoN ≤ pows.size}
    {hpLo1 : 3 * (i1 + rem * step2) ≤ twoN} {hpLo2 : 3 * (i2 + rem * step2) ≤ twoN}
    {hidx1 : 2 ≤ i1} {hidx2 : 2 ≤ i2}
    (hbEq : b1 = b2) (hjEq : j1 = j2) (hiEq : i1 = i2) :
    ditInvR4Inner q q2 iJ iJq b1 pows twoN m j1 i1 step2 rem hb1 hpHi hpLo1 hidx1 =
      ditInvR4Inner q q2 iJ iJq b2 pows twoN m j2 i2 step2 rem hb2 hpHi hpLo2 hidx2 := by
  subst hbEq; subst hjEq; subst hiEq; rfl

theorem sub_u64_exact (base : Word) (k : Nat) (hk : k ≤ base.toNat) :
    (base - UInt64.ofNat k).toNat = base.toNat - k := by
  have hklt : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk (UInt64.toNat_lt base)
  rw [UInt64.toNat_sub_of_le]
  · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hklt]
  · exact UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hklt]; exact hk)

theorem u64_ofNat_shl3 (k : Nat) (h : 8 * k < 2 ^ 64) :
    UInt64.ofNat k <<< (3 : UInt8).toUInt64 = UInt64.ofNat (8 * k) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      show ((3 : UInt8).toUInt64).toNat % 64 = 3 from rfl,
      Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt h,
      Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 by decide, Nat.mul_comm k 8, Nat.mod_eq_of_lt h]

theorem addr_sub_limb (base : Word) (p s : Nat) (hs : s ≤ p) :
    base + UInt64.ofNat (8 * p) - UInt64.ofNat (8 * s) = base + UInt64.ofNat (8 * (p - s)) := by
  have h1 : UInt64.ofNat (8 * (p - s)) + UInt64.ofNat (8 * s) = UInt64.ofNat (8 * p) := by
    rw [← UInt64.ofNat_add, show 8 * (p - s) + 8 * s = 8 * p by omega]
  rw [← h1, ← UInt64.add_assoc]; simp

theorem array_set_comm {a : Array UInt64} {i j : Nat} {vi vj : UInt64}
    (hi : i < a.size) (hj : j < a.size) (hne : i ≠ j) :
    (a.set i vi hi).set j vj (by rw [Array.size_set]; exact hj) =
      (a.set j vj hj).set i vi (by rw [Array.size_set]; exact hi) := by
  apply Array.ext (by simp)
  intro k hk1 hk2
  by_cases hkj : k = j
  · subst hkj
    rw [Array.getElem_set_self, Array.getElem_set_ne (by rw [Array.size_set]; exact hi) (by rw [Array.size_set]; exact hj) hne,
        Array.getElem_set_self]
  · by_cases hki : k = i
    · subst hki
      rw [Array.getElem_set_ne (by rw [Array.size_set]; exact hj) (by rw [Array.size_set]; exact hi) (Ne.symm hne),
          Array.getElem_set_self, Array.getElem_set_self]
    · have hk0 : k < a.size := by simp only [Array.size_set] at hk1; exact hk1
      rw [Array.getElem_set_ne (by rw [Array.size_set]; exact hj) (by rw [Array.size_set]; exact hk0) (Ne.symm hkj),
          Array.getElem_set_ne hi hk0 (Ne.symm hki),
          Array.getElem_set_ne (by rw [Array.size_set]; exact hi) (by rw [Array.size_set]; exact hk0) (Ne.symm hki),
          Array.getElem_set_ne hj hk0 (Ne.symm hkj)]

theorem array_set4_perm_0213 {a : Array UInt64} {i0 i1 i2 i3 : Nat} {v0 v1 v2 v3 : UInt64}
    (h0 : i0 < a.size) (h1 : i1 < a.size) (h2 : i2 < a.size) (h3 : i3 < a.size)
    (h12 : i1 ≠ i2) :
    ((((a.set i0 v0 h0).set i2 v2 (by rw [Array.size_set]; exact h2))
        |>.set i1 v1 (by rw [Array.size_set, Array.size_set]; exact h1))
        |>.set i3 v3 (by rw [Array.size_set, Array.size_set, Array.size_set]; exact h3)) =
    ((((a.set i0 v0 h0).set i1 v1 (by rw [Array.size_set]; exact h1))
        |>.set i2 v2 (by rw [Array.size_set, Array.size_set]; exact h2))
        |>.set i3 v3 (by rw [Array.size_set, Array.size_set, Array.size_set]; exact h3)) := by
  have hc := @array_set_comm (a.set i0 v0 h0) i2 i1 v2 v1 (by rw [Array.size_set]; exact h2)
    (by rw [Array.size_set]; exact h1) (Ne.symm h12)
  congr 1

theorem array_set4_perm_0231 {a : Array UInt64} {i0 i1 i2 i3 : Nat} {v0 v1 v2 v3 : UInt64}
    (h0 : i0 < a.size) (h1 : i1 < a.size) (h2 : i2 < a.size) (h3 : i3 < a.size)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) :
    ((((a.set i0 v0 h0).set i2 v2 (by rw [Array.size_set]; exact h2))
        |>.set i3 v3 (by rw [Array.size_set, Array.size_set]; exact h3))
        |>.set i1 v1 (by rw [Array.size_set, Array.size_set, Array.size_set]; exact h1)) =
    ((((a.set i0 v0 h0).set i1 v1 (by rw [Array.size_set]; exact h1))
        |>.set i2 v2 (by rw [Array.size_set, Array.size_set]; exact h2))
        |>.set i3 v3 (by rw [Array.size_set, Array.size_set, Array.size_set]; exact h3)) := by
  have hc1 := @array_set_comm ((a.set i0 v0 h0).set i2 v2 (by rw [Array.size_set]; exact h2)) i3 i1 v3 v1
    (by rw [Array.size_set, Array.size_set]; exact h3)
    (by rw [Array.size_set, Array.size_set]; exact h1) (Ne.symm h13)
  rw [hc1]
  exact array_set4_perm_0213 h0 h1 h2 h3 h12

/-- Unconditional branchless 4-insn `add2Q`: `dst := add2Q q2 dst b` (clobbers `tmp`; allows `b = tmp`). -/
def add2Q_ops (dst b q2 tmp : GPR) : List (Op × List Arg) := [
  ({ mn := .add, w := .w64, form := .MR }, [.reg dst, .reg b]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg tmp, .reg dst]),
  ({ mn := .sub, w := .w64, form := .MR }, [.reg tmp, .reg q2]),
  (Op.cmovRM .unsignedGe .w64, [.reg dst, .reg tmp])
]

theorem exec_add2Q_ops (dst b q2 tmp : GPR) (hd : tmp ≠ dst) (hq : tmp ≠ q2) (hdq : dst ≠ q2)
    (st : ByteEval.State) :
    ∃ rip' flags', execScalarSeq (add2Q_ops dst b q2 tmp) st =
      .ok { core := (st.core.setReg tmp ((st.core.readReg dst + st.core.readReg b) - st.core.readReg q2))
              |>.setReg dst (add2Q (st.core.readReg q2) (st.core.readReg dst) (st.core.readReg b))
            rip := rip'
            flags := flags' } := by
  let a := st.core.readReg dst; let bv := st.core.readReg b; let q2v := st.core.readReg q2
  let s := a + bv
  have h1 : (st.core.setReg dst s).readReg dst = s := by simp [readReg_setReg]
  have h2 : ((st.core.setReg dst s).setReg tmp s).readReg tmp = s := by simp [readReg_setReg]
  have h3 : ((st.core.setReg dst s).setReg tmp s).readReg q2 = q2v := by
    simp [readReg_setReg, Ne.symm hq, Ne.symm hdq, q2v]
  have h4 : (((st.core.setReg dst s).setReg tmp s).setReg tmp (s - q2v)).readReg tmp = s - q2v := by
    simp [readReg_setReg]
  have h5 : (((st.core.setReg dst s).setReg tmp s).setReg tmp (s - q2v)).readReg dst = s := by
    simp [readReg_setReg, Ne.symm hd]
  have hcore : ((((st.core.setReg dst s).setReg tmp s).setReg tmp (s - q2v)).setReg dst (add2Q q2v a bv)) =
      (st.core.setReg tmp (s - q2v)).setReg dst (add2Q q2v a bv) := by
    refine core_ext rfl rfl rfl (fun r => ?_)
    by_cases hr1 : r = dst
    · subst hr1; simp [readReg_setReg]
    · by_cases hr2 : r = tmp
      · subst hr2; simp [readReg_setReg, hr1]
      · simp [readReg_setReg, hr1, hr2]
  refine ⟨?_, ?_, ?_⟩; rotate_left; rotate_left
  unfold add2Q_ops
  step_seq exec_addRR dst b _ _
  step_seq exec_movRR tmp dst _ _; rw [h1]
  step_seq exec_subRR tmp q2 _ _; rw [h2, h3]
  step_seq exec_cmovAE_RR dst tmp (decide (s.toNat < q2v.toNat)) _ _ (aluFlags_sub_w64_carry s q2v)
  rw [h4, h5, add2Q_cmov_uncond q2v a bv, hcore]
  exact execScalarSeq_nil _

/-- Unconditional branchless 10-insn 2-point butterfly:
`tmp := add2Q q2 a b`, `a := sub2Q q2 a b` (clobbers `b`; requires `a, b, q2, tmp` pairwise distinct). -/
def butterfly2_ops (a b q2 tmp : GPR) : List (Op × List Arg) := [
  ({ mn := .mov, w := .w64, form := .MR }, [.reg tmp, .reg a]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg tmp, .reg b]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg a,   .reg q2]),
  ({ mn := .sub, w := .w64, form := .MR }, [.reg a,   .reg b]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg b,   .reg tmp]),
  ({ mn := .sub, w := .w64, form := .MR }, [.reg b,   .reg q2]),
  (Op.cmovRM .unsignedGe .w64, [.reg tmp, .reg b]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg b,   .reg a]),
  ({ mn := .sub, w := .w64, form := .MR }, [.reg b,   .reg q2]),
  (Op.cmovRM .unsignedGe .w64, [.reg a,   .reg b])
]

theorem exec_butterfly2_ops (a b q2 tmp : GPR)
    (hab : a ≠ b) (haq : a ≠ q2) (hat : a ≠ tmp)
    (hbq : b ≠ q2) (hbt : b ≠ tmp) (hqt : q2 ≠ tmp)
    (st : ByteEval.State) :
    ∃ rip' flags' bVal, execScalarSeq (butterfly2_ops a b q2 tmp) st =
      .ok { core := ((st.core.setReg b bVal)
              |>.setReg tmp (add2Q (st.core.readReg q2) (st.core.readReg a) (st.core.readReg b)))
              |>.setReg a (sub2Q (st.core.readReg q2) (st.core.readReg a) (st.core.readReg b))
            rip := rip'
            flags := flags' } := by
  let av := st.core.readReg a; let bv := st.core.readReg b; let q2v := st.core.readReg q2
  let s := av + bv; let d := av + q2v - bv
  let c1 := (st.core.setReg tmp av).setReg tmp s
  let c2 := (c1.setReg a (av + q2v)).setReg a d
  let c3 := ((c2.setReg b s).setReg b (s - q2v)).setReg tmp (add2Q q2v av bv)
  have hcore : ((c3.setReg b d).setReg b (d - q2v)).setReg a (sub2Q q2v av bv) =
      ((st.core.setReg b (d - q2v)).setReg tmp (add2Q q2v av bv)).setReg a (sub2Q q2v av bv) := by
    dsimp only [c3, c2, c1]
    refine core_ext rfl rfl rfl (fun r => ?_)
    by_cases h1 : r = a
    · subst h1; simp [readReg_setReg]
    · by_cases h2 : r = tmp
      · subst h2; simp [readReg_setReg, h1, Ne.symm hbt]
      · by_cases h3 : r = b
        · subst h3; simp [readReg_setReg, h1, h2]
        · simp [readReg_setReg, h1, h2, h3]
  refine ⟨?_, ?_, d - q2v, ?_⟩; rotate_left; rotate_left
  unfold butterfly2_ops
  step_seq exec_movRR tmp a _ _
  step_seq exec_addRR tmp b _ _
  rw [show (st.core.setReg tmp av).readReg tmp = av by simp [readReg_setReg],
      show (st.core.setReg tmp av).readReg b = bv by simp [readReg_setReg, hbt, bv]]
  step_seq exec_addRR a q2 _ _
  rw [show c1.readReg a = av by simp [c1, readReg_setReg, hat, av],
      show c1.readReg q2 = q2v by simp [c1, readReg_setReg, hqt, q2v]]
  step_seq exec_subRR a b _ _
  rw [show (c1.setReg a (av + q2v)).readReg a = av + q2v by simp [readReg_setReg],
      show (c1.setReg a (av + q2v)).readReg b = bv by simp [c1, readReg_setReg, Ne.symm hab, hbt, bv]]
  step_seq exec_movRR b tmp _ _
  rw [show c2.readReg tmp = s by simp [c2, c1, readReg_setReg, Ne.symm hat]]
  step_seq exec_subRR b q2 _ _
  rw [show (c2.setReg b s).readReg b = s by simp [readReg_setReg],
      show (c2.setReg b s).readReg q2 = q2v by simp [c2, c1, readReg_setReg, Ne.symm hbq, Ne.symm haq, hqt, q2v]]
  step_seq exec_cmovAE_RR tmp b (decide (s.toNat < q2v.toNat)) _ _ (aluFlags_sub_w64_carry s q2v)
  rw [show ((c2.setReg b s).setReg b (s - q2v)).readReg b = s - q2v by simp [readReg_setReg],
      show ((c2.setReg b s).setReg b (s - q2v)).readReg tmp = s by simp [c2, c1, readReg_setReg, Ne.symm hbt, Ne.symm hat],
      add2Q_cmov_uncond q2v av bv]
  step_seq exec_movRR b a _ _
  rw [show c3.readReg a = d by simp [c3, c2, readReg_setReg, hat, hab]]
  step_seq exec_subRR b q2 _ _
  rw [show (c3.setReg b d).readReg b = d by simp [readReg_setReg],
      show (c3.setReg b d).readReg q2 = q2v by simp [c3, c2, c1, readReg_setReg, Ne.symm hbq, hqt, Ne.symm haq, q2v]]
  step_seq exec_cmovAE_RR a b (decide (d.toNat < q2v.toNat)) _ _ (aluFlags_sub_w64_carry d q2v)
  rw [show ((c3.setReg b d).setReg b (d - q2v)).readReg b = d - q2v by simp [readReg_setReg],
      show ((c3.setReg b d).setReg b (d - q2v)).readReg a = d by simp [c3, c2, readReg_setReg, hab, hat],
      sub2Q_cmov_uncond q2v av bv, hcore]
  exact execScalarSeq_nil _

/-- Unconditional 4-insn memory-operand Shoup multiplication:
given `rdx = v`, `[wBase + wDisp] = w`, `[wBase + wqDisp] = wq`, `[qBase + qDisp] = q`,
writes `rdx := mulShoup q w wq v` (clobbers only `tmp`). -/
def mulShoup_mem_ops (wBase qBase tmp : GPR) (wDisp wqDisp qDisp : Int32) : List (Op × List Arg) := [
  (Op.mulxVRM .w64, [.reg tmp, .reg tmp, .mem (Asm.mBase wBase wqDisp)]),
  ({ mn := .imul, w := .w64, form := .RM }, [.reg tmp, .mem (Asm.mBase qBase qDisp)]),
  ({ mn := .imul, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase wBase wDisp)]),
  ({ mn := .sub,  w := .w64, form := .MR }, [.reg .rdx, .reg tmp])
]

theorem exec_mulShoup_mem_ops (wBase qBase tmp : GPR) (wDisp wqDisp qDisp : Int32)
    (htd : tmp ≠ .rdx) (htw : tmp ≠ wBase) (htq : tmp ≠ qBase)
    (w wq q : Word) (st : ByteEval.State)
    (hwq : st.core.memory.read64? ((Asm.mBase wBase wqDisp).eval st.core) = .ok wq)
    (hq  : st.core.memory.read64? ((Asm.mBase qBase qDisp).eval st.core) = .ok q)
    (hw  : st.core.memory.read64? ((Asm.mBase wBase wDisp).eval st.core) = .ok w) :
    ∃ rip' flags' tmpVal, execScalarSeq (mulShoup_mem_ops wBase qBase tmp wDisp wqDisp qDisp) st =
      .ok { core := (st.core.setReg tmp tmpVal).setReg .rdx (mulShoup q w wq (st.core.readReg .rdx))
            rip := rip'
            flags := flags' } := by
  let v := st.core.readReg .rdx
  let quo := mulWideHi wq v
  let c1 := st.core.setReg tmp quo
  let c2 := c1.setReg tmp (quo * q)
  let c3 := c2.setReg .rdx (v * w)
  have h1 : (st.core.setReg tmp (mulWideLo wq v)).setReg tmp quo = c1 := setReg_setReg_same ..
  have hq' : c1.memory.read64? ((Asm.mBase qBase qDisp).eval c1) = .ok q := by
    rw [mBase_eval, show c1.readReg qBase = st.core.readReg qBase by simp [c1, readReg_setReg, Ne.symm htq], ← mBase_eval]
    exact hq
  have hw' : c2.memory.read64? ((Asm.mBase wBase wDisp).eval c2) = .ok w := by
    rw [mBase_eval, show c2.readReg wBase = st.core.readReg wBase by simp [c2, c1, readReg_setReg, Ne.symm htw], ← mBase_eval]
    exact hw
  have hsh : v * w - quo * q = mulShoup q w wq v := by
    unfold mulShoup; dsimp only [quo]; rw [mulWideHi_comm wq v]
  have hcore : (c3.setReg .rdx (v * w - quo * q)) =
      (st.core.setReg tmp (quo * q)).setReg .rdx (mulShoup q w wq v) := by
    dsimp only [c3, c2, c1]; rw [setReg_setReg_same, setReg_setReg_same, hsh]
  refine ⟨?_, ?_, quo * q, ?_⟩; rotate_left; rotate_left
  unfold mulShoup_mem_ops
  step_seq exec_mulxRM tmp tmp _ wq _ _ hwq
  rw [h1]
  step_seq exec_imulRM tmp _ q _ _ hq'
  rw [show c1.readReg tmp = quo by simp [c1, readReg_setReg]]
  step_seq exec_imulRM .rdx _ w _ _ hw'
  rw [show c2.readReg .rdx = v by simp [c2, c1, readReg_setReg, Ne.symm htd, v]]
  step_seq exec_subRR .rdx tmp _ _
  rw [show c3.readReg .rdx = v * w by simp [c3, readReg_setReg],
      show c3.readReg tmp = quo * q by simp [c3, c2, readReg_setReg, htd], hcore]
  exact execScalarSeq_nil _

/-- Unconditional 4-insn register-operand Shoup multiplication:
given `rdx = v`, writes `rdx := mulShoup q w wq v` (clobbers only `tmp`). -/
def mulShoup_reg_ops (w wq q tmp : GPR) : List (Op × List Arg) := [
  (Op.mulxVRM .w64, [.reg tmp, .reg tmp, .reg wq]),
  ({ mn := .imul, w := .w64, form := .RM }, [.reg tmp, .reg q]),
  ({ mn := .imul, w := .w64, form := .RM }, [.reg .rdx, .reg w]),
  ({ mn := .sub,  w := .w64, form := .MR }, [.reg .rdx, .reg tmp])
]

theorem exec_mulShoup_reg_ops (w wq q tmp : GPR)
    (htd : tmp ≠ .rdx) (htw : tmp ≠ w) (htq : tmp ≠ q)
    (st : ByteEval.State) :
    ∃ rip' flags' tmpVal, execScalarSeq (mulShoup_reg_ops w wq q tmp) st =
      .ok { core := (st.core.setReg tmp tmpVal)
              |>.setReg .rdx (mulShoup (st.core.readReg q) (st.core.readReg w) (st.core.readReg wq) (st.core.readReg .rdx))
            rip := rip'
            flags := flags' } := by
  let v := st.core.readReg .rdx
  let wv := st.core.readReg w; let wqv := st.core.readReg wq; let qv := st.core.readReg q
  let quo := mulWideHi wqv v
  let c1 := st.core.setReg tmp quo
  let c2 := c1.setReg tmp (quo * qv)
  let c3 := c2.setReg .rdx (v * wv)
  have h1 : (st.core.setReg tmp (mulWideLo wqv v)).setReg tmp quo = c1 := setReg_setReg_same ..
  have hsh : v * wv - quo * qv = mulShoup qv wv wqv v := by
    unfold mulShoup; dsimp only [quo]; rw [mulWideHi_comm wqv v]
  have hcore : c3.setReg .rdx (v * wv - quo * qv) =
      (st.core.setReg tmp (quo * qv)).setReg .rdx (mulShoup qv wv wqv v) := by
    dsimp only [c3, c2, c1]; rw [setReg_setReg_same, setReg_setReg_same, hsh]
  refine ⟨?_, ?_, quo * qv, ?_⟩; rotate_left; rotate_left
  unfold mulShoup_reg_ops
  step_seq exec_mulxRR tmp tmp wq _ _
  rw [h1]
  step_seq exec_imulRR tmp q _ _
  rw [show c1.readReg tmp = quo by simp [c1, readReg_setReg],
      show c1.readReg q = qv by simp [c1, readReg_setReg, Ne.symm htq, qv]]
  step_seq exec_imulRR .rdx w _ _
  rw [show c2.readReg .rdx = v by simp [c2, c1, readReg_setReg, Ne.symm htd, v],
      show c2.readReg w = wv by simp [c2, c1, readReg_setReg, Ne.symm htw, wv]]
  step_seq exec_subRR .rdx tmp _ _
  rw [show c3.readReg .rdx = v * wv by simp [c3, readReg_setReg],
      show c3.readReg tmp = quo * qv by simp [c3, c2, readReg_setReg, htd], hcore]
  exact execScalarSeq_nil _

/-- Reusable 6-register callee-saved prologue (`push rbx..r15`). -/
def push6_ops : List (Op × List Arg) := [
  ({ mn := .push, w := .w64, form := .O }, [.reg .rbx]),
  ({ mn := .push, w := .w64, form := .O }, [.reg .rbp]),
  ({ mn := .push, w := .w64, form := .O }, [.reg .r12]),
  ({ mn := .push, w := .w64, form := .O }, [.reg .r13]),
  ({ mn := .push, w := .w64, form := .O }, [.reg .r14]),
  ({ mn := .push, w := .w64, form := .O }, [.reg .r15])
]

/-- Reusable 6-register callee-saved epilogue (`pop r15..rbx`). -/
def pop6_ops : List (Op × List Arg) := [
  ({ mn := .pop, w := .w64, form := .O }, [.reg .r15]),
  ({ mn := .pop, w := .w64, form := .O }, [.reg .r14]),
  ({ mn := .pop, w := .w64, form := .O }, [.reg .r13]),
  ({ mn := .pop, w := .w64, form := .O }, [.reg .r12]),
  ({ mn := .pop, w := .w64, form := .O }, [.reg .rbp]),
  ({ mn := .pop, w := .w64, form := .O }, [.reg .rbx])
]

theorem exec_push6_ops_S (stkInit : Array UInt64) (st0 : ByteEval.State)
    (hszStk : stkInit.size = 6)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6) :
    ∃ (rip' : Word) (m' : Memory),
      execScalarSeq push6_ops st0 =
        .ok { st0 with core := { st0.core.setReg .rsp (st0.core.readReg .rsp - 48) with memory := m' }, rip := rip' } ∧
      MemArray m' (st0.core.readReg .rsp - 48)
        #[st0.core.readReg .r15, st0.core.readReg .r14, st0.core.readReg .r13,
          st0.core.readReg .r12, st0.core.readReg .rbp, st0.core.readReg .rbx] ∧
      (∀ addr v, ((st0.core.readReg .rsp - 48).toNat + 48 ≤ addr.toNat ∨ addr.toNat + 8 ≤ (st0.core.readReg .rsp - 48).toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st0.core.memory.read64? addr = .ok v → m'.read64? addr = .ok v) ∧
      (∀ base arr, DisjointRanges (st0.core.readReg .rsp - 48) 6 base arr.size →
        MemArray st0.core.memory base arr → MemArray m' base arr) ∧
      (∀ base len, MemWritable st0.core.memory base len → MemWritable m' base len) ∧
      (∀ base arr (P : Nat → Prop), DisjointRangesPL base arr.size P (st0.core.readReg .rsp - 48) 6 →
        MemArrayS st0.core.memory base arr P → MemArrayS m' base arr P) ∧
      (∀ base len (Pw : Nat → Prop), MemWritableP st0.core.memory base len Pw → MemWritableP m' base len Pw) := by
  let rsp0 := st0.core.readReg .rsp
  let stkBase := rsp0 - 48
  have hrspLo' : 48 ≤ rsp0.toNat := hrspLo
  have hrspAl' : rsp0.toNat % 8 = 0 := hrspAl
  have hrspNo' : rsp0.toNat + 8 ≤ 2 ^ 64 := hrspNo
  have hstkToNat : stkBase.toNat = rsp0.toNat - 48 := by
    simpa only [stkBase, show (48 : UInt64) = UInt64.ofNat 48 from rfl] using sub_u64_exact rsp0 48 hrspLo'
  have hstkAl : stkBase.toNat % 8 = 0 := by omega
  have hstkNo6 : stkBase.toNat + 8 * 6 < 2 ^ 64 := by omega
  have hstkSlot : ∀ j : Nat, j ≤ 6 → stkBase + UInt64.ofNat (8 * j) = rsp0 - UInt64.ofNat (8 * (6 - j)) := by
    intro j hj; apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega),
        hstkToNat, Nat.mod_eq_of_lt (by omega), sub_u64_exact rsp0 (8 * (6 - j)) (by omega)]; omega
  have hsubStep : ∀ k : Nat, k ≤ 40 → rsp0 - UInt64.ofNat k - 8 = rsp0 - UInt64.ofNat (k + 8) := by
    intro k hk; apply UInt64.toNat_inj.mp
    have h8 : (8 : UInt64) = UInt64.ofNat 8 := rfl
    rw [h8, sub_u64_exact (rsp0 - UInt64.ofNat k) 8 (by rw [sub_u64_exact rsp0 k (by omega)]; omega),
        sub_u64_exact rsp0 k (by omega), sub_u64_exact rsp0 (k + 8) (by omega)]; omega
  have hsub16 : rsp0 - 8 - 8 = rsp0 - 16 := hsubStep 8 (by omega)
  have hsub24 : rsp0 - 16 - 8 = rsp0 - 24 := hsubStep 16 (by omega)
  have hsub32 : rsp0 - 24 - 8 = rsp0 - 32 := hsubStep 24 (by omega)
  have hsub40 : rsp0 - 32 - 8 = rsp0 - 40 := hsubStep 32 (by omega)
  have hsub48 : rsp0 - 40 - 8 = rsp0 - 48 := hsubStep 40 (by omega)
  let rbx0 := st0.core.readReg .rbx; let rbp0 := st0.core.readReg .rbp
  let r12_0 := st0.core.readReg .r12; let r13_0 := st0.core.readReg .r13
  let r14_0 := st0.core.readReg .r14; let r15_0 := st0.core.readReg .r15
  let ms1 := st0.core.memory.write64 (stkBase + UInt64.ofNat (8 * 5)) rbx0
  let ms2 := ms1.write64 (stkBase + UInt64.ofNat (8 * 4)) rbp0
  let ms3 := ms2.write64 (stkBase + UInt64.ofNat (8 * 3)) r12_0
  let ms4 := ms3.write64 (stkBase + UInt64.ofNat (8 * 2)) r13_0
  let ms5 := ms4.write64 (stkBase + UInt64.ofNat (8 * 1)) r14_0
  let ms6 := ms5.write64 (stkBase + UInt64.ofNat (8 * 0)) r15_0
  let stk1 := stkInit.set 5 rbx0 (by omega)
  let stk2 := stk1.set 4 rbp0 (by simp only [stk1, Array.size_set]; omega)
  let stk3 := stk2.set 3 r12_0 (by simp only [stk2, stk1, Array.size_set]; omega)
  let stk4 := stk3.set 2 r13_0 (by simp only [stk3, stk2, stk1, Array.size_set]; omega)
  let stk5 := stk4.set 1 r14_0 (by simp only [stk4, stk3, stk2, stk1, Array.size_set]; omega)
  let stk6 := stk5.set 0 r15_0 (by simp only [stk5, stk4, stk3, stk2, stk1, Array.size_set]; omega)
  have hstkSz : stk1.size = 6 ∧ stk2.size = 6 ∧ stk3.size = 6 ∧ stk4.size = 6 ∧ stk5.size = 6 ∧ stk6.size = 6 := by
    simp [stk6, stk5, stk4, stk3, stk2, stk1, hszStk]
  have hstkEq : stk6 = #[r15_0, r14_0, r13_0, r12_0, rbp0, rbx0] := by
    apply Array.ext (by simp [hstkSz])
    intro j hj1 hj2
    have hj6 : j < 6 := by simpa using hj2
    match j, hj6 with
    | 0, _ => simp only [stk6, Array.getElem_set_self]; rfl
    | 1, _ => simp only [stk6, stk5]; rw [Array.getElem_set_ne (by simp [stk4, stk3, stk2, stk1, hszStk]) (by simp [stk4, stk3, stk2, stk1, hszStk]) (by omega), Array.getElem_set_self]; rfl
    | 2, _ => simp only [stk6, stk5, stk4]; rw [Array.getElem_set_ne (by simp [stk3, stk2, stk1, hszStk]) (by simp [stk3, stk2, stk1, hszStk]) (by omega), Array.getElem_set_ne (by simp [stk3, stk2, stk1, hszStk]) (by simp [stk3, stk2, stk1, hszStk]) (by omega), Array.getElem_set_self]; rfl
    | 3, _ => simp only [stk6, stk5, stk4, stk3]; rw [Array.getElem_set_ne (by simp [stk2, stk1, hszStk]) (by simp [stk2, stk1, hszStk]) (by omega), Array.getElem_set_ne (by simp [stk2, stk1, hszStk]) (by simp [stk2, stk1, hszStk]) (by omega), Array.getElem_set_ne (by simp [stk2, stk1, hszStk]) (by simp [stk2, stk1, hszStk]) (by omega), Array.getElem_set_self]; rfl
    | 4, _ => simp only [stk6, stk5, stk4, stk3, stk2]; rw [Array.getElem_set_ne (by simp [stk1, hszStk]) (by simp [stk1, hszStk]) (by omega), Array.getElem_set_ne (by simp [stk1, hszStk]) (by simp [stk1, hszStk]) (by omega), Array.getElem_set_ne (by simp [stk1, hszStk]) (by simp [stk1, hszStk]) (by omega), Array.getElem_set_ne (by simp [stk1, hszStk]) (by simp [stk1, hszStk]) (by omega), Array.getElem_set_self]; rfl
    | 5, _ => simp only [stk6, stk5, stk4, stk3, stk2, stk1]; rw [Array.getElem_set_ne (by simp [hszStk]) (by simp [hszStk]) (by omega), Array.getElem_set_ne (by simp [hszStk]) (by simp [hszStk]) (by omega), Array.getElem_set_ne (by simp [hszStk]) (by simp [hszStk]) (by omega), Array.getElem_set_ne (by simp [hszStk]) (by simp [hszStk]) (by omega), Array.getElem_set_ne (by simp [hszStk]) (by simp [hszStk]) (by omega), Array.getElem_set_self]; rfl
  have hmStk6 : MemArray ms6 stkBase #[r15_0, r14_0, r13_0, r12_0, rbp0, rbx0] := by
    rw [← hstkEq]
    exact memArray_write64 (memArray_write64 (memArray_write64 (memArray_write64 (memArray_write64
      (memArray_write64 hmStk (by omega) rbx0) (by simp only [Array.size_set]; omega) rbp0)
      (by simp only [Array.size_set]; omega) r12_0) (by simp only [Array.size_set]; omega) r13_0)
      (by simp only [Array.size_set]; omega) r14_0) (by simp only [Array.size_set]; omega) r15_0
  let cP1 : Core := { st0.core.setReg .rsp (rsp0 - 8) with memory := ms1 }
  let cP2 : Core := { cP1.setReg .rsp (rsp0 - 16) with memory := ms2 }
  let cP3 : Core := { cP2.setReg .rsp (rsp0 - 24) with memory := ms3 }
  let cP4 : Core := { cP3.setReg .rsp (rsp0 - 32) with memory := ms4 }
  let cP5 : Core := { cP4.setReg .rsp (rsp0 - 40) with memory := ms5 }
  let cP6 : Core := { cP5.setReg .rsp (rsp0 - 48) with memory := ms6 }
  have hcP6 : cP6 = { st0.core.setReg .rsp (rsp0 - 48) with memory := ms6 } := by
    dsimp only [cP6, cP5, cP4, cP3, cP2, cP1]
    refine core_ext rfl rfl rfl (fun r => ?_)
    by_cases h : r = .rsp
    · subst h; simp [readReg_withMem, readReg_setReg]
    · simp [readReg_withMem, readReg_setReg, h]
  have hseq : ∃ rip', execScalarSeq push6_ops st0 = .ok { st0 with core := cP6, rip := rip' } := by
    refine ⟨?_, ?_⟩; rotate_left
    unfold push6_ops
    step_seq exec_push64 .rbx ms1 _ _ (by
      rw [show st0.core.readReg .rsp - 8 = stkBase + UInt64.ofNat (8 * 5) from (hstkSlot 5 (by omega)).symm]
      exact write64?_of_writable hstkNo6 hwStk (by omega))
    step_seq exec_push64 .rbp ms2 _ _ (by
      rw [show cP1.readReg .rsp = rsp0 - 8 by simp [cP1, readReg_withMem, readReg_setReg],
          show cP1.readReg .rbp = rbp0 by simp [cP1, readReg_withMem, readReg_setReg, rbp0],
          hsub16, show rsp0 - 16 = stkBase + UInt64.ofNat (8 * 4) from (hstkSlot 4 (by omega)).symm]
      exact write64?_of_writable hstkNo6 (memWritable_write64 hwStk _ _) (by omega))
    rw [show cP1.readReg .rsp - 8 = rsp0 - 16 by rw [show cP1.readReg .rsp = rsp0 - 8 by simp [cP1, readReg_withMem, readReg_setReg]]; exact hsub16]
    step_seq exec_push64 .r12 ms3 _ _ (by
      rw [show cP2.readReg .rsp = rsp0 - 16 by simp [cP2, readReg_withMem, readReg_setReg],
          show cP2.readReg .r12 = r12_0 by simp [cP2, cP1, readReg_withMem, readReg_setReg, r12_0],
          hsub24, show rsp0 - 24 = stkBase + UInt64.ofNat (8 * 3) from (hstkSlot 3 (by omega)).symm]
      exact write64?_of_writable hstkNo6 (memWritable_write64 (memWritable_write64 hwStk _ _) _ _) (by omega))
    rw [show cP2.readReg .rsp - 8 = rsp0 - 24 by rw [show cP2.readReg .rsp = rsp0 - 16 by simp [cP2, readReg_withMem, readReg_setReg]]; exact hsub24]
    step_seq exec_push64 .r13 ms4 _ _ (by
      rw [show cP3.readReg .rsp = rsp0 - 24 by simp [cP3, readReg_withMem, readReg_setReg],
          show cP3.readReg .r13 = r13_0 by simp [cP3, cP2, cP1, readReg_withMem, readReg_setReg, r13_0],
          hsub32, show rsp0 - 32 = stkBase + UInt64.ofNat (8 * 2) from (hstkSlot 2 (by omega)).symm]
      exact write64?_of_writable hstkNo6 (memWritable_write64 (memWritable_write64 (memWritable_write64 hwStk _ _) _ _) _ _) (by omega))
    rw [show cP3.readReg .rsp - 8 = rsp0 - 32 by rw [show cP3.readReg .rsp = rsp0 - 24 by simp [cP3, readReg_withMem, readReg_setReg]]; exact hsub32]
    step_seq exec_push64 .r14 ms5 _ _ (by
      rw [show cP4.readReg .rsp = rsp0 - 32 by simp [cP4, readReg_withMem, readReg_setReg],
          show cP4.readReg .r14 = r14_0 by simp [cP4, cP3, cP2, cP1, readReg_withMem, readReg_setReg, r14_0],
          hsub40, show rsp0 - 40 = stkBase + UInt64.ofNat (8 * 1) from (hstkSlot 1 (by omega)).symm]
      exact write64?_of_writable hstkNo6 (memWritable_write64 (memWritable_write64 (memWritable_write64 (memWritable_write64 hwStk _ _) _ _) _ _) _ _) (by omega))
    rw [show cP4.readReg .rsp - 8 = rsp0 - 40 by rw [show cP4.readReg .rsp = rsp0 - 32 by simp [cP4, readReg_withMem, readReg_setReg]]; exact hsub40]
    step_seq exec_push64 .r15 ms6 _ _ (by
      rw [show cP5.readReg .rsp = rsp0 - 40 by simp [cP5, readReg_withMem, readReg_setReg],
          show cP5.readReg .r15 = r15_0 by simp [cP5, cP4, cP3, cP2, cP1, readReg_withMem, readReg_setReg, r15_0],
          hsub48, show rsp0 - 48 = stkBase + UInt64.ofNat (8 * 0) from (hstkSlot 0 (by omega)).symm]
      exact write64?_of_writable hstkNo6 (memWritable_write64 (memWritable_write64 (memWritable_write64 (memWritable_write64 (memWritable_write64 hwStk _ _) _ _) _ _) _ _) _ _) (by omega))
    rw [show cP5.readReg .rsp - 8 = rsp0 - 48 by rw [show cP5.readReg .rsp = rsp0 - 40 by simp [cP5, readReg_withMem, readReg_setReg]]; exact hsub48]
    exact execScalarSeq_nil _
  obtain ⟨rip', hseq⟩ := hseq
  rw [hcP6] at hseq
  refine ⟨rip', ms6, hseq, hmStk6, ?_, ?_, ?_, ?_, ?_⟩
  · intro addr v hdisj hal hno hread
    have hd6 : stkBase.toNat + 8 * 6 ≤ addr.toNat ∨ addr.toNat + 8 ≤ stkBase.toNat := hdisj
    exact read64?_write64_disjoint hstkNo6 hstkAl hal hno hd6 (by omega)
      (read64?_write64_disjoint hstkNo6 hstkAl hal hno hd6 (by omega)
        (read64?_write64_disjoint hstkNo6 hstkAl hal hno hd6 (by omega)
          (read64?_write64_disjoint hstkNo6 hstkAl hal hno hd6 (by omega)
            (read64?_write64_disjoint hstkNo6 hstkAl hal hno hd6 (by omega)
              (read64?_write64_disjoint hstkNo6 hstkAl hal hno hd6 (by omega) hread)))))
  · intro base arr hdisj hm
    exact memArray_write64_disjoint (memArray_write64_disjoint (memArray_write64_disjoint
      (memArray_write64_disjoint (memArray_write64_disjoint (memArray_write64_disjoint hm
        hstkNo6 hstkAl hdisj (by omega) rbx0) hstkNo6 hstkAl hdisj (by omega) rbp0)
        hstkNo6 hstkAl hdisj (by omega) r12_0) hstkNo6 hstkAl hdisj (by omega) r13_0)
        hstkNo6 hstkAl hdisj (by omega) r14_0) hstkNo6 hstkAl hdisj (by omega) r15_0
  · intro base len hw
    exact memWritable_write64 (memWritable_write64 (memWritable_write64
      (memWritable_write64 (memWritable_write64 (memWritable_write64 hw _ _) _ _) _ _) _ _) _ _) _ _
  · intro base arr P hdisj hm
    exact memArrayP_write64_disjointPR (memArrayP_write64_disjointPR (memArrayP_write64_disjointPR
      (memArrayP_write64_disjointPR (memArrayP_write64_disjointPR (memArrayP_write64_disjointPR hm
        hstkNo6 hstkAl hdisj (by omega) rbx0) hstkNo6 hstkAl hdisj (by omega) rbp0)
        hstkNo6 hstkAl hdisj (by omega) r12_0) hstkNo6 hstkAl hdisj (by omega) r13_0)
        hstkNo6 hstkAl hdisj (by omega) r14_0) hstkNo6 hstkAl hdisj (by omega) r15_0
  · intro base len Pw hw
    exact memWritableP_write64 (memWritableP_write64 (memWritableP_write64
      (memWritableP_write64 (memWritableP_write64 (memWritableP_write64 hw _ _) _ _) _ _) _ _) _ _) _ _

theorem exec_push6_ops (stkInit : Array UInt64) (st0 : ByteEval.State)
    (hszStk : stkInit.size = 6)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6) :
    ∃ (rip' : Word) (m' : Memory),
      execScalarSeq push6_ops st0 =
        .ok { st0 with core := { st0.core.setReg .rsp (st0.core.readReg .rsp - 48) with memory := m' }, rip := rip' } ∧
      MemArray m' (st0.core.readReg .rsp - 48)
        #[st0.core.readReg .r15, st0.core.readReg .r14, st0.core.readReg .r13,
          st0.core.readReg .r12, st0.core.readReg .rbp, st0.core.readReg .rbx] ∧
      (∀ addr v, ((st0.core.readReg .rsp - 48).toNat + 48 ≤ addr.toNat ∨ addr.toNat + 8 ≤ (st0.core.readReg .rsp - 48).toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st0.core.memory.read64? addr = .ok v → m'.read64? addr = .ok v) ∧
      (∀ base arr, DisjointRanges (st0.core.readReg .rsp - 48) 6 base arr.size →
        MemArray st0.core.memory base arr → MemArray m' base arr) ∧
      (∀ base len, MemWritable st0.core.memory base len → MemWritable m' base len) :=
  let ⟨rip', m', h1, h2, h3, h4, h5, _, _⟩ := exec_push6_ops_S stkInit st0 hszStk hrspLo hrspAl hrspNo hmStk hwStk
  ⟨rip', m', h1, h2, h3, h4, h5⟩

theorem exec_pop6_ops (r15_0 r14_0 r13_0 r12_0 rbp0 rbx0 rsp0 : Word) (st : ByteEval.State)
    (hrspLo : 48 ≤ rsp0.toNat) (hrspNo : rsp0.toNat + 8 ≤ 2 ^ 64)
    (hrsp : st.core.readReg .rsp = rsp0 - 48)
    (hmStk : MemArray st.core.memory (rsp0 - 48) #[r15_0, r14_0, r13_0, r12_0, rbp0, rbx0]) :
    ∃ (rip' : Word) (c' : Core),
      execScalarSeq pop6_ops st = .ok { st with core := c', rip := rip' } ∧
      c'.memory = st.core.memory ∧
      c'.readReg .rsp = rsp0 ∧
      c'.readReg .rbx = rbx0 ∧ c'.readReg .rbp = rbp0 ∧
      c'.readReg .r12 = r12_0 ∧ c'.readReg .r13 = r13_0 ∧
      c'.readReg .r14 = r14_0 ∧ c'.readReg .r15 = r15_0 := by
  let stkBase := rsp0 - 48
  have hstkToNat : stkBase.toNat = rsp0.toNat - 48 := by
    simpa only [stkBase, show (48 : UInt64) = UInt64.ofNat 48 from rfl] using sub_u64_exact rsp0 48 hrspLo
  have hstkNo6 : stkBase.toNat + 8 * 6 < 2 ^ 64 := by omega
  have hstkAdd : ∀ j : Nat, j < 6 → stkBase + UInt64.ofNat (8 * j) + 8 = stkBase + UInt64.ofNat (8 * (j + 1)) :=
    fun j hj => addr_add_limb stkBase j 1 (by omega)
  have h6eq : stkBase + UInt64.ofNat (8 * 6) = rsp0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * 6 < 2 ^ 64 by omega),
        hstkToNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hr : ∀ j : Nat, (hj : j < 6) →
      st.core.memory.read64? (stkBase + UInt64.ofNat (8 * j)) =
        .ok (#[r15_0, r14_0, r13_0, r12_0, rbp0, rbx0][j]'(by simpa using hj)) :=
    fun j hj => read64?_of_memArray hmStk (by simpa using hj)
  let cR : Core := (((((((((((st.core
      |>.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0)
      |>.setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0)
      |>.setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0)
      |>.setReg .rsp (stkBase + UInt64.ofNat (8 * 4))).setReg .r12 r12_0)
      |>.setReg .rsp (stkBase + UInt64.ofNat (8 * 5))).setReg .rbp rbp0)
      |>.setReg .rsp (stkBase + UInt64.ofNat (8 * 6))).setReg .rbx rbx0
  have hseq : ∃ rip', execScalarSeq pop6_ops st = .ok { st with core := cR, rip := rip' } := by
    refine ⟨?_, ?_⟩; rotate_left
    unfold pop6_ops
    step_seq exec_pop64 .r15 r15_0 _ _ (by rw [hrsp]; simpa using hr 0 (by omega))
    rw [show st.core.readReg .rsp + 8 = stkBase + UInt64.ofNat (8 * 1) by
          rw [hrsp]; have h0 := hstkAdd 0 (by omega)
          simpa only [Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using h0]
    step_seq exec_pop64 .r14 r14_0 _ _ (by
      rw [show ((st.core.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).readReg .rsp =
            stkBase + UInt64.ofNat (8 * 1) by simp [readReg_setReg]]
      exact hr 1 (by omega))
    rw [show ((st.core.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).readReg .rsp + 8 =
          stkBase + UInt64.ofNat (8 * 2) by
          rw [show ((st.core.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).readReg .rsp =
                stkBase + UInt64.ofNat (8 * 1) by simp [readReg_setReg]]
          exact hstkAdd 1 (by omega)]
    step_seq exec_pop64 .r13 r13_0 _ _ (by
      rw [show ((((st.core.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).readReg .rsp =
            stkBase + UInt64.ofNat (8 * 2) by simp [readReg_setReg]]
      exact hr 2 (by omega))
    rw [show ((((st.core.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).readReg .rsp + 8 =
          stkBase + UInt64.ofNat (8 * 3) by
          rw [show ((((st.core.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).readReg .rsp =
                stkBase + UInt64.ofNat (8 * 2) by simp [readReg_setReg]]
          exact hstkAdd 2 (by omega)]
    step_seq exec_pop64 .r12 r12_0 _ _ (by
      rw [show ((((((st.core.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).readReg .rsp =
            stkBase + UInt64.ofNat (8 * 3) by simp [readReg_setReg]]
      exact hr 3 (by omega))
    rw [show ((((((st.core.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).readReg .rsp + 8 =
          stkBase + UInt64.ofNat (8 * 4) by
          rw [show ((((((st.core.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).readReg .rsp =
                stkBase + UInt64.ofNat (8 * 3) by simp [readReg_setReg]]
          exact hstkAdd 3 (by omega)]
    step_seq exec_pop64 .rbp rbp0 _ _ (by
      rw [show ((((((((st.core.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 4))).setReg .r12 r12_0).readReg .rsp =
            stkBase + UInt64.ofNat (8 * 4) by simp [readReg_setReg]]
      exact hr 4 (by omega))
    rw [show ((((((((st.core.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 4))).setReg .r12 r12_0).readReg .rsp + 8 =
          stkBase + UInt64.ofNat (8 * 5) by
          rw [show ((((((((st.core.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 4))).setReg .r12 r12_0).readReg .rsp =
                stkBase + UInt64.ofNat (8 * 4) by simp [readReg_setReg]]
          exact hstkAdd 4 (by omega)]
    step_seq exec_pop64 .rbx rbx0 _ _ (by
      rw [show ((((((((((st.core.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 4))).setReg .r12 r12_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 5))).setReg .rbp rbp0).readReg .rsp =
            stkBase + UInt64.ofNat (8 * 5) by simp [readReg_setReg]]
      exact hr 5 (by omega))
    rw [show ((((((((((st.core.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 4))).setReg .r12 r12_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 5))).setReg .rbp rbp0).readReg .rsp + 8 =
          stkBase + UInt64.ofNat (8 * 6) by
          rw [show ((((((((((st.core.setReg .rsp (stkBase + UInt64.ofNat (8 * 1))).setReg .r15 r15_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 2))).setReg .r14 r14_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 3))).setReg .r13 r13_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 4))).setReg .r12 r12_0).setReg .rsp (stkBase + UInt64.ofNat (8 * 5))).setReg .rbp rbp0).readReg .rsp =
                stkBase + UInt64.ofNat (8 * 5) by simp [readReg_setReg]]
          exact hstkAdd 5 (by omega)]
    exact execScalarSeq_nil _
  obtain ⟨rip', hseq⟩ := hseq
  refine ⟨rip', cR, hseq, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [cR, readReg_setReg]; exact h6eq
  · simp [cR, readReg_setReg]
  · simp [cR, readReg_setReg]
  · simp [cR, readReg_setReg]
  · simp [cR, readReg_setReg]
  · simp [cR, readReg_setReg]
  · simp [cR, readReg_setReg]

/-! ## 2. Generic Single-Loop Scalar Kernel Driver (Zero Boilerplate Across All 6 NTT Kernels) -/

/-- A scalar kernel with layout `entry ; jz .done ; .loop: body ; jnz .loop ; .done: done ; ret`. -/
structure SingleLoopKernel where
  entry : List (Op × List Arg)
  body  : List (Op × List Arg)
  done  : List (Op × List Arg)

namespace SingleLoopKernel

def offLoop (k : SingleLoopKernel) : Nat := (rowsBytes k.entry).length + 6
def offJnz  (k : SingleLoopKernel) : Nat := k.offLoop + (rowsBytes k.body).length
def offDone (k : SingleLoopKernel) : Nat := k.offJnz + 6
def offRet  (k : SingleLoopKernel) : Nat := k.offDone + (rowsBytes k.done).length

def jzSkip  (k : SingleLoopKernel) : Op × List Arg := (Op.jccRel32 .eq, [.imm (rel32Disp k.offLoop k.offDone)])
def jnzBack (k : SingleLoopKernel) : Op × List Arg := (Op.jccRel32 .ne, [.imm (rel32Disp k.offDone k.offLoop)])
def retRow  : Op × List Arg := (Op.retZO, [])

def rows (k : SingleLoopKernel) : List (Op × List Arg) :=
  k.entry ++ [k.jzSkip] ++ k.body ++ [k.jnzBack] ++ k.done ++ [retRow]

def bytes (k : SingleLoopKernel) : ByteArray :=
  ⟨(rowsBytes k.rows).toArray⟩

private theorem jccRel32_len (cc : Condition) (imm : Word) :
    (Encode.encodeList (Op.jccRel32 cc) [.imm imm]).length = 6 := by
  cases cc <;> rfl

/-- Body execution driver for any `SingleLoopKernel` stopping at `k.offRet` (no `ret`, no `hret`). -/
theorem run_body_spec (k : SingleLoopKernel)
    (hvalid : rowsValid k.rows = true)
    (hlinE : k.entry.all (fun p => isLinearOp p.1) = true)
    (hlinB : k.body.all  (fun p => isLinearOp p.1) = true)
    (hlinD : k.done.all  (fun p => isLinearOp p.1) = true)
    (hlenE : (rowsBytes k.entry).length < 2 ^ 28)
    (hlenB : (rowsBytes k.body).length  < 2 ^ 28)
    (hlenD : (rowsBytes k.done).length  < 2 ^ 28)
    (textBase : Word) (st0 : ByteEval.State) (rem0 : Nat)
    (hrip0 : st0.rip = textBase) (hremLt : rem0 < 2 ^ 64)
    (Inv : Nat → Core → Prop) (Post : Core → Prop)
    (hentry : ∃ stE, execScalarSeq k.entry st0 = .ok stE ∧
      stE.flags.zero = some (UInt64.ofNat rem0 == 0) ∧ Inv rem0 stE.core)
    (hbody : ∀ r (st : ByteEval.State), r + 1 ≤ rem0 → Inv (r + 1) st.core →
      ∃ st', execScalarSeq k.body st = .ok st' ∧
        st'.flags.zero = some (UInt64.ofNat r == 0) ∧ Inv r st'.core)
    (hdone : ∀ (stD : ByteEval.State), Inv 0 stD.core →
      ∃ stR, execScalarSeq k.done stD = .ok stR ∧ Post stR.core) :
    ∃ (fuel : Nat) (stR : ByteEval.State),
      ByteEval.run k.bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat k.offRet ∧
      Post stR.core := by
  have hlenJz : (Encode.encodeList k.jzSkip.1 k.jzSkip.2).length = 6 := jccRel32_len .eq _
  have hlenJnz : (Encode.encodeList k.jnzBack.1 k.jnzBack.2).length = 6 := jccRel32_len .ne _
  have hbLoop : k.offLoop < 2 ^ 31 := by unfold offLoop; omega
  have hbJnz  : k.offJnz  < 2 ^ 31 := by unfold offJnz offLoop; omega
  have hbDone : k.offDone < 2 ^ 31 := by unfold offDone offJnz offLoop; omega
  have hbRet  : k.offRet  < 2 ^ 31 := by unfold offRet offDone offJnz offLoop; omega
  have hpreLoop : (rowsBytes (k.entry ++ [k.jzSkip])).length = k.offLoop := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append, hlenJz]; unfold offLoop; rfl
  have hpreJnz : (rowsBytes (k.entry ++ [k.jzSkip] ++ k.body)).length = k.offJnz := by
    rw [rowsBytes_append, List.length_append, hpreLoop]; unfold offJnz; rfl
  have hpreDone : (rowsBytes (k.entry ++ [k.jzSkip] ++ k.body ++ [k.jnzBack])).length = k.offDone := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append, hlenJz, hlenJnz]
    unfold offDone offJnz offLoop; omega
  have hpreRet : (rowsBytes (k.entry ++ [k.jzSkip] ++ k.body ++ [k.jnzBack] ++ k.done)).length = k.offRet := by
    rw [rowsBytes_append, List.length_append, hpreDone]; unfold offRet; rfl
  -- Phase 1: entry
  obtain ⟨stE, hseqE, hzfE, hinvE⟩ := hentry
  have hripE : stE.rip = textBase + UInt64.ofNat (rowsBytes k.entry).length := by
    have hr := execScalarSeq_rip k.entry (fun p hp => List.all_eq_true.mp hlinE p hp) st0 stE hseqE
    rwa [hrip0] at hr
  have hbytesEntry : k.bytes =
      ⟨([] ++ Encode.encodeRowsList k.entry ++
        rowsBytes ([k.jzSkip] ++ k.body ++ [k.jnzBack] ++ k.done ++ [retRow])).toArray⟩ := by
    unfold bytes rows; simp only [rowsBytes_append, List.nil_append, List.append_assoc]; rfl
  have hrunE : ByteEval.run k.bytes textBase k.entry.length st0 = .ok stE := by
    rw [hbytesEntry]
    have hv : ∀ p ∈ k.entry, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
      fun p hp => rowsValid_mem hvalid p (by simp only [rows, List.mem_append, hp, true_or])
    have hl : ∀ p ∈ k.entry, ∀ s s',
        ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
        s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
      fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp hlinE p hp) hx
    have hbd : ([] : List UInt8).length + (Encode.encodeRowsList k.entry).length < 2 ^ 64 := by
      rw [encodeRowsList_eq_rowsBytes]; simp only [List.length_nil]; omega
    rw [byteRun_seq [] _ k.entry hv hl textBase st0 (by simp [hrip0]) hbd]
    exact hseqE
  -- Phase 1b: jzSkip
  have hbytesJz : k.bytes =
      ⟨(rowsBytes k.entry ++ Encode.encodeList k.jzSkip.1 k.jzSkip.2 ++
        rowsBytes (k.body ++ [k.jnzBack] ++ k.done ++ [retRow])).toArray⟩ := by
    simp only [bytes, rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
  have hvJz : k.jzSkip.1 ∈ Op.rows ∧ k.jzSkip.1.argsOk k.jzSkip.2 = true :=
    rowsValid_mem hvalid k.jzSkip (by simp only [rows, List.mem_append, List.mem_singleton, true_or, or_true])
  have hstepJz : ByteEval.step k.bytes textBase stE =
      .ok { stE with rip := if UInt64.ofNat rem0 == 0
        then textBase + UInt64.ofNat k.offDone
        else textBase + UInt64.ofNat k.offLoop } := by
    rw [hbytesJz, byteStep_at _ _ hvJz.1 hvJz.2 textBase stE hripE (by omega), hlenJz]
    dsimp only [jzSkip]
    rw [exec_jcc_eq _ _ 6 stE hzfE]
    have hfall : stE.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat k.offLoop := by
      rw [hripE, rip_add_step _ _ _ (by omega)]; unfold offLoop; rfl
    have htake : stE.rip + UInt64.ofNat 6 + rel32Disp k.offLoop k.offDone =
        textBase + UInt64.ofNat k.offDone := by
      rw [hfall, rip_add_rel32_lt _ _ _ hbLoop hbDone]
    rw [htake, hfall]
  -- Loop induction
  have hloop : ∀ (r : Nat) (st : ByteEval.State), 1 ≤ r → r ≤ rem0 →
      st.rip = textBase + UInt64.ofNat k.offLoop → Inv r st.core →
      ∃ (fuel : Nat) (stD : ByteEval.State),
        ByteEval.run k.bytes textBase fuel st = .ok stD ∧
        stD.rip = textBase + UInt64.ofNat k.offDone ∧ Inv 0 stD.core := by
    have hbytesB : k.bytes =
        ⟨(rowsBytes (k.entry ++ [k.jzSkip]) ++ Encode.encodeRowsList k.body ++
          rowsBytes ([k.jnzBack] ++ k.done ++ [retRow])).toArray⟩ := by
      unfold bytes rows; simp only [rowsBytes_append, List.append_assoc]; rfl
    have hbytesJnz : k.bytes =
        ⟨(rowsBytes (k.entry ++ [k.jzSkip] ++ k.body) ++ Encode.encodeList k.jnzBack.1 k.jnzBack.2 ++
          rowsBytes (k.done ++ [retRow])).toArray⟩ := by
      simp only [bytes, rows, rowsBytes_append, rowsBytes_singleton, List.append_assoc]
    have hvB : ∀ p ∈ k.body, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
      fun p hp => rowsValid_mem hvalid p (by simp only [rows, List.mem_append, hp, true_or, or_true])
    have hlB : ∀ p ∈ k.body, ∀ s s',
        ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
        s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
      fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp hlinB p hp) hx
    have hvJnz : k.jnzBack.1 ∈ Op.rows ∧ k.jnzBack.1.argsOk k.jnzBack.2 = true :=
      rowsValid_mem hvalid k.jnzBack (by simp only [rows, List.mem_append, List.mem_singleton, true_or, or_true])
    intro r
    induction r with
    | zero => intro _ h; omega
    | succ r' ih =>
        intro st _ hrle hrip hinv
        obtain ⟨st1, hseq1, hzf1, hinv1⟩ := hbody r' st hrle hinv
        have hrun1B : ByteEval.run k.bytes textBase k.body.length st = .ok st1 := by
          rw [hbytesB]
          have hbd : (rowsBytes (k.entry ++ [k.jzSkip])).length + (Encode.encodeRowsList k.body).length < 2 ^ 64 := by
            rw [hpreLoop, encodeRowsList_eq_rowsBytes]; omega
          rw [byteRun_seq _ _ k.body hvB hlB textBase st (by rw [hpreLoop]; exact hrip) hbd]
          exact hseq1
        have hrip1 : st1.rip = textBase + UInt64.ofNat k.offJnz := by
          have hr := execScalarSeq_rip k.body (fun p hp => List.all_eq_true.mp hlinB p hp) st st1 hseq1
          rw [hr, hrip, rip_add_step _ _ _ (by omega)]; unfold offJnz; rfl
        have hstepJnz : ByteEval.step k.bytes textBase st1 =
            .ok { st1 with rip := if !(UInt64.ofNat r' == 0)
              then textBase + UInt64.ofNat k.offLoop
              else textBase + UInt64.ofNat k.offDone } := by
          rw [hbytesJnz, byteStep_at _ _ hvJnz.1 hvJnz.2 textBase st1
              (by rw [hpreJnz]; exact hrip1) (by rw [hpreJnz]; omega), hlenJnz]
          dsimp only [jnzBack]
          rw [exec_jcc_ne _ _ 6 st1 hzf1]
          have hfall : st1.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat k.offDone := by
            rw [hrip1, rip_add_step _ _ _ (by omega)]; unfold offDone; rfl
          have htake : st1.rip + UInt64.ofNat 6 + rel32Disp k.offDone k.offLoop =
              textBase + UInt64.ofNat k.offLoop := by
            rw [hfall, rip_add_rel32_lt _ _ _ hbDone hbLoop]
          rw [htake, hfall]
        have hrun1 : ByteEval.run k.bytes textBase (k.body.length + 1) st =
            .ok { st1 with rip := if !(UInt64.ofNat r' == 0)
              then textBase + UInt64.ofNat k.offLoop
              else textBase + UInt64.ofNat k.offDone } := by
          rw [byteRun_add, hrun1B]; simp [bind, Except.bind, ByteEval.run, hstepJnz]
        cases r' with
        | zero =>
            have hcond : (!(UInt64.ofNat 0 == 0)) = false := rfl
            rw [hcond] at hrun1; simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
            exact ⟨k.body.length + 1, _, hrun1, rfl, hinv1⟩
        | succ r'' =>
            have hne := u64_ofNat_ne_zero (show 0 < r'' + 1 by omega) (by omega)
            have hcond : (!(UInt64.ofNat (r'' + 1) == 0)) = true := by
              simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hne
            rw [hcond] at hrun1; simp only [↓reduceIte] at hrun1
            obtain ⟨fuel2, stD, hrun2, hripD, hinvD⟩ :=
              ih { st1 with rip := textBase + UInt64.ofNat k.offLoop } (by omega) (by omega) rfl hinv1
            exact ⟨k.body.length + 1 + fuel2, stD, by rw [byteRun_add, hrun1]; exact hrun2, hripD, hinvD⟩
  -- Phase 2: reach offDone with Inv 0
  have hreachD : ∃ (fuelD : Nat) (stD : ByteEval.State),
      ByteEval.run k.bytes textBase fuelD st0 = .ok stD ∧
      stD.rip = textBase + UInt64.ofNat k.offDone ∧ Inv 0 stD.core := by
    cases rem0 with
    | zero =>
        have hrun : ByteEval.run k.bytes textBase (k.entry.length + 1) st0 =
            .ok { stE with rip := textBase + UInt64.ofNat k.offDone } := by
          rw [byteRun_add, hrunE]
          change (do let next ← ByteEval.step k.bytes textBase stE; ByteEval.run k.bytes textBase 0 next) = _
          rw [hstepJz, show (UInt64.ofNat 0 == 0) = true from rfl]; rfl
        exact ⟨k.entry.length + 1, _, hrun, rfl, hinvE⟩
    | succ r0 =>
        have hbeq : (UInt64.ofNat (r0 + 1) == 0) = false :=
          beq_false_of_ne (u64_ofNat_ne_zero (show 0 < r0 + 1 by omega) hremLt)
        have hrun1 : ByteEval.run k.bytes textBase (k.entry.length + 1) st0 =
            .ok { stE with rip := textBase + UInt64.ofNat k.offLoop } := by
          rw [byteRun_add, hrunE]
          change (do let next ← ByteEval.step k.bytes textBase stE; ByteEval.run k.bytes textBase 0 next) = _
          rw [hstepJz, hbeq]; rfl
        obtain ⟨fuelL, stD, hrunL, hripD, hinvD⟩ :=
          hloop (r0 + 1) { stE with rip := textBase + UInt64.ofNat k.offLoop } (by omega) (by omega) rfl hinvE
        exact ⟨k.entry.length + 1 + fuelL, stD, by rw [byteRun_add, hrun1]; exact hrunL, hripD, hinvD⟩
  obtain ⟨fuelD, stD, hrunD, hripD, hinvD⟩ := hreachD
  -- Phase 3: done (stops at offRet)
  obtain ⟨stR, hseqD, hpost⟩ := hdone stD hinvD
  have hbytesDone : k.bytes =
      ⟨(rowsBytes (k.entry ++ [k.jzSkip] ++ k.body ++ [k.jnzBack]) ++
        Encode.encodeRowsList k.done ++ rowsBytes [retRow]).toArray⟩ := by
    unfold bytes rows; simp only [rowsBytes_append, List.append_assoc]; rfl
  have hrunDone : ByteEval.run k.bytes textBase k.done.length stD = .ok stR := by
    rw [hbytesDone]
    have hv : ∀ p ∈ k.done, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
      fun p hp => rowsValid_mem hvalid p (by simp only [rows, List.mem_append, hp, true_or, or_true])
    have hl : ∀ p ∈ k.done, ∀ s s',
        ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ s = .ok s' →
        s'.rip = s.rip + UInt64.ofNat (Encode.encodeList p.1 p.2).length :=
      fun p hp _ _ hx => isLinearOp_rip (List.all_eq_true.mp hlinD p hp) hx
    have hbd : (rowsBytes (k.entry ++ [k.jzSkip] ++ k.body ++ [k.jnzBack])).length +
        (Encode.encodeRowsList k.done).length < 2 ^ 64 := by
      rw [hpreDone, encodeRowsList_eq_rowsBytes]; omega
    rw [byteRun_seq _ _ k.done hv hl textBase stD (by rw [hpreDone]; exact hripD) hbd]
    exact hseqD
  have hripR : stR.rip = textBase + UInt64.ofNat k.offRet := by
    have hr := execScalarSeq_rip k.done (fun p hp => List.all_eq_true.mp hlinD p hp) stD stR hseqD
    rw [hr, hripD, rip_add_step _ _ _ (by omega)]; unfold offRet; rfl
  have hrunPre : ByteEval.run k.bytes textBase (fuelD + k.done.length) st0 = .ok stR := by
    rw [byteRun_add, hrunD]; exact hrunDone
  exact ⟨fuelD + k.done.length, stR, hrunPre, hripR, hpost⟩

/-- Append the final `ret` step to any `SingleLoopKernel` body execution. -/
theorem finish_ret (k : SingleLoopKernel)
    (hvalid : rowsValid k.rows = true)
    (hlenE : (rowsBytes k.entry).length < 2 ^ 28)
    (hlenB : (rowsBytes k.body).length  < 2 ^ 28)
    (hlenD : (rowsBytes k.done).length  < 2 ^ 28)
    {textBase retAddr : Word} {fuel : Nat} {st0 stR : ByteEval.State}
    (hrun : ByteEval.run k.bytes textBase fuel st0 = .ok stR)
    (hripR : stR.rip = textBase + UInt64.ofNat k.offRet)
    (hretR : stR.core.memory.read64? (stR.core.readReg .rsp) = .ok retAddr) :
    ∃ stF : ByteEval.State,
      Spec.specRun k.bytes textBase (fuel + 1) (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core = stR.core.setReg .rsp (stR.core.readReg .rsp + 8) := by
  have hlenJz : (Encode.encodeList k.jzSkip.1 k.jzSkip.2).length = 6 := jccRel32_len .eq _
  have hlenJnz : (Encode.encodeList k.jnzBack.1 k.jnzBack.2).length = 6 := jccRel32_len .ne _
  have hbRet : k.offRet < 2 ^ 31 := by unfold offRet offDone offJnz offLoop; omega
  have hpreRet : (rowsBytes (k.entry ++ [k.jzSkip] ++ k.body ++ [k.jnzBack] ++ k.done)).length = k.offRet := by
    simp only [rowsBytes_append, rowsBytes_singleton, List.length_append, hlenJz, hlenJnz]
    unfold offRet offDone offJnz offLoop; omega
  have hbytesRet : k.bytes =
      ⟨(rowsBytes (k.entry ++ [k.jzSkip] ++ k.body ++ [k.jnzBack] ++ k.done) ++
        Encode.encodeList retRow.1 retRow.2 ++ []).toArray⟩ := by
    simp only [bytes, rows, rowsBytes_append, rowsBytes_singleton, List.append_nil, List.append_assoc]
  have hvRet : retRow.1 ∈ Op.rows ∧ retRow.1.argsOk retRow.2 = true :=
    rowsValid_mem hvalid retRow (by simp only [rows, List.mem_append, List.mem_singleton, or_true])
  have hstepRet : ByteEval.step k.bytes textBase stR =
      .ok { stR with core := stR.core.setReg .rsp (stR.core.readReg .rsp + 8), rip := retAddr } := by
    rw [hbytesRet, byteStep_at _ [] hvRet.1 hvRet.2 textBase stR
        (by rw [hpreRet]; exact hripR) (by rw [hpreRet]; omega)]
    dsimp only [retRow]
    exact exec_ret retAddr _ stR hretR
  let stF : ByteEval.State := { stR with core := stR.core.setReg .rsp (stR.core.readReg .rsp + 8), rip := retAddr }
  have hrunAll : ByteEval.run k.bytes textBase (fuel + 1) st0 = .ok stF := by
    rw [byteRun_add, hrun]; simp [bind, Except.bind, ByteEval.run, hstepRet, stF]
  exact ⟨stF, specRun_of_byteRun hrunAll, rfl, rfl⟩

/-- Master refinement driver for any `SingleLoopKernel`: reduces full `X86.Spec.specRun` execution
to straight-line `execScalarSeq` proofs on `entry`, `body`, and `done`. -/
theorem run_spec (k : SingleLoopKernel)
    (hvalid : rowsValid k.rows = true)
    (hlinE : k.entry.all (fun p => isLinearOp p.1) = true)
    (hlinB : k.body.all  (fun p => isLinearOp p.1) = true)
    (hlinD : k.done.all  (fun p => isLinearOp p.1) = true)
    (hlenE : (rowsBytes k.entry).length < 2 ^ 28)
    (hlenB : (rowsBytes k.body).length  < 2 ^ 28)
    (hlenD : (rowsBytes k.done).length  < 2 ^ 28)
    (textBase retAddr : Word) (st0 : ByteEval.State) (rem0 : Nat)
    (hrip0 : st0.rip = textBase) (hremLt : rem0 < 2 ^ 64)
    (Inv : Nat → Core → Prop) (Post : Core → Prop)
    (hentry : ∃ stE, execScalarSeq k.entry st0 = .ok stE ∧
      stE.flags.zero = some (UInt64.ofNat rem0 == 0) ∧ Inv rem0 stE.core)
    (hbody : ∀ r (st : ByteEval.State), r + 1 ≤ rem0 → Inv (r + 1) st.core →
      ∃ st', execScalarSeq k.body st = .ok st' ∧
        st'.flags.zero = some (UInt64.ofNat r == 0) ∧ Inv r st'.core)
    (hdone : ∀ (stD : ByteEval.State), Inv 0 stD.core →
      ∃ stR, execScalarSeq k.done stD = .ok stR ∧
        stR.core.memory.read64? (stR.core.readReg .rsp) = .ok retAddr ∧ Post stR.core) :
    ∃ (fuel : Nat) (stF : ByteEval.State) (coreR : Core),
      Spec.specRun k.bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      Post coreR := by
  obtain ⟨fuelB, stR, hrunB, hripR, hretR, hpost⟩ :=
    k.run_body_spec hvalid hlinE hlinB hlinD hlenE hlenB hlenD textBase st0 rem0 hrip0 hremLt Inv
      (fun c => c.memory.read64? (c.readReg .rsp) = .ok retAddr ∧ Post c)
      hentry hbody (fun stD hinv => let ⟨stR, hs, hr, hp⟩ := hdone stD hinv; ⟨stR, hs, hr, hp⟩)
  obtain ⟨stF, hrunF, hripF, hcoreF⟩ := k.finish_ret hvalid hlenE hlenB hlenD hrunB hripR hretR
  exact ⟨fuelB + 1, stF, stR.core, hrunF, hripF, hcoreF, hpost⟩

end SingleLoopKernel

/-! ## 3. Public `NttFast` `U32 → Nat` Bridge Theorems -/

private theorem u32_add_toNat {a b : UInt32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

private theorem u32_sub_toNat {a b : UInt32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr h)]

theorem pointwiseMulQLoopU32_eq (q qInv : UInt64) (buf1 buf2 : Array UInt64) (i : UInt32) (rem : Nat)
    (h1 : i.toNat + rem ≤ buf1.size) (h2 : i.toNat + rem ≤ buf2.size)
    (h32 : i.toNat + rem < 2 ^ 32) :
    pointwiseMulQLoopU32 q qInv buf1 buf2 i rem h1 h2 h32 =
      pointwiseMulQLoop q qInv buf1 buf2 i.toNat rem h1 h2 := by
  induction rem generalizing buf1 i with
  | zero => rfl
  | succ rem' ih =>
      unfold pointwiseMulQLoopU32 pointwiseMulQLoop
      have hi1 : (i + 1).toNat = i.toNat + 1 := u32_add_toNat (by show i.toNat + 1 < 2 ^ 32; omega)
      rw [ih]; congr 1

theorem pointwiseSqrQLoopU32_eq (q qInv : UInt64) (buf : Array UInt64) (i : UInt32) (rem : Nat)
    (h : i.toNat + rem ≤ buf.size) (h32 : i.toNat + rem < 2 ^ 32) :
    pointwiseSqrQLoopU32 q qInv buf i rem h h32 =
      pointwiseSqrQLoop q qInv buf i.toNat rem h := by
  induction rem generalizing buf i with
  | zero => rfl
  | succ rem' ih =>
      unfold pointwiseSqrQLoopU32 pointwiseSqrQLoop
      have hi1 : (i + 1).toNat = i.toNat + 1 := u32_add_toNat (by show i.toNat + 1 < 2 ^ 32; omega)
      rw [ih]; congr 1

theorem difFwdLast2U32_eq (q q2 J Jq : UInt64) (buf : Array UInt64) (j : UInt32) (rem : Nat)
    (hb : j.toNat + 4 * rem ≤ buf.size) (h32 : j.toNat + 4 * rem < 2 ^ 32) :
    difFwdLast2U32 q q2 J Jq buf j rem hb h32 =
      difFwdLast2 q q2 J Jq buf j.toNat rem hb := by
  induction rem generalizing buf j with
  | zero => rfl
  | succ rem' ih =>
      unfold difFwdLast2U32 difFwdLast2
      have h1 : (j + 1).toNat = j.toNat + 1 := u32_add_toNat (by show j.toNat + 1 < 2 ^ 32; omega)
      have h2 : (j + 2).toNat = j.toNat + 2 := u32_add_toNat (by show j.toNat + 2 < 2 ^ 32; omega)
      have h3 : (j + 3).toNat = j.toNat + 3 := u32_add_toNat (by show j.toNat + 3 < 2 ^ 32; omega)
      have h4 : (j + 4).toNat = j.toNat + 4 := u32_add_toNat (by show j.toNat + 4 < 2 ^ 32; omega)
      rw [ih]; simp only [h1, h2, h3, h4]

theorem ditInvFirst2U32_eq (q q2 iJ iJq : UInt64) (buf : Array UInt64) (j : UInt32) (rem : Nat)
    (hb : j.toNat + 4 * rem ≤ buf.size) (h32 : j.toNat + 4 * rem < 2 ^ 32) :
    ditInvFirst2U32 q q2 iJ iJq buf j rem hb h32 =
      ditInvFirst2 q q2 iJ iJq buf j.toNat rem hb := by
  induction rem generalizing buf j with
  | zero => rfl
  | succ rem' ih =>
      unfold ditInvFirst2U32 ditInvFirst2
      have h1 : (j + 1).toNat = j.toNat + 1 := u32_add_toNat (by show j.toNat + 1 < 2 ^ 32; omega)
      have h2 : (j + 2).toNat = j.toNat + 2 := u32_add_toNat (by show j.toNat + 2 < 2 ^ 32; omega)
      have h3 : (j + 3).toNat = j.toNat + 3 := u32_add_toNat (by show j.toNat + 3 < 2 ^ 32; omega)
      have h4 : (j + 4).toNat = j.toNat + 4 := u32_add_toNat (by show j.toNat + 4 < 2 ^ 32; omega)
      rw [ih]; simp only [h1, h2, h3, h4]

theorem difFwdR4InnerU32_eq (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (m j0 idx step2 : UInt32) (rem : Nat)
    (hs2 : 2 ≤ step2.toNat)
    (hb : j0.toNat + 3 * m.toNat + rem ≤ buf.size)
    (hb32 : j0.toNat + 3 * m.toNat + rem < 2 ^ 32)
    (hp : 3 * (idx.toNat + rem * step2.toNat) ≤ pows.size)
    (hp32 : 3 * (idx.toNat + rem * step2.toNat) < 2 ^ 32) :
    difFwdR4InnerU32 q q2 J Jq buf pows m j0 idx step2 rem hs2 hb hb32 hp hp32 =
      difFwdR4Inner q q2 J Jq buf pows m.toNat j0.toNat idx.toNat step2.toNat rem hs2 hb hp := by
  induction rem generalizing buf j0 idx with
  | zero => rfl
  | succ rem' ih =>
      unfold difFwdR4InnerU32 difFwdR4Inner
      have hm1 : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
      have hj1 : (j0 + m).toNat = j0.toNat + m.toNat := u32_add_toNat (by omega)
      have hj2 : (j0 + m + m).toNat = j0.toNat + m.toNat + m.toNat := by
        rw [u32_add_toNat (by omega), hj1]
      have hj3 : (j0 + m + m + m).toNat = j0.toNat + m.toNat + m.toNat + m.toNat := by
        rw [u32_add_toNat (by omega), hj2]
      have hjN : (j0 + 1).toNat = j0.toNat + 1 := u32_add_toNat (by show j0.toNat + 1 < 2 ^ 32; omega)
      have hi1 : (idx + 1).toNat = idx.toNat + 1 := u32_add_toNat (by show idx.toNat + 1 < 2 ^ 32; omega)
      have hi2 : (idx + idx).toNat = idx.toNat + idx.toNat := u32_add_toNat (by omega)
      have hi21 : (idx + idx + 1).toNat = idx.toNat + idx.toNat + 1 := by
        rw [u32_add_toNat (by show (idx + idx).toNat + 1 < 2 ^ 32; omega), hi2]; rfl
      have hi3 : (idx + idx + idx).toNat = idx.toNat + idx.toNat + idx.toNat := by
        rw [u32_add_toNat (by omega), hi2]
      have hi31 : (idx + idx + idx + 1).toNat = idx.toNat + idx.toNat + idx.toNat + 1 := by
        rw [u32_add_toNat (by show (idx + idx + idx).toNat + 1 < 2 ^ 32; omega), hi3]; rfl
      have hiN : (idx + step2).toNat = idx.toNat + step2.toNat := u32_add_toNat (by omega)
      rw [ih]; simp only [hj1, hj2, hj3, hjN, hi1, hi2, hi21, hi3, hi31, hiN]

theorem ditInvR4InnerU32_eq (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN m j0 idx step2 : UInt32) (rem : Nat)
    (hb : j0.toNat + 3 * m.toNat + rem ≤ buf.size)
    (hb32 : j0.toNat + 3 * m.toNat + rem < 2 ^ 32)
    (hpHi : twoN.toNat ≤ pows.size)
    (hpLo : 3 * (idx.toNat + rem * step2.toNat) ≤ twoN.toNat)
    (hidxPos : 2 ≤ idx.toNat)
    (ht32 : twoN.toNat < 2 ^ 32) :
    ditInvR4InnerU32 q q2 iJ iJq buf pows twoN m j0 idx step2 rem hb hb32 hpHi hpLo hidxPos ht32 =
      ditInvR4Inner q q2 iJ iJq buf pows twoN.toNat m.toNat j0.toNat idx.toNat step2.toNat rem
        hb hpHi hpLo hidxPos := by
  induction rem generalizing buf j0 idx with
  | zero => rfl
  | succ rem' ih =>
      unfold ditInvR4InnerU32 ditInvR4Inner
      have hm1 : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
      have hj1 : (j0 + m).toNat = j0.toNat + m.toNat := u32_add_toNat (by omega)
      have hj2 : (j0 + m + m).toNat = j0.toNat + m.toNat + m.toNat := by
        rw [u32_add_toNat (by omega), hj1]
      have hj3 : (j0 + m + m + m).toNat = j0.toNat + m.toNat + m.toNat + m.toNat := by
        rw [u32_add_toNat (by omega), hj2]
      have hjN : (j0 + 1).toNat = j0.toNat + 1 := u32_add_toNat (by show j0.toNat + 1 < 2 ^ 32; omega)
      have hi2 : (idx + idx).toNat = idx.toNat + idx.toNat := u32_add_toNat (by omega)
      have hi3 : (idx + idx + idx).toNat = idx.toNat + idx.toNat + idx.toNat := by
        rw [u32_add_toNat (by omega), hi2]
      have hp1 : (twoN - idx).toNat = twoN.toNat - idx.toNat := u32_sub_toNat (by omega)
      have hp1s : (twoN - idx + 1).toNat = twoN.toNat - idx.toNat + 1 := by
        rw [u32_add_toNat (by show (twoN - idx).toNat + 1 < 2 ^ 32; omega), hp1]; rfl
      have hp2 : (twoN - (idx + idx)).toNat = twoN.toNat - (idx.toNat + idx.toNat) := by
        rw [u32_sub_toNat (by omega), hi2]
      have hp2s : (twoN - (idx + idx) + 1).toNat = twoN.toNat - (idx.toNat + idx.toNat) + 1 := by
        rw [u32_add_toNat (by show (twoN - (idx + idx)).toNat + 1 < 2 ^ 32; omega), hp2]; rfl
      have hp3 : (twoN - (idx + idx + idx)).toNat = twoN.toNat - (idx.toNat + idx.toNat + idx.toNat) := by
        rw [u32_sub_toNat (by omega), hi3]
      have hp3s : (twoN - (idx + idx + idx) + 1).toNat = twoN.toNat - (idx.toNat + idx.toNat + idx.toNat) + 1 := by
        rw [u32_add_toNat (by show (twoN - (idx + idx + idx)).toNat + 1 < 2 ^ 32; omega), hp3]; rfl
      have hiN : (idx + step2).toNat = idx.toNat + step2.toNat := u32_add_toNat (by omega)
      rw [ih]; simp only [hj1, hj2, hj3, hjN, hp1, hp1s, hp2, hp2s, hp3, hp3s, hiN]

/-! ## 4. Kernel 1: `ixmp_ntt_pointwise_mul_scalar` -/

/-- SysV ABI: `void ixmp_ntt_pointwise_mul_scalar(uint64_t* buf1, const uint64_t* buf2,
uint64_t rem, uint64_t q, uint64_t qInv)` — zero prologue, 11-insn branchless Montgomery loop. -/
def pwMulKernel : SingleLoopKernel :=
  { entry := [
      ({ mn := .mov,  w := .w64, form := .MR }, [.reg .r9, .reg .rdx]),
      ({ mn := .test, w := .w64, form := .MR }, [.reg .r9, .reg .r9])
    ]
    body := [
      ({ mn := .mov,  w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .rdi 0)]),
      (Op.mulxVRM .w64, [.reg .r11, .reg .r10, .mem (Asm.mBase .rsi 0)]),
      ({ mn := .imul, w := .w64, form := .RM }, [.reg .r11, .reg .r8]),
      ({ mn := .mov,  w := .w64, form := .MR }, [.reg .rdx, .reg .r11]),
      (Op.mulxVRM .w64, [.reg .r11, .reg .r11, .reg .rcx]),
      ({ mn := .add,  w := .w64, form := .MR }, [.reg .r10, .reg .rcx]),
      ({ mn := .sub,  w := .w64, form := .MR }, [.reg .r10, .reg .r11]),
      ({ mn := .mov,  w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0), .reg .r10]),
      ({ mn := .lea,  w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 8)]),
      ({ mn := .lea,  w := .w64, form := .RM }, [.reg .rsi, .mem (Asm.mBase .rsi 8)]),
      (Op.decM .w64, [.reg .r9])
    ]
    done := [] }

def ixmp_ntt_pointwise_mul_scalar_rows : List (Op × List Arg) := pwMulKernel.rows
def ixmp_ntt_pointwise_mul_scalar_bytes : ByteArray := pwMulKernel.bytes

private theorem pwMul_valid : rowsValid pwMulKernel.rows = true := by decide +kernel
private theorem pwMul_linE  : pwMulKernel.entry.all (fun p => isLinearOp p.1) = true := by decide
private theorem pwMul_linB  : pwMulKernel.body.all  (fun p => isLinearOp p.1) = true := by decide
private theorem pwMul_linD  : pwMulKernel.done.all  (fun p => isLinearOp p.1) = true := by decide
private theorem pwMul_lenE  : (rowsBytes pwMulKernel.entry).length < 2 ^ 28 := by decide +kernel
private theorem pwMul_lenB  : (rowsBytes pwMulKernel.body).length  < 2 ^ 28 := by decide +kernel
private theorem pwMul_lenD  : (rowsBytes pwMulKernel.done).length  < 2 ^ 28 := by decide +kernel

theorem exec_pwMul_body
    (b1Ptr b2Ptr q qInv : Word) (buf1 buf2 : Array UInt64) (i cnt : Nat)
    (hi1 : i < buf1.size) (hi2 : i < buf2.size) (hcnt : 1 ≤ cnt)
    (hdisj : DisjointRanges b1Ptr buf1.size b2Ptr buf2.size)
    (st : ByteEval.State)
    (hm1 : MemArray st.core.memory b1Ptr buf1) (hw1 : MemWritable st.core.memory b1Ptr buf1.size)
    (hm2 : MemArray st.core.memory b2Ptr buf2)
    (hrdi : st.core.readReg .rdi = b1Ptr + UInt64.ofNat (8 * i))
    (hrsi : st.core.readReg .rsi = b2Ptr + UInt64.ofNat (8 * i))
    (hrcx : st.core.readReg .rcx = q) (hr8 : st.core.readReg .r8 = qInv)
    (hr9  : st.core.readReg .r9  = UInt64.ofNat cnt) :
    ∃ (st' : ByteEval.State),
      execScalarSeq pwMulKernel.body st = .ok st' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      MemArray st'.core.memory b1Ptr (buf1.set i (mulMont q qInv (buf1[i]'hi1) (buf2[i]'hi2)) hi1) ∧
      MemWritable st'.core.memory b1Ptr buf1.size ∧
      MemArray st'.core.memory b2Ptr buf2 ∧
      st'.core.readReg .rdi = b1Ptr + UInt64.ofNat (8 * (i + 1)) ∧
      st'.core.readReg .rsi = b2Ptr + UInt64.ofNat (8 * (i + 1)) ∧
      st'.core.readReg .rcx = q ∧ st'.core.readReg .r8 = qInv ∧
      st'.core.readReg .r9  = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      CalleeSavedPreserved st.core st'.core ∧
      (∀ addr v, (b1Ptr.toNat + 8 * buf1.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ b1Ptr.toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hno1 := hm1.noWrap; have hno2 := hm2.noWrap
  let a := buf1[i]'hi1; let b := buf2[i]'hi2
  let lo := mulWideLo b a; let hi := mulWideHi b a
  let m := lo * qInv; let t := mulWideHi q m; let res := hi + q - t
  have hres : res = mulMont q qInv a b := by
    unfold mulMont; dsimp only [res, t, m, hi, lo]
    rw [mulWideLo_comm b a, mulWideHi_comm b a, mulWideHi_comm q]
  let mem1 := st.core.memory.write64 (b1Ptr + UInt64.ofNat (8 * i)) res
  let c1 := st.core.setReg .rdx a
  let c2 := (c1.setReg .r11 lo).setReg .r10 hi
  let c3 := (c2.setReg .r11 m).setReg .rdx m
  let c4 := ((c3.setReg .r11 t).setReg .r10 (hi + q)).setReg .r10 res
  let c5 := ((({ c4 with memory := mem1 } : Core)
      |>.setReg .rdi (b1Ptr + UInt64.ofNat (8 * (i + 1))))
      |>.setReg .rsi (b2Ptr + UInt64.ofNat (8 * (i + 1))))
      |>.setReg .r9 (UInt64.ofNat cnt - 1)
  have hseq : ∃ rip' cf', execScalarSeq pwMulKernel.body st =
      .ok { core := c5, rip := rip', flags := {
        carry := cf'
        zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero
        sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign
        overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    refine ⟨?_, ?_, ?_⟩; rotate_left; rotate_left
    unfold pwMulKernel; dsimp only
    step_seq exec_load64 .rdx _ a _ _ (by
      rw [mBase_eval, hrdi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArray hm1 hi1)
    step_seq exec_mulxRM .r11 .r10 _ b _ _ (by
      rw [mBase_eval, show c1.readReg .rsi = st.core.readReg .rsi by simp [c1, readReg_setReg],
          hrsi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArray hm2 hi2)
    rw [show c1.readReg .rdx = a by simp [c1, readReg_setReg]]
    step_seq exec_imulRR .r11 .r8 _ _
    rw [show c2.readReg .r11 = lo by simp [c2, readReg_setReg],
        show c2.readReg .r8 = qInv by simp [c2, c1, readReg_setReg, hr8]]
    step_seq exec_movRR .rdx .r11 _ _
    rw [show (c2.setReg .r11 m).readReg .r11 = m by simp [readReg_setReg]]
    step_seq exec_mulxRR .r11 .r11 .rcx _ _
    rw [show c3.readReg .rcx = q by simp [c3, c2, c1, readReg_setReg, hrcx],
        show c3.readReg .rdx = m by simp [c3, readReg_setReg], setReg_setReg_same]
    step_seq exec_addRR .r10 .rcx _ _
    rw [show (c3.setReg .r11 t).readReg .r10 = hi by simp [c3, c2, readReg_setReg],
        show (c3.setReg .r11 t).readReg .rcx = q by simp [c3, c2, c1, readReg_setReg, hrcx]]
    step_seq exec_subRR .r10 .r11 _ _
    rw [show ((c3.setReg .r11 t).setReg .r10 (hi + q)).readReg .r10 = hi + q by simp [readReg_setReg],
        show ((c3.setReg .r11 t).setReg .r10 (hi + q)).readReg .r11 = t by simp [readReg_setReg]]
    step_seq exec_store64 _ .r10 mem1 _ _ (by
      rw [mBase_eval, show c4.readReg .rdi = st.core.readReg .rdi by simp [c4, c3, c2, c1, readReg_setReg],
          hrdi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show c4.readReg .r10 = res by simp [c4, readReg_setReg]]
      exact write64?_of_writable hno1 hw1 hi1)
    step_seq exec_lea64 .rdi _ _ _
    rw [show (Asm.mBase .rdi 8).eval { c4 with memory := mem1 } = b1Ptr + UInt64.ofNat (8 * (i + 1)) by
      rw [mBase_eval, show ({ c4 with memory := mem1 } : Core).readReg .rdi = st.core.readReg .rdi by
            simp [c4, c3, c2, c1, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb b1Ptr i 1 (by omega)]]
    step_seq exec_lea64 .rsi _ _ _
    rw [show (Asm.mBase .rsi 8).eval (({ c4 with memory := mem1 } : Core).setReg .rdi (b1Ptr + UInt64.ofNat (8 * (i + 1)))) =
          b2Ptr + UInt64.ofNat (8 * (i + 1)) by
      rw [mBase_eval, show (({ c4 with memory := mem1 } : Core).setReg .rdi (b1Ptr + UInt64.ofNat (8 * (i + 1)))).readReg .rsi = st.core.readReg .rsi by
            simp [c4, c3, c2, c1, readReg_withMem, readReg_setReg], hrsi,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb b2Ptr i 1 (by omega)]]
    step_seq exec_dec64 .r9 _ _
    rw [show ((({ c4 with memory := mem1 } : Core).setReg .rdi (b1Ptr + UInt64.ofNat (8 * (i + 1)))).setReg .rsi (b2Ptr + UInt64.ofNat (8 * (i + 1)))).readReg .r9 = UInt64.ofNat cnt by
      simp [c4, c3, c2, c1, readReg_withMem, readReg_setReg, hr9]]
    exact execScalarSeq_nil _
  obtain ⟨rip', cf', hseq⟩ := hseq
  have hsub := u64_ofNat_sub1 hcnt
  refine ⟨_, hseq, by rw [aluFlags_sub_w64_zero, hsub],
    by rw [← hres]; exact memArray_write64 hm1 hi1 res, memWritable_write64 hw1 _ _,
    memArray_write64_disjoint hm2 hno1 hm1.aligned hdisj hi1 res,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c5, readReg_setReg]
  · simp [c5, readReg_setReg]
  · simp [c5, c4, c3, c2, c1, readReg_withMem, readReg_setReg, hrcx]
  · simp [c5, c4, c3, c2, c1, readReg_withMem, readReg_setReg, hr8]
  · simp [c5, readReg_setReg, hsub]
  · simp [c5, c4, c3, c2, c1, readReg_withMem, readReg_setReg]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [c5, c4, c3, c2, c1, readReg_withMem, readReg_setReg]
  · intro addr v hd hal hno hr
    exact read64?_write64_disjoint hno1 hm1.aligned hal hno hd hi1 hr

/-- Body execution theorem for `ixmp_ntt_pointwise_mul_scalar` stopping at `pwMulKernel.offRet` (no `hret`). -/
theorem ixmp_ntt_pointwise_mul_scalar_body
    (textBase b1Ptr b2Ptr q qInv : Word) (buf1 buf2 : Array UInt64) (i0 rem0 : Nat)
    (h1 : i0 + rem0 ≤ buf1.size) (h2 : i0 + rem0 ≤ buf2.size)
    (hdisj : DisjointRanges b1Ptr buf1.size b2Ptr buf2.size)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hm1 : MemArray st0.core.memory b1Ptr buf1) (hw1 : MemWritable st0.core.memory b1Ptr buf1.size)
    (hm2 : MemArray st0.core.memory b2Ptr buf2)
    (hrdi : st0.core.readReg .rdi = b1Ptr + UInt64.ofNat (8 * i0))
    (hrsi : st0.core.readReg .rsi = b2Ptr + UInt64.ofNat (8 * i0))
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat rem0)
    (hrcx : st0.core.readReg .rcx = q) (hr8 : st0.core.readReg .r8 = qInv)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : b1Ptr.toNat + 8 * buf1.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ b1Ptr.toNat) :
    ∃ (fuel : Nat) (stR : ByteEval.State),
      ByteEval.run ixmp_ntt_pointwise_mul_scalar_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat pwMulKernel.offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      MemArray stR.core.memory b1Ptr (pointwiseMulQLoop q qInv buf1 buf2 i0 rem0 h1 h2) ∧
      MemArray stR.core.memory b2Ptr buf2 ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stR.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
  have hremLt : rem0 < 2 ^ 64 := by have := hm1.noWrap; omega
  let Inv : Nat → Core → Prop := fun r core =>
    let i := i0 + (rem0 - r)
    ∃ (bufCur : Array UInt64) (h1' : i + r ≤ bufCur.size) (h2' : i + r ≤ buf2.size),
      bufCur.size = buf1.size ∧
      pointwiseMulQLoop q qInv bufCur buf2 i r h1' h2' =
        pointwiseMulQLoop q qInv buf1 buf2 i0 rem0 h1 h2 ∧
      MemArray core.memory b1Ptr bufCur ∧ MemWritable core.memory b1Ptr buf1.size ∧
      MemArray core.memory b2Ptr buf2 ∧
      core.readReg .rdi = b1Ptr + UInt64.ofNat (8 * i) ∧
      core.readReg .rsi = b2Ptr + UInt64.ofNat (8 * i) ∧
      core.readReg .rcx = q ∧ core.readReg .r8 = qInv ∧ core.readReg .r9 = UInt64.ofNat r ∧
      core.readReg .rsp = st0.core.readReg .rsp ∧ CalleeSavedPreserved st0.core core ∧
      (∀ retV, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retV →
               core.memory.read64? (st0.core.readReg .rsp) = .ok retV)
  let Post : Core → Prop := fun core =>
    core.readReg .rsp = st0.core.readReg .rsp ∧ CalleeSavedPreserved st0.core core ∧
    MemArray core.memory b1Ptr (pointwiseMulQLoop q qInv buf1 buf2 i0 rem0 h1 h2) ∧
    MemArray core.memory b2Ptr buf2 ∧
    (∀ retV, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retV →
             core.memory.read64? (st0.core.readReg .rsp) = .ok retV)
  exact pwMulKernel.run_body_spec pwMul_valid pwMul_linE pwMul_linB pwMul_linD pwMul_lenE pwMul_lenB pwMul_lenD
      textBase st0 rem0 hrip0 hremLt Inv Post
      (by
        refine ⟨{ core := st0.core.setReg .r9 (UInt64.ofNat rem0)
                  rip := st0.rip + UInt64.ofNat (Encode.encodeList { mn := .mov, w := .w64, form := .MR } [.reg .r9, .reg .rdx]).length +
                         UInt64.ofNat (Encode.encodeList { mn := .test, w := .w64, form := .MR } [.reg .r9, .reg .r9]).length
                  flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) (UInt64.ofNat rem0) },
                ?_, ?_, ?_⟩
        · unfold pwMulKernel; dsimp only
          step_seq exec_movRR .r9 .rdx _ _; rw [hrdx]
          step_seq exec_testRR .r9 .r9 _ _
          rw [show (st0.core.setReg .r9 (UInt64.ofNat rem0)).readReg .r9 = UInt64.ofNat rem0 by simp [readReg_setReg]]
          exact execScalarSeq_nil _
        · rw [aluFlags_and_w64_zero, UInt64.and_self]
        · refine ⟨buf1, by simpa using h1, by simpa using h2, rfl, by simp, hm1, hw1, hm2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ hr => hr⟩
          · simp [readReg_setReg, hrdi]
          · simp [readReg_setReg, hrsi]
          · simp [readReg_setReg, hrcx]
          · simp [readReg_setReg, hr8]
          · simp [readReg_setReg]
          · simp [readReg_setReg]
          · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [readReg_setReg])
      (by
        intro r st hrle hinv
        obtain ⟨bufCur, h1', h2', hszC, heq, hm1C, hw1C, hm2C, hrdiC, hrsiC, hrcxC, hr8C, hr9C, hrspC, hcsC, hretC⟩ := hinv
        let i := i0 + (rem0 - (r + 1))
        have hi1 : i < bufCur.size := by omega
        have hi2 : i < buf2.size := by omega
        obtain ⟨st', hseq', hzf', hm1', hw1', hm2', hrdi', hrsi', hrcx', hr8', hr9', hrsp', hcs', hoth'⟩ :=
          exec_pwMul_body b1Ptr b2Ptr q qInv bufCur buf2 i (r + 1) hi1 hi2 (by omega)
            (by rw [hszC]; exact hdisj) st hm1C (by rw [hszC]; exact hw1C) hm2C hrdiC hrsiC hrcxC hr8C hr9C
        have hiNext : i0 + (rem0 - r) = i + 1 := by omega
        have hstepEq : pointwiseMulQLoop q qInv
            (bufCur.set i (mulMont q qInv (bufCur[i]'hi1) (buf2[i]'hi2)) hi1) buf2
            (i0 + (rem0 - r)) r (by simp only [Array.size_set]; omega) (by omega) =
            pointwiseMulQLoop q qInv buf1 buf2 i0 rem0 h1 h2 := by
          rw [← heq]; dsimp only [pointwiseMulQLoop]; congr 1
        refine ⟨st', hseq', by simpa using hzf',
          _, by simp only [Array.size_set]; omega, by omega, by simp [hszC], hstepEq,
          hm1', by rw [← hszC]; exact hw1', hm2',
          by rw [hrdi', hiNext], by rw [hrsi', hiNext], hrcx', hr8', by simpa using hr9',
          hrsp'.trans hrspC, calleeSaved_trans hcsC hcs',
          fun retV hrv => hoth' _ retV (by rw [hszC]; exact hrspDisj) hrspAl hrspNo (hretC retV hrv)⟩)
      (by
        intro stD hinv
        obtain ⟨bufCur, _, _, _, heq, hm1C, _, hm2C, _, _, _, _, _, hrspC, hcsC, hretC⟩ := hinv
        change bufCur = _ at heq; rw [heq] at hm1C
        exact ⟨stD, execScalarSeq_nil stD, hrspC, hcsC, hm1C, hm2C, hretC⟩)

/-- **Theorem (`ixmp_ntt_pointwise_mul_scalar` refines `NttFast.pointwiseMulQLoop`)**:
Full machine-code refinement over `X86.Spec.specRun`, unconditionally bit-exact for all `UInt64`. -/
theorem ixmp_ntt_pointwise_mul_scalar_refines
    (textBase retAddr b1Ptr b2Ptr q qInv : Word) (buf1 buf2 : Array UInt64) (i0 rem0 : Nat)
    (h1 : i0 + rem0 ≤ buf1.size) (h2 : i0 + rem0 ≤ buf2.size)
    (hdisj : DisjointRanges b1Ptr buf1.size b2Ptr buf2.size)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hm1 : MemArray st0.core.memory b1Ptr buf1) (hw1 : MemWritable st0.core.memory b1Ptr buf1.size)
    (hm2 : MemArray st0.core.memory b2Ptr buf2)
    (hrdi : st0.core.readReg .rdi = b1Ptr + UInt64.ofNat (8 * i0))
    (hrsi : st0.core.readReg .rsi = b2Ptr + UInt64.ofNat (8 * i0))
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat rem0)
    (hrcx : st0.core.readReg .rcx = q) (hr8 : st0.core.readReg .r8 = qInv)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : b1Ptr.toNat + 8 * buf1.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ b1Ptr.toNat)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State),
      Spec.specRun ixmp_ntt_pointwise_mul_scalar_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      MemArray stF.core.memory b1Ptr (pointwiseMulQLoop q qInv buf1 buf2 i0 rem0 h1 h2) ∧
      MemArray stF.core.memory b2Ptr buf2 := by
  obtain ⟨fuelB, stR, hrunB, hripR, hrspR, hcsR, hm1R, hm2R, hretPres⟩ :=
    ixmp_ntt_pointwise_mul_scalar_body textBase b1Ptr b2Ptr q qInv buf1 buf2 i0 rem0 h1 h2 hdisj
      st0 hrip0 hm1 hw1 hm2 hrdi hrsi hrdx hrcx hr8 hrspAl hrspNo hrspDisj
  obtain ⟨stF, hrunF, hripF, hcoreF⟩ :=
    pwMulKernel.finish_ret pwMul_valid pwMul_lenE pwMul_lenB pwMul_lenD hrunB hripR
      (by rw [hrspR]; exact hretPres retAddr hret)
  refine ⟨fuelB + 1, stF, hrunF, hripF, ?_, ?_, ?_, ?_⟩
  · rw [hcoreF]; simp [readReg_setReg, hrspR]
  · rw [hcoreF]; exact calleeSaved_trans hcsR (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [readReg_setReg])
  · rw [hcoreF]; exact hm1R
  · rw [hcoreF]; exact hm2R

/-- Corollary refining `NttFast.pointwiseMulQLoopU32`. -/
theorem ixmp_ntt_pointwise_mul_scalar_refines_U32
    (textBase retAddr b1Ptr b2Ptr q qInv : Word) (buf1 buf2 : Array UInt64) (i0 : UInt32) (rem0 : Nat)
    (h1 : i0.toNat + rem0 ≤ buf1.size) (h2 : i0.toNat + rem0 ≤ buf2.size)
    (h32 : i0.toNat + rem0 < 2 ^ 32)
    (hdisj : DisjointRanges b1Ptr buf1.size b2Ptr buf2.size)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hm1 : MemArray st0.core.memory b1Ptr buf1) (hw1 : MemWritable st0.core.memory b1Ptr buf1.size)
    (hm2 : MemArray st0.core.memory b2Ptr buf2)
    (hrdi : st0.core.readReg .rdi = b1Ptr + UInt64.ofNat (8 * i0.toNat))
    (hrsi : st0.core.readReg .rsi = b2Ptr + UInt64.ofNat (8 * i0.toNat))
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat rem0)
    (hrcx : st0.core.readReg .rcx = q) (hr8 : st0.core.readReg .r8 = qInv)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : b1Ptr.toNat + 8 * buf1.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ b1Ptr.toNat)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State),
      Spec.specRun ixmp_ntt_pointwise_mul_scalar_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      MemArray stF.core.memory b1Ptr (pointwiseMulQLoopU32 q qInv buf1 buf2 i0 rem0 h1 h2 h32) ∧
      MemArray stF.core.memory b2Ptr buf2 := by
  rw [pointwiseMulQLoopU32_eq]
  exact ixmp_ntt_pointwise_mul_scalar_refines textBase retAddr b1Ptr b2Ptr q qInv buf1 buf2
    i0.toNat rem0 h1 h2 hdisj st0 hrip0 hm1 hw1 hm2 hrdi hrsi hrdx hrcx hr8 hrspAl hrspNo hrspDisj hret

/-! ## 5. Kernel 2: `ixmp_ntt_pointwise_sqr_scalar` -/

/-- SysV ABI: `void ixmp_ntt_pointwise_sqr_scalar(uint64_t* buf, uint64_t rem, uint64_t q, uint64_t qInv)`
— zero prologue, 10-insn branchless Montgomery squaring loop. -/
def pwSqrKernel : SingleLoopKernel :=
  { entry := [
      ({ mn := .mov,  w := .w64, form := .MR }, [.reg .r8, .reg .rdx]),
      ({ mn := .test, w := .w64, form := .MR }, [.reg .rsi, .reg .rsi])
    ]
    body := [
      ({ mn := .mov,  w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .rdi 0)]),
      (Op.mulxVRM .w64, [.reg .r11, .reg .r10, .reg .rdx]),
      ({ mn := .imul, w := .w64, form := .RM }, [.reg .r11, .reg .rcx]),
      ({ mn := .mov,  w := .w64, form := .MR }, [.reg .rdx, .reg .r11]),
      (Op.mulxVRM .w64, [.reg .r11, .reg .r11, .reg .r8]),
      ({ mn := .add,  w := .w64, form := .MR }, [.reg .r10, .reg .r8]),
      ({ mn := .sub,  w := .w64, form := .MR }, [.reg .r10, .reg .r11]),
      ({ mn := .mov,  w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0), .reg .r10]),
      ({ mn := .lea,  w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 8)]),
      (Op.decM .w64, [.reg .rsi])
    ]
    done := [] }

def ixmp_ntt_pointwise_sqr_scalar_rows : List (Op × List Arg) := pwSqrKernel.rows
def ixmp_ntt_pointwise_sqr_scalar_bytes : ByteArray := pwSqrKernel.bytes

private theorem pwSqr_valid : rowsValid pwSqrKernel.rows = true := by decide +kernel
private theorem pwSqr_linE  : pwSqrKernel.entry.all (fun p => isLinearOp p.1) = true := by decide
private theorem pwSqr_linB  : pwSqrKernel.body.all  (fun p => isLinearOp p.1) = true := by decide
private theorem pwSqr_linD  : pwSqrKernel.done.all  (fun p => isLinearOp p.1) = true := by decide
private theorem pwSqr_lenE  : (rowsBytes pwSqrKernel.entry).length < 2 ^ 28 := by decide +kernel
private theorem pwSqr_lenB  : (rowsBytes pwSqrKernel.body).length  < 2 ^ 28 := by decide +kernel
private theorem pwSqr_lenD  : (rowsBytes pwSqrKernel.done).length  < 2 ^ 28 := by decide +kernel

theorem exec_pwSqr_body
    (bPtr q qInv : Word) (buf : Array UInt64) (i cnt : Nat)
    (hi : i < buf.size) (hcnt : 1 ≤ cnt)
    (st : ByteEval.State)
    (hm : MemArray st.core.memory bPtr buf) (hw : MemWritable st.core.memory bPtr buf.size)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * i))
    (hrsi : st.core.readReg .rsi = UInt64.ofNat cnt)
    (hr8  : st.core.readReg .r8  = q) (hrcx : st.core.readReg .rcx = qInv) :
    ∃ (st' : ByteEval.State),
      execScalarSeq pwSqrKernel.body st = .ok st' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      MemArray st'.core.memory bPtr (buf.set i (mulMont q qInv (buf[i]'hi) (buf[i]'hi)) hi) ∧
      MemWritable st'.core.memory bPtr buf.size ∧
      st'.core.readReg .rdi = bPtr + UInt64.ofNat (8 * (i + 1)) ∧
      st'.core.readReg .rsi = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .r8  = q ∧ st'.core.readReg .rcx = qInv ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      CalleeSavedPreserved st.core st'.core ∧
      (∀ addr v, (bPtr.toNat + 8 * buf.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ bPtr.toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hno := hm.noWrap
  let x := buf[i]'hi
  let lo := mulWideLo x x; let hiW := mulWideHi x x
  let m := lo * qInv; let t := mulWideHi q m; let res := hiW + q - t
  have hres : res = mulMont q qInv x x := by
    unfold mulMont; dsimp only [res, t, m, hiW, lo]; rw [mulWideHi_comm q]
  let mem1 := st.core.memory.write64 (bPtr + UInt64.ofNat (8 * i)) res
  let c1 := st.core.setReg .rdx x
  let c2 := (c1.setReg .r11 lo).setReg .r10 hiW
  let c3 := (c2.setReg .r11 m).setReg .rdx m
  let c4 := ((c3.setReg .r11 t).setReg .r10 (hiW + q)).setReg .r10 res
  let c5 := (({ c4 with memory := mem1 } : Core)
      |>.setReg .rdi (bPtr + UInt64.ofNat (8 * (i + 1))))
      |>.setReg .rsi (UInt64.ofNat cnt - 1)
  have hseq : ∃ rip' cf', execScalarSeq pwSqrKernel.body st =
      .ok { core := c5, rip := rip', flags := {
        carry := cf'
        zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero
        sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign
        overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    refine ⟨?_, ?_, ?_⟩; rotate_left; rotate_left
    unfold pwSqrKernel; dsimp only
    step_seq exec_load64 .rdx _ x _ _ (by
      rw [mBase_eval, hrdi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArray hm hi)
    step_seq exec_mulxRR .r11 .r10 .rdx _ _
    rw [show c1.readReg .rdx = x by simp [c1, readReg_setReg]]
    step_seq exec_imulRR .r11 .rcx _ _
    rw [show c2.readReg .r11 = lo by simp [c2, readReg_setReg],
        show c2.readReg .rcx = qInv by simp [c2, c1, readReg_setReg, hrcx]]
    step_seq exec_movRR .rdx .r11 _ _
    rw [show (c2.setReg .r11 m).readReg .r11 = m by simp [readReg_setReg]]
    step_seq exec_mulxRR .r11 .r11 .r8 _ _
    rw [show c3.readReg .r8 = q by simp [c3, c2, c1, readReg_setReg, hr8],
        show c3.readReg .rdx = m by simp [c3, readReg_setReg], setReg_setReg_same]
    step_seq exec_addRR .r10 .r8 _ _
    rw [show (c3.setReg .r11 t).readReg .r10 = hiW by simp [c3, c2, readReg_setReg],
        show (c3.setReg .r11 t).readReg .r8 = q by simp [c3, c2, c1, readReg_setReg, hr8]]
    step_seq exec_subRR .r10 .r11 _ _
    rw [show ((c3.setReg .r11 t).setReg .r10 (hiW + q)).readReg .r10 = hiW + q by simp [readReg_setReg],
        show ((c3.setReg .r11 t).setReg .r10 (hiW + q)).readReg .r11 = t by simp [readReg_setReg]]
    step_seq exec_store64 _ .r10 mem1 _ _ (by
      rw [mBase_eval, show c4.readReg .rdi = st.core.readReg .rdi by simp [c4, c3, c2, c1, readReg_setReg],
          hrdi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show c4.readReg .r10 = res by simp [c4, readReg_setReg]]
      exact write64?_of_writable hno hw hi)
    step_seq exec_lea64 .rdi _ _ _
    rw [show (Asm.mBase .rdi 8).eval { c4 with memory := mem1 } = bPtr + UInt64.ofNat (8 * (i + 1)) by
      rw [mBase_eval, show ({ c4 with memory := mem1 } : Core).readReg .rdi = st.core.readReg .rdi by
            simp [c4, c3, c2, c1, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr i 1 (by omega)]]
    step_seq exec_dec64 .rsi _ _
    rw [show (({ c4 with memory := mem1 } : Core).setReg .rdi (bPtr + UInt64.ofNat (8 * (i + 1)))).readReg .rsi = UInt64.ofNat cnt by
      simp [c4, c3, c2, c1, readReg_withMem, readReg_setReg, hrsi]]
    exact execScalarSeq_nil _
  obtain ⟨rip', cf', hseq⟩ := hseq
  have hsub := u64_ofNat_sub1 hcnt
  refine ⟨_, hseq, by rw [aluFlags_sub_w64_zero, hsub],
    by rw [← hres]; exact memArray_write64 hm hi res, memWritable_write64 hw _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c5, readReg_setReg]
  · simp [c5, readReg_setReg, hsub]
  · simp [c5, c4, c3, c2, c1, readReg_withMem, readReg_setReg, hr8]
  · simp [c5, c4, c3, c2, c1, readReg_withMem, readReg_setReg, hrcx]
  · simp [c5, c4, c3, c2, c1, readReg_withMem, readReg_setReg]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [c5, c4, c3, c2, c1, readReg_withMem, readReg_setReg]
  · intro addr v hd hal hnoA hr
    exact read64?_write64_disjoint hno hm.aligned hal hnoA hd hi hr

/-- Body execution theorem for `ixmp_ntt_pointwise_sqr_scalar` stopping at `pwSqrKernel.offRet` (no `hret`). -/
theorem ixmp_ntt_pointwise_sqr_scalar_body
    (textBase bPtr q qInv : Word) (buf : Array UInt64) (i0 rem0 : Nat)
    (h : i0 + rem0 ≤ buf.size)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * i0))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = qInv)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : bPtr.toNat + 8 * buf.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ bPtr.toNat) :
    ∃ (fuel : Nat) (stR : ByteEval.State),
      ByteEval.run ixmp_ntt_pointwise_sqr_scalar_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat pwSqrKernel.offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      MemArray stR.core.memory bPtr (pointwiseSqrQLoop q qInv buf i0 rem0 h) ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stR.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
  have hremLt : rem0 < 2 ^ 64 := by have := hm.noWrap; omega
  let Inv : Nat → Core → Prop := fun r core =>
    let i := i0 + (rem0 - r)
    ∃ (bufCur : Array UInt64) (h' : i + r ≤ bufCur.size),
      bufCur.size = buf.size ∧
      pointwiseSqrQLoop q qInv bufCur i r h' = pointwiseSqrQLoop q qInv buf i0 rem0 h ∧
      MemArray core.memory bPtr bufCur ∧ MemWritable core.memory bPtr buf.size ∧
      core.readReg .rdi = bPtr + UInt64.ofNat (8 * i) ∧
      core.readReg .rsi = UInt64.ofNat r ∧ core.readReg .r8 = q ∧ core.readReg .rcx = qInv ∧
      core.readReg .rsp = st0.core.readReg .rsp ∧ CalleeSavedPreserved st0.core core ∧
      (∀ retV, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retV →
               core.memory.read64? (st0.core.readReg .rsp) = .ok retV)
  let Post : Core → Prop := fun core =>
    core.readReg .rsp = st0.core.readReg .rsp ∧ CalleeSavedPreserved st0.core core ∧
    MemArray core.memory bPtr (pointwiseSqrQLoop q qInv buf i0 rem0 h) ∧
    (∀ retV, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retV →
             core.memory.read64? (st0.core.readReg .rsp) = .ok retV)
  exact pwSqrKernel.run_body_spec pwSqr_valid pwSqr_linE pwSqr_linB pwSqr_linD pwSqr_lenE pwSqr_lenB pwSqr_lenD
      textBase st0 rem0 hrip0 hremLt Inv Post
      (by
        refine ⟨{ core := st0.core.setReg .r8 q
                  rip := st0.rip + UInt64.ofNat (Encode.encodeList { mn := .mov, w := .w64, form := .MR } [.reg .r8, .reg .rdx]).length +
                         UInt64.ofNat (Encode.encodeList { mn := .test, w := .w64, form := .MR } [.reg .rsi, .reg .rsi]).length
                  flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) (UInt64.ofNat rem0) },
                ?_, ?_, ?_⟩
        · unfold pwSqrKernel; dsimp only
          step_seq exec_movRR .r8 .rdx _ _; rw [hrdx]
          step_seq exec_testRR .rsi .rsi _ _
          rw [show (st0.core.setReg .r8 q).readReg .rsi = UInt64.ofNat rem0 by simp [readReg_setReg, hrsi]]
          exact execScalarSeq_nil _
        · rw [aluFlags_and_w64_zero, UInt64.and_self]
        · refine ⟨buf, by simpa using h, rfl, by simp, hm, hw, ?_, ?_, ?_, ?_, ?_, ?_, fun _ hr => hr⟩
          · simp [readReg_setReg, hrdi]
          · simp [readReg_setReg, hrsi]
          · simp [readReg_setReg]
          · simp [readReg_setReg, hrcx]
          · simp [readReg_setReg]
          · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [readReg_setReg])
      (by
        intro r st hrle hinv
        obtain ⟨bufCur, h', hszC, heq, hmC, hwC, hrdiC, hrsiC, hr8C, hrcxC, hrspC, hcsC, hretC⟩ := hinv
        let i := i0 + (rem0 - (r + 1))
        have hi : i < bufCur.size := by omega
        obtain ⟨st', hseq', hzf', hm', hw', hrdi', hrsi', hr8', hrcx', hrsp', hcs', hoth'⟩ :=
          exec_pwSqr_body bPtr q qInv bufCur i (r + 1) hi (by omega)
            st hmC (by rw [hszC]; exact hwC) hrdiC hrsiC hr8C hrcxC
        have hiNext : i0 + (rem0 - r) = i + 1 := by omega
        have hstepEq : pointwiseSqrQLoop q qInv
            (bufCur.set i (mulMont q qInv (bufCur[i]'hi) (bufCur[i]'hi)) hi)
            (i0 + (rem0 - r)) r (by simp only [Array.size_set]; omega) =
            pointwiseSqrQLoop q qInv buf i0 rem0 h := by
          rw [← heq]; dsimp only [pointwiseSqrQLoop]; congr 1
        refine ⟨st', hseq', by simpa using hzf',
          _, by simp only [Array.size_set]; omega, by simp [hszC], hstepEq,
          hm', by rw [← hszC]; exact hw', by rw [hrdi', hiNext], by simpa using hrsi',
          hr8', hrcx', hrsp'.trans hrspC, calleeSaved_trans hcsC hcs',
          fun retV hrv => hoth' _ retV (by rw [hszC]; exact hrspDisj) hrspAl hrspNo (hretC retV hrv)⟩)
      (by
        intro stD hinv
        obtain ⟨bufCur, _, _, heq, hmC, _, _, _, _, _, hrspC, hcsC, hretC⟩ := hinv
        change bufCur = _ at heq; rw [heq] at hmC
        exact ⟨stD, execScalarSeq_nil stD, hrspC, hcsC, hmC, hretC⟩)

/-- **Theorem (`ixmp_ntt_pointwise_sqr_scalar` refines `NttFast.pointwiseSqrQLoop`)**:
Full machine-code refinement over `X86.Spec.specRun`, unconditionally bit-exact for all `UInt64`. -/
theorem ixmp_ntt_pointwise_sqr_scalar_refines
    (textBase retAddr bPtr q qInv : Word) (buf : Array UInt64) (i0 rem0 : Nat)
    (h : i0 + rem0 ≤ buf.size)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * i0))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = qInv)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : bPtr.toNat + 8 * buf.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ bPtr.toNat)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State),
      Spec.specRun ixmp_ntt_pointwise_sqr_scalar_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      MemArray stF.core.memory bPtr (pointwiseSqrQLoop q qInv buf i0 rem0 h) := by
  obtain ⟨fuelB, stR, hrunB, hripR, hrspR, hcsR, hmR, hretPres⟩ :=
    ixmp_ntt_pointwise_sqr_scalar_body textBase bPtr q qInv buf i0 rem0 h
      st0 hrip0 hm hw hrdi hrsi hrdx hrcx hrspAl hrspNo hrspDisj
  obtain ⟨stF, hrunF, hripF, hcoreF⟩ :=
    pwSqrKernel.finish_ret pwSqr_valid pwSqr_lenE pwSqr_lenB pwSqr_lenD hrunB hripR
      (by rw [hrspR]; exact hretPres retAddr hret)
  refine ⟨fuelB + 1, stF, hrunF, hripF, ?_, ?_, ?_⟩
  · rw [hcoreF]; simp [readReg_setReg, hrspR]
  · rw [hcoreF]; exact calleeSaved_trans hcsR (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [readReg_setReg])
  · rw [hcoreF]; exact hmR

/-- Corollary refining `NttFast.pointwiseSqrQLoopU32`. -/
theorem ixmp_ntt_pointwise_sqr_scalar_refines_U32
    (textBase retAddr bPtr q qInv : Word) (buf : Array UInt64) (i0 : UInt32) (rem0 : Nat)
    (h : i0.toNat + rem0 ≤ buf.size) (h32 : i0.toNat + rem0 < 2 ^ 32)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * i0.toNat))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = qInv)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : bPtr.toNat + 8 * buf.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ bPtr.toNat)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State),
      Spec.specRun ixmp_ntt_pointwise_sqr_scalar_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      MemArray stF.core.memory bPtr (pointwiseSqrQLoopU32 q qInv buf i0 rem0 h h32) := by
  rw [pointwiseSqrQLoopU32_eq]
  exact ixmp_ntt_pointwise_sqr_scalar_refines textBase retAddr bPtr q qInv buf i0.toNat rem0
    h st0 hrip0 hm hw hrdi hrsi hrdx hrcx hrspAl hrspNo hrspDisj hret

/-! ## 6. Kernel 3: `ixmp_ntt_dif_last2_scalar` -/

def difL2_part1 : List (Op × List Arg) :=
  [({ mn := .mov, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rdi 0)]),
   ({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .rdi 16)])] ++
  butterfly2_ops .rax .r10 .rcx .r11 ++
  [({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .rdi 8)]),
   ({ mn := .mov, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .rdi 24)]),
   ({ mn := .mov, w := .w64, form := .MR }, [.reg .rbp, .reg .r10]),
   ({ mn := .add, w := .w64, form := .MR }, [.reg .rbp, .reg .rcx]),
   ({ mn := .sub, w := .w64, form := .MR }, [.reg .rbp, .reg .rdx])] ++
  add2Q_ops .r10 .rdx .rcx .rdx ++
  [({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .rbp])] ++
  mulShoup_reg_ops .r8 .r9 .rbx .rbp

def difL2_part2 : List (Op × List Arg) :=
  butterfly2_ops .r11 .r10 .rcx .rbp ++
  [({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0),  .reg .rbp]),
   ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 8),  .reg .r11])] ++
  butterfly2_ops .rax .rdx .rcx .rbp ++
  [({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 16), .reg .rbp]),
   ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 24), .reg .rax]),
   ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 32)]),
   (Op.decM .w64, [.reg .rsi])]

/-- SysV ABI: `void ixmp_ntt_dif_last2_scalar(uint64_t* buf, uint64_t rem, uint64_t q,
uint64_t q2, uint64_t J, uint64_t Jq)` — zero-spill fused 2-stage DIF butterfly. -/
def difL2Kernel : SingleLoopKernel :=
  { entry := push6_ops ++ [
      ({ mn := .mov,  w := .w64, form := .MR }, [.reg .rbx, .reg .rdx]),
      ({ mn := .test, w := .w64, form := .MR }, [.reg .rsi, .reg .rsi])
    ]
    body := difL2_part1 ++ difL2_part2
    done := pop6_ops }

def ixmp_ntt_dif_last2_scalar_rows : List (Op × List Arg) := difL2Kernel.rows
def ixmp_ntt_dif_last2_scalar_bytes : ByteArray := difL2Kernel.bytes

private theorem difL2_valid : rowsValid difL2Kernel.rows = true := by decide +kernel
private theorem difL2_linE  : difL2Kernel.entry.all (fun p => isLinearOp p.1) = true := by decide
private theorem difL2_linB  : difL2Kernel.body.all  (fun p => isLinearOp p.1) = true := by decide
private theorem difL2_linD  : difL2Kernel.done.all  (fun p => isLinearOp p.1) = true := by decide
private theorem difL2_lenE  : (rowsBytes difL2Kernel.entry).length < 2 ^ 28 := by decide +kernel
private theorem difL2_lenB  : (rowsBytes difL2Kernel.body).length  < 2 ^ 28 := by decide +kernel
private theorem difL2_lenD  : (rowsBytes difL2Kernel.done).length  < 2 ^ 28 := by decide +kernel

private theorem exec_difL2_part1
    (bPtr q q2 J Jq : Word) (buf : Array UInt64) (j : Nat) (hj : j + 4 ≤ buf.size)
    (st : ByteEval.State) (hm : MemArray st.core.memory bPtr buf)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j))
    (hrbx : st.core.readReg .rbx = q) (hrcx : st.core.readReg .rcx = q2)
    (hr8  : st.core.readReg .r8  = J) (hr9  : st.core.readReg .r9  = Jq) :
    let x0 := buf[j]'(by omega); let x1 := buf[j + 1]'(by omega)
    let x2 := buf[j + 2]'(by omega); let x3 := buf[j + 3]'(by omega)
    ∃ st1, execScalarSeq difL2_part1 st = .ok st1 ∧
      st1.core.memory = st.core.memory ∧
      st1.core.readReg .r11 = add2Q q2 x0 x2 ∧
      st1.core.readReg .rax = sub2Q q2 x0 x2 ∧
      st1.core.readReg .r10 = add2Q q2 x1 x3 ∧
      st1.core.readReg .rdx = mulShoup q J Jq (x1 + q2 - x3) ∧
      st1.core.readReg .rdi = st.core.readReg .rdi ∧
      st1.core.readReg .rsi = st.core.readReg .rsi ∧
      st1.core.readReg .rbx = q ∧ st1.core.readReg .rcx = q2 ∧
      st1.core.readReg .r8  = J ∧ st1.core.readReg .r9  = Jq ∧
      st1.core.readReg .rsp = st.core.readReg .rsp := by
  have hno := hm.noWrap
  let x0 := buf[j]'(by omega); let x1 := buf[j + 1]'(by omega)
  let x2 := buf[j + 2]'(by omega); let x3 := buf[j + 3]'(by omega)
  let a0 := add2Q q2 x0 x2; let d0 := sub2Q q2 x0 x2
  let a1 := add2Q q2 x1 x3; let d1 := mulShoup q J Jq (x1 + q2 - x3)
  let c0 := (st.core.setReg .rax x0).setReg .r10 x2
  have hs0 : ∃ rip0, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rdi 0)]),
      ({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .rdi 16)])] st =
      .ok { st with core := c0, rip := rip0 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_load64 .rax _ x0 _ _ (by
      rw [mBase_eval, hrdi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArray hm (by omega))
    step_seq exec_load64 .r10 _ x2 _ _ (by
      rw [mBase_eval, show (st.core.setReg .rax x0).readReg .rdi = st.core.readReg .rdi by simp [readReg_setReg],
          hrdi, show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb bPtr j 2 (by omega)]
      exact read64?_of_memArray hm (by omega))
    exact execScalarSeq_nil _
  obtain ⟨rip0, hs0⟩ := hs0
  obtain ⟨rip1, fl1, bv1, hs1⟩ := exec_butterfly2_ops .rax .r10 .rcx .r11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { st with core := c0, rip := rip0 }
  rw [show c0.readReg .rcx = q2 by simp [c0, readReg_setReg, hrcx],
      show c0.readReg .rax = x0 by simp [c0, readReg_setReg],
      show c0.readReg .r10 = x2 by simp [c0, readReg_setReg]] at hs1
  let c1 := ((c0.setReg .r10 bv1).setReg .r11 a0).setReg .rax d0
  let c2 := ((((c1.setReg .r10 x1).setReg .rdx x3).setReg .rbp x1).setReg .rbp (x1 + q2)).setReg .rbp (x1 + q2 - x3)
  have hs2 : ∃ rip2 fl2, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .rdi 8)]),
      ({ mn := .mov, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .rdi 24)]),
      ({ mn := .mov, w := .w64, form := .MR }, [.reg .rbp, .reg .r10]),
      ({ mn := .add, w := .w64, form := .MR }, [.reg .rbp, .reg .rcx]),
      ({ mn := .sub, w := .w64, form := .MR }, [.reg .rbp, .reg .rdx])]
      { core := c1, rip := rip1, flags := fl1 } =
      .ok { core := c2, rip := rip2, flags := fl2 } := by
    refine ⟨?_, ?_, ?_⟩; rotate_left; rotate_left
    step_seq exec_load64 .r10 _ x1 _ _ (by
      rw [mBase_eval, show c1.readReg .rdi = st.core.readReg .rdi by simp [c1, c0, readReg_setReg],
          hrdi, show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr j 1 (by omega)]
      exact read64?_of_memArray hm (by omega))
    step_seq exec_load64 .rdx _ x3 _ _ (by
      rw [mBase_eval, show (c1.setReg .r10 x1).readReg .rdi = st.core.readReg .rdi by simp [c1, c0, readReg_setReg],
          hrdi, show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb bPtr j 3 (by omega)]
      exact read64?_of_memArray hm (by omega))
    step_seq exec_movRR .rbp .r10 _ _
    rw [show ((c1.setReg .r10 x1).setReg .rdx x3).readReg .r10 = x1 by simp [readReg_setReg]]
    step_seq exec_addRR .rbp .rcx _ _
    rw [show (((c1.setReg .r10 x1).setReg .rdx x3).setReg .rbp x1).readReg .rbp = x1 by simp [readReg_setReg],
        show (((c1.setReg .r10 x1).setReg .rdx x3).setReg .rbp x1).readReg .rcx = q2 by simp [c1, c0, readReg_setReg, hrcx]]
    step_seq exec_subRR .rbp .rdx _ _
    rw [show ((((c1.setReg .r10 x1).setReg .rdx x3).setReg .rbp x1).setReg .rbp (x1 + q2)).readReg .rbp = x1 + q2 by simp [readReg_setReg],
        show ((((c1.setReg .r10 x1).setReg .rdx x3).setReg .rbp x1).setReg .rbp (x1 + q2)).readReg .rdx = x3 by simp [readReg_setReg]]
    exact execScalarSeq_nil _
  obtain ⟨rip2, fl2, hs2⟩ := hs2
  obtain ⟨rip3, fl3, hs3⟩ := exec_add2Q_ops .r10 .rdx .rcx .rdx (by decide) (by decide) (by decide)
    { core := c2, rip := rip2, flags := fl2 }
  rw [show c2.readReg .rcx = q2 by simp [c2, c1, c0, readReg_setReg, hrcx],
      show c2.readReg .r10 = x1 by simp [c2, readReg_setReg],
      show c2.readReg .rdx = x3 by simp [c2, readReg_setReg]] at hs3
  let c3 := (c2.setReg .rdx (x1 + x3 - q2)).setReg .r10 a1
  have hs4a : ∃ rip4a, execScalarSeq [({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .rbp])]
      { core := c3, rip := rip3, flags := fl3 } =
      .ok { core := c3.setReg .rdx (x1 + q2 - x3), rip := rip4a, flags := fl3 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_movRR .rdx .rbp _ _
    rw [show c3.readReg .rbp = x1 + q2 - x3 by simp [c3, c2, readReg_setReg]]
    exact execScalarSeq_nil _
  obtain ⟨rip4a, hs4a⟩ := hs4a
  obtain ⟨rip4, fl4, tv4, hs4b⟩ := exec_mulShoup_reg_ops .r8 .r9 .rbx .rbp
    (by decide) (by decide) (by decide) { core := c3.setReg .rdx (x1 + q2 - x3), rip := rip4a, flags := fl3 }
  rw [show (c3.setReg .rdx (x1 + q2 - x3)).readReg .rbx = q by simp [c3, c2, c1, c0, readReg_setReg, hrbx],
      show (c3.setReg .rdx (x1 + q2 - x3)).readReg .r8 = J by simp [c3, c2, c1, c0, readReg_setReg, hr8],
      show (c3.setReg .rdx (x1 + q2 - x3)).readReg .r9 = Jq by simp [c3, c2, c1, c0, readReg_setReg, hr9],
      show (c3.setReg .rdx (x1 + q2 - x3)).readReg .rdx = x1 + q2 - x3 by simp [readReg_setReg]] at hs4b
  let c4 := ((c3.setReg .rdx (x1 + q2 - x3)).setReg .rbp tv4).setReg .rdx d1
  have hpart1 : execScalarSeq difL2_part1 st = .ok { core := c4, rip := rip4, flags := fl4 } := by
    unfold difL2_part1
    exact execScalarSeq_append _ _ (execScalarSeq_append _ _ (execScalarSeq_append _ _
      (execScalarSeq_append _ _ (execScalarSeq_append _ _ hs0 hs1) hs2) hs3) hs4a) hs4b
  refine ⟨_, hpart1, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c4, c3, c2, c1, readReg_setReg, a0, x0, x2]
  · simp [c4, c3, c2, c1, readReg_setReg, d0, x0, x2]
  · simp [c4, c3, readReg_setReg, a1, x1, x3]
  · simp [c4, readReg_setReg, d1, x1, x3]
  · simp [c4, c3, c2, c1, c0, readReg_setReg]
  · simp [c4, c3, c2, c1, c0, readReg_setReg]
  · simp [c4, c3, c2, c1, c0, readReg_setReg, hrbx]
  · simp [c4, c3, c2, c1, c0, readReg_setReg, hrcx]
  · simp [c4, c3, c2, c1, c0, readReg_setReg, hr8]
  · simp [c4, c3, c2, c1, c0, readReg_setReg, hr9]
  · simp [c4, c3, c2, c1, c0, readReg_setReg]

private theorem exec_difL2_part2
    (bPtr q q2 J Jq a0 d0 a1 d1 : Word) (buf : Array UInt64) (j cnt : Nat)
    (hj : j + 4 ≤ buf.size) (hcnt : 1 ≤ cnt)
    (st : ByteEval.State)
    (hm : MemArray st.core.memory bPtr buf) (hw : MemWritable st.core.memory bPtr buf.size)
    (hr11 : st.core.readReg .r11 = a0) (hrax : st.core.readReg .rax = d0)
    (hr10 : st.core.readReg .r10 = a1) (hrdx : st.core.readReg .rdx = d1)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j))
    (hrsi : st.core.readReg .rsi = UInt64.ofNat cnt)
    (hrbx : st.core.readReg .rbx = q) (hrcx : st.core.readReg .rcx = q2)
    (hr8  : st.core.readReg .r8  = J) (hr9  : st.core.readReg .r9  = Jq) :
    let b4 := ((((buf.set j (add2Q q2 a0 a1) (by omega))
        |>.set (j + 1) (sub2Q q2 a0 a1) (by rw [Array.size_set]; omega))
        |>.set (j + 2) (add2Q q2 d0 d1) (by rw [Array.size_set, Array.size_set]; omega))
        |>.set (j + 3) (sub2Q q2 d0 d1) (by rw [Array.size_set, Array.size_set, Array.size_set]; omega))
    ∃ (st' : ByteEval.State),
      execScalarSeq difL2_part2 st = .ok st' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      MemArray st'.core.memory bPtr b4 ∧
      MemWritable st'.core.memory bPtr buf.size ∧
      st'.core.readReg .rdi = bPtr + UInt64.ofNat (8 * (j + 4)) ∧
      st'.core.readReg .rsi = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .rbx = q ∧ st'.core.readReg .rcx = q2 ∧
      st'.core.readReg .r8  = J ∧ st'.core.readReg .r9  = Jq ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      (∀ base arr, DisjointRanges bPtr buf.size base arr.size →
        MemArray st.core.memory base arr → MemArray st'.core.memory base arr) ∧
      (∀ addr v, (bPtr.toNat + 8 * buf.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ bPtr.toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hno := hm.noWrap
  let y0 := add2Q q2 a0 a1; let y1 := sub2Q q2 a0 a1
  let y2 := add2Q q2 d0 d1; let y3 := sub2Q q2 d0 d1
  obtain ⟨rip5, fl5, bv5, hs5⟩ := exec_butterfly2_ops .r11 .r10 .rcx .rbp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st
  rw [hrcx, hr11, hr10] at hs5
  let c5 := ((st.core.setReg .r10 bv5).setReg .rbp y0).setReg .r11 y1
  let m1 := st.core.memory.write64 (bPtr + UInt64.ofNat (8 * j)) y0
  let m2 := m1.write64 (bPtr + UInt64.ofNat (8 * (j + 1))) y1
  have hw1 := memWritable_write64 hw (bPtr + UInt64.ofNat (8 * j)) y0
  have hw2 := memWritable_write64 hw1 (bPtr + UInt64.ofNat (8 * (j + 1))) y1
  have hs6 : ∃ rip6, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0), .reg .rbp]),
      ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 8), .reg .r11])]
      { core := c5, rip := rip5, flags := fl5 } =
      .ok { core := { c5 with memory := m2 }, rip := rip6, flags := fl5 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_store64 _ .rbp m1 _ _ (by
      rw [mBase_eval, show c5.readReg .rdi = st.core.readReg .rdi by simp [c5, readReg_setReg],
          hrdi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show c5.readReg .rbp = y0 by simp [c5, readReg_setReg]]
      exact write64?_of_writable hno hw (by omega))
    step_seq exec_store64 _ .r11 m2 _ _ (by
      rw [mBase_eval, show ({ c5 with memory := m1 } : Core).readReg .rdi = st.core.readReg .rdi by
            simp [c5, readReg_withMem, readReg_setReg],
          hrdi, show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr j 1 (by omega),
          show ({ c5 with memory := m1 } : Core).readReg .r11 = y1 by simp [c5, readReg_withMem, readReg_setReg]]
      exact write64?_of_writable hno hw1 (by omega))
    exact execScalarSeq_nil _
  obtain ⟨rip6, hs6⟩ := hs6
  let c6 : Core := { c5 with memory := m2 }
  obtain ⟨rip7, fl7, bv7, hs7⟩ := exec_butterfly2_ops .rax .rdx .rcx .rbp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { core := c6, rip := rip6, flags := fl5 }
  rw [show c6.readReg .rcx = q2 by simp [c6, c5, readReg_withMem, readReg_setReg, hrcx],
      show c6.readReg .rax = d0 by simp [c6, c5, readReg_withMem, readReg_setReg, hrax],
      show c6.readReg .rdx = d1 by simp [c6, c5, readReg_withMem, readReg_setReg, hrdx]] at hs7
  let c7 := ((c6.setReg .rdx bv7).setReg .rbp y2).setReg .rax y3
  let m3 := m2.write64 (bPtr + UInt64.ofNat (8 * (j + 2))) y2
  let m4 := m3.write64 (bPtr + UInt64.ofNat (8 * (j + 3))) y3
  have hw3 := memWritable_write64 hw2 (bPtr + UInt64.ofNat (8 * (j + 2))) y2
  have hw4 := memWritable_write64 hw3 (bPtr + UInt64.ofNat (8 * (j + 3))) y3
  let c8 := (({ c7 with memory := m4 } : Core)
      |>.setReg .rdi (bPtr + UInt64.ofNat (8 * (j + 4))))
      |>.setReg .rsi (UInt64.ofNat cnt - 1)
  have hs8 : ∃ rip8 cf8, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 16), .reg .rbp]),
      ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 24), .reg .rax]),
      ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 32)]),
      (Op.decM .w64, [.reg .rsi])] { core := c7, rip := rip7, flags := fl7 } =
      .ok { core := c8, rip := rip8,
            flags := { carry := cf8,
                       zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero,
                       sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign,
                       overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    refine ⟨?_, ?_, ?_⟩; rotate_left; rotate_left
    step_seq exec_store64 _ .rbp m3 _ _ (by
      rw [mBase_eval, show c7.readReg .rdi = st.core.readReg .rdi by simp [c7, c6, c5, readReg_withMem, readReg_setReg],
          hrdi, show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb bPtr j 2 (by omega),
          show c7.readReg .rbp = y2 by simp [c7, readReg_setReg]]
      exact write64?_of_writable hno hw2 (by omega))
    step_seq exec_store64 _ .rax m4 _ _ (by
      rw [mBase_eval, show ({ c7 with memory := m3 } : Core).readReg .rdi = st.core.readReg .rdi by
            simp [c7, c6, c5, readReg_withMem, readReg_setReg],
          hrdi, show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb bPtr j 3 (by omega),
          show ({ c7 with memory := m3 } : Core).readReg .rax = y3 by simp [c7, readReg_withMem, readReg_setReg]]
      exact write64?_of_writable hno hw3 (by omega))
    step_seq exec_lea64 .rdi _ _ _
    rw [show (Asm.mBase .rdi 32).eval { c7 with memory := m4 } = bPtr + UInt64.ofNat (8 * (j + 4)) by
      rw [mBase_eval, show ({ c7 with memory := m4 } : Core).readReg .rdi = st.core.readReg .rdi by
            simp [c7, c6, c5, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (32 : Int32).toUInt32 = UInt64.ofNat (8 * 4) from rfl, addr_add_limb bPtr j 4 (by omega)]]
    step_seq exec_dec64 .rsi _ _
    rw [show (({ c7 with memory := m4 } : Core).setReg .rdi (bPtr + UInt64.ofNat (8 * (j + 4)))).readReg .rsi = UInt64.ofNat cnt by
      simp [c7, c6, c5, readReg_withMem, readReg_setReg, hrsi]]
    exact execScalarSeq_nil _
  obtain ⟨rip8, cf8, hs8⟩ := hs8
  have hpart2 : execScalarSeq difL2_part2 st =
      .ok { core := c8, rip := rip8,
            flags := { carry := cf8,
                       zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero,
                       sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign,
                       overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    unfold difL2_part2
    exact execScalarSeq_append _ _ (execScalarSeq_append _ _ (execScalarSeq_append _ _ hs5 hs6) hs7) hs8
  have hm4 : MemArray m4 bPtr ((((buf.set j y0 (by omega))
      |>.set (j + 1) y1 (by rw [Array.size_set]; omega))
      |>.set (j + 2) y2 (by rw [Array.size_set, Array.size_set]; omega))
      |>.set (j + 3) y3 (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)) :=
    memArray_write64 (memArray_write64 (memArray_write64 (memArray_write64 hm (by omega) y0)
      (by rw [Array.size_set]; omega) y1) (by rw [Array.size_set, Array.size_set]; omega) y2)
      (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) y3
  have hsub := u64_ofNat_sub1 hcnt
  refine ⟨_, hpart2, by rw [aluFlags_sub_w64_zero, hsub], hm4, hw4,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c8, readReg_setReg]
  · simp [c8, readReg_setReg, hsub]
  · simp [c8, c7, c6, c5, readReg_withMem, readReg_setReg, hrbx]
  · simp [c8, c7, c6, c5, readReg_withMem, readReg_setReg, hrcx]
  · simp [c8, c7, c6, c5, readReg_withMem, readReg_setReg, hr8]
  · simp [c8, c7, c6, c5, readReg_withMem, readReg_setReg, hr9]
  · simp [c8, c7, c6, c5, readReg_withMem, readReg_setReg]
  · intro base arr hdisjA hmA
    exact memArray_write64_disjoint (memArray_write64_disjoint (memArray_write64_disjoint
      (memArray_write64_disjoint hmA hno hm.aligned hdisjA (by omega) y0)
      hno hm.aligned hdisjA (by omega) y1) hno hm.aligned hdisjA (by omega) y2)
      hno hm.aligned hdisjA (by omega) y3
  · intro addr v hd hal hnoA hr
    exact read64?_write64_disjoint hno hm.aligned hal hnoA hd (by omega)
      (read64?_write64_disjoint hno hm.aligned hal hnoA hd (by omega)
        (read64?_write64_disjoint hno hm.aligned hal hnoA hd (by omega)
          (read64?_write64_disjoint hno hm.aligned hal hnoA hd (by omega) hr)))

theorem exec_difL2_body
    (bPtr q q2 J Jq : Word) (buf : Array UInt64) (j cnt : Nat)
    (hj : j + 4 ≤ buf.size) (hcnt : 1 ≤ cnt)
    (st : ByteEval.State)
    (hm : MemArray st.core.memory bPtr buf) (hw : MemWritable st.core.memory bPtr buf.size)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j))
    (hrsi : st.core.readReg .rsi = UInt64.ofNat cnt)
    (hrbx : st.core.readReg .rbx = q) (hrcx : st.core.readReg .rcx = q2)
    (hr8  : st.core.readReg .r8  = J) (hr9  : st.core.readReg .r9  = Jq) :
    let x0 := buf[j]'(by omega); let x1 := buf[j + 1]'(by omega)
    let x2 := buf[j + 2]'(by omega); let x3 := buf[j + 3]'(by omega)
    let a0 := add2Q q2 x0 x2; let d0 := sub2Q q2 x0 x2
    let a1 := add2Q q2 x1 x3; let d1 := mulShoup q J Jq (x1 + q2 - x3)
    let b4 := ((((buf.set j (add2Q q2 a0 a1) (by omega))
        |>.set (j + 1) (sub2Q q2 a0 a1) (by rw [Array.size_set]; omega))
        |>.set (j + 2) (add2Q q2 d0 d1) (by rw [Array.size_set, Array.size_set]; omega))
        |>.set (j + 3) (sub2Q q2 d0 d1) (by rw [Array.size_set, Array.size_set, Array.size_set]; omega))
    ∃ (st' : ByteEval.State),
      execScalarSeq difL2Kernel.body st = .ok st' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      MemArray st'.core.memory bPtr b4 ∧
      MemWritable st'.core.memory bPtr buf.size ∧
      st'.core.readReg .rdi = bPtr + UInt64.ofNat (8 * (j + 4)) ∧
      st'.core.readReg .rsi = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .rbx = q ∧ st'.core.readReg .rcx = q2 ∧
      st'.core.readReg .r8  = J ∧ st'.core.readReg .r9  = Jq ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      (∀ base arr, DisjointRanges bPtr buf.size base arr.size →
        MemArray st.core.memory base arr → MemArray st'.core.memory base arr) ∧
      (∀ addr v, (bPtr.toNat + 8 * buf.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ bPtr.toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  obtain ⟨st1, hs1, hmem1, hr11, hrax, hr10, hrdx, hrdi1, hrsi1, hrbx1, hrcx1, hr8_1, hr9_1, hrsp1⟩ :=
    exec_difL2_part1 bPtr q q2 J Jq buf j hj st hm hrdi hrbx hrcx hr8 hr9
  obtain ⟨st2, hs2, hzf, hm2, hw2, hrdi2, hrsi2, hrbx2, hrcx2, hr8_2, hr9_2, hrsp2, hmp2, hoth2⟩ :=
    exec_difL2_part2 bPtr q q2 J Jq _ _ _ _ buf j cnt hj hcnt st1
      (by rw [hmem1]; exact hm) (by rw [hmem1]; exact hw)
      hr11 hrax hr10 hrdx (hrdi1.trans hrdi) (hrsi1.trans hrsi) hrbx1 hrcx1 hr8_1 hr9_1
  exact ⟨st2, execScalarSeq_append difL2_part1 difL2_part2 hs1 hs2, hzf, hm2, hw2,
    hrdi2, hrsi2, hrbx2, hrcx2, hr8_2, hr9_2, hrsp2.trans hrsp1,
    fun base arr hd hmA => hmp2 base arr hd (by rw [hmem1]; exact hmA),
    fun addr v hd hal hnoA hr => hoth2 addr v hd hal hnoA (by rw [hmem1]; exact hr)⟩

/-- Body execution theorem for `ixmp_ntt_dif_last2_scalar` stopping at `difL2Kernel.offRet` (no `hret`). -/
theorem ixmp_ntt_dif_last2_scalar_body
    (textBase bPtr q q2 J Jq : Word) (buf stkInit : Array UInt64) (j0 rem0 : Nat)
    (hb : j0 + 4 * rem0 ≤ buf.size) (hszStk : stkInit.size = 6)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = J) (hr9  : st0.core.readReg .r9  = Jq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7) :
    ∃ (fuel : Nat) (stR : ByteEval.State),
      ByteEval.run ixmp_ntt_dif_last2_scalar_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat difL2Kernel.offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      MemArray stR.core.memory bPtr (difFwdLast2 q q2 J Jq buf j0 rem0 hb) ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stR.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
  have hremLt : rem0 < 2 ^ 64 := by have := hm.noWrap; omega
  let rsp0 := st0.core.readReg .rsp; let stkBase := rsp0 - 48
  have hrspLo' : 48 ≤ rsp0.toNat := hrspLo
  have hrspAl' : rsp0.toNat % 8 = 0 := hrspAl
  have hrspNo' : rsp0.toNat + 8 ≤ 2 ^ 64 := hrspNo
  have hstkToNat : stkBase.toNat = rsp0.toNat - 48 := by
    simpa only [stkBase, show (48 : UInt64) = UInt64.ofNat 48 from rfl] using sub_u64_exact rsp0 48 hrspLo'
  have hdisjStk' : DisjointRanges bPtr buf.size stkBase 7 := hdisjStk
  have hdisjStk6 : DisjointRanges stkBase 6 bPtr buf.size := by
    rcases hdisjStk' with h | h
    · exact Or.inr h
    · exact Or.inl (by omega)
  have hdisjBStk6 : DisjointRanges bPtr buf.size stkBase 6 := by
    rcases hdisjStk' with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hdisjRet : bPtr.toNat + 8 * buf.size ≤ rsp0.toNat ∨ rsp0.toNat + 8 ≤ bPtr.toNat := by
    rcases hdisjStk' with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  let saved : Array UInt64 :=
    #[st0.core.readReg .r15, st0.core.readReg .r14, st0.core.readReg .r13,
      st0.core.readReg .r12, st0.core.readReg .rbp, st0.core.readReg .rbx]
  let Inv : Nat → Core → Prop := fun r core =>
    let j := j0 + 4 * (rem0 - r)
    ∃ (bufCur : Array UInt64) (hb' : j + 4 * r ≤ bufCur.size),
      bufCur.size = buf.size ∧
      difFwdLast2 q q2 J Jq bufCur j r hb' = difFwdLast2 q q2 J Jq buf j0 rem0 hb ∧
      MemArray core.memory bPtr bufCur ∧ MemWritable core.memory bPtr buf.size ∧
      MemArray core.memory stkBase saved ∧
      core.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      core.readReg .rsi = UInt64.ofNat r ∧ core.readReg .rbx = q ∧ core.readReg .rcx = q2 ∧
      core.readReg .r8 = J ∧ core.readReg .r9 = Jq ∧ core.readReg .rsp = stkBase ∧
      (∀ retV, st0.core.memory.read64? rsp0 = .ok retV → core.memory.read64? rsp0 = .ok retV)
  let Post : Core → Prop := fun core =>
    core.readReg .rsp = rsp0 ∧ CalleeSavedPreserved st0.core core ∧
    MemArray core.memory bPtr (difFwdLast2 q q2 J Jq buf j0 rem0 hb) ∧
    (∀ retV, st0.core.memory.read64? rsp0 = .ok retV → core.memory.read64? rsp0 = .ok retV)
  exact difL2Kernel.run_body_spec difL2_valid difL2_linE difL2_linB difL2_linD difL2_lenE difL2_lenB difL2_lenD
      textBase st0 rem0 hrip0 hremLt Inv Post
      (by
        obtain ⟨ripP, mP, hseqP, hmStkP, hothP, hmArrP, hwArrP⟩ :=
          exec_push6_ops stkInit st0 hszStk hrspLo hrspAl hrspNo hmStk hwStk
        let cP : Core := { st0.core.setReg .rsp stkBase with memory := mP }
        have hseq2 : ∃ ripE, execScalarSeq [
            ({ mn := .mov,  w := .w64, form := .MR }, [.reg .rbx, .reg .rdx]),
            ({ mn := .test, w := .w64, form := .MR }, [.reg .rsi, .reg .rsi])]
            { st0 with core := cP, rip := ripP } =
            .ok { core := cP.setReg .rbx q, rip := ripE,
                  flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) (UInt64.ofNat rem0) } := by
          refine ⟨?_, ?_⟩; rotate_left
          step_seq exec_movRR .rbx .rdx _ _
          rw [show cP.readReg .rdx = q by simp [cP, readReg_withMem, readReg_setReg, hrdx]]
          step_seq exec_testRR .rsi .rsi _ _
          rw [show (cP.setReg .rbx q).readReg .rsi = UInt64.ofNat rem0 by simp [cP, readReg_withMem, readReg_setReg, hrsi]]
          exact execScalarSeq_nil _
        obtain ⟨ripE, hseq2⟩ := hseq2
        refine ⟨_, execScalarSeq_append push6_ops _ hseqP hseq2,
          by rw [aluFlags_and_w64_zero, UInt64.and_self],
          buf, by simpa using hb, rfl, by simp, hmArrP bPtr buf hdisjStk6 hm, hwArrP bPtr buf.size hw, hmStkP,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [cP, readReg_withMem, readReg_setReg, hrdi]
        · simp [cP, readReg_withMem, readReg_setReg, hrsi]
        · simp [readReg_setReg]
        · simp [cP, readReg_withMem, readReg_setReg, hrcx]
        · simp [cP, readReg_withMem, readReg_setReg, hr8]
        · simp [cP, readReg_withMem, readReg_setReg, hr9]
        · simp [cP, readReg_withMem, readReg_setReg]
        · exact fun retV hrv => hothP rsp0 retV (Or.inl (by change stkBase.toNat + 8 * 6 ≤ rsp0.toNat; omega)) hrspAl' hrspNo' hrv)
      (by
        intro r st hrle hinv
        obtain ⟨bufCur, hb', hszC, heq, hmC, hwC, hmStkC, hrdiC, hrsiC, hrbxC, hrcxC, hr8C, hr9C, hrspC, hretC⟩ := hinv
        let j := j0 + 4 * (rem0 - (r + 1))
        obtain ⟨st', hseq', hzf', hm', hw', hrdi', hrsi', hrbx', hrcx', hr8', hr9', hrsp', hmemPres', hoth'⟩ :=
          exec_difL2_body bPtr q q2 J Jq bufCur j (r + 1) (by omega) (by omega)
            st hmC (by rw [hszC]; exact hwC) hrdiC hrsiC hrbxC hrcxC hr8C hr9C
        have hjNext : j0 + 4 * (rem0 - r) = j + 4 := by omega
        have hmStk' : MemArray st'.core.memory stkBase saved :=
          hmemPres' stkBase saved (by rw [hszC]; exact hdisjBStk6) hmStkC
        refine ⟨st', hseq', by simpa using hzf', _, ?_, ?_, ?_, hm', by rw [← hszC]; exact hw', hmStk',
          by rw [hrdi', hjNext], by simpa using hrsi', hrbx', hrcx', hr8', hr9',
          hrsp'.trans hrspC, fun retV hrv => hoth' _ retV (by rw [hszC]; exact hdisjRet) hrspAl' hrspNo' (hretC retV hrv)⟩
        · simp only [Array.size_set]; omega
        · simp [hszC]
        · rw [← heq]; dsimp only [difFwdLast2]; exact difFwdLast2_congr rfl hjNext)
      (by
        intro stD hinv
        obtain ⟨bufCur, _, _, heq, hmC, _, hmStkC, _, _, _, _, _, _, hrspC, hretC⟩ := hinv
        change bufCur = _ at heq; rw [heq] at hmC
        obtain ⟨ripR, cR, hseqR, hmemR, hrspR, hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩ :=
          exec_pop6_ops (st0.core.readReg .r15) (st0.core.readReg .r14) (st0.core.readReg .r13)
            (st0.core.readReg .r12) (st0.core.readReg .rbp) (st0.core.readReg .rbx) rsp0 stD
            hrspLo' hrspNo' hrspC hmStkC
        exact ⟨_, hseqR, hrspR, ⟨hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩,
          by rw [hmemR]; exact hmC, fun retV hrv => by rw [hmemR]; exact hretC retV hrv⟩)

/-- **Theorem (`ixmp_ntt_dif_last2_scalar` refines `NttFast.difFwdLast2`)**:
Full machine-code refinement over `X86.Spec.specRun`, unconditionally bit-exact for all `UInt64`. -/
theorem ixmp_ntt_dif_last2_scalar_refines
    (textBase retAddr bPtr q q2 J Jq : Word) (buf stkInit : Array UInt64) (j0 rem0 : Nat)
    (hb : j0 + 4 * rem0 ≤ buf.size) (hszStk : stkInit.size = 6)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = J) (hr9  : st0.core.readReg .r9  = Jq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State),
      Spec.specRun ixmp_ntt_dif_last2_scalar_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      MemArray stF.core.memory bPtr (difFwdLast2 q q2 J Jq buf j0 rem0 hb) := by
  obtain ⟨fuelB, stR, hrunB, hripR, hrspR, hcsR, hmR, hretPres⟩ :=
    ixmp_ntt_dif_last2_scalar_body textBase bPtr q q2 J Jq buf stkInit j0 rem0 hb hszStk
      st0 hrip0 hm hw hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk hwStk hdisjStk
  obtain ⟨stF, hrunF, hripF, hcoreF⟩ :=
    difL2Kernel.finish_ret difL2_valid difL2_lenE difL2_lenB difL2_lenD hrunB hripR
      (by rw [hrspR]; exact hretPres retAddr hret)
  refine ⟨fuelB + 1, stF, hrunF, hripF, ?_, ?_, ?_⟩
  · rw [hcoreF]; simp [readReg_setReg, hrspR]
  · rw [hcoreF]; exact calleeSaved_trans hcsR (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [readReg_setReg])
  · rw [hcoreF]; exact hmR

/-- Corollary refining `NttFast.difFwdLast2U32`. -/
theorem ixmp_ntt_dif_last2_scalar_refines_U32
    (textBase retAddr bPtr q q2 J Jq : Word) (buf stkInit : Array UInt64) (j0 : UInt32) (rem0 : Nat)
    (hb : j0.toNat + 4 * rem0 ≤ buf.size) (h32 : j0.toNat + 4 * rem0 < 2 ^ 32) (hszStk : stkInit.size = 6)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0.toNat))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = J) (hr9  : st0.core.readReg .r9  = Jq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State),
      Spec.specRun ixmp_ntt_dif_last2_scalar_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      MemArray stF.core.memory bPtr (difFwdLast2U32 q q2 J Jq buf j0 rem0 hb h32) := by
  rw [difFwdLast2U32_eq]
  exact ixmp_ntt_dif_last2_scalar_refines textBase retAddr bPtr q q2 J Jq buf stkInit j0.toNat rem0
    hb hszStk st0 hrip0 hm hw hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk hwStk hdisjStk hret

/-! ## 7. Kernel 4: `ixmp_ntt_dit_first2_scalar` -/

def ditF2_part1 : List (Op × List Arg) :=
  [({ mn := .mov, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rdi 0)]),
   ({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .rdi 8)])] ++
  butterfly2_ops .rax .r10 .rcx .r11 ++
  [({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .rdi 16)]),
   ({ mn := .mov, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .rdi 24)]),
   ({ mn := .mov, w := .w64, form := .MR }, [.reg .rbp, .reg .r10]),
   ({ mn := .add, w := .w64, form := .MR }, [.reg .rbp, .reg .rcx]),
   ({ mn := .sub, w := .w64, form := .MR }, [.reg .rbp, .reg .rdx])] ++
  add2Q_ops .r10 .rdx .rcx .rdx ++
  [({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .rbp])] ++
  mulShoup_reg_ops .r8 .r9 .rbx .rbp

def ditF2_part2 : List (Op × List Arg) :=
  butterfly2_ops .r11 .r10 .rcx .rbp ++
  [({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0),  .reg .rbp]),
   ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 16), .reg .r11])] ++
  butterfly2_ops .rax .rdx .rcx .rbp ++
  [({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 8),  .reg .rbp]),
   ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 24), .reg .rax]),
   ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 32)]),
   (Op.decM .w64, [.reg .rsi])]

/-- SysV ABI: `void ixmp_ntt_dit_first2_scalar(uint64_t* buf, uint64_t rem, uint64_t q,
uint64_t q2, uint64_t iJ, uint64_t iJq)` — zero-spill fused 2-stage DIT butterfly. -/
def ditF2Kernel : SingleLoopKernel :=
  { entry := push6_ops ++ [
      ({ mn := .mov,  w := .w64, form := .MR }, [.reg .rbx, .reg .rdx]),
      ({ mn := .test, w := .w64, form := .MR }, [.reg .rsi, .reg .rsi])
    ]
    body := ditF2_part1 ++ ditF2_part2
    done := pop6_ops }

def ixmp_ntt_dit_first2_scalar_rows : List (Op × List Arg) := ditF2Kernel.rows
def ixmp_ntt_dit_first2_scalar_bytes : ByteArray := ditF2Kernel.bytes

private theorem ditF2_valid : rowsValid ditF2Kernel.rows = true := by decide +kernel
private theorem ditF2_linE  : ditF2Kernel.entry.all (fun p => isLinearOp p.1) = true := by decide
private theorem ditF2_linB  : ditF2Kernel.body.all  (fun p => isLinearOp p.1) = true := by decide
private theorem ditF2_linD  : ditF2Kernel.done.all  (fun p => isLinearOp p.1) = true := by decide
private theorem ditF2_lenE  : (rowsBytes ditF2Kernel.entry).length < 2 ^ 28 := by decide +kernel
private theorem ditF2_lenB  : (rowsBytes ditF2Kernel.body).length  < 2 ^ 28 := by decide +kernel
private theorem ditF2_lenD  : (rowsBytes ditF2Kernel.done).length  < 2 ^ 28 := by decide +kernel

private theorem exec_ditF2_part1
    (bPtr q q2 iJ iJq : Word) (buf : Array UInt64) (j : Nat) (hj : j + 4 ≤ buf.size)
    (st : ByteEval.State) (hm : MemArray st.core.memory bPtr buf)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j))
    (hrbx : st.core.readReg .rbx = q) (hrcx : st.core.readReg .rcx = q2)
    (hr8  : st.core.readReg .r8  = iJ) (hr9  : st.core.readReg .r9  = iJq) :
    let y0 := buf[j]'(by omega); let y1 := buf[j + 1]'(by omega)
    let y2 := buf[j + 2]'(by omega); let y3 := buf[j + 3]'(by omega)
    ∃ st1, execScalarSeq ditF2_part1 st = .ok st1 ∧
      st1.core.memory = st.core.memory ∧
      st1.core.readReg .r11 = add2Q q2 y0 y1 ∧
      st1.core.readReg .rax = sub2Q q2 y0 y1 ∧
      st1.core.readReg .r10 = add2Q q2 y2 y3 ∧
      st1.core.readReg .rdx = mulShoup q iJ iJq (y2 + q2 - y3) ∧
      st1.core.readReg .rdi = st.core.readReg .rdi ∧
      st1.core.readReg .rsi = st.core.readReg .rsi ∧
      st1.core.readReg .rbx = q ∧ st1.core.readReg .rcx = q2 ∧
      st1.core.readReg .r8  = iJ ∧ st1.core.readReg .r9  = iJq ∧
      st1.core.readReg .rsp = st.core.readReg .rsp := by
  have hno := hm.noWrap
  let y0 := buf[j]'(by omega); let y1 := buf[j + 1]'(by omega)
  let y2 := buf[j + 2]'(by omega); let y3 := buf[j + 3]'(by omega)
  let a0 := add2Q q2 y0 y1; let a1 := sub2Q q2 y0 y1
  let b0 := add2Q q2 y2 y3; let b1 := mulShoup q iJ iJq (y2 + q2 - y3)
  let c0 := (st.core.setReg .rax y0).setReg .r10 y1
  have hs0 : ∃ rip0, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rdi 0)]),
      ({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .rdi 8)])] st =
      .ok { st with core := c0, rip := rip0 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_load64 .rax _ y0 _ _ (by
      rw [mBase_eval, hrdi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArray hm (by omega))
    step_seq exec_load64 .r10 _ y1 _ _ (by
      rw [mBase_eval, show (st.core.setReg .rax y0).readReg .rdi = st.core.readReg .rdi by simp [readReg_setReg],
          hrdi, show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr j 1 (by omega)]
      exact read64?_of_memArray hm (by omega))
    exact execScalarSeq_nil _
  obtain ⟨rip0, hs0⟩ := hs0
  obtain ⟨rip1, fl1, bv1, hs1⟩ := exec_butterfly2_ops .rax .r10 .rcx .r11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { st with core := c0, rip := rip0 }
  rw [show c0.readReg .rcx = q2 by simp [c0, readReg_setReg, hrcx],
      show c0.readReg .rax = y0 by simp [c0, readReg_setReg],
      show c0.readReg .r10 = y1 by simp [c0, readReg_setReg]] at hs1
  let c1 := ((c0.setReg .r10 bv1).setReg .r11 a0).setReg .rax a1
  let c2 := ((((c1.setReg .r10 y2).setReg .rdx y3).setReg .rbp y2).setReg .rbp (y2 + q2)).setReg .rbp (y2 + q2 - y3)
  have hs2 : ∃ rip2 fl2, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .rdi 16)]),
      ({ mn := .mov, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .rdi 24)]),
      ({ mn := .mov, w := .w64, form := .MR }, [.reg .rbp, .reg .r10]),
      ({ mn := .add, w := .w64, form := .MR }, [.reg .rbp, .reg .rcx]),
      ({ mn := .sub, w := .w64, form := .MR }, [.reg .rbp, .reg .rdx])]
      { core := c1, rip := rip1, flags := fl1 } =
      .ok { core := c2, rip := rip2, flags := fl2 } := by
    refine ⟨?_, ?_, ?_⟩; rotate_left; rotate_left
    step_seq exec_load64 .r10 _ y2 _ _ (by
      rw [mBase_eval, show c1.readReg .rdi = st.core.readReg .rdi by simp [c1, c0, readReg_setReg],
          hrdi, show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb bPtr j 2 (by omega)]
      exact read64?_of_memArray hm (by omega))
    step_seq exec_load64 .rdx _ y3 _ _ (by
      rw [mBase_eval, show (c1.setReg .r10 y2).readReg .rdi = st.core.readReg .rdi by simp [c1, c0, readReg_setReg],
          hrdi, show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb bPtr j 3 (by omega)]
      exact read64?_of_memArray hm (by omega))
    step_seq exec_movRR .rbp .r10 _ _
    rw [show ((c1.setReg .r10 y2).setReg .rdx y3).readReg .r10 = y2 by simp [readReg_setReg]]
    step_seq exec_addRR .rbp .rcx _ _
    rw [show (((c1.setReg .r10 y2).setReg .rdx y3).setReg .rbp y2).readReg .rbp = y2 by simp [readReg_setReg],
        show (((c1.setReg .r10 y2).setReg .rdx y3).setReg .rbp y2).readReg .rcx = q2 by simp [c1, c0, readReg_setReg, hrcx]]
    step_seq exec_subRR .rbp .rdx _ _
    rw [show ((((c1.setReg .r10 y2).setReg .rdx y3).setReg .rbp y2).setReg .rbp (y2 + q2)).readReg .rbp = y2 + q2 by simp [readReg_setReg],
        show ((((c1.setReg .r10 y2).setReg .rdx y3).setReg .rbp y2).setReg .rbp (y2 + q2)).readReg .rdx = y3 by simp [readReg_setReg]]
    exact execScalarSeq_nil _
  obtain ⟨rip2, fl2, hs2⟩ := hs2
  obtain ⟨rip3, fl3, hs3⟩ := exec_add2Q_ops .r10 .rdx .rcx .rdx (by decide) (by decide) (by decide)
    { core := c2, rip := rip2, flags := fl2 }
  rw [show c2.readReg .rcx = q2 by simp [c2, c1, c0, readReg_setReg, hrcx],
      show c2.readReg .r10 = y2 by simp [c2, readReg_setReg],
      show c2.readReg .rdx = y3 by simp [c2, readReg_setReg]] at hs3
  let c3 := (c2.setReg .rdx (y2 + y3 - q2)).setReg .r10 b0
  have hs4a : ∃ rip4a, execScalarSeq [({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .rbp])]
      { core := c3, rip := rip3, flags := fl3 } =
      .ok { core := c3.setReg .rdx (y2 + q2 - y3), rip := rip4a, flags := fl3 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_movRR .rdx .rbp _ _
    rw [show c3.readReg .rbp = y2 + q2 - y3 by simp [c3, c2, readReg_setReg]]
    exact execScalarSeq_nil _
  obtain ⟨rip4a, hs4a⟩ := hs4a
  obtain ⟨rip4, fl4, tv4, hs4b⟩ := exec_mulShoup_reg_ops .r8 .r9 .rbx .rbp
    (by decide) (by decide) (by decide) { core := c3.setReg .rdx (y2 + q2 - y3), rip := rip4a, flags := fl3 }
  rw [show (c3.setReg .rdx (y2 + q2 - y3)).readReg .rbx = q by simp [c3, c2, c1, c0, readReg_setReg, hrbx],
      show (c3.setReg .rdx (y2 + q2 - y3)).readReg .r8 = iJ by simp [c3, c2, c1, c0, readReg_setReg, hr8],
      show (c3.setReg .rdx (y2 + q2 - y3)).readReg .r9 = iJq by simp [c3, c2, c1, c0, readReg_setReg, hr9],
      show (c3.setReg .rdx (y2 + q2 - y3)).readReg .rdx = y2 + q2 - y3 by simp [readReg_setReg]] at hs4b
  let c4 := ((c3.setReg .rdx (y2 + q2 - y3)).setReg .rbp tv4).setReg .rdx b1
  have hpart1 : execScalarSeq ditF2_part1 st = .ok { core := c4, rip := rip4, flags := fl4 } := by
    unfold ditF2_part1
    exact execScalarSeq_append _ _ (execScalarSeq_append _ _ (execScalarSeq_append _ _
      (execScalarSeq_append _ _ (execScalarSeq_append _ _ hs0 hs1) hs2) hs3) hs4a) hs4b
  refine ⟨_, hpart1, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c4, c3, c2, c1, readReg_setReg, a0, y0, y1]
  · simp [c4, c3, c2, c1, readReg_setReg, a1, y0, y1]
  · simp [c4, c3, readReg_setReg, b0, y2, y3]
  · simp [c4, readReg_setReg, b1, y2, y3]
  · simp [c4, c3, c2, c1, c0, readReg_setReg]
  · simp [c4, c3, c2, c1, c0, readReg_setReg]
  · simp [c4, c3, c2, c1, c0, readReg_setReg, hrbx]
  · simp [c4, c3, c2, c1, c0, readReg_setReg, hrcx]
  · simp [c4, c3, c2, c1, c0, readReg_setReg, hr8]
  · simp [c4, c3, c2, c1, c0, readReg_setReg, hr9]
  · simp [c4, c3, c2, c1, c0, readReg_setReg]

private theorem exec_ditF2_part2
    (bPtr q q2 iJ iJq a0 a1 b0 b1 : Word) (buf : Array UInt64) (j cnt : Nat)
    (hj : j + 4 ≤ buf.size) (hcnt : 1 ≤ cnt)
    (st : ByteEval.State)
    (hm : MemArray st.core.memory bPtr buf) (hw : MemWritable st.core.memory bPtr buf.size)
    (hr11 : st.core.readReg .r11 = a0) (hrax : st.core.readReg .rax = a1)
    (hr10 : st.core.readReg .r10 = b0) (hrdx : st.core.readReg .rdx = b1)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j))
    (hrsi : st.core.readReg .rsi = UInt64.ofNat cnt)
    (hrbx : st.core.readReg .rbx = q) (hrcx : st.core.readReg .rcx = q2)
    (hr8  : st.core.readReg .r8  = iJ) (hr9  : st.core.readReg .r9  = iJq) :
    let b4 := ((((buf.set j (add2Q q2 a0 b0) (by omega))
        |>.set (j + 1) (add2Q q2 a1 b1) (by rw [Array.size_set]; omega))
        |>.set (j + 2) (sub2Q q2 a0 b0) (by rw [Array.size_set, Array.size_set]; omega))
        |>.set (j + 3) (sub2Q q2 a1 b1) (by rw [Array.size_set, Array.size_set, Array.size_set]; omega))
    ∃ (st' : ByteEval.State),
      execScalarSeq ditF2_part2 st = .ok st' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      MemArray st'.core.memory bPtr b4 ∧
      MemWritable st'.core.memory bPtr buf.size ∧
      st'.core.readReg .rdi = bPtr + UInt64.ofNat (8 * (j + 4)) ∧
      st'.core.readReg .rsi = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .rbx = q ∧ st'.core.readReg .rcx = q2 ∧
      st'.core.readReg .r8  = iJ ∧ st'.core.readReg .r9  = iJq ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      (∀ base arr, DisjointRanges bPtr buf.size base arr.size →
        MemArray st.core.memory base arr → MemArray st'.core.memory base arr) ∧
      (∀ addr v, (bPtr.toNat + 8 * buf.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ bPtr.toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hno := hm.noWrap
  let x0 := add2Q q2 a0 b0; let x2 := sub2Q q2 a0 b0
  let x1 := add2Q q2 a1 b1; let x3 := sub2Q q2 a1 b1
  obtain ⟨rip5, fl5, bv5, hs5⟩ := exec_butterfly2_ops .r11 .r10 .rcx .rbp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st
  rw [hrcx, hr11, hr10] at hs5
  let c5 := ((st.core.setReg .r10 bv5).setReg .rbp x0).setReg .r11 x2
  let m1 := st.core.memory.write64 (bPtr + UInt64.ofNat (8 * j)) x0
  let m2 := m1.write64 (bPtr + UInt64.ofNat (8 * (j + 2))) x2
  have hw1 := memWritable_write64 hw (bPtr + UInt64.ofNat (8 * j)) x0
  have hw2 := memWritable_write64 hw1 (bPtr + UInt64.ofNat (8 * (j + 2))) x2
  have hs6 : ∃ rip6, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0),  .reg .rbp]),
      ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 16), .reg .r11])]
      { core := c5, rip := rip5, flags := fl5 } =
      .ok { core := { c5 with memory := m2 }, rip := rip6, flags := fl5 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_store64 _ .rbp m1 _ _ (by
      rw [mBase_eval, show c5.readReg .rdi = st.core.readReg .rdi by simp [c5, readReg_setReg],
          hrdi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show c5.readReg .rbp = x0 by simp [c5, readReg_setReg]]
      exact write64?_of_writable hno hw (by omega))
    step_seq exec_store64 _ .r11 m2 _ _ (by
      rw [mBase_eval, show ({ c5 with memory := m1 } : Core).readReg .rdi = st.core.readReg .rdi by
            simp [c5, readReg_withMem, readReg_setReg],
          hrdi, show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl, addr_add_limb bPtr j 2 (by omega),
          show ({ c5 with memory := m1 } : Core).readReg .r11 = x2 by simp [c5, readReg_withMem, readReg_setReg]]
      exact write64?_of_writable hno hw1 (by omega))
    exact execScalarSeq_nil _
  obtain ⟨rip6, hs6⟩ := hs6
  let c6 : Core := { c5 with memory := m2 }
  obtain ⟨rip7, fl7, bv7, hs7⟩ := exec_butterfly2_ops .rax .rdx .rcx .rbp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { core := c6, rip := rip6, flags := fl5 }
  rw [show c6.readReg .rcx = q2 by simp [c6, c5, readReg_withMem, readReg_setReg, hrcx],
      show c6.readReg .rax = a1 by simp [c6, c5, readReg_withMem, readReg_setReg, hrax],
      show c6.readReg .rdx = b1 by simp [c6, c5, readReg_withMem, readReg_setReg, hrdx]] at hs7
  let c7 := ((c6.setReg .rdx bv7).setReg .rbp x1).setReg .rax x3
  let m3 := m2.write64 (bPtr + UInt64.ofNat (8 * (j + 1))) x1
  let m4 := m3.write64 (bPtr + UInt64.ofNat (8 * (j + 3))) x3
  have hw3 := memWritable_write64 hw2 (bPtr + UInt64.ofNat (8 * (j + 1))) x1
  have hw4 := memWritable_write64 hw3 (bPtr + UInt64.ofNat (8 * (j + 3))) x3
  let c8 := (({ c7 with memory := m4 } : Core)
      |>.setReg .rdi (bPtr + UInt64.ofNat (8 * (j + 4))))
      |>.setReg .rsi (UInt64.ofNat cnt - 1)
  have hs8 : ∃ rip8 cf8, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 8),  .reg .rbp]),
      ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 24), .reg .rax]),
      ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 32)]),
      (Op.decM .w64, [.reg .rsi])] { core := c7, rip := rip7, flags := fl7 } =
      .ok { core := c8, rip := rip8,
            flags := { carry := cf8,
                       zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero,
                       sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign,
                       overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    refine ⟨?_, ?_, ?_⟩; rotate_left; rotate_left
    step_seq exec_store64 _ .rbp m3 _ _ (by
      rw [mBase_eval, show c7.readReg .rdi = st.core.readReg .rdi by simp [c7, c6, c5, readReg_withMem, readReg_setReg],
          hrdi, show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr j 1 (by omega),
          show c7.readReg .rbp = x1 by simp [c7, readReg_setReg]]
      exact write64?_of_writable hno hw2 (by omega))
    step_seq exec_store64 _ .rax m4 _ _ (by
      rw [mBase_eval, show ({ c7 with memory := m3 } : Core).readReg .rdi = st.core.readReg .rdi by
            simp [c7, c6, c5, readReg_withMem, readReg_setReg],
          hrdi, show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl, addr_add_limb bPtr j 3 (by omega),
          show ({ c7 with memory := m3 } : Core).readReg .rax = x3 by simp [c7, readReg_withMem, readReg_setReg]]
      exact write64?_of_writable hno hw3 (by omega))
    step_seq exec_lea64 .rdi _ _ _
    rw [show (Asm.mBase .rdi 32).eval { c7 with memory := m4 } = bPtr + UInt64.ofNat (8 * (j + 4)) by
      rw [mBase_eval, show ({ c7 with memory := m4 } : Core).readReg .rdi = st.core.readReg .rdi by
            simp [c7, c6, c5, readReg_withMem, readReg_setReg], hrdi,
          show signExtend32 (32 : Int32).toUInt32 = UInt64.ofNat (8 * 4) from rfl, addr_add_limb bPtr j 4 (by omega)]]
    step_seq exec_dec64 .rsi _ _
    rw [show (({ c7 with memory := m4 } : Core).setReg .rdi (bPtr + UInt64.ofNat (8 * (j + 4)))).readReg .rsi = UInt64.ofNat cnt by
      simp [c7, c6, c5, readReg_withMem, readReg_setReg, hrsi]]
    exact execScalarSeq_nil _
  obtain ⟨rip8, cf8, hs8⟩ := hs8
  have hpart2 : execScalarSeq ditF2_part2 st =
      .ok { core := c8, rip := rip8,
            flags := { carry := cf8,
                       zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero,
                       sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign,
                       overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    unfold ditF2_part2
    exact execScalarSeq_append _ _ (execScalarSeq_append _ _ (execScalarSeq_append _ _ hs5 hs6) hs7) hs8
  have hm4raw : MemArray m4 bPtr ((((buf.set j x0 (by omega))
      |>.set (j + 2) x2 (by rw [Array.size_set]; omega))
      |>.set (j + 1) x1 (by rw [Array.size_set, Array.size_set]; omega))
      |>.set (j + 3) x3 (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)) :=
    memArray_write64 (memArray_write64 (memArray_write64 (memArray_write64 hm (by omega) x0)
      (by rw [Array.size_set]; omega) x2) (by rw [Array.size_set, Array.size_set]; omega) x1)
      (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) x3
  rw [array_set4_perm_0213 (by omega) (by omega) (by omega) (by omega) (by omega)] at hm4raw
  have hsub := u64_ofNat_sub1 hcnt
  refine ⟨_, hpart2, by rw [aluFlags_sub_w64_zero, hsub], hm4raw, hw4,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c8, readReg_setReg]
  · simp [c8, readReg_setReg, hsub]
  · simp [c8, c7, c6, c5, readReg_withMem, readReg_setReg, hrbx]
  · simp [c8, c7, c6, c5, readReg_withMem, readReg_setReg, hrcx]
  · simp [c8, c7, c6, c5, readReg_withMem, readReg_setReg, hr8]
  · simp [c8, c7, c6, c5, readReg_withMem, readReg_setReg, hr9]
  · simp [c8, c7, c6, c5, readReg_withMem, readReg_setReg]
  · intro base arr hdisjA hmA
    exact memArray_write64_disjoint (memArray_write64_disjoint (memArray_write64_disjoint
      (memArray_write64_disjoint hmA hno hm.aligned hdisjA (by omega) x0)
      hno hm.aligned hdisjA (by omega) x2) hno hm.aligned hdisjA (by omega) x1)
      hno hm.aligned hdisjA (by omega) x3
  · intro addr v hd hal hnoA hr
    exact read64?_write64_disjoint hno hm.aligned hal hnoA hd (by omega)
      (read64?_write64_disjoint hno hm.aligned hal hnoA hd (by omega)
        (read64?_write64_disjoint hno hm.aligned hal hnoA hd (by omega)
          (read64?_write64_disjoint hno hm.aligned hal hnoA hd (by omega) hr)))

theorem exec_ditF2_body
    (bPtr q q2 iJ iJq : Word) (buf : Array UInt64) (j cnt : Nat)
    (hj : j + 4 ≤ buf.size) (hcnt : 1 ≤ cnt)
    (st : ByteEval.State)
    (hm : MemArray st.core.memory bPtr buf) (hw : MemWritable st.core.memory bPtr buf.size)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j))
    (hrsi : st.core.readReg .rsi = UInt64.ofNat cnt)
    (hrbx : st.core.readReg .rbx = q) (hrcx : st.core.readReg .rcx = q2)
    (hr8  : st.core.readReg .r8  = iJ) (hr9  : st.core.readReg .r9  = iJq) :
    let y0 := buf[j]'(by omega); let y1 := buf[j + 1]'(by omega)
    let y2 := buf[j + 2]'(by omega); let y3 := buf[j + 3]'(by omega)
    let a0 := add2Q q2 y0 y1; let a1 := sub2Q q2 y0 y1
    let b0 := add2Q q2 y2 y3; let b1 := mulShoup q iJ iJq (y2 + q2 - y3)
    let b4 := ((((buf.set j (add2Q q2 a0 b0) (by omega))
        |>.set (j + 1) (add2Q q2 a1 b1) (by rw [Array.size_set]; omega))
        |>.set (j + 2) (sub2Q q2 a0 b0) (by rw [Array.size_set, Array.size_set]; omega))
        |>.set (j + 3) (sub2Q q2 a1 b1) (by rw [Array.size_set, Array.size_set, Array.size_set]; omega))
    ∃ (st' : ByteEval.State),
      execScalarSeq ditF2Kernel.body st = .ok st' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      MemArray st'.core.memory bPtr b4 ∧
      MemWritable st'.core.memory bPtr buf.size ∧
      st'.core.readReg .rdi = bPtr + UInt64.ofNat (8 * (j + 4)) ∧
      st'.core.readReg .rsi = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .rbx = q ∧ st'.core.readReg .rcx = q2 ∧
      st'.core.readReg .r8  = iJ ∧ st'.core.readReg .r9  = iJq ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      (∀ base arr, DisjointRanges bPtr buf.size base arr.size →
        MemArray st.core.memory base arr → MemArray st'.core.memory base arr) ∧
      (∀ addr v, (bPtr.toNat + 8 * buf.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ bPtr.toNat) →
        addr.toNat % 8 = 0 → addr.toNat + 8 ≤ 2 ^ 64 →
        st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  obtain ⟨st1, hs1, hmem1, hr11, hrax, hr10, hrdx, hrdi1, hrsi1, hrbx1, hrcx1, hr8_1, hr9_1, hrsp1⟩ :=
    exec_ditF2_part1 bPtr q q2 iJ iJq buf j hj st hm hrdi hrbx hrcx hr8 hr9
  obtain ⟨st2, hs2, hzf, hm2, hw2, hrdi2, hrsi2, hrbx2, hrcx2, hr8_2, hr9_2, hrsp2, hmp2, hoth2⟩ :=
    exec_ditF2_part2 bPtr q q2 iJ iJq _ _ _ _ buf j cnt hj hcnt st1
      (by rw [hmem1]; exact hm) (by rw [hmem1]; exact hw)
      hr11 hrax hr10 hrdx (hrdi1.trans hrdi) (hrsi1.trans hrsi) hrbx1 hrcx1 hr8_1 hr9_1
  exact ⟨st2, execScalarSeq_append ditF2_part1 ditF2_part2 hs1 hs2, hzf, hm2, hw2,
    hrdi2, hrsi2, hrbx2, hrcx2, hr8_2, hr9_2, hrsp2.trans hrsp1,
    fun base arr hd hmA => hmp2 base arr hd (by rw [hmem1]; exact hmA),
    fun addr v hd hal hnoA hr => hoth2 addr v hd hal hnoA (by rw [hmem1]; exact hr)⟩

/-- Body execution theorem for `ixmp_ntt_dit_first2_scalar` stopping at `ditF2Kernel.offRet` (no `hret`). -/
theorem ixmp_ntt_dit_first2_scalar_body
    (textBase bPtr q q2 iJ iJq : Word) (buf stkInit : Array UInt64) (j0 rem0 : Nat)
    (hb : j0 + 4 * rem0 ≤ buf.size) (hszStk : stkInit.size = 6)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = iJ) (hr9  : st0.core.readReg .r9  = iJq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7) :
    ∃ (fuel : Nat) (stR : ByteEval.State),
      ByteEval.run ixmp_ntt_dit_first2_scalar_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat ditF2Kernel.offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      MemArray stR.core.memory bPtr (ditInvFirst2 q q2 iJ iJq buf j0 rem0 hb) ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stR.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
  have hremLt : rem0 < 2 ^ 64 := by have := hm.noWrap; omega
  let rsp0 := st0.core.readReg .rsp; let stkBase := rsp0 - 48
  have hrspLo' : 48 ≤ rsp0.toNat := hrspLo
  have hrspAl' : rsp0.toNat % 8 = 0 := hrspAl
  have hrspNo' : rsp0.toNat + 8 ≤ 2 ^ 64 := hrspNo
  have hstkToNat : stkBase.toNat = rsp0.toNat - 48 := by
    simpa only [stkBase, show (48 : UInt64) = UInt64.ofNat 48 from rfl] using sub_u64_exact rsp0 48 hrspLo'
  have hdisjStk' : DisjointRanges bPtr buf.size stkBase 7 := hdisjStk
  have hdisjStk6 : DisjointRanges stkBase 6 bPtr buf.size := by
    rcases hdisjStk' with h | h
    · exact Or.inr h
    · exact Or.inl (by omega)
  have hdisjBStk6 : DisjointRanges bPtr buf.size stkBase 6 := by
    rcases hdisjStk' with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hdisjRet : bPtr.toNat + 8 * buf.size ≤ rsp0.toNat ∨ rsp0.toNat + 8 ≤ bPtr.toNat := by
    rcases hdisjStk' with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  let saved : Array UInt64 :=
    #[st0.core.readReg .r15, st0.core.readReg .r14, st0.core.readReg .r13,
      st0.core.readReg .r12, st0.core.readReg .rbp, st0.core.readReg .rbx]
  let Inv : Nat → Core → Prop := fun r core =>
    let j := j0 + 4 * (rem0 - r)
    ∃ (bufCur : Array UInt64) (hb' : j + 4 * r ≤ bufCur.size),
      bufCur.size = buf.size ∧
      ditInvFirst2 q q2 iJ iJq bufCur j r hb' = ditInvFirst2 q q2 iJ iJq buf j0 rem0 hb ∧
      MemArray core.memory bPtr bufCur ∧ MemWritable core.memory bPtr buf.size ∧
      MemArray core.memory stkBase saved ∧
      core.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      core.readReg .rsi = UInt64.ofNat r ∧ core.readReg .rbx = q ∧ core.readReg .rcx = q2 ∧
      core.readReg .r8 = iJ ∧ core.readReg .r9 = iJq ∧ core.readReg .rsp = stkBase ∧
      (∀ retV, st0.core.memory.read64? rsp0 = .ok retV → core.memory.read64? rsp0 = .ok retV)
  let Post : Core → Prop := fun core =>
    core.readReg .rsp = rsp0 ∧ CalleeSavedPreserved st0.core core ∧
    MemArray core.memory bPtr (ditInvFirst2 q q2 iJ iJq buf j0 rem0 hb) ∧
    (∀ retV, st0.core.memory.read64? rsp0 = .ok retV → core.memory.read64? rsp0 = .ok retV)
  exact ditF2Kernel.run_body_spec ditF2_valid ditF2_linE ditF2_linB ditF2_linD ditF2_lenE ditF2_lenB ditF2_lenD
      textBase st0 rem0 hrip0 hremLt Inv Post
      (by
        obtain ⟨ripP, mP, hseqP, hmStkP, hothP, hmArrP, hwArrP⟩ :=
          exec_push6_ops stkInit st0 hszStk hrspLo hrspAl hrspNo hmStk hwStk
        let cP : Core := { st0.core.setReg .rsp stkBase with memory := mP }
        have hseq2 : ∃ ripE, execScalarSeq [
            ({ mn := .mov,  w := .w64, form := .MR }, [.reg .rbx, .reg .rdx]),
            ({ mn := .test, w := .w64, form := .MR }, [.reg .rsi, .reg .rsi])]
            { st0 with core := cP, rip := ripP } =
            .ok { core := cP.setReg .rbx q, rip := ripE,
                  flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) (UInt64.ofNat rem0) } := by
          refine ⟨?_, ?_⟩; rotate_left
          step_seq exec_movRR .rbx .rdx _ _
          rw [show cP.readReg .rdx = q by simp [cP, readReg_withMem, readReg_setReg, hrdx]]
          step_seq exec_testRR .rsi .rsi _ _
          rw [show (cP.setReg .rbx q).readReg .rsi = UInt64.ofNat rem0 by simp [cP, readReg_withMem, readReg_setReg, hrsi]]
          exact execScalarSeq_nil _
        obtain ⟨ripE, hseq2⟩ := hseq2
        refine ⟨_, execScalarSeq_append push6_ops _ hseqP hseq2,
          by rw [aluFlags_and_w64_zero, UInt64.and_self],
          buf, by simpa using hb, rfl, by simp, hmArrP bPtr buf hdisjStk6 hm, hwArrP bPtr buf.size hw, hmStkP,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [cP, readReg_withMem, readReg_setReg, hrdi]
        · simp [cP, readReg_withMem, readReg_setReg, hrsi]
        · simp [readReg_setReg]
        · simp [cP, readReg_withMem, readReg_setReg, hrcx]
        · simp [cP, readReg_withMem, readReg_setReg, hr8]
        · simp [cP, readReg_withMem, readReg_setReg, hr9]
        · simp [cP, readReg_withMem, readReg_setReg]
        · exact fun retV hrv => hothP rsp0 retV (Or.inl (by change stkBase.toNat + 8 * 6 ≤ rsp0.toNat; omega)) hrspAl' hrspNo' hrv)
      (by
        intro r st hrle hinv
        obtain ⟨bufCur, hb', hszC, heq, hmC, hwC, hmStkC, hrdiC, hrsiC, hrbxC, hrcxC, hr8C, hr9C, hrspC, hretC⟩ := hinv
        let j := j0 + 4 * (rem0 - (r + 1))
        obtain ⟨st', hseq', hzf', hm', hw', hrdi', hrsi', hrbx', hrcx', hr8', hr9', hrsp', hmemPres', hoth'⟩ :=
          exec_ditF2_body bPtr q q2 iJ iJq bufCur j (r + 1) (by omega) (by omega)
            st hmC (by rw [hszC]; exact hwC) hrdiC hrsiC hrbxC hrcxC hr8C hr9C
        have hjNext : j0 + 4 * (rem0 - r) = j + 4 := by omega
        have hmStk' : MemArray st'.core.memory stkBase saved :=
          hmemPres' stkBase saved (by rw [hszC]; exact hdisjBStk6) hmStkC
        refine ⟨st', hseq', by simpa using hzf', _, ?_, ?_, ?_, hm', by rw [← hszC]; exact hw', hmStk',
          by rw [hrdi', hjNext], by simpa using hrsi', hrbx', hrcx', hr8', hr9',
          hrsp'.trans hrspC, fun retV hrv => hoth' _ retV (by rw [hszC]; exact hdisjRet) hrspAl' hrspNo' (hretC retV hrv)⟩
        · simp only [Array.size_set]; omega
        · simp [hszC]
        · rw [← heq]; dsimp only [ditInvFirst2]; exact ditInvFirst2_congr rfl hjNext)
      (by
        intro stD hinv
        obtain ⟨bufCur, _, _, heq, hmC, _, hmStkC, _, _, _, _, _, _, hrspC, hretC⟩ := hinv
        change bufCur = _ at heq; rw [heq] at hmC
        obtain ⟨ripR, cR, hseqR, hmemR, hrspR, hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩ :=
          exec_pop6_ops (st0.core.readReg .r15) (st0.core.readReg .r14) (st0.core.readReg .r13)
            (st0.core.readReg .r12) (st0.core.readReg .rbp) (st0.core.readReg .rbx) rsp0 stD
            hrspLo' hrspNo' hrspC hmStkC
        exact ⟨_, hseqR, hrspR, ⟨hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩,
          by rw [hmemR]; exact hmC, fun retV hrv => by rw [hmemR]; exact hretC retV hrv⟩)

/-- **Theorem (`ixmp_ntt_dit_first2_scalar` refines `NttFast.ditInvFirst2`)**:
Full machine-code refinement over `X86.Spec.specRun`, unconditionally bit-exact for all `UInt64`. -/
theorem ixmp_ntt_dit_first2_scalar_refines
    (textBase retAddr bPtr q q2 iJ iJq : Word) (buf stkInit : Array UInt64) (j0 rem0 : Nat)
    (hb : j0 + 4 * rem0 ≤ buf.size) (hszStk : stkInit.size = 6)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = iJ) (hr9  : st0.core.readReg .r9  = iJq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State),
      Spec.specRun ixmp_ntt_dit_first2_scalar_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      MemArray stF.core.memory bPtr (ditInvFirst2 q q2 iJ iJq buf j0 rem0 hb) := by
  obtain ⟨fuelB, stR, hrunB, hripR, hrspR, hcsR, hmR, hretPres⟩ :=
    ixmp_ntt_dit_first2_scalar_body textBase bPtr q q2 iJ iJq buf stkInit j0 rem0 hb hszStk
      st0 hrip0 hm hw hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk hwStk hdisjStk
  obtain ⟨stF, hrunF, hripF, hcoreF⟩ :=
    ditF2Kernel.finish_ret ditF2_valid ditF2_lenE ditF2_lenB ditF2_lenD hrunB hripR
      (by rw [hrspR]; exact hretPres retAddr hret)
  refine ⟨fuelB + 1, stF, hrunF, hripF, ?_, ?_, ?_⟩
  · rw [hcoreF]; simp [readReg_setReg, hrspR]
  · rw [hcoreF]; exact calleeSaved_trans hcsR (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [readReg_setReg])
  · rw [hcoreF]; exact hmR

/-- Corollary refining `NttFast.ditInvFirst2U32`. -/
theorem ixmp_ntt_dit_first2_scalar_refines_U32
    (textBase retAddr bPtr q q2 iJ iJq : Word) (buf stkInit : Array UInt64) (j0 : UInt32) (rem0 : Nat)
    (hb : j0.toNat + 4 * rem0 ≤ buf.size) (h32 : j0.toNat + 4 * rem0 < 2 ^ 32) (hszStk : stkInit.size = 6)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0.toNat))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = iJ) (hr9  : st0.core.readReg .r9  = iJq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State),
      Spec.specRun ixmp_ntt_dit_first2_scalar_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      MemArray stF.core.memory bPtr (ditInvFirst2U32 q q2 iJ iJq buf j0 rem0 hb h32) := by
  rw [ditInvFirst2U32_eq]
  exact ixmp_ntt_dit_first2_scalar_refines textBase retAddr bPtr q q2 iJ iJq buf stkInit j0.toNat rem0
    hb hszStk st0 hrip0 hm hw hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk hwStk hdisjStk hret

/-! ## 8. Kernel 5: `ixmp_ntt_dif_r4_scalar` -/

def difR4_setup : List (Op × List Arg) := [
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .rbp, .reg .r9]),
  ({ mn := .mov, w := .w64, form := .RM }, [.reg .r9,  .mem (Asm.mBase .rbp 8)]),
  ({ mn := .shl, w := .w64, form := .MI }, [.reg .rdx, .imm (3 : UInt8).toUInt64]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .r12, .reg .rdi]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .r12, .reg .rdx]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .r13, .reg .r12]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .r13, .reg .rdx]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .r14, .reg .r13]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .r14, .reg .rdx]),
  ({ mn := .shl, w := .w64, form := .MI }, [.reg .rcx, .imm (3 : UInt8).toUInt64]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .rbx, .reg .rsi]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .rbx, .reg .rcx]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .rbx, .reg .rcx]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .r15, .reg .rbx]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .r15, .reg .rcx]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .rsi, .reg .rcx]),
  ({ mn := .test, w := .w64, form := .MR }, [.reg .r8, .reg .r8])
]

def difR4_part1 : List (Op × List Arg) :=
  [({ mn := .mov, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rdi 0)]),
   ({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .r13 0)])] ++
  butterfly2_ops .rax .r10 .r9 .r11 ++
  [({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .r12 0)]),
   ({ mn := .mov, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .r14 0)]),
   ({ mn := .mov, w := .w64, form := .MR }, [.reg .rcx, .reg .r10]),
   ({ mn := .add, w := .w64, form := .MR }, [.reg .rcx, .reg .r9]),
   ({ mn := .sub, w := .w64, form := .MR }, [.reg .rcx, .reg .rdx])] ++
  add2Q_ops .r10 .rdx .r9 .rdx ++
  [({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .rcx])] ++
  mulShoup_mem_ops .rbp .rbp .rcx 16 24 0

def difR4_part2a : List (Op × List Arg) :=
  [({ mn := .mov, w := .w64, form := .MR }, [.reg .rcx, .reg .r11]),
   ({ mn := .add, w := .w64, form := .MR }, [.reg .r11, .reg .r9]),
   ({ mn := .sub, w := .w64, form := .MR }, [.reg .r11, .reg .r10])] ++
  add2Q_ops .rcx .r10 .r9 .r10 ++
  [({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0), .reg .rcx]),
   ({ mn := .mov, w := .w64, form := .MR }, [.reg .r10, .reg .rax]),
   ({ mn := .add, w := .w64, form := .MR }, [.reg .r10, .reg .r9]),
   ({ mn := .sub, w := .w64, form := .MR }, [.reg .r10, .reg .rdx]),
   ({ mn := .add, w := .w64, form := .MR }, [.reg .rdx, .reg .rax])] ++
  mulShoup_mem_ops .rsi .rbp .rcx 0 8 0 ++
  [({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .r13 0), .reg .rdx]),
   ({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .r10])]

def difR4_part2b : List (Op × List Arg) :=
  mulShoup_mem_ops .r15 .rbp .rcx 0 8 0 ++
  [({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .r14 0), .reg .rdx]),
   ({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .r11])] ++
  mulShoup_mem_ops .rbx .rbp .rcx 0 8 0 ++
  [({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .r12 0), .reg .rdx])]

def difR4_part2 : List (Op × List Arg) := difR4_part2a ++ difR4_part2b

def difR4_part3 : List (Op × List Arg) := [
  ({ mn := .mov, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rbp 32)]),
  ({ mn := .shl, w := .w64, form := .MI }, [.reg .rax, .imm (3 : UInt8).toUInt64]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .rsi, .reg .rax]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .rbx, .reg .rax]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .rbx, .reg .rax]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .r15, .reg .rax]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .r15, .reg .rax]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .r15, .reg .rax]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 8)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .r12, .mem (Asm.mBase .r12 8)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .r13, .mem (Asm.mBase .r13 8)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .r14, .mem (Asm.mBase .r14 8)]),
  (Op.decM .w64, [.reg .r8])
]

/-- SysV ABI: `void ixmp_ntt_dif_r4_scalar(uint64_t* buf_j0, const uint64_t* pows,
uint64_t m, uint64_t idx, uint64_t rem, const uint64_t* params)`
where `params = [q, q2, J, Jq, step2]` — zero-spill radix-4 DIF inner loop. -/
def difR4Kernel : SingleLoopKernel :=
  { entry := push6_ops ++ difR4_setup
    body  := difR4_part1 ++ difR4_part2 ++ difR4_part3
    done  := pop6_ops }

def ixmp_ntt_dif_r4_scalar_rows : List (Op × List Arg) := difR4Kernel.rows
def ixmp_ntt_dif_r4_scalar_bytes : ByteArray := difR4Kernel.bytes

private theorem difR4_valid : rowsValid difR4Kernel.rows = true := by decide +kernel
private theorem difR4_linE  : difR4Kernel.entry.all (fun p => isLinearOp p.1) = true := by decide
private theorem difR4_linB  : difR4Kernel.body.all  (fun p => isLinearOp p.1) = true := by decide
private theorem difR4_linD  : difR4Kernel.done.all  (fun p => isLinearOp p.1) = true := by decide
private theorem difR4_lenE  : (rowsBytes difR4Kernel.entry).length < 2 ^ 28 := by decide +kernel
private theorem difR4_lenB  : (rowsBytes difR4Kernel.body).length  < 2 ^ 28 := by decide +kernel
private theorem difR4_lenD  : (rowsBytes difR4Kernel.done).length  < 2 ^ 28 := by decide +kernel

theorem exec_difR4_setup
    (bPtr pPtr parPtr q q2 J Jq : Word) (m j0 idx step2 rem0 : Nat)
    (hmNo : 8 * (j0 + 3 * m) < 2 ^ 64) (hpNo : 8 * (3 * idx) < 2 ^ 64)
    (st : ByteEval.State)
    (hmPar : MemArray st.core.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2])
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st.core.readReg .rsi = pPtr)
    (hrdx : st.core.readReg .rdx = UInt64.ofNat m)
    (hrcx : st.core.readReg .rcx = UInt64.ofNat idx)
    (hr8  : st.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st.core.readReg .r9  = parPtr) :
    ∃ (stE : ByteEval.State),
      execScalarSeq difR4_setup st = .ok stE ∧
      stE.flags.zero = some (UInt64.ofNat rem0 == 0) ∧
      stE.core.memory = st.core.memory ∧
      stE.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0) ∧
      stE.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j0 + m)) ∧
      stE.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j0 + m + m)) ∧
      stE.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j0 + m + m + m)) ∧
      stE.core.readReg .rsi = pPtr + UInt64.ofNat (8 * idx) ∧
      stE.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (idx + idx)) ∧
      stE.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (idx + idx + idx)) ∧
      stE.core.readReg .rbp = parPtr ∧
      stE.core.readReg .r9  = q2 ∧
      stE.core.readReg .r8  = UInt64.ofNat rem0 ∧
      stE.core.readReg .rsp = st.core.readReg .rsp := by
  have hm8 := u64_ofNat_shl3 m (by omega)
  have hi8 := u64_ofNat_shl3 idx (by omega)
  let b0 := bPtr + UInt64.ofNat (8 * j0)
  let b1 := bPtr + UInt64.ofNat (8 * (j0 + m))
  let b2 := bPtr + UInt64.ofNat (8 * (j0 + m + m))
  let b3 := bPtr + UInt64.ofNat (8 * (j0 + m + m + m))
  let p1 := pPtr + UInt64.ofNat (8 * idx)
  let p2 := pPtr + UInt64.ofNat (8 * (idx + idx))
  let p3 := pPtr + UInt64.ofNat (8 * (idx + idx + idx))
  let c0 := ((st.core.setReg .rbp parPtr).setReg .r9 q2).setReg .rdx (UInt64.ofNat (8 * m))
  let c1 := (((((c0.setReg .r12 b0).setReg .r12 b1).setReg .r13 b1).setReg .r13 b2).setReg .r14 b2).setReg .r14 b3
  let c2 := ((((((c1.setReg .rcx (UInt64.ofNat (8 * idx))).setReg .rbx pPtr).setReg .rbx p1).setReg .rbx p2)
      |>.setReg .r15 p2).setReg .r15 p3).setReg .rsi p1
  have hseq : ∃ ripE, execScalarSeq difR4_setup st =
      .ok { core := c2, rip := ripE,
            flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) (UInt64.ofNat rem0) } := by
    refine ⟨?_, ?_⟩; rotate_left
    unfold difR4_setup
    step_seq exec_movRR .rbp .r9 _ _; rw [hr9]
    step_seq exec_load64 .r9 _ q2 _ _ (by
      rw [mBase_eval, show (st.core.setReg .rbp parPtr).readReg .rbp = parPtr by simp [readReg_setReg],
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl]
      exact read64?_of_memArray hmPar (by simp))
    step_seq exec_shlImm .rdx 3 _ _ (by decide)
    rw [show ((st.core.setReg .rbp parPtr).setReg .r9 q2).readReg .rdx = UInt64.ofNat m by simp [readReg_setReg, hrdx], hm8]
    step_seq exec_movRR .r12 .rdi _ _
    rw [show c0.readReg .rdi = b0 by simp [c0, readReg_setReg, hrdi, b0]]
    step_seq exec_addRR .r12 .rdx _ _
    rw [show (c0.setReg .r12 b0).readReg .r12 = b0 by simp [readReg_setReg],
        show (c0.setReg .r12 b0).readReg .rdx = UInt64.ofNat (8 * m) by simp [c0, readReg_setReg],
        addr_add_limb bPtr j0 m (by omega)]
    step_seq exec_movRR .r13 .r12 _ _
    rw [show ((c0.setReg .r12 b0).setReg .r12 b1).readReg .r12 = b1 by simp [readReg_setReg]]
    step_seq exec_addRR .r13 .rdx _ _
    rw [show (((c0.setReg .r12 b0).setReg .r12 b1).setReg .r13 b1).readReg .r13 = b1 by simp [readReg_setReg],
        show (((c0.setReg .r12 b0).setReg .r12 b1).setReg .r13 b1).readReg .rdx = UInt64.ofNat (8 * m) by simp [c0, readReg_setReg],
        addr_add_limb bPtr (j0 + m) m (by omega)]
    step_seq exec_movRR .r14 .r13 _ _
    rw [show ((((c0.setReg .r12 b0).setReg .r12 b1).setReg .r13 b1).setReg .r13 b2).readReg .r13 = b2 by simp [readReg_setReg]]
    step_seq exec_addRR .r14 .rdx _ _
    rw [show (((((c0.setReg .r12 b0).setReg .r12 b1).setReg .r13 b1).setReg .r13 b2).setReg .r14 b2).readReg .r14 = b2 by simp [readReg_setReg],
        show (((((c0.setReg .r12 b0).setReg .r12 b1).setReg .r13 b1).setReg .r13 b2).setReg .r14 b2).readReg .rdx = UInt64.ofNat (8 * m) by simp [c0, readReg_setReg],
        addr_add_limb bPtr (j0 + m + m) m (by omega)]
    step_seq exec_shlImm .rcx 3 _ _ (by decide)
    rw [show c1.readReg .rcx = UInt64.ofNat idx by simp [c1, c0, readReg_setReg, hrcx], hi8]
    step_seq exec_movRR .rbx .rsi _ _
    rw [show (c1.setReg .rcx (UInt64.ofNat (8 * idx))).readReg .rsi = pPtr by simp [c1, c0, readReg_setReg, hrsi]]
    step_seq exec_addRR .rbx .rcx _ _
    rw [show ((c1.setReg .rcx (UInt64.ofNat (8 * idx))).setReg .rbx pPtr).readReg .rbx = pPtr by simp [readReg_setReg],
        show ((c1.setReg .rcx (UInt64.ofNat (8 * idx))).setReg .rbx pPtr).readReg .rcx = UInt64.ofNat (8 * idx) by simp [readReg_setReg]]
    step_seq exec_addRR .rbx .rcx _ _
    rw [show (((c1.setReg .rcx (UInt64.ofNat (8 * idx))).setReg .rbx pPtr).setReg .rbx p1).readReg .rbx = p1 by simp [readReg_setReg],
        show (((c1.setReg .rcx (UInt64.ofNat (8 * idx))).setReg .rbx pPtr).setReg .rbx p1).readReg .rcx = UInt64.ofNat (8 * idx) by simp [readReg_setReg],
        addr_add_limb pPtr idx idx (by omega)]
    step_seq exec_movRR .r15 .rbx _ _
    rw [show ((((c1.setReg .rcx (UInt64.ofNat (8 * idx))).setReg .rbx pPtr).setReg .rbx p1).setReg .rbx p2).readReg .rbx = p2 by simp [readReg_setReg]]
    step_seq exec_addRR .r15 .rcx _ _
    rw [show (((((c1.setReg .rcx (UInt64.ofNat (8 * idx))).setReg .rbx pPtr).setReg .rbx p1).setReg .rbx p2).setReg .r15 p2).readReg .r15 = p2 by simp [readReg_setReg],
        show (((((c1.setReg .rcx (UInt64.ofNat (8 * idx))).setReg .rbx pPtr).setReg .rbx p1).setReg .rbx p2).setReg .r15 p2).readReg .rcx = UInt64.ofNat (8 * idx) by simp [readReg_setReg],
        addr_add_limb pPtr (idx + idx) idx (by omega)]
    step_seq exec_addRR .rsi .rcx _ _
    rw [show ((((((c1.setReg .rcx (UInt64.ofNat (8 * idx))).setReg .rbx pPtr).setReg .rbx p1).setReg .rbx p2).setReg .r15 p2).setReg .r15 p3).readReg .rsi = pPtr by simp [c1, c0, readReg_setReg, hrsi],
        show ((((((c1.setReg .rcx (UInt64.ofNat (8 * idx))).setReg .rbx pPtr).setReg .rbx p1).setReg .rbx p2).setReg .r15 p2).setReg .r15 p3).readReg .rcx = UInt64.ofNat (8 * idx) by simp [readReg_setReg]]
    step_seq exec_testRR .r8 .r8 _ _
    rw [show c2.readReg .r8 = UInt64.ofNat rem0 by simp [c2, c1, c0, readReg_setReg, hr8]]
    exact execScalarSeq_nil _
  obtain ⟨ripE, hseq⟩ := hseq
  refine ⟨_, hseq, by rw [aluFlags_and_w64_zero, UInt64.and_self], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c2, c1, c0, readReg_setReg, hrdi]
  · simp [c2, c1, readReg_setReg, b1]
  · simp [c2, c1, readReg_setReg, b2]
  · simp [c2, c1, readReg_setReg, b3]
  · simp [c2, readReg_setReg, p1]
  · simp [c2, readReg_setReg, p2]
  · simp [c2, readReg_setReg, p3]
  · simp [c2, c1, c0, readReg_setReg]
  · simp [c2, c1, c0, readReg_setReg]
  · simp [c2, c1, c0, readReg_setReg, hr8]
  · simp [c2, c1, c0, readReg_setReg]

theorem exec_difR4_part1 {PB : Nat → Prop}
    (bPtr parPtr q q2 J Jq : Word) (buf : Array UInt64) (m j0 step2 : Nat)
    (hj : j0 + 3 * m < buf.size)
    (hPB : PB j0 ∧ PB (j0 + m) ∧ PB (j0 + m + m) ∧ PB (j0 + m + m + m))
    (st : ByteEval.State)
    (hmB : MemArrayS st.core.memory bPtr buf PB)
    (hmPar : MemArray st.core.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2])
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hr12 : st.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j0 + m)))
    (hr13 : st.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j0 + m + m)))
    (hr14 : st.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j0 + m + m + m)))
    (hrbp : st.core.readReg .rbp = parPtr) (hr9 : st.core.readReg .r9 = q2) :
    let x0 := buf[j0]'(by omega); let x1 := buf[j0 + m]'(by omega)
    let x2 := buf[j0 + m + m]'(by omega); let x3 := buf[j0 + m + m + m]'(by omega)
    ∃ st1, execScalarSeq difR4_part1 st = .ok st1 ∧
      st1.core.memory = st.core.memory ∧
      st1.core.readReg .r11 = add2Q q2 x0 x2 ∧
      st1.core.readReg .rax = sub2Q q2 x0 x2 ∧
      st1.core.readReg .r10 = add2Q q2 x1 x3 ∧
      st1.core.readReg .rdx = mulShoup q J Jq (x1 + q2 - x3) ∧
      st1.core.readReg .rdi = st.core.readReg .rdi ∧
      st1.core.readReg .r12 = st.core.readReg .r12 ∧
      st1.core.readReg .r13 = st.core.readReg .r13 ∧
      st1.core.readReg .r14 = st.core.readReg .r14 ∧
      st1.core.readReg .rsi = st.core.readReg .rsi ∧
      st1.core.readReg .rbx = st.core.readReg .rbx ∧
      st1.core.readReg .r15 = st.core.readReg .r15 ∧
      st1.core.readReg .rbp = parPtr ∧ st1.core.readReg .r9 = q2 ∧
      st1.core.readReg .r8  = st.core.readReg .r8 ∧
      st1.core.readReg .rsp = st.core.readReg .rsp := by
  let x0 := buf[j0]'(by omega); let x1 := buf[j0 + m]'(by omega)
  let x2 := buf[j0 + m + m]'(by omega); let x3 := buf[j0 + m + m + m]'(by omega)
  let a0 := add2Q q2 x0 x2; let d0 := sub2Q q2 x0 x2
  let a1 := add2Q q2 x1 x3; let d1 := mulShoup q J Jq (x1 + q2 - x3)
  let c0 := (st.core.setReg .rax x0).setReg .r10 x2
  have hs0 : ∃ rip0, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rdi 0)]),
      ({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .r13 0)])] st =
      .ok { st with core := c0, rip := rip0 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_load64 .rax _ x0 _ _ (by
      rw [mBase_eval, hrdi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArrayS hmB (by omega) hPB.1)
    step_seq exec_load64 .r10 _ x2 _ _ (by
      rw [mBase_eval, show (st.core.setReg .rax x0).readReg .r13 = st.core.readReg .r13 by simp [readReg_setReg],
          hr13, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArrayS hmB (by omega) hPB.2.2.1)
    exact execScalarSeq_nil _
  obtain ⟨rip0, hs0⟩ := hs0
  obtain ⟨rip1, fl1, bv1, hs1⟩ := exec_butterfly2_ops .rax .r10 .r9 .r11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { st with core := c0, rip := rip0 }
  rw [show c0.readReg .r9 = q2 by simp [c0, readReg_setReg, hr9],
      show c0.readReg .rax = x0 by simp [c0, readReg_setReg],
      show c0.readReg .r10 = x2 by simp [c0, readReg_setReg]] at hs1
  let c1 := ((c0.setReg .r10 bv1).setReg .r11 a0).setReg .rax d0
  let c2 := ((((c1.setReg .r10 x1).setReg .rdx x3).setReg .rcx x1).setReg .rcx (x1 + q2)).setReg .rcx (x1 + q2 - x3)
  have hs2 : ∃ rip2 fl2, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .RM }, [.reg .r10, .mem (Asm.mBase .r12 0)]),
      ({ mn := .mov, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .r14 0)]),
      ({ mn := .mov, w := .w64, form := .MR }, [.reg .rcx, .reg .r10]),
      ({ mn := .add, w := .w64, form := .MR }, [.reg .rcx, .reg .r9]),
      ({ mn := .sub, w := .w64, form := .MR }, [.reg .rcx, .reg .rdx])]
      { core := c1, rip := rip1, flags := fl1 } =
      .ok { core := c2, rip := rip2, flags := fl2 } := by
    refine ⟨?_, ?_, ?_⟩; rotate_left; rotate_left
    step_seq exec_load64 .r10 _ x1 _ _ (by
      rw [mBase_eval, show c1.readReg .r12 = st.core.readReg .r12 by simp [c1, c0, readReg_setReg],
          hr12, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArrayS hmB (by omega) hPB.2.1)
    step_seq exec_load64 .rdx _ x3 _ _ (by
      rw [mBase_eval, show (c1.setReg .r10 x1).readReg .r14 = st.core.readReg .r14 by simp [c1, c0, readReg_setReg],
          hr14, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArrayS hmB (by omega) hPB.2.2.2)
    step_seq exec_movRR .rcx .r10 _ _
    rw [show ((c1.setReg .r10 x1).setReg .rdx x3).readReg .r10 = x1 by simp [readReg_setReg]]
    step_seq exec_addRR .rcx .r9 _ _
    rw [show (((c1.setReg .r10 x1).setReg .rdx x3).setReg .rcx x1).readReg .rcx = x1 by simp [readReg_setReg],
        show (((c1.setReg .r10 x1).setReg .rdx x3).setReg .rcx x1).readReg .r9 = q2 by simp [c1, c0, readReg_setReg, hr9]]
    step_seq exec_subRR .rcx .rdx _ _
    rw [show ((((c1.setReg .r10 x1).setReg .rdx x3).setReg .rcx x1).setReg .rcx (x1 + q2)).readReg .rcx = x1 + q2 by simp [readReg_setReg],
        show ((((c1.setReg .r10 x1).setReg .rdx x3).setReg .rcx x1).setReg .rcx (x1 + q2)).readReg .rdx = x3 by simp [readReg_setReg]]
    exact execScalarSeq_nil _
  obtain ⟨rip2, fl2, hs2⟩ := hs2
  obtain ⟨rip3, fl3, hs3⟩ := exec_add2Q_ops .r10 .rdx .r9 .rdx (by decide) (by decide) (by decide)
    { core := c2, rip := rip2, flags := fl2 }
  rw [show c2.readReg .r9 = q2 by simp [c2, c1, c0, readReg_setReg, hr9],
      show c2.readReg .r10 = x1 by simp [c2, readReg_setReg],
      show c2.readReg .rdx = x3 by simp [c2, readReg_setReg]] at hs3
  let c3 := (c2.setReg .rdx (x1 + x3 - q2)).setReg .r10 a1
  have hs4a : ∃ rip4a, execScalarSeq [({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .rcx])]
      { core := c3, rip := rip3, flags := fl3 } =
      .ok { core := c3.setReg .rdx (x1 + q2 - x3), rip := rip4a, flags := fl3 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_movRR .rdx .rcx _ _
    rw [show c3.readReg .rcx = x1 + q2 - x3 by simp [c3, c2, readReg_setReg]]
    exact execScalarSeq_nil _
  obtain ⟨rip4a, hs4a⟩ := hs4a
  let c3' := c3.setReg .rdx (x1 + q2 - x3)
  obtain ⟨rip4, fl4, tv4, hs4b⟩ := exec_mulShoup_mem_ops .rbp .rbp .rcx 16 24 0
    (by decide) (by decide) (by decide) J Jq q { core := c3', rip := rip4a, flags := fl3 }
    (by rw [mBase_eval, show c3'.readReg .rbp = parPtr by simp [c3', c3, c2, c1, c0, readReg_setReg, hrbp],
            show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl]
        exact read64?_of_memArray hmPar (by simp))
    (by rw [mBase_eval, show c3'.readReg .rbp = parPtr by simp [c3', c3, c2, c1, c0, readReg_setReg, hrbp],
            show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
        exact read64?_memArray_0 hmPar (by simp))
    (by rw [mBase_eval, show c3'.readReg .rbp = parPtr by simp [c3', c3, c2, c1, c0, readReg_setReg, hrbp],
            show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl]
        exact read64?_of_memArray hmPar (by simp))
  rw [show c3'.readReg .rdx = x1 + q2 - x3 by simp [c3', readReg_setReg]] at hs4b
  let c4 := (c3'.setReg .rcx tv4).setReg .rdx d1
  have hpart1 : execScalarSeq difR4_part1 st = .ok { core := c4, rip := rip4, flags := fl4 } := by
    unfold difR4_part1
    exact execScalarSeq_append _ _ (execScalarSeq_append _ _ (execScalarSeq_append _ _
      (execScalarSeq_append _ _ (execScalarSeq_append _ _ hs0 hs1) hs2) hs3) hs4a) hs4b
  refine ⟨_, hpart1, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c4, c3', c3, c2, c1, readReg_setReg, a0, x0, x2]
  · simp [c4, c3', c3, c2, c1, readReg_setReg, d0, x0, x2]
  · simp [c4, c3', c3, readReg_setReg, a1, x1, x3]
  · simp [c4, readReg_setReg, d1, x1, x3]
  · simp [c4, c3', c3, c2, c1, c0, readReg_setReg]
  · simp [c4, c3', c3, c2, c1, c0, readReg_setReg]
  · simp [c4, c3', c3, c2, c1, c0, readReg_setReg]
  · simp [c4, c3', c3, c2, c1, c0, readReg_setReg]
  · simp [c4, c3', c3, c2, c1, c0, readReg_setReg]
  · simp [c4, c3', c3, c2, c1, c0, readReg_setReg]
  · simp [c4, c3', c3, c2, c1, c0, readReg_setReg]
  · simp [c4, c3', c3, c2, c1, c0, readReg_setReg, hrbp]
  · simp [c4, c3', c3, c2, c1, c0, readReg_setReg, hr9]
  · simp [c4, c3', c3, c2, c1, c0, readReg_setReg]
  · simp [c4, c3', c3, c2, c1, c0, readReg_setReg]

theorem exec_difR4_part2a {PB PP : Nat → Prop}
    (bPtr pPtr parPtr q q2 J Jq a0 a1 d0 d1 : Word) (buf pows : Array UInt64)
    (m j0 idx step2 : Nat)
    (hj : j0 + 3 * m < buf.size) (hp : 3 * idx + 1 < pows.size)
    (hPB : PB j0 ∧ PB (j0 + m + m)) (hPP : PP idx ∧ PP (idx + 1))
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRangesPL bPtr buf.size PB parPtr 5)
    (st : ByteEval.State)
    (hmB : MemArrayS st.core.memory bPtr buf PB) (hwB : MemWritableP st.core.memory bPtr buf.size PB)
    (hmP : MemArrayS st.core.memory pPtr pows PP)
    (hmPar : MemArray st.core.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2])
    (hr11 : st.core.readReg .r11 = a0) (hr10 : st.core.readReg .r10 = a1)
    (hrax : st.core.readReg .rax = d0) (hrdx : st.core.readReg .rdx = d1)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hr13 : st.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j0 + m + m)))
    (hrsi : st.core.readReg .rsi = pPtr + UInt64.ofNat (8 * idx))
    (hrbp : st.core.readReg .rbp = parPtr) (hr9 : st.core.readReg .r9 = q2) :
    let w1 := pows[idx]'(by omega); let wq1 := pows[idx + 1]'(by omega)
    let y0 := add2Q q2 a0 a1
    let y2 := mulShoup q w1 wq1 (d0 + d1)
    let b2 := (buf.set j0 y0 (by omega)).set (j0 + m + m) y2 (by rw [Array.size_set]; omega)
    ∃ st2a, execScalarSeq difR4_part2a st = .ok st2a ∧
      MemArrayS st2a.core.memory bPtr b2 PB ∧
      MemWritableP st2a.core.memory bPtr buf.size PB ∧
      st2a.core.readReg .r11 = a0 + q2 - a1 ∧
      st2a.core.readReg .rdx = d0 + q2 - d1 ∧
      st2a.core.readReg .rdi = st.core.readReg .rdi ∧
      st2a.core.readReg .r12 = st.core.readReg .r12 ∧
      st2a.core.readReg .r13 = st.core.readReg .r13 ∧
      st2a.core.readReg .r14 = st.core.readReg .r14 ∧
      st2a.core.readReg .rsi = st.core.readReg .rsi ∧
      st2a.core.readReg .rbx = st.core.readReg .rbx ∧
      st2a.core.readReg .r15 = st.core.readReg .r15 ∧
      st2a.core.readReg .rbp = parPtr ∧ st2a.core.readReg .r9 = q2 ∧
      st2a.core.readReg .r8  = st.core.readReg .r8 ∧
      st2a.core.readReg .rsp = st.core.readReg .rsp ∧
      (∀ base arr (P' : Nat → Prop), DisjointRanges bPtr buf.size base arr.size →
        MemArrayS st.core.memory base arr P' → MemArrayS st2a.core.memory base arr P') ∧
      (∀ base arr, DisjointRangesPL bPtr buf.size PB base arr.size →
        MemArray st.core.memory base arr → MemArray st2a.core.memory base arr) ∧
      (∀ addr v, DisjointRangesPL bPtr buf.size PB addr 1 →
        addr.toNat % 8 = 0 →
        st.core.memory.read64? addr = .ok v → st2a.core.memory.read64? addr = .ok v) := by
  have hnoB := hmB.noWrap; have hnoP := hmP.noWrap
  let w1 := pows[idx]'(by omega); let wq1 := pows[idx + 1]'(by omega)
  let y0 := add2Q q2 a0 a1; let y2 := mulShoup q w1 wq1 (d0 + d1)
  let c0 := (((st.core.setReg .rcx a0).setReg .r11 (a0 + q2)).setReg .r11 (a0 + q2 - a1))
  have hs0 : ∃ rip0 fl0, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .MR }, [.reg .rcx, .reg .r11]),
      ({ mn := .add, w := .w64, form := .MR }, [.reg .r11, .reg .r9]),
      ({ mn := .sub, w := .w64, form := .MR }, [.reg .r11, .reg .r10])] st =
      .ok { core := c0, rip := rip0, flags := fl0 } := by
    refine ⟨?_, ?_, ?_⟩; rotate_left; rotate_left
    step_seq exec_movRR .rcx .r11 _ _; rw [hr11]
    step_seq exec_addRR .r11 .r9 _ _
    rw [show (st.core.setReg .rcx a0).readReg .r11 = a0 by simp [readReg_setReg, hr11],
        show (st.core.setReg .rcx a0).readReg .r9 = q2 by simp [readReg_setReg, hr9]]
    step_seq exec_subRR .r11 .r10 _ _
    rw [show ((st.core.setReg .rcx a0).setReg .r11 (a0 + q2)).readReg .r11 = a0 + q2 by simp [readReg_setReg],
        show ((st.core.setReg .rcx a0).setReg .r11 (a0 + q2)).readReg .r10 = a1 by simp [readReg_setReg, hr10]]
    exact execScalarSeq_nil _
  obtain ⟨rip0, fl0, hs0⟩ := hs0
  obtain ⟨rip1, fl1, hs1⟩ := exec_add2Q_ops .rcx .r10 .r9 .r10 (by decide) (by decide) (by decide)
    { core := c0, rip := rip0, flags := fl0 }
  rw [show c0.readReg .r9 = q2 by simp [c0, readReg_setReg, hr9],
      show c0.readReg .rcx = a0 by simp [c0, readReg_setReg],
      show c0.readReg .r10 = a1 by simp [c0, readReg_setReg, hr10]] at hs1
  let c1 := (c0.setReg .r10 (a0 + a1 - q2)).setReg .rcx y0
  let m1 := st.core.memory.write64 (bPtr + UInt64.ofNat (8 * j0)) y0
  have hw1 := memWritableP_write64 hwB (bPtr + UInt64.ofNat (8 * j0)) y0
  have hmP1 : MemArrayS m1 pPtr pows PP := memArrayP_write64_disjoint hmP hnoB hmB.aligned hdisjBP (by omega) y0
  have hmPar1 : MemArray m1 parPtr #[q, q2, J, Jq, UInt64.ofNat step2] :=
    memArray_write64_disjointPL hmPar hnoB hmB.aligned hdisjBPar (by omega) hPB.1 y0
  let c2 := (((({ c1 with memory := m1 } : Core).setReg .r10 d0).setReg .r10 (d0 + q2)).setReg .r10 (d0 + q2 - d1)).setReg .rdx (d0 + d1)
  have hs2 : ∃ rip2 fl2, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0), .reg .rcx]),
      ({ mn := .mov, w := .w64, form := .MR }, [.reg .r10, .reg .rax]),
      ({ mn := .add, w := .w64, form := .MR }, [.reg .r10, .reg .r9]),
      ({ mn := .sub, w := .w64, form := .MR }, [.reg .r10, .reg .rdx]),
      ({ mn := .add, w := .w64, form := .MR }, [.reg .rdx, .reg .rax])]
      { core := c1, rip := rip1, flags := fl1 } =
      .ok { core := c2, rip := rip2, flags := fl2 } := by
    refine ⟨?_, ?_, ?_⟩; rotate_left; rotate_left
    step_seq exec_store64 _ .rcx m1 _ _ (by
      rw [mBase_eval, show c1.readReg .rdi = st.core.readReg .rdi by simp [c1, c0, readReg_setReg],
          hrdi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show c1.readReg .rcx = y0 by simp [c1, readReg_setReg]]
      exact write64?_of_writableP hnoB hwB (by omega) hPB.1)
    step_seq exec_movRR .r10 .rax _ _
    rw [show ({ c1 with memory := m1 } : Core).readReg .rax = d0 by simp [c1, c0, readReg_withMem, readReg_setReg, hrax]]
    step_seq exec_addRR .r10 .r9 _ _
    rw [show (({ c1 with memory := m1 } : Core).setReg .r10 d0).readReg .r10 = d0 by simp [readReg_setReg],
        show (({ c1 with memory := m1 } : Core).setReg .r10 d0).readReg .r9 = q2 by simp [c1, c0, readReg_withMem, readReg_setReg, hr9]]
    step_seq exec_subRR .r10 .rdx _ _
    rw [show ((({ c1 with memory := m1 } : Core).setReg .r10 d0).setReg .r10 (d0 + q2)).readReg .r10 = d0 + q2 by simp [readReg_setReg],
        show ((({ c1 with memory := m1 } : Core).setReg .r10 d0).setReg .r10 (d0 + q2)).readReg .rdx = d1 by simp [c1, c0, readReg_withMem, readReg_setReg, hrdx]]
    step_seq exec_addRR .rdx .rax _ _
    rw [show (((({ c1 with memory := m1 } : Core).setReg .r10 d0).setReg .r10 (d0 + q2)).setReg .r10 (d0 + q2 - d1)).readReg .rdx = d1 by
          simp [c1, c0, readReg_withMem, readReg_setReg, hrdx],
        show (((({ c1 with memory := m1 } : Core).setReg .r10 d0).setReg .r10 (d0 + q2)).setReg .r10 (d0 + q2 - d1)).readReg .rax = d0 by
          simp [c1, c0, readReg_withMem, readReg_setReg, hrax], UInt64.add_comm d1 d0]
    exact execScalarSeq_nil _
  obtain ⟨rip2, fl2, hs2⟩ := hs2
  obtain ⟨rip3, fl3, tv3, hs3⟩ := exec_mulShoup_mem_ops .rsi .rbp .rcx 0 8 0
    (by decide) (by decide) (by decide) w1 wq1 q { core := c2, rip := rip2, flags := fl2 }
    (by rw [mBase_eval, show c2.readReg .rsi = st.core.readReg .rsi by simp [c2, c1, c0, readReg_withMem, readReg_setReg],
            hrsi, show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb pPtr idx 1 (by omega)]
        exact read64?_of_memArrayS hmP1 (by omega) hPP.2)
    (by rw [mBase_eval, show c2.readReg .rbp = parPtr by simp [c2, c1, c0, readReg_withMem, readReg_setReg, hrbp],
            show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
        exact read64?_memArray_0 hmPar1 (by simp))
    (by rw [mBase_eval, show c2.readReg .rsi = st.core.readReg .rsi by simp [c2, c1, c0, readReg_withMem, readReg_setReg],
            hrsi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
        exact read64?_of_memArrayS hmP1 (by omega) hPP.1)
  rw [show c2.readReg .rdx = d0 + d1 by simp [c2, readReg_setReg]] at hs3
  let c3 := (c2.setReg .rcx tv3).setReg .rdx y2
  let m2 := m1.write64 (bPtr + UInt64.ofNat (8 * (j0 + m + m))) y2
  have hw2 := memWritableP_write64 hw1 (bPtr + UInt64.ofNat (8 * (j0 + m + m))) y2
  let c4 := ({ c3 with memory := m2 } : Core).setReg .rdx (d0 + q2 - d1)
  have hs4 : ∃ rip4, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .r13 0), .reg .rdx]),
      ({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .r10])]
      { core := c3, rip := rip3, flags := fl3 } = .ok { core := c4, rip := rip4, flags := fl3 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_store64 _ .rdx m2 _ _ (by
      rw [mBase_eval, show c3.readReg .r13 = st.core.readReg .r13 by simp [c3, c2, c1, c0, readReg_withMem, readReg_setReg],
          hr13, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show c3.readReg .rdx = y2 by simp [c3, readReg_setReg]]
      exact write64?_of_writableP hnoB hw1 (by omega) hPB.2)
    step_seq exec_movRR .rdx .r10 _ _
    rw [show ({ c3 with memory := m2 } : Core).readReg .r10 = d0 + q2 - d1 by simp [c3, c2, readReg_withMem, readReg_setReg]]
    exact execScalarSeq_nil _
  obtain ⟨rip4, hs4⟩ := hs4
  have hpart2a : execScalarSeq difR4_part2a st = .ok { core := c4, rip := rip4, flags := fl3 } := by
    unfold difR4_part2a
    exact execScalarSeq_append _ _ (execScalarSeq_append _ _ (execScalarSeq_append _ _
      (execScalarSeq_append _ _ hs0 hs1) hs2) hs3) hs4
  have hm2 : MemArrayS m2 bPtr ((buf.set j0 y0 (by omega)).set (j0 + m + m) y2 (by rw [Array.size_set]; omega)) PB :=
    memArrayP_write64 (memArrayP_write64 hmB (by omega) y0) (by rw [Array.size_set]; omega) y2
  refine ⟨_, hpart2a, hm2, hw2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg]
  · simp [c4, readReg_setReg]
  · simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg]
  · simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg]
  · simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg]
  · simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg]
  · simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg]
  · simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg]
  · simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg]
  · simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg, hrbp]
  · simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg, hr9]
  · simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg]
  · simp [c4, c3, c2, c1, c0, readReg_withMem, readReg_setReg]
  · intro base arr P' hdisjA hmA
    exact memArrayP_write64_disjoint (memArrayP_write64_disjoint hmA hnoB hmB.aligned hdisjA (by omega) y0)
      hnoB hmB.aligned hdisjA (by omega) y2
  · intro base arr hdisjA hmA
    exact memArray_write64_disjointPL (memArray_write64_disjointPL hmA hnoB hmB.aligned hdisjA (by omega) hPB.1 y0)
      hnoB hmB.aligned hdisjA (by omega) hPB.2 y2
  · intro addr v hd hal hr
    exact read64?_write64_disjointPL hnoB hmB.aligned hal hd (by omega) hPB.2
      (read64?_write64_disjointPL hnoB hmB.aligned hal hd (by omega) hPB.1 hr)

theorem exec_difR4_part2b {PB PP : Nat → Prop}
    (bPtr pPtr parPtr q q2 J Jq v1 v3 : Word) (buf pows : Array UInt64)
    (m j0 idx step2 : Nat)
    (hj : j0 + 3 * m < buf.size) (hp : 3 * idx + 1 < pows.size)
    (hPB : PB (j0 + m) ∧ PB (j0 + m + m + m))
    (hPP : PP (idx + idx) ∧ PP (idx + idx + 1) ∧ PP (idx + idx + idx) ∧ PP (idx + idx + idx + 1))
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRangesPL bPtr buf.size PB parPtr 5)
    (st : ByteEval.State)
    (hmB : MemArrayS st.core.memory bPtr buf PB) (hwB : MemWritableP st.core.memory bPtr buf.size PB)
    (hmP : MemArrayS st.core.memory pPtr pows PP)
    (hmPar : MemArray st.core.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2])
    (hr11 : st.core.readReg .r11 = v1) (hrdx : st.core.readReg .rdx = v3)
    (hr12 : st.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j0 + m)))
    (hr14 : st.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j0 + m + m + m)))
    (hrbx : st.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (idx + idx)))
    (hr15 : st.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (idx + idx + idx)))
    (hrbp : st.core.readReg .rbp = parPtr) (hr9 : st.core.readReg .r9 = q2) :
    let w2 := pows[idx + idx]'(by omega); let wq2 := pows[idx + idx + 1]'(by omega)
    let w3 := pows[idx + idx + idx]'(by omega); let wq3 := pows[idx + idx + idx + 1]'(by omega)
    let y3 := mulShoup q w3 wq3 v3
    let y1 := mulShoup q w2 wq2 v1
    let b2 := (buf.set (j0 + m + m + m) y3 (by omega)).set (j0 + m) y1 (by rw [Array.size_set]; omega)
    ∃ st2b, execScalarSeq difR4_part2b st = .ok st2b ∧
      MemArrayS st2b.core.memory bPtr b2 PB ∧
      MemWritableP st2b.core.memory bPtr buf.size PB ∧
      st2b.core.readReg .rdi = st.core.readReg .rdi ∧
      st2b.core.readReg .r12 = st.core.readReg .r12 ∧
      st2b.core.readReg .r13 = st.core.readReg .r13 ∧
      st2b.core.readReg .r14 = st.core.readReg .r14 ∧
      st2b.core.readReg .rsi = st.core.readReg .rsi ∧
      st2b.core.readReg .rbx = st.core.readReg .rbx ∧
      st2b.core.readReg .r15 = st.core.readReg .r15 ∧
      st2b.core.readReg .rbp = parPtr ∧ st2b.core.readReg .r9 = q2 ∧
      st2b.core.readReg .r8  = st.core.readReg .r8 ∧
      st2b.core.readReg .rsp = st.core.readReg .rsp ∧
      (∀ base arr (P' : Nat → Prop), DisjointRanges bPtr buf.size base arr.size →
        MemArrayS st.core.memory base arr P' → MemArrayS st2b.core.memory base arr P') ∧
      (∀ base arr, DisjointRangesPL bPtr buf.size PB base arr.size →
        MemArray st.core.memory base arr → MemArray st2b.core.memory base arr) ∧
      (∀ addr v, DisjointRangesPL bPtr buf.size PB addr 1 →
        addr.toNat % 8 = 0 →
        st.core.memory.read64? addr = .ok v → st2b.core.memory.read64? addr = .ok v) := by
  have hnoB := hmB.noWrap; have hnoP := hmP.noWrap
  let w2 := pows[idx + idx]'(by omega); let wq2 := pows[idx + idx + 1]'(by omega)
  let w3 := pows[idx + idx + idx]'(by omega); let wq3 := pows[idx + idx + idx + 1]'(by omega)
  let y3 := mulShoup q w3 wq3 v3; let y1 := mulShoup q w2 wq2 v1
  obtain ⟨rip5, fl5, tv5, hs5⟩ := exec_mulShoup_mem_ops .r15 .rbp .rcx 0 8 0
    (by decide) (by decide) (by decide) w3 wq3 q st
    (by rw [mBase_eval, hr15, show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl,
            addr_add_limb pPtr (idx + idx + idx) 1 (by omega)]
        exact read64?_of_memArrayS hmP (by omega) hPP.2.2.2)
    (by rw [mBase_eval, hrbp, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
        exact read64?_memArray_0 hmPar (by simp))
    (by rw [mBase_eval, hr15, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
        exact read64?_of_memArrayS hmP (by omega) hPP.2.2.1)
  rw [hrdx] at hs5
  let c5 := (st.core.setReg .rcx tv5).setReg .rdx y3
  let m3 := st.core.memory.write64 (bPtr + UInt64.ofNat (8 * (j0 + m + m + m))) y3
  have hw3 := memWritableP_write64 hwB (bPtr + UInt64.ofNat (8 * (j0 + m + m + m))) y3
  have hmP3 : MemArrayS m3 pPtr pows PP := memArrayP_write64_disjoint hmP hnoB hmB.aligned hdisjBP (by omega) y3
  have hmPar3 : MemArray m3 parPtr #[q, q2, J, Jq, UInt64.ofNat step2] :=
    memArray_write64_disjointPL hmPar hnoB hmB.aligned hdisjBPar (by omega) hPB.2 y3
  let c6 := ({ c5 with memory := m3 } : Core).setReg .rdx v1
  have hs6 : ∃ rip6, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .r14 0), .reg .rdx]),
      ({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .r11])]
      { core := c5, rip := rip5, flags := fl5 } = .ok { core := c6, rip := rip6, flags := fl5 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_store64 _ .rdx m3 _ _ (by
      rw [mBase_eval, show c5.readReg .r14 = st.core.readReg .r14 by simp [c5, readReg_setReg],
          hr14, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show c5.readReg .rdx = y3 by simp [c5, readReg_setReg]]
      exact write64?_of_writableP hnoB hwB (by omega) hPB.2)
    step_seq exec_movRR .rdx .r11 _ _
    rw [show ({ c5 with memory := m3 } : Core).readReg .r11 = v1 by simp [c5, readReg_withMem, readReg_setReg, hr11]]
    exact execScalarSeq_nil _
  obtain ⟨rip6, hs6⟩ := hs6
  obtain ⟨rip7, fl7, tv7, hs7⟩ := exec_mulShoup_mem_ops .rbx .rbp .rcx 0 8 0
    (by decide) (by decide) (by decide) w2 wq2 q { core := c6, rip := rip6, flags := fl5 }
    (by rw [mBase_eval, show c6.readReg .rbx = st.core.readReg .rbx by simp [c6, c5, readReg_withMem, readReg_setReg],
            hrbx, show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb pPtr (idx + idx) 1 (by omega)]
        exact read64?_of_memArrayS hmP3 (by omega) hPP.2.1)
    (by rw [mBase_eval, show c6.readReg .rbp = parPtr by simp [c6, c5, readReg_withMem, readReg_setReg, hrbp],
            show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
        exact read64?_memArray_0 hmPar3 (by simp))
    (by rw [mBase_eval, show c6.readReg .rbx = st.core.readReg .rbx by simp [c6, c5, readReg_withMem, readReg_setReg],
            hrbx, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
        exact read64?_of_memArrayS hmP3 (by omega) hPP.1)
  rw [show c6.readReg .rdx = v1 by simp [c6, readReg_setReg]] at hs7
  let c7 := (c6.setReg .rcx tv7).setReg .rdx y1
  let m4 := m3.write64 (bPtr + UInt64.ofNat (8 * (j0 + m))) y1
  have hw4 := memWritableP_write64 hw3 (bPtr + UInt64.ofNat (8 * (j0 + m))) y1
  have hs8 : ∃ rip8, execScalarSeq [({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .r12 0), .reg .rdx])]
      { core := c7, rip := rip7, flags := fl7 } =
      .ok { core := { c7 with memory := m4 }, rip := rip8, flags := fl7 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_store64 _ .rdx m4 _ _ (by
      rw [mBase_eval, show c7.readReg .r12 = st.core.readReg .r12 by simp [c7, c6, c5, readReg_withMem, readReg_setReg],
          hr12, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show c7.readReg .rdx = y1 by simp [c7, readReg_setReg]]
      exact write64?_of_writableP hnoB hw3 (by omega) hPB.1)
    exact execScalarSeq_nil _
  obtain ⟨rip8, hs8⟩ := hs8
  have hpart2b : execScalarSeq difR4_part2b st = .ok { core := { c7 with memory := m4 }, rip := rip8, flags := fl7 } := by
    unfold difR4_part2b
    exact execScalarSeq_append _ _ (execScalarSeq_append _ _ (execScalarSeq_append _ _ hs5 hs6) hs7) hs8
  have hm4 : MemArrayS m4 bPtr ((buf.set (j0 + m + m + m) y3 (by omega)).set (j0 + m) y1 (by rw [Array.size_set]; omega)) PB :=
    memArrayP_write64 (memArrayP_write64 hmB (by omega) y3) (by rw [Array.size_set]; omega) y1
  refine ⟨_, hpart2b, hm4, hw4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c7, c6, c5, readReg_withMem, readReg_setReg]
  · simp [c7, c6, c5, readReg_withMem, readReg_setReg]
  · simp [c7, c6, c5, readReg_withMem, readReg_setReg]
  · simp [c7, c6, c5, readReg_withMem, readReg_setReg]
  · simp [c7, c6, c5, readReg_withMem, readReg_setReg]
  · simp [c7, c6, c5, readReg_withMem, readReg_setReg]
  · simp [c7, c6, c5, readReg_withMem, readReg_setReg]
  · simp [c7, c6, c5, readReg_withMem, readReg_setReg, hrbp]
  · simp [c7, c6, c5, readReg_withMem, readReg_setReg, hr9]
  · simp [c7, c6, c5, readReg_withMem, readReg_setReg]
  · simp [c7, c6, c5, readReg_withMem, readReg_setReg]
  · intro base arr P' hdisjA hmA
    exact memArrayP_write64_disjoint (memArrayP_write64_disjoint hmA hnoB hmB.aligned hdisjA (by omega) y3)
      hnoB hmB.aligned hdisjA (by omega) y1
  · intro base arr hdisjA hmA
    exact memArray_write64_disjointPL (memArray_write64_disjointPL hmA hnoB hmB.aligned hdisjA (by omega) hPB.2 y3)
      hnoB hmB.aligned hdisjA (by omega) hPB.1 y1
  · intro addr v hd hal hr
    exact read64?_write64_disjointPL hnoB hmB.aligned hal hd (by omega) hPB.1
      (read64?_write64_disjointPL hnoB hmB.aligned hal hd (by omega) hPB.2 hr)

theorem exec_difR4_part2 {PB PP : Nat → Prop}
    (bPtr pPtr parPtr q q2 J Jq a0 a1 d0 d1 : Word) (buf pows : Array UInt64)
    (m j0 idx step2 : Nat) (hmPos : 1 ≤ m)
    (hj : j0 + 3 * m < buf.size) (hp : 3 * idx + 1 < pows.size)
    (hPB : PB j0 ∧ PB (j0 + m) ∧ PB (j0 + m + m) ∧ PB (j0 + m + m + m))
    (hPP : PP idx ∧ PP (idx + 1) ∧ PP (idx + idx) ∧ PP (idx + idx + 1) ∧ PP (idx + idx + idx) ∧ PP (idx + idx + idx + 1))
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRangesPL bPtr buf.size PB parPtr 5)
    (st : ByteEval.State)
    (hmB : MemArrayS st.core.memory bPtr buf PB) (hwB : MemWritableP st.core.memory bPtr buf.size PB)
    (hmP : MemArrayS st.core.memory pPtr pows PP)
    (hmPar : MemArray st.core.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2])
    (hr11 : st.core.readReg .r11 = a0) (hr10 : st.core.readReg .r10 = a1)
    (hrax : st.core.readReg .rax = d0) (hrdx : st.core.readReg .rdx = d1)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hr12 : st.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j0 + m)))
    (hr13 : st.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j0 + m + m)))
    (hr14 : st.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j0 + m + m + m)))
    (hrsi : st.core.readReg .rsi = pPtr + UInt64.ofNat (8 * idx))
    (hrbx : st.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (idx + idx)))
    (hr15 : st.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (idx + idx + idx)))
    (hrbp : st.core.readReg .rbp = parPtr) (hr9 : st.core.readReg .r9 = q2) :
    let w1 := pows[idx]'(by omega); let wq1 := pows[idx + 1]'(by omega)
    let w2 := pows[idx + idx]'(by omega); let wq2 := pows[idx + idx + 1]'(by omega)
    let w3 := pows[idx + idx + idx]'(by omega); let wq3 := pows[idx + idx + idx + 1]'(by omega)
    let y0 := add2Q q2 a0 a1
    let y1 := mulShoup q w2 wq2 (a0 + q2 - a1)
    let y2 := mulShoup q w1 wq1 (d0 + d1)
    let y3 := mulShoup q w3 wq3 (d0 + q2 - d1)
    let b4 := ((((buf.set j0 y0 (by omega))
        |>.set (j0 + m) y1 (by rw [Array.size_set]; omega))
        |>.set (j0 + m + m) y2 (by rw [Array.size_set, Array.size_set]; omega))
        |>.set (j0 + m + m + m) y3 (by rw [Array.size_set, Array.size_set, Array.size_set]; omega))
    ∃ st2, execScalarSeq difR4_part2 st = .ok st2 ∧
      MemArrayS st2.core.memory bPtr b4 PB ∧
      MemWritableP st2.core.memory bPtr buf.size PB ∧
      MemArrayS st2.core.memory pPtr pows PP ∧
      MemArray st2.core.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2] ∧
      st2.core.readReg .rdi = st.core.readReg .rdi ∧
      st2.core.readReg .r12 = st.core.readReg .r12 ∧
      st2.core.readReg .r13 = st.core.readReg .r13 ∧
      st2.core.readReg .r14 = st.core.readReg .r14 ∧
      st2.core.readReg .rsi = st.core.readReg .rsi ∧
      st2.core.readReg .rbx = st.core.readReg .rbx ∧
      st2.core.readReg .r15 = st.core.readReg .r15 ∧
      st2.core.readReg .rbp = parPtr ∧ st2.core.readReg .r9 = q2 ∧
      st2.core.readReg .r8  = st.core.readReg .r8 ∧
      st2.core.readReg .rsp = st.core.readReg .rsp ∧
      (∀ base arr, DisjointRangesPL bPtr buf.size PB base arr.size →
        MemArray st.core.memory base arr → MemArray st2.core.memory base arr) ∧
      (∀ addr v, DisjointRangesPL bPtr buf.size PB addr 1 →
        addr.toNat % 8 = 0 →
        st.core.memory.read64? addr = .ok v → st2.core.memory.read64? addr = .ok v) := by
  obtain ⟨stA, hsA, hmBA, hwBA, hr11A, hrdxA, hrdiA, hr12A, hr13A, hr14A, hrsiA, hrbxA, hr15A, hrbpA, hr9A, hr8A, hrspA, hmpSA, hmpA, hothA⟩ :=
    exec_difR4_part2a bPtr pPtr parPtr q q2 J Jq a0 a1 d0 d1 buf pows m j0 idx step2 hj hp
      ⟨hPB.1, hPB.2.2.1⟩ ⟨hPP.1, hPP.2.1⟩ hdisjBP hdisjBPar
      st hmB hwB hmP hmPar hr11 hr10 hrax hrdx hrdi hr13 hrsi hrbp hr9
  have hszA : ((buf.set j0 (add2Q q2 a0 a1) (by omega)).set (j0 + m + m) (mulShoup q (pows[idx]'(by omega)) (pows[idx + 1]'(by omega)) (d0 + d1)) (by rw [Array.size_set]; omega)).size = buf.size := by
    simp
  have hmPA := hmpSA pPtr pows PP hdisjBP hmP
  have hmParA := hmpA parPtr #[q, q2, J, Jq, UInt64.ofNat step2] hdisjBPar hmPar
  obtain ⟨stB, hsB, hmBB, hwBB, hrdiB, hr12B, hr13B, hr14B, hrsiB, hrbxB, hr15B, hrbpB, hr9B, hr8B, hrspB, hmpSB, hmpB, hothB⟩ :=
    exec_difR4_part2b bPtr pPtr parPtr q q2 J Jq (a0 + q2 - a1) (d0 + q2 - d1) _ pows m j0 idx step2
      (by rw [hszA]; exact hj) hp ⟨hPB.2.1, hPB.2.2.2⟩ ⟨hPP.2.2.1, hPP.2.2.2.1, hPP.2.2.2.2.1, hPP.2.2.2.2.2⟩
      (by rw [hszA]; exact hdisjBP) (by rw [hszA]; exact hdisjBPar)
      stA hmBA (by rw [hszA]; exact hwBA) hmPA hmParA hr11A hrdxA
      (hr12A.trans hr12) (hr14A.trans hr14) (hrbxA.trans hrbx) (hr15A.trans hr15) hrbpA hr9A
  rw [array_set4_perm_0231 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hmBB
  have hmpAll : ∀ base arr, DisjointRangesPL bPtr buf.size PB base arr.size →
      MemArray st.core.memory base arr → MemArray stB.core.memory base arr := fun base arr hd hmA =>
    hmpB base arr (by rw [hszA]; exact hd) (hmpA base arr hd hmA)
  refine ⟨stB, execScalarSeq_append difR4_part2a difR4_part2b hsA hsB,
    hmBB, by rw [← hszA]; exact hwBB,
    hmpSB pPtr pows PP (by rw [hszA]; exact hdisjBP) hmPA,
    hmpAll parPtr #[q, q2, J, Jq, UInt64.ofNat step2] hdisjBPar hmPar,
    hrdiB.trans hrdiA, hr12B.trans hr12A, hr13B.trans hr13A, hr14B.trans hr14A,
    hrsiB.trans hrsiA, hrbxB.trans hrbxA, hr15B.trans hr15A, hrbpB, hr9B,
    hr8B.trans hr8A, hrspB.trans hrspA, hmpAll,
    fun addr v hd hal hr => hothB addr v (by rw [hszA]; exact hd) hal (hothA addr v hd hal hr)⟩

theorem exec_difR4_part3
    (bPtr pPtr parPtr q q2 J Jq : Word) (m j0 idx step2 cnt : Nat) (hcnt : 1 ≤ cnt)
    (hbNo : 8 * (j0 + 3 * m + 1) < 2 ^ 64) (hpNo : 8 * (3 * (idx + step2)) < 2 ^ 64)
    (st : ByteEval.State)
    (hmPar : MemArray st.core.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2])
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hr12 : st.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j0 + m)))
    (hr13 : st.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j0 + m + m)))
    (hr14 : st.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j0 + m + m + m)))
    (hrsi : st.core.readReg .rsi = pPtr + UInt64.ofNat (8 * idx))
    (hrbx : st.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (idx + idx)))
    (hr15 : st.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (idx + idx + idx)))
    (hrbp : st.core.readReg .rbp = parPtr) (hr9 : st.core.readReg .r9 = q2)
    (hr8  : st.core.readReg .r8  = UInt64.ofNat cnt) :
    ∃ st3, execScalarSeq difR4_part3 st = .ok st3 ∧
      st3.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      st3.core.memory = st.core.memory ∧
      st3.core.readReg .rdi = bPtr + UInt64.ofNat (8 * (j0 + 1)) ∧
      st3.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j0 + 1 + m)) ∧
      st3.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j0 + 1 + m + m)) ∧
      st3.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j0 + 1 + m + m + m)) ∧
      st3.core.readReg .rsi = pPtr + UInt64.ofNat (8 * (idx + step2)) ∧
      st3.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (idx + step2 + (idx + step2))) ∧
      st3.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (idx + step2 + (idx + step2) + (idx + step2))) ∧
      st3.core.readReg .rbp = parPtr ∧ st3.core.readReg .r9 = q2 ∧
      st3.core.readReg .r8  = UInt64.ofNat (cnt - 1) ∧
      st3.core.readReg .rsp = st.core.readReg .rsp := by
  have hs8 := u64_ofNat_shl3 step2 (by omega)
  let s := UInt64.ofNat (8 * step2)
  let p1' := pPtr + UInt64.ofNat (8 * (idx + step2))
  let p2a := pPtr + UInt64.ofNat (8 * (idx + idx + step2))
  let p2' := pPtr + UInt64.ofNat (8 * (idx + step2 + (idx + step2)))
  let p3a := pPtr + UInt64.ofNat (8 * (idx + idx + idx + step2))
  let p3b := pPtr + UInt64.ofNat (8 * (idx + idx + idx + step2 + step2))
  let p3' := pPtr + UInt64.ofNat (8 * (idx + step2 + (idx + step2) + (idx + step2)))
  let c0 := (st.core.setReg .rax (UInt64.ofNat step2)).setReg .rax s
  let c1 := (((((c0.setReg .rsi p1').setReg .rbx p2a).setReg .rbx p2').setReg .r15 p3a).setReg .r15 p3b).setReg .r15 p3'
  let c2 := ((((c1.setReg .rdi (bPtr + UInt64.ofNat (8 * (j0 + 1))))
      |>.setReg .r12 (bPtr + UInt64.ofNat (8 * (j0 + 1 + m))))
      |>.setReg .r13 (bPtr + UInt64.ofNat (8 * (j0 + 1 + m + m))))
      |>.setReg .r14 (bPtr + UInt64.ofNat (8 * (j0 + 1 + m + m + m))))
      |>.setReg .r8  (UInt64.ofNat cnt - 1)
  have hseq : ∃ rip3 cf3, execScalarSeq difR4_part3 st =
      .ok { core := c2, rip := rip3,
            flags := { carry := cf3,
                       zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero,
                       sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign,
                       overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    refine ⟨?_, ?_, ?_⟩; rotate_left; rotate_left
    unfold difR4_part3
    step_seq exec_load64 .rax _ (UInt64.ofNat step2) _ _ (by
      rw [mBase_eval, hrbp, show signExtend32 (32 : Int32).toUInt32 = UInt64.ofNat (8 * 4) from rfl]
      exact read64?_of_memArray hmPar (by simp))
    step_seq exec_shlImm .rax 3 _ _ (by decide)
    rw [show (st.core.setReg .rax (UInt64.ofNat step2)).readReg .rax = UInt64.ofNat step2 by simp [readReg_setReg], hs8]
    step_seq exec_addRR .rsi .rax _ _
    rw [show c0.readReg .rsi = pPtr + UInt64.ofNat (8 * idx) by simp [c0, readReg_setReg, hrsi],
        show c0.readReg .rax = s by simp [c0, readReg_setReg], addr_add_limb pPtr idx step2 (by omega)]
    step_seq exec_addRR .rbx .rax _ _
    rw [show (c0.setReg .rsi p1').readReg .rbx = pPtr + UInt64.ofNat (8 * (idx + idx)) by simp [c0, readReg_setReg, hrbx],
        show (c0.setReg .rsi p1').readReg .rax = s by simp [c0, readReg_setReg], addr_add_limb pPtr (idx + idx) step2 (by omega)]
    step_seq exec_addRR .rbx .rax _ _
    rw [show ((c0.setReg .rsi p1').setReg .rbx p2a).readReg .rbx = p2a by simp [readReg_setReg],
        show ((c0.setReg .rsi p1').setReg .rbx p2a).readReg .rax = s by simp [c0, readReg_setReg],
        addr_add_limb pPtr (idx + idx + step2) step2 (by omega),
        show idx + idx + step2 + step2 = idx + step2 + (idx + step2) by omega]
    step_seq exec_addRR .r15 .rax _ _
    rw [show (((c0.setReg .rsi p1').setReg .rbx p2a).setReg .rbx p2').readReg .r15 = pPtr + UInt64.ofNat (8 * (idx + idx + idx)) by
          simp [c0, readReg_setReg, hr15],
        show (((c0.setReg .rsi p1').setReg .rbx p2a).setReg .rbx p2').readReg .rax = s by simp [c0, readReg_setReg],
        addr_add_limb pPtr (idx + idx + idx) step2 (by omega)]
    step_seq exec_addRR .r15 .rax _ _
    rw [show ((((c0.setReg .rsi p1').setReg .rbx p2a).setReg .rbx p2').setReg .r15 p3a).readReg .r15 = p3a by simp [readReg_setReg],
        show ((((c0.setReg .rsi p1').setReg .rbx p2a).setReg .rbx p2').setReg .r15 p3a).readReg .rax = s by simp [c0, readReg_setReg],
        addr_add_limb pPtr (idx + idx + idx + step2) step2 (by omega)]
    step_seq exec_addRR .r15 .rax _ _
    rw [show (((((c0.setReg .rsi p1').setReg .rbx p2a).setReg .rbx p2').setReg .r15 p3a).setReg .r15 p3b).readReg .r15 = p3b by simp [readReg_setReg],
        show (((((c0.setReg .rsi p1').setReg .rbx p2a).setReg .rbx p2').setReg .r15 p3a).setReg .r15 p3b).readReg .rax = s by simp [c0, readReg_setReg],
        addr_add_limb pPtr (idx + idx + idx + step2 + step2) step2 (by omega),
        show idx + idx + idx + step2 + step2 + step2 = idx + step2 + (idx + step2) + (idx + step2) by omega]
    step_seq exec_lea64 .rdi _ _ _
    rw [show (Asm.mBase .rdi 8).eval c1 = bPtr + UInt64.ofNat (8 * (j0 + 1)) by
      rw [mBase_eval, show c1.readReg .rdi = st.core.readReg .rdi by simp [c1, c0, readReg_setReg], hrdi,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr j0 1 (by omega)]]
    step_seq exec_lea64 .r12 _ _ _
    rw [show (Asm.mBase .r12 8).eval (c1.setReg .rdi (bPtr + UInt64.ofNat (8 * (j0 + 1)))) = bPtr + UInt64.ofNat (8 * (j0 + 1 + m)) by
      rw [mBase_eval, show (c1.setReg .rdi _).readReg .r12 = st.core.readReg .r12 by simp [c1, c0, readReg_setReg], hr12,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr (j0 + m) 1 (by omega),
          show j0 + m + 1 = j0 + 1 + m by omega]]
    step_seq exec_lea64 .r13 _ _ _
    rw [show (Asm.mBase .r13 8).eval ((c1.setReg .rdi _).setReg .r12 _) = bPtr + UInt64.ofNat (8 * (j0 + 1 + m + m)) by
      rw [mBase_eval, show ((c1.setReg .rdi _).setReg .r12 _).readReg .r13 = st.core.readReg .r13 by simp [c1, c0, readReg_setReg], hr13,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr (j0 + m + m) 1 (by omega),
          show j0 + m + m + 1 = j0 + 1 + m + m by omega]]
    step_seq exec_lea64 .r14 _ _ _
    rw [show (Asm.mBase .r14 8).eval (((c1.setReg .rdi _).setReg .r12 _).setReg .r13 _) = bPtr + UInt64.ofNat (8 * (j0 + 1 + m + m + m)) by
      rw [mBase_eval, show (((c1.setReg .rdi _).setReg .r12 _).setReg .r13 _).readReg .r14 = st.core.readReg .r14 by simp [c1, c0, readReg_setReg], hr14,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr (j0 + m + m + m) 1 (by omega),
          show j0 + m + m + m + 1 = j0 + 1 + m + m + m by omega]]
    step_seq exec_dec64 .r8 _ _
    rw [show ((((c1.setReg .rdi _).setReg .r12 _).setReg .r13 _).setReg .r14 _).readReg .r8 = UInt64.ofNat cnt by
          simp [c1, c0, readReg_setReg, hr8]]
    exact execScalarSeq_nil _
  obtain ⟨rip3, cf3, hseq⟩ := hseq
  have hsub := u64_ofNat_sub1 hcnt
  refine ⟨_, hseq, by rw [aluFlags_sub_w64_zero, hsub], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c2, readReg_setReg]
  · simp [c2, readReg_setReg]
  · simp [c2, readReg_setReg]
  · simp [c2, readReg_setReg]
  · simp [c2, c1, readReg_setReg, p1']
  · simp [c2, c1, readReg_setReg, p2']
  · simp [c2, c1, readReg_setReg, p3']
  · simp [c2, c1, c0, readReg_setReg, hrbp]
  · simp [c2, c1, c0, readReg_setReg, hr9]
  · simp [c2, readReg_setReg, hsub]
  · simp [c2, c1, c0, readReg_setReg]

/-- Body execution theorem for `ixmp_ntt_dif_r4_scalar` stopping at `difR4Kernel.offRet` (no `hret`). -/
theorem ixmp_ntt_dif_r4_scalar_body {PB PP : Nat → Prop}
    (textBase bPtr pPtr parPtr q q2 J Jq : Word)
    (buf pows stkInit : Array UInt64) (m j0 idx0 step2 rem0 : Nat)
    (hmPos : 1 ≤ m) (hs2 : 2 ≤ step2)
    (hb : j0 + 3 * m + rem0 ≤ buf.size)
    (hp : 3 * (idx0 + rem0 * step2) ≤ pows.size) (hszStk : stkInit.size = 6)
    (hPB : ∀ t < rem0, PB (j0 + t) ∧ PB (j0 + t + m) ∧ PB (j0 + t + m + m) ∧ PB (j0 + t + m + m + m))
    (hPP : ∀ t < rem0, let i := idx0 + t * step2;
      PP i ∧ PP (i + 1) ∧ PP (i + i) ∧ PP (i + i + 1) ∧ PP (i + i + i) ∧ PP (i + i + i + 1))
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRangesPL bPtr buf.size PB parPtr 5)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hmB : MemArrayS st0.core.memory bPtr buf PB) (hwB : MemWritableP st0.core.memory bPtr buf.size PB)
    (hmP : MemArrayS st0.core.memory pPtr pows PP)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRangesPL bPtr buf.size PB (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRangesPL pPtr pows.size PP (st0.core.readReg .rsp - 48) 6)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 5) :
    ∃ (fuel : Nat) (stR : ByteEval.State),
      ByteEval.run ixmp_ntt_dif_r4_scalar_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat difR4Kernel.offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      MemArrayS stR.core.memory bPtr (difFwdR4Inner q q2 J Jq buf pows m j0 idx0 step2 rem0 hs2 hb hp) PB ∧
      MemArrayS stR.core.memory pPtr pows PP ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stR.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
  have hnoB := hmB.noWrap; have hnoP := hmP.noWrap
  have hremLt : rem0 < 2 ^ 64 := by omega
  let rsp0 := st0.core.readReg .rsp; let stkBase := rsp0 - 48
  have hrspLo' : 48 ≤ rsp0.toNat := hrspLo
  have hrspAl' : rsp0.toNat % 8 = 0 := hrspAl
  have hrspNo' : rsp0.toNat + 8 ≤ 2 ^ 64 := hrspNo
  have hstkToNat : stkBase.toNat = rsp0.toNat - 48 := by
    simpa only [stkBase, show (48 : UInt64) = UInt64.ofNat 48 from rfl] using sub_u64_exact rsp0 48 hrspLo'
  have hdisjStkB' : DisjointRangesPL bPtr buf.size PB stkBase 7 := hdisjStkB
  have hdisjBStk6 : DisjointRangesPL bPtr buf.size PB stkBase 6 := by
    intro i hi hp; rcases hdisjStkB' i hi hp with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hdisjRet : DisjointRangesPL bPtr buf.size PB rsp0 1 := by
    intro i hi hp; rcases hdisjStkB' i hi hp with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  let saved : Array UInt64 :=
    #[st0.core.readReg .r15, st0.core.readReg .r14, st0.core.readReg .r13,
      st0.core.readReg .r12, st0.core.readReg .rbp, st0.core.readReg .rbx]
  let params : Array UInt64 := #[q, q2, J, Jq, UInt64.ofNat step2]
  let Inv : Nat → Core → Prop := fun r core =>
    let j := j0 + (rem0 - r)
    let idx := idx0 + (rem0 - r) * step2
    ∃ (bufCur : Array UInt64) (hb' : j + 3 * m + r ≤ bufCur.size) (hp' : 3 * (idx + r * step2) ≤ pows.size),
      bufCur.size = buf.size ∧
      difFwdR4Inner q q2 J Jq bufCur pows m j idx step2 r hs2 hb' hp' =
        difFwdR4Inner q q2 J Jq buf pows m j0 idx0 step2 rem0 hs2 hb hp ∧
      MemArrayS core.memory bPtr bufCur PB ∧ MemWritableP core.memory bPtr buf.size PB ∧
      MemArrayS core.memory pPtr pows PP ∧ MemArray core.memory parPtr params ∧
      MemArray core.memory stkBase saved ∧
      core.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + m)) ∧
      core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + m + m)) ∧
      core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + m + m + m)) ∧
      core.readReg .rsi = pPtr + UInt64.ofNat (8 * idx) ∧
      core.readReg .rbx = pPtr + UInt64.ofNat (8 * (idx + idx)) ∧
      core.readReg .r15 = pPtr + UInt64.ofNat (8 * (idx + idx + idx)) ∧
      core.readReg .rbp = parPtr ∧ core.readReg .r9 = q2 ∧ core.readReg .r8 = UInt64.ofNat r ∧
      core.readReg .rsp = stkBase ∧
      (∀ retV, st0.core.memory.read64? rsp0 = .ok retV → core.memory.read64? rsp0 = .ok retV)
  let Post : Core → Prop := fun core =>
    core.readReg .rsp = rsp0 ∧ CalleeSavedPreserved st0.core core ∧
    MemArrayS core.memory bPtr (difFwdR4Inner q q2 J Jq buf pows m j0 idx0 step2 rem0 hs2 hb hp) PB ∧
    MemArrayS core.memory pPtr pows PP ∧
    (∀ retV, st0.core.memory.read64? rsp0 = .ok retV → core.memory.read64? rsp0 = .ok retV)
  exact difR4Kernel.run_body_spec difR4_valid difR4_linE difR4_linB difR4_linD difR4_lenE difR4_lenB difR4_lenD
      textBase st0 rem0 hrip0 hremLt Inv Post
      (by
        obtain ⟨ripP, mP, hseqP, hmStkP, hothP, hmArrP, _, hmArrSP, hwArrPP⟩ :=
          exec_push6_ops_S stkInit st0 hszStk hrspLo hrspAl hrspNo hmStk hwStk
        let stP : ByteEval.State := { st0 with core := { st0.core.setReg .rsp stkBase with memory := mP }, rip := ripP }
        have hmParP : MemArray stP.core.memory parPtr params := hmArrP parPtr params hdisjStkPar hmPar
        obtain ⟨stE, hseqS, hzfS, hmemS, hrdiE, hr12E, hr13E, hr14E, hrsiE, hrbxE, hr15E, hrbpE, hr9E, hr8E, hrspE⟩ :=
          exec_difR4_setup bPtr pPtr parPtr q q2 J Jq m j0 idx0 step2 rem0 (by omega) (by omega) stP hmParP
            (by simp [stP, readReg_withMem, readReg_setReg, hrdi])
            (by simp [stP, readReg_withMem, readReg_setReg, hrsi])
            (by simp [stP, readReg_withMem, readReg_setReg, hrdx])
            (by simp [stP, readReg_withMem, readReg_setReg, hrcx])
            (by simp [stP, readReg_withMem, readReg_setReg, hr8])
            (by simp [stP, readReg_withMem, readReg_setReg, hr9])
        refine ⟨stE, execScalarSeq_append push6_ops difR4_setup hseqP hseqS, hzfS,
          buf, by simpa using hb, by simpa using hp, rfl, by simp,
          by rw [hmemS]; exact hmArrSP bPtr buf PB hdisjBStk6 hmB,
          by rw [hmemS]; exact hwArrPP bPtr buf.size PB hwB,
          by rw [hmemS]; exact hmArrSP pPtr pows PP hdisjStkP hmP,
          by rw [hmemS]; exact hmParP, by rw [hmemS]; exact hmStkP,
          by simpa using hrdiE, by simpa using hr12E, by simpa using hr13E, by simpa using hr14E,
          by simpa using hrsiE, by simpa using hrbxE, by simpa using hr15E,
          hrbpE, hr9E, hr8E, by rw [hrspE]; simp [stP, readReg_withMem, readReg_setReg],
          fun retV hrv => by rw [hmemS]; exact hothP rsp0 retV (Or.inl (by change stkBase.toNat + 8 * 6 ≤ rsp0.toNat; omega)) hrspAl' hrspNo' hrv⟩)
      (by
        intro r st hrle hinv
        obtain ⟨bufCur, hb', hp', hszC, heq, hmBC, hwBC, hmPC, hmParC, hmStkC,
                hrdiC, hr12C, hr13C, hr14C, hrsiC, hrbxC, hr15C, hrbpC, hr9C, hr8C, hrspC, hretC⟩ := hinv
        let j := j0 + (rem0 - (r + 1))
        let idx := idx0 + (rem0 - (r + 1)) * step2
        have hstepMul : (r + 1) * step2 = r * step2 + step2 := Nat.succ_mul r step2
        have hPBt := hPB (rem0 - (r + 1)) (by omega)
        have hPPt := hPP (rem0 - (r + 1)) (by omega)
        obtain ⟨st1, hs1, hmem1, hr11_1, hrax_1, hr10_1, hrdx_1, hrdi1, hr12_1, hr13_1, hr14_1,
                hrsi1, hrbx1, hr15_1, hrbp1, hr9_1, hr8_1, hrsp1⟩ :=
          exec_difR4_part1 bPtr parPtr q q2 J Jq bufCur m j step2 (by omega) hPBt st hmBC hmParC
            hrdiC hr12C hr13C hr14C hrbpC hr9C
        obtain ⟨st2, hs2', hmB2, hwB2, hmP2, hmPar2, hrdi2, hr12_2, hr13_2, hr14_2,
                hrsi2, hrbx2, hr15_2, hrbp2, hr9_2, hr8_2, hrsp2, hmp2, hoth2⟩ :=
          exec_difR4_part2 bPtr pPtr parPtr q q2 J Jq _ _ _ _ bufCur pows m j idx step2 hmPos
            (by omega) (by omega) hPBt hPPt (by rw [hszC]; exact hdisjBP) (by rw [hszC]; exact hdisjBPar) st1
            (by rw [hmem1]; exact hmBC) (by rw [hmem1, hszC]; exact hwBC)
            (by rw [hmem1]; exact hmPC) (by rw [hmem1]; exact hmParC)
            hr11_1 hr10_1 hrax_1 hrdx_1 (hrdi1.trans hrdiC) (hr12_1.trans hr12C) (hr13_1.trans hr13C)
            (hr14_1.trans hr14C) (hrsi1.trans hrsiC) (hrbx1.trans hrbxC) (hr15_1.trans hr15C) hrbp1 hr9_1
        obtain ⟨st3, hs3, hzf3, hmem3, hrdi3, hr12_3, hr13_3, hr14_3,
                hrsi3, hrbx3, hr15_3, hrbp3, hr9_3, hr8_3, hrsp3⟩ :=
          exec_difR4_part3 bPtr pPtr parPtr q q2 J Jq m j idx step2 (r + 1) (by omega) (by omega) (by omega) st2
            hmPar2 (hrdi2.trans (hrdi1.trans hrdiC)) (hr12_2.trans (hr12_1.trans hr12C))
            (hr13_2.trans (hr13_1.trans hr13C)) (hr14_2.trans (hr14_1.trans hr14C))
            (hrsi2.trans (hrsi1.trans hrsiC)) (hrbx2.trans (hrbx1.trans hrbxC))
            (hr15_2.trans (hr15_1.trans hr15C)) hrbp2 hr9_2 (hr8_2.trans (hr8_1.trans hr8C))
        have hbody := execScalarSeq_append _ _ (execScalarSeq_append _ _ hs1 hs2') hs3
        have hjNext : j0 + (rem0 - r) = j + 1 := by omega
        have hiNext : idx0 + (rem0 - r) * step2 = idx + step2 := by
          have : rem0 - r = (rem0 - (r + 1)) + 1 := by omega
          rw [this, Nat.succ_mul]; omega
        have hmStk3 : MemArray st3.core.memory stkBase saved := by
          rw [hmem3]; exact hmp2 stkBase saved (by rw [hszC]; exact hdisjBStk6) (by rw [hmem1]; exact hmStkC)
        refine ⟨st3, hbody, by simpa using hzf3, _, ?_, by omega, ?_, ?_,
          by rw [hmem3]; exact hmB2, by rw [hmem3, ← hszC]; exact hwB2,
          by rw [hmem3]; exact hmP2, by rw [hmem3]; exact hmPar2, hmStk3,
          by rw [hrdi3, hjNext], by rw [hr12_3, hjNext], by rw [hr13_3, hjNext], by rw [hr14_3, hjNext],
          by rw [hrsi3, hiNext], by rw [hrbx3, hiNext], by rw [hr15_3, hiNext],
          hrbp3, hr9_3, by simpa using hr8_3, hrsp3.trans (hrsp2.trans (hrsp1.trans hrspC)),
          fun retV hrv => by rw [hmem3]; exact hoth2 _ retV (by rw [hszC]; exact hdisjRet) hrspAl' (by rw [hmem1]; exact hretC retV hrv)⟩
        · simp only [Array.size_set]; omega
        · simp [hszC]
        · rw [← heq]; dsimp only [difFwdR4Inner]; exact difFwdR4Inner_congr rfl hjNext hiNext)
      (by
        intro stD hinv
        obtain ⟨bufCur, _, _, _, heq, hmBC, _, hmPC, _, hmStkC, _, _, _, _, _, _, _, _, _, _, hrspC, hretC⟩ := hinv
        change bufCur = _ at heq; rw [heq] at hmBC
        obtain ⟨ripR, cR, hseqR, hmemR, hrspR, hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩ :=
          exec_pop6_ops (st0.core.readReg .r15) (st0.core.readReg .r14) (st0.core.readReg .r13)
            (st0.core.readReg .r12) (st0.core.readReg .rbp) (st0.core.readReg .rbx) rsp0 stD
            hrspLo' hrspNo' hrspC hmStkC
        exact ⟨_, hseqR, hrspR, ⟨hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩,
          by rw [hmemR]; exact hmBC, by rw [hmemR]; exact hmPC,
          fun retV hrv => by rw [hmemR]; exact hretC retV hrv⟩)

/-- **Theorem (`ixmp_ntt_dif_r4_scalar` refines `NttFast.difFwdR4Inner`)**:
Full machine-code refinement over `X86.Spec.specRun`, zero stack spills, unconditionally bit-exact. -/
theorem ixmp_ntt_dif_r4_scalar_refines
    (textBase retAddr bPtr pPtr parPtr q q2 J Jq : Word)
    (buf pows stkInit : Array UInt64) (m j0 idx0 step2 rem0 : Nat)
    (hmPos : 1 ≤ m) (hs2 : 2 ≤ step2)
    (hb : j0 + 3 * m + rem0 ≤ buf.size)
    (hp : 3 * (idx0 + rem0 * step2) ≤ pows.size) (hszStk : stkInit.size = 6)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRanges bPtr buf.size parPtr 5)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hmB : MemArray st0.core.memory bPtr buf) (hwB : MemWritable st0.core.memory bPtr buf.size)
    (hmP : MemArray st0.core.memory pPtr pows)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRanges (st0.core.readReg .rsp - 48) 6 pPtr pows.size)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 5)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State),
      Spec.specRun ixmp_ntt_dif_r4_scalar_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      MemArray stF.core.memory bPtr (difFwdR4Inner q q2 J Jq buf pows m j0 idx0 step2 rem0 hs2 hb hp) ∧
      MemArray stF.core.memory pPtr pows := by
  obtain ⟨fuelB, stR, hrunB, hripR, hrspR, hcsR, hmBR, hmPR, hretPres⟩ :=
    ixmp_ntt_dif_r4_scalar_body (PB := fun _ => True) (PP := fun _ => True)
      textBase bPtr pPtr parPtr q q2 J Jq buf pows stkInit m j0 idx0 step2 rem0
      hmPos hs2 hb hp hszStk
      (fun _ _ => ⟨trivial, trivial, trivial, trivial⟩)
      (fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
      hdisjBP (hdisjBPar.toPL hmB.noWrap) st0 hrip0 hmB.toS hwB.toP hmP.toS hmPar hrdi hrsi hrdx hrcx hr8 hr9
      hrspLo hrspAl hrspNo hmStk hwStk (hdisjStkB.toPL hmB.noWrap) (hdisjStkP.toPL_symm hmP.noWrap) hdisjStkPar
  obtain ⟨stF, hrunF, hripF, hcoreF⟩ :=
    difR4Kernel.finish_ret difR4_valid difR4_lenE difR4_lenB difR4_lenD hrunB hripR
      (by rw [hrspR]; exact hretPres retAddr hret)
  refine ⟨fuelB + 1, stF, hrunF, hripF, ?_, ?_, ?_, ?_⟩
  · rw [hcoreF]; simp [readReg_setReg, hrspR]
  · rw [hcoreF]; exact calleeSaved_trans hcsR (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [readReg_setReg])
  · rw [hcoreF]; exact hmBR.toMemArray
  · rw [hcoreF]; exact hmPR.toMemArray

/-- Corollary refining `NttFast.difFwdR4InnerU32`. -/
theorem ixmp_ntt_dif_r4_scalar_refines_U32
    (textBase retAddr bPtr pPtr parPtr q q2 J Jq : Word)
    (buf pows stkInit : Array UInt64) (m j0 idx0 step2 : UInt32) (rem0 : Nat)
    (hmPos : 1 ≤ m.toNat) (hs2 : 2 ≤ step2.toNat)
    (hb : j0.toNat + 3 * m.toNat + rem0 ≤ buf.size) (hb32 : j0.toNat + 3 * m.toNat + rem0 < 2 ^ 32)
    (hp : 3 * (idx0.toNat + rem0 * step2.toNat) ≤ pows.size) (hp32 : 3 * (idx0.toNat + rem0 * step2.toNat) < 2 ^ 32)
    (hszStk : stkInit.size = 6)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRanges bPtr buf.size parPtr 5)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hmB : MemArray st0.core.memory bPtr buf) (hwB : MemWritable st0.core.memory bPtr buf.size)
    (hmP : MemArray st0.core.memory pPtr pows)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2.toNat])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0.toNat))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m.toNat)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0.toNat)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRanges (st0.core.readReg .rsp - 48) 6 pPtr pows.size)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 5)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State),
      Spec.specRun ixmp_ntt_dif_r4_scalar_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      MemArray stF.core.memory bPtr (difFwdR4InnerU32 q q2 J Jq buf pows m j0 idx0 step2 rem0 hs2 hb hb32 hp hp32) ∧
      MemArray stF.core.memory pPtr pows := by
  rw [difFwdR4InnerU32_eq]
  exact ixmp_ntt_dif_r4_scalar_refines textBase retAddr bPtr pPtr parPtr q q2 J Jq buf pows stkInit
    m.toNat j0.toNat idx0.toNat step2.toNat rem0 hmPos hs2 hb hp hszStk hdisjBP hdisjBPar st0 hrip0
    hmB hwB hmP hmPar hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk hwStk hdisjStkB hdisjStkP hdisjStkPar hret

/-! ## 9. Kernel 6: `ixmp_ntt_dit_r4_scalar` -/

def ditR4_setup : List (Op × List Arg) := [
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .rbp, .reg .r9]),
  ({ mn := .mov, w := .w64, form := .RM }, [.reg .r9,  .mem (Asm.mBase .rbp 8)]),
  ({ mn := .shl, w := .w64, form := .MI }, [.reg .rdx, .imm (3 : UInt8).toUInt64]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .r12, .reg .rdi]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .r12, .reg .rdx]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .r13, .reg .r12]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .r13, .reg .rdx]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .r14, .reg .r13]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .r14, .reg .rdx]),
  ({ mn := .mov, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rbp 40)]),
  ({ mn := .shl, w := .w64, form := .MI }, [.reg .rax, .imm (3 : UInt8).toUInt64]),
  ({ mn := .add, w := .w64, form := .MR }, [.reg .rsi, .reg .rax]),
  ({ mn := .shl, w := .w64, form := .MI }, [.reg .rcx, .imm (3 : UInt8).toUInt64]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .rbx, .reg .rsi]),
  ({ mn := .sub, w := .w64, form := .MR }, [.reg .rbx, .reg .rcx]),
  ({ mn := .sub, w := .w64, form := .MR }, [.reg .rbx, .reg .rcx]),
  ({ mn := .mov, w := .w64, form := .MR }, [.reg .r15, .reg .rbx]),
  ({ mn := .sub, w := .w64, form := .MR }, [.reg .r15, .reg .rcx]),
  ({ mn := .sub, w := .w64, form := .MR }, [.reg .rsi, .reg .rcx]),
  ({ mn := .test, w := .w64, form := .MR }, [.reg .r8, .reg .r8])
]

def ditR4_part1a : List (Op × List Arg) :=
  [({ mn := .mov, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .r12 0)])] ++
  mulShoup_mem_ops .rbx .rbp .rcx 0 8 0 ++
  [({ mn := .mov, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rdi 0)])] ++
  butterfly2_ops .rax .rdx .r9 .r11

def ditR4_part1b : List (Op × List Arg) :=
  [({ mn := .mov, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .r13 0)])] ++
  mulShoup_mem_ops .rsi .rbp .rcx 0 8 0 ++
  [({ mn := .mov, w := .w64, form := .MR }, [.reg .r10, .reg .rdx]),
   ({ mn := .mov, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .r14 0)])] ++
  mulShoup_mem_ops .r15 .rbp .rcx 0 8 0

def ditR4_part1 : List (Op × List Arg) := ditR4_part1a ++ ditR4_part1b

def ditR4_part2 : List (Op × List Arg) :=
  [({ mn := .mov, w := .w64, form := .MR }, [.reg .rcx, .reg .r10]),
   ({ mn := .add, w := .w64, form := .MR }, [.reg .rcx, .reg .r9]),
   ({ mn := .sub, w := .w64, form := .MR }, [.reg .rcx, .reg .rdx])] ++
  add2Q_ops .r10 .rdx .r9 .rdx ++
  [({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .rcx])] ++
  mulShoup_mem_ops .rbp .rbp .rcx 16 24 0 ++
  butterfly2_ops .r11 .r10 .r9 .rcx ++
  [({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0), .reg .rcx]),
   ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .r13 0), .reg .r11])] ++
  butterfly2_ops .rax .rdx .r9 .rcx ++
  [({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .r12 0), .reg .rcx]),
   ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .r14 0), .reg .rax])]

def ditR4_part3 : List (Op × List Arg) := [
  ({ mn := .mov, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rbp 32)]),
  ({ mn := .shl, w := .w64, form := .MI }, [.reg .rax, .imm (3 : UInt8).toUInt64]),
  ({ mn := .sub, w := .w64, form := .MR }, [.reg .rsi, .reg .rax]),
  ({ mn := .sub, w := .w64, form := .MR }, [.reg .rbx, .reg .rax]),
  ({ mn := .sub, w := .w64, form := .MR }, [.reg .rbx, .reg .rax]),
  ({ mn := .sub, w := .w64, form := .MR }, [.reg .r15, .reg .rax]),
  ({ mn := .sub, w := .w64, form := .MR }, [.reg .r15, .reg .rax]),
  ({ mn := .sub, w := .w64, form := .MR }, [.reg .r15, .reg .rax]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .rdi, .mem (Asm.mBase .rdi 8)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .r12, .mem (Asm.mBase .r12 8)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .r13, .mem (Asm.mBase .r13 8)]),
  ({ mn := .lea, w := .w64, form := .RM }, [.reg .r14, .mem (Asm.mBase .r14 8)]),
  (Op.decM .w64, [.reg .r8])
]

/-- SysV ABI: `void ixmp_ntt_dit_r4_scalar(uint64_t* buf_j0, const uint64_t* pows,
uint64_t m, uint64_t idx, uint64_t rem, const uint64_t* params)`
where `params = [q, q2, iJ, iJq, step2, twoN]` — zero-spill radix-4 DIT inner loop. -/
def ditR4Kernel : SingleLoopKernel :=
  { entry := push6_ops ++ ditR4_setup
    body  := ditR4_part1 ++ ditR4_part2 ++ ditR4_part3
    done  := pop6_ops }

def ixmp_ntt_dit_r4_scalar_rows : List (Op × List Arg) := ditR4Kernel.rows
def ixmp_ntt_dit_r4_scalar_bytes : ByteArray := ditR4Kernel.bytes

private theorem ditR4_valid : rowsValid ditR4Kernel.rows = true := by decide +kernel
private theorem ditR4_linE  : ditR4Kernel.entry.all (fun p => isLinearOp p.1) = true := by decide
private theorem ditR4_linB  : ditR4Kernel.body.all  (fun p => isLinearOp p.1) = true := by decide
private theorem ditR4_linD  : ditR4Kernel.done.all  (fun p => isLinearOp p.1) = true := by decide
private theorem ditR4_lenE  : (rowsBytes ditR4Kernel.entry).length < 2 ^ 28 := by decide +kernel
private theorem ditR4_lenB  : (rowsBytes ditR4Kernel.body).length  < 2 ^ 28 := by decide +kernel
private theorem ditR4_lenD  : (rowsBytes ditR4Kernel.done).length  < 2 ^ 28 := by decide +kernel

theorem exec_ditR4_setup
    (bPtr pPtr parPtr q q2 iJ iJq : Word) (twoN m j0 idx step2 rem0 : Nat)
    (hmNo : 8 * (j0 + 3 * m) < 2 ^ 64) (htNo : 8 * twoN < 2 ^ 64) (h3idx : 3 * idx ≤ twoN)
    (st : ByteEval.State)
    (hmPar : MemArray st.core.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN])
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st.core.readReg .rsi = pPtr)
    (hrdx : st.core.readReg .rdx = UInt64.ofNat m)
    (hrcx : st.core.readReg .rcx = UInt64.ofNat idx)
    (hr8  : st.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st.core.readReg .r9  = parPtr) :
    ∃ (stE : ByteEval.State),
      execScalarSeq ditR4_setup st = .ok stE ∧
      stE.flags.zero = some (UInt64.ofNat rem0 == 0) ∧
      stE.core.memory = st.core.memory ∧
      stE.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0) ∧
      stE.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j0 + m)) ∧
      stE.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j0 + m + m)) ∧
      stE.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j0 + m + m + m)) ∧
      stE.core.readReg .rsi = pPtr + UInt64.ofNat (8 * (twoN - idx)) ∧
      stE.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx))) ∧
      stE.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx + idx))) ∧
      stE.core.readReg .rbp = parPtr ∧
      stE.core.readReg .r9  = q2 ∧
      stE.core.readReg .r8  = UInt64.ofNat rem0 ∧
      stE.core.readReg .rsp = st.core.readReg .rsp := by
  have hm8 := u64_ofNat_shl3 m (by omega)
  have ht8 := u64_ofNat_shl3 twoN (by omega)
  have hi8 := u64_ofNat_shl3 idx (by omega)
  let b0 := bPtr + UInt64.ofNat (8 * j0)
  let b1 := bPtr + UInt64.ofNat (8 * (j0 + m))
  let b2 := bPtr + UInt64.ofNat (8 * (j0 + m + m))
  let b3 := bPtr + UInt64.ofNat (8 * (j0 + m + m + m))
  let pEnd := pPtr + UInt64.ofNat (8 * twoN)
  let p1 := pPtr + UInt64.ofNat (8 * (twoN - idx))
  let p2 := pPtr + UInt64.ofNat (8 * (twoN - (idx + idx)))
  let p3 := pPtr + UInt64.ofNat (8 * (twoN - (idx + idx + idx)))
  let c0 := ((st.core.setReg .rbp parPtr).setReg .r9 q2).setReg .rdx (UInt64.ofNat (8 * m))
  let c1 := (((((c0.setReg .r12 b0).setReg .r12 b1).setReg .r13 b1).setReg .r13 b2).setReg .r14 b2).setReg .r14 b3
  let c1b := (((c1.setReg .rax (UInt64.ofNat twoN)).setReg .rax (UInt64.ofNat (8 * twoN))).setReg .rsi pEnd).setReg .rcx (UInt64.ofNat (8 * idx))
  let c2 := (((((c1b.setReg .rbx pEnd).setReg .rbx p1).setReg .rbx p2).setReg .r15 p2).setReg .r15 p3).setReg .rsi p1
  have hseq : ∃ ripE, execScalarSeq ditR4_setup st =
      .ok { core := c2, rip := ripE,
            flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) (UInt64.ofNat rem0) } := by
    refine ⟨?_, ?_⟩; rotate_left
    unfold ditR4_setup
    step_seq exec_movRR .rbp .r9 _ _; rw [hr9]
    step_seq exec_load64 .r9 _ q2 _ _ (by
      rw [mBase_eval, show (st.core.setReg .rbp parPtr).readReg .rbp = parPtr by simp [readReg_setReg],
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl]
      exact read64?_of_memArray hmPar (by simp))
    step_seq exec_shlImm .rdx 3 _ _ (by decide)
    rw [show ((st.core.setReg .rbp parPtr).setReg .r9 q2).readReg .rdx = UInt64.ofNat m by simp [readReg_setReg, hrdx], hm8]
    step_seq exec_movRR .r12 .rdi _ _
    rw [show c0.readReg .rdi = b0 by simp [c0, readReg_setReg, hrdi, b0]]
    step_seq exec_addRR .r12 .rdx _ _
    rw [show (c0.setReg .r12 b0).readReg .r12 = b0 by simp [readReg_setReg],
        show (c0.setReg .r12 b0).readReg .rdx = UInt64.ofNat (8 * m) by simp [c0, readReg_setReg],
        addr_add_limb bPtr j0 m (by omega)]
    step_seq exec_movRR .r13 .r12 _ _
    rw [show ((c0.setReg .r12 b0).setReg .r12 b1).readReg .r12 = b1 by simp [readReg_setReg]]
    step_seq exec_addRR .r13 .rdx _ _
    rw [show (((c0.setReg .r12 b0).setReg .r12 b1).setReg .r13 b1).readReg .r13 = b1 by simp [readReg_setReg],
        show (((c0.setReg .r12 b0).setReg .r12 b1).setReg .r13 b1).readReg .rdx = UInt64.ofNat (8 * m) by simp [c0, readReg_setReg],
        addr_add_limb bPtr (j0 + m) m (by omega)]
    step_seq exec_movRR .r14 .r13 _ _
    rw [show ((((c0.setReg .r12 b0).setReg .r12 b1).setReg .r13 b1).setReg .r13 b2).readReg .r13 = b2 by simp [readReg_setReg]]
    step_seq exec_addRR .r14 .rdx _ _
    rw [show (((((c0.setReg .r12 b0).setReg .r12 b1).setReg .r13 b1).setReg .r13 b2).setReg .r14 b2).readReg .r14 = b2 by simp [readReg_setReg],
        show (((((c0.setReg .r12 b0).setReg .r12 b1).setReg .r13 b1).setReg .r13 b2).setReg .r14 b2).readReg .rdx = UInt64.ofNat (8 * m) by simp [c0, readReg_setReg],
        addr_add_limb bPtr (j0 + m + m) m (by omega)]
    step_seq exec_load64 .rax _ (UInt64.ofNat twoN) _ _ (by
      rw [mBase_eval, show c1.readReg .rbp = parPtr by simp [c1, c0, readReg_setReg],
          show signExtend32 (40 : Int32).toUInt32 = UInt64.ofNat (8 * 5) from rfl]
      exact read64?_of_memArray hmPar (by simp))
    step_seq exec_shlImm .rax 3 _ _ (by decide)
    rw [show (c1.setReg .rax (UInt64.ofNat twoN)).readReg .rax = UInt64.ofNat twoN by simp [readReg_setReg], ht8]
    step_seq exec_addRR .rsi .rax _ _
    rw [show ((c1.setReg .rax (UInt64.ofNat twoN)).setReg .rax (UInt64.ofNat (8 * twoN))).readReg .rsi = pPtr by simp [c1, c0, readReg_setReg, hrsi],
        show ((c1.setReg .rax (UInt64.ofNat twoN)).setReg .rax (UInt64.ofNat (8 * twoN))).readReg .rax = UInt64.ofNat (8 * twoN) by simp [readReg_setReg]]
    step_seq exec_shlImm .rcx 3 _ _ (by decide)
    rw [show (((c1.setReg .rax (UInt64.ofNat twoN)).setReg .rax (UInt64.ofNat (8 * twoN))).setReg .rsi pEnd).readReg .rcx = UInt64.ofNat idx by
          simp [c1, c0, readReg_setReg, hrcx], hi8]
    step_seq exec_movRR .rbx .rsi _ _
    rw [show c1b.readReg .rsi = pEnd by simp [c1b, readReg_setReg]]
    step_seq exec_subRR .rbx .rcx _ _
    rw [show (c1b.setReg .rbx pEnd).readReg .rbx = pEnd by simp [readReg_setReg],
        show (c1b.setReg .rbx pEnd).readReg .rcx = UInt64.ofNat (8 * idx) by simp [c1b, readReg_setReg],
        addr_sub_limb pPtr twoN idx (by omega)]
    step_seq exec_subRR .rbx .rcx _ _
    rw [show ((c1b.setReg .rbx pEnd).setReg .rbx p1).readReg .rbx = p1 by simp [readReg_setReg],
        show ((c1b.setReg .rbx pEnd).setReg .rbx p1).readReg .rcx = UInt64.ofNat (8 * idx) by simp [c1b, readReg_setReg],
        addr_sub_limb pPtr (twoN - idx) idx (by omega), show twoN - idx - idx = twoN - (idx + idx) by omega]
    step_seq exec_movRR .r15 .rbx _ _
    rw [show (((c1b.setReg .rbx pEnd).setReg .rbx p1).setReg .rbx p2).readReg .rbx = p2 by simp [readReg_setReg]]
    step_seq exec_subRR .r15 .rcx _ _
    rw [show ((((c1b.setReg .rbx pEnd).setReg .rbx p1).setReg .rbx p2).setReg .r15 p2).readReg .r15 = p2 by simp [readReg_setReg],
        show ((((c1b.setReg .rbx pEnd).setReg .rbx p1).setReg .rbx p2).setReg .r15 p2).readReg .rcx = UInt64.ofNat (8 * idx) by simp [c1b, readReg_setReg],
        addr_sub_limb pPtr (twoN - (idx + idx)) idx (by omega), show twoN - (idx + idx) - idx = twoN - (idx + idx + idx) by omega]
    step_seq exec_subRR .rsi .rcx _ _
    rw [show (((((c1b.setReg .rbx pEnd).setReg .rbx p1).setReg .rbx p2).setReg .r15 p2).setReg .r15 p3).readReg .rsi = pEnd by
          simp [c1b, readReg_setReg],
        show (((((c1b.setReg .rbx pEnd).setReg .rbx p1).setReg .rbx p2).setReg .r15 p2).setReg .r15 p3).readReg .rcx = UInt64.ofNat (8 * idx) by
          simp [c1b, readReg_setReg],
        addr_sub_limb pPtr twoN idx (by omega)]
    step_seq exec_testRR .r8 .r8 _ _
    rw [show c2.readReg .r8 = UInt64.ofNat rem0 by simp [c2, c1b, c1, c0, readReg_setReg, hr8]]
    exact execScalarSeq_nil _
  obtain ⟨ripE, hseq⟩ := hseq
  refine ⟨_, hseq, by rw [aluFlags_and_w64_zero, UInt64.and_self], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c2, c1b, c1, c0, readReg_setReg, hrdi]
  · simp [c2, c1b, c1, readReg_setReg, b1]
  · simp [c2, c1b, c1, readReg_setReg, b2]
  · simp [c2, c1b, c1, readReg_setReg, b3]
  · simp [c2, readReg_setReg, p1]
  · simp [c2, readReg_setReg, p2]
  · simp [c2, readReg_setReg, p3]
  · simp [c2, c1b, c1, c0, readReg_setReg]
  · simp [c2, c1b, c1, c0, readReg_setReg]
  · simp [c2, c1b, c1, c0, readReg_setReg, hr8]
  · simp [c2, c1b, c1, c0, readReg_setReg]

theorem exec_ditR4_part1a {PB PP : Nat → Prop}
    (bPtr pPtr parPtr q q2 iJ iJq : Word) (buf pows : Array UInt64)
    (twoN m j0 idx step2 : Nat)
    (hj : j0 + 3 * m < buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * idx ≤ twoN) (hidxPos : 2 ≤ idx)
    (hPB : PB j0 ∧ PB (j0 + m))
    (hPP : PP (twoN - (idx + idx)) ∧ PP (twoN - (idx + idx) + 1))
    (st : ByteEval.State)
    (hmB : MemArrayS st.core.memory bPtr buf PB) (hmP : MemArrayS st.core.memory pPtr pows PP)
    (hmPar : MemArray st.core.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN])
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hr12 : st.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j0 + m)))
    (hrbx : st.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx))))
    (hrbp : st.core.readReg .rbp = parPtr) (hr9 : st.core.readReg .r9 = q2) :
    let y0 := buf[j0]'(by omega); let y1 := buf[j0 + m]'(by omega)
    let p2 := twoN - (idx + idx)
    let t1 := mulShoup q (pows[p2]'(by omega)) (pows[p2 + 1]'(by omega)) y1
    ∃ st1a, execScalarSeq ditR4_part1a st = .ok st1a ∧
      st1a.core.memory = st.core.memory ∧
      st1a.core.readReg .r11 = add2Q q2 y0 t1 ∧
      st1a.core.readReg .rax = sub2Q q2 y0 t1 ∧
      st1a.core.readReg .rdi = st.core.readReg .rdi ∧
      st1a.core.readReg .r12 = st.core.readReg .r12 ∧
      st1a.core.readReg .r13 = st.core.readReg .r13 ∧
      st1a.core.readReg .r14 = st.core.readReg .r14 ∧
      st1a.core.readReg .rsi = st.core.readReg .rsi ∧
      st1a.core.readReg .rbx = st.core.readReg .rbx ∧
      st1a.core.readReg .r15 = st.core.readReg .r15 ∧
      st1a.core.readReg .rbp = parPtr ∧ st1a.core.readReg .r9 = q2 ∧
      st1a.core.readReg .r8  = st.core.readReg .r8 ∧
      st1a.core.readReg .rsp = st.core.readReg .rsp := by
  have hnoP := hmP.noWrap
  let y0 := buf[j0]'(by omega); let y1 := buf[j0 + m]'(by omega)
  let p2 := twoN - (idx + idx)
  let w2 := pows[p2]'(by omega); let wq2 := pows[p2 + 1]'(by omega)
  let t1 := mulShoup q w2 wq2 y1
  let a0 := add2Q q2 y0 t1; let a1 := sub2Q q2 y0 t1
  let c0 := st.core.setReg .rdx y1
  have hs0 : ∃ rip0, execScalarSeq [({ mn := .mov, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .r12 0)])] st =
      .ok { st with core := c0, rip := rip0 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_load64 .rdx _ y1 _ _ (by
      rw [mBase_eval, hr12, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArrayS hmB (by omega) hPB.2)
    exact execScalarSeq_nil _
  obtain ⟨rip0, hs0⟩ := hs0
  obtain ⟨rip1, fl1, tv1, hs1⟩ := exec_mulShoup_mem_ops .rbx .rbp .rcx 0 8 0
    (by decide) (by decide) (by decide) w2 wq2 q { st with core := c0, rip := rip0 }
    (by rw [mBase_eval, show c0.readReg .rbx = st.core.readReg .rbx by simp [c0, readReg_setReg],
            hrbx, show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb pPtr p2 1 (by omega)]
        exact read64?_of_memArrayS hmP (by omega) hPP.2)
    (by rw [mBase_eval, show c0.readReg .rbp = parPtr by simp [c0, readReg_setReg, hrbp],
            show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
        exact read64?_memArray_0 hmPar (by simp))
    (by rw [mBase_eval, show c0.readReg .rbx = st.core.readReg .rbx by simp [c0, readReg_setReg],
            hrbx, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
        exact read64?_of_memArrayS hmP (by omega) hPP.1)
  rw [show c0.readReg .rdx = y1 by simp [c0, readReg_setReg]] at hs1
  let c1 := (c0.setReg .rcx tv1).setReg .rdx t1
  let c2 := c1.setReg .rax y0
  have hs2 : ∃ rip2, execScalarSeq [({ mn := .mov, w := .w64, form := .RM }, [.reg .rax, .mem (Asm.mBase .rdi 0)])]
      { core := c1, rip := rip1, flags := fl1 } = .ok { core := c2, rip := rip2, flags := fl1 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_load64 .rax _ y0 _ _ (by
      rw [mBase_eval, show c1.readReg .rdi = st.core.readReg .rdi by simp [c1, c0, readReg_setReg],
          hrdi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArrayS hmB (by omega) hPB.1)
    exact execScalarSeq_nil _
  obtain ⟨rip2, hs2⟩ := hs2
  obtain ⟨rip3, fl3, bv3, hs3⟩ := exec_butterfly2_ops .rax .rdx .r9 .r11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { core := c2, rip := rip2, flags := fl1 }
  rw [show c2.readReg .r9 = q2 by simp [c2, c1, c0, readReg_setReg, hr9],
      show c2.readReg .rax = y0 by simp [c2, readReg_setReg],
      show c2.readReg .rdx = t1 by simp [c2, c1, readReg_setReg]] at hs3
  let c3 := ((c2.setReg .rdx bv3).setReg .r11 a0).setReg .rax a1
  have hpart1a : execScalarSeq ditR4_part1a st = .ok { core := c3, rip := rip3, flags := fl3 } := by
    unfold ditR4_part1a
    exact execScalarSeq_append _ _ (execScalarSeq_append _ _ (execScalarSeq_append _ _ hs0 hs1) hs2) hs3
  refine ⟨_, hpart1a, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c3, readReg_setReg, a0, t1, y0, y1, w2, wq2, p2]
  · simp [c3, readReg_setReg, a1, t1, y0, y1, w2, wq2, p2]
  · simp [c3, c2, c1, c0, readReg_setReg]
  · simp [c3, c2, c1, c0, readReg_setReg]
  · simp [c3, c2, c1, c0, readReg_setReg]
  · simp [c3, c2, c1, c0, readReg_setReg]
  · simp [c3, c2, c1, c0, readReg_setReg]
  · simp [c3, c2, c1, c0, readReg_setReg]
  · simp [c3, c2, c1, c0, readReg_setReg]
  · simp [c3, c2, c1, c0, readReg_setReg, hrbp]
  · simp [c3, c2, c1, c0, readReg_setReg, hr9]
  · simp [c3, c2, c1, c0, readReg_setReg]
  · simp [c3, c2, c1, c0, readReg_setReg]

theorem exec_ditR4_part1b {PB PP : Nat → Prop}
    (bPtr pPtr parPtr q q2 iJ iJq : Word) (buf pows : Array UInt64)
    (twoN m j0 idx step2 : Nat)
    (hj : j0 + 3 * m < buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * idx ≤ twoN) (hidxPos : 2 ≤ idx)
    (hPB : PB (j0 + m + m) ∧ PB (j0 + m + m + m))
    (hPP : PP (twoN - idx) ∧ PP (twoN - idx + 1) ∧ PP (twoN - (idx + idx + idx)) ∧ PP (twoN - (idx + idx + idx) + 1))
    (st : ByteEval.State)
    (hmB : MemArrayS st.core.memory bPtr buf PB) (hmP : MemArrayS st.core.memory pPtr pows PP)
    (hmPar : MemArray st.core.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN])
    (hr13 : st.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j0 + m + m)))
    (hr14 : st.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j0 + m + m + m)))
    (hrsi : st.core.readReg .rsi = pPtr + UInt64.ofNat (8 * (twoN - idx)))
    (hr15 : st.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx + idx))))
    (hrbp : st.core.readReg .rbp = parPtr) (hr9 : st.core.readReg .r9 = q2) :
    let y2 := buf[j0 + m + m]'(by omega); let y3 := buf[j0 + m + m + m]'(by omega)
    let p1 := twoN - idx; let p3 := twoN - (idx + idx + idx)
    let t2 := mulShoup q (pows[p1]'(by omega)) (pows[p1 + 1]'(by omega)) y2
    let t3 := mulShoup q (pows[p3]'(by omega)) (pows[p3 + 1]'(by omega)) y3
    ∃ st1b, execScalarSeq ditR4_part1b st = .ok st1b ∧
      st1b.core.memory = st.core.memory ∧
      st1b.core.readReg .r11 = st.core.readReg .r11 ∧
      st1b.core.readReg .rax = st.core.readReg .rax ∧
      st1b.core.readReg .r10 = t2 ∧
      st1b.core.readReg .rdx = t3 ∧
      st1b.core.readReg .rdi = st.core.readReg .rdi ∧
      st1b.core.readReg .r12 = st.core.readReg .r12 ∧
      st1b.core.readReg .r13 = st.core.readReg .r13 ∧
      st1b.core.readReg .r14 = st.core.readReg .r14 ∧
      st1b.core.readReg .rsi = st.core.readReg .rsi ∧
      st1b.core.readReg .rbx = st.core.readReg .rbx ∧
      st1b.core.readReg .r15 = st.core.readReg .r15 ∧
      st1b.core.readReg .rbp = parPtr ∧ st1b.core.readReg .r9 = q2 ∧
      st1b.core.readReg .r8  = st.core.readReg .r8 ∧
      st1b.core.readReg .rsp = st.core.readReg .rsp := by
  have hnoP := hmP.noWrap
  let y2 := buf[j0 + m + m]'(by omega); let y3 := buf[j0 + m + m + m]'(by omega)
  let p1 := twoN - idx; let p3 := twoN - (idx + idx + idx)
  let w1 := pows[p1]'(by omega); let wq1 := pows[p1 + 1]'(by omega)
  let w3 := pows[p3]'(by omega); let wq3 := pows[p3 + 1]'(by omega)
  let t2 := mulShoup q w1 wq1 y2; let t3 := mulShoup q w3 wq3 y3
  let c4 := st.core.setReg .rdx y2
  have hs4 : ∃ rip4, execScalarSeq [({ mn := .mov, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .r13 0)])]
      st = .ok { st with core := c4, rip := rip4 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_load64 .rdx _ y2 _ _ (by
      rw [mBase_eval, hr13, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArrayS hmB (by omega) hPB.1)
    exact execScalarSeq_nil _
  obtain ⟨rip4, hs4⟩ := hs4
  obtain ⟨rip5, fl5, tv5, hs5⟩ := exec_mulShoup_mem_ops .rsi .rbp .rcx 0 8 0
    (by decide) (by decide) (by decide) w1 wq1 q { st with core := c4, rip := rip4 }
    (by rw [mBase_eval, show c4.readReg .rsi = st.core.readReg .rsi by simp [c4, readReg_setReg],
            hrsi, show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb pPtr p1 1 (by omega)]
        exact read64?_of_memArrayS hmP (by omega) hPP.2.1)
    (by rw [mBase_eval, show c4.readReg .rbp = parPtr by simp [c4, readReg_setReg, hrbp],
            show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
        exact read64?_memArray_0 hmPar (by simp))
    (by rw [mBase_eval, show c4.readReg .rsi = st.core.readReg .rsi by simp [c4, readReg_setReg],
            hrsi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
        exact read64?_of_memArrayS hmP (by omega) hPP.1)
  rw [show c4.readReg .rdx = y2 by simp [c4, readReg_setReg]] at hs5
  let c5 := (c4.setReg .rcx tv5).setReg .rdx t2
  let c6 := (c5.setReg .r10 t2).setReg .rdx y3
  have hs6 : ∃ rip6, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .MR }, [.reg .r10, .reg .rdx]),
      ({ mn := .mov, w := .w64, form := .RM }, [.reg .rdx, .mem (Asm.mBase .r14 0)])]
      { core := c5, rip := rip5, flags := fl5 } = .ok { core := c6, rip := rip6, flags := fl5 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_movRR .r10 .rdx _ _
    rw [show c5.readReg .rdx = t2 by simp [c5, readReg_setReg]]
    step_seq exec_load64 .rdx _ y3 _ _ (by
      rw [mBase_eval, show (c5.setReg .r10 t2).readReg .r14 = st.core.readReg .r14 by simp [c5, c4, readReg_setReg],
          hr14, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
      exact read64?_of_memArrayS hmB (by omega) hPB.2)
    exact execScalarSeq_nil _
  obtain ⟨rip6, hs6⟩ := hs6
  obtain ⟨rip7, fl7, tv7, hs7⟩ := exec_mulShoup_mem_ops .r15 .rbp .rcx 0 8 0
    (by decide) (by decide) (by decide) w3 wq3 q { core := c6, rip := rip6, flags := fl5 }
    (by rw [mBase_eval, show c6.readReg .r15 = st.core.readReg .r15 by simp [c6, c5, c4, readReg_setReg],
            hr15, show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb pPtr p3 1 (by omega)]
        exact read64?_of_memArrayS hmP (by omega) hPP.2.2.2)
    (by rw [mBase_eval, show c6.readReg .rbp = parPtr by simp [c6, c5, c4, readReg_setReg, hrbp],
            show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
        exact read64?_memArray_0 hmPar (by simp))
    (by rw [mBase_eval, show c6.readReg .r15 = st.core.readReg .r15 by simp [c6, c5, c4, readReg_setReg],
            hr15, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
        exact read64?_of_memArrayS hmP (by omega) hPP.2.2.1)
  rw [show c6.readReg .rdx = y3 by simp [c6, readReg_setReg]] at hs7
  let c7 := (c6.setReg .rcx tv7).setReg .rdx t3
  have hpart1b : execScalarSeq ditR4_part1b st = .ok { core := c7, rip := rip7, flags := fl7 } := by
    unfold ditR4_part1b
    exact execScalarSeq_append _ _ (execScalarSeq_append _ _ (execScalarSeq_append _ _ hs4 hs5) hs6) hs7
  refine ⟨_, hpart1b, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c7, c6, c5, c4, readReg_setReg]
  · simp [c7, c6, c5, c4, readReg_setReg]
  · simp [c7, c6, readReg_setReg, t2, y2, w1, wq1, p1]
  · simp [c7, readReg_setReg, t3, y3, w3, wq3, p3]
  · simp [c7, c6, c5, c4, readReg_setReg]
  · simp [c7, c6, c5, c4, readReg_setReg]
  · simp [c7, c6, c5, c4, readReg_setReg]
  · simp [c7, c6, c5, c4, readReg_setReg]
  · simp [c7, c6, c5, c4, readReg_setReg]
  · simp [c7, c6, c5, c4, readReg_setReg]
  · simp [c7, c6, c5, c4, readReg_setReg]
  · simp [c7, c6, c5, c4, readReg_setReg, hrbp]
  · simp [c7, c6, c5, c4, readReg_setReg, hr9]
  · simp [c7, c6, c5, c4, readReg_setReg]
  · simp [c7, c6, c5, c4, readReg_setReg]

theorem exec_ditR4_part1 {PB PP : Nat → Prop}
    (bPtr pPtr parPtr q q2 iJ iJq : Word) (buf pows : Array UInt64)
    (twoN m j0 idx step2 : Nat)
    (hj : j0 + 3 * m < buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * idx ≤ twoN) (hidxPos : 2 ≤ idx)
    (hPB : PB j0 ∧ PB (j0 + m) ∧ PB (j0 + m + m) ∧ PB (j0 + m + m + m))
    (hPP : PP (twoN - idx) ∧ PP (twoN - idx + 1) ∧ PP (twoN - (idx + idx)) ∧ PP (twoN - (idx + idx) + 1) ∧
      PP (twoN - (idx + idx + idx)) ∧ PP (twoN - (idx + idx + idx) + 1))
    (st : ByteEval.State)
    (hmB : MemArrayS st.core.memory bPtr buf PB) (hmP : MemArrayS st.core.memory pPtr pows PP)
    (hmPar : MemArray st.core.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN])
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hr12 : st.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j0 + m)))
    (hr13 : st.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j0 + m + m)))
    (hr14 : st.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j0 + m + m + m)))
    (hrsi : st.core.readReg .rsi = pPtr + UInt64.ofNat (8 * (twoN - idx)))
    (hrbx : st.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx))))
    (hr15 : st.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx + idx))))
    (hrbp : st.core.readReg .rbp = parPtr) (hr9 : st.core.readReg .r9 = q2) :
    let y0 := buf[j0]'(by omega); let y1 := buf[j0 + m]'(by omega)
    let y2 := buf[j0 + m + m]'(by omega); let y3 := buf[j0 + m + m + m]'(by omega)
    let p1 := twoN - idx; let p2 := twoN - (idx + idx); let p3 := twoN - (idx + idx + idx)
    let t1 := mulShoup q (pows[p2]'(by omega)) (pows[p2 + 1]'(by omega)) y1
    let t2 := mulShoup q (pows[p1]'(by omega)) (pows[p1 + 1]'(by omega)) y2
    let t3 := mulShoup q (pows[p3]'(by omega)) (pows[p3 + 1]'(by omega)) y3
    ∃ st1, execScalarSeq ditR4_part1 st = .ok st1 ∧
      st1.core.memory = st.core.memory ∧
      st1.core.readReg .r11 = add2Q q2 y0 t1 ∧
      st1.core.readReg .rax = sub2Q q2 y0 t1 ∧
      st1.core.readReg .r10 = t2 ∧
      st1.core.readReg .rdx = t3 ∧
      st1.core.readReg .rdi = st.core.readReg .rdi ∧
      st1.core.readReg .r12 = st.core.readReg .r12 ∧
      st1.core.readReg .r13 = st.core.readReg .r13 ∧
      st1.core.readReg .r14 = st.core.readReg .r14 ∧
      st1.core.readReg .rsi = st.core.readReg .rsi ∧
      st1.core.readReg .rbx = st.core.readReg .rbx ∧
      st1.core.readReg .r15 = st.core.readReg .r15 ∧
      st1.core.readReg .rbp = parPtr ∧ st1.core.readReg .r9 = q2 ∧
      st1.core.readReg .r8  = st.core.readReg .r8 ∧
      st1.core.readReg .rsp = st.core.readReg .rsp := by
  obtain ⟨stA, hsA, hmA, hr11A, hraxA, hrdiA, hr12A, hr13A, hr14A, hrsiA, hrbxA, hr15A, hrbpA, hr9A, hr8A, hrspA⟩ :=
    exec_ditR4_part1a bPtr pPtr parPtr q q2 iJ iJq buf pows twoN m j0 idx step2 hj hpHi hpLo hidxPos
      ⟨hPB.1, hPB.2.1⟩ ⟨hPP.2.2.1, hPP.2.2.2.1⟩
      st hmB hmP hmPar hrdi hr12 hrbx hrbp hr9
  obtain ⟨stB, hsB, hmB', hr11B, hraxB, hr10B, hrdxB, hrdiB, hr12B, hr13B, hr14B, hrsiB, hrbxB, hr15B, hrbpB, hr9B, hr8B, hrspB⟩ :=
    exec_ditR4_part1b bPtr pPtr parPtr q q2 iJ iJq buf pows twoN m j0 idx step2 hj hpHi hpLo hidxPos
      ⟨hPB.2.2.1, hPB.2.2.2⟩ ⟨hPP.1, hPP.2.1, hPP.2.2.2.2.1, hPP.2.2.2.2.2⟩
      stA (by rw [hmA]; exact hmB) (by rw [hmA]; exact hmP) (by rw [hmA]; exact hmPar)
      (hr13A.trans hr13) (hr14A.trans hr14) (hrsiA.trans hrsi) (hr15A.trans hr15) hrbpA hr9A
  exact ⟨stB, execScalarSeq_append ditR4_part1a ditR4_part1b hsA hsB, hmB'.trans hmA,
    hr11B.trans hr11A, hraxB.trans hraxA, hr10B, hrdxB,
    hrdiB.trans hrdiA, hr12B.trans hr12A, hr13B.trans hr13A, hr14B.trans hr14A,
    hrsiB.trans hrsiA, hrbxB.trans hrbxA, hr15B.trans hr15A, hrbpB, hr9B,
    hr8B.trans hr8A, hrspB.trans hrspA⟩

set_option maxHeartbeats 400000 in
theorem exec_ditR4_part2 {PB PP : Nat → Prop}
    (bPtr pPtr parPtr q q2 iJ iJq a0 a1 t2 t3 : Word) (buf pows : Array UInt64)
    (twoN m j0 step2 : Nat) (hmPos : 1 ≤ m) (hj : j0 + 3 * m < buf.size)
    (hPB : PB j0 ∧ PB (j0 + m) ∧ PB (j0 + m + m) ∧ PB (j0 + m + m + m))
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRangesPL bPtr buf.size PB parPtr 6)
    (st : ByteEval.State)
    (hmB : MemArrayS st.core.memory bPtr buf PB) (hwB : MemWritableP st.core.memory bPtr buf.size PB)
    (hmP : MemArrayS st.core.memory pPtr pows PP)
    (hmPar : MemArray st.core.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN])
    (hr11 : st.core.readReg .r11 = a0) (hrax : st.core.readReg .rax = a1)
    (hr10 : st.core.readReg .r10 = t2) (hrdx : st.core.readReg .rdx = t3)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hr12 : st.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j0 + m)))
    (hr13 : st.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j0 + m + m)))
    (hr14 : st.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j0 + m + m + m)))
    (hrbp : st.core.readReg .rbp = parPtr) (hr9 : st.core.readReg .r9 = q2) :
    let b0 := add2Q q2 t2 t3; let b1 := mulShoup q iJ iJq (t2 + q2 - t3)
    let v0 := add2Q q2 a0 b0; let v1 := add2Q q2 a1 b1
    let v2 := sub2Q q2 a0 b0; let v3 := sub2Q q2 a1 b1
    let b4 := ((((buf.set j0 v0 (by omega))
        |>.set (j0 + m) v1 (by rw [Array.size_set]; omega))
        |>.set (j0 + m + m) v2 (by rw [Array.size_set, Array.size_set]; omega))
        |>.set (j0 + m + m + m) v3 (by rw [Array.size_set, Array.size_set, Array.size_set]; omega))
    ∃ st2, execScalarSeq ditR4_part2 st = .ok st2 ∧
      MemArrayS st2.core.memory bPtr b4 PB ∧
      MemWritableP st2.core.memory bPtr buf.size PB ∧
      MemArrayS st2.core.memory pPtr pows PP ∧
      MemArray st2.core.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN] ∧
      st2.core.readReg .rdi = st.core.readReg .rdi ∧
      st2.core.readReg .r12 = st.core.readReg .r12 ∧
      st2.core.readReg .r13 = st.core.readReg .r13 ∧
      st2.core.readReg .r14 = st.core.readReg .r14 ∧
      st2.core.readReg .rsi = st.core.readReg .rsi ∧
      st2.core.readReg .rbx = st.core.readReg .rbx ∧
      st2.core.readReg .r15 = st.core.readReg .r15 ∧
      st2.core.readReg .rbp = parPtr ∧ st2.core.readReg .r9 = q2 ∧
      st2.core.readReg .r8  = st.core.readReg .r8 ∧
      st2.core.readReg .rsp = st.core.readReg .rsp ∧
      (∀ base arr, DisjointRangesPL bPtr buf.size PB base arr.size →
        MemArray st.core.memory base arr → MemArray st2.core.memory base arr) ∧
      (∀ addr v, DisjointRangesPL bPtr buf.size PB addr 1 →
        addr.toNat % 8 = 0 →
        st.core.memory.read64? addr = .ok v → st2.core.memory.read64? addr = .ok v) := by
  have hnoB := hmB.noWrap
  let b0 := add2Q q2 t2 t3; let b1 := mulShoup q iJ iJq (t2 + q2 - t3)
  let v0 := add2Q q2 a0 b0; let v1 := add2Q q2 a1 b1
  let v2 := sub2Q q2 a0 b0; let v3 := sub2Q q2 a1 b1
  let c0 := ((st.core.setReg .rcx t2).setReg .rcx (t2 + q2)).setReg .rcx (t2 + q2 - t3)
  have hs0 : ∃ rip0 fl0, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .MR }, [.reg .rcx, .reg .r10]),
      ({ mn := .add, w := .w64, form := .MR }, [.reg .rcx, .reg .r9]),
      ({ mn := .sub, w := .w64, form := .MR }, [.reg .rcx, .reg .rdx])] st =
      .ok { core := c0, rip := rip0, flags := fl0 } := by
    refine ⟨?_, ?_, ?_⟩; rotate_left; rotate_left
    step_seq exec_movRR .rcx .r10 _ _; rw [hr10]
    step_seq exec_addRR .rcx .r9 _ _
    rw [show (st.core.setReg .rcx t2).readReg .rcx = t2 by simp [readReg_setReg],
        show (st.core.setReg .rcx t2).readReg .r9 = q2 by simp [readReg_setReg, hr9]]
    step_seq exec_subRR .rcx .rdx _ _
    rw [show ((st.core.setReg .rcx t2).setReg .rcx (t2 + q2)).readReg .rcx = t2 + q2 by simp [readReg_setReg],
        show ((st.core.setReg .rcx t2).setReg .rcx (t2 + q2)).readReg .rdx = t3 by simp [readReg_setReg, hrdx]]
    exact execScalarSeq_nil _
  obtain ⟨rip0, fl0, hs0⟩ := hs0
  obtain ⟨rip1, fl1, hs1⟩ := exec_add2Q_ops .r10 .rdx .r9 .rdx (by decide) (by decide) (by decide)
    { core := c0, rip := rip0, flags := fl0 }
  rw [show c0.readReg .r9 = q2 by simp [c0, readReg_setReg, hr9],
      show c0.readReg .r10 = t2 by simp [c0, readReg_setReg, hr10],
      show c0.readReg .rdx = t3 by simp [c0, readReg_setReg, hrdx]] at hs1
  let c1 := (c0.setReg .rdx (t2 + t3 - q2)).setReg .r10 b0
  let c1' := c1.setReg .rdx (t2 + q2 - t3)
  have hs2 : ∃ rip2, execScalarSeq [({ mn := .mov, w := .w64, form := .MR }, [.reg .rdx, .reg .rcx])]
      { core := c1, rip := rip1, flags := fl1 } = .ok { core := c1', rip := rip2, flags := fl1 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_movRR .rdx .rcx _ _
    rw [show c1.readReg .rcx = t2 + q2 - t3 by simp [c1, c0, readReg_setReg]]
    exact execScalarSeq_nil _
  obtain ⟨rip2, hs2⟩ := hs2
  obtain ⟨rip3, fl3, tv3, hs3⟩ := exec_mulShoup_mem_ops .rbp .rbp .rcx 16 24 0
    (by decide) (by decide) (by decide) iJ iJq q { core := c1', rip := rip2, flags := fl1 }
    (by rw [mBase_eval, show c1'.readReg .rbp = parPtr by simp [c1', c1, c0, readReg_setReg, hrbp],
            show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl]
        exact read64?_of_memArray hmPar (by simp))
    (by rw [mBase_eval, show c1'.readReg .rbp = parPtr by simp [c1', c1, c0, readReg_setReg, hrbp],
            show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero]
        exact read64?_memArray_0 hmPar (by simp))
    (by rw [mBase_eval, show c1'.readReg .rbp = parPtr by simp [c1', c1, c0, readReg_setReg, hrbp],
            show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl]
        exact read64?_of_memArray hmPar (by simp))
  rw [show c1'.readReg .rdx = t2 + q2 - t3 by simp [c1', readReg_setReg]] at hs3
  let c3 := (c1'.setReg .rcx tv3).setReg .rdx b1
  obtain ⟨rip4, fl4, bv4, hs4⟩ := exec_butterfly2_ops .r11 .r10 .r9 .rcx
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { core := c3, rip := rip3, flags := fl3 }
  rw [show c3.readReg .r9 = q2 by simp [c3, c1', c1, c0, readReg_setReg, hr9],
      show c3.readReg .r11 = a0 by simp [c3, c1', c1, c0, readReg_setReg, hr11],
      show c3.readReg .r10 = b0 by simp [c3, c1', c1, readReg_setReg]] at hs4
  let c4 := ((c3.setReg .r10 bv4).setReg .rcx v0).setReg .r11 v2
  let m1 := st.core.memory.write64 (bPtr + UInt64.ofNat (8 * j0)) v0
  let m2 := m1.write64 (bPtr + UInt64.ofNat (8 * (j0 + m + m))) v2
  have hw1 := memWritableP_write64 hwB (bPtr + UInt64.ofNat (8 * j0)) v0
  have hw2 := memWritableP_write64 hw1 (bPtr + UInt64.ofNat (8 * (j0 + m + m))) v2
  have hs5 : ∃ rip5, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .rdi 0), .reg .rcx]),
      ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .r13 0), .reg .r11])]
      { core := c4, rip := rip4, flags := fl4 } =
      .ok { core := { c4 with memory := m2 }, rip := rip5, flags := fl4 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_store64 _ .rcx m1 _ _ (by
      rw [mBase_eval, show c4.readReg .rdi = st.core.readReg .rdi by simp [c4, c3, c1', c1, c0, readReg_setReg],
          hrdi, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show c4.readReg .rcx = v0 by simp [c4, readReg_setReg]]
      exact write64?_of_writableP hnoB hwB (by omega) hPB.1)
    step_seq exec_store64 _ .r11 m2 _ _ (by
      rw [mBase_eval, show ({ c4 with memory := m1 } : Core).readReg .r13 = st.core.readReg .r13 by
            simp [c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg],
          hr13, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show ({ c4 with memory := m1 } : Core).readReg .r11 = v2 by simp [c4, readReg_withMem, readReg_setReg]]
      exact write64?_of_writableP hnoB hw1 (by omega) hPB.2.2.1)
    exact execScalarSeq_nil _
  obtain ⟨rip5, hs5⟩ := hs5
  let c5 : Core := { c4 with memory := m2 }
  obtain ⟨rip6, fl6, bv6, hs6⟩ := exec_butterfly2_ops .rax .rdx .r9 .rcx
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { core := c5, rip := rip5, flags := fl4 }
  rw [show c5.readReg .r9 = q2 by simp [c5, c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg, hr9],
      show c5.readReg .rax = a1 by simp [c5, c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg, hrax],
      show c5.readReg .rdx = b1 by simp [c5, c4, c3, readReg_withMem, readReg_setReg]] at hs6
  let c6 := ((c5.setReg .rdx bv6).setReg .rcx v1).setReg .rax v3
  let m3 := m2.write64 (bPtr + UInt64.ofNat (8 * (j0 + m))) v1
  let m4 := m3.write64 (bPtr + UInt64.ofNat (8 * (j0 + m + m + m))) v3
  have hw3 := memWritableP_write64 hw2 (bPtr + UInt64.ofNat (8 * (j0 + m))) v1
  have hw4 := memWritableP_write64 hw3 (bPtr + UInt64.ofNat (8 * (j0 + m + m + m))) v3
  have hs7 : ∃ rip7, execScalarSeq [
      ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .r12 0), .reg .rcx]),
      ({ mn := .mov, w := .w64, form := .MR }, [.mem (Asm.mBase .r14 0), .reg .rax])]
      { core := c6, rip := rip6, flags := fl6 } =
      .ok { core := { c6 with memory := m4 }, rip := rip7, flags := fl6 } := by
    refine ⟨?_, ?_⟩; rotate_left
    step_seq exec_store64 _ .rcx m3 _ _ (by
      rw [mBase_eval, show c6.readReg .r12 = st.core.readReg .r12 by simp [c6, c5, c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg],
          hr12, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show c6.readReg .rcx = v1 by simp [c6, readReg_setReg]]
      exact write64?_of_writableP hnoB hw2 (by omega) hPB.2.1)
    step_seq exec_store64 _ .rax m4 _ _ (by
      rw [mBase_eval, show ({ c6 with memory := m3 } : Core).readReg .r14 = st.core.readReg .r14 by
            simp [c6, c5, c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg],
          hr14, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl, UInt64.add_zero,
          show ({ c6 with memory := m3 } : Core).readReg .rax = v3 by simp [c6, readReg_withMem, readReg_setReg]]
      exact write64?_of_writableP hnoB hw3 (by omega) hPB.2.2.2)
    exact execScalarSeq_nil _
  obtain ⟨rip7, hs7⟩ := hs7
  have hpart2 : execScalarSeq ditR4_part2 st = .ok { core := { c6 with memory := m4 }, rip := rip7, flags := fl6 } := by
    unfold ditR4_part2
    exact execScalarSeq_append _ _ (execScalarSeq_append _ _ (execScalarSeq_append _ _
      (execScalarSeq_append _ _ (execScalarSeq_append _ _ (execScalarSeq_append _ _
        (execScalarSeq_append _ _ hs0 hs1) hs2) hs3) hs4) hs5) hs6) hs7
  have hm4raw : MemArrayS m4 bPtr ((((buf.set j0 v0 (by omega))
      |>.set (j0 + m + m) v2 (by rw [Array.size_set]; omega))
      |>.set (j0 + m) v1 (by rw [Array.size_set, Array.size_set]; omega))
      |>.set (j0 + m + m + m) v3 (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)) PB :=
    memArrayP_write64 (memArrayP_write64 (memArrayP_write64 (memArrayP_write64 hmB (by omega) v0)
      (by rw [Array.size_set]; omega) v2) (by rw [Array.size_set, Array.size_set]; omega) v1)
      (by rw [Array.size_set, Array.size_set, Array.size_set]; omega) v3
  rw [array_set4_perm_0213 (by omega) (by omega) (by omega) (by omega) (by omega)] at hm4raw
  have hmP4 : MemArrayS m4 pPtr pows PP :=
    memArrayP_write64_disjoint (memArrayP_write64_disjoint (memArrayP_write64_disjoint
      (memArrayP_write64_disjoint hmP hnoB hmB.aligned hdisjBP (by omega) v0)
      hnoB hmB.aligned hdisjBP (by omega) v2) hnoB hmB.aligned hdisjBP (by omega) v1)
      hnoB hmB.aligned hdisjBP (by omega) v3
  have hmp4 : ∀ base arr, DisjointRangesPL bPtr buf.size PB base arr.size →
      MemArray st.core.memory base arr → MemArray m4 base arr := fun _ _ hd hmA =>
    memArray_write64_disjointPL (memArray_write64_disjointPL (memArray_write64_disjointPL
      (memArray_write64_disjointPL hmA hnoB hmB.aligned hd (by omega) hPB.1 v0)
      hnoB hmB.aligned hd (by omega) hPB.2.2.1 v2) hnoB hmB.aligned hd (by omega) hPB.2.1 v1)
      hnoB hmB.aligned hd (by omega) hPB.2.2.2 v3
  refine ⟨_, hpart2, hm4raw, hw4, hmP4,
    hmp4 parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN] hdisjBPar hmPar,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmp4, ?_⟩
  · simp [c6, c5, c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg]
  · simp [c6, c5, c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg]
  · simp [c6, c5, c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg]
  · simp [c6, c5, c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg]
  · simp [c6, c5, c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg]
  · simp [c6, c5, c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg]
  · simp [c6, c5, c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg]
  · simp [c6, c5, c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg, hrbp]
  · simp [c6, c5, c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg, hr9]
  · simp [c6, c5, c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg]
  · simp [c6, c5, c4, c3, c1', c1, c0, readReg_withMem, readReg_setReg]
  · intro addr v hd hal hr
    exact read64?_write64_disjointPL hnoB hmB.aligned hal hd (by omega) hPB.2.2.2
      (read64?_write64_disjointPL hnoB hmB.aligned hal hd (by omega) hPB.2.1
        (read64?_write64_disjointPL hnoB hmB.aligned hal hd (by omega) hPB.2.2.1
          (read64?_write64_disjointPL hnoB hmB.aligned hal hd (by omega) hPB.1 hr)))

theorem exec_ditR4_part3
    (bPtr pPtr parPtr q q2 iJ iJq : Word) (twoN m j0 idx step2 cnt : Nat) (hcnt : 1 ≤ cnt)
    (hbNo : 8 * (j0 + 3 * m + 1) < 2 ^ 64) (hpLo : 3 * (idx + step2) ≤ twoN) (htNo : 8 * twoN < 2 ^ 64)
    (st : ByteEval.State)
    (hmPar : MemArray st.core.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN])
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hr12 : st.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j0 + m)))
    (hr13 : st.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j0 + m + m)))
    (hr14 : st.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j0 + m + m + m)))
    (hrsi : st.core.readReg .rsi = pPtr + UInt64.ofNat (8 * (twoN - idx)))
    (hrbx : st.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx))))
    (hr15 : st.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx + idx))))
    (hrbp : st.core.readReg .rbp = parPtr) (hr9 : st.core.readReg .r9 = q2)
    (hr8  : st.core.readReg .r8  = UInt64.ofNat cnt) :
    ∃ st3, execScalarSeq ditR4_part3 st = .ok st3 ∧
      st3.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      st3.core.memory = st.core.memory ∧
      st3.core.readReg .rdi = bPtr + UInt64.ofNat (8 * (j0 + 1)) ∧
      st3.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j0 + 1 + m)) ∧
      st3.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j0 + 1 + m + m)) ∧
      st3.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j0 + 1 + m + m + m)) ∧
      st3.core.readReg .rsi = pPtr + UInt64.ofNat (8 * (twoN - (idx + step2))) ∧
      st3.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (twoN - (idx + step2 + (idx + step2)))) ∧
      st3.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (twoN - (idx + step2 + (idx + step2) + (idx + step2)))) ∧
      st3.core.readReg .rbp = parPtr ∧ st3.core.readReg .r9 = q2 ∧
      st3.core.readReg .r8  = UInt64.ofNat (cnt - 1) ∧
      st3.core.readReg .rsp = st.core.readReg .rsp := by
  have hs8 := u64_ofNat_shl3 step2 (by omega)
  let s := UInt64.ofNat (8 * step2)
  let p1' := pPtr + UInt64.ofNat (8 * (twoN - (idx + step2)))
  let p2a := pPtr + UInt64.ofNat (8 * (twoN - (idx + idx) - step2))
  let p2' := pPtr + UInt64.ofNat (8 * (twoN - (idx + step2 + (idx + step2))))
  let p3a := pPtr + UInt64.ofNat (8 * (twoN - (idx + idx + idx) - step2))
  let p3b := pPtr + UInt64.ofNat (8 * (twoN - (idx + idx + idx) - step2 - step2))
  let p3' := pPtr + UInt64.ofNat (8 * (twoN - (idx + step2 + (idx + step2) + (idx + step2))))
  let c0 := (st.core.setReg .rax (UInt64.ofNat step2)).setReg .rax s
  let c1 := (((((c0.setReg .rsi p1').setReg .rbx p2a).setReg .rbx p2').setReg .r15 p3a).setReg .r15 p3b).setReg .r15 p3'
  let c2 := ((((c1.setReg .rdi (bPtr + UInt64.ofNat (8 * (j0 + 1))))
      |>.setReg .r12 (bPtr + UInt64.ofNat (8 * (j0 + 1 + m))))
      |>.setReg .r13 (bPtr + UInt64.ofNat (8 * (j0 + 1 + m + m))))
      |>.setReg .r14 (bPtr + UInt64.ofNat (8 * (j0 + 1 + m + m + m))))
      |>.setReg .r8  (UInt64.ofNat cnt - 1)
  have hseq : ∃ rip3 cf3, execScalarSeq ditR4_part3 st =
      .ok { core := c2, rip := rip3,
            flags := { carry := cf3,
                       zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero,
                       sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign,
                       overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } } := by
    refine ⟨?_, ?_, ?_⟩; rotate_left; rotate_left
    unfold ditR4_part3
    step_seq exec_load64 .rax _ (UInt64.ofNat step2) _ _ (by
      rw [mBase_eval, hrbp, show signExtend32 (32 : Int32).toUInt32 = UInt64.ofNat (8 * 4) from rfl]
      exact read64?_of_memArray hmPar (by simp))
    step_seq exec_shlImm .rax 3 _ _ (by decide)
    rw [show (st.core.setReg .rax (UInt64.ofNat step2)).readReg .rax = UInt64.ofNat step2 by simp [readReg_setReg], hs8]
    step_seq exec_subRR .rsi .rax _ _
    rw [show c0.readReg .rsi = pPtr + UInt64.ofNat (8 * (twoN - idx)) by simp [c0, readReg_setReg, hrsi],
        show c0.readReg .rax = s by simp [c0, readReg_setReg],
        addr_sub_limb pPtr (twoN - idx) step2 (by omega), show twoN - idx - step2 = twoN - (idx + step2) by omega]
    step_seq exec_subRR .rbx .rax _ _
    rw [show (c0.setReg .rsi p1').readReg .rbx = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx))) by simp [c0, readReg_setReg, hrbx],
        show (c0.setReg .rsi p1').readReg .rax = s by simp [c0, readReg_setReg],
        addr_sub_limb pPtr (twoN - (idx + idx)) step2 (by omega)]
    step_seq exec_subRR .rbx .rax _ _
    rw [show ((c0.setReg .rsi p1').setReg .rbx p2a).readReg .rbx = p2a by simp [readReg_setReg],
        show ((c0.setReg .rsi p1').setReg .rbx p2a).readReg .rax = s by simp [c0, readReg_setReg],
        addr_sub_limb pPtr (twoN - (idx + idx) - step2) step2 (by omega),
        show twoN - (idx + idx) - step2 - step2 = twoN - (idx + step2 + (idx + step2)) by omega]
    step_seq exec_subRR .r15 .rax _ _
    rw [show (((c0.setReg .rsi p1').setReg .rbx p2a).setReg .rbx p2').readReg .r15 = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx + idx))) by
          simp [c0, readReg_setReg, hr15],
        show (((c0.setReg .rsi p1').setReg .rbx p2a).setReg .rbx p2').readReg .rax = s by simp [c0, readReg_setReg],
        addr_sub_limb pPtr (twoN - (idx + idx + idx)) step2 (by omega)]
    step_seq exec_subRR .r15 .rax _ _
    rw [show ((((c0.setReg .rsi p1').setReg .rbx p2a).setReg .rbx p2').setReg .r15 p3a).readReg .r15 = p3a by simp [readReg_setReg],
        show ((((c0.setReg .rsi p1').setReg .rbx p2a).setReg .rbx p2').setReg .r15 p3a).readReg .rax = s by simp [c0, readReg_setReg],
        addr_sub_limb pPtr (twoN - (idx + idx + idx) - step2) step2 (by omega)]
    step_seq exec_subRR .r15 .rax _ _
    rw [show (((((c0.setReg .rsi p1').setReg .rbx p2a).setReg .rbx p2').setReg .r15 p3a).setReg .r15 p3b).readReg .r15 = p3b by simp [readReg_setReg],
        show (((((c0.setReg .rsi p1').setReg .rbx p2a).setReg .rbx p2').setReg .r15 p3a).setReg .r15 p3b).readReg .rax = s by simp [c0, readReg_setReg],
        addr_sub_limb pPtr (twoN - (idx + idx + idx) - step2 - step2) step2 (by omega),
        show twoN - (idx + idx + idx) - step2 - step2 - step2 = twoN - (idx + step2 + (idx + step2) + (idx + step2)) by omega]
    step_seq exec_lea64 .rdi _ _ _
    rw [show (Asm.mBase .rdi 8).eval c1 = bPtr + UInt64.ofNat (8 * (j0 + 1)) by
      rw [mBase_eval, show c1.readReg .rdi = st.core.readReg .rdi by simp [c1, c0, readReg_setReg], hrdi,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr j0 1 (by omega)]]
    step_seq exec_lea64 .r12 _ _ _
    rw [show (Asm.mBase .r12 8).eval (c1.setReg .rdi _) = bPtr + UInt64.ofNat (8 * (j0 + 1 + m)) by
      rw [mBase_eval, show (c1.setReg .rdi _).readReg .r12 = st.core.readReg .r12 by simp [c1, c0, readReg_setReg], hr12,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr (j0 + m) 1 (by omega),
          show j0 + m + 1 = j0 + 1 + m by omega]]
    step_seq exec_lea64 .r13 _ _ _
    rw [show (Asm.mBase .r13 8).eval ((c1.setReg .rdi _).setReg .r12 _) = bPtr + UInt64.ofNat (8 * (j0 + 1 + m + m)) by
      rw [mBase_eval, show ((c1.setReg .rdi _).setReg .r12 _).readReg .r13 = st.core.readReg .r13 by simp [c1, c0, readReg_setReg], hr13,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr (j0 + m + m) 1 (by omega),
          show j0 + m + m + 1 = j0 + 1 + m + m by omega]]
    step_seq exec_lea64 .r14 _ _ _
    rw [show (Asm.mBase .r14 8).eval (((c1.setReg .rdi _).setReg .r12 _).setReg .r13 _) = bPtr + UInt64.ofNat (8 * (j0 + 1 + m + m + m)) by
      rw [mBase_eval, show (((c1.setReg .rdi _).setReg .r12 _).setReg .r13 _).readReg .r14 = st.core.readReg .r14 by simp [c1, c0, readReg_setReg], hr14,
          show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl, addr_add_limb bPtr (j0 + m + m + m) 1 (by omega),
          show j0 + m + m + m + 1 = j0 + 1 + m + m + m by omega]]
    step_seq exec_dec64 .r8 _ _
    rw [show ((((c1.setReg .rdi _).setReg .r12 _).setReg .r13 _).setReg .r14 _).readReg .r8 = UInt64.ofNat cnt by
          simp [c1, c0, readReg_setReg, hr8]]
    exact execScalarSeq_nil _
  obtain ⟨rip3, cf3, hseq⟩ := hseq
  have hsub := u64_ofNat_sub1 hcnt
  refine ⟨_, hseq, by rw [aluFlags_sub_w64_zero, hsub], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c2, readReg_setReg]
  · simp [c2, readReg_setReg]
  · simp [c2, readReg_setReg]
  · simp [c2, readReg_setReg]
  · simp [c2, c1, readReg_setReg, p1']
  · simp [c2, c1, readReg_setReg, p2']
  · simp [c2, c1, readReg_setReg, p3']
  · simp [c2, c1, c0, readReg_setReg, hrbp]
  · simp [c2, c1, c0, readReg_setReg, hr9]
  · simp [c2, readReg_setReg, hsub]
  · simp [c2, c1, c0, readReg_setReg]

/-- Body execution theorem for `ixmp_ntt_dit_r4_scalar` stopping at `ditR4Kernel.offRet` (no `hret`). -/
theorem ixmp_ntt_dit_r4_scalar_body {PB PP : Nat → Prop}
    (textBase bPtr pPtr parPtr q q2 iJ iJq : Word)
    (buf pows stkInit : Array UInt64) (twoN m j0 idx0 step2 rem0 : Nat)
    (hmPos : 1 ≤ m)
    (hb : j0 + 3 * m + rem0 ≤ buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (idx0 + rem0 * step2) ≤ twoN) (hidxPos : 2 ≤ idx0) (hszStk : stkInit.size = 6)
    (hPB : ∀ t < rem0, PB (j0 + t) ∧ PB (j0 + t + m) ∧ PB (j0 + t + m + m) ∧ PB (j0 + t + m + m + m))
    (hPP : ∀ t < rem0, let i := idx0 + t * step2;
      PP (twoN - i) ∧ PP (twoN - i + 1) ∧ PP (twoN - (i + i)) ∧ PP (twoN - (i + i) + 1) ∧
      PP (twoN - (i + i + i)) ∧ PP (twoN - (i + i + i) + 1))
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRangesPL bPtr buf.size PB parPtr 6)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hmB : MemArrayS st0.core.memory bPtr buf PB) (hwB : MemWritableP st0.core.memory bPtr buf.size PB)
    (hmP : MemArrayS st0.core.memory pPtr pows PP)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRangesPL bPtr buf.size PB (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRangesPL pPtr pows.size PP (st0.core.readReg .rsp - 48) 6)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 6) :
    ∃ (fuel : Nat) (stR : ByteEval.State),
      ByteEval.run ixmp_ntt_dit_r4_scalar_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat ditR4Kernel.offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      MemArrayS stR.core.memory bPtr (ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 idx0 step2 rem0 hb hpHi hpLo hidxPos) PB ∧
      MemArrayS stR.core.memory pPtr pows PP ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
            stR.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
  have hnoB := hmB.noWrap; have hnoP := hmP.noWrap
  have hremLt : rem0 < 2 ^ 64 := by omega
  let rsp0 := st0.core.readReg .rsp; let stkBase := rsp0 - 48
  have hrspLo' : 48 ≤ rsp0.toNat := hrspLo
  have hrspAl' : rsp0.toNat % 8 = 0 := hrspAl
  have hrspNo' : rsp0.toNat + 8 ≤ 2 ^ 64 := hrspNo
  have hstkToNat : stkBase.toNat = rsp0.toNat - 48 := by
    simpa only [stkBase, show (48 : UInt64) = UInt64.ofNat 48 from rfl] using sub_u64_exact rsp0 48 hrspLo'
  have hdisjStkB' : DisjointRangesPL bPtr buf.size PB stkBase 7 := hdisjStkB
  have hdisjBStk6 : DisjointRangesPL bPtr buf.size PB stkBase 6 := by
    intro i hi hp; rcases hdisjStkB' i hi hp with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hdisjRet : DisjointRangesPL bPtr buf.size PB rsp0 1 := by
    intro i hi hp; rcases hdisjStkB' i hi hp with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  let saved : Array UInt64 :=
    #[st0.core.readReg .r15, st0.core.readReg .r14, st0.core.readReg .r13,
      st0.core.readReg .r12, st0.core.readReg .rbp, st0.core.readReg .rbx]
  let params : Array UInt64 := #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN]
  let Inv : Nat → Core → Prop := fun r core =>
    let j := j0 + (rem0 - r)
    let idx := idx0 + (rem0 - r) * step2
    ∃ (bufCur : Array UInt64) (hb' : j + 3 * m + r ≤ bufCur.size) (hpLo' : 3 * (idx + r * step2) ≤ twoN),
      bufCur.size = buf.size ∧
      ditInvR4Inner q q2 iJ iJq bufCur pows twoN m j idx step2 r hb' hpHi hpLo' (by omega) =
        ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 idx0 step2 rem0 hb hpHi hpLo hidxPos ∧
      MemArrayS core.memory bPtr bufCur PB ∧ MemWritableP core.memory bPtr buf.size PB ∧
      MemArrayS core.memory pPtr pows PP ∧ MemArray core.memory parPtr params ∧
      MemArray core.memory stkBase saved ∧
      core.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + m)) ∧
      core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + m + m)) ∧
      core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + m + m + m)) ∧
      core.readReg .rsi = pPtr + UInt64.ofNat (8 * (twoN - idx)) ∧
      core.readReg .rbx = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx))) ∧
      core.readReg .r15 = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx + idx))) ∧
      core.readReg .rbp = parPtr ∧ core.readReg .r9 = q2 ∧ core.readReg .r8 = UInt64.ofNat r ∧
      core.readReg .rsp = stkBase ∧
      (∀ retV, st0.core.memory.read64? rsp0 = .ok retV → core.memory.read64? rsp0 = .ok retV)
  let Post : Core → Prop := fun core =>
    core.readReg .rsp = rsp0 ∧ CalleeSavedPreserved st0.core core ∧
    MemArrayS core.memory bPtr (ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 idx0 step2 rem0 hb hpHi hpLo hidxPos) PB ∧
    MemArrayS core.memory pPtr pows PP ∧
    (∀ retV, st0.core.memory.read64? rsp0 = .ok retV → core.memory.read64? rsp0 = .ok retV)
  exact ditR4Kernel.run_body_spec ditR4_valid ditR4_linE ditR4_linB ditR4_linD ditR4_lenE ditR4_lenB ditR4_lenD
      textBase st0 rem0 hrip0 hremLt Inv Post
      (by
        obtain ⟨ripP, mP, hseqP, hmStkP, hothP, hmArrP, _, hmArrSP, hwArrPP⟩ :=
          exec_push6_ops_S stkInit st0 hszStk hrspLo hrspAl hrspNo hmStk hwStk
        let stP : ByteEval.State := { st0 with core := { st0.core.setReg .rsp stkBase with memory := mP }, rip := ripP }
        have hmParP : MemArray stP.core.memory parPtr params := hmArrP parPtr params hdisjStkPar hmPar
        obtain ⟨stE, hseqS, hzfS, hmemS, hrdiE, hr12E, hr13E, hr14E, hrsiE, hrbxE, hr15E, hrbpE, hr9E, hr8E, hrspE⟩ :=
          exec_ditR4_setup bPtr pPtr parPtr q q2 iJ iJq twoN m j0 idx0 step2 rem0 (by omega) (by omega) (by omega) stP hmParP
            (by simp [stP, readReg_withMem, readReg_setReg, hrdi])
            (by simp [stP, readReg_withMem, readReg_setReg, hrsi])
            (by simp [stP, readReg_withMem, readReg_setReg, hrdx])
            (by simp [stP, readReg_withMem, readReg_setReg, hrcx])
            (by simp [stP, readReg_withMem, readReg_setReg, hr8])
            (by simp [stP, readReg_withMem, readReg_setReg, hr9])
        refine ⟨stE, execScalarSeq_append push6_ops ditR4_setup hseqP hseqS, hzfS,
          buf, by simpa using hb, by simpa using hpLo, rfl, by simp,
          by rw [hmemS]; exact hmArrSP bPtr buf PB hdisjBStk6 hmB,
          by rw [hmemS]; exact hwArrPP bPtr buf.size PB hwB,
          by rw [hmemS]; exact hmArrSP pPtr pows PP hdisjStkP hmP,
          by rw [hmemS]; exact hmParP, by rw [hmemS]; exact hmStkP,
          by simpa using hrdiE, by simpa using hr12E, by simpa using hr13E, by simpa using hr14E,
          by simpa using hrsiE, by simpa using hrbxE, by simpa using hr15E,
          hrbpE, hr9E, hr8E, by rw [hrspE]; simp [stP, readReg_withMem, readReg_setReg],
          fun retV hrv => by rw [hmemS]; exact hothP rsp0 retV (Or.inl (by change stkBase.toNat + 8 * 6 ≤ rsp0.toNat; omega)) hrspAl' hrspNo' hrv⟩)
      (by
        intro r st hrle hinv
        obtain ⟨bufCur, hb', hpLo', hszC, heq, hmBC, hwBC, hmPC, hmParC, hmStkC,
                hrdiC, hr12C, hr13C, hr14C, hrsiC, hrbxC, hr15C, hrbpC, hr9C, hr8C, hrspC, hretC⟩ := hinv
        let j := j0 + (rem0 - (r + 1))
        let idx := idx0 + (rem0 - (r + 1)) * step2
        have hstepMul : (r + 1) * step2 = r * step2 + step2 := Nat.succ_mul r step2
        have hPBt := hPB (rem0 - (r + 1)) (by omega)
        have hPPt := hPP (rem0 - (r + 1)) (by omega)
        obtain ⟨st1, hs1, hmem1, hr11_1, hrax_1, hr10_1, hrdx_1, hrdi1, hr12_1, hr13_1, hr14_1,
                hrsi1, hrbx1, hr15_1, hrbp1, hr9_1, hr8_1, hrsp1⟩ :=
          exec_ditR4_part1 bPtr pPtr parPtr q q2 iJ iJq bufCur pows twoN m j idx step2
            (by omega) hpHi (by omega) (by omega) hPBt hPPt st hmBC hmPC hmParC
            hrdiC hr12C hr13C hr14C hrsiC hrbxC hr15C hrbpC hr9C
        obtain ⟨st2, hs2', hmB2, hwB2, hmP2, hmPar2, hrdi2, hr12_2, hr13_2, hr14_2,
                hrsi2, hrbx2, hr15_2, hrbp2, hr9_2, hr8_2, hrsp2, hmp2, hoth2⟩ :=
          exec_ditR4_part2 bPtr pPtr parPtr q q2 iJ iJq _ _ _ _ bufCur pows twoN m j step2 hmPos
            (by omega) hPBt (by rw [hszC]; exact hdisjBP) (by rw [hszC]; exact hdisjBPar) st1
            (by rw [hmem1]; exact hmBC) (by rw [hmem1, hszC]; exact hwBC)
            (by rw [hmem1]; exact hmPC) (by rw [hmem1]; exact hmParC)
            hr11_1 hrax_1 hr10_1 hrdx_1 (hrdi1.trans hrdiC) (hr12_1.trans hr12C) (hr13_1.trans hr13C)
            (hr14_1.trans hr14C) hrbp1 hr9_1
        obtain ⟨st3, hs3, hzf3, hmem3, hrdi3, hr12_3, hr13_3, hr14_3,
                hrsi3, hrbx3, hr15_3, hrbp3, hr9_3, hr8_3, hrsp3⟩ :=
          exec_ditR4_part3 bPtr pPtr parPtr q q2 iJ iJq twoN m j idx step2 (r + 1) (by omega)
            (by omega) (by omega) (by omega) st2 hmPar2
            (hrdi2.trans (hrdi1.trans hrdiC)) (hr12_2.trans (hr12_1.trans hr12C))
            (hr13_2.trans (hr13_1.trans hr13C)) (hr14_2.trans (hr14_1.trans hr14C))
            (hrsi2.trans (hrsi1.trans hrsiC)) (hrbx2.trans (hrbx1.trans hrbxC))
            (hr15_2.trans (hr15_1.trans hr15C)) hrbp2 hr9_2 (hr8_2.trans (hr8_1.trans hr8C))
        have hbody := execScalarSeq_append _ _ (execScalarSeq_append _ _ hs1 hs2') hs3
        have hjNext : j0 + (rem0 - r) = j + 1 := by omega
        have hiNext : idx0 + (rem0 - r) * step2 = idx + step2 := by
          have : rem0 - r = (rem0 - (r + 1)) + 1 := by omega
          rw [this, Nat.succ_mul]; omega
        have hmStk3 : MemArray st3.core.memory stkBase saved := by
          rw [hmem3]; exact hmp2 stkBase saved (by rw [hszC]; exact hdisjBStk6) (by rw [hmem1]; exact hmStkC)
        refine ⟨st3, hbody, by simpa using hzf3, _, ?_, by omega, ?_, ?_,
          by rw [hmem3]; exact hmB2, by rw [hmem3, ← hszC]; exact hwB2,
          by rw [hmem3]; exact hmP2, by rw [hmem3]; exact hmPar2, hmStk3,
          by rw [hrdi3, hjNext], by rw [hr12_3, hjNext], by rw [hr13_3, hjNext], by rw [hr14_3, hjNext],
          by rw [hrsi3, hiNext], by rw [hrbx3, hiNext], by rw [hr15_3, hiNext],
          hrbp3, hr9_3, by simpa using hr8_3, hrsp3.trans (hrsp2.trans (hrsp1.trans hrspC)),
          fun retV hrv => by rw [hmem3]; exact hoth2 _ retV (by rw [hszC]; exact hdisjRet) hrspAl' (by rw [hmem1]; exact hretC retV hrv)⟩
        · simp only [Array.size_set]; omega
        · simp [hszC]
        · rw [← heq]; dsimp only [ditInvR4Inner]; exact ditInvR4Inner_congr rfl hjNext hiNext)
      (by
        intro stD hinv
        obtain ⟨bufCur, _, _, _, heq, hmBC, _, hmPC, _, hmStkC, _, _, _, _, _, _, _, _, _, _, hrspC, hretC⟩ := hinv
        change bufCur = _ at heq; rw [heq] at hmBC
        obtain ⟨ripR, cR, hseqR, hmemR, hrspR, hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩ :=
          exec_pop6_ops (st0.core.readReg .r15) (st0.core.readReg .r14) (st0.core.readReg .r13)
            (st0.core.readReg .r12) (st0.core.readReg .rbp) (st0.core.readReg .rbx) rsp0 stD
            hrspLo' hrspNo' hrspC hmStkC
        exact ⟨_, hseqR, hrspR, ⟨hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩,
          by rw [hmemR]; exact hmBC, by rw [hmemR]; exact hmPC,
          fun retV hrv => by rw [hmemR]; exact hretC retV hrv⟩)

/-- **Theorem (`ixmp_ntt_dit_r4_scalar` refines `NttFast.ditInvR4Inner`)**:
Full machine-code refinement over `X86.Spec.specRun`, zero stack spills, unconditionally bit-exact. -/
theorem ixmp_ntt_dit_r4_scalar_refines
    (textBase retAddr bPtr pPtr parPtr q q2 iJ iJq : Word)
    (buf pows stkInit : Array UInt64) (twoN m j0 idx0 step2 rem0 : Nat)
    (hmPos : 1 ≤ m)
    (hb : j0 + 3 * m + rem0 ≤ buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (idx0 + rem0 * step2) ≤ twoN) (hidxPos : 2 ≤ idx0) (hszStk : stkInit.size = 6)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRanges bPtr buf.size parPtr 6)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hmB : MemArray st0.core.memory bPtr buf) (hwB : MemWritable st0.core.memory bPtr buf.size)
    (hmP : MemArray st0.core.memory pPtr pows)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRanges (st0.core.readReg .rsp - 48) 6 pPtr pows.size)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 6)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State),
      Spec.specRun ixmp_ntt_dit_r4_scalar_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      MemArray stF.core.memory bPtr (ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 idx0 step2 rem0 hb hpHi hpLo hidxPos) ∧
      MemArray stF.core.memory pPtr pows := by
  obtain ⟨fuelB, stR, hrunB, hripR, hrspR, hcsR, hmBR, hmPR, hretPres⟩ :=
    ixmp_ntt_dit_r4_scalar_body (PB := fun _ => True) (PP := fun _ => True)
      textBase bPtr pPtr parPtr q q2 iJ iJq buf pows stkInit twoN m j0 idx0 step2 rem0
      hmPos hb hpHi hpLo hidxPos hszStk
      (fun _ _ => ⟨trivial, trivial, trivial, trivial⟩)
      (fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
      hdisjBP (hdisjBPar.toPL hmB.noWrap) st0 hrip0 hmB.toS hwB.toP hmP.toS hmPar hrdi hrsi hrdx hrcx hr8 hr9
      hrspLo hrspAl hrspNo hmStk hwStk (hdisjStkB.toPL hmB.noWrap) (hdisjStkP.toPL_symm hmP.noWrap) hdisjStkPar
  obtain ⟨stF, hrunF, hripF, hcoreF⟩ :=
    ditR4Kernel.finish_ret ditR4_valid ditR4_lenE ditR4_lenB ditR4_lenD hrunB hripR
      (by rw [hrspR]; exact hretPres retAddr hret)
  refine ⟨fuelB + 1, stF, hrunF, hripF, ?_, ?_, ?_, ?_⟩
  · rw [hcoreF]; simp [readReg_setReg, hrspR]
  · rw [hcoreF]; exact calleeSaved_trans hcsR (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [readReg_setReg])
  · rw [hcoreF]; exact hmBR.toMemArray
  · rw [hcoreF]; exact hmPR.toMemArray

/-- Corollary refining `NttFast.ditInvR4InnerU32`. -/
theorem ixmp_ntt_dit_r4_scalar_refines_U32
    (textBase retAddr bPtr pPtr parPtr q q2 iJ iJq : Word)
    (buf pows stkInit : Array UInt64) (twoN m j0 idx0 step2 : UInt32) (rem0 : Nat)
    (hmPos : 1 ≤ m.toNat)
    (hb : j0.toNat + 3 * m.toNat + rem0 ≤ buf.size) (hb32 : j0.toNat + 3 * m.toNat + rem0 < 2 ^ 32)
    (hpHi : twoN.toNat ≤ pows.size) (hpLo : 3 * (idx0.toNat + rem0 * step2.toNat) ≤ twoN.toNat)
    (hidxPos : 2 ≤ idx0.toNat) (ht32 : twoN.toNat < 2 ^ 32) (hszStk : stkInit.size = 6)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRanges bPtr buf.size parPtr 6)
    (st0 : ByteEval.State) (hrip0 : st0.rip = textBase)
    (hmB : MemArray st0.core.memory bPtr buf) (hwB : MemWritable st0.core.memory bPtr buf.size)
    (hmP : MemArray st0.core.memory pPtr pows)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2.toNat, UInt64.ofNat twoN.toNat])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0.toNat))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m.toNat)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0.toNat)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRanges (st0.core.readReg .rsp - 48) 6 pPtr pows.size)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 6)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : ByteEval.State),
      Spec.specRun ixmp_ntt_dit_r4_scalar_bytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedPreserved st0.core stF.core ∧
      MemArray stF.core.memory bPtr (ditInvR4InnerU32 q q2 iJ iJq buf pows twoN m j0 idx0 step2 rem0 hb hb32 hpHi hpLo hidxPos ht32) ∧
      MemArray stF.core.memory pPtr pows := by
  rw [ditInvR4InnerU32_eq]
  exact ixmp_ntt_dit_r4_scalar_refines textBase retAddr bPtr pPtr parPtr q q2 iJ iJq buf pows stkInit
    twoN.toNat m.toNat j0.toNat idx0.toNat step2.toNat rem0 hmPos hb hpHi hpLo hidxPos hszStk
    hdisjBP hdisjBPar st0 hrip0 hmB hwB hmP hmPar hrdi hrsi hrdx hrcx hr8 hr9
    hrspLo hrspAl hrspNo hmStk hwStk hdisjStkB hdisjStkP hdisjStkPar hret

end IxCC.X86.IxMP.NttScalarKernels
