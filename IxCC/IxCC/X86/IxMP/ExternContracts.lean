import IxCC.Xv.Stacking.Proof.StepExtern
import IxCC.X86.IxMP.KernelBridge

/-!
# Certified `SafeStepsExternContract` Instances for All 16 Stage-1 `IxMP` Kernels

Instantiates the generic, enum-free `IxCC.Xv.Stacking.Proof.SafeStepsExternContract`
for all 16 Stage-1 machine-code-proved `IxMP` kernels (`10` `--isa modern` + `6`
`--isa avx512`) and proves `defaultEnv_contracts_ok` for arbitrary `Xv.LProgram`.
-/

set_option autoImplicit false

namespace IxCC.X86.IxMP.ExternContracts

open IxCC.X86
open IxCC.X86.Stream
open IxCC.X86.IxMP
open IxCC.X86.IxMP.Algs
open IxCC.X86.IxMP.CertBlobs
open IxCC.X86.IxMP.KernelBridge
open IxCC.Xv
open IxCC.Xv.Stacking.Proof
open IxMP.Spec
open IxMP.Mpn
open IxMP.Mpn.NttFast

/-! ## 1. Pure Arithmetic & Memory Byte-Level Helpers -/

private theorem mulWideHi_spec_eq (a b : Word) :
    ExternSpec.mulWideHi a b = IxMP.Word.mulWideHi a b := by
  apply UInt64.toNat_inj.mp
  rw [ExternSpec.mulWideHi, IxMP.Word.mulWideHi_toNat, UInt64.toNat_ofNat']
  have ha := UInt64.toNat_lt a; have hb := UInt64.toNat_lt b
  have hmul : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hmul)

private theorem add2Q_spec_eq (q2 a b : Word) :
    ExternSpec.add2Q q2 a b = NttFast.add2Q q2 a b := rfl

private theorem sub2Q_spec_eq (q2 a b : Word) :
    ExternSpec.sub2Q q2 a b = NttFast.sub2Q q2 a b := rfl

private theorem mulShoup_spec_eq (q w wq v : Word) :
    ExternSpec.mulShoup q w wq v = NttFast.mulShoup q w wq v := by
  simp only [ExternSpec.mulShoup, NttFast.mulShoup, mulWideHi_spec_eq]

private theorem mulMont_spec_eq (q qInv x y : Word) :
    ExternSpec.mulMont q qInv x y = NttFast.mulMont q qInv x y := by
  simp only [ExternSpec.mulMont, NttFast.mulMont, IxMP.Word.mulWideLo, mulWideHi_spec_eq]

private theorem read64_byte (m : Memory) (addr : Word) (off : Nat) (hoff : off < 8) :
    ((m.read64 addr) >>> UInt64.ofNat (8 * off)).toUInt8 = m.bytes (addr + UInt64.ofNat off) := by
  have hdef : m.read64 addr =
      (m.bytes (addr + UInt64.ofNat 0)).toUInt64 <<< UInt64.ofNat (8 * 0) |||
      (m.bytes (addr + UInt64.ofNat 1)).toUInt64 <<< UInt64.ofNat (8 * 1) |||
      (m.bytes (addr + UInt64.ofNat 2)).toUInt64 <<< UInt64.ofNat (8 * 2) |||
      (m.bytes (addr + UInt64.ofNat 3)).toUInt64 <<< UInt64.ofNat (8 * 3) |||
      (m.bytes (addr + UInt64.ofNat 4)).toUInt64 <<< UInt64.ofNat (8 * 4) |||
      (m.bytes (addr + UInt64.ofNat 5)).toUInt64 <<< UInt64.ofNat (8 * 5) |||
      (m.bytes (addr + UInt64.ofNat 6)).toUInt64 <<< UInt64.ofNat (8 * 6) |||
      (m.bytes (addr + UInt64.ofNat 7)).toUInt64 <<< UInt64.ofNat (8 * 7) := by
    change m.readLittle addr 8 = _
    simp only [Memory.readLittle, UInt64.zero_or]
  rw [hdef]
  have h8 : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off = 5 ∨ off = 6 ∨ off = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
      UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
      BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_umod,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    simp (discharger := omega) [decide_eq_true, decide_eq_false]

private theorem bytes_eq_of_read64_eq {m1 m2 : Memory} {addr : Word}
    (h : m1.read64 addr = m2.read64 addr) {off : Nat} (hoff : off < 8) :
    m1.bytes (addr + UInt64.ofNat off) = m2.bytes (addr + UInt64.ofNat off) := by
  rw [← read64_byte m1 addr off hoff, ← read64_byte m2 addr off hoff, h]

private theorem read64_congr_bytes {m1 m2 : Memory} {addr : Word}
    (h : ∀ off < 8, m1.bytes (addr + UInt64.ofNat off) = m2.bytes (addr + UInt64.ofNat off)) :
    m1.read64 addr = m2.read64 addr :=
  read64_congr h

private theorem getElem_set_ne' {xs : Array UInt64} {i j : Nat} {v : UInt64}
    {hi : i < xs.size} {hj : j < (xs.set i v hi).size} (hne : i ≠ j) :
    (xs.set i v hi)[j]'hj = xs[j]'(by rw [Array.size_set] at hj; exact hj) :=
  Array.getElem_set_ne hi (by rw [Array.size_set] at hj; exact hj) hne

private theorem natOfWindow_lt (arr : Array UInt64) :
    ∀ (len lo : Nat), natOfWindow arr lo len < (2 ^ 64) ^ len
  | 0, _ => by simp [natOfWindow]
  | len + 1, lo => by
      rw [IxMP.Spec.natOfWindow_succ, @Nat.pow_succ' (2 ^ 64) len]
      have h0 : (limbAt arr lo).toNat < 2 ^ 64 := UInt64.toNat_lt _
      have h1 : natOfWindow arr (lo + 1) len < (2 ^ 64) ^ len := natOfWindow_lt arr len (lo + 1)
      have h2 : 2 ^ 64 * natOfWindow arr (lo + 1) len ≤ 2 ^ 64 * ((2 ^ 64) ^ len - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hpos : 1 ≤ (2 ^ 64) ^ len := Nat.one_le_pow _ _ (by decide)
      have hmul : 2 ^ 64 * ((2 ^ 64) ^ len - 1) + 2 ^ 64 = 2 ^ 64 * (2 ^ 64) ^ len := by
        calc 2 ^ 64 * ((2 ^ 64) ^ len - 1) + 2 ^ 64
            = 2 ^ 64 * (((2 ^ 64) ^ len - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = 2 ^ 64 * (2 ^ 64) ^ len := by rw [Nat.sub_add_cancel hpos]
      omega

private theorem div_mod_unique {B a1 a2 q1 q2 : Nat}
    (h1 : a1 < B) (h2 : a2 < B) (heq : a1 + q1 * B = a2 + q2 * B) :
    a1 = a2 ∧ q1 = q2 := by
  have hB : 0 < B := by omega
  have hq : q1 = q2 := by
    have hd1 : (a1 + q1 * B) / B = q1 := by
      rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt h1, Nat.zero_add]
    have hd2 : (a2 + q2 * B) / B = q2 := by
      rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt h2, Nat.zero_add]
    rw [← hd1, heq, hd2]
  subst hq
  exact ⟨by omega, rfl⟩

private theorem array_eq_of_natOfWindow_eq {a b : Array UInt64} (hsz : a.size = b.size)
    (hnat : natOfWindow a 0 a.size = natOfWindow b 0 a.size) : a = b :=
  Algs.array_eq_of_natOfWindow_eq hsz 0 a.size (by omega)
    (fun i hi => by simp [limbAt, show ¬ i < a.size by omega, show ¬ i < b.size by omega]) hnat

private theorem addr_add_8 (base : Word) (i : Nat) (hno : base.toNat + 8 * (i + 1) < 2 ^ 64) :
    base + UInt64.ofNat (8 * i) + 8 = base + UInt64.ofNat (8 * (i + 1)) := by
  rw [UInt64.add_assoc]; congr 1
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', show (8 : UInt64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * (i + 1) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * i + 8 < 2 ^ 64 by omega)]
  omega

private theorem addr_add_mul (base : Word) (a b : Nat) (_hno : a + b < 2 ^ 64) :
    base + UInt64.ofNat a + UInt64.ofNat b = base + UInt64.ofNat (a + b) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]

private theorem addr_aligned_of_base {base : Word} (hal : base.toNat % 8 = 0) {k : Nat}
    (hno : base.toNat + 8 * k < 2 ^ 64) : (base + UInt64.ofNat (8 * k)) % 8 = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, addr_toNat hno]
  change (base.toNat + 8 * k) % 8 = 0
  omega

private theorem rd64_some_elim {m : Memory} {addr v : Word} (h : ExternSpec.rd64 m addr = some v) :
    (∀ off < 8, m.readable (addr + UInt64.ofNat off) = true) ∧ m.read64 addr = v := by
  unfold ExternSpec.rd64 Memory.read64? Memory.read? at h
  cases hall : Memory.rangeAllowed m.readable addr Width.w64.bytes with
  | false => simp [hall] at h
  | true =>
      simp only [hall, ↓reduceIte, Option.some.injEq] at h
      exact ⟨(rangeAllowed_iff m.readable addr 8).1 hall, h⟩

private theorem wr64_some_elim {m m' : Memory} {addr v : Word} (h : ExternSpec.wr64 m addr v = some m') :
    (∀ off < 8, m.writable (addr + UInt64.ofNat off) = true) ∧ m' = m.write64 addr v := by
  unfold ExternSpec.wr64 Memory.write64? Memory.write? at h
  cases hall : Memory.rangeAllowed m.writable addr Width.w64.bytes with
  | false => simp [hall] at h
  | true =>
      simp only [hall, ↓reduceIte, Option.some.injEq] at h
      exact ⟨(rangeAllowed_iff m.writable addr 8).1 hall, h.symm⟩

private theorem u64_add_stride_eq (base : Word) (j m k : Nat)
    (_hno : base.toNat + 8 * (j + k * m) < 2 ^ 64) :
    base + UInt64.ofNat (8 * j) + UInt64.ofNat (8 * (k * m)) = base + UInt64.ofNat (8 * (j + k * m)) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]; congr 1; congr 1; omega

private theorem read64_of_write64_ne_word {m : Memory} {base1 base2 : Word} {i1 i2 : Nat} {v : Word}
    (hal1 : base1.toNat % 8 = 0) (hal2 : base2.toNat % 8 = 0)
    (hno1 : base1.toNat + 8 * (i1 + 1) < 2 ^ 64) (hno2 : base2.toNat + 8 * (i2 + 1) < 2 ^ 64)
    (hne : base1.toNat + 8 * i1 ≠ base2.toNat + 8 * i2) :
    (m.write64 (base1 + UInt64.ofNat (8 * i1)) v).read64 (base2 + UInt64.ofNat (8 * i2)) =
      m.read64 (base2 + UInt64.ofNat (8 * i2)) := by
  apply Memory.read64_write64_ne
  · exact addr_aligned_of_base hal1 (by omega)
  · exact addr_aligned_of_base hal2 (by omega)
  · intro heq; have htn := congrArg UInt64.toNat heq
    rw [addr_toNat (by omega), addr_toNat (by omega)] at htn; exact hne htn.symm

private theorem inRange_of_limb {base : Word} {len i off : Nat}
    (hi : i < len) (hoff : off < 8) :
    inRange base (8 * len) (base + UInt64.ofNat (8 * i) + UInt64.ofNat off) := by
  refine ⟨8 * i + off, by omega, ?_⟩
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]

/-! ## 2. Bridges from `ExternSpec.loop*` to Array & Permission Specs -/

private theorem loopAddN_spec (dst a b : Word) (halD : dst.toNat % 8 = 0) (halA : a.toNat % 8 = 0)
    (halB : b.toNat % 8 = 0) (n : Nat)
    (hnoD : dst.toNat + 8 * n < 2 ^ 64) (hnoA : a.toNat + 8 * n < 2 ^ 64) (hnoB : b.toNat + 8 * n < 2 ^ 64)
    (hdisjA : DisjointRanges dst n a n) (hdisjB : DisjointRanges dst n b n) :
    ∀ (rem i : Nat) (c cOut : Word) (mem mem' : Memory),
      i + rem = n → c.toNat ≤ 1 →
      ExternSpec.loopAddN (dst + UInt64.ofNat (8 * i)) (a + UInt64.ofNat (8 * i)) (b + UInt64.ofNat (8 * i)) c rem mem = some (cOut, mem') →
      let aArr : Array UInt64 := Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))
      let bArr : Array UInt64 := Array.ofFn fun k : Fin n => mem.read64 (b + UInt64.ofNat (8 * k.val))
      let dstOut : Array UInt64 := Array.ofFn fun k : Fin n => mem'.read64 (dst + UInt64.ofNat (8 * k.val))
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.readable (a + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.readable (b + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.writable (dst + UInt64.ofNat (8 * k + off)) = true) ∧
      cOut.toNat ≤ 1 ∧
      natOfWindow dstOut i rem + cOut.toNat * (2 ^ 64) ^ rem =
        natOfWindow aArr i rem + natOfWindow bArr i rem + c.toNat ∧
      (∀ x, (∀ k, i ≤ k → k < n → ∀ off < 8, x ≠ dst + UInt64.ofNat (8 * k + off)) → mem'.bytes x = mem.bytes x)
  | 0, i, c, cOut, mem, mem', hi, hc, hloop => by
      simp only [ExternSpec.loopAddN, Option.some.injEq, Prod.mk.injEq] at hloop
      obtain ⟨rfl, rfl⟩ := hloop
      refine ⟨fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ _ => by omega, hc, by simp [natOfWindow], fun _ _ => rfl⟩
  | rem + 1, i, c, cOut, mem, mem', hi, hc, hloop => by
      simp only [ExternSpec.loopAddN, bind, Option.bind_eq_some_iff] at hloop
      obtain ⟨x, hx, y, hy, m1, hm1, hrest⟩ := hloop
      obtain ⟨hreadA0, hvalA0⟩ := rd64_some_elim hx
      obtain ⟨hreadB0, hvalB0⟩ := rd64_some_elim hy
      obtain ⟨hwrD0, rfl⟩ := wr64_some_elim hm1
      rw [addr_add_8 dst i (by omega), addr_add_8 a i (by omega), addr_add_8 b i (by omega)] at hrest
      have hc' : (ExternSpec.addCarryOut x y c).toNat ≤ 1 := by
        unfold ExternSpec.addCarryOut
        have hxLt := UInt64.toNat_lt x; have hyLt := UInt64.toNat_lt y
        have hdiv : (x.toNat + y.toNat + c.toNat) / 2 ^ 64 ≤ 1 := by omega
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hdiv
      have hstepNat : (ExternSpec.addCarryLo x y c).toNat + (ExternSpec.addCarryOut x y c).toNat * 2 ^ 64 =
          x.toNat + y.toNat + c.toNat := by
        have hxLt := UInt64.toNat_lt x; have hyLt := UInt64.toNat_lt y
        have hdiv : (x.toNat + y.toNat + c.toNat) / 2 ^ 64 ≤ 1 := by omega
        have hlo : (ExternSpec.addCarryLo x y c).toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ 64 := by
          unfold ExternSpec.addCarryLo
          simp only [UInt64.toNat_add]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hhi : (ExternSpec.addCarryOut x y c).toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ 64 := by
          unfold ExternSpec.addCarryOut
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [hlo, hhi]
        have hdm := Nat.div_add_mod (x.toNat + y.toNat + c.toNat) (2 ^ 64)
        omega
      obtain ⟨hrA, hrB, hwD, hcOut, hnatR, hbytesR⟩ :=
        loopAddN_spec dst a b halD halA halB n hnoD hnoA hnoB hdisjA hdisjB rem (i + 1)
          (ExternSpec.addCarryOut x y c) cOut (mem.write64 (dst + UInt64.ofNat (8 * i)) (ExternSpec.addCarryLo x y c)) mem'
          (by omega) hc' hrest
      have hneA : ∀ k < n, dst.toNat + 8 * i ≠ a.toNat + 8 * k := fun k hk => by rcases hdisjA with h | h <;> omega
      have hneB : ∀ k < n, dst.toNat + 8 * i ≠ b.toNat + 8 * k := fun k hk => by rcases hdisjB with h | h <;> omega
      have hbytesOut : ∀ z, (∀ k, i ≤ k → k < n → ∀ off < 8, z ≠ dst + UInt64.ofNat (8 * k + off)) → mem'.bytes z = mem.bytes z := by
        intro z hz
        rw [hbytesR z (fun k hk1 hk2 off hoff => hz k (by omega) hk2 off hoff)]
        apply Memory.write64_bytes_outside
        intro off hoff
        rw [addr_add_mul dst (8 * i) off (by omega)]
        exact hz i (Nat.le_refl _) (by omega) off hoff
      have hreadD0 : mem'.read64 (dst + UInt64.ofNat (8 * i)) = ExternSpec.addCarryLo x y c := by
        have hkeep : mem'.read64 (dst + UInt64.ofNat (8 * i)) =
            (mem.write64 (dst + UInt64.ofNat (8 * i)) (ExternSpec.addCarryLo x y c)).read64 (dst + UInt64.ofNat (8 * i)) := by
          apply read64_congr_bytes
          intro off hoff
          apply hbytesR
          intro k hk1 hk2 off2 hoff2 heq
          have htn := congrArg UInt64.toNat heq
          rw [addr_add_mul dst (8 * i) off (by omega), addr_toNat (by omega), addr_toNat (by omega)] at htn
          omega
        rw [hkeep, Memory.read64_write64]
      refine ⟨fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 off hoff => ?_, hcOut, ?_, hbytesOut⟩
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul a (8 * k) off (by omega)]; exact hreadA0 off hoff
        · exact hrA k (by omega) hk2 off hoff
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul b (8 * k) off (by omega)]; exact hreadB0 off hoff
        · exact hrB k (by omega) hk2 off hoff
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul dst (8 * k) off (by omega)]; exact hwrD0 off hoff
        · exact hwD k (by omega) hk2 off hoff
      · rw [IxMP.Spec.natOfWindow_succ, IxMP.Spec.natOfWindow_succ, IxMP.Spec.natOfWindow_succ, @Nat.pow_succ' (2 ^ 64) rem]
        have hltI : i < n := by omega
        have hlD : limbAt (Array.ofFn fun k : Fin n => mem'.read64 (dst + UInt64.ofNat (8 * k.val))) i = ExternSpec.addCarryLo x y c := by
          simp only [limbAt, Array.size_ofFn, hltI, ↓reduceDIte, Array.getElem_ofFn]; exact hreadD0
        have hlA : limbAt (Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))) i = x := by
          simp only [limbAt, Array.size_ofFn, hltI, ↓reduceDIte, Array.getElem_ofFn]; exact hvalA0
        have hlB : limbAt (Array.ofFn fun k : Fin n => mem.read64 (b + UInt64.ofNat (8 * k.val))) i = y := by
          simp only [limbAt, Array.size_ofFn, hltI, ↓reduceDIte, Array.getElem_ofFn]; exact hvalB0
        have hconA : natOfWindow (Array.ofFn fun k : Fin n => (mem.write64 (dst + UInt64.ofNat (8 * i)) (ExternSpec.addCarryLo x y c)).read64 (a + UInt64.ofNat (8 * k.val))) (i + 1) rem =
            natOfWindow (Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))) (i + 1) rem := by
          apply IxMP.Spec.natOfWindow_congr
          intro k hk1
          have hkn : i + 1 + k < n := by omega
          simp only [limbAt, Array.size_ofFn, hkn, ↓reduceDIte, Array.getElem_ofFn]
          exact read64_of_write64_ne_word halD halA (by omega) (by omega) (hneA (i + 1 + k) hkn)
        have hconB : natOfWindow (Array.ofFn fun k : Fin n => (mem.write64 (dst + UInt64.ofNat (8 * i)) (ExternSpec.addCarryLo x y c)).read64 (b + UInt64.ofNat (8 * k.val))) (i + 1) rem =
            natOfWindow (Array.ofFn fun k : Fin n => mem.read64 (b + UInt64.ofNat (8 * k.val))) (i + 1) rem := by
          apply IxMP.Spec.natOfWindow_congr
          intro k hk1
          have hkn : i + 1 + k < n := by omega
          simp only [limbAt, Array.size_ofFn, hkn, ↓reduceDIte, Array.getElem_ofFn]
          exact read64_of_write64_ne_word halD halB (by omega) (by omega) (hneB (i + 1 + k) hkn)
        rw [hconA, hconB] at hnatR
        rw [hlD, hlA, hlB]
        have hmul := congrArg (2 ^ 64 * ·) hnatR
        simp only [Nat.mul_add] at hmul
        have hcomm1 : 2 ^ 64 * (cOut.toNat * (2 ^ 64) ^ rem) = cOut.toNat * (2 ^ 64 * (2 ^ 64) ^ rem) := Nat.mul_left_comm ..
        have hcomm2 : 2 ^ 64 * (ExternSpec.addCarryOut x y c).toNat = (ExternSpec.addCarryOut x y c).toNat * 2 ^ 64 := Nat.mul_comm ..
        omega

private theorem loopSubN_spec (dst a b : Word) (halD : dst.toNat % 8 = 0) (halA : a.toNat % 8 = 0)
    (halB : b.toNat % 8 = 0) (n : Nat)
    (hnoD : dst.toNat + 8 * n < 2 ^ 64) (hnoA : a.toNat + 8 * n < 2 ^ 64) (hnoB : b.toNat + 8 * n < 2 ^ 64)
    (hdisjA : DisjointRanges dst n a n) (hdisjB : DisjointRanges dst n b n) :
    ∀ (rem i : Nat) (c cOut : Word) (mem mem' : Memory),
      i + rem = n → c.toNat ≤ 1 →
      ExternSpec.loopSubN (dst + UInt64.ofNat (8 * i)) (a + UInt64.ofNat (8 * i)) (b + UInt64.ofNat (8 * i)) c rem mem = some (cOut, mem') →
      let aArr : Array UInt64 := Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))
      let bArr : Array UInt64 := Array.ofFn fun k : Fin n => mem.read64 (b + UInt64.ofNat (8 * k.val))
      let dstOut : Array UInt64 := Array.ofFn fun k : Fin n => mem'.read64 (dst + UInt64.ofNat (8 * k.val))
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.readable (a + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.readable (b + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.writable (dst + UInt64.ofNat (8 * k + off)) = true) ∧
      cOut.toNat ≤ 1 ∧
      natOfWindow dstOut i rem + natOfWindow bArr i rem + c.toNat =
        natOfWindow aArr i rem + cOut.toNat * (2 ^ 64) ^ rem ∧
      (∀ x, (∀ k, i ≤ k → k < n → ∀ off < 8, x ≠ dst + UInt64.ofNat (8 * k + off)) → mem'.bytes x = mem.bytes x)
  | 0, i, c, cOut, mem, mem', hi, hc, hloop => by
      simp only [ExternSpec.loopSubN, Option.some.injEq, Prod.mk.injEq] at hloop
      obtain ⟨rfl, rfl⟩ := hloop
      refine ⟨fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ _ => by omega, hc, by simp [natOfWindow], fun _ _ => rfl⟩
  | rem + 1, i, c, cOut, mem, mem', hi, hc, hloop => by
      simp only [ExternSpec.loopSubN, bind, Option.bind_eq_some_iff] at hloop
      obtain ⟨x, hx, y, hy, m1, hm1, hrest⟩ := hloop
      obtain ⟨hreadA0, hvalA0⟩ := rd64_some_elim hx
      obtain ⟨hreadB0, hvalB0⟩ := rd64_some_elim hy
      obtain ⟨hwrD0, rfl⟩ := wr64_some_elim hm1
      rw [addr_add_8 dst i (by omega), addr_add_8 a i (by omega), addr_add_8 b i (by omega)] at hrest
      have hc' : (ExternSpec.subBorrowOut x y c).toNat ≤ 1 := by
        unfold ExternSpec.subBorrowOut; split <;> decide
      have hstepNat : (ExternSpec.subBorrowLo x y c).toNat + y.toNat + c.toNat =
          x.toNat + (ExternSpec.subBorrowOut x y c).toNat * 2 ^ 64 := by
        have hsbb := Algs.sbb_step_nat x y (decide (c.toNat = 1))
        dsimp only at hsbb
        have hce : (if decide (c.toNat = 1) = true then 1 else 0 : Nat) = c.toNat := by
          by_cases h : c.toNat = 1 <;> simp [h] <;> omega
        have hceW : (if decide (c.toNat = 1) = true then (1 : UInt64) else 0) = c := by
          apply UInt64.toNat_inj.mp
          by_cases h : c.toNat = 1
          · simp [h]
          · simp [h]; change 0 = c.toNat; omega
        have houtE : (ExternSpec.subBorrowOut x y c).toNat = if decide (x.toNat < y.toNat + c.toNat) = true then 1 else 0 := by
          unfold ExternSpec.subBorrowOut
          by_cases h : x.toNat < y.toNat + c.toNat <;> simp [h]
        rw [hce, hceW] at hsbb
        rw [ExternSpec.subBorrowLo, houtE]
        exact hsbb
      obtain ⟨hrA, hrB, hwD, hcOut, hnatR, hbytesR⟩ :=
        loopSubN_spec dst a b halD halA halB n hnoD hnoA hnoB hdisjA hdisjB rem (i + 1)
          (ExternSpec.subBorrowOut x y c) cOut (mem.write64 (dst + UInt64.ofNat (8 * i)) (ExternSpec.subBorrowLo x y c)) mem'
          (by omega) hc' hrest
      have hneA : ∀ k < n, dst.toNat + 8 * i ≠ a.toNat + 8 * k := fun k hk => by rcases hdisjA with h | h <;> omega
      have hneB : ∀ k < n, dst.toNat + 8 * i ≠ b.toNat + 8 * k := fun k hk => by rcases hdisjB with h | h <;> omega
      have hbytesOut : ∀ z, (∀ k, i ≤ k → k < n → ∀ off < 8, z ≠ dst + UInt64.ofNat (8 * k + off)) → mem'.bytes z = mem.bytes z := by
        intro z hz
        rw [hbytesR z (fun k hk1 hk2 off hoff => hz k (by omega) hk2 off hoff)]
        apply Memory.write64_bytes_outside
        intro off hoff
        rw [addr_add_mul dst (8 * i) off (by omega)]
        exact hz i (Nat.le_refl _) (by omega) off hoff
      have hreadD0 : mem'.read64 (dst + UInt64.ofNat (8 * i)) = ExternSpec.subBorrowLo x y c := by
        have hkeep : mem'.read64 (dst + UInt64.ofNat (8 * i)) =
            (mem.write64 (dst + UInt64.ofNat (8 * i)) (ExternSpec.subBorrowLo x y c)).read64 (dst + UInt64.ofNat (8 * i)) := by
          apply read64_congr_bytes
          intro off hoff; apply hbytesR
          intro k hk1 hk2 off2 hoff2 heq
          have htn := congrArg UInt64.toNat heq
          rw [addr_add_mul dst (8 * i) off (by omega), addr_toNat (by omega), addr_toNat (by omega)] at htn; omega
        rw [hkeep, Memory.read64_write64]
      refine ⟨fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 off hoff => ?_, hcOut, ?_, hbytesOut⟩
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul a (8 * k) off (by omega)]; exact hreadA0 off hoff
        · exact hrA k (by omega) hk2 off hoff
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul b (8 * k) off (by omega)]; exact hreadB0 off hoff
        · exact hrB k (by omega) hk2 off hoff
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul dst (8 * k) off (by omega)]; exact hwrD0 off hoff
        · exact hwD k (by omega) hk2 off hoff
      · rw [IxMP.Spec.natOfWindow_succ, IxMP.Spec.natOfWindow_succ, IxMP.Spec.natOfWindow_succ, @Nat.pow_succ' (2 ^ 64) rem]
        have hltI : i < n := by omega
        have hlD : limbAt (Array.ofFn fun k : Fin n => mem'.read64 (dst + UInt64.ofNat (8 * k.val))) i = ExternSpec.subBorrowLo x y c := by
          simp only [limbAt, Array.size_ofFn, hltI, ↓reduceDIte, Array.getElem_ofFn]; exact hreadD0
        have hlA : limbAt (Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))) i = x := by
          simp only [limbAt, Array.size_ofFn, hltI, ↓reduceDIte, Array.getElem_ofFn]; exact hvalA0
        have hlB : limbAt (Array.ofFn fun k : Fin n => mem.read64 (b + UInt64.ofNat (8 * k.val))) i = y := by
          simp only [limbAt, Array.size_ofFn, hltI, ↓reduceDIte, Array.getElem_ofFn]; exact hvalB0
        have hconA : natOfWindow (Array.ofFn fun k : Fin n => (mem.write64 (dst + UInt64.ofNat (8 * i)) (ExternSpec.subBorrowLo x y c)).read64 (a + UInt64.ofNat (8 * k.val))) (i + 1) rem =
            natOfWindow (Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))) (i + 1) rem := by
          apply IxMP.Spec.natOfWindow_congr; intro k hk1; have hkn : i + 1 + k < n := by omega
          simp only [limbAt, Array.size_ofFn, hkn, ↓reduceDIte, Array.getElem_ofFn]
          exact read64_of_write64_ne_word halD halA (by omega) (by omega) (hneA (i + 1 + k) hkn)
        have hconB : natOfWindow (Array.ofFn fun k : Fin n => (mem.write64 (dst + UInt64.ofNat (8 * i)) (ExternSpec.subBorrowLo x y c)).read64 (b + UInt64.ofNat (8 * k.val))) (i + 1) rem =
            natOfWindow (Array.ofFn fun k : Fin n => mem.read64 (b + UInt64.ofNat (8 * k.val))) (i + 1) rem := by
          apply IxMP.Spec.natOfWindow_congr; intro k hk1; have hkn : i + 1 + k < n := by omega
          simp only [limbAt, Array.size_ofFn, hkn, ↓reduceDIte, Array.getElem_ofFn]
          exact read64_of_write64_ne_word halD halB (by omega) (by omega) (hneB (i + 1 + k) hkn)
        rw [hconA, hconB] at hnatR
        rw [hlD, hlA, hlB]
        have hmul := congrArg (2 ^ 64 * ·) hnatR
        simp only [Nat.mul_add] at hmul
        have hcomm1 : 2 ^ 64 * (cOut.toNat * (2 ^ 64) ^ rem) = cOut.toNat * (2 ^ 64 * (2 ^ 64) ^ rem) := Nat.mul_left_comm ..
        have hcomm2 : 2 ^ 64 * (ExternSpec.subBorrowOut x y c).toNat = (ExternSpec.subBorrowOut x y c).toNat * 2 ^ 64 := Nat.mul_comm ..
        omega

private theorem loopAddMul1_spec (dst a m : Word) (halD : dst.toNat % 8 = 0) (halA : a.toNat % 8 = 0)
    (n : Nat) (hnoD : dst.toNat + 8 * n < 2 ^ 64) (hnoA : a.toNat + 8 * n < 2 ^ 64)
    (hdisj : DisjointRanges dst n a n) :
    ∀ (rem i : Nat) (c cOut : Word) (mem mem' : Memory),
      i + rem = n →
      ExternSpec.loopAddMul1 (dst + UInt64.ofNat (8 * i)) (a + UInt64.ofNat (8 * i)) m c rem mem = some (cOut, mem') →
      let dstArr : Array UInt64 := Array.ofFn fun k : Fin n => mem.read64 (dst + UInt64.ofNat (8 * k.val))
      let aArr : Array UInt64 := Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))
      let dstOut : Array UInt64 := Array.ofFn fun k : Fin n => mem'.read64 (dst + UInt64.ofNat (8 * k.val))
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.readable (dst + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.readable (a + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.writable (dst + UInt64.ofNat (8 * k + off)) = true) ∧
      natOfWindow dstOut i rem + cOut.toNat * (2 ^ 64) ^ rem =
        natOfWindow dstArr i rem + natOfWindow aArr i rem * m.toNat + c.toNat ∧
      (∀ x, (∀ k, i ≤ k → k < n → ∀ off < 8, x ≠ dst + UInt64.ofNat (8 * k + off)) → mem'.bytes x = mem.bytes x)
  | 0, i, c, cOut, mem, mem', hi, hloop => by
      simp only [ExternSpec.loopAddMul1, Option.some.injEq, Prod.mk.injEq] at hloop
      obtain ⟨rfl, rfl⟩ := hloop
      refine ⟨fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ _ => by omega, by simp [natOfWindow], fun _ _ => rfl⟩
  | rem + 1, i, c, cOut, mem, mem', hi, hloop => by
      simp only [ExternSpec.loopAddMul1, bind, Option.bind_eq_some_iff] at hloop
      obtain ⟨d, hd, x, hx, m1, hm1, hrest⟩ := hloop
      obtain ⟨hreadD0, hvalD0⟩ := rd64_some_elim hd
      obtain ⟨hreadA0, hvalA0⟩ := rd64_some_elim hx
      obtain ⟨hwrD0, rfl⟩ := wr64_some_elim hm1
      rw [addr_add_8 dst i (by omega), addr_add_8 a i (by omega)] at hrest
      let tot := d.toNat + x.toNat * m.toNat + c.toNat
      let r := UInt64.ofNat tot
      let c' := UInt64.ofNat (tot / 2 ^ 64)
      have htotLt : tot < 2 ^ 128 := by
        have := Algs.addmul1_step_bound d x m c; omega
      have hstepNat : r.toNat + c'.toNat * 2 ^ 64 = d.toNat + x.toNat * m.toNat + c.toNat := by
        have hr : r.toNat = tot % 2 ^ 64 := UInt64.toNat_ofNat'
        have hc' : c'.toNat = tot / 2 ^ 64 := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [hr, hc']
        have hdm := Nat.div_add_mod tot (2 ^ 64)
        omega
      obtain ⟨hrD, hrA, hwD, hnatR, hbytesR⟩ :=
        loopAddMul1_spec dst a m halD halA n hnoD hnoA hdisj rem (i + 1) c' cOut
          (mem.write64 (dst + UInt64.ofNat (8 * i)) r) mem' (by omega) hrest
      have hneA : ∀ k < n, dst.toNat + 8 * i ≠ a.toNat + 8 * k := fun k hk => by rcases hdisj with h | h <;> omega
      have hbytesOut : ∀ z, (∀ k, i ≤ k → k < n → ∀ off < 8, z ≠ dst + UInt64.ofNat (8 * k + off)) → mem'.bytes z = mem.bytes z := by
        intro z hz
        rw [hbytesR z (fun k hk1 hk2 off hoff => hz k (by omega) hk2 off hoff)]
        apply Memory.write64_bytes_outside
        intro off hoff; rw [addr_add_mul dst (8 * i) off (by omega)]
        exact hz i (Nat.le_refl _) (by omega) off hoff
      have hreadDOut : mem'.read64 (dst + UInt64.ofNat (8 * i)) = r := by
        have hkeep : mem'.read64 (dst + UInt64.ofNat (8 * i)) =
            (mem.write64 (dst + UInt64.ofNat (8 * i)) r).read64 (dst + UInt64.ofNat (8 * i)) := by
          apply read64_congr_bytes; intro off hoff; apply hbytesR
          intro k hk1 hk2 off2 hoff2 heq
          have htn := congrArg UInt64.toNat heq
          rw [addr_add_mul dst (8 * i) off (by omega), addr_toNat (by omega), addr_toNat (by omega)] at htn; omega
        rw [hkeep, Memory.read64_write64]
      refine ⟨fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 off hoff => ?_, ?_, hbytesOut⟩
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul dst (8 * k) off (by omega)]; exact hreadD0 off hoff
        · exact hrD k (by omega) hk2 off hoff
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul a (8 * k) off (by omega)]; exact hreadA0 off hoff
        · exact hrA k (by omega) hk2 off hoff
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul dst (8 * k) off (by omega)]; exact hwrD0 off hoff
        · exact hwD k (by omega) hk2 off hoff
      · rw [IxMP.Spec.natOfWindow_succ, IxMP.Spec.natOfWindow_succ, IxMP.Spec.natOfWindow_succ, @Nat.pow_succ' (2 ^ 64) rem, Nat.add_mul]
        have hltI : i < n := by omega
        have hlDOut : limbAt (Array.ofFn fun k : Fin n => mem'.read64 (dst + UInt64.ofNat (8 * k.val))) i = r := by
          simp only [limbAt, Array.size_ofFn, hltI, ↓reduceDIte, Array.getElem_ofFn]; exact hreadDOut
        have hlD : limbAt (Array.ofFn fun k : Fin n => mem.read64 (dst + UInt64.ofNat (8 * k.val))) i = d := by
          simp only [limbAt, Array.size_ofFn, hltI, ↓reduceDIte, Array.getElem_ofFn]; exact hvalD0
        have hlA : limbAt (Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))) i = x := by
          simp only [limbAt, Array.size_ofFn, hltI, ↓reduceDIte, Array.getElem_ofFn]; exact hvalA0
        have hconD : natOfWindow (Array.ofFn fun k : Fin n => (mem.write64 (dst + UInt64.ofNat (8 * i)) r).read64 (dst + UInt64.ofNat (8 * k.val))) (i + 1) rem =
            natOfWindow (Array.ofFn fun k : Fin n => mem.read64 (dst + UInt64.ofNat (8 * k.val))) (i + 1) rem := by
          apply IxMP.Spec.natOfWindow_congr; intro k hk1; have hkn : i + 1 + k < n := by omega
          simp only [limbAt, Array.size_ofFn, hkn, ↓reduceDIte, Array.getElem_ofFn]
          exact read64_of_write64_ne_word halD halD (by omega) (by omega) (by omega)
        have hconA : natOfWindow (Array.ofFn fun k : Fin n => (mem.write64 (dst + UInt64.ofNat (8 * i)) r).read64 (a + UInt64.ofNat (8 * k.val))) (i + 1) rem =
            natOfWindow (Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))) (i + 1) rem := by
          apply IxMP.Spec.natOfWindow_congr; intro k hk1; have hkn : i + 1 + k < n := by omega
          simp only [limbAt, Array.size_ofFn, hkn, ↓reduceDIte, Array.getElem_ofFn]
          exact read64_of_write64_ne_word halD halA (by omega) (by omega) (hneA (i + 1 + k) hkn)
        rw [hconD, hconA] at hnatR
        rw [hlDOut, hlD, hlA]
        have hmul := congrArg (2 ^ 64 * ·) hnatR
        simp only [Nat.mul_add] at hmul
        have hcomm1 : 2 ^ 64 * (cOut.toNat * (2 ^ 64) ^ rem) = cOut.toNat * (2 ^ 64 * (2 ^ 64) ^ rem) := Nat.mul_left_comm ..
        have hcomm2 : 2 ^ 64 * c'.toNat = c'.toNat * 2 ^ 64 := Nat.mul_comm ..
        have hcomm3 : 2 ^ 64 * (natOfWindow (Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))) (i + 1) rem * m.toNat) =
            2 ^ 64 * natOfWindow (Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))) (i + 1) rem * m.toNat :=
          (Nat.mul_assoc ..).symm
        omega

private theorem loopAddMul2_spec (dst a m0 m1 : Word) (halD : dst.toNat % 8 = 0) (halA : a.toNat % 8 = 0)
    (n : Nat) (hnoD : dst.toNat + 8 * (n + 2) < 2 ^ 64) (hnoA : a.toNat + 8 * n < 2 ^ 64)
    (hdisj : DisjointRanges dst (n + 2) a n) :
    ∀ (rem i : Nat) (c0 c1 cOut : Word) (mem mem' : Memory),
      i + rem = n →
      ExternSpec.loopAddMul2 (dst + UInt64.ofNat (8 * i)) (a + UInt64.ofNat (8 * i)) m0 m1 c0 c1 rem mem = some (cOut, mem') →
      let dstArr : Array UInt64 := Array.ofFn fun k : Fin (n + 2) => mem.read64 (dst + UInt64.ofNat (8 * k.val))
      let aArr : Array UInt64 := Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))
      let dstOut : Array UInt64 := Array.ofFn fun k : Fin (n + 2) => mem'.read64 (dst + UInt64.ofNat (8 * k.val))
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.readable (dst + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.readable (a + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, i ≤ k → k < n + 2 → ∀ off < 8, mem.writable (dst + UInt64.ofNat (8 * k + off)) = true) ∧
      cOut = limbAt dstOut (n + 1) ∧
      natOfWindow dstOut i (rem + 2) =
        natOfWindow dstArr i rem + natOfWindow aArr i rem * (m0.toNat + 2 ^ 64 * m1.toNat) +
          c0.toNat + 2 ^ 64 * c1.toNat ∧
      (∀ x, (∀ k, i ≤ k → k < n + 2 → ∀ off < 8, x ≠ dst + UInt64.ofNat (8 * k + off)) → mem'.bytes x = mem.bytes x)
  | 0, i, c0, c1, cOut, mem, mem', hi, hloop => by
      have hin : i = n := by omega
      subst hin
      simp only [ExternSpec.loopAddMul2, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hloop
      obtain ⟨m1', hm1, m2', hm2, rfl, rfl⟩ := hloop
      obtain ⟨hw0, rfl⟩ := wr64_some_elim hm1
      rw [addr_add_8 dst i (by omega)] at hm2
      obtain ⟨hw1, rfl⟩ := wr64_some_elim hm2
      have hrd1 : ((mem.write64 (dst + UInt64.ofNat (8 * i)) c0).write64 (dst + UInt64.ofNat (8 * (i + 1))) c1).read64
          (dst + UInt64.ofNat (8 * (i + 1))) = c1 := Memory.read64_write64 _ _ _
      have hrd0 : ((mem.write64 (dst + UInt64.ofNat (8 * i)) c0).write64 (dst + UInt64.ofNat (8 * (i + 1))) c1).read64
          (dst + UInt64.ofNat (8 * i)) = c0 := by
        rw [read64_of_write64_ne_word halD halD (by omega) (by omega) (by omega), Memory.read64_write64]
      have hl0 : limbAt (Array.ofFn fun k : Fin (i + 2) => ((mem.write64 (dst + UInt64.ofNat (8 * i)) c0).write64 (dst + UInt64.ofNat (8 * (i + 1))) c1).read64 (dst + UInt64.ofNat (8 * k.val))) i = c0 := by
        simp only [limbAt, Array.size_ofFn, show i < i + 2 by omega, ↓reduceDIte, Array.getElem_ofFn]; exact hrd0
      have hl1 : limbAt (Array.ofFn fun k : Fin (i + 2) => ((mem.write64 (dst + UInt64.ofNat (8 * i)) c0).write64 (dst + UInt64.ofNat (8 * (i + 1))) c1).read64 (dst + UInt64.ofNat (8 * k.val))) (i + 1) = c1 := by
        simp only [limbAt, Array.size_ofFn, show i + 1 < i + 2 by omega, ↓reduceDIte, Array.getElem_ofFn]; exact hrd1
      refine ⟨fun _ _ _ => by omega, fun _ _ _ => by omega, fun k hk1 hk2 off hoff => ?_, hl1.symm, ?_, fun x hx => ?_⟩
      · by_cases hki : k = i
        · rw [hki, ← addr_add_mul dst (8 * i) off (by omega)]; exact hw0 off hoff
        · have hk1' : k = i + 1 := by omega
          subst hk1'; rw [← addr_add_mul dst (8 * (i + 1)) off (by omega)]; exact hw1 off hoff
      · rw [IxMP.Spec.natOfWindow_succ, IxMP.Spec.natOfWindow_succ]
        simp only [natOfWindow, Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
        rw [hl0, hl1]
      · rw [Memory.write64_bytes_outside _ _ _ _ (fun off hoff => by
          rw [addr_add_mul dst (8 * (i + 1)) off (by omega)]; exact hx (i + 1) (by omega) (by omega) off hoff)]
        exact Memory.write64_bytes_outside _ _ _ _ (fun off hoff => by
          rw [addr_add_mul dst (8 * i) off (by omega)]; exact hx i (Nat.le_refl _) (by omega) off hoff)
  | rem + 1, i, c0, c1, cOut, mem, mem', hi, hloop => by
      simp only [ExternSpec.loopAddMul2, bind, Option.bind_eq_some_iff] at hloop
      obtain ⟨d, hd, x, hx, m1', hm1, hrest⟩ := hloop
      obtain ⟨hreadD0, hvalD0⟩ := rd64_some_elim hd
      obtain ⟨hreadA0, hvalA0⟩ := rd64_some_elim hx
      obtain ⟨hwrD0, rfl⟩ := wr64_some_elim hm1
      rw [addr_add_8 dst i (by omega), addr_add_8 a i (by omega)] at hrest
      let lo := d.toNat + x.toNat * m0.toNat + c0.toNat
      let r := UInt64.ofNat lo
      let hiVal := lo / 2 ^ 64 + x.toNat * m1.toNat + c1.toNat
      let c0' := UInt64.ofNat hiVal
      let c1' := UInt64.ofNat (hiVal / 2 ^ 64)
      have hloLt : lo < 2 ^ 128 := by have := Algs.addmul1_step_bound d x m0 c0; omega
      have hloDivLt : lo / 2 ^ 64 < 2 ^ 64 := by omega
      have hhiLt : hiVal < 2 ^ 128 := by
        have hxLt := UInt64.toNat_lt x; have hm1Lt := UInt64.toNat_lt m1; have hc1Lt := UInt64.toNat_lt c1
        have hmul : x.toNat * m1.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
        have hsq : (2 ^ 64 - 1) * (2 ^ 64 - 1) = 2 ^ 128 - 2 * 2 ^ 64 + 1 := by decide
        omega
      have hstepNat : r.toNat + 2 ^ 64 * (c0'.toNat + 2 ^ 64 * c1'.toNat) =
          d.toNat + x.toNat * (m0.toNat + 2 ^ 64 * m1.toNat) + c0.toNat + 2 ^ 64 * c1.toNat := by
        have hr : r.toNat = lo % 2 ^ 64 := UInt64.toNat_ofNat'
        have hc0' : c0'.toNat = hiVal % 2 ^ 64 := UInt64.toNat_ofNat'
        have hc1' : c1'.toNat = hiVal / 2 ^ 64 := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [hr, hc0', hc1']
        have hdm1 := Nat.div_add_mod lo (2 ^ 64)
        have hdm2 := Nat.div_add_mod hiVal (2 ^ 64)
        have hmulX : x.toNat * (m0.toNat + 2 ^ 64 * m1.toNat) = x.toNat * m0.toNat + 2 ^ 64 * (x.toNat * m1.toNat) := by
          rw [Nat.mul_add, Nat.mul_left_comm]
        omega
      obtain ⟨hrD, hrA, hwD, hcOut, hnatR, hbytesR⟩ :=
        loopAddMul2_spec dst a m0 m1 halD halA n hnoD hnoA hdisj rem (i + 1) c0' c1' cOut
          (mem.write64 (dst + UInt64.ofNat (8 * i)) r) mem' (by omega) hrest
      have hneA : ∀ k < n, dst.toNat + 8 * i ≠ a.toNat + 8 * k := fun k hk => by rcases hdisj with h | h <;> omega
      have hbytesOut : ∀ z, (∀ k, i ≤ k → k < n + 2 → ∀ off < 8, z ≠ dst + UInt64.ofNat (8 * k + off)) → mem'.bytes z = mem.bytes z := by
        intro z hz
        rw [hbytesR z (fun k hk1 hk2 off hoff => hz k (by omega) hk2 off hoff)]
        apply Memory.write64_bytes_outside
        intro off hoff; rw [addr_add_mul dst (8 * i) off (by omega)]
        exact hz i (Nat.le_refl _) (by omega) off hoff
      have hreadDOut : mem'.read64 (dst + UInt64.ofNat (8 * i)) = r := by
        have hkeep : mem'.read64 (dst + UInt64.ofNat (8 * i)) =
            (mem.write64 (dst + UInt64.ofNat (8 * i)) r).read64 (dst + UInt64.ofNat (8 * i)) := by
          apply read64_congr_bytes; intro off hoff; apply hbytesR
          intro k hk1 hk2 off2 hoff2 heq
          have htn := congrArg UInt64.toNat heq
          rw [addr_add_mul dst (8 * i) off (by omega), addr_toNat (by omega), addr_toNat (by omega)] at htn; omega
        rw [hkeep, Memory.read64_write64]
      refine ⟨fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 off hoff => ?_, hcOut, ?_, hbytesOut⟩
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul dst (8 * k) off (by omega)]; exact hreadD0 off hoff
        · exact hrD k (by omega) hk2 off hoff
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul a (8 * k) off (by omega)]; exact hreadA0 off hoff
        · exact hrA k (by omega) hk2 off hoff
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul dst (8 * k) off (by omega)]; exact hwrD0 off hoff
        · exact hwD k (by omega) hk2 off hoff
      · conv => lhs; rw [show rem + 1 + 2 = (rem + 2) + 1 by omega, IxMP.Spec.natOfWindow_succ]
        conv => rhs; rw [IxMP.Spec.natOfWindow_succ, IxMP.Spec.natOfWindow_succ, Nat.add_mul]
        have hltI : i < n := by omega
        have hltI2 : i < n + 2 := by omega
        have hlDOut : limbAt (Array.ofFn fun k : Fin (n + 2) => mem'.read64 (dst + UInt64.ofNat (8 * k.val))) i = r := by
          simp only [limbAt, Array.size_ofFn, hltI2, ↓reduceDIte, Array.getElem_ofFn]; exact hreadDOut
        have hlD : limbAt (Array.ofFn fun k : Fin (n + 2) => mem.read64 (dst + UInt64.ofNat (8 * k.val))) i = d := by
          simp only [limbAt, Array.size_ofFn, hltI2, ↓reduceDIte, Array.getElem_ofFn]; exact hvalD0
        have hlA : limbAt (Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))) i = x := by
          simp only [limbAt, Array.size_ofFn, hltI, ↓reduceDIte, Array.getElem_ofFn]; exact hvalA0
        have hconD : natOfWindow (Array.ofFn fun k : Fin (n + 2) => (mem.write64 (dst + UInt64.ofNat (8 * i)) r).read64 (dst + UInt64.ofNat (8 * k.val))) (i + 1) rem =
            natOfWindow (Array.ofFn fun k : Fin (n + 2) => mem.read64 (dst + UInt64.ofNat (8 * k.val))) (i + 1) rem := by
          apply IxMP.Spec.natOfWindow_congr; intro k hk1; have hkn : i + 1 + k < n + 2 := by omega
          simp only [limbAt, Array.size_ofFn, hkn, ↓reduceDIte, Array.getElem_ofFn]
          exact read64_of_write64_ne_word halD halD (by omega) (by omega) (by omega)
        have hconA : natOfWindow (Array.ofFn fun k : Fin n => (mem.write64 (dst + UInt64.ofNat (8 * i)) r).read64 (a + UInt64.ofNat (8 * k.val))) (i + 1) rem =
            natOfWindow (Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))) (i + 1) rem := by
          apply IxMP.Spec.natOfWindow_congr; intro k hk1; have hkn : i + 1 + k < n := by omega
          simp only [limbAt, Array.size_ofFn, hkn, ↓reduceDIte, Array.getElem_ofFn]
          exact read64_of_write64_ne_word halD halA (by omega) (by omega) (hneA (i + 1 + k) hkn)
        rw [hconD, hconA] at hnatR
        rw [hlDOut, hlD, hlA]
        have hmul := congrArg (2 ^ 64 * ·) hnatR
        simp only [Nat.mul_add] at hmul
        have hcomm3 : 2 ^ 64 * (natOfWindow (Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))) (i + 1) rem * (m0.toNat + 2 ^ 64 * m1.toNat)) =
            2 ^ 64 * natOfWindow (Array.ofFn fun k : Fin n => mem.read64 (a + UInt64.ofNat (8 * k.val))) (i + 1) rem * (m0.toNat + 2 ^ 64 * m1.toNat) :=
          (Nat.mul_assoc ..).symm
        omega

private theorem pointwiseMulQLoop_out (q qInv : UInt64) :
    ∀ (rem i : Nat) (buf1 buf2 : Array UInt64) (h1 : i + rem ≤ buf1.size) (h2 : i + rem ≤ buf2.size)
      (k : Nat) (hk : k < buf1.size), k < i ∨ i + rem ≤ k →
      (NttFast.pointwiseMulQLoop q qInv buf1 buf2 i rem h1 h2)[k]'(by rw [NttFast.pointwiseMulQLoop_size]; exact hk) = buf1[k]
  | 0, _, _, _, _, _, _, _, _ => rfl
  | rem + 1, i, buf1, buf2, h1, h2, k, hk, hne => by
      unfold NttFast.pointwiseMulQLoop
      rw [pointwiseMulQLoop_out q qInv rem (i + 1) _ buf2 _ _ k (by rw [Array.size_set]; exact hk) (by omega)]
      exact getElem_set_ne' (by omega)

private theorem loopPointwiseMul_spec (b1 b2 q qInv : Word) (hal1 : b1.toNat % 8 = 0) (hal2 : b2.toNat % 8 = 0)
    (n : Nat) (hno1 : b1.toNat + 8 * n < 2 ^ 64) (hno2 : b2.toNat + 8 * n < 2 ^ 64)
    (hdisj : DisjointRanges b1 n b2 n) :
    ∀ (rem i : Nat) (mem mem' : Memory) (buf1 buf2 : Array UInt64)
      (hi : i + rem = n) (hsz1 : buf1.size = n) (hsz2 : buf2.size = n)
      (h1 : i + rem ≤ buf1.size) (h2 : i + rem ≤ buf2.size),
      (∀ k, i ≤ k → (_hk : k < n) → buf1[k]'(by omega) = mem.read64 (b1 + UInt64.ofNat (8 * k))) →
      (∀ k, i ≤ k → (_hk : k < n) → buf2[k]'(by omega) = mem.read64 (b2 + UInt64.ofNat (8 * k))) →
      ExternSpec.loopPointwiseMul (b1 + UInt64.ofNat (8 * i)) (b2 + UInt64.ofNat (8 * i)) q qInv rem mem = some mem' →
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.readable (b1 + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.readable (b2 + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.writable (b1 + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, i ≤ k → (_hk : k < n) →
        mem'.read64 (b1 + UInt64.ofNat (8 * k)) =
          (NttFast.pointwiseMulQLoop q qInv buf1 buf2 i rem h1 h2)[k]'(by rw [NttFast.pointwiseMulQLoop_size]; omega)) ∧
      (∀ x, (∀ k, i ≤ k → k < n → ∀ off < 8, x ≠ b1 + UInt64.ofNat (8 * k + off)) → mem'.bytes x = mem.bytes x)
  | 0, i, mem, mem', buf1, buf2, hi, _, _, _, _, _, _, hloop => by
      simp only [ExternSpec.loopPointwiseMul, Option.some.injEq] at hloop; subst hloop
      exact ⟨fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ => rfl⟩
  | rem + 1, i, mem, mem', buf1, buf2, hi, hsz1, hsz2, h1, h2, hv1, hv2, hloop => by
      simp only [ExternSpec.loopPointwiseMul, bind, Option.bind_eq_some_iff] at hloop
      obtain ⟨x, hx, y, hy, m1, hm1, hrest⟩ := hloop
      obtain ⟨hr10, hval10⟩ := rd64_some_elim hx
      obtain ⟨hr20, hval20⟩ := rd64_some_elim hy
      obtain ⟨hw10, rfl⟩ := wr64_some_elim hm1
      rw [addr_add_8 b1 i (by omega), addr_add_8 b2 i (by omega)] at hrest
      have hne2 : ∀ k < n, b1.toNat + 8 * i ≠ b2.toNat + 8 * k := fun k hk => by rcases hdisj with h | h <;> omega
      have hxi : buf1[i]'(by omega) = x := (hv1 i (Nat.le_refl _) (by omega)).trans hval10
      have hyi : buf2[i]'(by omega) = y := (hv2 i (Nat.le_refl _) (by omega)).trans hval20
      let p := NttFast.mulMont q qInv (buf1[i]'(by omega)) (buf2[i]'(by omega))
      have hpEq : ExternSpec.mulMont q qInv x y = p := by rw [← hxi, ← hyi, mulMont_spec_eq]
      rw [hpEq] at hrest
      let buf1' := buf1.set i p (by omega)
      obtain ⟨hr1, hr2, hw1, hvalR, hbytesR⟩ :=
        loopPointwiseMul_spec b1 b2 q qInv hal1 hal2 n hno1 hno2 hdisj rem (i + 1)
          (mem.write64 (b1 + UInt64.ofNat (8 * i)) p) mem' buf1' buf2 (by omega)
          (by simp [buf1', hsz1]) hsz2 (by simp [buf1', hsz1]; omega) (by omega)
          (fun k hk1 hk2 => by
            simp only [buf1']; rw [getElem_set_ne' (by omega)]
            rw [read64_of_write64_ne_word hal1 hal1 (by omega) (by omega) (by omega)]
            exact hv1 k (by omega) hk2)
          (fun k hk1 hk2 => by
            rw [read64_of_write64_ne_word hal1 hal2 (by omega) (by omega) (hne2 k hk2)]
            exact hv2 k (by omega) hk2)
          hrest
      refine ⟨fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 off hoff => ?_,
        fun k hk1 hk2 => ?_, fun z hz => ?_⟩
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul b1 (8 * k) off (by omega)]; exact hr10 off hoff
        · exact hr1 k (by omega) hk2 off hoff
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul b2 (8 * k) off (by omega)]; exact hr20 off hoff
        · exact hr2 k (by omega) hk2 off hoff
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul b1 (8 * k) off (by omega)]; exact hw10 off hoff
        · exact hw1 k (by omega) hk2 off hoff
      · unfold NttFast.pointwiseMulQLoop
        by_cases hki : k = i
        · subst hki
          rw [pointwiseMulQLoop_out q qInv rem (k + 1) _ buf2 _ _ k (by simp [Array.size_set, hsz1]; omega) (Or.inl (by omega))]
          simp only [Array.getElem_set_self]
          have hkeep : mem'.read64 (b1 + UInt64.ofNat (8 * k)) =
              (mem.write64 (b1 + UInt64.ofNat (8 * k)) p).read64 (b1 + UInt64.ofNat (8 * k)) := by
            apply read64_congr_bytes; intro off hoff; apply hbytesR
            intro k2 hk21 hk22 off2 hoff2 heq
            have htn := congrArg UInt64.toNat heq
            rw [addr_add_mul b1 (8 * k) off (by omega), addr_toNat (by omega), addr_toNat (by omega)] at htn; omega
          rw [hkeep, Memory.read64_write64]
        · exact hvalR k (by omega) hk2
      · rw [hbytesR z (fun k hk1 hk2 off hoff => hz k (by omega) hk2 off hoff)]
        apply Memory.write64_bytes_outside
        intro off hoff; rw [addr_add_mul b1 (8 * i) off (by omega)]
        exact hz i (Nat.le_refl _) (by omega) off hoff

private theorem pointwiseSqrQLoop_out (q qInv : UInt64) :
    ∀ (rem i : Nat) (buf : Array UInt64) (h : i + rem ≤ buf.size)
      (k : Nat) (hk : k < buf.size), k < i ∨ i + rem ≤ k →
      (NttFast.pointwiseSqrQLoop q qInv buf i rem h)[k]'(by rw [NttFast.pointwiseSqrQLoop_size]; exact hk) = buf[k]
  | 0, _, _, _, _, _, _ => rfl
  | rem + 1, i, buf, h, k, hk, hne => by
      unfold NttFast.pointwiseSqrQLoop
      rw [pointwiseSqrQLoop_out q qInv rem (i + 1) _ _ k (by rw [Array.size_set]; exact hk) (by omega)]
      exact getElem_set_ne' (by omega)

private theorem loopPointwiseSqr_spec (b q qInv : Word) (hal : b.toNat % 8 = 0)
    (n : Nat) (hno : b.toNat + 8 * n < 2 ^ 64) :
    ∀ (rem i : Nat) (mem mem' : Memory) (buf : Array UInt64)
      (hi : i + rem = n) (hsz : buf.size = n) (h : i + rem ≤ buf.size),
      (∀ k, i ≤ k → (_hk : k < n) → buf[k]'(by omega) = mem.read64 (b + UInt64.ofNat (8 * k))) →
      ExternSpec.loopPointwiseSqr (b + UInt64.ofNat (8 * i)) q qInv rem mem = some mem' →
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.readable (b + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, i ≤ k → k < n → ∀ off < 8, mem.writable (b + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, i ≤ k → (_hk : k < n) →
        mem'.read64 (b + UInt64.ofNat (8 * k)) =
          (NttFast.pointwiseSqrQLoop q qInv buf i rem h)[k]'(by rw [NttFast.pointwiseSqrQLoop_size]; omega)) ∧
      (∀ x, (∀ k, i ≤ k → k < n → ∀ off < 8, x ≠ b + UInt64.ofNat (8 * k + off)) → mem'.bytes x = mem.bytes x)
  | 0, i, mem, mem', buf, hi, _, _, _, hloop => by
      simp only [ExternSpec.loopPointwiseSqr, Option.some.injEq] at hloop; subst hloop
      exact ⟨fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ => rfl⟩
  | rem + 1, i, mem, mem', buf, hi, hsz, h, hv, hloop => by
      simp only [ExternSpec.loopPointwiseSqr, bind, Option.bind_eq_some_iff] at hloop
      obtain ⟨x, hx, m1, hm1, hrest⟩ := hloop
      obtain ⟨hr0, hval0⟩ := rd64_some_elim hx
      obtain ⟨hw0, rfl⟩ := wr64_some_elim hm1
      rw [addr_add_8 b i (by omega)] at hrest
      have hxi : buf[i]'(by omega) = x := (hv i (Nat.le_refl _) (by omega)).trans hval0
      let p := NttFast.mulMont q qInv (buf[i]'(by omega)) (buf[i]'(by omega))
      have hpEq : ExternSpec.mulMont q qInv x x = p := by rw [← hxi, mulMont_spec_eq]
      rw [hpEq] at hrest
      let buf' := buf.set i p (by omega)
      obtain ⟨hr, hw, hvalR, hbytesR⟩ :=
        loopPointwiseSqr_spec b q qInv hal n hno rem (i + 1)
          (mem.write64 (b + UInt64.ofNat (8 * i)) p) mem' buf' (by omega)
          (by simp [buf', hsz]) (by simp [buf', hsz]; omega)
          (fun k hk1 hk2 => by
            simp only [buf']; rw [getElem_set_ne' (by omega)]
            rw [read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega)]
            exact hv k (by omega) hk2)
          hrest
      refine ⟨fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 => ?_, fun z hz => ?_⟩
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul b (8 * k) off (by omega)]; exact hr0 off hoff
        · exact hr k (by omega) hk2 off hoff
      · by_cases hki : k = i
        · subst hki; rw [← addr_add_mul b (8 * k) off (by omega)]; exact hw0 off hoff
        · exact hw k (by omega) hk2 off hoff
      · unfold NttFast.pointwiseSqrQLoop
        by_cases hki : k = i
        · subst hki
          rw [pointwiseSqrQLoop_out q qInv rem (k + 1) _ _ k (by simp [Array.size_set, hsz]; omega) (Or.inl (by omega))]
          simp only [Array.getElem_set_self]
          have hkeep : mem'.read64 (b + UInt64.ofNat (8 * k)) =
              (mem.write64 (b + UInt64.ofNat (8 * k)) p).read64 (b + UInt64.ofNat (8 * k)) := by
            apply read64_congr_bytes; intro off hoff; apply hbytesR
            intro k2 hk21 hk22 off2 hoff2 heq
            have htn := congrArg UInt64.toNat heq
            rw [addr_add_mul b (8 * k) off (by omega), addr_toNat (by omega), addr_toNat (by omega)] at htn; omega
          rw [hkeep, Memory.read64_write64]
        · exact hvalR k (by omega) hk2
      · rw [hbytesR z (fun k hk1 hk2 off hoff => hz k (by omega) hk2 off hoff)]
        apply Memory.write64_bytes_outside
        intro off hoff; rw [addr_add_mul b (8 * i) off (by omega)]
        exact hz i (Nat.le_refl _) (by omega) off hoff

private theorem difFwdLast2_out (q q2 J Jq : UInt64) :
    ∀ (rem j : Nat) (buf : Array UInt64) (hb : j + 4 * rem ≤ buf.size)
      (k : Nat) (hk : k < buf.size), k < j ∨ j + 4 * rem ≤ k →
      (NttFast.difFwdLast2 q q2 J Jq buf j rem hb)[k]'(by rw [NttFast.difFwdLast2_size]; exact hk) = buf[k]
  | 0, _, _, _, _, _, _ => rfl
  | rem + 1, j, buf, hb, k, hk, hne => by
      unfold NttFast.difFwdLast2
      rw [difFwdLast2_out q q2 J Jq rem (j + 4) _ _ k (by simp [Array.size_set]; exact hk) (by omega)]
      rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega)]

private theorem ditInvFirst2_out (q q2 iJ iJq : UInt64) :
    ∀ (rem j : Nat) (buf : Array UInt64) (hb : j + 4 * rem ≤ buf.size)
      (k : Nat) (hk : k < buf.size), k < j ∨ j + 4 * rem ≤ k →
      (NttFast.ditInvFirst2 q q2 iJ iJq buf j rem hb)[k]'(by rw [NttFast.ditInvFirst2_size]; exact hk) = buf[k]
  | 0, _, _, _, _, _, _ => rfl
  | rem + 1, j, buf, hb, k, hk, hne => by
      unfold NttFast.ditInvFirst2
      rw [ditInvFirst2_out q q2 iJ iJq rem (j + 4) _ _ k (by simp [Array.size_set]; exact hk) (by omega)]
      rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega)]

private theorem write4_bytes_outside {m : Memory} {b : Word} {j : Nat} {v0 v1 v2 v3 x : Word}
    (hno : b.toNat + 8 * (j + 4) < 2 ^ 64)
    (hout : ∀ r < 4, ∀ off < 8, x ≠ b + UInt64.ofNat (8 * (j + r) + off)) :
    ((((m.write64 (b + UInt64.ofNat (8 * j)) v0).write64 (b + UInt64.ofNat (8 * (j + 1))) v1).write64
      (b + UInt64.ofNat (8 * (j + 2))) v2).write64 (b + UInt64.ofNat (8 * (j + 3))) v3).bytes x = m.bytes x := by
  rw [Memory.write64_bytes_outside _ _ _ _ (fun off hoff => by rw [addr_add_mul b (8 * (j + 3)) off (by omega)]; exact hout 3 (by omega) off hoff),
      Memory.write64_bytes_outside _ _ _ _ (fun off hoff => by rw [addr_add_mul b (8 * (j + 2)) off (by omega)]; exact hout 2 (by omega) off hoff),
      Memory.write64_bytes_outside _ _ _ _ (fun off hoff => by rw [addr_add_mul b (8 * (j + 1)) off (by omega)]; exact hout 1 (by omega) off hoff),
      Memory.write64_bytes_outside _ _ _ _ (fun off hoff => by rw [addr_add_mul b (8 * j) off (by omega)]; exact hout 0 (by omega) off hoff)]

private theorem loopDifLast2_spec (b q q2 J Jq : Word) (hal : b.toNat % 8 = 0)
    (n : Nat) (hno : b.toNat + 8 * n < 2 ^ 64) :
    ∀ (rem j : Nat) (mem mem' : Memory) (buf : Array UInt64)
      (hj : j + 4 * rem = n) (hsz : buf.size = n) (hb : j + 4 * rem ≤ buf.size),
      (∀ k, j ≤ k → (_hk : k < n) → buf[k]'(by omega) = mem.read64 (b + UInt64.ofNat (8 * k))) →
      ExternSpec.loopDifLast2 (b + UInt64.ofNat (8 * j)) q q2 J Jq rem mem = some mem' →
      (∀ k, j ≤ k → k < n → ∀ off < 8, mem.readable (b + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, j ≤ k → k < n → ∀ off < 8, mem.writable (b + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, j ≤ k → (_hk : k < n) →
        mem'.read64 (b + UInt64.ofNat (8 * k)) =
          (NttFast.difFwdLast2 q q2 J Jq buf j rem hb)[k]'(by rw [NttFast.difFwdLast2_size]; omega)) ∧
      (∀ x, (∀ k, j ≤ k → k < n → ∀ off < 8, x ≠ b + UInt64.ofNat (8 * k + off)) → mem'.bytes x = mem.bytes x)
  | 0, j, mem, mem', buf, hj, _, _, _, hloop => by
      simp only [ExternSpec.loopDifLast2, Option.some.injEq] at hloop; subst hloop
      exact ⟨fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ => rfl⟩
  | rem + 1, j, mem, mem', buf, hj, hsz, hb, hv, hloop => by
      simp only [ExternSpec.loopDifLast2, bind, Option.bind_eq_some_iff] at hloop
      obtain ⟨x0, hx0, x1, hx1, x2, hx2, x3, hx3, m1, hm1, m2, hm2, m3, hm3, m4, hm4, hrest⟩ := hloop
      have ha1 : b + UInt64.ofNat (8 * j) + 8 = b + UInt64.ofNat (8 * (j + 1)) := addr_add_8 b j (by omega)
      have ha2 : b + UInt64.ofNat (8 * j) + 16 = b + UInt64.ofNat (8 * (j + 2)) := by
        rw [show (16 : Word) = UInt64.ofNat 16 from rfl, addr_add_mul b (8 * j) 16 (by omega)]
        exact congrArg (b + UInt64.ofNat ·) (by omega)
      have ha3 : b + UInt64.ofNat (8 * j) + 24 = b + UInt64.ofNat (8 * (j + 3)) := by
        rw [show (24 : Word) = UInt64.ofNat 24 from rfl, addr_add_mul b (8 * j) 24 (by omega)]
        exact congrArg (b + UInt64.ofNat ·) (by omega)
      have ha4 : b + UInt64.ofNat (8 * j) + 32 = b + UInt64.ofNat (8 * (j + 4)) := by
        rw [show (32 : Word) = UInt64.ofNat 32 from rfl, addr_add_mul b (8 * j) 32 (by omega)]
        exact congrArg (b + UInt64.ofNat ·) (by omega)
      rw [ha1] at hx1 hm2; rw [ha2] at hx2 hm3; rw [ha3] at hx3 hm4; rw [ha4] at hrest
      obtain ⟨hr0, hv0⟩ := rd64_some_elim hx0; obtain ⟨hr1, hv1⟩ := rd64_some_elim hx1
      obtain ⟨hr2, hv2⟩ := rd64_some_elim hx2; obtain ⟨hr3, hv3⟩ := rd64_some_elim hx3
      obtain ⟨hw0, rfl⟩ := wr64_some_elim hm1; obtain ⟨hw1, rfl⟩ := wr64_some_elim hm2
      obtain ⟨hw2, rfl⟩ := wr64_some_elim hm3; obtain ⟨hw3, rfl⟩ := wr64_some_elim hm4
      have hx0E : buf[j]'(by omega) = x0 := (hv j (Nat.le_refl _) (by omega)).trans hv0
      have hx1E : buf[j + 1]'(by omega) = x1 := (hv (j + 1) (by omega) (by omega)).trans hv1
      have hx2E : buf[j + 2]'(by omega) = x2 := (hv (j + 2) (by omega) (by omega)).trans hv2
      have hx3E : buf[j + 3]'(by omega) = x3 := (hv (j + 3) (by omega) (by omega)).trans hv3
      let a0 := NttFast.add2Q q2 (buf[j]'(by omega)) (buf[j + 2]'(by omega))
      let d0 := NttFast.sub2Q q2 (buf[j]'(by omega)) (buf[j + 2]'(by omega))
      let a1 := NttFast.add2Q q2 (buf[j + 1]'(by omega)) (buf[j + 3]'(by omega))
      let d1 := NttFast.mulShoup q J Jq ((buf[j + 1]'(by omega)) + q2 - (buf[j + 3]'(by omega)))
      let y0 := NttFast.add2Q q2 a0 a1
      let y1 := NttFast.sub2Q q2 a0 a1
      let y2 := NttFast.add2Q q2 d0 d1
      let y3 := NttFast.sub2Q q2 d0 d1
      have hyE : ExternSpec.add2Q q2 (ExternSpec.add2Q q2 x0 x2) (ExternSpec.add2Q q2 x1 x3) = y0 ∧
          ExternSpec.sub2Q q2 (ExternSpec.add2Q q2 x0 x2) (ExternSpec.add2Q q2 x1 x3) = y1 ∧
          ExternSpec.add2Q q2 (ExternSpec.sub2Q q2 x0 x2) (ExternSpec.mulShoup q J Jq (x1 + q2 - x3)) = y2 ∧
          ExternSpec.sub2Q q2 (ExternSpec.sub2Q q2 x0 x2) (ExternSpec.mulShoup q J Jq (x1 + q2 - x3)) = y3 := by
        simp only [← hx0E, ← hx1E, ← hx2E, ← hx3E, add2Q_spec_eq, sub2Q_spec_eq, mulShoup_spec_eq,
          y0, y1, y2, y3, a0, d0, a1, d1, and_self]
      rw [hyE.1, hyE.2.1, hyE.2.2.1, hyE.2.2.2] at hrest
      let mMid := (((mem.write64 (b + UInt64.ofNat (8 * j)) y0).write64 (b + UInt64.ofNat (8 * (j + 1))) y1).write64
        (b + UInt64.ofNat (8 * (j + 2))) y2).write64 (b + UInt64.ofNat (8 * (j + 3))) y3
      let buf4 := (((buf.set j y0 (by omega)).set (j + 1) y1 (by simp [Array.size_set]; omega)).set (j + 2) y2
        (by simp [Array.size_set]; omega)).set (j + 3) y3 (by simp [Array.size_set]; omega)
      have hsz4 : buf4.size = n := by simp [buf4, Array.size_set, hsz]
      obtain ⟨hrR, hwR, hvalR, hbytesR⟩ :=
        loopDifLast2_spec b q q2 J Jq hal n hno rem (j + 4) mMid mem' buf4 (by omega) hsz4 (by omega)
          (fun k hk1 hk2 => by
            simp only [buf4]
            rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega)]
            simp only [mMid]
            rw [read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega)]
            exact hv k (by omega) hk2)
          hrest
      have hkeep4 : ∀ r < 4, mem'.read64 (b + UInt64.ofNat (8 * (j + r))) = mMid.read64 (b + UInt64.ofNat (8 * (j + r))) := by
        intro r hr; apply read64_congr_bytes; intro off hoff; apply hbytesR
        intro k hk1 hk2 off2 hoff2 heq
        have htn := congrArg UInt64.toNat heq
        rw [addr_add_mul b (8 * (j + r)) off (by omega), addr_toNat (by omega), addr_toNat (by omega)] at htn; omega
      refine ⟨fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 => ?_, fun z hz => ?_⟩
      · by_cases hlt : k < j + 4
        · have hcases : k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 3 := by omega
          rcases hcases with hk | rfl | rfl | rfl
          · rw [hk, ← addr_add_mul b (8 * j) off (by omega)]; exact hr0 off hoff
          · rw [← addr_add_mul b (8 * (j + 1)) off (by omega)]; exact hr1 off hoff
          · rw [← addr_add_mul b (8 * (j + 2)) off (by omega)]; exact hr2 off hoff
          · rw [← addr_add_mul b (8 * (j + 3)) off (by omega)]; exact hr3 off hoff
        · exact hrR k (by omega) hk2 off hoff
      · by_cases hlt : k < j + 4
        · have hcases : k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 3 := by omega
          rcases hcases with hk | rfl | rfl | rfl
          · rw [hk, ← addr_add_mul b (8 * j) off (by omega)]; exact hw0 off hoff
          · rw [← addr_add_mul b (8 * (j + 1)) off (by omega)]; exact hw1 off hoff
          · rw [← addr_add_mul b (8 * (j + 2)) off (by omega)]; exact hw2 off hoff
          · rw [← addr_add_mul b (8 * (j + 3)) off (by omega)]; exact hw3 off hoff
        · exact hwR k (by omega) hk2 off hoff
      · unfold NttFast.difFwdLast2
        by_cases hlt : k < j + 4
        · rw [difFwdLast2_out q q2 J Jq rem (j + 4) _ _ k (by simp [Array.size_set, hsz]; omega) (Or.inl hlt)]
          have hcases : k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 3 := by omega
          rcases hcases with hk | rfl | rfl | rfl
          · subst k
            have hk0 := hkeep4 0 (by omega); simp only [Nat.add_zero] at hk0
            rw [hk0]
            simp only [mMid]
            rw [read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                Memory.read64_write64]
            rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega),
                Array.getElem_set_self]
          · rw [hkeep4 1 (by omega)]
            simp only [mMid]
            rw [read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                Memory.read64_write64]
            rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), Array.getElem_set_self]
          · rw [hkeep4 2 (by omega)]
            simp only [mMid]
            rw [read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                Memory.read64_write64]
            rw [getElem_set_ne' (by omega), Array.getElem_set_self]
          · rw [hkeep4 3 (by omega)]
            simp only [mMid, Memory.read64_write64, Array.getElem_set_self]; rfl
        · exact hvalR k (by omega) hk2
      · rw [hbytesR z (fun k hk1 hk2 off hoff => hz k (by omega) hk2 off hoff)]
        exact write4_bytes_outside (by omega) (fun r hr off hoff => hz (j + r) (by omega) (by omega) off hoff)

private theorem loopDitFirst2_spec (b q q2 iJ iJq : Word) (hal : b.toNat % 8 = 0)
    (n : Nat) (hno : b.toNat + 8 * n < 2 ^ 64) :
    ∀ (rem j : Nat) (mem mem' : Memory) (buf : Array UInt64)
      (hj : j + 4 * rem = n) (hsz : buf.size = n) (hb : j + 4 * rem ≤ buf.size),
      (∀ k, j ≤ k → (_hk : k < n) → buf[k]'(by omega) = mem.read64 (b + UInt64.ofNat (8 * k))) →
      ExternSpec.loopDitFirst2 (b + UInt64.ofNat (8 * j)) q q2 iJ iJq rem mem = some mem' →
      (∀ k, j ≤ k → k < n → ∀ off < 8, mem.readable (b + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, j ≤ k → k < n → ∀ off < 8, mem.writable (b + UInt64.ofNat (8 * k + off)) = true) ∧
      (∀ k, j ≤ k → (_hk : k < n) →
        mem'.read64 (b + UInt64.ofNat (8 * k)) =
          (NttFast.ditInvFirst2 q q2 iJ iJq buf j rem hb)[k]'(by rw [NttFast.ditInvFirst2_size]; omega)) ∧
      (∀ x, (∀ k, j ≤ k → k < n → ∀ off < 8, x ≠ b + UInt64.ofNat (8 * k + off)) → mem'.bytes x = mem.bytes x)
  | 0, j, mem, mem', buf, hj, _, _, _, hloop => by
      simp only [ExternSpec.loopDitFirst2, Option.some.injEq] at hloop; subst hloop
      exact ⟨fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ _ => by omega, fun _ _ => rfl⟩
  | rem + 1, j, mem, mem', buf, hj, hsz, hb, hv, hloop => by
      simp only [ExternSpec.loopDitFirst2, bind, Option.bind_eq_some_iff] at hloop
      obtain ⟨x0, hx0, x1, hx1, x2, hx2, x3, hx3, m1, hm1, m2, hm2, m3, hm3, m4, hm4, hrest⟩ := hloop
      have ha1 : b + UInt64.ofNat (8 * j) + 8 = b + UInt64.ofNat (8 * (j + 1)) := addr_add_8 b j (by omega)
      have ha2 : b + UInt64.ofNat (8 * j) + 16 = b + UInt64.ofNat (8 * (j + 2)) := by
        rw [show (16 : Word) = UInt64.ofNat 16 from rfl, addr_add_mul b (8 * j) 16 (by omega)]
        exact congrArg (b + UInt64.ofNat ·) (by omega)
      have ha3 : b + UInt64.ofNat (8 * j) + 24 = b + UInt64.ofNat (8 * (j + 3)) := by
        rw [show (24 : Word) = UInt64.ofNat 24 from rfl, addr_add_mul b (8 * j) 24 (by omega)]
        exact congrArg (b + UInt64.ofNat ·) (by omega)
      have ha4 : b + UInt64.ofNat (8 * j) + 32 = b + UInt64.ofNat (8 * (j + 4)) := by
        rw [show (32 : Word) = UInt64.ofNat 32 from rfl, addr_add_mul b (8 * j) 32 (by omega)]
        exact congrArg (b + UInt64.ofNat ·) (by omega)
      rw [ha1] at hx1 hm2; rw [ha2] at hx2 hm3; rw [ha3] at hx3 hm4; rw [ha4] at hrest
      obtain ⟨hr0, hv0⟩ := rd64_some_elim hx0; obtain ⟨hr1, hv1⟩ := rd64_some_elim hx1
      obtain ⟨hr2, hv2⟩ := rd64_some_elim hx2; obtain ⟨hr3, hv3⟩ := rd64_some_elim hx3
      obtain ⟨hw0, rfl⟩ := wr64_some_elim hm1; obtain ⟨hw1, rfl⟩ := wr64_some_elim hm2
      obtain ⟨hw2, rfl⟩ := wr64_some_elim hm3; obtain ⟨hw3, rfl⟩ := wr64_some_elim hm4
      have hx0E : buf[j]'(by omega) = x0 := (hv j (Nat.le_refl _) (by omega)).trans hv0
      have hx1E : buf[j + 1]'(by omega) = x1 := (hv (j + 1) (by omega) (by omega)).trans hv1
      have hx2E : buf[j + 2]'(by omega) = x2 := (hv (j + 2) (by omega) (by omega)).trans hv2
      have hx3E : buf[j + 3]'(by omega) = x3 := (hv (j + 3) (by omega) (by omega)).trans hv3
      let s0 := NttFast.add2Q q2 (buf[j]'(by omega)) (buf[j + 1]'(by omega))
      let d0 := NttFast.sub2Q q2 (buf[j]'(by omega)) (buf[j + 1]'(by omega))
      let s1 := NttFast.add2Q q2 (buf[j + 2]'(by omega)) (buf[j + 3]'(by omega))
      let d1 := NttFast.mulShoup q iJ iJq ((buf[j + 2]'(by omega)) + q2 - (buf[j + 3]'(by omega)))
      let y0 := NttFast.add2Q q2 s0 s1
      let y1 := NttFast.add2Q q2 d0 d1
      let y2 := NttFast.sub2Q q2 s0 s1
      let y3 := NttFast.sub2Q q2 d0 d1
      have hyE : ExternSpec.add2Q q2 (ExternSpec.add2Q q2 x0 x1) (ExternSpec.add2Q q2 x2 x3) = y0 ∧
          ExternSpec.add2Q q2 (ExternSpec.sub2Q q2 x0 x1) (ExternSpec.mulShoup q iJ iJq (x2 + q2 - x3)) = y1 ∧
          ExternSpec.sub2Q q2 (ExternSpec.add2Q q2 x0 x1) (ExternSpec.add2Q q2 x2 x3) = y2 ∧
          ExternSpec.sub2Q q2 (ExternSpec.sub2Q q2 x0 x1) (ExternSpec.mulShoup q iJ iJq (x2 + q2 - x3)) = y3 := by
        simp only [← hx0E, ← hx1E, ← hx2E, ← hx3E, add2Q_spec_eq, sub2Q_spec_eq, mulShoup_spec_eq,
          y0, y1, y2, y3, s0, d0, s1, d1, and_self]
      rw [hyE.1, hyE.2.1, hyE.2.2.1, hyE.2.2.2] at hrest
      let mMid := (((mem.write64 (b + UInt64.ofNat (8 * j)) y0).write64 (b + UInt64.ofNat (8 * (j + 1))) y1).write64
        (b + UInt64.ofNat (8 * (j + 2))) y2).write64 (b + UInt64.ofNat (8 * (j + 3))) y3
      let buf4 := (((buf.set j y0 (by omega)).set (j + 1) y1 (by simp [Array.size_set]; omega)).set (j + 2) y2
        (by simp [Array.size_set]; omega)).set (j + 3) y3 (by simp [Array.size_set]; omega)
      have hsz4 : buf4.size = n := by simp [buf4, Array.size_set, hsz]
      obtain ⟨hrR, hwR, hvalR, hbytesR⟩ :=
        loopDitFirst2_spec b q q2 iJ iJq hal n hno rem (j + 4) mMid mem' buf4 (by omega) hsz4 (by omega)
          (fun k hk1 hk2 => by
            simp only [buf4]
            rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega)]
            simp only [mMid]
            rw [read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega)]
            exact hv k (by omega) hk2)
          hrest
      have hkeep4 : ∀ r < 4, mem'.read64 (b + UInt64.ofNat (8 * (j + r))) = mMid.read64 (b + UInt64.ofNat (8 * (j + r))) := by
        intro r hr; apply read64_congr_bytes; intro off hoff; apply hbytesR
        intro k hk1 hk2 off2 hoff2 heq
        have htn := congrArg UInt64.toNat heq
        rw [addr_add_mul b (8 * (j + r)) off (by omega), addr_toNat (by omega), addr_toNat (by omega)] at htn; omega
      refine ⟨fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 off hoff => ?_, fun k hk1 hk2 => ?_, fun z hz => ?_⟩
      · by_cases hlt : k < j + 4
        · have hcases : k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 3 := by omega
          rcases hcases with hk | rfl | rfl | rfl
          · rw [hk, ← addr_add_mul b (8 * j) off (by omega)]; exact hr0 off hoff
          · rw [← addr_add_mul b (8 * (j + 1)) off (by omega)]; exact hr1 off hoff
          · rw [← addr_add_mul b (8 * (j + 2)) off (by omega)]; exact hr2 off hoff
          · rw [← addr_add_mul b (8 * (j + 3)) off (by omega)]; exact hr3 off hoff
        · exact hrR k (by omega) hk2 off hoff
      · by_cases hlt : k < j + 4
        · have hcases : k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 3 := by omega
          rcases hcases with hk | rfl | rfl | rfl
          · rw [hk, ← addr_add_mul b (8 * j) off (by omega)]; exact hw0 off hoff
          · rw [← addr_add_mul b (8 * (j + 1)) off (by omega)]; exact hw1 off hoff
          · rw [← addr_add_mul b (8 * (j + 2)) off (by omega)]; exact hw2 off hoff
          · rw [← addr_add_mul b (8 * (j + 3)) off (by omega)]; exact hw3 off hoff
        · exact hwR k (by omega) hk2 off hoff
      · unfold NttFast.ditInvFirst2
        by_cases hlt : k < j + 4
        · rw [ditInvFirst2_out q q2 iJ iJq rem (j + 4) _ _ k (by simp [Array.size_set, hsz]; omega) (Or.inl hlt)]
          have hcases : k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 3 := by omega
          rcases hcases with hk | rfl | rfl | rfl
          · subst k
            have hk0 := hkeep4 0 (by omega); simp only [Nat.add_zero] at hk0
            rw [hk0]
            simp only [mMid]
            rw [read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                Memory.read64_write64]
            rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega),
                Array.getElem_set_self]
          · rw [hkeep4 1 (by omega)]
            simp only [mMid]
            rw [read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                Memory.read64_write64]
            rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), Array.getElem_set_self]
          · rw [hkeep4 2 (by omega)]
            simp only [mMid]
            rw [read64_of_write64_ne_word hal hal (by omega) (by omega) (by omega),
                Memory.read64_write64]
            rw [getElem_set_ne' (by omega), Array.getElem_set_self]
          · rw [hkeep4 3 (by omega)]
            simp only [mMid, Memory.read64_write64, Array.getElem_set_self]; rfl
        · exact hvalR k (by omega) hk2
      · rw [hbytesR z (fun k hk1 hk2 off hoff => hz k (by omega) hk2 off hoff)]
        exact write4_bytes_outside (by omega) (fun r hr off hoff => hz (j + r) (by omega) (by omega) off hoff)

/-- Exact accessed buffer-limb predicate for radix-4 DIF/DIT inner loops. -/
private def r4PB (m j0 rem k : Nat) : Prop :=
  ∃ t < rem, k = j0 + t ∨ k = j0 + t + m ∨ k = j0 + t + m + m ∨ k = j0 + t + m + m + m

/-- Exact accessed twiddle-limb predicate for radix-4 DIF inner loop. -/
private def difPP (idx0 step2 rem k : Nat) : Prop :=
  ∃ t < rem, let i := idx0 + t * step2
    k = i ∨ k = i + 1 ∨ k = i + i ∨ k = i + i + 1 ∨ k = i + i + i ∨ k = i + i + i + 1

/-- Exact accessed twiddle-limb predicate for radix-4 DIT inner loop. -/
private def ditPP (twoN idx0 step2 rem k : Nat) : Prop :=
  ∃ t < rem, let i := idx0 + t * step2
    k = twoN - i ∨ k = twoN - i + 1 ∨ k = twoN - (i + i) ∨ k = twoN - (i + i) + 1 ∨
    k = twoN - (i + i + i) ∨ k = twoN - (i + i + i) + 1

private theorem difFwdR4Inner_out (q q2 J Jq : UInt64) (pows : Array UInt64) (m step2 : Nat) (hs2 : 2 ≤ step2) :
    ∀ (rem j0 idx : Nat) (buf : Array UInt64)
      (hb : j0 + 3 * m + rem ≤ buf.size) (hp : 3 * (idx + rem * step2) ≤ pows.size)
      (k : Nat) (hk : k < buf.size), ¬ r4PB m j0 rem k →
      (NttFast.difFwdR4Inner q q2 J Jq buf pows m j0 idx step2 rem hs2 hb hp)[k]'(by rw [NttFast.difFwdR4Inner_size]; exact hk) = buf[k]
  | 0, _, _, _, _, _, _, _, _ => rfl
  | rem + 1, j0, idx, buf, hb, hp, k, hk, hnot => by
      have hne0 : k ≠ j0 ∧ k ≠ j0 + m ∧ k ≠ j0 + m + m ∧ k ≠ j0 + m + m + m := by
        refine ⟨fun h => hnot ⟨0, by omega, Or.inl (by omega)⟩,
          fun h => hnot ⟨0, by omega, Or.inr (Or.inl (by omega))⟩,
          fun h => hnot ⟨0, by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩,
          fun h => hnot ⟨0, by omega, Or.inr (Or.inr (Or.inr (by omega)))⟩⟩
      have hnotR : ¬ r4PB m (j0 + 1) rem k := fun ⟨t, ht, h⟩ =>
        hnot ⟨t + 1, by omega, by rcases h with h | h | h | h <;> omega⟩
      unfold NttFast.difFwdR4Inner
      rw [difFwdR4Inner_out q q2 J Jq pows m step2 hs2 rem (j0 + 1) (idx + step2) _ _ _ k (by simp [Array.size_set]; exact hk) hnotR]
      rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega)]

private theorem ditInvR4Inner_out (q q2 iJ iJq : UInt64) (pows : Array UInt64) (twoN m step2 : Nat) :
    ∀ (rem j0 idx : Nat) (buf : Array UInt64)
      (hb : j0 + 3 * m + rem ≤ buf.size) (hpHi : twoN ≤ pows.size)
      (hpLo : 3 * (idx + rem * step2) ≤ twoN) (hidxPos : 2 ≤ idx)
      (k : Nat) (hk : k < buf.size), ¬ r4PB m j0 rem k →
      (NttFast.ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 idx step2 rem hb hpHi hpLo hidxPos)[k]'(by rw [NttFast.ditInvR4Inner_size]; exact hk) = buf[k]
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | rem + 1, j0, idx, buf, hb, hpHi, hpLo, hidxPos, k, hk, hnot => by
      have hne0 : k ≠ j0 ∧ k ≠ j0 + m ∧ k ≠ j0 + m + m ∧ k ≠ j0 + m + m + m := by
        refine ⟨fun h => hnot ⟨0, by omega, Or.inl (by omega)⟩,
          fun h => hnot ⟨0, by omega, Or.inr (Or.inl (by omega))⟩,
          fun h => hnot ⟨0, by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩,
          fun h => hnot ⟨0, by omega, Or.inr (Or.inr (Or.inr (by omega)))⟩⟩
      have hnotR : ¬ r4PB m (j0 + 1) rem k := fun ⟨t, ht, h⟩ =>
        hnot ⟨t + 1, by omega, by rcases h with h | h | h | h <;> omega⟩
      unfold NttFast.ditInvR4Inner
      rw [ditInvR4Inner_out q q2 iJ iJq pows twoN m step2 rem (j0 + 1) (idx + step2) _ _ _ _ _ k (by simp [Array.size_set]; exact hk) hnotR]
      rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega)]

private theorem loopDifR4_spec (b p q q2 J Jq : Word) (m step2 : Nat)
    (hmPos : 1 ≤ m) (hs2 : 2 ≤ step2) (halB : b.toNat % 8 = 0) (halP : p.toNat % 8 = 0)
    (lenB lenP : Nat) (hnoB : b.toNat + 8 * lenB < 2 ^ 64) (hnoP : p.toNat + 8 * lenP < 2 ^ 64)
    (hdisjBP : DisjointRanges b lenB p lenP) :
    ∀ (rem j0 idx : Nat) (mem mem' : Memory) (buf pows : Array UInt64),
      rem ≤ m → buf.size = lenB → pows.size = lenP →
      (hb : j0 + 3 * m + rem ≤ buf.size) → (hp : 3 * (idx + rem * step2) ≤ pows.size) →
      (∀ k (_hk : k < buf.size), r4PB m j0 rem k → buf[k] = mem.read64 (b + UInt64.ofNat (8 * k))) →
      (∀ k (_hk : k < pows.size), difPP idx step2 rem k → pows[k] = mem.read64 (p + UInt64.ofNat (8 * k))) →
      ExternSpec.loopDifR4 (b + UInt64.ofNat (8 * j0)) p q q2 J Jq m step2 idx rem mem = some mem' →
      MemArrayS mem b buf (r4PB m j0 rem) ∧
      MemWritableP mem b buf.size (r4PB m j0 rem) ∧
      MemArrayS mem p pows (difPP idx step2 rem) ∧
      MemArrayS mem' b (NttFast.difFwdR4Inner q q2 J Jq buf pows m j0 idx step2 rem hs2 hb hp) (r4PB m j0 rem) ∧
      mem'.readable = mem.readable ∧
      (∀ x, ¬ inRangeP b buf.size (r4PB m j0 rem) x → mem'.bytes x = mem.bytes x)
  | 0, j0, idx, mem, mem', buf, pows, _, hszB, hszP, hb, hp, _, _, hloop => by
      simp only [ExternSpec.loopDifR4, Option.some.injEq] at hloop; subst hloop
      have hempB : ∀ k, ¬ r4PB m j0 0 k := fun _ ⟨_, ht, _⟩ => by omega
      have hempP : ∀ k, ¬ difPP idx step2 0 k := fun _ ⟨_, ht, _⟩ => by omega
      refine ⟨⟨halB, by omega, fun k _ hk => False.elim (hempB k hk), fun k _ hk => False.elim (hempB k hk)⟩,
        fun k _ hk => False.elim (hempB k hk),
        ⟨halP, by omega, fun k _ hk => False.elim (hempP k hk), fun k _ hk => False.elim (hempP k hk)⟩,
        ⟨halB, by rw [NttFast.difFwdR4Inner_size]; omega, fun k _ hk => False.elim (hempB k hk), fun k _ hk => False.elim (hempB k hk)⟩,
        rfl, fun _ _ => rfl⟩
  | rem + 1, j0, idx, mem, mem', buf, pows, hremM, hszB, hszP, hb, hp, hvB, hvP, hloop => by
      simp only [ExternSpec.loopDifR4, bind, Option.bind_eq_some_iff] at hloop
      obtain ⟨x0, hx0, x1, hx1, x2, hx2, x3, hx3, m1, hm1, w2, hw2, wq2, hwq2, m2, hm2,
        w1, hw1, wq1, hwq1, m3, hm3, w3, hw3, wq3, hwq3, m4, hm4, hrest⟩ := hloop
      have ha1 : b + UInt64.ofNat (8 * j0) + UInt64.ofNat (8 * m) = b + UInt64.ofNat (8 * (j0 + m)) := by
        rw [addr_add_mul b (8 * j0) (8 * m) (by omega)]; exact congrArg (b + UInt64.ofNat ·) (by omega)
      have ha2 : b + UInt64.ofNat (8 * j0) + UInt64.ofNat (8 * m) + UInt64.ofNat (8 * m) = b + UInt64.ofNat (8 * (j0 + m + m)) := by
        rw [ha1, addr_add_mul b (8 * (j0 + m)) (8 * m) (by omega)]; exact congrArg (b + UInt64.ofNat ·) (by omega)
      have ha3 : b + UInt64.ofNat (8 * j0) + UInt64.ofNat (8 * m) + UInt64.ofNat (8 * m) + UInt64.ofNat (8 * m) =
          b + UInt64.ofNat (8 * (j0 + m + m + m)) := by
        rw [ha2, addr_add_mul b (8 * (j0 + m + m)) (8 * m) (by omega)]; exact congrArg (b + UInt64.ofNat ·) (by omega)
      rw [ha1] at hx1 hm2; rw [ha2] at hx2 hm3; rw [ha3] at hx3 hm4
      rw [addr_add_8 b j0 (by omega)] at hrest
      obtain ⟨hr0, hv0⟩ := rd64_some_elim hx0; obtain ⟨hr1, hv1⟩ := rd64_some_elim hx1
      obtain ⟨hr2, hv2⟩ := rd64_some_elim hx2; obtain ⟨hr3, hv3⟩ := rd64_some_elim hx3
      obtain ⟨hwd0, rfl⟩ := wr64_some_elim hm1
      obtain ⟨hrw2, hvw2⟩ := rd64_some_elim hw2; obtain ⟨hrwq2, hvwq2⟩ := rd64_some_elim hwq2
      obtain ⟨hwd1, rfl⟩ := wr64_some_elim hm2
      obtain ⟨hrw1, hvw1⟩ := rd64_some_elim hw1; obtain ⟨hrwq1, hvwq1⟩ := rd64_some_elim hwq1
      obtain ⟨hwd2, rfl⟩ := wr64_some_elim hm3
      obtain ⟨hrw3, hvw3⟩ := rd64_some_elim hw3; obtain ⟨hrwq3, hvwq3⟩ := rd64_some_elim hwq3
      obtain ⟨hwd3, rfl⟩ := wr64_some_elim hm4
      have hneBP : ∀ kb < lenB, ∀ kp < lenP, b.toNat + 8 * kb ≠ p.toNat + 8 * kp := fun kb hkb kp hkp => by
        rcases hdisjBP with h | h <;> omega
      have hmulStep : (rem + 1) * step2 = rem * step2 + step2 := Nat.succ_mul rem step2
      -- Match loaded values with `buf` and `pows`
      have hx0E : buf[j0]'(by omega) = x0 := (hvB j0 (by omega) ⟨0, by omega, Or.inl (by omega)⟩).trans hv0
      have hx1E : buf[j0 + m]'(by omega) = x1 := (hvB (j0 + m) (by omega) ⟨0, by omega, Or.inr (Or.inl (by omega))⟩).trans hv1
      have hx2E : buf[j0 + m + m]'(by omega) = x2 := (hvB (j0 + m + m) (by omega) ⟨0, by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩).trans hv2
      have hx3E : buf[j0 + m + m + m]'(by omega) = x3 := (hvB (j0 + m + m + m) (by omega) ⟨0, by omega, Or.inr (Or.inr (Or.inr (by omega)))⟩).trans hv3
      have hvw2' : mem.read64 (p + UInt64.ofNat (8 * (idx + idx))) = w2 := by
        rw [← hvw2]; exact (read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP j0 (by omega) (idx + idx) (by omega))).symm
      have hvwq2' : mem.read64 (p + UInt64.ofNat (8 * (idx + idx + 1))) = wq2 := by
        rw [← hvwq2]; exact (read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP j0 (by omega) (idx + idx + 1) (by omega))).symm
      have hvw1' : mem.read64 (p + UInt64.ofNat (8 * idx)) = w1 := by
        rw [← hvw1, read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP (j0 + m) (by omega) idx (by omega)),
            read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP j0 (by omega) idx (by omega))]
      have hvwq1' : mem.read64 (p + UInt64.ofNat (8 * (idx + 1))) = wq1 := by
        rw [← hvwq1, read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP (j0 + m) (by omega) (idx + 1) (by omega)),
            read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP j0 (by omega) (idx + 1) (by omega))]
      have hvw3' : mem.read64 (p + UInt64.ofNat (8 * (idx + idx + idx))) = w3 := by
        rw [← hvw3, read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP (j0 + m + m) (by omega) (idx + idx + idx) (by omega)),
            read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP (j0 + m) (by omega) (idx + idx + idx) (by omega)),
            read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP j0 (by omega) (idx + idx + idx) (by omega))]
      have hvwq3' : mem.read64 (p + UInt64.ofNat (8 * (idx + idx + idx + 1))) = wq3 := by
        rw [← hvwq3, read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP (j0 + m + m) (by omega) (idx + idx + idx + 1) (by omega)),
            read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP (j0 + m) (by omega) (idx + idx + idx + 1) (by omega)),
            read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP j0 (by omega) (idx + idx + idx + 1) (by omega))]
      have hw1E : pows[idx]'(by omega) = w1 := (hvP idx (by omega) ⟨0, by omega, Or.inl (by simp)⟩).trans hvw1'
      have hwq1E : pows[idx + 1]'(by omega) = wq1 := (hvP (idx + 1) (by omega) ⟨0, by omega, Or.inr (Or.inl (by simp))⟩).trans hvwq1'
      have hw2E : pows[idx + idx]'(by omega) = w2 := (hvP (idx + idx) (by omega) ⟨0, by omega, Or.inr (Or.inr (Or.inl (by simp)))⟩).trans hvw2'
      have hwq2E : pows[idx + idx + 1]'(by omega) = wq2 := (hvP (idx + idx + 1) (by omega) ⟨0, by omega, Or.inr (Or.inr (Or.inr (Or.inl (by simp))))⟩).trans hvwq2'
      have hw3E : pows[idx + idx + idx]'(by omega) = w3 := (hvP (idx + idx + idx) (by omega) ⟨0, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))⟩).trans hvw3'
      have hwq3E : pows[idx + idx + idx + 1]'(by omega) = wq3 := (hvP (idx + idx + idx + 1) (by omega) ⟨0, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp)))))⟩).trans hvwq3'
      let a0 := NttFast.add2Q q2 (buf[j0]'(by omega)) (buf[j0 + m + m]'(by omega))
      let d0 := NttFast.sub2Q q2 (buf[j0]'(by omega)) (buf[j0 + m + m]'(by omega))
      let a1 := NttFast.add2Q q2 (buf[j0 + m]'(by omega)) (buf[j0 + m + m + m]'(by omega))
      let d1 := NttFast.mulShoup q J Jq ((buf[j0 + m]'(by omega)) + q2 - (buf[j0 + m + m + m]'(by omega)))
      let y0 := NttFast.add2Q q2 a0 a1
      let y1 := NttFast.mulShoup q (pows[idx + idx]'(by omega)) (pows[idx + idx + 1]'(by omega)) (a0 + q2 - a1)
      let y2 := NttFast.mulShoup q (pows[idx]'(by omega)) (pows[idx + 1]'(by omega)) (d0 + d1)
      let y3 := NttFast.mulShoup q (pows[idx + idx + idx]'(by omega)) (pows[idx + idx + idx + 1]'(by omega)) (d0 + q2 - d1)
      have hyE : ExternSpec.add2Q q2 (ExternSpec.add2Q q2 x0 x2) (ExternSpec.add2Q q2 x1 x3) = y0 ∧
          ExternSpec.mulShoup q w2 wq2 (ExternSpec.add2Q q2 x0 x2 + q2 - ExternSpec.add2Q q2 x1 x3) = y1 ∧
          ExternSpec.mulShoup q w1 wq1 (ExternSpec.sub2Q q2 x0 x2 + ExternSpec.mulShoup q J Jq (x1 + q2 - x3)) = y2 ∧
          ExternSpec.mulShoup q w3 wq3 (ExternSpec.sub2Q q2 x0 x2 + q2 - ExternSpec.mulShoup q J Jq (x1 + q2 - x3)) = y3 := by
        simp only [← hx0E, ← hx1E, ← hx2E, ← hx3E, ← hw1E, ← hwq1E, ← hw2E, ← hwq2E, ← hw3E, ← hwq3E,
          add2Q_spec_eq, sub2Q_spec_eq, mulShoup_spec_eq, y0, y1, y2, y3, a0, d0, a1, d1, and_self]
      rw [hyE.1, hyE.2.1, hyE.2.2.1, hyE.2.2.2] at hrest
      let mMid := (((mem.write64 (b + UInt64.ofNat (8 * j0)) y0).write64 (b + UInt64.ofNat (8 * (j0 + m))) y1).write64
        (b + UInt64.ofNat (8 * (j0 + m + m))) y2).write64 (b + UInt64.ofNat (8 * (j0 + m + m + m))) y3
      let buf4 := (((buf.set j0 y0 (by omega)).set (j0 + m) y1 (by simp [Array.size_set]; omega)).set (j0 + m + m) y2
        (by simp [Array.size_set]; omega)).set (j0 + m + m + m) y3 (by simp [Array.size_set]; omega)
      have hsz4 : buf4.size = lenB := by simp [buf4, Array.size_set, hszB]
      have hdisj0R : ∀ k, r4PB m (j0 + 1) rem k →
          k ≠ j0 ∧ k ≠ j0 + m ∧ k ≠ j0 + m + m ∧ k ≠ j0 + m + m + m := fun k ⟨t, ht, h⟩ => by
        rcases h with h | h | h | h <;> omega
      obtain ⟨hmBR, hwBR, hmPR, hmBOutR, hreadR, hbytesR⟩ :=
        loopDifR4_spec b p q q2 J Jq m step2 hmPos hs2 halB halP lenB lenP hnoB hnoP hdisjBP
          rem (j0 + 1) (idx + step2) mMid mem' buf4 pows (by omega) hsz4 hszP (by omega) (by omega)
          (fun k hk hpk => by
            have hne := hdisj0R k hpk
            simp only [buf4]
            rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega)]
            simp only [mMid]
            rw [read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega)]
            have hpk0 : r4PB m j0 (rem + 1) k := by
              obtain ⟨t, ht, h⟩ := hpk
              exact ⟨t + 1, by omega, by rcases h with h | h | h | h <;> omega⟩
            exact hvB k (by omega) hpk0)
          (fun k hk hpk => by
            simp only [mMid]
            rw [read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP _ (by omega) k (by omega)),
                read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP _ (by omega) k (by omega)),
                read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP _ (by omega) k (by omega)),
                read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP _ (by omega) k (by omega))]
            have hpk0 : difPP idx step2 (rem + 1) k := by
              obtain ⟨t, ht, h⟩ := hpk
              refine ⟨t + 1, by omega, ?_⟩
              have heq : idx + (t + 1) * step2 = idx + step2 + t * step2 := by rw [Nat.succ_mul]; omega
              simpa only [heq] using h
            exact hvP k hk hpk0)
          hrest
      have hsplitPB : ∀ k, r4PB m j0 (rem + 1) k →
          (k = j0 ∨ k = j0 + m ∨ k = j0 + m + m ∨ k = j0 + m + m + m) ∨ r4PB m (j0 + 1) rem k := by
        intro k ⟨t, ht, h⟩
        cases t with
        | zero => exact Or.inl (by rcases h with h | h | h | h <;> omega)
        | succ t' => exact Or.inr ⟨t', by omega, by rcases h with h | h | h | h <;> omega⟩
      have hsplitPP : ∀ k, difPP idx step2 (rem + 1) k →
          (k = idx ∨ k = idx + 1 ∨ k = idx + idx ∨ k = idx + idx + 1 ∨
            k = idx + idx + idx ∨ k = idx + idx + idx + 1) ∨ difPP (idx + step2) step2 rem k := by
        intro k ⟨t, ht, h⟩
        cases t with
        | zero => exact Or.inl (by simpa using h)
        | succ t' =>
            refine Or.inr ⟨t', by omega, ?_⟩
            have heq : idx + step2 + t' * step2 = idx + (t' + 1) * step2 := by rw [Nat.succ_mul]; omega
            simpa only [heq] using h
      have hkeep0 : ∀ k, (k = j0 ∨ k = j0 + m ∨ k = j0 + m + m ∨ k = j0 + m + m + m) →
          mem'.read64 (b + UInt64.ofNat (8 * k)) = mMid.read64 (b + UInt64.ofNat (8 * k)) := by
        intro k hk
        apply read64_congr_bytes; intro off hoff; apply hbytesR
        intro ⟨k2, hk2, hpk2, off2, hoff2, heq⟩
        have hne := hdisj0R k2 hpk2
        have htn := congrArg UInt64.toNat heq
        rw [addr_add_mul b (8 * k) off (by rcases hk with rfl | rfl | rfl | rfl <;> omega),
            addr_toNat (by rcases hk with rfl | rfl | rfl | rfl <;> omega), addr_toNat (by omega)] at htn
        rcases hk with rfl | rfl | rfl | rfl <;> omega
      have hrm : mem'.readable = mem.readable := hreadR
      refine ⟨⟨halB, by omega, fun k hk hpk off hoff => ?_, fun k hk hpk => (hvB k hk hpk).symm⟩,
        fun k hk hpk off hoff => ?_,
        ⟨halP, by omega, fun k hk hpk off hoff => ?_, fun k hk hpk => (hvP k hk hpk).symm⟩,
        ⟨halB, by rw [NttFast.difFwdR4Inner_size]; omega, fun k hk hpk off hoff => ?_, fun k hk hpk => ?_⟩,
        hrm, fun z hz => ?_⟩
      · rcases hsplitPB k hpk with h0 | hR
        · rcases h0 with hk0 | rfl | rfl | rfl
          · rw [hk0, ← addr_add_mul b (8 * j0) off (by omega)]; exact hr0 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m)) off (by omega)]; exact hr1 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m + m)) off (by omega)]; exact hr2 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m + m + m)) off (by omega)]; exact hr3 off hoff
        · exact hmBR.readable k (by omega) hR off hoff
      · rcases hsplitPB k hpk with h0 | hR
        · rcases h0 with hk0 | rfl | rfl | rfl
          · rw [hk0, ← addr_add_mul b (8 * j0) off (by omega)]; exact hwd0 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m)) off (by omega)]; exact hwd1 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m + m)) off (by omega)]; exact hwd2 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m + m + m)) off (by omega)]; exact hwd3 off hoff
        · exact hwBR k (by omega) hR off hoff
      · rcases hsplitPP k hpk with h0 | hR
        · rcases h0 with hk0 | rfl | rfl | rfl | rfl | rfl
          · rw [hk0, ← addr_add_mul p (8 * idx) off (by omega)]; exact hrw1 off hoff
          · rw [← addr_add_mul p (8 * (idx + 1)) off (by omega)]; exact hrwq1 off hoff
          · rw [← addr_add_mul p (8 * (idx + idx)) off (by omega)]; exact hrw2 off hoff
          · rw [← addr_add_mul p (8 * (idx + idx + 1)) off (by omega)]; exact hrwq2 off hoff
          · rw [← addr_add_mul p (8 * (idx + idx + idx)) off (by omega)]; exact hrw3 off hoff
          · rw [← addr_add_mul p (8 * (idx + idx + idx + 1)) off (by omega)]; exact hrwq3 off hoff
        · exact hmPR.readable k hk hR off hoff
      · rw [hrm]
        rcases hsplitPB k hpk with h0 | hR
        · rcases h0 with hk0 | rfl | rfl | rfl
          · rw [hk0, ← addr_add_mul b (8 * j0) off (by omega)]; exact hr0 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m)) off (by omega)]; exact hr1 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m + m)) off (by omega)]; exact hr2 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m + m + m)) off (by omega)]; exact hr3 off hoff
        · exact hmBR.readable k (by rw [NttFast.difFwdR4Inner_size] at hk; omega) hR off hoff
      · unfold NttFast.difFwdR4Inner
        rcases hsplitPB k hpk with h0 | hR
        · have hnotR : ¬ r4PB m (j0 + 1) rem k := fun h => by
            have := hdisj0R k h; rcases h0 with rfl | rfl | rfl | rfl <;> omega
          rw [difFwdR4Inner_out q q2 J Jq pows m step2 hs2 rem (j0 + 1) (idx + step2) _ _ _ k (by rw [NttFast.difFwdR4Inner_size] at hk; simp [Array.size_set]; omega) hnotR]
          rw [hkeep0 k h0]
          rcases h0 with hk0 | rfl | rfl | rfl
          · subst k; simp only [mMid]
            rw [read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                Memory.read64_write64]
            rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega),
                Array.getElem_set_self]
          · simp only [mMid]
            rw [read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                Memory.read64_write64]
            rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), Array.getElem_set_self]
          · simp only [mMid]
            rw [read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                Memory.read64_write64]
            rw [getElem_set_ne' (by omega), Array.getElem_set_self]
          · simp only [mMid, Memory.read64_write64, Array.getElem_set_self]; rfl
        · exact hmBOutR.matchesLimbs k (by rw [NttFast.difFwdR4Inner_size] at hk ⊢; omega) hR
      · have hnotR : ¬ inRangeP b buf4.size (r4PB m (j0 + 1) rem) z := fun ⟨k, hk, hpk, off, hoff, heq⟩ =>
          hz ⟨k, by omega, by obtain ⟨t, ht, h⟩ := hpk; exact ⟨t + 1, by omega, by rcases h with h | h | h | h <;> omega⟩, off, hoff, heq⟩
        rw [hbytesR z hnotR]
        have hnot0 : ∀ k, (k = j0 ∨ k = j0 + m ∨ k = j0 + m + m ∨ k = j0 + m + m + m) →
            ∀ off < 8, z ≠ b + UInt64.ofNat (8 * k) + UInt64.ofNat off := fun k hk off hoff heq =>
          hz ⟨k, by rcases hk with rfl | rfl | rfl | rfl <;> omega,
              ⟨0, by omega, by rcases hk with rfl | rfl | rfl | rfl <;> omega⟩,
              off, hoff, by rw [← addr_add_mul b (8 * k) off (by rcases hk with rfl | rfl | rfl | rfl <;> omega)]; exact heq⟩
        simp only [mMid]
        rw [Memory.write64_bytes_outside _ _ _ _ (hnot0 _ (Or.inr (Or.inr (Or.inr rfl)))),
            Memory.write64_bytes_outside _ _ _ _ (hnot0 _ (Or.inr (Or.inr (Or.inl rfl)))),
            Memory.write64_bytes_outside _ _ _ _ (hnot0 _ (Or.inr (Or.inl rfl))),
            Memory.write64_bytes_outside _ _ _ _ (hnot0 _ (Or.inl rfl))]

private theorem loopDitR4_spec (b p q q2 iJ iJq : Word) (twoN m step2 : Nat)
    (hmPos : 1 ≤ m) (halB : b.toNat % 8 = 0) (halP : p.toNat % 8 = 0)
    (lenB lenP : Nat) (hnoB : b.toNat + 8 * lenB < 2 ^ 64) (hnoP : p.toNat + 8 * lenP < 2 ^ 64)
    (hdisjBP : DisjointRanges b lenB p lenP) :
    ∀ (rem j0 idx : Nat) (mem mem' : Memory) (buf pows : Array UInt64),
      rem ≤ m → buf.size = lenB → pows.size = lenP →
      (hb : j0 + 3 * m + rem ≤ buf.size) → (hpHi : twoN ≤ pows.size) →
      (hpLo : 3 * (idx + rem * step2) ≤ twoN) → (hidxPos : 2 ≤ idx) →
      (∀ k (_hk : k < buf.size), r4PB m j0 rem k → buf[k] = mem.read64 (b + UInt64.ofNat (8 * k))) →
      (∀ k (_hk : k < pows.size), ditPP twoN idx step2 rem k → pows[k] = mem.read64 (p + UInt64.ofNat (8 * k))) →
      ExternSpec.loopDitR4 (b + UInt64.ofNat (8 * j0)) p q q2 iJ iJq twoN m step2 idx rem mem = some mem' →
      MemArrayS mem b buf (r4PB m j0 rem) ∧
      MemWritableP mem b buf.size (r4PB m j0 rem) ∧
      MemArrayS mem p pows (ditPP twoN idx step2 rem) ∧
      MemArrayS mem' b (NttFast.ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 idx step2 rem hb hpHi hpLo hidxPos) (r4PB m j0 rem) ∧
      mem'.readable = mem.readable ∧
      (∀ x, ¬ inRangeP b buf.size (r4PB m j0 rem) x → mem'.bytes x = mem.bytes x)
  | 0, j0, idx, mem, mem', buf, pows, _, hszB, hszP, hb, hpHi, hpLo, hidxPos, _, _, hloop => by
      simp only [ExternSpec.loopDitR4, Option.some.injEq] at hloop; subst hloop
      have hempB : ∀ k, ¬ r4PB m j0 0 k := fun _ ⟨_, ht, _⟩ => by omega
      have hempP : ∀ k, ¬ ditPP twoN idx step2 0 k := fun _ ⟨_, ht, _⟩ => by omega
      refine ⟨⟨halB, by omega, fun k _ hk => False.elim (hempB k hk), fun k _ hk => False.elim (hempB k hk)⟩,
        fun k _ hk => False.elim (hempB k hk),
        ⟨halP, by omega, fun k _ hk => False.elim (hempP k hk), fun k _ hk => False.elim (hempP k hk)⟩,
        ⟨halB, by rw [NttFast.ditInvR4Inner_size]; omega, fun k _ hk => False.elim (hempB k hk), fun k _ hk => False.elim (hempB k hk)⟩,
        rfl, fun _ _ => rfl⟩
  | rem + 1, j0, idx, mem, mem', buf, pows, hremM, hszB, hszP, hb, hpHi, hpLo, hidxPos, hvB, hvP, hloop => by
      simp only [ExternSpec.loopDitR4, bind, Option.bind_eq_some_iff] at hloop
      obtain ⟨x0, hx0, x1, hx1, x2, hx2, x3, hx3, w2, hw2, wq2, hwq2,
        w1, hw1, wq1, hwq1, w3, hw3, wq3, hwq3, m1, hm1, m2, hm2, m3, hm3, m4, hm4, hrest⟩ := hloop
      have ha1 : b + UInt64.ofNat (8 * j0) + UInt64.ofNat (8 * m) = b + UInt64.ofNat (8 * (j0 + m)) := by
        rw [addr_add_mul b (8 * j0) (8 * m) (by omega)]; exact congrArg (b + UInt64.ofNat ·) (by omega)
      have ha2 : b + UInt64.ofNat (8 * j0) + UInt64.ofNat (8 * m) + UInt64.ofNat (8 * m) = b + UInt64.ofNat (8 * (j0 + m + m)) := by
        rw [ha1, addr_add_mul b (8 * (j0 + m)) (8 * m) (by omega)]; exact congrArg (b + UInt64.ofNat ·) (by omega)
      have ha3 : b + UInt64.ofNat (8 * j0) + UInt64.ofNat (8 * m) + UInt64.ofNat (8 * m) + UInt64.ofNat (8 * m) =
          b + UInt64.ofNat (8 * (j0 + m + m + m)) := by
        rw [ha2, addr_add_mul b (8 * (j0 + m + m)) (8 * m) (by omega)]; exact congrArg (b + UInt64.ofNat ·) (by omega)
      rw [ha1] at hx1 hm2; rw [ha2] at hx2 hm3; rw [ha3] at hx3 hm4
      rw [addr_add_8 b j0 (by omega)] at hrest
      obtain ⟨hr0, hv0⟩ := rd64_some_elim hx0; obtain ⟨hr1, hv1⟩ := rd64_some_elim hx1
      obtain ⟨hr2, hv2⟩ := rd64_some_elim hx2; obtain ⟨hr3, hv3⟩ := rd64_some_elim hx3
      obtain ⟨hrw2, hvw2⟩ := rd64_some_elim hw2; obtain ⟨hrwq2, hvwq2⟩ := rd64_some_elim hwq2
      obtain ⟨hrw1, hvw1⟩ := rd64_some_elim hw1; obtain ⟨hrwq1, hvwq1⟩ := rd64_some_elim hwq1
      obtain ⟨hrw3, hvw3⟩ := rd64_some_elim hw3; obtain ⟨hrwq3, hvwq3⟩ := rd64_some_elim hwq3
      obtain ⟨hwd0, rfl⟩ := wr64_some_elim hm1; obtain ⟨hwd1, rfl⟩ := wr64_some_elim hm2
      obtain ⟨hwd2, rfl⟩ := wr64_some_elim hm3; obtain ⟨hwd3, rfl⟩ := wr64_some_elim hm4
      have hneBP : ∀ kb < lenB, ∀ kp < lenP, b.toNat + 8 * kb ≠ p.toNat + 8 * kp := fun kb hkb kp hkp => by
        rcases hdisjBP with h | h <;> omega
      have hmulStep : (rem + 1) * step2 = rem * step2 + step2 := Nat.succ_mul rem step2
      have hx0E : buf[j0]'(by omega) = x0 := (hvB j0 (by omega) ⟨0, by omega, Or.inl (by omega)⟩).trans hv0
      have hx1E : buf[j0 + m]'(by omega) = x1 := (hvB (j0 + m) (by omega) ⟨0, by omega, Or.inr (Or.inl (by omega))⟩).trans hv1
      have hx2E : buf[j0 + m + m]'(by omega) = x2 := (hvB (j0 + m + m) (by omega) ⟨0, by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩).trans hv2
      have hx3E : buf[j0 + m + m + m]'(by omega) = x3 := (hvB (j0 + m + m + m) (by omega) ⟨0, by omega, Or.inr (Or.inr (Or.inr (by omega)))⟩).trans hv3
      have hw1E : pows[twoN - idx]'(by omega) = w1 := (hvP (twoN - idx) (by omega) ⟨0, by omega, Or.inl (by simp)⟩).trans hvw1
      have hwq1E : pows[twoN - idx + 1]'(by omega) = wq1 := (hvP (twoN - idx + 1) (by omega) ⟨0, by omega, Or.inr (Or.inl (by simp))⟩).trans hvwq1
      have hw2E : pows[twoN - (idx + idx)]'(by omega) = w2 := (hvP (twoN - (idx + idx)) (by omega) ⟨0, by omega, Or.inr (Or.inr (Or.inl (by simp)))⟩).trans hvw2
      have hwq2E : pows[twoN - (idx + idx) + 1]'(by omega) = wq2 := (hvP (twoN - (idx + idx) + 1) (by omega) ⟨0, by omega, Or.inr (Or.inr (Or.inr (Or.inl (by simp))))⟩).trans hvwq2
      have hw3E : pows[twoN - (idx + idx + idx)]'(by omega) = w3 := (hvP (twoN - (idx + idx + idx)) (by omega) ⟨0, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))⟩).trans hvw3
      have hwq3E : pows[twoN - (idx + idx + idx) + 1]'(by omega) = wq3 := (hvP (twoN - (idx + idx + idx) + 1) (by omega) ⟨0, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp)))))⟩).trans hvwq3
      let t1 := NttFast.mulShoup q (pows[twoN - (idx + idx)]'(by omega)) (pows[twoN - (idx + idx) + 1]'(by omega)) (buf[j0 + m]'(by omega))
      let t2 := NttFast.mulShoup q (pows[twoN - idx]'(by omega)) (pows[twoN - idx + 1]'(by omega)) (buf[j0 + m + m]'(by omega))
      let t3 := NttFast.mulShoup q (pows[twoN - (idx + idx + idx)]'(by omega)) (pows[twoN - (idx + idx + idx) + 1]'(by omega)) (buf[j0 + m + m + m]'(by omega))
      let s0 := NttFast.add2Q q2 (buf[j0]'(by omega)) t1
      let d0 := NttFast.sub2Q q2 (buf[j0]'(by omega)) t1
      let s1 := NttFast.add2Q q2 t2 t3
      let d1 := NttFast.mulShoup q iJ iJq (t2 + q2 - t3)
      let y0 := NttFast.add2Q q2 s0 s1
      let y1 := NttFast.add2Q q2 d0 d1
      let y2 := NttFast.sub2Q q2 s0 s1
      let y3 := NttFast.sub2Q q2 d0 d1
      have hyE : ExternSpec.add2Q q2 (ExternSpec.add2Q q2 x0 (ExternSpec.mulShoup q w2 wq2 x1))
            (ExternSpec.add2Q q2 (ExternSpec.mulShoup q w1 wq1 x2) (ExternSpec.mulShoup q w3 wq3 x3)) = y0 ∧
          ExternSpec.add2Q q2 (ExternSpec.sub2Q q2 x0 (ExternSpec.mulShoup q w2 wq2 x1))
            (ExternSpec.mulShoup q iJ iJq (ExternSpec.mulShoup q w1 wq1 x2 + q2 - ExternSpec.mulShoup q w3 wq3 x3)) = y1 ∧
          ExternSpec.sub2Q q2 (ExternSpec.add2Q q2 x0 (ExternSpec.mulShoup q w2 wq2 x1))
            (ExternSpec.add2Q q2 (ExternSpec.mulShoup q w1 wq1 x2) (ExternSpec.mulShoup q w3 wq3 x3)) = y2 ∧
          ExternSpec.sub2Q q2 (ExternSpec.sub2Q q2 x0 (ExternSpec.mulShoup q w2 wq2 x1))
            (ExternSpec.mulShoup q iJ iJq (ExternSpec.mulShoup q w1 wq1 x2 + q2 - ExternSpec.mulShoup q w3 wq3 x3)) = y3 := by
        simp only [← hx0E, ← hx1E, ← hx2E, ← hx3E, ← hw1E, ← hwq1E, ← hw2E, ← hwq2E, ← hw3E, ← hwq3E,
          add2Q_spec_eq, sub2Q_spec_eq, mulShoup_spec_eq, y0, y1, y2, y3, s0, d0, s1, d1, t1, t2, t3, and_self]
      rw [hyE.1, hyE.2.1, hyE.2.2.1, hyE.2.2.2] at hrest
      let mMid := (((mem.write64 (b + UInt64.ofNat (8 * j0)) y0).write64 (b + UInt64.ofNat (8 * (j0 + m))) y1).write64
        (b + UInt64.ofNat (8 * (j0 + m + m))) y2).write64 (b + UInt64.ofNat (8 * (j0 + m + m + m))) y3
      let buf4 := (((buf.set j0 y0 (by omega)).set (j0 + m) y1 (by simp [Array.size_set]; omega)).set (j0 + m + m) y2
        (by simp [Array.size_set]; omega)).set (j0 + m + m + m) y3 (by simp [Array.size_set]; omega)
      have hsz4 : buf4.size = lenB := by simp [buf4, Array.size_set, hszB]
      have hdisj0R : ∀ k, r4PB m (j0 + 1) rem k →
          k ≠ j0 ∧ k ≠ j0 + m ∧ k ≠ j0 + m + m ∧ k ≠ j0 + m + m + m := fun k ⟨t, ht, h⟩ => by
        rcases h with h | h | h | h <;> omega
      obtain ⟨hmBR, hwBR, hmPR, hmBOutR, hreadR, hbytesR⟩ :=
        loopDitR4_spec b p q q2 iJ iJq twoN m step2 hmPos halB halP lenB lenP hnoB hnoP hdisjBP
          rem (j0 + 1) (idx + step2) mMid mem' buf4 pows (by omega) hsz4 hszP (by omega) hpHi (by omega) (by omega)
          (fun k hk hpk => by
            have hne := hdisj0R k hpk
            simp only [buf4]
            rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega)]
            simp only [mMid]
            rw [read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega)]
            have hpk0 : r4PB m j0 (rem + 1) k := by
              obtain ⟨t, ht, h⟩ := hpk
              exact ⟨t + 1, by omega, by rcases h with h | h | h | h <;> omega⟩
            exact hvB k (by omega) hpk0)
          (fun k hk hpk => by
            simp only [mMid]
            rw [read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP _ (by omega) k (by omega)),
                read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP _ (by omega) k (by omega)),
                read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP _ (by omega) k (by omega)),
                read64_of_write64_ne_word halB halP (by omega) (by omega) (hneBP _ (by omega) k (by omega))]
            have hpk0 : ditPP twoN idx step2 (rem + 1) k := by
              obtain ⟨t, ht, h⟩ := hpk
              refine ⟨t + 1, by omega, ?_⟩
              have heq : idx + (t + 1) * step2 = idx + step2 + t * step2 := by rw [Nat.succ_mul]; omega
              simpa only [heq] using h
            exact hvP k hk hpk0)
          hrest
      have hsplitPB : ∀ k, r4PB m j0 (rem + 1) k →
          (k = j0 ∨ k = j0 + m ∨ k = j0 + m + m ∨ k = j0 + m + m + m) ∨ r4PB m (j0 + 1) rem k := by
        intro k ⟨t, ht, h⟩
        cases t with
        | zero => exact Or.inl (by rcases h with h | h | h | h <;> omega)
        | succ t' => exact Or.inr ⟨t', by omega, by rcases h with h | h | h | h <;> omega⟩
      have hsplitPP : ∀ k, ditPP twoN idx step2 (rem + 1) k →
          (k = twoN - idx ∨ k = twoN - idx + 1 ∨ k = twoN - (idx + idx) ∨ k = twoN - (idx + idx) + 1 ∨
            k = twoN - (idx + idx + idx) ∨ k = twoN - (idx + idx + idx) + 1) ∨ ditPP twoN (idx + step2) step2 rem k := by
        intro k ⟨t, ht, h⟩
        cases t with
        | zero => exact Or.inl (by simpa using h)
        | succ t' =>
            refine Or.inr ⟨t', by omega, ?_⟩
            have heq : idx + step2 + t' * step2 = idx + (t' + 1) * step2 := by rw [Nat.succ_mul]; omega
            simpa only [heq] using h
      have hkeep0 : ∀ k, (k = j0 ∨ k = j0 + m ∨ k = j0 + m + m ∨ k = j0 + m + m + m) →
          mem'.read64 (b + UInt64.ofNat (8 * k)) = mMid.read64 (b + UInt64.ofNat (8 * k)) := by
        intro k hk
        apply read64_congr_bytes; intro off hoff; apply hbytesR
        intro ⟨k2, hk2, hpk2, off2, hoff2, heq⟩
        have hne := hdisj0R k2 hpk2
        have htn := congrArg UInt64.toNat heq
        rw [addr_add_mul b (8 * k) off (by rcases hk with rfl | rfl | rfl | rfl <;> omega),
            addr_toNat (by rcases hk with rfl | rfl | rfl | rfl <;> omega), addr_toNat (by omega)] at htn
        rcases hk with rfl | rfl | rfl | rfl <;> omega
      have hrm : mem'.readable = mem.readable := hreadR
      refine ⟨⟨halB, by omega, fun k hk hpk off hoff => ?_, fun k hk hpk => (hvB k hk hpk).symm⟩,
        fun k hk hpk off hoff => ?_,
        ⟨halP, by omega, fun k hk hpk off hoff => ?_, fun k hk hpk => (hvP k hk hpk).symm⟩,
        ⟨halB, by rw [NttFast.ditInvR4Inner_size]; omega, fun k hk hpk off hoff => ?_, fun k hk hpk => ?_⟩,
        hrm, fun z hz => ?_⟩
      · rcases hsplitPB k hpk with h0 | hR
        · rcases h0 with hk0 | rfl | rfl | rfl
          · rw [hk0, ← addr_add_mul b (8 * j0) off (by omega)]; exact hr0 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m)) off (by omega)]; exact hr1 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m + m)) off (by omega)]; exact hr2 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m + m + m)) off (by omega)]; exact hr3 off hoff
        · exact hmBR.readable k (by omega) hR off hoff
      · rcases hsplitPB k hpk with h0 | hR
        · rcases h0 with hk0 | rfl | rfl | rfl
          · rw [hk0, ← addr_add_mul b (8 * j0) off (by omega)]; exact hwd0 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m)) off (by omega)]; exact hwd1 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m + m)) off (by omega)]; exact hwd2 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m + m + m)) off (by omega)]; exact hwd3 off hoff
        · exact hwBR k (by omega) hR off hoff
      · rcases hsplitPP k hpk with h0 | hR
        · rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [← addr_add_mul p (8 * (twoN - idx)) off (by omega)]; exact hrw1 off hoff
          · rw [← addr_add_mul p (8 * (twoN - idx + 1)) off (by omega)]; exact hrwq1 off hoff
          · rw [← addr_add_mul p (8 * (twoN - (idx + idx))) off (by omega)]; exact hrw2 off hoff
          · rw [← addr_add_mul p (8 * (twoN - (idx + idx) + 1)) off (by omega)]; exact hrwq2 off hoff
          · rw [← addr_add_mul p (8 * (twoN - (idx + idx + idx))) off (by omega)]; exact hrw3 off hoff
          · rw [← addr_add_mul p (8 * (twoN - (idx + idx + idx) + 1)) off (by omega)]; exact hrwq3 off hoff
        · exact hmPR.readable k hk hR off hoff
      · rw [hrm]
        rcases hsplitPB k hpk with h0 | hR
        · rcases h0 with hk0 | rfl | rfl | rfl
          · rw [hk0, ← addr_add_mul b (8 * j0) off (by omega)]; exact hr0 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m)) off (by omega)]; exact hr1 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m + m)) off (by omega)]; exact hr2 off hoff
          · rw [← addr_add_mul b (8 * (j0 + m + m + m)) off (by omega)]; exact hr3 off hoff
        · exact hmBR.readable k (by rw [NttFast.ditInvR4Inner_size] at hk; omega) hR off hoff
      · unfold NttFast.ditInvR4Inner
        rcases hsplitPB k hpk with h0 | hR
        · have hnotR : ¬ r4PB m (j0 + 1) rem k := fun h => by
            have := hdisj0R k h; rcases h0 with rfl | rfl | rfl | rfl <;> omega
          rw [ditInvR4Inner_out q q2 iJ iJq pows twoN m step2 rem (j0 + 1) (idx + step2) _ _ _ _ _ k (by rw [NttFast.ditInvR4Inner_size] at hk; simp [Array.size_set]; omega) hnotR]
          rw [hkeep0 k h0]
          rcases h0 with hk0 | rfl | rfl | rfl
          · subst k; simp only [mMid]
            rw [read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                Memory.read64_write64]
            rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), getElem_set_ne' (by omega),
                Array.getElem_set_self]
          · simp only [mMid]
            rw [read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                Memory.read64_write64]
            rw [getElem_set_ne' (by omega), getElem_set_ne' (by omega), Array.getElem_set_self]
          · simp only [mMid]
            rw [read64_of_write64_ne_word halB halB (by omega) (by omega) (by omega),
                Memory.read64_write64]
            rw [getElem_set_ne' (by omega), Array.getElem_set_self]
          · simp only [mMid, Memory.read64_write64, Array.getElem_set_self]; rfl
        · exact hmBOutR.matchesLimbs k (by rw [NttFast.ditInvR4Inner_size] at hk ⊢; omega) hR
      · have hnotR : ¬ inRangeP b buf4.size (r4PB m (j0 + 1) rem) z := fun ⟨k, hk, hpk, off, hoff, heq⟩ =>
          hz ⟨k, by omega, by obtain ⟨t, ht, h⟩ := hpk; exact ⟨t + 1, by omega, by rcases h with h | h | h | h <;> omega⟩, off, hoff, heq⟩
        rw [hbytesR z hnotR]
        have hnot0 : ∀ k, (k = j0 ∨ k = j0 + m ∨ k = j0 + m + m ∨ k = j0 + m + m + m) →
            ∀ off < 8, z ≠ b + UInt64.ofNat (8 * k) + UInt64.ofNat off := fun k hk off hoff heq =>
          hz ⟨k, by rcases hk with rfl | rfl | rfl | rfl <;> omega,
              ⟨0, by omega, by rcases hk with rfl | rfl | rfl | rfl <;> omega⟩,
              off, hoff, by rw [← addr_add_mul b (8 * k) off (by rcases hk with rfl | rfl | rfl | rfl <;> omega)]; exact heq⟩
        simp only [mMid]
        rw [Memory.write64_bytes_outside _ _ _ _ (hnot0 _ (Or.inr (Or.inr (Or.inr rfl)))),
            Memory.write64_bytes_outside _ _ _ _ (hnot0 _ (Or.inr (Or.inr (Or.inl rfl)))),
            Memory.write64_bytes_outside _ _ _ _ (hnot0 _ (Or.inr (Or.inl rfl))),
            Memory.write64_bytes_outside _ _ _ _ (hnot0 _ (Or.inl rfl))]


private theorem guard_some_elim {p : Prop} [Decidable p] {α : Type} {f : PUnit → Option α} {x : α}
    (h : ((guard p : Option PUnit) >>= f) = some x) : p ∧ f PUnit.unit = some x := by
  by_cases hp : p
  · exact ⟨hp, by simpa [guard, hp, pure] using h⟩
  · simp [guard, hp, failure] at h

private theorem disjointRanges_of_inStack {xm : Memory} {b sBase : Word} {len sLen : Nat}
    (hlen : 0 < len) (hsLen : 0 < sLen)
    (hnoB : b.toNat + 8 * len < 2 ^ 64) (hnoS : sBase.toNat + 8 * sLen ≤ 2 ^ 64)
    (hacc : ∀ off < 8 * len, xm.readable (b + UInt64.ofNat off) = true ∨ xm.writable (b + UInt64.ofNat off) = true)
    (hstk : ∀ off < 8 * sLen, xm.readable (sBase + UInt64.ofNat off) = false ∧ xm.writable (sBase + UInt64.ofNat off) = false) :
    DisjointRanges b len sBase sLen := by
  exact Classical.byContradiction fun hc => by
    unfold DisjointRanges at hc
    have hlt1 : sBase.toNat < b.toNat + 8 * len := by omega
    have hlt2 : b.toNat < sBase.toNat + 8 * sLen := by omega
    by_cases hle : b.toNat ≤ sBase.toNat
    · have ha := hacc (sBase.toNat - b.toNat) (by omega)
      have hs := hstk 0 (by omega)
      have heq : b + UInt64.ofNat (sBase.toNat - b.toNat) = sBase + UInt64.ofNat 0 := by
        apply UInt64.toNat_inj.mp; rw [addr_toNat (by omega), addr_toNat (by omega)]; omega
      rw [heq] at ha; rcases ha with h | h
      · rw [hs.1] at h; cases h
      · rw [hs.2] at h; cases h
    · have ha := hacc 0 (by omega)
      have hs := hstk (b.toNat - sBase.toNat) (by omega)
      have heq : b + UInt64.ofNat 0 = sBase + UInt64.ofNat (b.toNat - sBase.toNat) := by
        apply UInt64.toNat_inj.mp; rw [addr_toNat (by omega), addr_toNat (by omega)]; omega
      rw [heq] at ha; rcases ha with h | h
      · rw [hs.1] at h; cases h
      · rw [hs.2] at h; cases h

private theorem disjointRangesPL_of_inStack {xm : Memory} {b sBase : Word} {len sLen : Nat} {P : Nat → Prop}
    (hsLen : 0 < sLen)
    (hnoB : b.toNat + 8 * len < 2 ^ 64) (hnoS : sBase.toNat + 8 * sLen ≤ 2 ^ 64)
    (hacc : ∀ i < len, P i → ∀ off < 8, xm.readable (b + UInt64.ofNat (8 * i + off)) = true ∨
      xm.writable (b + UInt64.ofNat (8 * i + off)) = true)
    (hstk : ∀ off < 8 * sLen, xm.readable (sBase + UInt64.ofNat off) = false ∧ xm.writable (sBase + UInt64.ofNat off) = false) :
    DisjointRangesPL b len P sBase sLen := by
  intro i hi hpi
  have hbi : (b + UInt64.ofNat (8 * i)).toNat = b.toNat + 8 * i := addr_toNat (by omega)
  exact Classical.byContradiction fun hc => by
    have hlt1 : sBase.toNat < (b + UInt64.ofNat (8 * i)).toNat + 8 := by omega
    have hlt2 : (b + UInt64.ofNat (8 * i)).toNat < sBase.toNat + 8 * sLen := by omega
    by_cases hle : b.toNat + 8 * i ≤ sBase.toNat
    · have ha := hacc i hi hpi (sBase.toNat - (b.toNat + 8 * i)) (by omega)
      have hs := hstk 0 (by omega)
      have heq : b + UInt64.ofNat (8 * i + (sBase.toNat - (b.toNat + 8 * i))) = sBase + UInt64.ofNat 0 := by
        apply UInt64.toNat_inj.mp; rw [addr_toNat (by omega), addr_toNat (by omega)]; omega
      rw [heq] at ha; rcases ha with h | h
      · rw [hs.1] at h; cases h
      · rw [hs.2] at h; cases h
    · have ha := hacc i hi hpi 0 (by omega)
      have hs := hstk (b.toNat + 8 * i - sBase.toNat) (by omega)
      have heq : b + UInt64.ofNat (8 * i + 0) = sBase + UInt64.ofNat (b.toNat + 8 * i - sBase.toNat) := by
        apply UInt64.toNat_inj.mp; rw [addr_toNat (by omega), addr_toNat (by omega)]; omega
      rw [heq] at ha; rcases ha with h | h
      · rw [hs.1] at h; cases h
      · rw [hs.2] at h; cases h


/-- Lift a `MemArray` from `s.mem` to `core0Mem = mMem.write64 (aSp - 8) w`. -/
private theorem memArray_lift_core0 {xm mMem core0Mem : Memory} {aSp w base : Word} {arr : Array UInt64}
    (hmem0 : core0Mem = mMem.write64 (aSp - 8) w)
    (hin : Inside xm mMem) (hstk : ∀ off < 8, xm.readable (aSp - 8 + UInt64.ofNat off) = false ∧ xm.writable (aSp - 8 + UInt64.ofNat off) = false)
    (hm : MemArray xm base arr) :
    MemArray core0Mem base arr := by
  subst hmem0
  refine ⟨hm.aligned, hm.noWrap, fun off hoff => by rw [Memory.write64_readable]; exact hin.readable _ (hm.readable off hoff),
    fun j hj => ?_⟩
  rw [← hm.matchesLimbs j hj]
  apply read64_congr_bytes; intro off hoff
  have hrd : xm.readable (base + UInt64.ofNat (8 * j) + UInt64.ofNat off) = true := by
    rw [addr_add_mul base (8 * j) off (by have := hm.noWrap; omega)]; exact hm.readable (8 * j + off) (by omega)
  rw [Memory.write64_bytes_outside _ _ _ _ (fun off2 hoff2 heq => by
    rw [heq] at hrd; rw [(hstk off2 hoff2).1] at hrd; cases hrd)]
  exact hin.bytes _ (.inl hrd)

private theorem memArrayP_lift_core0 {xm mMem core0Mem : Memory} {aSp w base : Word} {arr : Array UInt64} {Pr : Nat → Prop}
    (hmem0 : core0Mem = mMem.write64 (aSp - 8) w)
    (hin : Inside xm mMem) (hstk : ∀ off < 8, xm.readable (aSp - 8 + UInt64.ofNat off) = false ∧ xm.writable (aSp - 8 + UInt64.ofNat off) = false)
    (hm : MemArrayS xm base arr Pr) :
    MemArrayS core0Mem base arr Pr := by
  subst hmem0
  refine ⟨hm.aligned, hm.noWrap, fun i hi hpr off hoff => by rw [Memory.write64_readable]; exact hin.readable _ (hm.readable i hi hpr off hoff),
    fun i hi hpr => ?_⟩
  rw [← hm.matchesLimbs i hi hpr]
  apply read64_congr_bytes; intro off hoff
  have hrd : xm.readable (base + UInt64.ofNat (8 * i) + UInt64.ofNat off) = true := by
    rw [addr_add_mul base (8 * i) off (by have := hm.noWrap; omega)]; exact hm.readable i hi hpr off hoff
  rw [Memory.write64_bytes_outside _ _ _ _ (fun off2 hoff2 heq => by
    rw [heq] at hrd; rw [(hstk off2 hoff2).1] at hrd; cases hrd)]
  exact hin.bytes _ (.inl hrd)

private theorem memWritable_lift_core0 {xm mMem core0Mem : Memory} {aSp w base : Word} {len : Nat}
    (hmem0 : core0Mem = mMem.write64 (aSp - 8) w)
    (hin : Inside xm mMem) (hw : MemWritable xm base len) :
    MemWritable core0Mem base len := fun off hoff => by
  rw [hmem0, Memory.write64_writable]; exact hin.writable _ (hw off hoff)

private theorem memWritableP_lift_core0 {xm mMem core0Mem : Memory} {aSp w base : Word} {len : Nat} {Pw : Nat → Prop}
    (hmem0 : core0Mem = mMem.write64 (aSp - 8) w)
    (hin : Inside xm mMem) (hw : MemWritableP xm base len Pw) :
    MemWritableP core0Mem base len Pw := fun i hi hp off hoff => by
  rw [hmem0, Memory.write64_writable]; exact hin.writable _ (hw i hi hp off hoff)

private theorem inside_of_inRange_eq {xm xm' m0 mF : Memory} {base : Word} {len : Nat} {aSp : Word}
    (hno : base.toNat + 8 * len < 2 ^ 64)
    (hin0 : Inside xm m0)
    (hpermsX : xm'.readable = xm.readable ∧ xm'.writable = xm.writable)
    (hrF : mF.readable = m0.readable) (hwF : mF.writable = m0.writable)
    (hreadEq : ∀ i < len, mF.read64 (base + UInt64.ofNat (8 * i)) = xm'.read64 (base + UInt64.ofNat (8 * i)))
    (hxmOut : ∀ x, ¬ inRange base (8 * len) x → xm'.bytes x = xm.bytes x)
    (hmFOut : ∀ x, ¬ inRange base (8 * len) x → ¬ (aSp.toNat - 56 ≤ x.toNat ∧ x.toNat < aSp.toNat) → mF.bytes x = m0.bytes x)
    (hstk56 : ∀ x, aSp.toNat - 56 ≤ x.toNat → x.toNat < aSp.toNat → xm.readable x = false ∧ xm.writable x = false) :
    Inside xm' mF := by
  refine ⟨fun x hx => by rw [hrF]; rw [hpermsX.1] at hx; exact hin0.readable x hx,
    fun x hx => by rw [hwF]; rw [hpermsX.2] at hx; exact hin0.writable x hx,
    fun x hx => ?_⟩
  rw [hpermsX.1, hpermsX.2] at hx
  by_cases hin : inRange base (8 * len) x
  · obtain ⟨off, hoff, rfl⟩ := hin
    have hsplit : base + UInt64.ofNat off = base + UInt64.ofNat (8 * (off / 8)) + UInt64.ofNat (off % 8) := by
      rw [addr_add_mul base (8 * (off / 8)) (off % 8) (by omega)]; congr 1; congr 1; omega
    rw [hsplit]
    exact bytes_eq_of_read64_eq (hreadEq (off / 8) (by omega)) (by omega)
  · have hnot56 : ¬ (aSp.toNat - 56 ≤ x.toNat ∧ x.toNat < aSp.toNat) := fun ⟨h1, h2⟩ => by
      have hst := hstk56 x h1 h2; rcases hx with h | h <;> simp [hst] at h
    rw [hmFOut x hin hnot56, hxmOut x hin]
    exact hin0.bytes x hx

private theorem inside_of_inRangeP_eq {xm xm' m0 mF : Memory} {base : Word} {len : Nat} {P : Nat → Prop} {aSp : Word}
    (hno : base.toNat + 8 * len < 2 ^ 64)
    (hin0 : Inside xm m0)
    (hpermsX : xm'.readable = xm.readable ∧ xm'.writable = xm.writable)
    (hrF : mF.readable = m0.readable) (hwF : mF.writable = m0.writable)
    (hreadEq : ∀ i < len, P i → mF.read64 (base + UInt64.ofNat (8 * i)) = xm'.read64 (base + UInt64.ofNat (8 * i)))
    (hxmOut : ∀ x, ¬ inRangeP base len P x → xm'.bytes x = xm.bytes x)
    (hmFOut : ∀ x, ¬ inRangeP base len P x → ¬ (aSp.toNat - 56 ≤ x.toNat ∧ x.toNat < aSp.toNat) → mF.bytes x = m0.bytes x)
    (hstk56 : ∀ x, aSp.toNat - 56 ≤ x.toNat → x.toNat < aSp.toNat → xm.readable x = false ∧ xm.writable x = false) :
    Inside xm' mF := by
  refine ⟨fun x hx => by rw [hrF]; rw [hpermsX.1] at hx; exact hin0.readable x hx,
    fun x hx => by rw [hwF]; rw [hpermsX.2] at hx; exact hin0.writable x hx,
    fun x hx => ?_⟩
  rw [hpermsX.1, hpermsX.2] at hx
  by_cases hin : inRangeP base len P x
  · obtain ⟨i, hi, hpi, off, hoff, rfl⟩ := hin
    rw [← addr_add_mul base (8 * i) off (by omega)]
    exact bytes_eq_of_read64_eq (hreadEq i hi hpi) hoff
  · have hnot56 : ¬ (aSp.toNat - 56 ≤ x.toNat ∧ x.toNat < aSp.toNat) := fun ⟨h1, h2⟩ => by
      have hst := hstk56 x h1 h2; rcases hx with h | h <;> simp [hst] at h
    rw [hmFOut x hin hnot56, hxmOut x hin]
    exact hin0.bytes x hx

/-! ## 3. Shared Entry Helpers Derived Directly From `ExternCallEntry` -/

private theorem entry_sp_sub8 {sp : Word} (hlo : 56 ≤ sp.toNat) :
    (sp - 8).toNat = sp.toNat - 8 := by
  have := sp.toNat_lt
  rw [UInt64.toNat_sub_of_le _ _ (by show 8 ≤ sp.toNat; omega)]; rfl

private theorem entry_sp_sub56 {sp : Word} (hlo : 56 ≤ sp.toNat) :
    (sp - 8 - 48).toNat = sp.toNat - 56 := by
  have h8 := entry_sp_sub8 hlo
  rw [UInt64.toNat_sub_of_le _ _ (by show 48 ≤ (sp - 8).toNat; omega), h8]; rfl

private theorem entry_stk8 {blob holes0 frame rest core0 sMem mMem argVals spCaller}
    (entry : ExternCallEntry blob holes0 frame rest core0 sMem mMem argVals spCaller) :
    ∀ off < 8, sMem.readable (spCaller - 8 + UInt64.ofNat off) = false ∧
      sMem.writable (spCaller - 8 + UInt64.ofNat off) = false := fun off hoff => by
  have hR8 := entry_sp_sub8 entry.spLow
  have := entry.spLow
  have := spCaller.toNat_lt
  exact entry.stk56 _ (by rw [addr_toNat (by rw [hR8]; omega), hR8]; omega)
    (by rw [addr_toNat (by rw [hR8]; omega), hR8]; omega)

private theorem entry_stk48 {blob holes0 frame rest core0 sMem mMem argVals spCaller}
    (entry : ExternCallEntry blob holes0 frame rest core0 sMem mMem argVals spCaller) :
    ∀ off < 48, sMem.readable (spCaller - 8 - 48 + UInt64.ofNat off) = false ∧
      sMem.writable (spCaller - 8 - 48 + UInt64.ofNat off) = false := fun off hoff => by
  have hR56 := entry_sp_sub56 entry.spLow
  have := entry.spLow
  have := spCaller.toNat_lt
  exact entry.stk56 _ (by rw [addr_toNat (by rw [hR56]; omega), hR56]; omega)
    (by rw [addr_toNat (by rw [hR56]; omega), hR56]; omega)

private theorem entry_stk56Off {blob holes0 frame rest core0 sMem mMem argVals spCaller}
    (entry : ExternCallEntry blob holes0 frame rest core0 sMem mMem argVals spCaller) :
    ∀ off < 56, sMem.readable (spCaller - 8 - 48 + UInt64.ofNat off) = false ∧
      sMem.writable (spCaller - 8 - 48 + UInt64.ofNat off) = false := fun off hoff => by
  have hR56 := entry_sp_sub56 entry.spLow
  have := entry.spLow
  have := spCaller.toNat_lt
  exact entry.stk56 _ (by rw [addr_toNat (by rw [hR56]; omega), hR56]; omega)
    (by rw [addr_toNat (by rw [hR56]; omega), hR56]; omega)

private theorem entry_mkReadData {blob holes0 frame rest core0 sMem mMem argVals spCaller}
    (entry : ExternCallEntry blob holes0 frame rest core0 sMem mMem argVals spCaller)
    {base : Word} {len : Nat}
    (hr : ∀ off < 8 * len, sMem.readable (base + UInt64.ofNat off) = true) :
    ReadableData holes0 base (8 * len) := fun off hoff hh => by
  have h1 := hr off hoff
  rw [(entry.holesFree _ hh).1] at h1; cases h1

private theorem entry_mkReadDataP {blob holes0 frame rest core0 sMem mMem argVals spCaller}
    (entry : ExternCallEntry blob holes0 frame rest core0 sMem mMem argVals spCaller)
    {base : Word} {len : Nat} {P : Nat → Prop}
    (hr : ∀ i < len, P i → ∀ off < 8, sMem.readable (base + UInt64.ofNat (8 * i + off)) = true) :
    ReadableDataP holes0 base len P := fun i hi hpi off hoff hh => by
  have h1 := hr i hi hpi off hoff
  rw [(entry.holesFree _ hh).1] at h1; cases h1

private theorem entry_mkFramesDisj {blob holes0 frame rest core0 sMem mMem argVals spCaller}
    (entry : ExternCallEntry blob holes0 frame rest core0 sMem mMem argVals spCaller)
    {base : Word} {len : Nat}
    (hw : ∀ off < 8 * len, sMem.writable (base + UInt64.ofNat off) = true) :
    FramesDisjoint (frame :: rest) base (8 * len) := fun frm hfrm i hi j hj heq => by
  have h1 := hw j hj
  rcases List.mem_cons.1 hfrm with rfl | hfrm
  · rw [entry.slot] at heq; rw [← heq, (entry_stk8 entry i hi).2] at h1; cases h1
  · rw [← heq, (entry.retFramesStack frm hfrm i hi).2] at h1; cases h1

private theorem entry_mkFramesDisjP {blob holes0 frame rest core0 sMem mMem argVals spCaller}
    (entry : ExternCallEntry blob holes0 frame rest core0 sMem mMem argVals spCaller)
    {base : Word} {len : Nat} {P : Nat → Prop}
    (hw : ∀ i < len, P i → ∀ off < 8, sMem.writable (base + UInt64.ofNat (8 * i + off)) = true) :
    FramesDisjointP (frame :: rest) base len P := fun frm hfrm i hi j hj hpj off hoff heq => by
  have h1 := hw j hj hpj off hoff
  rcases List.mem_cons.1 hfrm with rfl | hfrm
  · rw [entry.slot] at heq; rw [← heq, (entry_stk8 entry i hi).2] at h1; cases h1
  · rw [← heq, (entry.retFramesStack frm hfrm i hi).2] at h1; cases h1

private theorem entry_core0BytesOut {blob holes0 frame rest core0 sMem mMem argVals spCaller}
    (entry : ExternCallEntry blob holes0 frame rest core0 sMem mMem argVals spCaller)
    (x : Word) (hx : ¬ (spCaller.toNat - 56 ≤ x.toNat ∧ x.toNat < spCaller.toNat)) :
    core0.memory.bytes x = mMem.bytes x := by
  have hR8 := entry_sp_sub8 entry.spLow
  have := entry.spLow
  have := spCaller.toNat_lt
  rw [entry.memWrite]
  apply Memory.write64_bytes_outside; intro off hoff heq
  apply hx; rw [heq, addr_toNat (by rw [hR8]; omega), hR8]; omega

private theorem entry_notInRange {sMem : Memory} {base : Word} {len : Nat} {x : Word}
    (hw : ∀ off < 8 * len, sMem.writable (base + UInt64.ofNat off) = true)
    (hwf : sMem.writable x = false) : ¬ inRange base (8 * len) x := fun ⟨off, hoff, heq⟩ => by
  rw [heq, hw off hoff] at hwf; cases hwf

private theorem entry_notInRangeP {sMem : Memory} {base : Word} {len : Nat} {P : Nat → Prop} {x : Word}
    (hw : ∀ i < len, P i → ∀ off < 8, sMem.writable (base + UInt64.ofNat (8 * i + off)) = true)
    (hwf : sMem.writable x = false) : ¬ inRangeP base len P x := fun ⟨i, hi, hp, off, hoff, heq⟩ => by
  rw [heq, hw i hi hp off hoff] at hwf; cases hwf

private theorem entry_notInStk48 {blob holes0 frame rest core0 sMem mMem argVals spCaller}
    (entry : ExternCallEntry blob holes0 frame rest core0 sMem mMem argVals spCaller)
    {x : Word} (hx : ¬ (spCaller.toNat - 56 ≤ x.toNat ∧ x.toNat < spCaller.toNat)) :
    ¬ inRange (core0.readReg .rsp - 48) 48 x := fun ⟨off, hoff, heq⟩ => by
  have hR56 := entry_sp_sub56 entry.spLow
  have := entry.spLow
  have := spCaller.toNat_lt
  rw [entry.rsp] at heq; apply hx; rw [heq, addr_toNat (by rw [hR56]; omega), hR56]; omega

private theorem mkPar5 {blob holes0 frame rest core0 sMem mMem argVals spCaller}
    (entry : ExternCallEntry blob holes0 frame rest core0 sMem mMem argVals spCaller)
    (hpar : blob.usesParPtr = true) (v0 v1 v2 v3 v4 : Word)
    (h0 : argVals[7]? = some v0) (h1 : argVals[8]? = some v1)
    (h2 : argVals[9]? = some v2) (h3 : argVals[10]? = some v3) (h4 : argVals[11]? = some v4) :
    spCaller.toNat + 8 * 5 < 2 ^ 64 ∧
    (∀ off < 8 * 5, sMem.readable (spCaller + UInt64.ofNat off) = false ∧
      sMem.writable (spCaller + UInt64.ofNat off) = false) ∧
    MemArray core0.memory spCaller #[v0, v1, v2, v3, UInt64.ofNat v4.toNat] ∧
    ReadableData holes0 spCaller (8 * 5) := by
  obtain ⟨_, hv0, hr0, hd0, hs0⟩ := entry.parPtrWord hpar 0 v0 h0
  obtain ⟨_, hv1, hr1, hd1, hs1⟩ := entry.parPtrWord hpar 1 v1 h1
  obtain ⟨_, hv2, hr2, hd2, hs2⟩ := entry.parPtrWord hpar 2 v2 h2
  obtain ⟨_, hv3, hr3, hd3, hs3⟩ := entry.parPtrWord hpar 3 v3 h3
  obtain ⟨hno, hv4, hr4, hd4, hs4⟩ := entry.parPtrWord hpar 4 v4 h4
  have hsplit : ∀ off < 8 * 5,
      spCaller + UInt64.ofNat off = spCaller + UInt64.ofNat (8 * (off / 8) + off % 8) := fun off hoff => by
    congr 1; congr 1; omega
  have hsplit2 : ∀ off < 8 * 5,
      spCaller + UInt64.ofNat off = spCaller + UInt64.ofNat (8 * (off / 8)) + UInt64.ofNat (off % 8) := fun off hoff => by
    rw [addr_add_mul spCaller (8 * (off / 8)) (off % 8) (by omega)]; congr 1; congr 1; omega
  refine ⟨hno, fun off hoff => ?_, ⟨by have := entry.spMod16; omega, by simp; exact hno, fun off hoff => ?_, fun j hj => ?_⟩, fun off hoff hh => ?_⟩
  · rw [hsplit off hoff]
    have h5 : off / 8 = 0 ∨ off / 8 = 1 ∨ off / 8 = 2 ∨ off / 8 = 3 ∨ off / 8 = 4 := by omega
    rcases h5 with hq | hq | hq | hq | hq <;> rw [hq]
    · exact hs0 (off % 8) (by omega)
    · exact hs1 (off % 8) (by omega)
    · exact hs2 (off % 8) (by omega)
    · exact hs3 (off % 8) (by omega)
    · exact hs4 (off % 8) (by omega)
  · simp at hoff; rw [hsplit off hoff]
    have h5 : off / 8 = 0 ∨ off / 8 = 1 ∨ off / 8 = 2 ∨ off / 8 = 3 ∨ off / 8 = 4 := by omega
    rcases h5 with hq | hq | hq | hq | hq <;> rw [hq]
    · exact hr0 (off % 8) (by omega)
    · exact hr1 (off % 8) (by omega)
    · exact hr2 (off % 8) (by omega)
    · exact hr3 (off % 8) (by omega)
    · exact hr4 (off % 8) (by omega)
  · have h5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by simp at hj; omega
    rcases h5 with rfl | rfl | rfl | rfl | rfl
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
    · simpa [UInt64.ofNat_toNat] using hv4
  · rw [hsplit2 off hoff] at hh
    have h5 : off / 8 = 0 ∨ off / 8 = 1 ∨ off / 8 = 2 ∨ off / 8 = 3 ∨ off / 8 = 4 := by omega
    rcases h5 with hq | hq | hq | hq | hq <;> rw [hq] at hh
    · exact hd0 (off % 8) (by omega) hh
    · exact hd1 (off % 8) (by omega) hh
    · exact hd2 (off % 8) (by omega) hh
    · exact hd3 (off % 8) (by omega) hh
    · exact hd4 (off % 8) (by omega) hh

private theorem mkPar6 {blob holes0 frame rest core0 sMem mMem argVals spCaller}
    (entry : ExternCallEntry blob holes0 frame rest core0 sMem mMem argVals spCaller)
    (hpar : blob.usesParPtr = true) (v0 v1 v2 v3 v4 v5 : Word)
    (h0 : argVals[7]? = some v0) (h1 : argVals[8]? = some v1)
    (h2 : argVals[9]? = some v2) (h3 : argVals[10]? = some v3)
    (h4 : argVals[11]? = some v4) (h5 : argVals[12]? = some v5) :
    spCaller.toNat + 8 * 6 < 2 ^ 64 ∧
    (∀ off < 8 * 6, sMem.readable (spCaller + UInt64.ofNat off) = false ∧
      sMem.writable (spCaller + UInt64.ofNat off) = false) ∧
    MemArray core0.memory spCaller #[v0, v1, v2, v3, UInt64.ofNat v4.toNat, UInt64.ofNat v5.toNat] ∧
    ReadableData holes0 spCaller (8 * 6) := by
  obtain ⟨_, hv0, hr0, hd0, hs0⟩ := entry.parPtrWord hpar 0 v0 h0
  obtain ⟨_, hv1, hr1, hd1, hs1⟩ := entry.parPtrWord hpar 1 v1 h1
  obtain ⟨_, hv2, hr2, hd2, hs2⟩ := entry.parPtrWord hpar 2 v2 h2
  obtain ⟨_, hv3, hr3, hd3, hs3⟩ := entry.parPtrWord hpar 3 v3 h3
  obtain ⟨_, hv4, hr4, hd4, hs4⟩ := entry.parPtrWord hpar 4 v4 h4
  obtain ⟨hno, hv5, hr5, hd5, hs5⟩ := entry.parPtrWord hpar 5 v5 h5
  have hsplit : ∀ off < 8 * 6,
      spCaller + UInt64.ofNat off = spCaller + UInt64.ofNat (8 * (off / 8) + off % 8) := fun off hoff => by
    congr 1; congr 1; omega
  have hsplit2 : ∀ off < 8 * 6,
      spCaller + UInt64.ofNat off = spCaller + UInt64.ofNat (8 * (off / 8)) + UInt64.ofNat (off % 8) := fun off hoff => by
    rw [addr_add_mul spCaller (8 * (off / 8)) (off % 8) (by omega)]; congr 1; congr 1; omega
  refine ⟨hno, fun off hoff => ?_, ⟨by have := entry.spMod16; omega, by simp; exact hno, fun off hoff => ?_, fun j hj => ?_⟩, fun off hoff hh => ?_⟩
  · rw [hsplit off hoff]
    have h6 : off / 8 = 0 ∨ off / 8 = 1 ∨ off / 8 = 2 ∨ off / 8 = 3 ∨ off / 8 = 4 ∨ off / 8 = 5 := by omega
    rcases h6 with hq | hq | hq | hq | hq | hq <;> rw [hq]
    · exact hs0 (off % 8) (by omega)
    · exact hs1 (off % 8) (by omega)
    · exact hs2 (off % 8) (by omega)
    · exact hs3 (off % 8) (by omega)
    · exact hs4 (off % 8) (by omega)
    · exact hs5 (off % 8) (by omega)
  · simp at hoff; rw [hsplit off hoff]
    have h6 : off / 8 = 0 ∨ off / 8 = 1 ∨ off / 8 = 2 ∨ off / 8 = 3 ∨ off / 8 = 4 ∨ off / 8 = 5 := by omega
    rcases h6 with hq | hq | hq | hq | hq | hq <;> rw [hq]
    · exact hr0 (off % 8) (by omega)
    · exact hr1 (off % 8) (by omega)
    · exact hr2 (off % 8) (by omega)
    · exact hr3 (off % 8) (by omega)
    · exact hr4 (off % 8) (by omega)
    · exact hr5 (off % 8) (by omega)
  · have h6 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by simp at hj; omega
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
    · simpa [UInt64.ofNat_toNat] using hv4
    · simpa [UInt64.ofNat_toNat] using hv5
  · rw [hsplit2 off hoff] at hh
    have h6 : off / 8 = 0 ∨ off / 8 = 1 ∨ off / 8 = 2 ∨ off / 8 = 3 ∨ off / 8 = 4 ∨ off / 8 = 5 := by omega
    rcases h6 with hq | hq | hq | hq | hq | hq <;> rw [hq] at hh
    · exact hd0 (off % 8) (by omega) hh
    · exact hd1 (off % 8) (by omega) hh
    · exact hd2 (off % 8) (by omega) hh
    · exact hd3 (off % 8) (by omega) hh
    · exact hd4 (off % 8) (by omega) hh
    · exact hd5 (off % 8) (by omega) hh

/-! ## 4. All 16 `SafeStepsExternContract` Proofs -/

theorem contract_add_n :
    SafeStepsExternContract blobAddN (ExternSpec.opAddN blobAddN.abi rfl rfl) := by
  refine ⟨blobAddN_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opAddN blobAddN.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨dstPtr, _ | ⟨aPtr, _ | ⟨bPtr, _ | ⟨nW, _ | _⟩⟩⟩⟩ <;> try (simp [ExternSpec.opAddN, ExternSpec.execAddN] at hexecK; done)
  change ExternSpec.execAddN sMem [dstPtr, aPtr, bPtr, nW] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execAddN at hexecK
  have ⟨hnPos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hals, hexecK⟩ := guard_some_elim hexecK
  have ⟨hnos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hdisjs, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, ExternSpec.disjointWords, beq_iff_eq] at hnPos hals hnos hdisjs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨⟨c, mem1⟩, hloop, rfl, rfl⟩ := hexecK
  let n := nW.toNat
  have hloop' : ExternSpec.loopAddN (dstPtr + UInt64.ofNat (8 * 0)) (aPtr + UInt64.ofNat (8 * 0)) (bPtr + UInt64.ofNat (8 * 0)) 0 n sMem = some (c, mem1) := by simpa using hloop
  obtain ⟨hrA, hrB, hwD, hcLe, hnatX, hbytesX⟩ :=
    loopAddN_spec dstPtr aPtr bPtr hals.1.1 hals.1.2 hals.2 n hnos.1.1 hnos.1.2 hnos.2 hdisjs.1 hdisjs.2 n 0 0 c sMem mem1 (by omega) (by decide) hloop'
  let aArr : Array UInt64 := Array.ofFn fun i : Fin n => sMem.read64 (aPtr + UInt64.ofNat (8 * i.val))
  let bArr : Array UInt64 := Array.ofFn fun i : Fin n => sMem.read64 (bPtr + UInt64.ofNat (8 * i.val))
  let dstInit : Array UInt64 := Array.ofFn fun i : Fin n => core0.memory.read64 (dstPtr + UInt64.ofNat (8 * i.val))
  let dstOut : Array UInt64 := Array.ofFn fun i : Fin n => mem1.read64 (dstPtr + UInt64.ofNat (8 * i.val))
  have hmA : MemArray sMem aPtr aArr := ⟨hals.1.2, by simp only [aArr, Array.size_ofFn]; exact hnos.1.2, fun off hoff => by
    have := hrA (off / 8) (Nat.zero_le _) (by simp [aArr] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [aArr]⟩
  have hmB : MemArray sMem bPtr bArr := ⟨hals.2, by simp only [bArr, Array.size_ofFn]; exact hnos.2, fun off hoff => by
    have := hrB (off / 8) (Nat.zero_le _) (by simp [bArr] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [bArr]⟩
  have hwD' : MemWritable sMem dstPtr n := fun off hoff => by
    have := hwD (off / 8) (Nat.zero_le _) (by omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this
  have hmD0 : MemArrayP core0.memory dstPtr dstInit (fun _ => False) :=
    ⟨hals.1.1, by simp only [dstInit, Array.size_ofFn]; exact hnos.1.1, fun _ _ h => False.elim h, fun j hj _ => by simp [dstInit]⟩
  have hdisjRsp : DisjointRanges dstPtr aArr.size (core0.readReg .rsp) 1 := by
    rw [entry.rsp]; exact disjointRanges_of_inStack (by simp [aArr]; omega) (by decide) (by simp [aArr]; exact hnos.1.1)
      (by rw [hR8]; have := spCaller.toNat_lt; omega) (fun off hoff => Or.inr (hwD' off (by simp [aArr] at hoff; exact hoff))) hstk8
  obtain ⟨steps, holesF, coreF, dst', _, hstepsK, hrspF, hcsF, hsz', hraxLe, hnatK, hmD', hrF, hwF, hsubF, houtF⟩ :=
    ixmpKernel_add_n_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
      dstPtr aPtr bPtr dstInit aArr bArr (by simp [dstInit, aArr]) (by simp [bArr, aArr])
      (by simp [aArr]; exact hdisjs.1) (by simp [aArr]; exact hdisjs.2)
      hmD0 (memWritable_lift_core0 entry.memWrite entry.inside (by simp [aArr]; exact hwD'))
      (memArray_lift_core0 entry.memWrite entry.inside hstk8 hmA) (memArray_lift_core0 entry.memWrite entry.inside hstk8 hmB)
      (mkReadData hmA.readable) (mkReadData hmB.readable)
      (mkFramesDisj (by simp [aArr]; exact hwD')) hdisjRsp
      ((entry.regArg 0 .rdi dstPtr rfl rfl).1 rfl (by decide))
      ((entry.regArg 1 .rsi aPtr rfl rfl).1 rfl (by decide))
      ((entry.regArg 2 .rdx bPtr rfl rfl).1 rfl (by decide))
      (by simp [aArr, n, UInt64.ofNat_toNat]; exact (entry.regArg 3 .rcx nW rfl rfl).1 rfl (by decide))
      hrspAl hrspNo (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
  have hnatK' : natOfWindow dst' 0 n + (coreF.readReg .rax).toNat * (2 ^ 64) ^ n =
      natOfWindow dstOut 0 n + c.toNat * (2 ^ 64) ^ n := by
    simp only [aArr, bArr, dstOut, Array.size_ofFn] at hnatK ⊢
    simp only [show (0 : Word).toNat = 0 from rfl, Nat.add_zero] at hnatX; omega
  obtain ⟨hnatEq, hraxEqN⟩ := div_mod_unique (natOfWindow_lt dst' n 0) (natOfWindow_lt dstOut n 0) hnatK'
  have hdstEq : dst' = dstOut := array_eq_of_natOfWindow_eq (by simp [dstOut, aArr] at hsz' ⊢; exact hsz') (by simp [aArr] at hsz'; rw [hsz']; exact hnatEq)
  have hraxEq : coreF.readReg .rax = c := UInt64.toNat_inj.mp hraxEqN
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := ?_
  }⟩
  · refine inside_of_inRange_eq (len := n) hnos.1.1 entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi => by subst hdstEq; rw [hmD'.matchesLimbs i (by simp [dstOut]; exact hi) trivial]; simp [dstOut])
      (fun x hx => hbytesX x (fun k _ hk off hoff heq => hx ⟨8 * k + off, by omega, heq⟩))
      (fun x hx hnot56 => by rw [houtF x (by simp [aArr]; exact hx)]; exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (by simp [aArr]; exact hnotInRange hwD' hwf)]
    exact hcore0BytesOut x hnot56
  · intro i r v hri hvi
    cases i with
    | zero => simp [Lir.Conv.resultRegs] at hri hvi; subst hri hvi; exact hraxEq
    | succ _ => simp at hvi

theorem contract_sub_n :
    SafeStepsExternContract blobSubN (ExternSpec.opSubN blobSubN.abi rfl rfl) := by
  refine ⟨blobSubN_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opSubN blobSubN.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨dstPtr, _ | ⟨aPtr, _ | ⟨bPtr, _ | ⟨nW, _ | _⟩⟩⟩⟩ <;> try (simp [ExternSpec.opSubN, ExternSpec.execSubN] at hexecK; done)
  change ExternSpec.execSubN sMem [dstPtr, aPtr, bPtr, nW] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execSubN at hexecK
  have ⟨hnPos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hals, hexecK⟩ := guard_some_elim hexecK
  have ⟨hnos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hdisjs, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, ExternSpec.disjointWords, beq_iff_eq] at hnPos hals hnos hdisjs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨⟨c, mem1⟩, hloop, rfl, rfl⟩ := hexecK
  let n := nW.toNat
  have hloop' : ExternSpec.loopSubN (dstPtr + UInt64.ofNat (8 * 0)) (aPtr + UInt64.ofNat (8 * 0)) (bPtr + UInt64.ofNat (8 * 0)) 0 n sMem = some (c, mem1) := by simpa using hloop
  obtain ⟨hrA, hrB, hwD, hcLe, hnatX, hbytesX⟩ :=
    loopSubN_spec dstPtr aPtr bPtr hals.1.1 hals.1.2 hals.2 n hnos.1.1 hnos.1.2 hnos.2 hdisjs.1 hdisjs.2 n 0 0 c sMem mem1 (by omega) (by decide) hloop'
  let aArr : Array UInt64 := Array.ofFn fun i : Fin n => sMem.read64 (aPtr + UInt64.ofNat (8 * i.val))
  let bArr : Array UInt64 := Array.ofFn fun i : Fin n => sMem.read64 (bPtr + UInt64.ofNat (8 * i.val))
  let dstInit : Array UInt64 := Array.ofFn fun i : Fin n => core0.memory.read64 (dstPtr + UInt64.ofNat (8 * i.val))
  let dstOut : Array UInt64 := Array.ofFn fun i : Fin n => mem1.read64 (dstPtr + UInt64.ofNat (8 * i.val))
  have hmA : MemArray sMem aPtr aArr := ⟨hals.1.2, by simp only [aArr, Array.size_ofFn]; exact hnos.1.2, fun off hoff => by
    have := hrA (off / 8) (Nat.zero_le _) (by simp [aArr] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [aArr]⟩
  have hmB : MemArray sMem bPtr bArr := ⟨hals.2, by simp only [bArr, Array.size_ofFn]; exact hnos.2, fun off hoff => by
    have := hrB (off / 8) (Nat.zero_le _) (by simp [bArr] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [bArr]⟩
  have hwD' : MemWritable sMem dstPtr n := fun off hoff => by
    have := hwD (off / 8) (Nat.zero_le _) (by omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this
  have hmD0 : MemArrayP core0.memory dstPtr dstInit (fun _ => False) :=
    ⟨hals.1.1, by simp only [dstInit, Array.size_ofFn]; exact hnos.1.1, fun _ _ h => False.elim h, fun j hj _ => by simp [dstInit]⟩
  have hdisjRsp : DisjointRanges dstPtr aArr.size (core0.readReg .rsp) 1 := by
    rw [entry.rsp]; exact disjointRanges_of_inStack (by simp [aArr]; omega) (by decide) (by simp [aArr]; exact hnos.1.1)
      (by rw [hR8]; have := spCaller.toNat_lt; omega) (fun off hoff => Or.inr (hwD' off (by simp [aArr] at hoff; exact hoff))) hstk8
  obtain ⟨steps, holesF, coreF, dst', _, hstepsK, hrspF, hcsF, hsz', hraxLe, hnatK, hmD', hrF, hwF, hsubF, houtF⟩ :=
    ixmpKernel_sub_n_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
      dstPtr aPtr bPtr dstInit aArr bArr (by simp [dstInit, aArr]) (by simp [bArr, aArr])
      (by simp [aArr]; exact hdisjs.1) (by simp [aArr]; exact hdisjs.2)
      hmD0 (memWritable_lift_core0 entry.memWrite entry.inside (by simp [aArr]; exact hwD'))
      (memArray_lift_core0 entry.memWrite entry.inside hstk8 hmA) (memArray_lift_core0 entry.memWrite entry.inside hstk8 hmB)
      (mkReadData hmA.readable) (mkReadData hmB.readable)
      (mkFramesDisj (by simp [aArr]; exact hwD')) hdisjRsp
      ((entry.regArg 0 .rdi dstPtr rfl rfl).1 rfl (by decide))
      ((entry.regArg 1 .rsi aPtr rfl rfl).1 rfl (by decide))
      ((entry.regArg 2 .rdx bPtr rfl rfl).1 rfl (by decide))
      (by simp [aArr, n, UInt64.ofNat_toNat]; exact (entry.regArg 3 .rcx nW rfl rfl).1 rfl (by decide))
      hrspAl hrspNo (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
  have hnatK' : natOfWindow dst' 0 n + c.toNat * (2 ^ 64) ^ n =
      natOfWindow dstOut 0 n + (coreF.readReg .rax).toNat * (2 ^ 64) ^ n := by
    simp only [aArr, bArr, dstOut, Array.size_ofFn] at hnatK ⊢
    simp only [show (0 : Word).toNat = 0 from rfl, Nat.add_zero] at hnatX; omega
  obtain ⟨hnatEq, hraxEqN⟩ := div_mod_unique (natOfWindow_lt dst' n 0) (natOfWindow_lt dstOut n 0) hnatK'
  have hdstEq : dst' = dstOut := array_eq_of_natOfWindow_eq (by simp [dstOut, aArr] at hsz' ⊢; exact hsz') (by simp [aArr] at hsz'; rw [hsz']; exact hnatEq)
  have hraxEq : coreF.readReg .rax = c := UInt64.toNat_inj.mp hraxEqN.symm
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := ?_
  }⟩
  · refine inside_of_inRange_eq (len := n) hnos.1.1 entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi => by subst hdstEq; rw [hmD'.matchesLimbs i (by simp [dstOut]; exact hi) trivial]; simp [dstOut])
      (fun x hx => hbytesX x (fun k _ hk off hoff heq => hx ⟨8 * k + off, by omega, heq⟩))
      (fun x hx hnot56 => by rw [houtF x (by simp [aArr]; exact hx)]; exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (by simp [aArr]; exact hnotInRange hwD' hwf)]
    exact hcore0BytesOut x hnot56
  · intro i r v hri hvi
    cases i with
    | zero => simp [Lir.Conv.resultRegs] at hri hvi; subst hri hvi; exact hraxEq
    | succ _ => simp at hvi

theorem contract_addmul1_adx :
    SafeStepsExternContract blobAddMul1Adx (ExternSpec.opAddMul1 blobAddMul1Adx.abi rfl rfl) := by
  refine ⟨blobAddMul1Adx_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opAddMul1 blobAddMul1Adx.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨dstPtr, _ | ⟨aPtr, _ | ⟨nW, _ | ⟨mW, _ | _⟩⟩⟩⟩ <;> try (simp [ExternSpec.opAddMul1, ExternSpec.execAddMul1] at hexecK; done)
  change ExternSpec.execAddMul1 sMem [dstPtr, aPtr, nW, mW] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execAddMul1 at hexecK
  have ⟨hnPos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hals, hexecK⟩ := guard_some_elim hexecK
  have ⟨hnos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hdisj, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, ExternSpec.disjointWords, beq_iff_eq] at hnPos hals hnos hdisj
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨⟨c, mem1⟩, hloop, rfl, rfl⟩ := hexecK
  let n := nW.toNat
  have hloop' : ExternSpec.loopAddMul1 (dstPtr + UInt64.ofNat (8 * 0)) (aPtr + UInt64.ofNat (8 * 0)) mW 0 n sMem = some (c, mem1) := by simpa using hloop
  obtain ⟨hrD, hrA, hwD, hnatX, hbytesX⟩ :=
    loopAddMul1_spec dstPtr aPtr mW hals.1 hals.2 n hnos.1 hnos.2 hdisj n 0 0 c sMem mem1 (by omega) hloop'
  let dstArr : Array UInt64 := Array.ofFn fun i : Fin n => sMem.read64 (dstPtr + UInt64.ofNat (8 * i.val))
  let aArr : Array UInt64 := Array.ofFn fun i : Fin n => sMem.read64 (aPtr + UInt64.ofNat (8 * i.val))
  let dstOut : Array UInt64 := Array.ofFn fun i : Fin n => mem1.read64 (dstPtr + UInt64.ofNat (8 * i.val))
  have hmD : MemArray sMem dstPtr dstArr := ⟨hals.1, by simp only [dstArr, Array.size_ofFn]; exact hnos.1, fun off hoff => by
    have := hrD (off / 8) (Nat.zero_le _) (by simp [dstArr] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [dstArr]⟩
  have hmA : MemArray sMem aPtr aArr := ⟨hals.2, by simp only [aArr, Array.size_ofFn]; exact hnos.2, fun off hoff => by
    have := hrA (off / 8) (Nat.zero_le _) (by simp [aArr] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [aArr]⟩
  have hwD' : MemWritable sMem dstPtr n := fun off hoff => by
    have := hwD (off / 8) (Nat.zero_le _) (by omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this
  have hdisjRsp : DisjointRanges dstPtr aArr.size (core0.readReg .rsp) 1 := by
    rw [entry.rsp]; exact disjointRanges_of_inStack (by simp [aArr]; omega) (by decide) (by simp [aArr]; exact hnos.1)
      (by rw [hR8]; have := spCaller.toNat_lt; omega) (fun off hoff => Or.inr (hwD' off (by simp [aArr] at hoff; exact hoff))) hstk8
  obtain ⟨steps, holesF, coreF, dst', _, hstepsK, hrspF, hcsF, hsz', hnatK, hmD', hrF, hwF, hsubF, houtF⟩ :=
    ixmpKernel_addmul1_adx_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
      dstPtr aPtr mW dstArr aArr (by simp [dstArr, aArr]) (by simp [aArr]; exact hdisj)
      (memArray_lift_core0 entry.memWrite entry.inside hstk8 hmD)
      (memWritable_lift_core0 entry.memWrite entry.inside (by simp [aArr]; exact hwD'))
      (memArray_lift_core0 entry.memWrite entry.inside hstk8 hmA)
      (mkReadData hmD.readable) (mkReadData hmA.readable)
      (mkFramesDisj (by simp [aArr]; exact hwD')) hdisjRsp
      ((entry.regArg 0 .rdi dstPtr rfl rfl).1 rfl (by decide))
      ((entry.regArg 1 .rsi aPtr rfl rfl).1 rfl (by decide))
      (by simp [aArr, n, UInt64.ofNat_toNat]; exact (entry.regArg 2 .rdx nW rfl rfl).1 rfl (by decide))
      ((entry.regArg 3 .rcx mW rfl rfl).1 rfl (by decide))
      hrspAl hrspNo (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
  have hnatK' : natOfWindow dst' 0 n + (coreF.readReg .rax).toNat * (2 ^ 64) ^ n =
      natOfWindow dstOut 0 n + c.toNat * (2 ^ 64) ^ n := by
    simp only [aArr, dstArr, dstOut, Array.size_ofFn] at hnatK ⊢
    simp only [show (0 : Word).toNat = 0 from rfl, Nat.add_zero] at hnatX; omega
  obtain ⟨hnatEq, hraxEqN⟩ := div_mod_unique (natOfWindow_lt dst' n 0) (natOfWindow_lt dstOut n 0) hnatK'
  have hdstEq : dst' = dstOut := array_eq_of_natOfWindow_eq (by simp [dstOut, aArr] at hsz' ⊢; exact hsz') (by simp [aArr] at hsz'; rw [hsz']; exact hnatEq)
  have hraxEq : coreF.readReg .rax = c := UInt64.toNat_inj.mp hraxEqN
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := ?_
  }⟩
  · refine inside_of_inRange_eq (len := n) hnos.1 entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi => by subst hdstEq; rw [hmD'.matchesLimbs i (by simp [dstOut]; exact hi)]; simp [dstOut])
      (fun x hx => hbytesX x (fun k _ hk off hoff heq => hx ⟨8 * k + off, by omega, heq⟩))
      (fun x hx hnot56 => by rw [houtF x (by simp [aArr]; exact hx)]; exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (by simp [aArr]; exact hnotInRange hwD' hwf)]
    exact hcore0BytesOut x hnot56
  · intro i r v hri hvi
    cases i with
    | zero => simp [Lir.Conv.resultRegs] at hri hvi; subst hri hvi; exact hraxEq
    | succ _ => simp at hvi

theorem contract_addmul2_adx :
    SafeStepsExternContract blobAddMul2Adx (ExternSpec.opAddMul2 blobAddMul2Adx.abi rfl rfl) := by
  refine ⟨blobAddMul2Adx_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opAddMul2 blobAddMul2Adx.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨dstPtr, _ | ⟨aPtr, _ | ⟨nW, _ | ⟨m0, _ | ⟨m1W, _ | _⟩⟩⟩⟩⟩ <;> try (simp [ExternSpec.opAddMul2, ExternSpec.execAddMul2] at hexecK; done)
  change ExternSpec.execAddMul2 sMem [dstPtr, aPtr, nW, m0, m1W] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execAddMul2 at hexecK
  have ⟨hnPos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hals, hexecK⟩ := guard_some_elim hexecK
  have ⟨hnos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hdisj, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, ExternSpec.disjointWords, beq_iff_eq] at hnPos hals hnos hdisj
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨⟨c1, mem1⟩, hloop, rfl, rfl⟩ := hexecK
  let n := nW.toNat
  have hloop' : ExternSpec.loopAddMul2 (dstPtr + UInt64.ofNat (8 * 0)) (aPtr + UInt64.ofNat (8 * 0)) m0 m1W 0 0 n sMem = some (c1, mem1) := by simpa using hloop
  obtain ⟨hrD, hrA, hwD, hc1Eq, hnatX, hbytesX⟩ :=
    loopAddMul2_spec dstPtr aPtr m0 m1W hals.1 hals.2 n hnos.1 hnos.2 hdisj n 0 0 0 c1 sMem mem1 (by omega) hloop'
  let aArr : Array UInt64 := Array.ofFn fun i : Fin n => sMem.read64 (aPtr + UInt64.ofNat (8 * i.val))
  let dstArr : Array UInt64 := Array.ofFn fun i : Fin (n + 2) =>
    if i.val < n then sMem.read64 (dstPtr + UInt64.ofNat (8 * i.val)) else core0.memory.read64 (dstPtr + UInt64.ofNat (8 * i.val))
  let dstOut : Array UInt64 := Array.ofFn fun i : Fin (n + 2) => mem1.read64 (dstPtr + UInt64.ofNat (8 * i.val))
  have hmA : MemArray sMem aPtr aArr := ⟨hals.2, by simp only [aArr, Array.size_ofFn]; exact hnos.2, fun off hoff => by
    have := hrA (off / 8) (Nat.zero_le _) (by simp [aArr] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [aArr]⟩
  have hwD' : MemWritable sMem dstPtr (n + 2) := fun off hoff => by
    have := hwD (off / 8) (Nat.zero_le _) (by omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this
  have hrD' : ∀ off < 8 * n, sMem.readable (dstPtr + UInt64.ofNat off) = true := fun off hoff => by
    have := hrD (off / 8) (Nat.zero_le _) (by omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this
  have hmD0 : MemArrayP core0.memory dstPtr dstArr (fun i => i < aArr.size) := by
    refine ⟨hals.1, by simp only [dstArr, Array.size_ofFn]; exact hnos.1, fun i hi hlt off hoff => ?_, fun i hi _ => ?_⟩
    · rw [entry.memWrite, Memory.write64_readable]
      exact entry.inside.readable _ (hrD i (Nat.zero_le _) (by simp [aArr] at hlt; exact hlt) off hoff)
    · simp only [dstArr, Array.size_ofFn] at hi
      simp only [dstArr, Array.getElem_ofFn]
      split
      · rename_i hin
        rw [entry.memWrite]
        apply read64_congr_bytes; intro off hoff
        have hrd : sMem.readable (dstPtr + UInt64.ofNat (8 * i) + UInt64.ofNat off) = true := by
          rw [addr_add_mul dstPtr (8 * i) off (by omega)]; exact hrD i (Nat.zero_le _) hin off hoff
        rw [Memory.write64_bytes_outside _ _ _ _ (fun off2 hoff2 heq => by rw [heq, (hstk8 off2 hoff2).1] at hrd; cases hrd)]
        exact entry.inside.bytes _ (.inl hrd)
      · rfl
  have hdisjStkD : DisjointRanges dstPtr (aArr.size + 2) (core0.readReg .rsp - 48) 7 := by
    rw [entry.rsp]; exact disjointRanges_of_inStack (by omega) (by decide) (by simp only [aArr, Array.size_ofFn]; exact hnos.1)
      (by rw [hR56]; have := spCaller.toNat_lt; omega) (fun off hoff => Or.inr (hwD' off (by simp [aArr] at hoff; exact hoff))) hstk56Off
  have hdisjStkA : DisjointRanges (core0.readReg .rsp - 48) 6 aPtr aArr.size := by
    rw [entry.rsp]; exact Or.symm (disjointRanges_of_inStack (by simp [aArr]; omega) (by decide) (by simp [aArr]; exact hnos.2)
      (by rw [hR56]; have := spCaller.toNat_lt; omega) (fun off hoff => Or.inl (hmA.readable off (by simp [aArr] at hoff ⊢; exact hoff))) hstk48)
  obtain ⟨steps, holesF, coreF, dst', _, hstepsK, hrspF, hcsF, hsz', hnatK, hraxK, hmD', hrF, hwF, hsubF, houtF⟩ :=
    ixmpKernel_addmul2_adx_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
      dstPtr aPtr m0 m1W dstArr aArr (by simp [dstArr, aArr]) (by simp [aArr]; exact hdisj)
      hmD0 (memWritable_lift_core0 entry.memWrite entry.inside (by simp [aArr]; exact hwD'))
      (memArray_lift_core0 entry.memWrite entry.inside hstk8 hmA)
      (mkReadData (by simp [aArr]; exact hrD')) (mkReadData hmA.readable)
      (mkFramesDisj (by simp [aArr]; exact hwD')) entry.stkFrames
      ((entry.regArg 0 .rdi dstPtr rfl rfl).1 rfl (by decide))
      ((entry.regArg 1 .rsi aPtr rfl rfl).1 rfl (by decide))
      (by simp [aArr, n, UInt64.ofNat_toNat]; exact (entry.regArg 2 .rdx nW rfl rfl).1 rfl (by decide))
      ((entry.regArg 3 .rcx m0 rfl rfl).1 rfl (by decide))
      ((entry.regArg 4 .r8 m1W rfl rfl).1 rfl (by decide))
      hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStkD hdisjStkA (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
  have hdstInitCongr : natOfWindow dstArr 0 n =
      natOfWindow (Array.ofFn fun k : Fin (n + 2) => sMem.read64 (dstPtr + UInt64.ofNat (8 * k.val))) 0 n := by
    apply IxMP.Spec.natOfWindow_congr; intro i hi
    simp only [Nat.zero_add, limbAt, dstArr, Array.size_ofFn, show i < n + 2 by omega, ↓reduceDIte, Array.getElem_ofFn, show i < n by omega, ↓reduceIte]
  have hnatEq : natOfWindow dst' 0 (n + 2) = natOfWindow dstOut 0 (n + 2) := by
    simp only [aArr, dstOut, Array.size_ofFn] at hnatK ⊢; rw [hnatK, hdstInitCongr]
    simp only [show (0 : Word).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hnatX; omega
  have hdstEq : dst' = dstOut := array_eq_of_natOfWindow_eq (by simp [dstOut, aArr] at hsz' ⊢; exact hsz') (by simp [aArr] at hsz'; rw [hsz']; exact hnatEq)
  have hraxEq : coreF.readReg .rax = c1 := by
    simp only [aArr, Array.size_ofFn] at hraxK; rw [hraxK, hdstEq, ← hc1Eq]
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := ?_
  }⟩
  · refine inside_of_inRange_eq (len := n + 2) hnos.1 entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi => by subst hdstEq; rw [hmD'.matchesLimbs i (by simp [dstOut]; exact hi) trivial]; simp [dstOut])
      (fun x hx => hbytesX x (fun k _ hk off hoff heq => hx ⟨8 * k + off, by omega, heq⟩))
      (fun x hx hnot56 => by
        rw [houtF x (fun hc => Or.elim hc (fun h => hx (by simp [aArr] at h; exact h)) (fun h => hnotInStk48 hnot56 h))]
        exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (fun hc => Or.elim hc (fun h => hnotInRange hwD' hwf (by simp [aArr] at h; exact h)) (fun h => hnotInStk48 hnot56 h))]
    exact hcore0BytesOut x hnot56
  · intro i r v hri hvi
    cases i with
    | zero => simp [Lir.Conv.resultRegs] at hri hvi; subst hri hvi; exact hraxEq
    | succ _ => simp at hvi

theorem contract_pointwise_mul_scalar :
    SafeStepsExternContract blobPointwiseMulScalar (ExternSpec.opPointwiseMul blobPointwiseMulScalar.abi rfl rfl) := by
  refine ⟨blobPointwiseMulScalar_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opPointwiseMul blobPointwiseMulScalar.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨b1Ptr, _ | ⟨b2Ptr, _ | ⟨remW, _ | ⟨q, _ | ⟨qInv, _ | _⟩⟩⟩⟩⟩ <;> try (simp [ExternSpec.opPointwiseMul, ExternSpec.execPointwiseMul] at hexecK; done)
  change ExternSpec.execPointwiseMul sMem [b1Ptr, b2Ptr, remW, q, qInv] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execPointwiseMul at hexecK
  have ⟨hremPos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hals, hexecK⟩ := guard_some_elim hexecK
  have ⟨hnos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hdisj, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, ExternSpec.disjointWords, beq_iff_eq] at hremPos hals hnos hdisj
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨mem1, hloop, rfl, rfl⟩ := hexecK
  let rem := remW.toNat
  let buf1 : Array UInt64 := Array.ofFn fun i : Fin rem => sMem.read64 (b1Ptr + UInt64.ofNat (8 * i.val))
  let buf2 : Array UInt64 := Array.ofFn fun i : Fin rem => sMem.read64 (b2Ptr + UInt64.ofNat (8 * i.val))
  have h1 : 0 + rem ≤ buf1.size := by simp [buf1]
  have h2 : 0 + rem ≤ buf2.size := by simp [buf2]
  have hloop' : ExternSpec.loopPointwiseMul (b1Ptr + UInt64.ofNat (8 * 0)) (b2Ptr + UInt64.ofNat (8 * 0)) q qInv rem sMem = some mem1 := by simpa using hloop
  obtain ⟨hr1, hr2, hw1, hvalOut, hbytesX⟩ :=
    loopPointwiseMul_spec b1Ptr b2Ptr q qInv hals.1 hals.2 rem hnos.1 hnos.2 hdisj rem 0 sMem mem1 buf1 buf2
      (by omega) (by simp [buf1]) (by simp [buf2]) h1 h2 (fun k _ hk => by simp [buf1]) (fun k _ hk => by simp [buf2]) hloop'
  have hm1 : MemArray sMem b1Ptr buf1 := ⟨hals.1, by simp only [buf1, Array.size_ofFn]; exact hnos.1, fun off hoff => by
    have := hr1 (off / 8) (Nat.zero_le _) (by simp [buf1] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [buf1]⟩
  have hm2 : MemArray sMem b2Ptr buf2 := ⟨hals.2, by simp only [buf2, Array.size_ofFn]; exact hnos.2, fun off hoff => by
    have := hr2 (off / 8) (Nat.zero_le _) (by simp [buf2] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [buf2]⟩
  have hw1' : MemWritable sMem b1Ptr rem := fun off hoff => by
    have := hw1 (off / 8) (Nat.zero_le _) (by omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this
  have hdisjRsp : DisjointRanges b1Ptr buf1.size (core0.readReg .rsp) 1 := by
    rw [entry.rsp]; exact disjointRanges_of_inStack (by simp [buf1]; omega) (by decide) (by simp [buf1]; exact hnos.1)
      (by rw [hR8]; have := spCaller.toNat_lt; omega) (fun off hoff => Or.inr (hw1' off (by simp [buf1] at hoff; exact hoff))) hstk8
  have hres : ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      SafeSteps Runtime.rejecting cs steps (holes0)
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧ CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory b1Ptr (NttFast.pointwiseMulQLoop q qInv buf1 buf2 0 rem h1 h2) ∧
      coreF.memory.readable = core0.memory.readable ∧ coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ inRange b1Ptr (8 * buf1.size) addr → coreF.memory.bytes addr = core0.memory.bytes addr) := by
    first
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_pointwise_mul_scalar_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          b1Ptr b2Ptr q qInv buf1 buf2 0 rem h1 h2 (by simp [buf1, buf2]; exact hdisj)
          (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1) (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf1]; exact hw1'))
          (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm2) (mkReadData hm1.readable) (mkReadData hm2.readable)
          (mkFramesDisj (by simp [buf1]; exact hw1')) hdisjRsp
          (by simp [(entry.regArg 0 .rdi b1Ptr rfl rfl).1 rfl (by decide)])
          (by simp [(entry.regArg 1 .rsi b2Ptr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 2 .rdx remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 4 .r8 qInv rfl rfl).1 rfl (by decide))
          hrspAl hrspNo (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_pointwise_mul_avx512_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          b1Ptr b2Ptr q qInv buf1 buf2 0 rem h1 h2 (by simp [buf1, buf2]; exact hdisj)
          (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1) (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf1]; exact hw1'))
          (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm2) (mkReadData hm1.readable) (mkReadData hm2.readable)
          (mkFramesDisj (by simp [buf1]; exact hw1')) hdisjRsp
          (by simp [(entry.regArg 0 .rdi b1Ptr rfl rfl).1 rfl (by decide)])
          (by simp [(entry.regArg 1 .rsi b2Ptr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 2 .rdx remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 4 .r8 qInv rfl rfl).1 rfl (by decide))
          hrspAl hrspNo (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
  obtain ⟨steps, holesF, coreF, hstepsK, hrspF, hcsF, hm1', hrF, hwF, hsubF, houtF⟩ := hres
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := fun _ _ _ _ hv => by simp at hv
  }⟩
  · refine inside_of_inRange_eq (len := rem) hnos.1 entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi => by rw [hm1'.matchesLimbs i (by rw [NttFast.pointwiseMulQLoop_size]; simp [buf1]; exact hi), hvalOut i (Nat.zero_le _) hi])
      (fun x hx => hbytesX x (fun k _ hk off hoff heq => hx ⟨8 * k + off, by omega, heq⟩))
      (fun x hx hnot56 => by rw [houtF x (by simp [buf1]; exact hx)]; exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (by simp [buf1]; exact hnotInRange hw1' hwf)]
    exact hcore0BytesOut x hnot56

theorem contract_pointwise_sqr_scalar :
    SafeStepsExternContract blobPointwiseSqrScalar (ExternSpec.opPointwiseSqr blobPointwiseSqrScalar.abi rfl rfl) := by
  refine ⟨blobPointwiseSqrScalar_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opPointwiseSqr blobPointwiseSqrScalar.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨bPtr, _ | ⟨remW, _ | ⟨q, _ | ⟨qInv, _ | _⟩⟩⟩⟩ <;> try (simp [ExternSpec.opPointwiseSqr, ExternSpec.execPointwiseSqr] at hexecK; done)
  change ExternSpec.execPointwiseSqr sMem [bPtr, remW, q, qInv] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execPointwiseSqr at hexecK
  have ⟨hremPos, hexecK⟩ := guard_some_elim hexecK
  have ⟨halno, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, beq_iff_eq] at hremPos halno
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨mem1, hloop, rfl, rfl⟩ := hexecK
  let rem := remW.toNat
  let buf : Array UInt64 := Array.ofFn fun i : Fin rem => sMem.read64 (bPtr + UInt64.ofNat (8 * i.val))
  have h1 : 0 + rem ≤ buf.size := by simp [buf]
  have hloop' : ExternSpec.loopPointwiseSqr (bPtr + UInt64.ofNat (8 * 0)) q qInv rem sMem = some mem1 := by simpa using hloop
  obtain ⟨hr1, hw1, hvalOut, hbytesX⟩ :=
    loopPointwiseSqr_spec bPtr q qInv halno.1 rem halno.2 rem 0 sMem mem1 buf
      (by omega) (by simp [buf]) h1 (fun k _ hk => by simp [buf]) hloop'
  have hm1 : MemArray sMem bPtr buf := ⟨halno.1, by simp only [buf, Array.size_ofFn]; exact halno.2, fun off hoff => by
    have := hr1 (off / 8) (Nat.zero_le _) (by simp [buf] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [buf]⟩
  have hw1' : MemWritable sMem bPtr rem := fun off hoff => by
    have := hw1 (off / 8) (Nat.zero_le _) (by omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this
  have hdisjRsp : DisjointRanges bPtr buf.size (core0.readReg .rsp) 1 := by
    rw [entry.rsp]; exact disjointRanges_of_inStack (by simp [buf]; omega) (by decide) (by simp [buf]; exact halno.2)
      (by rw [hR8]; have := spCaller.toNat_lt; omega) (fun off hoff => Or.inr (hw1' off (by simp [buf] at hoff; exact hoff))) hstk8
  have hres : ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      SafeSteps Runtime.rejecting cs steps (holes0)
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧ CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory bPtr (NttFast.pointwiseSqrQLoop q qInv buf 0 rem h1) ∧
      coreF.memory.readable = core0.memory.readable ∧ coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ inRange bPtr (8 * buf.size) addr → coreF.memory.bytes addr = core0.memory.bytes addr) := by
    first
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_pointwise_sqr_scalar_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr q qInv buf 0 rem h1 (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1)
          (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf]; exact hw1'))
          (mkReadData hm1.readable) (mkFramesDisj (by simp [buf]; exact hw1')) hdisjRsp
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 1 .rsi remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 2 .rdx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx qInv rfl rfl).1 rfl (by decide))
          hrspAl hrspNo (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_pointwise_sqr_avx512_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr q qInv buf 0 rem h1 (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1)
          (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf]; exact hw1'))
          (mkReadData hm1.readable) (mkFramesDisj (by simp [buf]; exact hw1')) hdisjRsp
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 1 .rsi remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 2 .rdx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx qInv rfl rfl).1 rfl (by decide))
          hrspAl hrspNo (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
  obtain ⟨steps, holesF, coreF, hstepsK, hrspF, hcsF, hm1', hrF, hwF, hsubF, houtF⟩ := hres
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := fun _ _ _ _ hv => by simp at hv
  }⟩
  · refine inside_of_inRange_eq (len := rem) halno.2 entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi => by rw [hm1'.matchesLimbs i (by rw [NttFast.pointwiseSqrQLoop_size]; simp [buf]; exact hi), hvalOut i (Nat.zero_le _) hi])
      (fun x hx => hbytesX x (fun k _ hk off hoff heq => hx ⟨8 * k + off, by omega, heq⟩))
      (fun x hx hnot56 => by rw [houtF x (by simp [buf]; exact hx)]; exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (by simp [buf]; exact hnotInRange hw1' hwf)]
    exact hcore0BytesOut x hnot56

theorem contract_dif_last2_scalar :
    SafeStepsExternContract blobDifLast2Scalar (ExternSpec.opDifLast2 false blobDifLast2Scalar.abi rfl rfl) := by
  refine ⟨blobDifLast2Scalar_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opDifLast2 false blobDifLast2Scalar.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨bPtr, _ | ⟨remW, _ | ⟨q, _ | ⟨q2, _ | ⟨J, _ | ⟨Jq, _ | _⟩⟩⟩⟩⟩⟩ <;> try (simp [ExternSpec.opDifLast2, ExternSpec.execDifLast2] at hexecK; done)
  change ExternSpec.execDifLast2 false sMem [bPtr, remW, q, q2, J, Jq] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execDifLast2 at hexecK
  have ⟨hremPos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hcond, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, beq_iff_eq] at hremPos hcond
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨mem1, hloop, rfl, rfl⟩ := hexecK
  let rem := remW.toNat
  have halB : bPtr.toNat % 8 = 0 := by first | exact hcond.1 | exact hcond.1.1
  have hnoB : bPtr.toNat + 8 * (4 * rem) < 2 ^ 64 := by first | exact hcond.2 | exact hcond.1.2
  let buf : Array UInt64 := Array.ofFn fun i : Fin (4 * rem) => sMem.read64 (bPtr + UInt64.ofNat (8 * i.val))
  have hb : 0 + 4 * rem ≤ buf.size := by simp [buf]
  have hloop' : ExternSpec.loopDifLast2 (bPtr + UInt64.ofNat (8 * 0)) q q2 J Jq rem sMem = some mem1 := by simpa using hloop
  obtain ⟨hr1, hw1, hvalOut, hbytesX⟩ :=
    loopDifLast2_spec bPtr q q2 J Jq halB (4 * rem) hnoB rem 0 sMem mem1 buf
      (by omega) (by simp [buf]) hb (fun k _ hk => by simp [buf]) hloop'
  have hm1 : MemArray sMem bPtr buf := ⟨halB, by simp only [buf, Array.size_ofFn]; exact hnoB, fun off hoff => by
    have := hr1 (off / 8) (Nat.zero_le _) (by simp [buf] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [buf]⟩
  have hw1' : MemWritable sMem bPtr (4 * rem) := fun off hoff => by
    have := hw1 (off / 8) (Nat.zero_le _) (by omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this
  have hdisjStk : DisjointRanges bPtr buf.size (core0.readReg .rsp - 48) 7 := by
    rw [entry.rsp]; exact disjointRanges_of_inStack (by simp [buf]; omega) (by decide) (by simp [buf]; exact hnoB)
      (by rw [hR56]; have := spCaller.toNat_lt; omega) (fun off hoff => Or.inr (hw1' off (by simp [buf] at hoff; exact hoff))) hstk56Off
  have hres : ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      SafeSteps Runtime.rejecting cs steps (holes0)
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧ CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory bPtr (NttFast.difFwdLast2 q q2 J Jq buf 0 rem hb) ∧
      coreF.memory.readable = core0.memory.readable ∧ coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRange bPtr (8 * buf.size) addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
    first
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dif_last2_scalar_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr q q2 J Jq buf 0 rem hb (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1)
          (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf]; exact hw1'))
          (mkReadData hm1.readable) (mkFramesDisj (by simp [buf]; exact hw1')) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 1 .rsi remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 2 .rdx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx q2 rfl rfl).1 rfl (by decide))
          ((entry.regArg 4 .r8 J rfl rfl).1 rfl (by decide))
          ((entry.regArg 5 .r9 Jq rfl rfl).1 rfl (by decide))
          hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStk (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dif_last2_avx512_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr q q2 J Jq buf 0 rem hb hcond.2 (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1)
          (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf]; exact hw1'))
          (mkReadData hm1.readable) (mkFramesDisj (by simp [buf]; exact hw1')) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 1 .rsi remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 2 .rdx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx q2 rfl rfl).1 rfl (by decide))
          ((entry.regArg 4 .r8 J rfl rfl).1 rfl (by decide))
          ((entry.regArg 5 .r9 Jq rfl rfl).1 rfl (by decide))
          hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStk (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
  obtain ⟨steps, holesF, coreF, hstepsK, hrspF, hcsF, hm1', hrF, hwF, hsubF, houtF⟩ := hres
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := fun _ _ _ _ hv => by simp at hv
  }⟩
  · refine inside_of_inRange_eq (len := 4 * rem) hnoB entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi => by rw [hm1'.matchesLimbs i (by rw [NttFast.difFwdLast2_size]; simp [buf]; exact hi), hvalOut i (Nat.zero_le _) hi])
      (fun x hx => hbytesX x (fun k _ hk off hoff heq => hx ⟨8 * k + off, by omega, heq⟩))
      (fun x hx hnot56 => by
        rw [houtF x (fun hc => Or.elim hc (fun h => hx (by simp [buf] at h; exact h)) (fun h => hnotInStk48 hnot56 h))]
        exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (fun hc => Or.elim hc (fun h => hnotInRange hw1' hwf (by simp [buf] at h; exact h)) (fun h => hnotInStk48 hnot56 h))]
    exact hcore0BytesOut x hnot56

theorem contract_dit_first2_scalar :
    SafeStepsExternContract blobDitFirst2Scalar (ExternSpec.opDitFirst2 false blobDitFirst2Scalar.abi rfl rfl) := by
  refine ⟨blobDitFirst2Scalar_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opDitFirst2 false blobDitFirst2Scalar.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨bPtr, _ | ⟨remW, _ | ⟨q, _ | ⟨q2, _ | ⟨iJ, _ | ⟨iJq, _ | _⟩⟩⟩⟩⟩⟩ <;> try (simp [ExternSpec.opDitFirst2, ExternSpec.execDitFirst2] at hexecK; done)
  change ExternSpec.execDitFirst2 false sMem [bPtr, remW, q, q2, iJ, iJq] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execDitFirst2 at hexecK
  have ⟨hremPos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hcond, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, beq_iff_eq] at hremPos hcond
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨mem1, hloop, rfl, rfl⟩ := hexecK
  let rem := remW.toNat
  have halB : bPtr.toNat % 8 = 0 := by first | exact hcond.1 | exact hcond.1.1
  have hnoB : bPtr.toNat + 8 * (4 * rem) < 2 ^ 64 := by first | exact hcond.2 | exact hcond.1.2
  let buf : Array UInt64 := Array.ofFn fun i : Fin (4 * rem) => sMem.read64 (bPtr + UInt64.ofNat (8 * i.val))
  have hb : 0 + 4 * rem ≤ buf.size := by simp [buf]
  have hloop' : ExternSpec.loopDitFirst2 (bPtr + UInt64.ofNat (8 * 0)) q q2 iJ iJq rem sMem = some mem1 := by simpa using hloop
  obtain ⟨hr1, hw1, hvalOut, hbytesX⟩ :=
    loopDitFirst2_spec bPtr q q2 iJ iJq halB (4 * rem) hnoB rem 0 sMem mem1 buf
      (by omega) (by simp [buf]) hb (fun k _ hk => by simp [buf]) hloop'
  have hm1 : MemArray sMem bPtr buf := ⟨halB, by simp only [buf, Array.size_ofFn]; exact hnoB, fun off hoff => by
    have := hr1 (off / 8) (Nat.zero_le _) (by simp [buf] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [buf]⟩
  have hw1' : MemWritable sMem bPtr (4 * rem) := fun off hoff => by
    have := hw1 (off / 8) (Nat.zero_le _) (by omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this
  have hdisjStk : DisjointRanges bPtr buf.size (core0.readReg .rsp - 48) 7 := by
    rw [entry.rsp]; exact disjointRanges_of_inStack (by simp [buf]; omega) (by decide) (by simp [buf]; exact hnoB)
      (by rw [hR56]; have := spCaller.toNat_lt; omega) (fun off hoff => Or.inr (hw1' off (by simp [buf] at hoff; exact hoff))) hstk56Off
  have hres : ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      SafeSteps Runtime.rejecting cs steps (holes0)
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧ CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory bPtr (NttFast.ditInvFirst2 q q2 iJ iJq buf 0 rem hb) ∧
      coreF.memory.readable = core0.memory.readable ∧ coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRange bPtr (8 * buf.size) addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
    first
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dit_first2_scalar_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr q q2 iJ iJq buf 0 rem hb (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1)
          (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf]; exact hw1'))
          (mkReadData hm1.readable) (mkFramesDisj (by simp [buf]; exact hw1')) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 1 .rsi remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 2 .rdx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx q2 rfl rfl).1 rfl (by decide))
          ((entry.regArg 4 .r8 iJ rfl rfl).1 rfl (by decide))
          ((entry.regArg 5 .r9 iJq rfl rfl).1 rfl (by decide))
          hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStk (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dit_first2_avx512_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr q q2 iJ iJq buf 0 rem hb hcond.2 (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1)
          (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf]; exact hw1'))
          (mkReadData hm1.readable) (mkFramesDisj (by simp [buf]; exact hw1')) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 1 .rsi remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 2 .rdx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx q2 rfl rfl).1 rfl (by decide))
          ((entry.regArg 4 .r8 iJ rfl rfl).1 rfl (by decide))
          ((entry.regArg 5 .r9 iJq rfl rfl).1 rfl (by decide))
          hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStk (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
  obtain ⟨steps, holesF, coreF, hstepsK, hrspF, hcsF, hm1', hrF, hwF, hsubF, houtF⟩ := hres
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := fun _ _ _ _ hv => by simp at hv
  }⟩
  · refine inside_of_inRange_eq (len := 4 * rem) hnoB entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi => by rw [hm1'.matchesLimbs i (by rw [NttFast.ditInvFirst2_size]; simp [buf]; exact hi), hvalOut i (Nat.zero_le _) hi])
      (fun x hx => hbytesX x (fun k _ hk off hoff heq => hx ⟨8 * k + off, by omega, heq⟩))
      (fun x hx hnot56 => by
        rw [houtF x (fun hc => Or.elim hc (fun h => hx (by simp [buf] at h; exact h)) (fun h => hnotInStk48 hnot56 h))]
        exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (fun hc => Or.elim hc (fun h => hnotInRange hw1' hwf (by simp [buf] at h; exact h)) (fun h => hnotInStk48 hnot56 h))]
    exact hcore0BytesOut x hnot56

theorem contract_dif_r4_scalar :
    SafeStepsExternContract blobDifR4Scalar (ExternSpec.opDifR4 false blobDifR4Scalar.abi rfl rfl) := by
  refine ⟨blobDifR4Scalar_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opDifR4 false blobDifR4Scalar.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨bPtr, _ | ⟨pPtr, _ | ⟨mW, _ | ⟨idxW, _ | ⟨remW, _ | ⟨a5, _ | ⟨a6, _ | ⟨q, _ | ⟨q2, _ | ⟨J, _ | ⟨Jq, _ | ⟨step2W, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [ExternSpec.opDifR4, ExternSpec.execDifR4] at hexecK; done)
  change ExternSpec.execDifR4 false sMem [bPtr, pPtr, mW, idxW, remW, a5, a6, q, q2, J, Jq, step2W] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execDifR4 at hexecK
  have ⟨hdom, hexecK⟩ := guard_some_elim hexecK
  have ⟨hals, hexecK⟩ := guard_some_elim hexecK
  have ⟨hnos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hdisjBP, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, ExternSpec.disjointWords, beq_iff_eq] at hdom hals hnos hdisjBP
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨mem1, hloop, rfl, rfl⟩ := hexecK
  let mSz := mW.toNat; let idx0 := idxW.toNat; let rem := remW.toNat; let step2 := step2W.toNat
  have hmPos : 1 ≤ mSz := hdom.1
  have hremPos : 0 < rem := hdom.2.1
  have hremM : rem ≤ mSz := hdom.2.2.1
  have hs2 : 2 ≤ step2 := hdom.2.2.2
  let buf : Array UInt64 := Array.ofFn fun i : Fin (3 * mSz + rem) => sMem.read64 (bPtr + UInt64.ofNat (8 * i.val))
  let pows : Array UInt64 := Array.ofFn fun i : Fin (3 * (idx0 + rem * step2)) => sMem.read64 (pPtr + UInt64.ofNat (8 * i.val))
  have hb : 0 + 3 * mSz + rem ≤ buf.size := by simp [buf]
  have hp : 3 * (idx0 + rem * step2) ≤ pows.size := by simp [pows]
  have hloop' : ExternSpec.loopDifR4 (bPtr + UInt64.ofNat (8 * 0)) pPtr q q2 J Jq mSz step2 idx0 rem sMem = some mem1 := by simpa using hloop
  obtain ⟨hmB, hwB, hmP, hmBOut, _, hbytesX⟩ :=
    loopDifR4_spec bPtr pPtr q q2 J Jq mSz step2 hmPos hs2 hals.1 hals.2 (3 * mSz + rem) (3 * (idx0 + rem * step2))
      hnos.1 hnos.2 hdisjBP rem 0 idx0 sMem mem1 buf pows hremM (by simp [buf]) (by simp [pows]) hb hp
      (fun k hk _ => by simp [buf]) (fun k hk _ => by simp [pows]) hloop'
  obtain ⟨hparNo, hparStk, hmPar, hreadPar⟩ :=
    mkPar5 entry rfl q q2 J Jq step2W rfl rfl rfl rfl rfl
  have hdisjBPar : DisjointRangesPL bPtr buf.size (r4PB mSz 0 rem) spCaller 5 :=
    disjointRangesPL_of_inStack (by decide) (by simp [buf]; exact hnos.1) (by omega)
      (fun i hi hp off hoff => Or.inr (hwB i hi hp off hoff)) hparStk
  have hdisjStkB : DisjointRangesPL bPtr buf.size (r4PB mSz 0 rem) (core0.readReg .rsp - 48) 7 := by
    rw [entry.rsp]; exact disjointRangesPL_of_inStack (by decide) (by simp [buf]; exact hnos.1)
      (by rw [hR56]; have := spCaller.toNat_lt; omega) (fun i hi hp off hoff => Or.inr (hwB i hi hp off hoff)) hstk56Off
  have hdisjStkP : DisjointRangesPL pPtr pows.size (difPP idx0 step2 rem) (core0.readReg .rsp - 48) 6 := by
    rw [entry.rsp]; exact disjointRangesPL_of_inStack (by decide) (by simp [pows]; exact hnos.2)
      (by rw [hR56]; have := spCaller.toNat_lt; omega) (fun i hi hp off hoff => Or.inl (hmP.readable i hi hp off hoff)) hstk48
  have hdisjStkPar : DisjointRanges (core0.readReg .rsp - 48) 6 spCaller 5 := by
    rw [entry.rsp]; left; rw [hR56]; have := entry.spLow; omega
  have hPB : ∀ t < rem, r4PB mSz 0 rem (0 + t) ∧ r4PB mSz 0 rem (0 + t + mSz) ∧
      r4PB mSz 0 rem (0 + t + mSz + mSz) ∧ r4PB mSz 0 rem (0 + t + mSz + mSz + mSz) := fun t ht =>
    ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨t, ht, Or.inr (Or.inr (Or.inr rfl))⟩⟩
  have hPP : ∀ t < rem, let i := idx0 + t * step2
      difPP idx0 step2 rem i ∧ difPP idx0 step2 rem (i + 1) ∧ difPP idx0 step2 rem (i + i) ∧
      difPP idx0 step2 rem (i + i + 1) ∧ difPP idx0 step2 rem (i + i + i) ∧ difPP idx0 step2 rem (i + i + i + 1) := fun t ht =>
    ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr (Or.inl rfl))⟩,
     ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩,
     ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩⟩
  have hres : ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      SafeSteps Runtime.rejecting cs steps (holes0)
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧ CalleeSavedPreserved core0 coreF ∧
      MemArrayS coreF.memory bPtr (NttFast.difFwdR4Inner q q2 J Jq buf pows mSz 0 idx0 step2 rem hs2 hb hp) (r4PB mSz 0 rem) ∧
      coreF.memory.readable = core0.memory.readable ∧ coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRangeP bPtr buf.size (r4PB mSz 0 rem) addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
    first
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dif_r4_scalar_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr pPtr spCaller q q2 J Jq buf pows mSz 0 idx0 step2 rem hmPos hs2 hb hp hPB hPP
          (by simp [buf, pows]; exact hdisjBP) hdisjBPar
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmB)
          (memWritableP_lift_core0 entry.memWrite entry.inside hwB)
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmP)
          hmPar (mkReadDataP hmB.readable) (mkReadDataP hmP.readable) hreadPar
          (mkFramesDisjP hwB) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).2 rfl (by decide)])
          ((entry.regArg 1 .rsi pPtr rfl rfl).2 rfl (by decide))
          (by simp [mSz, UInt64.ofNat_toNat]; exact (entry.regArg 2 .rdx mW rfl rfl).2 rfl (by decide))
          (by simp [idx0, UInt64.ofNat_toNat]; exact (entry.regArg 3 .rcx idxW rfl rfl).2 rfl (by decide))
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 4 .r8 remW rfl rfl).2 rfl (by decide))
          (entry.r9ParPtr rfl) hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStkB hdisjStkP hdisjStkPar
          (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dif_r4_avx512_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr pPtr spCaller q q2 J Jq buf pows mSz 0 idx0 step2 rem hmPos hremM hs2 hb hp hPB hPP hdom.2.2.2.2
          (by simp [buf, pows]; exact hdisjBP) hdisjBPar
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmB)
          (memWritableP_lift_core0 entry.memWrite entry.inside hwB)
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmP)
          hmPar (mkReadDataP hmB.readable) (mkReadDataP hmP.readable) hreadPar
          (mkFramesDisjP hwB) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).2 rfl (by decide)])
          ((entry.regArg 1 .rsi pPtr rfl rfl).2 rfl (by decide))
          (by simp [mSz, UInt64.ofNat_toNat]; exact (entry.regArg 2 .rdx mW rfl rfl).2 rfl (by decide))
          (by simp [idx0, UInt64.ofNat_toNat]; exact (entry.regArg 3 .rcx idxW rfl rfl).2 rfl (by decide))
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 4 .r8 remW rfl rfl).2 rfl (by decide))
          (entry.r9ParPtr rfl) hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStkB hdisjStkP hdisjStkPar
          (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
  obtain ⟨steps, holesF, coreF, hstepsK, hrspF, hcsF, hmB', hrF, hwF, hsubF, houtF⟩ := hres
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := fun _ _ _ _ hv => by simp at hv
  }⟩
  · refine inside_of_inRangeP_eq (len := buf.size) (P := r4PB mSz 0 rem) (by simp [buf]; exact hnos.1)
      entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi hpi => by
        rw [hmB'.matchesLimbs i (by rw [NttFast.difFwdR4Inner_size]; exact hi) hpi,
            hmBOut.matchesLimbs i (by rw [NttFast.difFwdR4Inner_size]; exact hi) hpi])
      hbytesX
      (fun x hx hnot56 => by
        rw [houtF x (fun hc => Or.elim hc (fun h => hx h) (fun h => hnotInStk48 hnot56 h))]
        exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (fun hc => Or.elim hc (fun h => hnotInRangeP hwB hwf h) (fun h => hnotInStk48 hnot56 h))]
    exact hcore0BytesOut x hnot56

theorem contract_dit_r4_scalar :
    SafeStepsExternContract blobDitR4Scalar (ExternSpec.opDitR4 false blobDitR4Scalar.abi rfl rfl) := by
  refine ⟨blobDitR4Scalar_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opDitR4 false blobDitR4Scalar.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨bPtr, _ | ⟨pPtr, _ | ⟨mW, _ | ⟨idxW, _ | ⟨remW, _ | ⟨a5, _ | ⟨a6, _ | ⟨q, _ | ⟨q2, _ | ⟨iJ, _ | ⟨iJq, _ | ⟨step2W, _ | ⟨twoNW, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [ExternSpec.opDitR4, ExternSpec.execDitR4] at hexecK; done)
  change ExternSpec.execDitR4 false sMem [bPtr, pPtr, mW, idxW, remW, a5, a6, q, q2, iJ, iJq, step2W, twoNW] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execDitR4 at hexecK
  have ⟨hdom, hexecK⟩ := guard_some_elim hexecK
  have ⟨hals, hexecK⟩ := guard_some_elim hexecK
  have ⟨hnos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hdisjBP, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, ExternSpec.disjointWords, beq_iff_eq] at hdom hals hnos hdisjBP
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨mem1, hloop, rfl, rfl⟩ := hexecK
  let mSz := mW.toNat; let idx0 := idxW.toNat; let rem := remW.toNat; let step2 := step2W.toNat; let twoN := twoNW.toNat
  have hmPos : 1 ≤ mSz := hdom.1
  have hremPos : 0 < rem := hdom.2.1
  have hremM : rem ≤ mSz := hdom.2.2.1
  have hidxPos : 2 ≤ idx0 := hdom.2.2.2.1
  have hpLo : 3 * (idx0 + rem * step2) ≤ twoN := by first | exact hdom.1.2.2.2.2 | exact hdom.2.2.2.2
  let buf : Array UInt64 := Array.ofFn fun i : Fin (3 * mSz + rem) => sMem.read64 (bPtr + UInt64.ofNat (8 * i.val))
  let pows : Array UInt64 := Array.ofFn fun i : Fin twoN => sMem.read64 (pPtr + UInt64.ofNat (8 * i.val))
  have hb : 0 + 3 * mSz + rem ≤ buf.size := by simp [buf]
  have hpHi : twoN ≤ pows.size := by simp [pows]
  have hloop' : ExternSpec.loopDitR4 (bPtr + UInt64.ofNat (8 * 0)) pPtr q q2 iJ iJq twoN mSz step2 idx0 rem sMem = some mem1 := by simpa using hloop
  obtain ⟨hmB, hwB, hmP, hmBOut, _, hbytesX⟩ :=
    loopDitR4_spec bPtr pPtr q q2 iJ iJq twoN mSz step2 hmPos hals.1 hals.2 (3 * mSz + rem) twoN
      hnos.1 hnos.2 hdisjBP rem 0 idx0 sMem mem1 buf pows hremM (by simp [buf]) (by simp [pows]) hb hpHi hpLo hidxPos
      (fun k hk _ => by simp [buf]) (fun k hk _ => by simp [pows]) hloop'
  obtain ⟨hparNo, hparStk, hmPar, hreadPar⟩ :=
    mkPar6 entry rfl q q2 iJ iJq step2W twoNW rfl rfl rfl rfl rfl rfl
  have hdisjBPar : DisjointRangesPL bPtr buf.size (r4PB mSz 0 rem) spCaller 6 :=
    disjointRangesPL_of_inStack (by decide) (by simp [buf]; exact hnos.1) (by omega)
      (fun i hi hp off hoff => Or.inr (hwB i hi hp off hoff)) hparStk
  have hdisjStkB : DisjointRangesPL bPtr buf.size (r4PB mSz 0 rem) (core0.readReg .rsp - 48) 7 := by
    rw [entry.rsp]; exact disjointRangesPL_of_inStack (by decide) (by simp [buf]; exact hnos.1)
      (by rw [hR56]; have := spCaller.toNat_lt; omega) (fun i hi hp off hoff => Or.inr (hwB i hi hp off hoff)) hstk56Off
  have hdisjStkP : DisjointRangesPL pPtr pows.size (ditPP twoN idx0 step2 rem) (core0.readReg .rsp - 48) 6 := by
    rw [entry.rsp]; exact disjointRangesPL_of_inStack (by decide) (by simp [pows]; exact hnos.2)
      (by rw [hR56]; have := spCaller.toNat_lt; omega) (fun i hi hp off hoff => Or.inl (hmP.readable i hi hp off hoff)) hstk48
  have hdisjStkPar : DisjointRanges (core0.readReg .rsp - 48) 6 spCaller 6 := by
    rw [entry.rsp]; left; rw [hR56]; have := entry.spLow; omega
  have hPB : ∀ t < rem, r4PB mSz 0 rem (0 + t) ∧ r4PB mSz 0 rem (0 + t + mSz) ∧
      r4PB mSz 0 rem (0 + t + mSz + mSz) ∧ r4PB mSz 0 rem (0 + t + mSz + mSz + mSz) := fun t ht =>
    ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨t, ht, Or.inr (Or.inr (Or.inr rfl))⟩⟩
  have hPP : ∀ t < rem, let i := idx0 + t * step2
      ditPP twoN idx0 step2 rem (twoN - i) ∧ ditPP twoN idx0 step2 rem (twoN - i + 1) ∧
      ditPP twoN idx0 step2 rem (twoN - (i + i)) ∧ ditPP twoN idx0 step2 rem (twoN - (i + i) + 1) ∧
      ditPP twoN idx0 step2 rem (twoN - (i + i + i)) ∧ ditPP twoN idx0 step2 rem (twoN - (i + i + i) + 1) := fun t ht =>
    ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr (Or.inl rfl))⟩,
     ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩,
     ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩⟩
  have hres : ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      SafeSteps Runtime.rejecting cs steps (holes0)
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧ CalleeSavedPreserved core0 coreF ∧
      MemArrayS coreF.memory bPtr (NttFast.ditInvR4Inner q q2 iJ iJq buf pows twoN mSz 0 idx0 step2 rem hb hpHi hpLo hidxPos) (r4PB mSz 0 rem) ∧
      coreF.memory.readable = core0.memory.readable ∧ coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRangeP bPtr buf.size (r4PB mSz 0 rem) addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
    first
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dit_r4_scalar_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr pPtr spCaller q q2 iJ iJq buf pows twoN mSz 0 idx0 step2 rem hmPos hb hpHi hpLo hidxPos hPB hPP
          (by simp [buf, pows]; exact hdisjBP) hdisjBPar
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmB)
          (memWritableP_lift_core0 entry.memWrite entry.inside hwB)
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmP)
          hmPar (mkReadDataP hmB.readable) (mkReadDataP hmP.readable) hreadPar
          (mkFramesDisjP hwB) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).2 rfl (by decide)])
          ((entry.regArg 1 .rsi pPtr rfl rfl).2 rfl (by decide))
          (by simp [mSz, UInt64.ofNat_toNat]; exact (entry.regArg 2 .rdx mW rfl rfl).2 rfl (by decide))
          (by simp [idx0, UInt64.ofNat_toNat]; exact (entry.regArg 3 .rcx idxW rfl rfl).2 rfl (by decide))
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 4 .r8 remW rfl rfl).2 rfl (by decide))
          (entry.r9ParPtr rfl) hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStkB hdisjStkP hdisjStkPar
          (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dit_r4_avx512_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr pPtr spCaller q q2 iJ iJq buf pows twoN mSz 0 idx0 step2 rem hmPos hremM hb hpHi hpLo hidxPos hPB hPP hdom.2.2.2.2.2
          (by simp [buf, pows]; exact hdisjBP) hdisjBPar
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmB)
          (memWritableP_lift_core0 entry.memWrite entry.inside hwB)
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmP)
          hmPar (mkReadDataP hmB.readable) (mkReadDataP hmP.readable) hreadPar
          (mkFramesDisjP hwB) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).2 rfl (by decide)])
          ((entry.regArg 1 .rsi pPtr rfl rfl).2 rfl (by decide))
          (by simp [mSz, UInt64.ofNat_toNat]; exact (entry.regArg 2 .rdx mW rfl rfl).2 rfl (by decide))
          (by simp [idx0, UInt64.ofNat_toNat]; exact (entry.regArg 3 .rcx idxW rfl rfl).2 rfl (by decide))
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 4 .r8 remW rfl rfl).2 rfl (by decide))
          (entry.r9ParPtr rfl) hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStkB hdisjStkP hdisjStkPar
          (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
  obtain ⟨steps, holesF, coreF, hstepsK, hrspF, hcsF, hmB', hrF, hwF, hsubF, houtF⟩ := hres
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := fun _ _ _ _ hv => by simp at hv
  }⟩
  · refine inside_of_inRangeP_eq (len := buf.size) (P := r4PB mSz 0 rem) (by simp [buf]; exact hnos.1)
      entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi hpi => by
        rw [hmB'.matchesLimbs i (by rw [NttFast.ditInvR4Inner_size]; exact hi) hpi,
            hmBOut.matchesLimbs i (by rw [NttFast.ditInvR4Inner_size]; exact hi) hpi])
      hbytesX
      (fun x hx hnot56 => by
        rw [houtF x (fun hc => Or.elim hc (fun h => hx h) (fun h => hnotInStk48 hnot56 h))]
        exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (fun hc => Or.elim hc (fun h => hnotInRangeP hwB hwf h) (fun h => hnotInStk48 hnot56 h))]
    exact hcore0BytesOut x hnot56

theorem contract_pointwise_mul_avx512 :
    SafeStepsExternContract blobPointwiseMulAvx512 (ExternSpec.opPointwiseMul blobPointwiseMulAvx512.abi rfl rfl) := by
  refine ⟨blobPointwiseMulAvx512_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opPointwiseMul blobPointwiseMulAvx512.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨b1Ptr, _ | ⟨b2Ptr, _ | ⟨remW, _ | ⟨q, _ | ⟨qInv, _ | _⟩⟩⟩⟩⟩ <;> try (simp [ExternSpec.opPointwiseMul, ExternSpec.execPointwiseMul] at hexecK; done)
  change ExternSpec.execPointwiseMul sMem [b1Ptr, b2Ptr, remW, q, qInv] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execPointwiseMul at hexecK
  have ⟨hremPos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hals, hexecK⟩ := guard_some_elim hexecK
  have ⟨hnos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hdisj, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, ExternSpec.disjointWords, beq_iff_eq] at hremPos hals hnos hdisj
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨mem1, hloop, rfl, rfl⟩ := hexecK
  let rem := remW.toNat
  let buf1 : Array UInt64 := Array.ofFn fun i : Fin rem => sMem.read64 (b1Ptr + UInt64.ofNat (8 * i.val))
  let buf2 : Array UInt64 := Array.ofFn fun i : Fin rem => sMem.read64 (b2Ptr + UInt64.ofNat (8 * i.val))
  have h1 : 0 + rem ≤ buf1.size := by simp [buf1]
  have h2 : 0 + rem ≤ buf2.size := by simp [buf2]
  have hloop' : ExternSpec.loopPointwiseMul (b1Ptr + UInt64.ofNat (8 * 0)) (b2Ptr + UInt64.ofNat (8 * 0)) q qInv rem sMem = some mem1 := by simpa using hloop
  obtain ⟨hr1, hr2, hw1, hvalOut, hbytesX⟩ :=
    loopPointwiseMul_spec b1Ptr b2Ptr q qInv hals.1 hals.2 rem hnos.1 hnos.2 hdisj rem 0 sMem mem1 buf1 buf2
      (by omega) (by simp [buf1]) (by simp [buf2]) h1 h2 (fun k _ hk => by simp [buf1]) (fun k _ hk => by simp [buf2]) hloop'
  have hm1 : MemArray sMem b1Ptr buf1 := ⟨hals.1, by simp only [buf1, Array.size_ofFn]; exact hnos.1, fun off hoff => by
    have := hr1 (off / 8) (Nat.zero_le _) (by simp [buf1] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [buf1]⟩
  have hm2 : MemArray sMem b2Ptr buf2 := ⟨hals.2, by simp only [buf2, Array.size_ofFn]; exact hnos.2, fun off hoff => by
    have := hr2 (off / 8) (Nat.zero_le _) (by simp [buf2] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [buf2]⟩
  have hw1' : MemWritable sMem b1Ptr rem := fun off hoff => by
    have := hw1 (off / 8) (Nat.zero_le _) (by omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this
  have hdisjRsp : DisjointRanges b1Ptr buf1.size (core0.readReg .rsp) 1 := by
    rw [entry.rsp]; exact disjointRanges_of_inStack (by simp [buf1]; omega) (by decide) (by simp [buf1]; exact hnos.1)
      (by rw [hR8]; have := spCaller.toNat_lt; omega) (fun off hoff => Or.inr (hw1' off (by simp [buf1] at hoff; exact hoff))) hstk8
  have hres : ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      SafeSteps Runtime.rejecting cs steps (holes0)
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧ CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory b1Ptr (NttFast.pointwiseMulQLoop q qInv buf1 buf2 0 rem h1 h2) ∧
      coreF.memory.readable = core0.memory.readable ∧ coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ inRange b1Ptr (8 * buf1.size) addr → coreF.memory.bytes addr = core0.memory.bytes addr) := by
    first
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_pointwise_mul_scalar_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          b1Ptr b2Ptr q qInv buf1 buf2 0 rem h1 h2 (by simp [buf1, buf2]; exact hdisj)
          (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1) (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf1]; exact hw1'))
          (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm2) (mkReadData hm1.readable) (mkReadData hm2.readable)
          (mkFramesDisj (by simp [buf1]; exact hw1')) hdisjRsp
          (by simp [(entry.regArg 0 .rdi b1Ptr rfl rfl).1 rfl (by decide)])
          (by simp [(entry.regArg 1 .rsi b2Ptr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 2 .rdx remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 4 .r8 qInv rfl rfl).1 rfl (by decide))
          hrspAl hrspNo (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_pointwise_mul_avx512_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          b1Ptr b2Ptr q qInv buf1 buf2 0 rem h1 h2 (by simp [buf1, buf2]; exact hdisj)
          (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1) (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf1]; exact hw1'))
          (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm2) (mkReadData hm1.readable) (mkReadData hm2.readable)
          (mkFramesDisj (by simp [buf1]; exact hw1')) hdisjRsp
          (by simp [(entry.regArg 0 .rdi b1Ptr rfl rfl).1 rfl (by decide)])
          (by simp [(entry.regArg 1 .rsi b2Ptr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 2 .rdx remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 4 .r8 qInv rfl rfl).1 rfl (by decide))
          hrspAl hrspNo (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
  obtain ⟨steps, holesF, coreF, hstepsK, hrspF, hcsF, hm1', hrF, hwF, hsubF, houtF⟩ := hres
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := fun _ _ _ _ hv => by simp at hv
  }⟩
  · refine inside_of_inRange_eq (len := rem) hnos.1 entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi => by rw [hm1'.matchesLimbs i (by rw [NttFast.pointwiseMulQLoop_size]; simp [buf1]; exact hi), hvalOut i (Nat.zero_le _) hi])
      (fun x hx => hbytesX x (fun k _ hk off hoff heq => hx ⟨8 * k + off, by omega, heq⟩))
      (fun x hx hnot56 => by rw [houtF x (by simp [buf1]; exact hx)]; exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (by simp [buf1]; exact hnotInRange hw1' hwf)]
    exact hcore0BytesOut x hnot56

theorem contract_pointwise_sqr_avx512 :
    SafeStepsExternContract blobPointwiseSqrAvx512 (ExternSpec.opPointwiseSqr blobPointwiseSqrAvx512.abi rfl rfl) := by
  refine ⟨blobPointwiseSqrAvx512_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opPointwiseSqr blobPointwiseSqrAvx512.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨bPtr, _ | ⟨remW, _ | ⟨q, _ | ⟨qInv, _ | _⟩⟩⟩⟩ <;> try (simp [ExternSpec.opPointwiseSqr, ExternSpec.execPointwiseSqr] at hexecK; done)
  change ExternSpec.execPointwiseSqr sMem [bPtr, remW, q, qInv] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execPointwiseSqr at hexecK
  have ⟨hremPos, hexecK⟩ := guard_some_elim hexecK
  have ⟨halno, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, beq_iff_eq] at hremPos halno
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨mem1, hloop, rfl, rfl⟩ := hexecK
  let rem := remW.toNat
  let buf : Array UInt64 := Array.ofFn fun i : Fin rem => sMem.read64 (bPtr + UInt64.ofNat (8 * i.val))
  have h1 : 0 + rem ≤ buf.size := by simp [buf]
  have hloop' : ExternSpec.loopPointwiseSqr (bPtr + UInt64.ofNat (8 * 0)) q qInv rem sMem = some mem1 := by simpa using hloop
  obtain ⟨hr1, hw1, hvalOut, hbytesX⟩ :=
    loopPointwiseSqr_spec bPtr q qInv halno.1 rem halno.2 rem 0 sMem mem1 buf
      (by omega) (by simp [buf]) h1 (fun k _ hk => by simp [buf]) hloop'
  have hm1 : MemArray sMem bPtr buf := ⟨halno.1, by simp only [buf, Array.size_ofFn]; exact halno.2, fun off hoff => by
    have := hr1 (off / 8) (Nat.zero_le _) (by simp [buf] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [buf]⟩
  have hw1' : MemWritable sMem bPtr rem := fun off hoff => by
    have := hw1 (off / 8) (Nat.zero_le _) (by omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this
  have hdisjRsp : DisjointRanges bPtr buf.size (core0.readReg .rsp) 1 := by
    rw [entry.rsp]; exact disjointRanges_of_inStack (by simp [buf]; omega) (by decide) (by simp [buf]; exact halno.2)
      (by rw [hR8]; have := spCaller.toNat_lt; omega) (fun off hoff => Or.inr (hw1' off (by simp [buf] at hoff; exact hoff))) hstk8
  have hres : ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      SafeSteps Runtime.rejecting cs steps (holes0)
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧ CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory bPtr (NttFast.pointwiseSqrQLoop q qInv buf 0 rem h1) ∧
      coreF.memory.readable = core0.memory.readable ∧ coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ inRange bPtr (8 * buf.size) addr → coreF.memory.bytes addr = core0.memory.bytes addr) := by
    first
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_pointwise_sqr_scalar_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr q qInv buf 0 rem h1 (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1)
          (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf]; exact hw1'))
          (mkReadData hm1.readable) (mkFramesDisj (by simp [buf]; exact hw1')) hdisjRsp
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 1 .rsi remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 2 .rdx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx qInv rfl rfl).1 rfl (by decide))
          hrspAl hrspNo (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_pointwise_sqr_avx512_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr q qInv buf 0 rem h1 (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1)
          (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf]; exact hw1'))
          (mkReadData hm1.readable) (mkFramesDisj (by simp [buf]; exact hw1')) hdisjRsp
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 1 .rsi remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 2 .rdx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx qInv rfl rfl).1 rfl (by decide))
          hrspAl hrspNo (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
  obtain ⟨steps, holesF, coreF, hstepsK, hrspF, hcsF, hm1', hrF, hwF, hsubF, houtF⟩ := hres
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := fun _ _ _ _ hv => by simp at hv
  }⟩
  · refine inside_of_inRange_eq (len := rem) halno.2 entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi => by rw [hm1'.matchesLimbs i (by rw [NttFast.pointwiseSqrQLoop_size]; simp [buf]; exact hi), hvalOut i (Nat.zero_le _) hi])
      (fun x hx => hbytesX x (fun k _ hk off hoff heq => hx ⟨8 * k + off, by omega, heq⟩))
      (fun x hx hnot56 => by rw [houtF x (by simp [buf]; exact hx)]; exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (by simp [buf]; exact hnotInRange hw1' hwf)]
    exact hcore0BytesOut x hnot56

theorem contract_dif_last2_avx512 :
    SafeStepsExternContract blobDifLast2Avx512 (ExternSpec.opDifLast2 true blobDifLast2Avx512.abi rfl rfl) := by
  refine ⟨blobDifLast2Avx512_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opDifLast2 true blobDifLast2Avx512.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨bPtr, _ | ⟨remW, _ | ⟨q, _ | ⟨q2, _ | ⟨J, _ | ⟨Jq, _ | _⟩⟩⟩⟩⟩⟩ <;> try (simp [ExternSpec.opDifLast2, ExternSpec.execDifLast2] at hexecK; done)
  change ExternSpec.execDifLast2 true sMem [bPtr, remW, q, q2, J, Jq] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execDifLast2 at hexecK
  have ⟨hremPos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hcond, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, beq_iff_eq] at hremPos hcond
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨mem1, hloop, rfl, rfl⟩ := hexecK
  let rem := remW.toNat
  have halB : bPtr.toNat % 8 = 0 := by first | exact hcond.1 | exact hcond.1.1
  have hnoB : bPtr.toNat + 8 * (4 * rem) < 2 ^ 64 := by first | exact hcond.2 | exact hcond.1.2
  let buf : Array UInt64 := Array.ofFn fun i : Fin (4 * rem) => sMem.read64 (bPtr + UInt64.ofNat (8 * i.val))
  have hb : 0 + 4 * rem ≤ buf.size := by simp [buf]
  have hloop' : ExternSpec.loopDifLast2 (bPtr + UInt64.ofNat (8 * 0)) q q2 J Jq rem sMem = some mem1 := by simpa using hloop
  obtain ⟨hr1, hw1, hvalOut, hbytesX⟩ :=
    loopDifLast2_spec bPtr q q2 J Jq halB (4 * rem) hnoB rem 0 sMem mem1 buf
      (by omega) (by simp [buf]) hb (fun k _ hk => by simp [buf]) hloop'
  have hm1 : MemArray sMem bPtr buf := ⟨halB, by simp only [buf, Array.size_ofFn]; exact hnoB, fun off hoff => by
    have := hr1 (off / 8) (Nat.zero_le _) (by simp [buf] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [buf]⟩
  have hw1' : MemWritable sMem bPtr (4 * rem) := fun off hoff => by
    have := hw1 (off / 8) (Nat.zero_le _) (by omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this
  have hdisjStk : DisjointRanges bPtr buf.size (core0.readReg .rsp - 48) 7 := by
    rw [entry.rsp]; exact disjointRanges_of_inStack (by simp [buf]; omega) (by decide) (by simp [buf]; exact hnoB)
      (by rw [hR56]; have := spCaller.toNat_lt; omega) (fun off hoff => Or.inr (hw1' off (by simp [buf] at hoff; exact hoff))) hstk56Off
  have hres : ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      SafeSteps Runtime.rejecting cs steps (holes0)
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧ CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory bPtr (NttFast.difFwdLast2 q q2 J Jq buf 0 rem hb) ∧
      coreF.memory.readable = core0.memory.readable ∧ coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRange bPtr (8 * buf.size) addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
    first
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dif_last2_scalar_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr q q2 J Jq buf 0 rem hb (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1)
          (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf]; exact hw1'))
          (mkReadData hm1.readable) (mkFramesDisj (by simp [buf]; exact hw1')) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 1 .rsi remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 2 .rdx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx q2 rfl rfl).1 rfl (by decide))
          ((entry.regArg 4 .r8 J rfl rfl).1 rfl (by decide))
          ((entry.regArg 5 .r9 Jq rfl rfl).1 rfl (by decide))
          hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStk (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dif_last2_avx512_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr q q2 J Jq buf 0 rem hb hcond.2 (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1)
          (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf]; exact hw1'))
          (mkReadData hm1.readable) (mkFramesDisj (by simp [buf]; exact hw1')) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 1 .rsi remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 2 .rdx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx q2 rfl rfl).1 rfl (by decide))
          ((entry.regArg 4 .r8 J rfl rfl).1 rfl (by decide))
          ((entry.regArg 5 .r9 Jq rfl rfl).1 rfl (by decide))
          hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStk (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
  obtain ⟨steps, holesF, coreF, hstepsK, hrspF, hcsF, hm1', hrF, hwF, hsubF, houtF⟩ := hres
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := fun _ _ _ _ hv => by simp at hv
  }⟩
  · refine inside_of_inRange_eq (len := 4 * rem) hnoB entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi => by rw [hm1'.matchesLimbs i (by rw [NttFast.difFwdLast2_size]; simp [buf]; exact hi), hvalOut i (Nat.zero_le _) hi])
      (fun x hx => hbytesX x (fun k _ hk off hoff heq => hx ⟨8 * k + off, by omega, heq⟩))
      (fun x hx hnot56 => by
        rw [houtF x (fun hc => Or.elim hc (fun h => hx (by simp [buf] at h; exact h)) (fun h => hnotInStk48 hnot56 h))]
        exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (fun hc => Or.elim hc (fun h => hnotInRange hw1' hwf (by simp [buf] at h; exact h)) (fun h => hnotInStk48 hnot56 h))]
    exact hcore0BytesOut x hnot56

theorem contract_dit_first2_avx512 :
    SafeStepsExternContract blobDitFirst2Avx512 (ExternSpec.opDitFirst2 true blobDitFirst2Avx512.abi rfl rfl) := by
  refine ⟨blobDitFirst2Avx512_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opDitFirst2 true blobDitFirst2Avx512.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨bPtr, _ | ⟨remW, _ | ⟨q, _ | ⟨q2, _ | ⟨iJ, _ | ⟨iJq, _ | _⟩⟩⟩⟩⟩⟩ <;> try (simp [ExternSpec.opDitFirst2, ExternSpec.execDitFirst2] at hexecK; done)
  change ExternSpec.execDitFirst2 true sMem [bPtr, remW, q, q2, iJ, iJq] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execDitFirst2 at hexecK
  have ⟨hremPos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hcond, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, beq_iff_eq] at hremPos hcond
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨mem1, hloop, rfl, rfl⟩ := hexecK
  let rem := remW.toNat
  have halB : bPtr.toNat % 8 = 0 := by first | exact hcond.1 | exact hcond.1.1
  have hnoB : bPtr.toNat + 8 * (4 * rem) < 2 ^ 64 := by first | exact hcond.2 | exact hcond.1.2
  let buf : Array UInt64 := Array.ofFn fun i : Fin (4 * rem) => sMem.read64 (bPtr + UInt64.ofNat (8 * i.val))
  have hb : 0 + 4 * rem ≤ buf.size := by simp [buf]
  have hloop' : ExternSpec.loopDitFirst2 (bPtr + UInt64.ofNat (8 * 0)) q q2 iJ iJq rem sMem = some mem1 := by simpa using hloop
  obtain ⟨hr1, hw1, hvalOut, hbytesX⟩ :=
    loopDitFirst2_spec bPtr q q2 iJ iJq halB (4 * rem) hnoB rem 0 sMem mem1 buf
      (by omega) (by simp [buf]) hb (fun k _ hk => by simp [buf]) hloop'
  have hm1 : MemArray sMem bPtr buf := ⟨halB, by simp only [buf, Array.size_ofFn]; exact hnoB, fun off hoff => by
    have := hr1 (off / 8) (Nat.zero_le _) (by simp [buf] at hoff; omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this, fun j hj => by simp [buf]⟩
  have hw1' : MemWritable sMem bPtr (4 * rem) := fun off hoff => by
    have := hw1 (off / 8) (Nat.zero_le _) (by omega) (off % 8) (by omega)
    rwa [show 8 * (off / 8) + off % 8 = off by omega] at this
  have hdisjStk : DisjointRanges bPtr buf.size (core0.readReg .rsp - 48) 7 := by
    rw [entry.rsp]; exact disjointRanges_of_inStack (by simp [buf]; omega) (by decide) (by simp [buf]; exact hnoB)
      (by rw [hR56]; have := spCaller.toNat_lt; omega) (fun off hoff => Or.inr (hw1' off (by simp [buf] at hoff; exact hoff))) hstk56Off
  have hres : ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      SafeSteps Runtime.rejecting cs steps (holes0)
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧ CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory bPtr (NttFast.ditInvFirst2 q q2 iJ iJq buf 0 rem hb) ∧
      coreF.memory.readable = core0.memory.readable ∧ coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRange bPtr (8 * buf.size) addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
    first
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dit_first2_scalar_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr q q2 iJ iJq buf 0 rem hb (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1)
          (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf]; exact hw1'))
          (mkReadData hm1.readable) (mkFramesDisj (by simp [buf]; exact hw1')) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 1 .rsi remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 2 .rdx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx q2 rfl rfl).1 rfl (by decide))
          ((entry.regArg 4 .r8 iJ rfl rfl).1 rfl (by decide))
          ((entry.regArg 5 .r9 iJq rfl rfl).1 rfl (by decide))
          hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStk (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dit_first2_avx512_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr q q2 iJ iJq buf 0 rem hb hcond.2 (memArray_lift_core0 entry.memWrite entry.inside hstk8 hm1)
          (memWritable_lift_core0 entry.memWrite entry.inside (by simp [buf]; exact hw1'))
          (mkReadData hm1.readable) (mkFramesDisj (by simp [buf]; exact hw1')) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).1 rfl (by decide)])
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 1 .rsi remW rfl rfl).1 rfl (by decide))
          ((entry.regArg 2 .rdx q rfl rfl).1 rfl (by decide))
          ((entry.regArg 3 .rcx q2 rfl rfl).1 rfl (by decide))
          ((entry.regArg 4 .r8 iJ rfl rfl).1 rfl (by decide))
          ((entry.regArg 5 .r9 iJq rfl rfl).1 rfl (by decide))
          hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStk (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
  obtain ⟨steps, holesF, coreF, hstepsK, hrspF, hcsF, hm1', hrF, hwF, hsubF, houtF⟩ := hres
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := fun _ _ _ _ hv => by simp at hv
  }⟩
  · refine inside_of_inRange_eq (len := 4 * rem) hnoB entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi => by rw [hm1'.matchesLimbs i (by rw [NttFast.ditInvFirst2_size]; simp [buf]; exact hi), hvalOut i (Nat.zero_le _) hi])
      (fun x hx => hbytesX x (fun k _ hk off hoff heq => hx ⟨8 * k + off, by omega, heq⟩))
      (fun x hx hnot56 => by
        rw [houtF x (fun hc => Or.elim hc (fun h => hx (by simp [buf] at h; exact h)) (fun h => hnotInStk48 hnot56 h))]
        exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (fun hc => Or.elim hc (fun h => hnotInRange hw1' hwf (by simp [buf] at h; exact h)) (fun h => hnotInStk48 hnot56 h))]
    exact hcore0BytesOut x hnot56

theorem contract_dif_r4_avx512 :
    SafeStepsExternContract blobDifR4Avx512 (ExternSpec.opDifR4 true blobDifR4Avx512.abi rfl rfl) := by
  refine ⟨blobDifR4Avx512_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opDifR4 true blobDifR4Avx512.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨bPtr, _ | ⟨pPtr, _ | ⟨mW, _ | ⟨idxW, _ | ⟨remW, _ | ⟨a5, _ | ⟨a6, _ | ⟨q, _ | ⟨q2, _ | ⟨J, _ | ⟨Jq, _ | ⟨step2W, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [ExternSpec.opDifR4, ExternSpec.execDifR4] at hexecK; done)
  change ExternSpec.execDifR4 true sMem [bPtr, pPtr, mW, idxW, remW, a5, a6, q, q2, J, Jq, step2W] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execDifR4 at hexecK
  have ⟨hdom, hexecK⟩ := guard_some_elim hexecK
  have ⟨hals, hexecK⟩ := guard_some_elim hexecK
  have ⟨hnos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hdisjBP, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, ExternSpec.disjointWords, beq_iff_eq] at hdom hals hnos hdisjBP
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨mem1, hloop, rfl, rfl⟩ := hexecK
  let mSz := mW.toNat; let idx0 := idxW.toNat; let rem := remW.toNat; let step2 := step2W.toNat
  have hmPos : 1 ≤ mSz := hdom.1.1
  have hremPos : 0 < rem := hdom.1.2.1
  have hremM : rem ≤ mSz := hdom.1.2.2.1
  have hs2 : 2 ≤ step2 := hdom.1.2.2.2
  let buf : Array UInt64 := Array.ofFn fun i : Fin (3 * mSz + rem) => sMem.read64 (bPtr + UInt64.ofNat (8 * i.val))
  let pows : Array UInt64 := Array.ofFn fun i : Fin (3 * (idx0 + rem * step2)) => sMem.read64 (pPtr + UInt64.ofNat (8 * i.val))
  have hb : 0 + 3 * mSz + rem ≤ buf.size := by simp [buf]
  have hp : 3 * (idx0 + rem * step2) ≤ pows.size := by simp [pows]
  have hloop' : ExternSpec.loopDifR4 (bPtr + UInt64.ofNat (8 * 0)) pPtr q q2 J Jq mSz step2 idx0 rem sMem = some mem1 := by simpa using hloop
  obtain ⟨hmB, hwB, hmP, hmBOut, _, hbytesX⟩ :=
    loopDifR4_spec bPtr pPtr q q2 J Jq mSz step2 hmPos hs2 hals.1 hals.2 (3 * mSz + rem) (3 * (idx0 + rem * step2))
      hnos.1 hnos.2 hdisjBP rem 0 idx0 sMem mem1 buf pows hremM (by simp [buf]) (by simp [pows]) hb hp
      (fun k hk _ => by simp [buf]) (fun k hk _ => by simp [pows]) hloop'
  obtain ⟨hparNo, hparStk, hmPar, hreadPar⟩ :=
    mkPar5 entry rfl q q2 J Jq step2W rfl rfl rfl rfl rfl
  have hdisjBPar : DisjointRangesPL bPtr buf.size (r4PB mSz 0 rem) spCaller 5 :=
    disjointRangesPL_of_inStack (by decide) (by simp [buf]; exact hnos.1) (by omega)
      (fun i hi hp off hoff => Or.inr (hwB i hi hp off hoff)) hparStk
  have hdisjStkB : DisjointRangesPL bPtr buf.size (r4PB mSz 0 rem) (core0.readReg .rsp - 48) 7 := by
    rw [entry.rsp]; exact disjointRangesPL_of_inStack (by decide) (by simp [buf]; exact hnos.1)
      (by rw [hR56]; have := spCaller.toNat_lt; omega) (fun i hi hp off hoff => Or.inr (hwB i hi hp off hoff)) hstk56Off
  have hdisjStkP : DisjointRangesPL pPtr pows.size (difPP idx0 step2 rem) (core0.readReg .rsp - 48) 6 := by
    rw [entry.rsp]; exact disjointRangesPL_of_inStack (by decide) (by simp [pows]; exact hnos.2)
      (by rw [hR56]; have := spCaller.toNat_lt; omega) (fun i hi hp off hoff => Or.inl (hmP.readable i hi hp off hoff)) hstk48
  have hdisjStkPar : DisjointRanges (core0.readReg .rsp - 48) 6 spCaller 5 := by
    rw [entry.rsp]; left; rw [hR56]; have := entry.spLow; omega
  have hPB : ∀ t < rem, r4PB mSz 0 rem (0 + t) ∧ r4PB mSz 0 rem (0 + t + mSz) ∧
      r4PB mSz 0 rem (0 + t + mSz + mSz) ∧ r4PB mSz 0 rem (0 + t + mSz + mSz + mSz) := fun t ht =>
    ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨t, ht, Or.inr (Or.inr (Or.inr rfl))⟩⟩
  have hPP : ∀ t < rem, let i := idx0 + t * step2
      difPP idx0 step2 rem i ∧ difPP idx0 step2 rem (i + 1) ∧ difPP idx0 step2 rem (i + i) ∧
      difPP idx0 step2 rem (i + i + 1) ∧ difPP idx0 step2 rem (i + i + i) ∧ difPP idx0 step2 rem (i + i + i + 1) := fun t ht =>
    ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr (Or.inl rfl))⟩,
     ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩,
     ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩⟩
  have hres : ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      SafeSteps Runtime.rejecting cs steps (holes0)
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧ CalleeSavedPreserved core0 coreF ∧
      MemArrayS coreF.memory bPtr (NttFast.difFwdR4Inner q q2 J Jq buf pows mSz 0 idx0 step2 rem hs2 hb hp) (r4PB mSz 0 rem) ∧
      coreF.memory.readable = core0.memory.readable ∧ coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRangeP bPtr buf.size (r4PB mSz 0 rem) addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
    first
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dif_r4_scalar_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr pPtr spCaller q q2 J Jq buf pows mSz 0 idx0 step2 rem hmPos hs2 hb hp hPB hPP
          (by simp [buf, pows]; exact hdisjBP) hdisjBPar
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmB)
          (memWritableP_lift_core0 entry.memWrite entry.inside hwB)
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmP)
          hmPar (mkReadDataP hmB.readable) (mkReadDataP hmP.readable) hreadPar
          (mkFramesDisjP hwB) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).2 rfl (by decide)])
          ((entry.regArg 1 .rsi pPtr rfl rfl).2 rfl (by decide))
          (by simp [mSz, UInt64.ofNat_toNat]; exact (entry.regArg 2 .rdx mW rfl rfl).2 rfl (by decide))
          (by simp [idx0, UInt64.ofNat_toNat]; exact (entry.regArg 3 .rcx idxW rfl rfl).2 rfl (by decide))
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 4 .r8 remW rfl rfl).2 rfl (by decide))
          (entry.r9ParPtr rfl) hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStkB hdisjStkP hdisjStkPar
          (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dif_r4_avx512_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr pPtr spCaller q q2 J Jq buf pows mSz 0 idx0 step2 rem hmPos hremM hs2 hb hp hPB hPP hdom.2
          (by simp [buf, pows]; exact hdisjBP) hdisjBPar
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmB)
          (memWritableP_lift_core0 entry.memWrite entry.inside hwB)
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmP)
          hmPar (mkReadDataP hmB.readable) (mkReadDataP hmP.readable) hreadPar
          (mkFramesDisjP hwB) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).2 rfl (by decide)])
          ((entry.regArg 1 .rsi pPtr rfl rfl).2 rfl (by decide))
          (by simp [mSz, UInt64.ofNat_toNat]; exact (entry.regArg 2 .rdx mW rfl rfl).2 rfl (by decide))
          (by simp [idx0, UInt64.ofNat_toNat]; exact (entry.regArg 3 .rcx idxW rfl rfl).2 rfl (by decide))
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 4 .r8 remW rfl rfl).2 rfl (by decide))
          (entry.r9ParPtr rfl) hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStkB hdisjStkP hdisjStkPar
          (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
  obtain ⟨steps, holesF, coreF, hstepsK, hrspF, hcsF, hmB', hrF, hwF, hsubF, houtF⟩ := hres
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := fun _ _ _ _ hv => by simp at hv
  }⟩
  · refine inside_of_inRangeP_eq (len := buf.size) (P := r4PB mSz 0 rem) (by simp [buf]; exact hnos.1)
      entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi hpi => by
        rw [hmB'.matchesLimbs i (by rw [NttFast.difFwdR4Inner_size]; exact hi) hpi,
            hmBOut.matchesLimbs i (by rw [NttFast.difFwdR4Inner_size]; exact hi) hpi])
      hbytesX
      (fun x hx hnot56 => by
        rw [houtF x (fun hc => Or.elim hc (fun h => hx h) (fun h => hnotInStk48 hnot56 h))]
        exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (fun hc => Or.elim hc (fun h => hnotInRangeP hwB hwf h) (fun h => hnotInStk48 hnot56 h))]
    exact hcore0BytesOut x hnot56

theorem contract_dit_r4_avx512 :
    SafeStepsExternContract blobDitR4Avx512 (ExternSpec.opDitR4 true blobDitR4Avx512.abi rfl rfl) := by
  refine ⟨blobDitR4Avx512_wf, rfl, ?_⟩
  intro cs blk holes0 frame rest core0 sMem mMem memAfter argVals retVals spCaller hblk hexecK entry
  have hperms : memAfter.readable = sMem.readable ∧ memAfter.writable = sMem.writable :=
    (ExternSpec.opDitR4 true blobDitR4Avx512.abi rfl rfl).exec_perms hexecK
  have hR8 := entry_sp_sub8 entry.spLow
  have hR56 := entry_sp_sub56 entry.spLow
  have hrspAl : (core0.readReg .rsp).toNat % 8 = 0 := by
    rw [entry.rsp, hR8]; have := entry.spMod16; have := entry.spLow; omega
  have hrspLo : 48 ≤ (core0.readReg .rsp).toNat := by
    rw [entry.rsp, hR8]; have := entry.spLow; omega
  have hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64 := by
    rw [entry.rsp, hR8]; have := spCaller.toNat_lt; have := entry.spLow; omega
  have hstk8 := entry_stk8 entry
  have hstk48 := entry_stk48 entry
  have hstk56Off := entry_stk56Off entry
  have hstk56 := entry.stk56
  have hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6 := entry.stkWrite
  have mkReadData := @entry_mkReadData _ _ _ _ _ _ _ _ _ entry
  have mkReadDataP := @entry_mkReadDataP _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisj := @entry_mkFramesDisj _ _ _ _ _ _ _ _ _ entry
  have mkFramesDisjP := @entry_mkFramesDisjP _ _ _ _ _ _ _ _ _ entry
  have hcore0BytesOut := entry_core0BytesOut entry
  have hnotInRange := @entry_notInRange sMem
  have hnotInRangeP := @entry_notInRangeP sMem
  have hnotInStk48 := @entry_notInStk48 _ _ _ _ _ _ _ _ _ entry
  rcases argVals with _ | ⟨bPtr, _ | ⟨pPtr, _ | ⟨mW, _ | ⟨idxW, _ | ⟨remW, _ | ⟨a5, _ | ⟨a6, _ | ⟨q, _ | ⟨q2, _ | ⟨iJ, _ | ⟨iJq, _ | ⟨step2W, _ | ⟨twoNW, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp [ExternSpec.opDitR4, ExternSpec.execDitR4] at hexecK; done)
  change ExternSpec.execDitR4 true sMem [bPtr, pPtr, mW, idxW, remW, a5, a6, q, q2, iJ, iJq, step2W, twoNW] = some (retVals, memAfter) at hexecK
  unfold ExternSpec.execDitR4 at hexecK
  have ⟨hdom, hexecK⟩ := guard_some_elim hexecK
  have ⟨hals, hexecK⟩ := guard_some_elim hexecK
  have ⟨hnos, hexecK⟩ := guard_some_elim hexecK
  have ⟨hdisjBP, hexecK⟩ := guard_some_elim hexecK
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, ExternSpec.aligned8, ExternSpec.noWrapWords, ExternSpec.disjointWords, beq_iff_eq] at hdom hals hnos hdisjBP
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hexecK
  obtain ⟨mem1, hloop, rfl, rfl⟩ := hexecK
  let mSz := mW.toNat; let idx0 := idxW.toNat; let rem := remW.toNat; let step2 := step2W.toNat; let twoN := twoNW.toNat
  have hmPos : 1 ≤ mSz := hdom.1.1
  have hremPos : 0 < rem := hdom.1.2.1
  have hremM : rem ≤ mSz := hdom.1.2.2.1
  have hidxPos : 2 ≤ idx0 := hdom.1.2.2.2.1
  have hpLo : 3 * (idx0 + rem * step2) ≤ twoN := by first | exact hdom.1.2.2.2.2 | exact hdom.2.2.2.2
  let buf : Array UInt64 := Array.ofFn fun i : Fin (3 * mSz + rem) => sMem.read64 (bPtr + UInt64.ofNat (8 * i.val))
  let pows : Array UInt64 := Array.ofFn fun i : Fin twoN => sMem.read64 (pPtr + UInt64.ofNat (8 * i.val))
  have hb : 0 + 3 * mSz + rem ≤ buf.size := by simp [buf]
  have hpHi : twoN ≤ pows.size := by simp [pows]
  have hloop' : ExternSpec.loopDitR4 (bPtr + UInt64.ofNat (8 * 0)) pPtr q q2 iJ iJq twoN mSz step2 idx0 rem sMem = some mem1 := by simpa using hloop
  obtain ⟨hmB, hwB, hmP, hmBOut, _, hbytesX⟩ :=
    loopDitR4_spec bPtr pPtr q q2 iJ iJq twoN mSz step2 hmPos hals.1 hals.2 (3 * mSz + rem) twoN
      hnos.1 hnos.2 hdisjBP rem 0 idx0 sMem mem1 buf pows hremM (by simp [buf]) (by simp [pows]) hb hpHi hpLo hidxPos
      (fun k hk _ => by simp [buf]) (fun k hk _ => by simp [pows]) hloop'
  obtain ⟨hparNo, hparStk, hmPar, hreadPar⟩ :=
    mkPar6 entry rfl q q2 iJ iJq step2W twoNW rfl rfl rfl rfl rfl rfl
  have hdisjBPar : DisjointRangesPL bPtr buf.size (r4PB mSz 0 rem) spCaller 6 :=
    disjointRangesPL_of_inStack (by decide) (by simp [buf]; exact hnos.1) (by omega)
      (fun i hi hp off hoff => Or.inr (hwB i hi hp off hoff)) hparStk
  have hdisjStkB : DisjointRangesPL bPtr buf.size (r4PB mSz 0 rem) (core0.readReg .rsp - 48) 7 := by
    rw [entry.rsp]; exact disjointRangesPL_of_inStack (by decide) (by simp [buf]; exact hnos.1)
      (by rw [hR56]; have := spCaller.toNat_lt; omega) (fun i hi hp off hoff => Or.inr (hwB i hi hp off hoff)) hstk56Off
  have hdisjStkP : DisjointRangesPL pPtr pows.size (ditPP twoN idx0 step2 rem) (core0.readReg .rsp - 48) 6 := by
    rw [entry.rsp]; exact disjointRangesPL_of_inStack (by decide) (by simp [pows]; exact hnos.2)
      (by rw [hR56]; have := spCaller.toNat_lt; omega) (fun i hi hp off hoff => Or.inl (hmP.readable i hi hp off hoff)) hstk48
  have hdisjStkPar : DisjointRanges (core0.readReg .rsp - 48) 6 spCaller 6 := by
    rw [entry.rsp]; left; rw [hR56]; have := entry.spLow; omega
  have hPB : ∀ t < rem, r4PB mSz 0 rem (0 + t) ∧ r4PB mSz 0 rem (0 + t + mSz) ∧
      r4PB mSz 0 rem (0 + t + mSz + mSz) ∧ r4PB mSz 0 rem (0 + t + mSz + mSz + mSz) := fun t ht =>
    ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨t, ht, Or.inr (Or.inr (Or.inr rfl))⟩⟩
  have hPP : ∀ t < rem, let i := idx0 + t * step2
      ditPP twoN idx0 step2 rem (twoN - i) ∧ ditPP twoN idx0 step2 rem (twoN - i + 1) ∧
      ditPP twoN idx0 step2 rem (twoN - (i + i)) ∧ ditPP twoN idx0 step2 rem (twoN - (i + i) + 1) ∧
      ditPP twoN idx0 step2 rem (twoN - (i + i + i)) ∧ ditPP twoN idx0 step2 rem (twoN - (i + i + i) + 1) := fun t ht =>
    ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr (Or.inl rfl))⟩,
     ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩,
     ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩⟩
  have hres : ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      SafeSteps Runtime.rejecting cs steps (holes0)
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧ CalleeSavedPreserved core0 coreF ∧
      MemArrayS coreF.memory bPtr (NttFast.ditInvR4Inner q q2 iJ iJq buf pows twoN mSz 0 idx0 step2 rem hb hpHi hpLo hidxPos) (r4PB mSz 0 rem) ∧
      coreF.memory.readable = core0.memory.readable ∧ coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRangeP bPtr buf.size (r4PB mSz 0 rem) addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
    first
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dit_r4_scalar_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr pPtr spCaller q q2 iJ iJq buf pows twoN mSz 0 idx0 step2 rem hmPos hb hpHi hpLo hidxPos hPB hPP
          (by simp [buf, pows]; exact hdisjBP) hdisjBPar
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmB)
          (memWritableP_lift_core0 entry.memWrite entry.inside hwB)
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmP)
          hmPar (mkReadDataP hmB.readable) (mkReadDataP hmP.readable) hreadPar
          (mkFramesDisjP hwB) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).2 rfl (by decide)])
          ((entry.regArg 1 .rsi pPtr rfl rfl).2 rfl (by decide))
          (by simp [mSz, UInt64.ofNat_toNat]; exact (entry.regArg 2 .rdx mW rfl rfl).2 rfl (by decide))
          (by simp [idx0, UInt64.ofNat_toNat]; exact (entry.regArg 3 .rcx idxW rfl rfl).2 rfl (by decide))
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 4 .r8 remW rfl rfl).2 rfl (by decide))
          (entry.r9ParPtr rfl) hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStkB hdisjStkP hdisjStkPar
          (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
    | (obtain ⟨steps, holesF, coreF, _, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩ :=
        ixmpKernel_dit_r4_avx512_safeSteps hblk Runtime.rejecting (holes0) frame rest core0
          bPtr pPtr spCaller q q2 iJ iJq buf pows twoN mSz 0 idx0 step2 rem hmPos hremM hb hpHi hpLo hidxPos hPB hPP hdom.2
          (by simp [buf, pows]; exact hdisjBP) hdisjBPar
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmB)
          (memWritableP_lift_core0 entry.memWrite entry.inside hwB)
          (memArrayP_lift_core0 entry.memWrite entry.inside hstk8 hmP)
          hmPar (mkReadDataP hmB.readable) (mkReadDataP hmP.readable) hreadPar
          (mkFramesDisjP hwB) entry.stkFrames
          (by simp [(entry.regArg 0 .rdi bPtr rfl rfl).2 rfl (by decide)])
          ((entry.regArg 1 .rsi pPtr rfl rfl).2 rfl (by decide))
          (by simp [mSz, UInt64.ofNat_toNat]; exact (entry.regArg 2 .rdx mW rfl rfl).2 rfl (by decide))
          (by simp [idx0, UInt64.ofNat_toNat]; exact (entry.regArg 3 .rcx idxW rfl rfl).2 rfl (by decide))
          (by simp [rem, UInt64.ofNat_toNat]; exact (entry.regArg 4 .r8 remW rfl rfl).2 rfl (by decide))
          (entry.r9ParPtr rfl) hrspLo hrspAl hrspNo entry.stkRead hwStk hdisjStkB hdisjStkP hdisjStkPar
          (by rw [entry.slot, entry.rsp]) entry.retVal entry.retHole entry.csSnap
       exact ⟨steps, holesF, coreF, hst, hrsp, hcs, hm', hr, hw, hs, ho⟩)
  obtain ⟨steps, holesF, coreF, hstepsK, hrspF, hcsF, hmB', hrF, hwF, hsubF, houtF⟩ := hres
  refine ⟨steps, holesF, coreF, hstepsK, {
    rsp := by rw [hrspF, entry.rsp]; exact UInt64.sub_add_cancel spCaller 8
    cs := hcsF
    readable := hrF
    writable := hwF
    holesSub := hsubF
    inside := ?_
    bytesOut := ?_
    retReg := fun _ _ _ _ hv => by simp at hv
  }⟩
  · refine inside_of_inRangeP_eq (len := buf.size) (P := r4PB mSz 0 rem) (by simp [buf]; exact hnos.1)
      entry.inside hperms (by rw [hrF, entry.memWrite]; rfl) (by rw [hwF, entry.memWrite]; rfl)
      (fun i hi hpi => by
        rw [hmB'.matchesLimbs i (by rw [NttFast.ditInvR4Inner_size]; exact hi) hpi,
            hmBOut.matchesLimbs i (by rw [NttFast.ditInvR4Inner_size]; exact hi) hpi])
      hbytesX
      (fun x hx hnot56 => by
        rw [houtF x (fun hc => Or.elim hc (fun h => hx h) (fun h => hnotInStk48 hnot56 h))]
        exact hcore0BytesOut x hnot56) hstk56
  · intro x hwf hnot56
    rw [houtF x (fun hc => Or.elim hc (fun h => hnotInRangeP hwB hwf h) (fun h => hnotInStk48 hnot56 h))]
    exact hcore0BytesOut x hnot56

/-! ## 5. Unconditional `ExternContractsOk` for `ExternSpec.defaultEnv` -/

/-- Every certified `IxMP` blob resolved by `ExternSpec.defaultEnv p.externs`
satisfies `SafeStepsExternContract` unconditionally (zero assumptions). -/
theorem defaultEnv_contracts_ok (p : Xv.LProgram) :
    ExternContractsOk p (ExternSpec.defaultEnv p.externs) := by
  intro id blob op hget hop
  rw [ExternSpec.defaultEnv, ExternSpec.ExternEnv.ofBlobs, hget] at hop
  change ExternSpec.lookupIxmpOp blob = some op at hop
  unfold ExternSpec.lookupIxmpOp at hop
  by_cases h0 : (blob == blobAddN) = true
  · simp only [h0, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h0; subst heq; cases hop; exact contract_add_n
  rw [Bool.eq_false_iff.mpr h0] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  by_cases h1 : (blob == blobSubN) = true
  · simp only [h1, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h1; subst heq; cases hop; exact contract_sub_n
  rw [Bool.eq_false_iff.mpr h1] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  by_cases h2 : (blob == blobAddMul1Adx) = true
  · simp only [h2, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h2; subst heq; cases hop; exact contract_addmul1_adx
  rw [Bool.eq_false_iff.mpr h2] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  by_cases h3 : (blob == blobAddMul2Adx) = true
  · simp only [h3, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h3; subst heq; cases hop; exact contract_addmul2_adx
  rw [Bool.eq_false_iff.mpr h3] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  by_cases h4 : (blob == blobPointwiseMulScalar) = true
  · simp only [h4, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h4; subst heq; cases hop; exact contract_pointwise_mul_scalar
  rw [Bool.eq_false_iff.mpr h4] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  by_cases h5 : (blob == blobPointwiseSqrScalar) = true
  · simp only [h5, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h5; subst heq; cases hop; exact contract_pointwise_sqr_scalar
  rw [Bool.eq_false_iff.mpr h5] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  by_cases h6 : (blob == blobDifLast2Scalar) = true
  · simp only [h6, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h6; subst heq; cases hop; exact contract_dif_last2_scalar
  rw [Bool.eq_false_iff.mpr h6] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  by_cases h7 : (blob == blobDitFirst2Scalar) = true
  · simp only [h7, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h7; subst heq; cases hop; exact contract_dit_first2_scalar
  rw [Bool.eq_false_iff.mpr h7] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  by_cases h8 : (blob == blobDifR4Scalar) = true
  · simp only [h8, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h8; subst heq; cases hop; exact contract_dif_r4_scalar
  rw [Bool.eq_false_iff.mpr h8] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  by_cases h9 : (blob == blobDitR4Scalar) = true
  · simp only [h9, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h9; subst heq; cases hop; exact contract_dit_r4_scalar
  rw [Bool.eq_false_iff.mpr h9] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  by_cases h10 : (blob == blobPointwiseMulAvx512) = true
  · simp only [h10, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h10; subst heq; cases hop; exact contract_pointwise_mul_avx512
  rw [Bool.eq_false_iff.mpr h10] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  by_cases h11 : (blob == blobPointwiseSqrAvx512) = true
  · simp only [h11, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h11; subst heq; cases hop; exact contract_pointwise_sqr_avx512
  rw [Bool.eq_false_iff.mpr h11] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  by_cases h12 : (blob == blobDifLast2Avx512) = true
  · simp only [h12, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h12; subst heq; cases hop; exact contract_dif_last2_avx512
  rw [Bool.eq_false_iff.mpr h12] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  by_cases h13 : (blob == blobDitFirst2Avx512) = true
  · simp only [h13, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h13; subst heq; cases hop; exact contract_dit_first2_avx512
  rw [Bool.eq_false_iff.mpr h13] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  by_cases h14 : (blob == blobDifR4Avx512) = true
  · simp only [h14, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h14; subst heq; cases hop; exact contract_dif_r4_avx512
  rw [Bool.eq_false_iff.mpr h14] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  by_cases h15 : (blob == blobDitR4Avx512) = true
  · simp only [h15, ↓reduceIte] at hop; have heq := beq_iff_eq.mp h15; subst heq; cases hop; exact contract_dit_r4_avx512
  rw [Bool.eq_false_iff.mpr h15] at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  cases hop

end IxCC.X86.IxMP.ExternContracts
