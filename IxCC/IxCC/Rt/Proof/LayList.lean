import IxCC.Rt.Proof.Alloc
import IxCC.Rt.Proof.CxInit
import IxCC.Own.Proof.Immortal
import IxCC.Backend.Proof.Driver
import IxCC.X86.Exe.Bytes.Proof.Cells

/-! # `X86.Exe.Bytes.layList` establishes `Rt.Proof.HeapAt`

Connects the standard-input shell's cell builder (`X86.Exe.Bytes.layList`,
`X86/Exe/Bytes.lean`) to the runtime lowering's immortal heap invariant
(`Rt.Proof.HeapAt`), value relation (`Rt.Proof.ValRel`), and Own denotation
(`Own.Proof.Den`):

* `layList_congr_inLir`: two byte maps agreeing on `D.inLir` (`[D.region + 16,
  D.region + D.size)`) give the same `layList` verdict, the same head word, and
  output byte maps agreeing on `D.inLir`.
* `layList_heapAt`: given `InitPost` after `cx_init` and `CtorOk` entries for
  `List.nil` (tag 0, arity 0, fieldless) and `List.cons` (tag 1, arity 2, boxed),
  whenever `layList D mem'.bytes bs = some (bytes', w)`, there exist an immortal
  `Own.Heap`, placement `Pw`, and `Own.RVal` denoting `firByteList nilInfo consInfo bs`
  related to `w` under `HeapAt` on `⟨bytes', mem'.readable, mem'.writable⟩`, and
  `bytes'` preserves the stack budget word at `D.ctx - 48`. -/

set_option autoImplicit false

namespace IxCC.Rt.Proof

open IxCC.X86 (Memory Word Driver)
open IxCC.X86.Exe.Bytes (consHeader byteWord nilWord writeCells layList
  writeCells_nil writeCells_cons writeCells_snoc writeCells_addr writeCells_head
  writeCells_outside write_bytes_perm write_bytes_congr)
open IxCC.Rt.Lower (Tables)

/-! ## Canonical Fir byte list -/

/-- Canonical Fir value of `List UInt8` over `nilInfo` and `consInfo`. -/
def firByteList (nilInfo consInfo : Fir.CtorInfo) : List UInt8 → Fir.Val
  | [] => .ctor nilInfo []
  | b :: bs => .ctor consInfo [.lit (.nat b.toNat), firByteList nilInfo consInfo bs]

/-! ## List snoc induction -/

private theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ l x, P l → P (l ++ [x])) : ∀ l, P l := by
  intro l
  have hrev : ∀ r : List α, P r.reverse := by
    intro r
    induction r with
    | nil => exact hnil
    | cons x xs ih =>
      rw [List.reverse_cons]
      exact hsnoc xs.reverse x ih
  simpa using hrev l.reverse

/-! ## Byte-store equivalences -/

private theorem write_bytes_noop {m : Memory} {a v : Word}
    (h : ∀ i < 8, m.bytes (a + UInt64.ofNat i) = (v >>> UInt64.ofNat (8 * i)).toUInt8) :
    (m.write .w64 a v).bytes = m.bytes := by
  funext x
  by_cases hx : ∃ i < 8, x = a + UInt64.ofNat i
  · obtain ⟨i, hi, rfl⟩ := hx
    have h1 := X86.Memory.writeLittle_bytes m a v (count := 8) (by omega) hi
    have h2 : (m.write .w64 a v).bytes (a + UInt64.ofNat i) =
        (v >>> UInt64.ofNat (8 * i)).toUInt8 := by
      simpa [Memory.write, X86.Width.bytes] using h1
    exact h2.trans (h i hi).symm
  · have hne : ∀ i < 8, x ≠ a + UInt64.ofNat i := fun i hi he => hx ⟨i, hi, he⟩
    exact X86.Memory.writeLittle_bytes_outside m a v x 8 hne

private theorem write_comm_bytes (m : Memory) {w₁ w₂ : X86.Width} {a₁ a₂ v₁ v₂ : Word}
    (ha₁ : a₁.toNat + w₁.bytes ≤ 2 ^ 64) (ha₂ : a₂.toNat + w₂.bytes ≤ 2 ^ 64)
    (hdisj : a₁.toNat + w₁.bytes ≤ a₂.toNat ∨ a₂.toNat + w₂.bytes ≤ a₁.toNat) :
    ((m.write w₁ a₁ v₁).write w₂ a₂ v₂).bytes = ((m.write w₂ a₂ v₂).write w₁ a₁ v₁).bytes := by
  have hw1 : w₁.bytes ≤ 8 := by cases w₁ <;> decide
  have hw2 : w₂.bytes ≤ 8 := by cases w₂ <;> decide
  funext x
  by_cases h1 : a₁.toNat ≤ x.toNat ∧ x.toNat < a₁.toNat + w₁.bytes
  · have hx2 : x.toNat < a₂.toNat ∨ a₂.toNat + w₂.bytes ≤ x.toNat := by omega
    have hL : ((m.write w₁ a₁ v₁).write w₂ a₂ v₂).bytes x = (m.write w₁ a₁ v₁).bytes x :=
      writeLittle_bytes_out hw2 ha₂ hx2
    rw [hL]
    let i := x.toNat - a₁.toNat
    have hi : i < w₁.bytes := by omega
    have hxe : x = a₁ + UInt64.ofNat i := by
      apply UInt64.toNat_inj.mp; rw [addr_toNat (by omega)]; omega
    rw [hxe]
    have hA := X86.Memory.writeLittle_bytes m a₁ v₁ hw1 hi
    have hB := X86.Memory.writeLittle_bytes (m.write w₂ a₂ v₂) a₁ v₁ hw1 hi
    exact hA.trans hB.symm
  · by_cases h2 : a₂.toNat ≤ x.toNat ∧ x.toNat < a₂.toNat + w₂.bytes
    · have hx1 : x.toNat < a₁.toNat ∨ a₁.toNat + w₁.bytes ≤ x.toNat := by omega
      have hR : ((m.write w₂ a₂ v₂).write w₁ a₁ v₁).bytes x = (m.write w₂ a₂ v₂).bytes x :=
        writeLittle_bytes_out hw1 ha₁ hx1
      rw [hR]
      let i := x.toNat - a₂.toNat
      have hi : i < w₂.bytes := by omega
      have hxe : x = a₂ + UInt64.ofNat i := by
        apply UInt64.toNat_inj.mp; rw [addr_toNat (by omega)]; omega
      rw [hxe]
      have hA := X86.Memory.writeLittle_bytes (m.write w₁ a₁ v₁) a₂ v₂ hw2 hi
      have hB := X86.Memory.writeLittle_bytes m a₂ v₂ hw2 hi
      exact hA.trans hB.symm
    · have hx1 : x.toNat < a₁.toNat ∨ a₁.toNat + w₁.bytes ≤ x.toNat := by omega
      have hx2 : x.toNat < a₂.toNat ∨ a₂.toNat + w₂.bytes ≤ x.toNat := by omega
      have hL1 : ((m.write w₁ a₁ v₁).write w₂ a₂ v₂).bytes x = (m.write w₁ a₁ v₁).bytes x :=
        writeLittle_bytes_out hw2 ha₂ hx2
      have hL2 : (m.write w₁ a₁ v₁).bytes x = m.bytes x := writeLittle_bytes_out hw1 ha₁ hx1
      have hR1 : ((m.write w₂ a₂ v₂).write w₁ a₁ v₁).bytes x = (m.write w₂ a₂ v₂).bytes x :=
        writeLittle_bytes_out hw1 ha₁ hx1
      have hR2 : (m.write w₂ a₂ v₂).bytes x = m.bytes x := writeLittle_bytes_out hw2 ha₂ hx2
      rw [hL1, hL2, hR1, hR2]

private theorem write32_pair_bytes_eq_write64 (m : Memory) {a : Word} (ha : a.toNat + 8 ≤ 2 ^ 64)
    {lo hi : Word} (hlo : lo.toNat < 2 ^ 32) (hhi : hi.toNat < 2 ^ 32) :
    ((m.write .w32 a lo).write .w32 (a + 4) hi).bytes =
      (m.write .w64 a (UInt64.ofNat (lo.toNat + 2 ^ 32 * hi.toNat))).bytes := by
  let m' : Memory := ⟨m.bytes, fun _ => true, fun _ => true⟩
  have hw := wordAt_write32_pair (m := m') (a := a) (lo := lo) (hi := hi) hlo hhi ha (fun _ _ => rfl)
  funext x
  have h1 := write_bytes_perm m (fun _ => true) (fun _ => true) .w32 a lo
  have h2 := congrFun (write_bytes_congr h1 .w32 (a + 4) hi) x
  have h3 := congrFun (write_bytes_perm m (fun _ => true) (fun _ => true) .w64 a
    (UInt64.ofNat (lo.toNat + 2 ^ 32 * hi.toNat))) x
  rw [← h2, ← h3]
  by_cases hx : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8
  · let i := x.toNat - a.toNat
    have hi8 : i < 8 := by omega
    have hxe : x = a + UInt64.ofNat i := by
      apply UInt64.toNat_inj.mp; rw [addr_toNat (by omega)]; omega
    rw [hxe, hw.bytes i hi8]
    exact (X86.Memory.writeLittle_bytes m' a (UInt64.ofNat (lo.toNat + 2 ^ 32 * hi.toNat))
      (count := 8) (by omega) hi8).symm
  · have hxout : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat := by omega
    have ha4 : (a + 4).toNat = a.toNat + 4 := add4_toNat ha
    have hL1 : ((m'.write .w32 a lo).write .w32 (a + 4) hi).bytes x = (m'.write .w32 a lo).bytes x :=
      writeLittle_bytes_out (by decide) (by rw [ha4]; simp [X86.Width.bytes]; omega)
        (by rw [ha4]; simp [X86.Width.bytes]; omega)
    have hL2 : (m'.write .w32 a lo).bytes x = m'.bytes x :=
      writeLittle_bytes_out (by decide) (by simp [X86.Width.bytes]; omega)
        (by simp [X86.Width.bytes]; omega)
    have hR : (m'.write .w64 a (UInt64.ofNat (lo.toNat + 2 ^ 32 * hi.toNat))).bytes x = m'.bytes x :=
      writeLittle_bytes_out (by decide) (by simp [X86.Width.bytes]; omega)
        (by simp [X86.Width.bytes]; omega)
    rw [hL1, hL2, hR]

/-! ## `layList` congruence on `D.inLir` -/

private theorem read64_congr_bytes {b₁ b₂ : Word → UInt8} {a : Word}
    (h : ∀ i < 8, b₁ (a + UInt64.ofNat i) = b₂ (a + UInt64.ofNat i)) :
    (⟨b₁, fun _ => true, fun _ => true⟩ : Memory).read64 a =
      (⟨b₂, fun _ => true, fun _ => true⟩ : Memory).read64 a :=
  X86.Memory.readLittle_congr ⟨b₁, fun _ => true, fun _ => true⟩
    ⟨b₂, fun _ => true, fun _ => true⟩ a 8 h

private theorem write_congr_pred {P : Word → Prop} {b₁ b₂ : Word → UInt8}
    (h : ∀ x, P x → b₁ x = b₂ x) (w : X86.Width) (a v : Word) :
    ∀ x, P x →
      ((⟨b₁, fun _ => true, fun _ => true⟩ : Memory).write w a v).bytes x =
      ((⟨b₂, fun _ => true, fun _ => true⟩ : Memory).write w a v).bytes x := by
  have hw : w.bytes ≤ 8 := by cases w <;> decide
  intro x hx
  by_cases hhit : ∃ i < w.bytes, x = a + UInt64.ofNat i
  · obtain ⟨i, hi, rfl⟩ := hhit
    have h1 := X86.Memory.writeLittle_bytes ⟨b₁, fun _ => true, fun _ => true⟩ a v hw hi
    have h2 := X86.Memory.writeLittle_bytes ⟨b₂, fun _ => true, fun _ => true⟩ a v hw hi
    exact h1.trans h2.symm
  · have hne : ∀ i < w.bytes, x ≠ a + UInt64.ofNat i := fun i hi he => hhit ⟨i, hi, he⟩
    have h1 := X86.Memory.writeLittle_bytes_outside ⟨b₁, fun _ => true, fun _ => true⟩ a v x w.bytes hne
    have h2 := X86.Memory.writeLittle_bytes_outside ⟨b₂, fun _ => true, fun _ => true⟩ a v x w.bytes hne
    exact h1.trans ((h x hx).trans h2.symm)

private theorem cellBytes_congr_pred {P : Word → Prop} {b₁ b₂ : Word → UInt8}
    (h : ∀ x, P x → b₁ x = b₂ x) (addr tail : Word) (b : UInt8) :
    ∀ x, P x → X86.Exe.Bytes.cellBytes b₁ addr tail b x = X86.Exe.Bytes.cellBytes b₂ addr tail b x := by
  unfold X86.Exe.Bytes.cellBytes
  have h1 := write_congr_pred h .w64 addr consHeader
  have h2 := write_congr_pred h1 .w64 (addr + 8) (byteWord b)
  exact write_congr_pred h2 .w64 (addr + 16) tail

private theorem writeCells_congr_pred {P : Word → Prop} :
    ∀ (l : List UInt8) {b₁ b₂ : Word → UInt8} (addr tail : Word),
      (∀ x, P x → b₁ x = b₂ x) →
      (writeCells b₁ addr tail l).2 = (writeCells b₂ addr tail l).2 ∧
      ∀ x, P x → (writeCells b₁ addr tail l).1 x = (writeCells b₂ addr tail l).1 x
  | [], _, _, _, _, h => ⟨rfl, h⟩
  | b :: rest, _, _, addr, tail, h =>
    writeCells_congr_pred rest (addr + 24) addr (cellBytes_congr_pred h addr tail b)

/-- **`layList` depends only on `D.inLir`**: two byte maps agreeing on `D.inLir`
give the same `layList` verdict, the same list word, and output byte maps agreeing
on `D.inLir`. -/
theorem layList_congr_inLir {D : Driver} {n : Nat} (hD : D.Ok n)
    {b₁ b₂ : Word → UInt8} (hag : ∀ x, D.inLir x = true → b₁ x = b₂ x) (bs : List UInt8) :
    (layList D b₁ bs = none ↔ layList D b₂ bs = none) ∧
    ∀ out₁ out₂ w₁ w₂,
      layList D b₁ bs = some (out₁, w₁) → layList D b₂ bs = some (out₂, w₂) →
      w₁ = w₂ ∧ ∀ x, D.inLir x = true → out₁ x = out₂ x := by
  have hbelow := hD.below
  have hmin := hD.minSize
  have hin : ∀ off, 16 ≤ off → off + 8 ≤ D.size.toNat → ∀ i < 8,
      D.inLir (D.region + UInt64.ofNat off + UInt64.ofNat i) = true := by
    intro off hoff1 hoff2 i hi
    simp only [Driver.inLir, Bool.and_eq_true, decide_eq_true_eq]
    have h1 : (D.region + UInt64.ofNat off).toNat = D.region.toNat + off := addr_toNat (by omega)
    have h2 : (D.region + UInt64.ofNat off + UInt64.ofNat i).toNat = D.region.toNat + off + i := by
      rw [addr_toNat (by rw [h1]; omega), h1]
    rw [h2]; omega
  have hbump : (⟨b₁, fun _ => true, fun _ => true⟩ : Memory).read64 (D.region + 24) =
      (⟨b₂, fun _ => true, fun _ => true⟩ : Memory).read64 (D.region + 24) :=
    read64_congr_bytes fun i hi => hag _ (hin 24 (by omega) (by omega) i hi)
  have hlim : (⟨b₁, fun _ => true, fun _ => true⟩ : Memory).read64 (D.region + 32) =
      (⟨b₂, fun _ => true, fun _ => true⟩ : Memory).read64 (D.region + 32) :=
    read64_congr_bytes fun i hi => hag _ (hin 32 (by omega) (by omega) i hi)
  unfold layList
  dsimp only
  rw [hbump, hlim]
  split
  · obtain ⟨hp, hbytes⟩ := writeCells_congr_pred (P := fun x => D.inLir x = true)
      bs.reverse _ nilWord hag
    refine ⟨by simp, ?_⟩
    intro out₁ out₂ w₁ w₂ h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    have haddr : (writeCells b₁ ((⟨b₂, fun _ => true, fun _ => true⟩ : Memory).read64 (D.region + 24)) nilWord bs.reverse).2.1 =
        (writeCells b₂ ((⟨b₂, fun _ => true, fun _ => true⟩ : Memory).read64 (D.region + 24)) nilWord bs.reverse).2.1 :=
      congrArg Prod.fst hp
    have hw : (writeCells b₁ ((⟨b₂, fun _ => true, fun _ => true⟩ : Memory).read64 (D.region + 24)) nilWord bs.reverse).2.2 =
        (writeCells b₂ ((⟨b₂, fun _ => true, fun _ => true⟩ : Memory).read64 (D.region + 24)) nilWord bs.reverse).2.2 :=
      congrArg Prod.snd hp
    refine ⟨hw, ?_⟩
    rw [haddr]
    exact write_congr_pred hbytes .w64 (D.region + 24) _
  · exact ⟨Iff.rfl, fun _ _ _ _ h1 => by cases h1⟩

/-! ## `allocStores` matches `cellBytes` + bump update -/

private theorem allocStores_cons_bytes (m : Memory) {ctx a : Word} {b : UInt8} {tail : Word}
    (hctx : 64 ≤ ctx.toNat) (hlo : ctx.toNat + 576 ≤ a.toNat) (ha : a.toNat + 24 < 2 ^ 63) :
    (allocStores m ctx a (a + UInt64.ofNat 24) (UInt64.ofNat (headerLow 2 0 1))
        (UInt64.ofNat immortalRc) [byteWord b, tail]).bytes =
      ((⟨X86.Exe.Bytes.cellBytes m.bytes a tail b, fun _ => true, fun _ => true⟩ : Memory).write .w64 (ctx - 40)
        (a + UInt64.ofNat 24)).bytes := by
  have h40 := ctx40_toNat hctx
  have h1 : (UInt64.ofNat (headerLow 2 0 1) : Word).toNat < 2 ^ 32 := by decide
  have h2 : (UInt64.ofNat immortalRc : Word).toNat < 2 ^ 32 := by decide
  have hhdr : UInt64.ofNat ((UInt64.ofNat (headerLow 2 0 1) : Word).toNat +
      2 ^ 32 * (UInt64.ofNat immortalRc : Word).toNat) = consHeader :=
    immortalHeader_halves (n := 2) (tag := 1) (by decide) (by decide)
  simp only [allocStores, storeFields, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one]
  let m0 := m.write .w64 (ctx - 40) (a + UInt64.ofNat 24)
  have hstep1 : ((m0.write .w32 a (UInt64.ofNat (headerLow 2 0 1))).write .w32 (a + 4)
      (UInt64.ofNat immortalRc)).bytes = (m0.write .w64 a consHeader).bytes := by
    rw [write32_pair_bytes_eq_write64 m0 (by omega) h1 h2, hhdr]
  have hstep2 : (((m0.write .w32 a (UInt64.ofNat (headerLow 2 0 1))).write .w32 (a + 4)
      (UInt64.ofNat immortalRc)).write .w64 (a + UInt64.ofNat 8) (byteWord b)).bytes =
      ((m0.write .w64 a consHeader).write .w64 (a + 8) (byteWord b)).bytes :=
    write_bytes_congr hstep1 .w64 (a + 8) (byteWord b)
  have hstep3 : ((((m0.write .w32 a (UInt64.ofNat (headerLow 2 0 1))).write .w32 (a + 4)
      (UInt64.ofNat immortalRc)).write .w64 (a + UInt64.ofNat 8) (byteWord b)).write .w64
      (a + UInt64.ofNat 16) tail).bytes =
      (((m0.write .w64 a consHeader).write .w64 (a + 8) (byteWord b)).write .w64 (a + 16) tail).bytes :=
    write_bytes_congr hstep2 .w64 (a + 16) tail
  rw [hstep3]
  have ha8 : (a + 8).toNat = a.toNat + 8 := by
    rw [show (8 : Word) = UInt64.ofNat 8 from rfl]; exact addr_toNat (by omega)
  have ha16 : (a + 16).toNat = a.toNat + 16 := by
    rw [show (16 : Word) = UInt64.ofNat 16 from rfl]; exact addr_toNat (by omega)
  have hc1 : (m0.write .w64 a consHeader).bytes =
      ((m.write .w64 a consHeader).write .w64 (ctx - 40) (a + UInt64.ofNat 24)).bytes :=
    write_comm_bytes m (by rw [h40]; simp [X86.Width.bytes]; omega)
      (by simp [X86.Width.bytes]; omega) (by rw [h40]; simp [X86.Width.bytes]; omega)
  have hc2 : ((m0.write .w64 a consHeader).write .w64 (a + 8) (byteWord b)).bytes =
      (((m.write .w64 a consHeader).write .w64 (a + 8) (byteWord b)).write .w64 (ctx - 40)
        (a + UInt64.ofNat 24)).bytes := by
    rw [write_bytes_congr hc1 .w64 (a + 8) (byteWord b)]
    exact write_comm_bytes (m.write .w64 a consHeader) (by rw [h40]; simp [X86.Width.bytes]; omega)
      (by rw [ha8]; simp [X86.Width.bytes]; omega) (by rw [h40, ha8]; simp [X86.Width.bytes]; omega)
  have hc3 : (((m0.write .w64 a consHeader).write .w64 (a + 8) (byteWord b)).write .w64 (a + 16) tail).bytes =
      ((((m.write .w64 a consHeader).write .w64 (a + 8) (byteWord b)).write .w64 (a + 16) tail).write .w64
        (ctx - 40) (a + UInt64.ofNat 24)).bytes := by
    rw [write_bytes_congr hc2 .w64 (a + 16) tail]
    exact write_comm_bytes ((m.write .w64 a consHeader).write .w64 (a + 8) (byteWord b))
      (by rw [h40]; simp [X86.Width.bytes]; omega)
      (by rw [ha16]; simp [X86.Width.bytes]; omega) (by rw [h40, ha16]; simp [X86.Width.bytes]; omega)
  rw [hc3]
  have hp1 := write_bytes_perm m (fun _ => true) (fun _ => true) .w64 a consHeader
  have hp2 := write_bytes_congr hp1 .w64 (a + 8) (byteWord b)
  have hp3 := write_bytes_congr hp2 .w64 (a + 16) tail
  exact (write_bytes_congr hp3 .w64 (ctx - 40) (a + UInt64.ofNat 24)).symm

/-! ## Inductive cell-building invariant -/

/-- The heap invariant after writing `l` bytes (last byte first) from `bump0` with
bump pointer updated to `bump0 + 24 * l.length`. -/
private theorem writeCells_heapAt {T : Tables} {nilInfo consInfo : Fir.CtorInfo}
    (hNilOk : CtorOk T nilInfo) (hNilTag : nilInfo.tag = 0) (hNilFl : nilInfo.fieldless = true)
    (hConsOk : CtorOk T consInfo) (hConsTag : consInfo.tag = 1)
    (hConsAr : consInfo.arity = 2) (hConsFl : consInfo.fieldless = false)
    {ctx bump0 limit : Word} {mem' : Memory}
    (hHeap0 : HeapAt T [] {} ctx mem' bump0 limit) :
    ∀ (l : List UInt8), bump0.toNat + 24 * l.length ≤ limit.toNat →
      ∃ (H : Own.Heap) (Pw : List Word) (v : Own.RVal) (m : Memory),
        H.immortalOk = true ∧
        Own.Proof.Den H v (firByteList nilInfo consInfo l.reverse) ∧
        ValRel T Pw v (writeCells mem'.bytes bump0 nilWord l).2.2 ∧
        m.readable = mem'.readable ∧ m.writable = mem'.writable ∧
        m.bytes = ((⟨(writeCells mem'.bytes bump0 nilWord l).1, fun _ => true, fun _ => true⟩ : Memory).write .w64
          (ctx - 40) (bump0 + UInt64.ofNat (24 * l.length))).bytes ∧
        HeapAt T Pw H ctx m (bump0 + UInt64.ofNat (24 * l.length)) limit := by
  refine list_snoc_ind ?_ ?_
  · intro _
    have hnoop : ((⟨mem'.bytes, fun _ => true, fun _ => true⟩ : Memory).write .w64 (ctx - 40)
        (bump0 + UInt64.ofNat 0)).bytes = mem'.bytes := by
      rw [show (UInt64.ofNat 0 : Word) = 0 from rfl, UInt64.add_zero]
      exact write_bytes_noop hHeap0.bumpWord.bytes
    refine ⟨{}, [], .ctor0 nilInfo, mem', rfl, Own.Proof.den_ctor0 {} nilInfo, ?_, rfl, rfl,
      hnoop.symm, by simpa using hHeap0⟩
    refine ⟨?_, hNilOk, hNilFl⟩
    simp [writeCells_nil, nilWord, ctor0Word, hNilTag]
  · intro l b ih hfit
    have hfitL : bump0.toNat + 24 * l.length ≤ limit.toNat := by simp at hfit; omega
    obtain ⟨H, Pw, v, m, hImm, hDen, hVal, hr, hw, hmb, hHeap⟩ := ih hfitL
    let bumpL : Word := bump0 + UInt64.ofNat (24 * l.length)
    have hlimLt := hHeap0.limitLt
    have hstart := hHeap0.start
    have hctx := hHeap0.ctxLo
    have hbumpL_toNat : bumpL.toNat = bump0.toNat + 24 * l.length := addr_toNat (by omega)
    have hstepFit : bumpL.toNat + cellSize 2 ≤ limit.toNat := by
      simp only [cellSize, hbumpL_toNat] at hfit ⊢; simp at hfit; omega
    have hbyteRel : ValRelStr T Pw (.lit (.nat b.toNat)) (byteWord b) := by
      have hlt : b.toNat < natLimit := by have := b.toNat_lt; unfold natLimit; omega
      simp [ValRelStr, ValRelG, natWord, byteWord, hlt]
    have hlistRel : ListRel (ValRelStr T Pw) [.lit (.nat b.toNat), v]
        [byteWord b, (writeCells mem'.bytes bump0 nilWord l).2.2] :=
      .cons hbyteRel (.cons hVal.toStr .nil)
    have hdens : Sem.Forall2 (Own.Proof.Den H) [.lit (.nat b.toNat), v]
        [.lit (.nat b.toNat), firByteList nilInfo consInfo l.reverse] :=
      .cons (Own.Proof.den_lit H (.nat b.toNat)) (.cons hDen .nil)
    have hHeap' := alloc_mem hHeap hConsOk hConsFl (by simp [hConsAr]) (by simp [maxFields]) hlistRel hstepFit
    rw [hConsTag] at hHeap'
    let body : Own.Body := { ctor := consInfo, fields := [.lit (.nat b.toNat), v] }
    let H' := (H.alloc .immortal body).2
    let m' := allocStores m ctx bumpL (bumpL + UInt64.ofNat (cellSize 2))
      (UInt64.ofNat (headerLow 2 0 1)) (UInt64.ofNat immortalRc)
      [byteWord b, (writeCells mem'.bytes bump0 nilWord l).2.2]
    have hbumpNext : bumpL + UInt64.ofNat (cellSize 2) = bump0 + UInt64.ofNat (24 * (l ++ [b]).length) := by
      simp only [bumpL, cellSize, List.length_append, List.length_singleton]
      rw [UInt64.add_assoc, ← UInt64.ofNat_add]
      exact congrArg (bump0 + UInt64.ofNat ·) (by omega)
    have hwcAddr : (writeCells mem'.bytes bump0 nilWord l).2.1 = bumpL := writeCells_addr l _ _ _
    have hsnoc := writeCells_snoc l mem'.bytes bump0 nilWord b
    have hbytes' : m'.bytes =
        ((⟨(writeCells mem'.bytes bump0 nilWord (l ++ [b])).1, fun _ => true, fun _ => true⟩ : Memory).write .w64
          (ctx - 40) (bump0 + UInt64.ofNat (24 * (l ++ [b]).length))).bytes := by
      have hcs2 : cellSize 2 = 24 := rfl
      have hcell : m'.bytes =
          ((⟨X86.Exe.Bytes.cellBytes m.bytes bumpL (writeCells mem'.bytes bump0 nilWord l).2.2 b,
              fun _ => true, fun _ => true⟩ : Memory).write .w64 (ctx - 40)
            (bumpL + UInt64.ofNat 24)).bytes :=
        allocStores_cons_bytes m hctx (by omega) (by omega)
      rw [hcell, hsnoc, hwcAddr]
      show ((⟨X86.Exe.Bytes.cellBytes m.bytes bumpL (writeCells mem'.bytes bump0 nilWord l).2.2 b,
          fun _ => true, fun _ => true⟩ : Memory).write .w64 (ctx - 40)
        (bumpL + UInt64.ofNat 24)).bytes = _
      have hcellEq :
          ((⟨X86.Exe.Bytes.cellBytes m.bytes bumpL (writeCells mem'.bytes bump0 nilWord l).2.2 b,
              fun _ => true, fun _ => true⟩ : Memory).write .w64 (ctx - 40)
            (bumpL + UInt64.ofNat 24)).bytes =
          ((⟨X86.Exe.Bytes.cellBytes (writeCells mem'.bytes bump0 nilWord l).1 bumpL
              (writeCells mem'.bytes bump0 nilWord l).2.2 b,
              fun _ => true, fun _ => true⟩ : Memory).write .w64 (ctx - 40)
            (bumpL + UInt64.ofNat 24)).bytes := by
        funext x
        have h40 := ctx40_toNat hctx
        by_cases hx : (ctx - 40).toNat ≤ x.toNat ∧ x.toNat < (ctx - 40).toNat + 8
        · let i := x.toNat - (ctx - 40).toNat
          have hi8 : i < 8 := by omega
          have hxe : x = (ctx - 40) + UInt64.ofNat i := by
            apply UInt64.toNat_inj.mp; rw [addr_toNat (by omega)]; omega
          rw [hxe]
          have hA := X86.Memory.writeLittle_bytes
            ⟨X86.Exe.Bytes.cellBytes m.bytes bumpL (writeCells mem'.bytes bump0 nilWord l).2.2 b,
              fun _ => true, fun _ => true⟩ (ctx - 40) (bumpL + UInt64.ofNat 24) (count := 8) (by omega) hi8
          have hB := X86.Memory.writeLittle_bytes
            ⟨X86.Exe.Bytes.cellBytes (writeCells mem'.bytes bump0 nilWord l).1 bumpL
              (writeCells mem'.bytes bump0 nilWord l).2.2 b,
              fun _ => true, fun _ => true⟩ (ctx - 40) (bumpL + UInt64.ofNat 24) (count := 8) (by omega) hi8
          exact hA.trans hB.symm
        · have hxout : x.toNat < (ctx - 40).toNat ∨ (ctx - 40).toNat + 8 ≤ x.toNat := by omega
          have hL : ((⟨X86.Exe.Bytes.cellBytes m.bytes bumpL (writeCells mem'.bytes bump0 nilWord l).2.2 b,
              fun _ => true, fun _ => true⟩ : Memory).write .w64 (ctx - 40)
            (bumpL + UInt64.ofNat 24)).bytes x =
              X86.Exe.Bytes.cellBytes m.bytes bumpL (writeCells mem'.bytes bump0 nilWord l).2.2 b x :=
            writeLittle_bytes_out (by decide) (by rw [h40]; simp [X86.Width.bytes]; omega)
              (by rw [h40]; simp [X86.Width.bytes]; omega)
          have hR : ((⟨X86.Exe.Bytes.cellBytes (writeCells mem'.bytes bump0 nilWord l).1 bumpL
              (writeCells mem'.bytes bump0 nilWord l).2.2 b,
              fun _ => true, fun _ => true⟩ : Memory).write .w64 (ctx - 40)
            (bumpL + UInt64.ofNat 24)).bytes x =
              X86.Exe.Bytes.cellBytes (writeCells mem'.bytes bump0 nilWord l).1 bumpL
                (writeCells mem'.bytes bump0 nilWord l).2.2 b x :=
            writeLittle_bytes_out (by decide) (by rw [h40]; simp [X86.Width.bytes]; omega)
              (by rw [h40]; simp [X86.Width.bytes]; omega)
          rw [hL, hR]
          exact cellBytes_congr_pred (P := fun y => y.toNat < (ctx - 40).toNat ∨ (ctx - 40).toNat + 8 ≤ y.toNat)
            (fun y hy => by
              rw [hmb]
              exact writeLittle_bytes_out (by decide) (by rw [h40]; simp [X86.Width.bytes]; omega) hy)
            bumpL (writeCells mem'.bytes bump0 nilWord l).2.2 b x hxout
      rw [hcellEq]
      exact congrArg (fun u => ((⟨X86.Exe.Bytes.cellBytes (writeCells mem'.bytes bump0 nilWord l).1 bumpL
        (writeCells mem'.bytes bump0 nilWord l).2.2 b, fun _ => true, fun _ => true⟩ : Memory).write
        .w64 (ctx - 40) u).bytes) hbumpNext
    refine ⟨H', Pw ++ [bumpL], .loc H.size, m', ?_, ?_, ?_, ?_, ?_, hbytes', ?_⟩
    · exact Own.Proof.immortalOk_alloc hImm hdens (by simp [hConsAr]) hConsFl
    · simpa [List.reverse_append, firByteList, H', body, Own.Proof.alloc_fst] using
        Own.Proof.den_alloc .immortal H consInfo hdens
    · rw [hsnoc, hwcAddr]
      show (Pw ++ [bumpL])[H.size]? = some bumpL
      have hlen : Pw.length = H.size := hHeap.len
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      rfl
    · simpa [m', allocStores_readable] using hr
    · simpa [m', allocStores_writable] using hw
    · rw [← hbumpNext]
      exact hHeap'

/-! ## Main theorem: `layList_heapAt` -/

/-- **`X86.Exe.Bytes.layList` establishes `Rt.Proof.HeapAt` and preserves the budget word**:
starting from `InitPost` after `cx_init`, whenever `layList D mem'.bytes bs = some (bytes', w)`
and `List.nil` / `List.cons` have the standard tags (`0` fieldless, `1` arity-2 boxed) in `T`,
there exist an immortal heap `H`, placement `Pw`, and `Own.RVal` `v` denoting `firByteList ... bs`
related to `w` under `HeapAt` on `⟨bytes', mem'.readable, mem'.writable⟩`. -/
theorem layList_heapAt {T : Tables} {nilInfo consInfo : Fir.CtorInfo}
    (hNilOk : CtorOk T nilInfo) (hNilTag : nilInfo.tag = 0) (hNilFl : nilInfo.fieldless = true)
    (hConsOk : CtorOk T consInfo) (hConsTag : consInfo.tag = 1)
    (hConsAr : consInfo.arity = 2) (hConsFl : consInfo.fieldless = false)
    {D : Driver} {n : Nat} (hD : D.Ok n)
    {mem' : Memory} (hpost : InitPost D.ctx D.budget D.lirMem mem')
    {bs : List UInt8} {bytes' : Word → UInt8} {w : Word}
    (hlay : layList D mem'.bytes bs = some (bytes', w)) :
    ∃ (H : Own.Heap) (Pw : List Word) (v : Own.RVal) (bump' limit : Word),
      let mem'' : Memory := ⟨bytes', mem'.readable, mem'.writable⟩
      H.immortalOk = true ∧
      Own.Proof.Den H v (firByteList nilInfo consInfo bs) ∧
      ValRel T Pw v w ∧
      HeapAt T Pw H D.ctx mem'' bump' limit ∧
      ∀ i < 8, bytes' (D.ctx - 48 + UInt64.ofNat i) = (D.budget >>> UInt64.ofNat (8 * i)).toUInt8 := by
  obtain ⟨bump0, limit, hHeap0⟩ := hpost.heap T
  have hctx := hD.ctx_toNat
  have hbelow := hD.below
  have hreg24 : D.region + 24 = D.ctx - 40 := by
    apply UInt64.toNat_inj.mp
    rw [show (24 : Word) = UInt64.ofNat 24 from rfl, addr_toNat (by omega),
      ctx40_toNat (ctx := D.ctx) (by omega), hctx]; omega
  have hreg32 : D.region + 32 = D.ctx - 32 := by
    apply UInt64.toNat_inj.mp
    rw [show (32 : Word) = UInt64.ofNat 32 from rfl, addr_toNat (by omega),
      ctx_sub_toNat (ctx := D.ctx) (k := 32) (by omega) (by omega), hctx]; omega
  have hread24 : (⟨mem'.bytes, fun _ => true, fun _ => true⟩ : Memory).read64 (D.region + 24) = bump0 := by
    rw [hreg24]
    have hr := hHeap0.bumpWord.read64
    rw [read?_ok (fun i hi => hHeap0.bumpWord.readable i (by simpa [X86.Width.bytes] using hi))] at hr
    have hr' : mem'.read .w64 (D.ctx - 40) = bump0 := Except.ok.inj hr
    exact (X86.Memory.readLittle_congr ⟨mem'.bytes, fun _ => true, fun _ => true⟩ mem' (D.ctx - 40) 8
      fun _ _ => rfl).trans hr'
  have hread32 : (⟨mem'.bytes, fun _ => true, fun _ => true⟩ : Memory).read64 (D.region + 32) = limit := by
    rw [hreg32]
    have hr := hHeap0.limitWord.read64
    rw [read?_ok (fun i hi => hHeap0.limitWord.readable i (by simpa [X86.Width.bytes] using hi))] at hr
    have hr' : mem'.read .w64 (D.ctx - 32) = limit := Except.ok.inj hr
    exact (X86.Memory.readLittle_congr ⟨mem'.bytes, fun _ => true, fun _ => true⟩ mem' (D.ctx - 32) 8
      fun _ _ => rfl).trans hr'
  unfold layList at hlay
  dsimp only at hlay
  rw [hread24, hread32] at hlay
  split at hlay
  · rename_i hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hlay
    obtain ⟨rfl, rfl⟩ := hlay
    have hfit : bump0.toNat + 24 * bs.reverse.length ≤ limit.toNat := by
      simp only [List.length_reverse]; omega
    obtain ⟨H, Pw, v, m, hImm, hDen, hVal, hr, hw, hmb, hHeap⟩ :=
      writeCells_heapAt hNilOk hNilTag hNilFl hConsOk hConsTag hConsAr hConsFl hHeap0 bs.reverse hfit
    have hmEq : m = ⟨((⟨(writeCells mem'.bytes bump0 nilWord bs.reverse).1,
        fun _ => true, fun _ => true⟩ : Memory).write .w64 (D.region + 24)
        (writeCells mem'.bytes bump0 nilWord bs.reverse).2.1).bytes,
        mem'.readable, mem'.writable⟩ := by
      cases m with
      | mk mb mr mw =>
        simp only at hr hw hmb
        subst hr hw
        congr 1
        rw [hmb, hreg24, writeCells_addr]
    refine ⟨H, Pw, v, bump0 + UInt64.ofNat (24 * bs.reverse.length), limit, hImm,
      by simpa using hDen, hVal, by rw [← hmEq]; exact hHeap, ?_⟩
    intro i hi
    have h48 := hD.ctx48_addr hi
    have h40 := ctx40_toNat (ctx := D.ctx) (by omega)
    have hstart := hHeap0.start
    have hlimLt := hHeap0.limitLt
    have h1 : ((⟨(writeCells mem'.bytes bump0 nilWord bs.reverse).1,
        fun _ => true, fun _ => true⟩ : Memory).write .w64 (D.region + 24)
        (writeCells mem'.bytes bump0 nilWord bs.reverse).2.1).bytes (D.ctx - 48 + UInt64.ofNat i) =
        (writeCells mem'.bytes bump0 nilWord bs.reverse).1 (D.ctx - 48 + UInt64.ofNat i) :=
      writeLittle_bytes_out (by decide)
        (by rw [hreg24, h40]; simp [X86.Width.bytes]; omega)
        (by rw [hreg24, h40, h48]; simp [X86.Width.bytes]; omega)
    rw [h1]
    have h2 : (writeCells mem'.bytes bump0 nilWord bs.reverse).1 (D.ctx - 48 + UInt64.ofNat i) =
        mem'.bytes (D.ctx - 48 + UInt64.ofNat i) :=
      writeCells_outside bs.reverse mem'.bytes bump0 nilWord (D.ctx - 48 + UInt64.ofNat i) fun j hj he => by
        have := congrArg UInt64.toNat he
        rw [h48, addr_toNat (by omega)] at this
        omega
    rw [h2]
    exact hpost.budget.bytes i hi
  · cases hlay

end IxCC.Rt.Proof
