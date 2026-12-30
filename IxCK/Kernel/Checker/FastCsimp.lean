module

public import IxCK.Kernel.Env.KeyTrie
public import IxCK.Kernel.Checker.SubstFast
public import IxCK.Kernel.Checker.EqFast

@[expose] public section

/-!
# Proved Lean-C `@[csimp]` Fast Paths for `KeyTrie`, `SubstFast`, and `EqFast`

Kept outside `IxCC`'s `proof_only` `«ix-ck»` closure so `IxCC`'s trust ledger
sees zero `@[csimp]` theorems in proof-only modules, while `IxCK.Kernel.Env.Indexed`
and all downstream `CoreFast`/`Native`/`ConIx` execution modules get every O(1)
fast path (`addrBeqFast`, `Key.beqPtr`, `Expr.bvarBRaw`, `Expr.fvarBRaw`,
`Expr.hasLP`, `exprMetaFOFast`, `abstract1GoFOFast`, `abstractRangeGoFOFast`, `exprEqFOFast`).
Every theorem depends exclusively on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Kernel

/-! ## `KeyTrie` `@[csimp]`s -/

private theorem uint8ListEq_eq_dec : ∀ (xs ys : List UInt8), uint8ListEq xs ys = decide (xs = ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [uint8ListEq, uint8ListEq_eq_dec xs ys]
    by_cases hxy : x = y
    · subst hxy
      have hr : Nat.beq x.toNat x.toNat = true := Nat.beq_refl _
      simp only [hr, Bool.true_and]
      by_cases hxs : xs = ys <;> simp [hxs]
    · have hne : x.toNat ≠ y.toNat := fun h => hxy (UInt8.toNat_inj.mp h)
      have hf : Nat.beq x.toNat y.toNat = false := by
        cases h : Nat.beq x.toNat y.toNat with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true h) hne
      simp [hf, hxy]

private theorem addressEq_eq_dec_kt (a b : Address) : addressEq a b = decide (a = b) := by
  unfold addressEq
  rw [uint8ListEq_eq_dec]
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha with | mk da =>
  cases hb with | mk db =>
  cases da with | mk la =>
  cases db with | mk lb =>
  by_cases h : la = lb
  · subst h; simp
  · simp [h]

@[csimp] theorem addressEq_eq_fast : @addressEq = @addrBeqFast := by
  funext a b
  rw [addressEq_eq_dec_kt, addrBeqFast_eq]

@[inline] def stringEqFOFast (a b : String) : Bool := a == b

@[csimp] theorem stringEqFO_eq_fast : @stringEqFO = @stringEqFOFast := by
  funext a b
  unfold stringEqFO stringEqFOFast
  rw [uint8ListEq_eq_dec, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h
    have hd : a.toByteArray.data = b.toByteArray.data := Array.toList_inj.mp h
    have hba : a.toByteArray = b.toByteArray := by
      cases h1 : a.toByteArray
      cases h2 : b.toByteArray
      simp_all
    exact String.toByteArray_inj.mp hba
  · intro h; subst h; rfl

private def derivedOfTagArgKT (t a : Nat) : Option Derived :=
  match t with
  | 0 => some .model | 1 => some .impl | 2 => some .tag | 3 => some .auxFamily
  | 4 => some (.member a) | 5 => some (.ctor a) | 6 => some .recursor | 7 => some (.iota a)
  | 8 => some .eta | 9 => some .unitlike | 10 => some (.projModel a) | 11 => some .projIota
  | 12 => some (.projFn a) | 13 => some .projTable | 14 => some (.pack a)
  | 15 => some (.unpack a) | 16 => some (.unpackPack a) | 17 => some (.packUnpack a)
  | 18 => some (.congrPack a) | 19 => some .unpackAll | 20 => some .packUnpackAll
  | 21 => some .implRec | _ => none

private theorem derivedOfTagArgKT_self (d : Derived) :
    derivedOfTagArgKT (derivedTag d) (derivedArg d) = some d := by
  cases d <;> rfl

private theorem derivedEqFO_eq_beq_kt (a b : Derived) : derivedEqFO a b = (a == b) := by
  unfold derivedEqFO
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro ⟨ht, ha⟩
    have h1 := derivedOfTagArgKT_self a
    rw [Nat.eq_of_beq_eq_true ht, Nat.eq_of_beq_eq_true ha, derivedOfTagArgKT_self] at h1
    exact (Option.some.inj h1).symm
  · intro h; subst h; exact ⟨Nat.beq_refl _, Nat.beq_refl _⟩

private theorem roleEqFO_eq_beq_kt (a b : Role) : roleEqFO a b = (a == b) := by
  unfold roleEqFO
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact ⟨fun h => Role.toIdx_inj (Nat.eq_of_beq_eq_true h), fun h => by subst h; exact Nat.beq_refl _⟩

private theorem nameEqFO_eq_beq_kt : ∀ (a b : Name), nameEqFO a b = (a == b)
  | .anonymous, b => by
    cases b with
    | anonymous => exact (beq_self_eq_true Name.anonymous).symm
    | str _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | num _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
  | .str p₁ s₁, b => by
    cases b with
    | anonymous => exact (beq_false_of_ne (by intro h; cases h)).symm
    | str p₂ s₂ =>
      have hs := congrFun (congrFun stringEqFO_eq_fast s₁) s₂
      unfold stringEqFOFast at hs
      simp only [nameEqFO, hs, nameEqFO_eq_beq_kt p₁ p₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Name.str.injEq]
      exact ⟨fun ⟨hs, hp⟩ => ⟨hp, hs⟩, fun ⟨hp, hs⟩ => ⟨hs, hp⟩⟩
    | num _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
  | .num p₁ n₁, b => by
    cases b with
    | anonymous => exact (beq_false_of_ne (by intro h; cases h)).symm
    | str _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | num p₂ n₂ =>
      simp only [nameEqFO, nameEqFO_eq_beq_kt p₁ p₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Name.num.injEq]
      exact ⟨fun ⟨hn, hp⟩ => ⟨hp, Nat.eq_of_beq_eq_true hn⟩,
             fun ⟨hp, hn⟩ => ⟨by subst hn; exact Nat.beq_refl _, hp⟩⟩

private theorem keyIdEqFO_eq_beq_kt {md : Mode} (a b : md.Id) : keyIdEqFO a b = (a == b) := by
  cases md with
  | anon => exact (addressEq_eq_dec_kt a b).trans (by rw [Bool.eq_iff_iff]; simp)
  | «meta» => exact (addressEq_eq_dec_kt a b).trans (by rw [Bool.eq_iff_iff]; simp)
  | source => exact nameEqFO_eq_beq_kt a b

private theorem keyEqFO_eq_beq_aux : ∀ {md : Mode} (a b : Key md), keyEqFO a b = (a == b)
  | _, .id a, b => by
    cases b with
    | id b' =>
      simp only [keyEqFO, keyIdEqFO_eq_beq_kt]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Key.id.injEq]
    | role _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | aux _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
  | _, .role r₁, b => by
    cases b with
    | id _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | role r₂ =>
      simp only [keyEqFO, roleEqFO_eq_beq_kt]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Key.role.injEq]
    | aux _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
  | _, .aux k₁ d₁, b => by
    cases b with
    | id _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | role _ => exact (beq_false_of_ne (by intro h; cases h)).symm
    | aux k₂ d₂ =>
      simp only [keyEqFO, derivedEqFO_eq_beq_kt, keyEqFO_eq_beq_aux k₁ k₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Key.aux.injEq]
      exact ⟨fun ⟨hd, hk⟩ => ⟨hk, hd⟩, fun ⟨hk, hd⟩ => ⟨hd, hk⟩⟩

@[inline] def keyEqFOFast {md : Mode} (a b : Key md) : Bool := a == b

@[csimp] theorem keyEqFO_eq_fast : @keyEqFO = @keyEqFOFast := by
  funext md a b
  exact keyEqFO_eq_beq_aux a b

/-! ## `SubstFast` `@[csimp]`s -/

private theorem natMaxFO_eq_max_sf (a b : Nat) : natMaxFO a b = max a b := by
  unfold natMaxFO
  cases h : Nat.ble a b with
  | true =>
    have hle : a ≤ b := Nat.le_of_ble_eq_true h
    simp [Nat.max_eq_right hle]
  | false =>
    have hgt : ¬ (a ≤ b) := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h
    simp [Nat.max_eq_left (Nat.le_of_not_le hgt)]

private theorem exprMetaFO_bvarBound_eq : ∀ {md : Mode} (e : Expr md),
    (exprMetaFO e).bvarBound = e.bvarBound
  | _, .bvar _ => rfl
  | _, .fvar _ _ => rfl
  | _, .sort _ => rfl
  | _, .const _ _ => rfl
  | _, .lit _ => rfl
  | _, .app f a => by
    simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf, Expr.bvarBound,
      exprMetaFO_bvarBound_eq f, exprMetaFO_bvarBound_eq a]
  | _, .lam ty b _ => by
    simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf, Expr.bvarBound,
      exprMetaFO_bvarBound_eq ty, exprMetaFO_bvarBound_eq b]
  | _, .forallE ty b _ => by
    simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf, Expr.bvarBound,
      exprMetaFO_bvarBound_eq ty, exprMetaFO_bvarBound_eq b]
  | _, .letE ty v b _ => by
    simp only [exprMetaFO, Expr.bvarBound]
    have hm1 : (if Nat.ble (exprMetaFO ty).bvarBound (exprMetaFO v).bvarBound then (exprMetaFO v).bvarBound else (exprMetaFO ty).bvarBound) =
        max (exprMetaFO ty).bvarBound (exprMetaFO v).bvarBound := natMaxFO_eq_max_sf _ _
    rw [hm1]
    have hm2 : (if Nat.ble (max (exprMetaFO ty).bvarBound (exprMetaFO v).bvarBound) ((exprMetaFO b).bvarBound - 1) then (exprMetaFO b).bvarBound - 1 else max (exprMetaFO ty).bvarBound (exprMetaFO v).bvarBound) =
        max (max (exprMetaFO ty).bvarBound (exprMetaFO v).bvarBound) ((exprMetaFO b).bvarBound - 1) := natMaxFO_eq_max_sf _ _
    rw [hm2, exprMetaFO_bvarBound_eq ty, exprMetaFO_bvarBound_eq v, exprMetaFO_bvarBound_eq b]
  | _, .proj _ _ sub => by
    simp only [exprMetaFO, Expr.bvarBound, exprMetaFO_bvarBound_eq sub]

@[inline] def bvarBoundFOFast {md : Mode} (e : Expr md) : Nat :=
  e.bvarB

@[csimp] theorem bvarBoundFO_eq_fast : @bvarBoundFO = @bvarBoundFOFast := by
  funext md e
  unfold bvarBoundFO bvarBoundFOFast
  exact (exprMetaFO_bvarBound_eq e).trans (Expr.bvarB_eq e).symm

private theorem fvarBRaw_eq_zero_iff_meta : ∀ {md : Mode} (e : Expr md),
    e.fvarBRaw = 0 ↔ (exprMetaFO e).fvarBound = 0
  | _, .bvar _ => by simp [Expr.fvarBRaw_bvar, exprMetaFO]
  | _, .fvar idx ty => by
    simp only [Expr.fvarBRaw_fvar, exprMetaFO, natMaxFO_eq_max_sf, satRange]
    omega
  | _, .sort _ => by simp [Expr.fvarBRaw_sort, exprMetaFO]
  | _, .const _ _ => by simp [Expr.fvarBRaw_const, exprMetaFO]
  | _, .lit _ => by simp [Expr.fvarBRaw_lit, exprMetaFO]
  | _, .app f a => by
    simp only [Expr.fvarBRaw_app, exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf,
      Nat.max_eq_zero_iff, fvarBRaw_eq_zero_iff_meta f, fvarBRaw_eq_zero_iff_meta a]
  | _, .lam ty b _ => by
    simp only [Expr.fvarBRaw_lam, exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf,
      Nat.max_eq_zero_iff, fvarBRaw_eq_zero_iff_meta ty, fvarBRaw_eq_zero_iff_meta b]
  | _, .forallE ty b _ => by
    simp only [Expr.fvarBRaw_forallE, exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf,
      Nat.max_eq_zero_iff, fvarBRaw_eq_zero_iff_meta ty, fvarBRaw_eq_zero_iff_meta b]
  | _, .letE ty v b _ => by
    simp only [Expr.fvarBRaw_letE, exprMetaFO]
    have hm1 : (if Nat.ble (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound then (exprMetaFO v).fvarBound else (exprMetaFO ty).fvarBound) = max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound := natMaxFO_eq_max_sf _ _
    rw [hm1]
    have hm2 : (if Nat.ble (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound then (exprMetaFO b).fvarBound else max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) = max (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound := natMaxFO_eq_max_sf _ _
    rw [hm2]
    simp only [Nat.max_eq_zero_iff, fvarBRaw_eq_zero_iff_meta ty, fvarBRaw_eq_zero_iff_meta v,
      fvarBRaw_eq_zero_iff_meta b]
  | _, .proj _ _ sub => by
    simp only [Expr.fvarBRaw_proj, exprMetaFO, fvarBRaw_eq_zero_iff_meta sub]

/-! ### Dense-indexed open-addressed `Expr` pointer set for O(DAG) metadata walks -/

/-- Mix a single heap address into a slot index in a power-of-two table of size
`mask + 1`. -/
@[inline] def ptrSlot (pa mask : USize) : USize :=
  let h := (pa >>> (3 : USize)) * (0x9E3779B97F4A7C15 : USize)
  (h ^^^ (h >>> (16 : USize))) &&& mask

/-- Dense-indexed open-addressed hash set of `Expr md` pointers (`slots` holds
`0` = empty or `denseIdx + 1`, `addrs` holds raw `USize.toNat` addresses, and
`nodes` retains live references so addresses stay unique during a walk).
Semantic invariants live in erased `PtrSet.All` so raising a monotone bound
costs zero memory writes. -/
structure PtrSet (md : Mode) where
  slots : Array Nat
  addrs : Array Nat
  nodes : Array (Expr md)
  hsz : nodes.size = addrs.size
  hpow : ∃ k, slots.size = 2 ^ k
  hlt : slots.size < USize.size
  hle : addrs.size ≤ slots.size
  hbound : ∀ (i : Nat) (h : i < slots.size), slots[i]'h ≤ addrs.size

def PtrSet.All {md : Mode} (P : Expr md → Prop) (s : PtrSet md) : Prop :=
  ∀ (i : Nat) (h : i < s.nodes.size), P s.nodes[i]

theorem PtrSet.All.mono {md : Mode} {P Q : Expr md → Prop} {s : PtrSet md}
    (hs : s.All P) (hpq : ∀ e, P e → Q e) : s.All Q :=
  fun i h => hpq _ (hs i h)

def PtrSet.mkEmpty {md : Mode} (cap : Nat)
    (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size) : PtrSet md :=
  ⟨Array.replicate cap 0, Array.emptyWithCapacity 16, Array.emptyWithCapacity 16,
    by simp, by simpa using hpow, by simpa using hlt, by simp, by intro i h; simp⟩

theorem PtrSet.mkEmpty_all {md : Mode} (P : Expr md → Prop) (cap : Nat)
    (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size) :
    (PtrSet.mkEmpty (md := md) cap hpow hlt).All P := by
  intro i h; simp [PtrSet.mkEmpty] at h

/-- Pure-scalar slot-only rehash loop over `addrs`. Never reads or copies `nodes`. -/
def rehashPtrSlotsGo (addrs : @& Array Nat) (hltA : addrs.size < USize.size)
    (newCap : Nat) (hpow : ∃ k, newCap = 2 ^ k) (hlt : newCap < USize.size)
    (newMask : USize) (hmask : newMask = (newCap - 1).toUSize)
    (d : USize) (dst : Array Nat) (hdst : dst.size = newCap)
    (hbound : ∀ (i : Nat) (h : i < dst.size), dst[i]'h ≤ addrs.size) :
    { a : Array Nat // a.size = newCap ∧ ∀ (i : Nat) (h : i < a.size), a[i]'h ≤ addrs.size } :=
  if hd : d.toNat < addrs.size then
    let pa := (addrs.uget d hd).toUSize
    let slot := ptrSlot pa newMask
    have hpowD : ∃ k, dst.size = 2 ^ k := hdst.symm ▸ hpow
    have hltD : dst.size < USize.size := hdst.symm ▸ hlt
    have hmaskD : newMask = (dst.size - 1).toUSize := by rw [hdst]; exact hmask
    have hslot : slot.toNat < dst.size := by
      dsimp only [slot]; rw [hmaskD]; exact Expr.usize_land_mask_lt hpowD hltD _
    let pos := Expr.findEmptyBeqSlot dst hpowD hltD newMask hmaskD slot hslot dst.size.toUSize
    let d1 := d + 1
    have hd1 : d1.toNat = d.toNat + 1 := by
      have hlt' := hltA
      simp only [USize.size] at hlt'
      dsimp only [d1]
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    if hpos : pos.toNat < dst.size then
      let dst' := dst.uset pos d1.toNat hpos
      rehashPtrSlotsGo addrs hltA newCap hpow hlt newMask hmask d1 dst'
        (by simp [dst', hdst]) (Expr.beq_uset_bound hbound hpos (by omega) (Nat.le_refl _))
    else
      rehashPtrSlotsGo addrs hltA newCap hpow hlt newMask hmask d1 dst hdst hbound
  else
    ⟨dst, hdst, hbound⟩
termination_by addrs.size - d.toNat
decreasing_by
  all_goals
    have hlt' := hltA
    simp only [USize.size] at hlt'
    have hinc : (d + 1).toNat = d.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Linear-probe `slots` for an empty slot, returning `slots.size.toUSize` if `pa`
is already stored or the probe budget is exhausted. -/
def findPtrSlot (slots addrs : @& Array Nat)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (hle : addrs.size ≤ slots.size)
    (hbound : ∀ (i : Nat) (h : i < slots.size), slots[i]'h ≤ addrs.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (pa : USize) (idx : USize) (hidx : idx.toNat < slots.size) (fuel : USize) :
    USize :=
  if hf : fuel = 0 then
    slots.size.toUSize
  else
    let raw := slots.uget idx hidx
    let su := raw.toUSize
    if hsu : su = 0 then idx
    else
      let d := su - 1
      have hd : d.toNat < addrs.size := Expr.beq_dense_idx_lt (hbound idx.toNat hidx) hle hlt hsu
      if (addrs.uget d hd).toUSize == pa then
        slots.size.toUSize
      else
        let next := (idx + 1) &&& mask
        have hnext : next.toNat < slots.size := by
          dsimp only [next]; rw [hmask]; exact Expr.usize_land_mask_lt hpow hlt (idx + 1)
        findPtrSlot slots addrs hpow hlt hle hbound mask hmask pa next hnext (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun hz => hf (USize.toNat_inj.mp hz))
  rw [Expr.usize_toNat_sub_one hf]
  omega

/-- Linear-probe `slots` for `(pa, e)` and validate a hit by pointer identity
(`Expr.ptrDec`). -/
@[specialize md]
def probePtrLoop {md : Mode}
    (slots addrs : @& Array Nat) (nodes : @& Array (Expr md))
    (hsz : nodes.size = addrs.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (hle : addrs.size ≤ slots.size)
    (hbound : ∀ (i : Nat) (h : i < slots.size), slots[i]'h ≤ addrs.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (pa : USize) (e : @& Expr md)
    (idx : USize) (hidx : idx.toNat < slots.size) (fuel : USize) :
    { b : Bool // b = true → ∃ (i : Nat) (h : i < nodes.size), nodes[i] = e } :=
  if hf : fuel = 0 then
    ⟨false, fun h => Bool.noConfusion h⟩
  else
    let raw := slots.uget idx hidx
    let su := raw.toUSize
    if hsu : su = 0 then
      ⟨false, fun h => Bool.noConfusion h⟩
    else
      let d := su - 1
      have hd : d.toNat < addrs.size := Expr.beq_dense_idx_lt (hbound idx.toNat hidx) hle hlt hsu
      if (addrs.uget d hd).toUSize == pa then
        let hn : d.toNat < nodes.size := hsz ▸ hd
        match Expr.ptrDec (nodes.uget d hn) e with
        | isTrue h => ⟨true, fun _ => ⟨d.toNat, hn, h⟩⟩
        | isFalse _ => ⟨false, fun h => Bool.noConfusion h⟩
      else
        let next := (idx + 1) &&& mask
        have hnext : next.toNat < slots.size := by
          dsimp only [next]; rw [hmask]; exact Expr.usize_land_mask_lt hpow hlt (idx + 1)
        probePtrLoop slots addrs nodes hsz hpow hlt hle hbound mask hmask pa e next hnext (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun hz => hf (USize.toNat_inj.mp hz))
  rw [Expr.usize_toNat_sub_one hf]
  omega

@[inline, specialize md]
def PtrSet.contains {md : Mode} (s : @& PtrSet md) (pa : USize) (e : @& Expr md) :
    { b : Bool // b = true → ∃ (i : Nat) (h : i < s.nodes.size), s.nodes[i] = e } :=
  let mask := (s.slots.size - 1).toUSize
  let idx := ptrSlot pa mask
  have hidx : idx.toNat < s.slots.size := Expr.usize_land_mask_lt s.hpow s.hlt _
  probePtrLoop s.slots s.addrs s.nodes s.hsz s.hpow s.hlt s.hle s.hbound mask rfl
    pa e idx hidx s.slots.size.toUSize

theorem ptrSet_push_all {md : Mode} {P : Expr md → Prop} {nodes : Array (Expr md)}
    (hs : ∀ (i : Nat) (h : i < nodes.size), P nodes[i]) {e : Expr md} (he : P e) :
    ∀ (i : Nat) (h : i < (nodes.push e).size), P ((nodes.push e)[i]'h) := by
  intro i h
  simp only [Array.getElem_push]
  by_cases hi : i < nodes.size
  · rw [dite_eq_left hi]; exact hs i hi
  · rw [dite_eq_right hi]; exact he

@[inline, specialize md]
def PtrSet.insertNoGrow {md : Mode} (s : PtrSet md) (pa : USize) (e : @& Expr md) : PtrSet md :=
  match s with
  | ⟨slots, addrs, nodes, hsz, hpow, hlt, hle, hbound⟩ =>
    if hroom : addrs.size < slots.size then
      let mask := (slots.size - 1).toUSize
      let idx := ptrSlot pa mask
      have hidx : idx.toNat < slots.size := Expr.usize_land_mask_lt hpow hlt _
      let slot := findPtrSlot slots addrs hpow hlt hle hbound mask rfl pa idx hidx slots.size.toUSize
      if hslot : slot.toNat < slots.size then
        let newSlotVal := addrs.size + 1
        let slots' := slots.uset slot newSlotVal hslot
        let addrs' := addrs.push pa.toNat
        let nodes' := nodes.push e
        ⟨slots', addrs', nodes',
          by simp [addrs', nodes', hsz],
          by simpa [slots'] using hpow,
          by simpa [slots'] using hlt,
          by simp [addrs', slots']; omega,
          by
            dsimp only [addrs']
            rw [Array.size_push]
            exact Expr.beq_uset_bound hbound hslot (Nat.le_refl (addrs.size + 1)) (Nat.le_succ addrs.size)⟩
      else
        ⟨slots, addrs, nodes, hsz, hpow, hlt, hle, hbound⟩
    else
      ⟨slots, addrs, nodes, hsz, hpow, hlt, hle, hbound⟩

theorem PtrSet.insertNoGrow_all {md : Mode} {P : Expr md → Prop} {s : PtrSet md}
    (hs : s.All P) (pa : USize) {e : Expr md} (he : P e) :
    (s.insertNoGrow pa e).All P := by
  cases s with
  | mk slots addrs nodes hsz hpow hlt hle hbound =>
    unfold PtrSet.insertNoGrow
    dsimp only
    split
    · split
      · exact ptrSet_push_all hs he
      · exact hs
    · exact hs

@[noinline, specialize md]
def PtrSet.growAndInsert {md : Mode}
    (slots addrs : Array Nat) (nodes : Array (Expr md))
    (hsz : nodes.size = addrs.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (hle : addrs.size ≤ slots.size)
    (hbound : ∀ (i : Nat) (h : i < slots.size), slots[i]'h ≤ addrs.size)
    (pa : USize) (e : @& Expr md) : PtrSet md :=
  if hlt2 : slots.size * 2 < USize.size then
    have hpos : 0 < slots.size := by
      obtain ⟨k, hk⟩ := hpow; rw [hk]; exact Nat.two_pow_pos k
    have hpow2 : ∃ k, slots.size * 2 = 2 ^ k := by
      obtain ⟨k, hk⟩ := hpow; exact ⟨k + 1, by rw [hk, Nat.pow_succ]⟩
    let newCap := slots.size * 2
    let newMask := (newCap - 1).toUSize
    let newSlots := rehashPtrSlotsGo addrs (Nat.lt_of_le_of_lt hle hlt)
      newCap hpow2 hlt2 newMask rfl 0 (Array.replicate newCap 0) Array.size_replicate
      (fun _ _ => by simp)
    let s' : PtrSet md := ⟨newSlots.1, addrs, nodes, hsz,
      newSlots.2.1.symm ▸ hpow2, newSlots.2.1.symm ▸ hlt2,
      by rw [newSlots.2.1]; omega, newSlots.2.2⟩
    s'.insertNoGrow pa e
  else
    ⟨slots, addrs, nodes, hsz, hpow, hlt, hle, hbound⟩

theorem PtrSet.growAndInsert_all {md : Mode} {P : Expr md → Prop}
    {slots addrs : Array Nat} {nodes : Array (Expr md)}
    (hsz : nodes.size = addrs.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (hle : addrs.size ≤ slots.size)
    (hbound : ∀ (i : Nat) (h : i < slots.size), slots[i]'h ≤ addrs.size)
    (hs : ∀ (i : Nat) (h : i < nodes.size), P nodes[i])
    (pa : USize) {e : Expr md} (he : P e) :
    (PtrSet.growAndInsert slots addrs nodes hsz hpow hlt hle hbound pa e).All P := by
  unfold PtrSet.growAndInsert
  split
  · refine PtrSet.insertNoGrow_all ?_ pa he
    exact hs
  · exact hs

@[inline, specialize md]
def PtrSet.insert {md : Mode} (s : PtrSet md) (pa : USize) (e : @& Expr md) : PtrSet md :=
  match s with
  | ⟨slots, addrs, nodes, hsz, hpow, hlt, hle, hbound⟩ =>
    if (addrs.size + 1) * 2 > slots.size then
      PtrSet.growAndInsert slots addrs nodes hsz hpow hlt hle hbound pa e
    else
      (⟨slots, addrs, nodes, hsz, hpow, hlt, hle, hbound⟩ : PtrSet md).insertNoGrow pa e

theorem PtrSet.insert_all {md : Mode} {P : Expr md → Prop} {s : PtrSet md}
    (hs : s.All P) (pa : USize) {e : Expr md} (he : P e) :
    (s.insert pa e).All P := by
  cases s with
  | mk slots addrs nodes hsz hpow hlt hle hbound =>
    unfold PtrSet.insert
    dsimp only
    split
    · exact PtrSet.growAndInsert_all hsz hpow hlt hle hbound hs pa he
    · exact PtrSet.insertNoGrow_all hs pa he

/-! ### O(1)-closed + fuel-bounded + O(DAG)-memoized hereditary `fvarBoundFOFast` -/

/-- Pure specification of `(exprMetaFO e).fvarBound` (independent of `exprMetaFO`
for zero circularity with `@[csimp] exprMetaFO_eq_fast`). -/
def fvarBoundSpec {md : Mode} : Expr md → Nat
  | .bvar _ | .sort _ | .const _ _ | .lit _ => 0
  | .fvar idx ty => max (idx + 1) (fvarBoundSpec ty)
  | .app f a => max (fvarBoundSpec f) (fvarBoundSpec a)
  | .lam ty b _ => max (fvarBoundSpec ty) (fvarBoundSpec b)
  | .forallE ty b _ => max (fvarBoundSpec ty) (fvarBoundSpec b)
  | .letE ty v b _ => max (max (fvarBoundSpec ty) (fvarBoundSpec v)) (fvarBoundSpec b)
  | .proj _ _ sub => fvarBoundSpec sub

private theorem fvarBoundSpec_eq_meta : ∀ {md : Mode} (e : Expr md),
    (exprMetaFO e).fvarBound = fvarBoundSpec e
  | _, .bvar _ => rfl
  | _, .fvar idx ty => by
    simp only [exprMetaFO, fvarBoundSpec, natMaxFO_eq_max_sf, fvarBoundSpec_eq_meta ty]
  | _, .sort _ => rfl
  | _, .const _ _ => rfl
  | _, .lit _ => rfl
  | _, .app f a => by
    simp only [exprMetaFO, exprMetaMergeBinFO, fvarBoundSpec, natMaxFO_eq_max_sf,
      fvarBoundSpec_eq_meta f, fvarBoundSpec_eq_meta a]
  | _, .lam ty b _ => by
    simp only [exprMetaFO, exprMetaMergeBinFO, fvarBoundSpec, natMaxFO_eq_max_sf,
      fvarBoundSpec_eq_meta ty, fvarBoundSpec_eq_meta b]
  | _, .forallE ty b _ => by
    simp only [exprMetaFO, exprMetaMergeBinFO, fvarBoundSpec, natMaxFO_eq_max_sf,
      fvarBoundSpec_eq_meta ty, fvarBoundSpec_eq_meta b]
  | _, .letE ty v b _ => by
    simp only [exprMetaFO, fvarBoundSpec]
    have hm1 : (if Nat.ble (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound then (exprMetaFO v).fvarBound else (exprMetaFO ty).fvarBound) =
        max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound := natMaxFO_eq_max_sf _ _
    rw [hm1]
    have hm2 : (if Nat.ble (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound then (exprMetaFO b).fvarBound else max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) =
        max (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound := natMaxFO_eq_max_sf _ _
    rw [hm2, fvarBoundSpec_eq_meta ty, fvarBoundSpec_eq_meta v, fvarBoundSpec_eq_meta b]
  | _, .proj _ _ sub => by
    simp only [exprMetaFO, fvarBoundSpec, fvarBoundSpec_eq_meta sub]

theorem fvarBRaw_eq_zero_iff_spec : ∀ {md : Mode} (e : Expr md),
    e.fvarBRaw = 0 ↔ fvarBoundSpec e = 0
  | _, .bvar _ => by simp [Expr.fvarBRaw_bvar, fvarBoundSpec]
  | _, .fvar idx ty => by
    simp only [Expr.fvarBRaw_fvar, fvarBoundSpec, satRange]; omega
  | _, .sort _ => by simp [Expr.fvarBRaw_sort, fvarBoundSpec]
  | _, .const _ _ => by simp [Expr.fvarBRaw_const, fvarBoundSpec]
  | _, .lit _ => by simp [Expr.fvarBRaw_lit, fvarBoundSpec]
  | _, .app f a => by
    simp only [Expr.fvarBRaw_app, fvarBoundSpec, Nat.max_eq_zero_iff,
      fvarBRaw_eq_zero_iff_spec f, fvarBRaw_eq_zero_iff_spec a]
  | _, .lam ty b _ => by
    simp only [Expr.fvarBRaw_lam, fvarBoundSpec, Nat.max_eq_zero_iff,
      fvarBRaw_eq_zero_iff_spec ty, fvarBRaw_eq_zero_iff_spec b]
  | _, .forallE ty b _ => by
    simp only [Expr.fvarBRaw_forallE, fvarBoundSpec, Nat.max_eq_zero_iff,
      fvarBRaw_eq_zero_iff_spec ty, fvarBRaw_eq_zero_iff_spec b]
  | _, .letE ty v b _ => by
    simp only [Expr.fvarBRaw_letE, fvarBoundSpec, Nat.max_eq_zero_iff,
      fvarBRaw_eq_zero_iff_spec ty, fvarBRaw_eq_zero_iff_spec v, fvarBRaw_eq_zero_iff_spec b]
  | _, .proj _ _ sub => by
    simp only [Expr.fvarBRaw_proj, fvarBoundSpec, fvarBRaw_eq_zero_iff_spec sub]

/-- Threaded state for O(DAG) monotone-accumulator `fvarBound` walk. -/
inductive FvarSt (md : Mode) where
  | empty (acc : Nat)
  | one (acc : Nat) (addr : USize) (node : Expr md)
  | set (acc : Nat) (s : PtrSet md)

@[inline] def FvarSt.acc {md : Mode} : FvarSt md → Nat
  | .empty a => a
  | .one a _ _ => a
  | .set a _ => a

def FvarSt.Inv {md : Mode} : FvarSt md → Prop
  | .empty _ => True
  | .one a _ node => fvarBoundSpec node ≤ a
  | .set a s => s.All (fun u => fvarBoundSpec u ≤ a)

@[inline] def FvarSt.bumpAcc {md : Mode} (st : FvarSt md) (v : Nat) : FvarSt md :=
  match st with
  | .empty a => if a < v then .empty v else .empty a
  | st@(.one a addr node) => if a < v then .one v addr node else st
  | st@(.set a s) => if a < v then .set v s else st

@[inline] def FvarSt.isEmpty {md : Mode} : (@& FvarSt md) → Bool
  | .empty _ => true
  | _ => false

theorem FvarSt.bumpAcc_acc {md : Mode} (st : FvarSt md) (v : Nat) :
    (st.bumpAcc v).acc = max st.acc v := by
  cases st <;> (unfold FvarSt.bumpAcc; dsimp only; split <;> (simp only [FvarSt.acc]; omega))

theorem FvarSt.bumpAcc_inv {md : Mode} {st : FvarSt md} (hinv : st.Inv) (v : Nat) :
    (st.bumpAcc v).Inv := by
  cases st with
  | empty a => simp only [FvarSt.bumpAcc]; split <;> trivial
  | one a addr node =>
    dsimp only [FvarSt.Inv] at hinv
    simp only [FvarSt.bumpAcc]; split
    · exact Nat.le_trans hinv (Nat.le_of_lt ‹_›)
    · exact hinv
  | set a s =>
    dsimp only [FvarSt.Inv] at hinv
    simp only [FvarSt.bumpAcc]; split
    · exact hinv.mono (fun _ hu => Nat.le_trans hu (Nat.le_of_lt ‹_›))
    · exact hinv

@[noinline, specialize md]
def FvarSt.recordFvar {md : Mode} (st : FvarSt md) (pa : USize) (e : @& Expr md) : FvarSt md :=
  match st with
  | .empty a => .one a pa e
  | .one a pa1 node1 =>
    if pa1 == pa then .one a pa1 node1
    else
      let s0 := PtrSet.mkEmpty 32 ⟨5, rfl⟩ Expr.cap32_lt_usize
      let s1 := s0.insertNoGrow pa1 node1
      .set a (s1.insertNoGrow pa e)
  | .set a s => .set a (s.insert pa e)

theorem FvarSt.recordFvar_acc {md : Mode} (st : FvarSt md) (pa : USize) (e : Expr md) :
    (st.recordFvar pa e).acc = st.acc := by
  cases st with
  | empty _ => rfl
  | one _ _ _ => unfold FvarSt.recordFvar; dsimp only; split <;> rfl
  | set _ _ => rfl

theorem FvarSt.recordFvar_inv {md : Mode} {st : FvarSt md} (hinv : st.Inv)
    (pa : USize) {e : Expr md} (he : fvarBoundSpec e ≤ st.acc) :
    (st.recordFvar pa e).Inv := by
  cases st with
  | empty a => exact he
  | one a pa1 node1 =>
    dsimp only [FvarSt.Inv] at hinv
    dsimp only [FvarSt.acc] at he
    unfold FvarSt.recordFvar; dsimp only
    split
    · exact hinv
    · exact PtrSet.insertNoGrow_all
        (PtrSet.insertNoGrow_all
          (PtrSet.mkEmpty_all (fun u => fvarBoundSpec u ≤ a) 32 ⟨5, rfl⟩ Expr.cap32_lt_usize)
          pa1 hinv) pa he
  | set a s =>
    dsimp only [FvarSt.Inv] at hinv
    dsimp only [FvarSt.acc] at he
    exact PtrSet.insert_all hinv pa he

@[noinline, specialize md]
def probeFvarHit {md : Mode} (st : @& FvarSt md) (pa : USize) (e : @& Expr md) :
    { b : Bool // b = true → st.Inv → fvarBoundSpec e ≤ st.acc } :=
  match st with
  | .one _ pa1 node1 =>
    if pa1 == pa then
      match Expr.ptrDec node1 e with
      | isTrue h => ⟨true, fun _ hinv => h ▸ hinv⟩
      | isFalse _ => ⟨false, fun h _ => Bool.noConfusion h⟩
    else ⟨false, fun h _ => Bool.noConfusion h⟩
  | .set _ s =>
    match s.contains pa e with
    | ⟨true, h⟩ =>
      ⟨true, fun _ hinv => by
        obtain ⟨i, hi, heq⟩ := h rfl
        exact heq ▸ hinv i hi⟩
    | ⟨false, _⟩ => ⟨false, fun h _ => Bool.noConfusion h⟩
  | .empty _ => ⟨false, fun h _ => Bool.noConfusion h⟩

abbrev FvarOk (md : Mode) := { s : FvarSt md // s.Inv }
abbrev FvarOut {md : Mode} (acc : Nat) (e : Expr md) :=
  Squash { s : FvarSt md // s.acc = max acc (fvarBoundSpec e) ∧ s.Inv }

@[inline] def FvarOut.cast {md : Mode} {acc₁ acc₂ : Nat} {e₁ e₂ : Expr md}
    (r : FvarOut acc₁ e₁) (h : max acc₁ (fvarBoundSpec e₁) = max acc₂ (fvarBoundSpec e₂)) :
    FvarOut acc₂ e₂ :=
  Squash.lift r fun x => Squash.mk ⟨x.1, x.2.1.trans h, x.2.2⟩

@[inline] def enterFvar {md : Mode} (st : FvarOk md) (e : @& Expr md)
    (rec : (s : FvarOk md) → FvarOut s.1.acc e) : FvarOut st.1.acc e :=
  if hz : e.fvarBRaw == 0 then
    Squash.mk ⟨st.1, by
      have h0 : fvarBoundSpec e = 0 := (fvarBRaw_eq_zero_iff_spec e).mp (beq_iff_eq.mp hz)
      rw [h0]; omega, st.2⟩
  else
    withExcl e fun excl =>
      if excl then rec st
      else Expr.withAddr e fun pa =>
        let hit : { b : Bool // b = true → st.1.Inv → fvarBoundSpec e ≤ st.1.acc } :=
          if st.1.isEmpty then ⟨false, fun h _ => Bool.noConfusion h⟩
          else probeFvarHit st.1 pa e
        if hh : hit.1 then
          Squash.mk ⟨st.1, by have := hit.2 hh st.2; omega, st.2⟩
        else
          Squash.lift (rec st) fun r =>
            have hle : fvarBoundSpec e ≤ r.1.acc := by rw [r.2.1]; omega
            Squash.mk ⟨r.1.recordFvar pa e,
              by rw [FvarSt.recordFvar_acc, r.2.1],
              FvarSt.recordFvar_inv r.2.2 pa hle⟩

@[specialize md] def fvarGoX {md : Mode} (st : FvarOk md) (e : @& Expr md) :
    FvarOut st.1.acc e :=
  match e with
  | .bvar _ | .sort _ | .const _ _ | .lit _ =>
    Squash.mk ⟨st.1, by simp [fvarBoundSpec], st.2⟩
  | .fvar idx ty =>
    let st1 : FvarOk md := ⟨st.1.bumpAcc (idx + 1), FvarSt.bumpAcc_inv st.2 (idx + 1)⟩
    (enterFvar st1 ty fun s => fvarGoX s ty).cast (by
      rw [FvarSt.bumpAcc_acc, fvarBoundSpec]; omega)
  | .proj _ _ sub =>
    (enterFvar st sub fun s => fvarGoX s sub).cast (by simp [fvarBoundSpec])
  | .app f a =>
    Squash.lift (enterFvar st a fun s => fvarGoX s a) fun r₁ =>
      (enterFvar ⟨r₁.1, r₁.2.2⟩ f fun s => fvarGoX s f).cast (by
        rw [r₁.2.1, fvarBoundSpec]; omega)
  | .lam ty b _ =>
    Squash.lift (enterFvar st ty fun s => fvarGoX s ty) fun r₁ =>
      (enterFvar ⟨r₁.1, r₁.2.2⟩ b fun s => fvarGoX s b).cast (by
        rw [r₁.2.1, fvarBoundSpec]; omega)
  | .forallE ty b _ =>
    Squash.lift (enterFvar st ty fun s => fvarGoX s ty) fun r₁ =>
      (enterFvar ⟨r₁.1, r₁.2.2⟩ b fun s => fvarGoX s b).cast (by
        rw [r₁.2.1, fvarBoundSpec]; omega)
  | .letE ty v b _ =>
    Squash.lift (enterFvar st ty fun s => fvarGoX s ty) fun r₁ =>
      Squash.lift (enterFvar ⟨r₁.1, r₁.2.2⟩ v fun s => fvarGoX s v) fun r₂ =>
        (enterFvar ⟨r₂.1, r₂.2.2⟩ b fun s => fvarGoX s b).cast (by
          rw [r₂.2.1, r₁.2.1, fvarBoundSpec]; omega)
termination_by structural e

@[inline] def resFvarOut {md : Mode} {e : Expr md} (r : FvarOut 0 e) : Nat :=
  Quotient.lift (fun x => x.1.acc) (fun x y _ => by rw [x.2.1, y.2.1]) r

theorem resFvarOut_eq {md : Mode} {e : Expr md} (r : FvarOut 0 e) :
    resFvarOut r = fvarBoundSpec e := by
  induction r using Quotient.ind with
  | _ x => show x.1.acc = fvarBoundSpec e; rw [x.2.1]; omega

@[noinline, specialize md] def fvarBoundMemo {md : Mode} (e : @& Expr md) : Nat :=
  resFvarOut (fvarGoX ⟨.empty 0, trivial⟩ e)

theorem fvarBoundMemo_eq {md : Mode} (e : Expr md) : fvarBoundMemo e = fvarBoundSpec e :=
  resFvarOut_eq _

/-- Zero-allocation register-only bounded `fvarBound` fast path for open terms
(`e.fvarBRaw ≠ 0`). Returns `0` strictly as an unboxed bail sentinel (valid
answers on open terms are `≥ 1`), unwinding immediately to `fvarBoundMemo`. -/
@[specialize md] def fvarBoundFuelGo {md : Mode} (fuel : UInt32) (acc : Nat)
    (e : @& Expr md) : Nat :=
  match e with
  | .bvar _ | .sort _ | .const _ _ | .lit _ => acc
  | .fvar idx ty =>
    let acc1 := if acc < idx + 1 then idx + 1 else acc
    if ty.fvarBRaw == 0 then acc1
    else fvarBoundFuelGo fuel acc1 ty
  | .proj _ _ sub =>
    if sub.fvarBRaw == 0 then acc
    else fvarBoundFuelGo fuel acc sub
  | .app f a =>
    if a.fvarBRaw == 0 then
      if f.fvarBRaw == 0 then acc
      else fvarBoundFuelGo fuel acc f
    else if f.fvarBRaw == 0 then
      fvarBoundFuelGo fuel acc a
    else if fuel == 0 then 0
    else
      let f' := fuel - 1
      let acc1 := fvarBoundFuelGo f' acc a
      if acc1 == 0 then 0
      else fvarBoundFuelGo f' acc1 f
  | .lam ty b _ =>
    if ty.fvarBRaw == 0 then
      if b.fvarBRaw == 0 then acc
      else fvarBoundFuelGo fuel acc b
    else if b.fvarBRaw == 0 then
      fvarBoundFuelGo fuel acc ty
    else if fuel == 0 then 0
    else
      let f' := fuel - 1
      let acc1 := fvarBoundFuelGo f' acc ty
      if acc1 == 0 then 0
      else fvarBoundFuelGo f' acc1 b
  | .forallE ty b _ =>
    if ty.fvarBRaw == 0 then
      if b.fvarBRaw == 0 then acc
      else fvarBoundFuelGo fuel acc b
    else if b.fvarBRaw == 0 then
      fvarBoundFuelGo fuel acc ty
    else if fuel == 0 then 0
    else
      let f' := fuel - 1
      let acc1 := fvarBoundFuelGo f' acc ty
      if acc1 == 0 then 0
      else fvarBoundFuelGo f' acc1 b
  | .letE ty v b _ =>
    if fuel == 0 then 0
    else
      let f' := fuel - 1
      let acc1 := if ty.fvarBRaw == 0 then acc else fvarBoundFuelGo f' acc ty
      if ty.fvarBRaw != 0 && acc1 == 0 then 0
      else
        let acc2 := if v.fvarBRaw == 0 then acc1 else fvarBoundFuelGo f' acc1 v
        if v.fvarBRaw != 0 && acc2 == 0 then 0
        else if b.fvarBRaw == 0 then acc2
        else fvarBoundFuelGo f' acc2 b
termination_by structural e

private theorem fvarBoundFuelGo_spec : ∀ {md : Mode} (fuel : UInt32) (acc : Nat) (e : Expr md),
    e.fvarBRaw ≠ 0 →
    fvarBoundFuelGo fuel acc e = 0 ∨ fvarBoundFuelGo fuel acc e = max acc (fvarBoundSpec e)
  | _, _, _, .bvar _, h => by simp [Expr.fvarBRaw_bvar] at h
  | _, _, _, .sort _, h => by simp [Expr.fvarBRaw_sort] at h
  | _, _, _, .const _ _, h => by simp [Expr.fvarBRaw_const] at h
  | _, _, _, .lit _, h => by simp [Expr.fvarBRaw_lit] at h
  | _, fuel, acc, .fvar idx ty, _ => by
    unfold fvarBoundFuelGo
    dsimp only
    by_cases hty : ty.fvarBRaw = 0
    · have h0 : fvarBoundSpec ty = 0 := (fvarBRaw_eq_zero_iff_spec ty).mp hty
      simp only [hty, beq_self_eq_true, ↓reduceIte, fvarBoundSpec, h0]
      right; split <;> omega
    · have hbeq : (ty.fvarBRaw == 0) = false := beq_false_of_ne hty
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, fvarBoundSpec]
      rcases fvarBoundFuelGo_spec fuel (if acc < idx + 1 then idx + 1 else acc) ty hty with h0 | heq
      · left; exact h0
      · right; rw [heq]; split <;> omega
  | _, fuel, acc, .proj _ _ sub, h => by
    simp only [Expr.fvarBRaw_proj] at h
    unfold fvarBoundFuelGo
    have hbeq : (sub.fvarBRaw == 0) = false := beq_false_of_ne h
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, fvarBoundSpec]
    exact fvarBoundFuelGo_spec fuel acc sub h
  | _, fuel, acc, .app f a, h => by
    simp only [Expr.fvarBRaw_app] at h
    unfold fvarBoundFuelGo
    dsimp only
    by_cases ha : a.fvarBRaw = 0
    · have hf : f.fvarBRaw ≠ 0 := by omega
      have ha0 : fvarBoundSpec a = 0 := (fvarBRaw_eq_zero_iff_spec a).mp ha
      simp only [ha, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hf, Bool.false_eq_true,
        fvarBoundSpec, ha0]
      rcases fvarBoundFuelGo_spec fuel acc f hf with h0 | heq
      · left; exact h0
      · right; rw [heq]; omega
    · simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte]
      by_cases hf : f.fvarBRaw = 0
      · have hf0 : fvarBoundSpec f = 0 := (fvarBRaw_eq_zero_iff_spec f).mp hf
        simp only [hf, beq_self_eq_true, ↓reduceIte, fvarBoundSpec, hf0]
        rcases fvarBoundFuelGo_spec fuel acc a ha with h0 | heq
        · left; exact h0
        · right; rw [heq]; omega
      · simp only [beq_false_of_ne hf, Bool.false_eq_true, ↓reduceIte]
        by_cases hfl : fuel = 0
        · simp [hfl]
        · simp only [beq_false_of_ne hfl, Bool.false_eq_true, ↓reduceIte]
          rcases fvarBoundFuelGo_spec (fuel - 1) acc a ha with h0 | haeq
          · simp [h0]
          · have hapos : fvarBoundSpec a ≠ 0 := mt (fvarBRaw_eq_zero_iff_spec a).mpr ha
            have hne0 : fvarBoundFuelGo (fuel - 1) acc a ≠ 0 := by omega
            simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte]
            rcases fvarBoundFuelGo_spec (fuel - 1) (fvarBoundFuelGo (fuel - 1) acc a) f hf with h0 | hfeq
            · left; exact h0
            · right; rw [hfeq, haeq, fvarBoundSpec]; omega
  | _, fuel, acc, .lam ty b _, h => by
    simp only [Expr.fvarBRaw_lam] at h
    unfold fvarBoundFuelGo
    dsimp only
    by_cases hty : ty.fvarBRaw = 0
    · have hb : b.fvarBRaw ≠ 0 := by omega
      have hty0 : fvarBoundSpec ty = 0 := (fvarBRaw_eq_zero_iff_spec ty).mp hty
      simp only [hty, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hb, Bool.false_eq_true,
        fvarBoundSpec, hty0]
      rcases fvarBoundFuelGo_spec fuel acc b hb with h0 | heq
      · left; exact h0
      · right; rw [heq]; omega
    · simp only [beq_false_of_ne hty, Bool.false_eq_true, ↓reduceIte]
      by_cases hb : b.fvarBRaw = 0
      · have hb0 : fvarBoundSpec b = 0 := (fvarBRaw_eq_zero_iff_spec b).mp hb
        simp only [hb, beq_self_eq_true, ↓reduceIte, fvarBoundSpec, hb0]
        rcases fvarBoundFuelGo_spec fuel acc ty hty with h0 | heq
        · left; exact h0
        · right; rw [heq]; omega
      · simp only [beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte]
        by_cases hfl : fuel = 0
        · simp [hfl]
        · simp only [beq_false_of_ne hfl, Bool.false_eq_true, ↓reduceIte]
          rcases fvarBoundFuelGo_spec (fuel - 1) acc ty hty with h0 | htyeq
          · simp [h0]
          · have htypos : fvarBoundSpec ty ≠ 0 := mt (fvarBRaw_eq_zero_iff_spec ty).mpr hty
            have hne0 : fvarBoundFuelGo (fuel - 1) acc ty ≠ 0 := by omega
            simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte]
            rcases fvarBoundFuelGo_spec (fuel - 1) (fvarBoundFuelGo (fuel - 1) acc ty) b hb with h0 | hbeq
            · left; exact h0
            · right; rw [hbeq, htyeq, fvarBoundSpec]; omega
  | _, fuel, acc, .forallE ty b _, h => by
    simp only [Expr.fvarBRaw_forallE] at h
    unfold fvarBoundFuelGo
    dsimp only
    by_cases hty : ty.fvarBRaw = 0
    · have hb : b.fvarBRaw ≠ 0 := by omega
      have hty0 : fvarBoundSpec ty = 0 := (fvarBRaw_eq_zero_iff_spec ty).mp hty
      simp only [hty, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hb, Bool.false_eq_true,
        fvarBoundSpec, hty0]
      rcases fvarBoundFuelGo_spec fuel acc b hb with h0 | heq
      · left; exact h0
      · right; rw [heq]; omega
    · simp only [beq_false_of_ne hty, Bool.false_eq_true, ↓reduceIte]
      by_cases hb : b.fvarBRaw = 0
      · have hb0 : fvarBoundSpec b = 0 := (fvarBRaw_eq_zero_iff_spec b).mp hb
        simp only [hb, beq_self_eq_true, ↓reduceIte, fvarBoundSpec, hb0]
        rcases fvarBoundFuelGo_spec fuel acc ty hty with h0 | heq
        · left; exact h0
        · right; rw [heq]; omega
      · simp only [beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte]
        by_cases hfl : fuel = 0
        · simp [hfl]
        · simp only [beq_false_of_ne hfl, Bool.false_eq_true, ↓reduceIte]
          rcases fvarBoundFuelGo_spec (fuel - 1) acc ty hty with h0 | htyeq
          · simp [h0]
          · have htypos : fvarBoundSpec ty ≠ 0 := mt (fvarBRaw_eq_zero_iff_spec ty).mpr hty
            have hne0 : fvarBoundFuelGo (fuel - 1) acc ty ≠ 0 := by omega
            simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte]
            rcases fvarBoundFuelGo_spec (fuel - 1) (fvarBoundFuelGo (fuel - 1) acc ty) b hb with h0 | hbeq
            · left; exact h0
            · right; rw [hbeq, htyeq, fvarBoundSpec]; omega
  | _, fuel, acc, .letE ty v b _, h => by
    simp only [Expr.fvarBRaw_letE] at h
    unfold fvarBoundFuelGo
    dsimp only
    by_cases hfl : fuel = 0
    · simp [hfl]
    · simp only [beq_false_of_ne hfl, Bool.false_eq_true, ↓reduceIte]
      have hstep1 :
          (if ty.fvarBRaw == 0 then acc else fvarBoundFuelGo (fuel - 1) acc ty) = 0 ∧ ty.fvarBRaw ≠ 0 ∨
          (if ty.fvarBRaw == 0 then acc else fvarBoundFuelGo (fuel - 1) acc ty) = max acc (fvarBoundSpec ty) := by
        by_cases hty : ty.fvarBRaw = 0
        · have h0 := (fvarBRaw_eq_zero_iff_spec ty).mp hty
          right; simp [hty, h0]
        · simp only [beq_false_of_ne hty, Bool.false_eq_true, ↓reduceIte]
          rcases fvarBoundFuelGo_spec (fuel - 1) acc ty hty with h0 | heq
          · exact Or.inl ⟨h0, hty⟩
          · exact Or.inr heq
      rcases hstep1 with ⟨h0, hty⟩ | hacc1
      · have hne : (ty.fvarBRaw != 0) = true := bne_iff_ne.mpr hty
        left; simp only [h0, hne, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      · have hguard1 : (ty.fvarBRaw != 0 &&
            ((if ty.fvarBRaw == 0 then acc else fvarBoundFuelGo (fuel - 1) acc ty) == 0)) = false := by
          by_cases hty : ty.fvarBRaw = 0
          · simp [hty]
          · have hpos := mt (fvarBRaw_eq_zero_iff_spec ty).mpr hty
            have hne0 : (if ty.fvarBRaw == 0 then acc else fvarBoundFuelGo (fuel - 1) acc ty) ≠ 0 := by omega
            simp only [beq_false_of_ne hne0, Bool.and_false]
        simp only [hguard1, Bool.false_eq_true, ↓reduceIte]
        generalize (if ty.fvarBRaw == 0 then acc else fvarBoundFuelGo (fuel - 1) acc ty) = acc1 at hacc1 ⊢
        have hstep2 :
            (if v.fvarBRaw == 0 then acc1 else fvarBoundFuelGo (fuel - 1) acc1 v) = 0 ∧ v.fvarBRaw ≠ 0 ∨
            (if v.fvarBRaw == 0 then acc1 else fvarBoundFuelGo (fuel - 1) acc1 v) = max acc1 (fvarBoundSpec v) := by
          by_cases hv : v.fvarBRaw = 0
          · have h0 := (fvarBRaw_eq_zero_iff_spec v).mp hv
            right; simp [hv, h0]
          · simp only [beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte]
            rcases fvarBoundFuelGo_spec (fuel - 1) acc1 v hv with h0 | heq
            · exact Or.inl ⟨h0, hv⟩
            · exact Or.inr heq
        rcases hstep2 with ⟨h0, hv⟩ | hacc2
        · have hne : (v.fvarBRaw != 0) = true := bne_iff_ne.mpr hv
          left; simp only [h0, hne, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        · have hguard2 : (v.fvarBRaw != 0 &&
              ((if v.fvarBRaw == 0 then acc1 else fvarBoundFuelGo (fuel - 1) acc1 v) == 0)) = false := by
            by_cases hv : v.fvarBRaw = 0
            · simp [hv]
            · have hpos := mt (fvarBRaw_eq_zero_iff_spec v).mpr hv
              have hne0 : (if v.fvarBRaw == 0 then acc1 else fvarBoundFuelGo (fuel - 1) acc1 v) ≠ 0 := by omega
              simp only [beq_false_of_ne hne0, Bool.and_false]
          simp only [hguard2, Bool.false_eq_true, ↓reduceIte]
          generalize (if v.fvarBRaw == 0 then acc1 else fvarBoundFuelGo (fuel - 1) acc1 v) = acc2 at hacc2 ⊢
          by_cases hb : b.fvarBRaw = 0
          · have hb0 := (fvarBRaw_eq_zero_iff_spec b).mp hb
            simp only [hb, beq_self_eq_true, ↓reduceIte, fvarBoundSpec, hb0]
            right; omega
          · simp only [beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte, fvarBoundSpec]
            rcases fvarBoundFuelGo_spec (fuel - 1) acc2 b hb with h0 | heq
            · left; exact h0
            · right; rw [heq]; omega

@[noinline, specialize md] def fvarBoundOpen {md : Mode} (e : @& Expr md) : Nat :=
  let r := fvarBoundFuelGo 5 0 e
  if r == 0 then fvarBoundMemo e else r

private theorem fvarBoundOpen_eq {md : Mode} (e : Expr md) (he : e.fvarBRaw ≠ 0) :
    fvarBoundOpen e = fvarBoundSpec e := by
  unfold fvarBoundOpen
  dsimp only
  rcases fvarBoundFuelGo_spec 5 0 e he with h0 | heq
  · simp [h0, fvarBoundMemo_eq]
  · have hpos : fvarBoundSpec e ≠ 0 := mt (fvarBRaw_eq_zero_iff_spec e).mpr he
    have hne : fvarBoundFuelGo 5 0 e ≠ 0 := by omega
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    omega

/-- O(1)-pruned hereditary `fvarBoundFO` with zero-allocation bounded open walk
and O(DAG) `PtrSet`-memoized fallback. -/
@[inline] def fvarBoundFOFast {md : Mode} (e : Expr md) : Nat :=
  if e.fvarBRaw == 0 then 0 else fvarBoundOpen e

private theorem fvarBoundFOFast_eq {md : Mode} (e : Expr md) :
    (exprMetaFO e).fvarBound = fvarBoundFOFast e := by
  rw [fvarBoundSpec_eq_meta]
  unfold fvarBoundFOFast
  by_cases hz : e.fvarBRaw = 0
  · simp [hz, (fvarBRaw_eq_zero_iff_spec e).mp hz]
  · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
    exact (fvarBoundOpen_eq e hz).symm

@[csimp] theorem fvarBoundFO_eq_fast : @fvarBoundFO = @fvarBoundFOFast := by
  funext md e
  exact fvarBoundFOFast_eq e

/-! ### Zero-alloc fuel-32 + O(DAG) `PtrSet`-memoized `letFlagsFast` and `exprMetaFOFast` -/

/-- Pure specification of `(hasLetProj, hasLet)` packed as `UInt8`:
`0` = neither, `1` = `.proj` only, `2` = contains `.letE` (short-circuits immediately). -/
def letFlagsSpec {md : Mode} : Expr md → UInt8
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => 0
  | .letE _ _ _ _ => 2
  | .proj _ _ sub => max 1 (letFlagsSpec sub)
  | .app f a => max (letFlagsSpec f) (letFlagsSpec a)
  | .lam ty body _ => max (letFlagsSpec ty) (letFlagsSpec body)
  | .forallE ty body _ => max (letFlagsSpec ty) (letFlagsSpec body)

theorem u8_max_toNat (a b : UInt8) : (max a b).toNat = max a.toNat b.toNat := by
  simp only [Max.max]
  split <;> rename_i h <;> simp_all [UInt8.le_iff_toNat_le] <;> omega

theorem u8_max_assoc (a b c : UInt8) : max (max a b) c = max a (max b c) := by
  apply UInt8.toNat_inj.mp; simp only [u8_max_toNat]; omega

theorem u8_max_comm (a b : UInt8) : max a b = max b a := by
  apply UInt8.toNat_inj.mp; simp only [u8_max_toNat]; omega

theorem u8_max_zero_left (a : UInt8) : max 0 a = a := by
  apply UInt8.toNat_inj.mp; simp only [u8_max_toNat, UInt8.toNat_zero]; omega

theorem u8_max_zero_right (a : UInt8) : max a 0 = a := by
  apply UInt8.toNat_inj.mp; simp only [u8_max_toNat, UInt8.toNat_zero]; omega

theorem u8_max_eq_left {a b : UInt8} (h : b ≤ a) : max a b = a := by
  apply UInt8.toNat_inj.mp
  have h' : b.toNat ≤ a.toNat := UInt8.le_iff_toNat_le.mp h
  simp only [u8_max_toNat]; omega

theorem u8_le_max_right (a b : UInt8) : b ≤ max a b := by
  rw [UInt8.le_iff_toNat_le, u8_max_toNat]; omega

theorem u8_max_two_right {a : UInt8} (ha : a ≤ 2) : max a 2 = 2 := by
  apply UInt8.toNat_inj.mp
  have ha' : a.toNat ≤ 2 := by simpa [UInt8.le_iff_toNat_le] using ha
  simp only [u8_max_toNat, show (2 : UInt8).toNat = 2 by decide]; omega

theorem u8_max_two_left {b : UInt8} (hb : b ≤ 2) : max 2 b = 2 := by
  rw [u8_max_comm]; exact u8_max_two_right hb

theorem letFlagsSpec_le_two : ∀ {md : Mode} (e : Expr md), letFlagsSpec e ≤ 2
  | _, .bvar _ | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => by
    simp only [letFlagsSpec]; decide
  | _, .letE _ _ _ _ => by simp only [letFlagsSpec]; decide
  | _, .proj _ _ sub => by
    have hs := letFlagsSpec_le_two sub
    rw [letFlagsSpec, UInt8.le_iff_toNat_le, u8_max_toNat]
    have hs' : (letFlagsSpec sub).toNat ≤ 2 := by simpa [UInt8.le_iff_toNat_le] using hs
    simp only [show (1 : UInt8).toNat = 1 by decide, show (2 : UInt8).toNat = 2 by decide]
    omega
  | _, .app f a => by
    have hf := letFlagsSpec_le_two f
    have ha := letFlagsSpec_le_two a
    rw [letFlagsSpec, UInt8.le_iff_toNat_le, u8_max_toNat]
    have hf' : (letFlagsSpec f).toNat ≤ 2 := by simpa [UInt8.le_iff_toNat_le] using hf
    have ha' : (letFlagsSpec a).toNat ≤ 2 := by simpa [UInt8.le_iff_toNat_le] using ha
    simp only [show (2 : UInt8).toNat = 2 by decide]; omega
  | _, .lam ty b _ => by
    have ht := letFlagsSpec_le_two ty
    have hb := letFlagsSpec_le_two b
    rw [letFlagsSpec, UInt8.le_iff_toNat_le, u8_max_toNat]
    have ht' : (letFlagsSpec ty).toNat ≤ 2 := by simpa [UInt8.le_iff_toNat_le] using ht
    have hb' : (letFlagsSpec b).toNat ≤ 2 := by simpa [UInt8.le_iff_toNat_le] using hb
    simp only [show (2 : UInt8).toNat = 2 by decide]; omega
  | _, .forallE ty b _ => by
    have ht := letFlagsSpec_le_two ty
    have hb := letFlagsSpec_le_two b
    rw [letFlagsSpec, UInt8.le_iff_toNat_le, u8_max_toNat]
    have ht' : (letFlagsSpec ty).toNat ≤ 2 := by simpa [UInt8.le_iff_toNat_le] using ht
    have hb' : (letFlagsSpec b).toNat ≤ 2 := by simpa [UInt8.le_iff_toNat_le] using hb
    simp only [show (2 : UInt8).toNat = 2 by decide]; omega

private theorem exprMetaFO_hasLetProj_eq : ∀ {md : Mode} (e : Expr md),
    (exprMetaFO e).hasLetProj = (letFlagsSpec e != 0)
  | _, .bvar _ | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | _, .letE _ _ _ _ => rfl
  | _, .proj _ _ sub => by
    simp only [exprMetaFO, letFlagsSpec]
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, true_iff]
    intro h
    have h0 := congrArg UInt8.toNat h
    rw [u8_max_toNat, show (1 : UInt8).toNat = 1 by decide, UInt8.toNat_zero] at h0
    omega
  | _, .app f a => by
    simp only [exprMetaFO, exprMetaMergeBinFO, letFlagsSpec,
      exprMetaFO_hasLetProj_eq f, exprMetaFO_hasLetProj_eq a]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, ← UInt8.toNat_inj, u8_max_toNat, UInt8.toNat_zero]
    omega
  | _, .lam ty b _ => by
    simp only [exprMetaFO, exprMetaMergeBinFO, letFlagsSpec,
      exprMetaFO_hasLetProj_eq ty, exprMetaFO_hasLetProj_eq b]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, ← UInt8.toNat_inj, u8_max_toNat, UInt8.toNat_zero]
    omega
  | _, .forallE ty b _ => by
    simp only [exprMetaFO, exprMetaMergeBinFO, letFlagsSpec,
      exprMetaFO_hasLetProj_eq ty, exprMetaFO_hasLetProj_eq b]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, ← UInt8.toNat_inj, u8_max_toNat, UInt8.toNat_zero]
    omega

private theorem exprMetaFO_hasLet_eq : ∀ {md : Mode} (e : Expr md),
    (exprMetaFO e).hasLet = (letFlagsSpec e == 2)
  | _, .bvar _ | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | _, .letE _ _ _ _ => rfl
  | _, .proj _ _ sub => by
    have hs := letFlagsSpec_le_two sub
    have hs' : (letFlagsSpec sub).toNat ≤ 2 := by simpa [UInt8.le_iff_toNat_le] using hs
    simp only [exprMetaFO, letFlagsSpec, exprMetaFO_hasLet_eq sub]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, ← UInt8.toNat_inj, u8_max_toNat,
      show (1 : UInt8).toNat = 1 by decide, show (2 : UInt8).toNat = 2 by decide]
    omega
  | _, .app f a => by
    have hf := letFlagsSpec_le_two f
    have ha := letFlagsSpec_le_two a
    have hf' : (letFlagsSpec f).toNat ≤ 2 := by simpa [UInt8.le_iff_toNat_le] using hf
    have ha' : (letFlagsSpec a).toNat ≤ 2 := by simpa [UInt8.le_iff_toNat_le] using ha
    simp only [exprMetaFO, exprMetaMergeBinFO, letFlagsSpec,
      exprMetaFO_hasLet_eq f, exprMetaFO_hasLet_eq a]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, u8_max_toNat,
      show (2 : UInt8).toNat = 2 by decide]
    omega
  | _, .lam ty b _ => by
    have ht := letFlagsSpec_le_two ty
    have hb := letFlagsSpec_le_two b
    have ht' : (letFlagsSpec ty).toNat ≤ 2 := by simpa [UInt8.le_iff_toNat_le] using ht
    have hb' : (letFlagsSpec b).toNat ≤ 2 := by simpa [UInt8.le_iff_toNat_le] using hb
    simp only [exprMetaFO, exprMetaMergeBinFO, letFlagsSpec,
      exprMetaFO_hasLet_eq ty, exprMetaFO_hasLet_eq b]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, u8_max_toNat,
      show (2 : UInt8).toNat = 2 by decide]
    omega
  | _, .forallE ty b _ => by
    have ht := letFlagsSpec_le_two ty
    have hb := letFlagsSpec_le_two b
    have ht' : (letFlagsSpec ty).toNat ≤ 2 := by simpa [UInt8.le_iff_toNat_le] using ht
    have hb' : (letFlagsSpec b).toNat ≤ 2 := by simpa [UInt8.le_iff_toNat_le] using hb
    simp only [exprMetaFO, exprMetaMergeBinFO, letFlagsSpec,
      exprMetaFO_hasLet_eq ty, exprMetaFO_hasLet_eq b]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toNat_inj, u8_max_toNat,
      show (2 : UInt8).toNat = 2 by decide]
    omega

/-- Zero-`Prod` threaded state for O(DAG) `letFlags` walk:
- `.foundLet`: scalar tag 0 (short-circuits immediately on any `.letE`)
- `.empty0` / `.empty1`: scalar tags 1/2 (zero allocation before first shared node)
- `.one sp pa node`: single recorded shared node
- `.set sp s`: dense open-addressed `PtrSet` of shared nodes with `letFlagsSpec ≤ flags`. -/
inductive LetSt (md : Mode) where
  | foundLet
  | empty0
  | empty1
  | one (seenProj : Bool) (addr : USize) (node : Expr md)
  | set (seenProj : Bool) (s : PtrSet md)

@[inline] def LetSt.flags {md : Mode} : LetSt md → UInt8
  | .foundLet => 2
  | .empty0 => 0
  | .empty1 => 1
  | .one sp _ _ => if sp then 1 else 0
  | .set sp _ => if sp then 1 else 0

def LetSt.Inv {md : Mode} : LetSt md → Prop
  | .foundLet => True
  | .empty0 => True
  | .empty1 => True
  | .one sp _ node => letFlagsSpec node ≤ (if sp then 1 else 0)
  | .set sp s => s.All (fun u => letFlagsSpec u ≤ (if sp then 1 else 0))

@[inline] def LetSt.markProj {md : Mode} : LetSt md → LetSt md
  | .foundLet => .foundLet
  | .empty0 => .empty1
  | .empty1 => .empty1
  | st@(.one true _ _) => st
  | .one false addr node => .one true addr node
  | st@(.set true _) => st
  | .set false s => .set true s

@[inline] def LetSt.isEmpty {md : Mode} : (@& LetSt md) → Bool
  | .foundLet | .empty0 | .empty1 => true
  | _ => false

@[inline] def LetSt.isFoundLet {md : Mode} : (@& LetSt md) → Bool
  | .foundLet => true
  | _ => false

theorem LetSt.markProj_flags {md : Mode} (st : LetSt md) :
    st.markProj.flags = max st.flags 1 := by
  cases st with
  | foundLet | empty0 | empty1 => simp only [LetSt.markProj, LetSt.flags]; decide
  | one sp _ _ | set sp _ => cases sp <;> (simp only [LetSt.markProj, LetSt.flags]; decide)

theorem LetSt.markProj_le {md : Mode} {st : LetSt md} (hle : st.flags ≤ 1) :
    st.markProj.flags ≤ 1 := by
  rw [LetSt.markProj_flags, UInt8.le_iff_toNat_le, u8_max_toNat]
  have h' : st.flags.toNat ≤ 1 := by simpa [UInt8.le_iff_toNat_le] using hle
  simp only [show (1 : UInt8).toNat = 1 by decide]; omega

theorem LetSt.markProj_inv {md : Mode} {st : LetSt md} (hinv : st.Inv) :
    st.markProj.Inv := by
  cases st with
  | foundLet | empty0 | empty1 => trivial
  | one sp _ node =>
    dsimp only [LetSt.Inv] at hinv
    cases sp
    · exact Nat.le_trans hinv (by decide : (0 : UInt8) ≤ 1)
    · exact hinv
  | set sp s =>
    dsimp only [LetSt.Inv] at hinv
    cases sp
    · exact hinv.mono (fun _ hu => Nat.le_trans hu (by decide : (0 : UInt8) ≤ 1))
    · exact hinv

@[noinline, specialize md]
def LetSt.recordNoLet {md : Mode} (st : LetSt md) (pa : USize) (e : @& Expr md) : LetSt md :=
  match st with
  | .foundLet => .foundLet
  | .empty0 => .one false pa e
  | .empty1 => .one true pa e
  | .one sp pa1 node1 =>
    if pa1 == pa then .one sp pa1 node1
    else
      let s0 := PtrSet.mkEmpty 32 ⟨5, rfl⟩ Expr.cap32_lt_usize
      let s1 := s0.insertNoGrow pa1 node1
      .set sp (s1.insertNoGrow pa e)
  | .set sp s => .set sp (s.insert pa e)

theorem LetSt.recordNoLet_flags {md : Mode} (st : LetSt md) (pa : USize) (e : Expr md) :
    (st.recordNoLet pa e).flags = st.flags := by
  cases st with
  | foundLet | empty0 | empty1 | set _ _ => rfl
  | one sp _ _ => unfold LetSt.recordNoLet; dsimp only; split <;> rfl

theorem LetSt.recordNoLet_inv {md : Mode} {st : LetSt md} (hinv : st.Inv)
    (pa : USize) {e : Expr md} (he : letFlagsSpec e ≤ st.flags) :
    (st.recordNoLet pa e).Inv := by
  cases st with
  | foundLet => trivial
  | empty0 => exact he
  | empty1 => exact he
  | one sp pa1 node1 =>
    dsimp only [LetSt.Inv] at hinv
    dsimp only [LetSt.flags] at he
    unfold LetSt.recordNoLet; dsimp only
    split
    · exact hinv
    · exact PtrSet.insertNoGrow_all
        (PtrSet.insertNoGrow_all
          (PtrSet.mkEmpty_all (fun u => letFlagsSpec u ≤ (if sp then 1 else 0)) 32 ⟨5, rfl⟩ Expr.cap32_lt_usize)
          pa1 hinv) pa he
  | set sp s =>
    dsimp only [LetSt.Inv] at hinv
    dsimp only [LetSt.flags] at he
    exact PtrSet.insert_all hinv pa he

@[noinline, specialize md]
def probeLetHit {md : Mode} (st : @& LetSt md) (pa : USize) (e : @& Expr md) :
    { b : Bool // b = true → st.Inv → letFlagsSpec e ≤ st.flags } :=
  match st with
  | .one _ pa1 node1 =>
    if pa1 == pa then
      match Expr.ptrDec node1 e with
      | isTrue h => ⟨true, fun _ hinv => h ▸ hinv⟩
      | isFalse _ => ⟨false, fun h _ => Bool.noConfusion h⟩
    else ⟨false, fun h _ => Bool.noConfusion h⟩
  | .set _ s =>
    match s.contains pa e with
    | ⟨true, h⟩ =>
      ⟨true, fun _ hinv => by
        obtain ⟨i, hi, heq⟩ := h rfl
        exact heq ▸ hinv i hi⟩
    | ⟨false, _⟩ => ⟨false, fun h _ => Bool.noConfusion h⟩
  | _ => ⟨false, fun h _ => Bool.noConfusion h⟩

abbrev LetOk (md : Mode) := { s : LetSt md // s.flags ≤ 1 ∧ s.Inv }
abbrev LetOut {md : Mode} (acc : UInt8) (e : Expr md) :=
  Squash { s : LetSt md // s.flags = max acc (letFlagsSpec e) ∧ s.Inv }

@[inline] def LetOut.cast {md : Mode} {acc₁ acc₂ : UInt8} {e₁ e₂ : Expr md}
    (r : LetOut acc₁ e₁) (h : max acc₁ (letFlagsSpec e₁) = max acc₂ (letFlagsSpec e₂)) :
    LetOut acc₂ e₂ :=
  Squash.lift r fun x => Squash.mk ⟨x.1, x.2.1.trans h, x.2.2⟩

theorem LetSt.flags_le_one_of_not_foundLet {md : Mode} {s : LetSt md}
    (h : s.isFoundLet = false) : s.flags ≤ 1 := by
  cases s with
  | foundLet => simp [LetSt.isFoundLet] at h
  | empty0 | empty1 => simp only [LetSt.flags]; decide
  | one sp _ _ | set sp _ => cases sp <;> (simp only [LetSt.flags]; decide)

theorem LetSt.flags_eq_two_of_foundLet {md : Mode} {s : LetSt md}
    (h : s.isFoundLet = true) : s.flags = 2 := by
  cases s with
  | foundLet => rfl
  | empty0 | empty1 | one _ _ _ | set _ _ => simp [LetSt.isFoundLet] at h

theorem u8_eq_two_of_max_eq_two {a b : UInt8} (ha : a ≤ 1) (h : (2 : UInt8) = max a b) :
    b = 2 := by
  apply UInt8.toNat_inj.mp
  have h2 := congrArg UInt8.toNat h
  rw [u8_max_toNat] at h2
  have ha' : a.toNat ≤ 1 := by simpa [UInt8.le_iff_toNat_le] using ha
  have h2c : (2 : UInt8).toNat = 2 := by decide
  omega

@[inline] def letNodeKind {md : Mode} : (@& Expr md) → UInt8
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => 0
  | .letE _ _ _ _ => 2
  | _ => 1

theorem letFlagsSpec_of_kind_zero {md : Mode} {e : Expr md} (h : letNodeKind e = 0) :
    letFlagsSpec e = 0 := by
  cases e <;> first | rfl | (simp [letNodeKind] at h)

theorem letFlagsSpec_of_kind_two {md : Mode} {e : Expr md} (h : letNodeKind e = 2) :
    letFlagsSpec e = 2 := by
  cases e <;> first | rfl | (simp [letNodeKind] at h)

@[inline] def enterLet {md : Mode} (st : LetOk md) (e : @& Expr md)
    (rec : (s : LetOk md) → LetOut s.1.flags e) : LetOut st.1.flags e :=
  let kind := letNodeKind e
  if hk0 : kind == 0 then
    Squash.mk ⟨st.1, by
      rw [letFlagsSpec_of_kind_zero (beq_iff_eq.mp hk0), u8_max_zero_right], st.2.2⟩
  else if hk2 : kind == 2 then
    Squash.mk ⟨.foundLet, by
      change (2 : UInt8) = max st.1.flags (letFlagsSpec e)
      rw [letFlagsSpec_of_kind_two (beq_iff_eq.mp hk2)]
      exact (u8_max_two_right (Nat.le_trans st.2.1 (by decide))).symm, trivial⟩
  else
    withExcl e fun excl =>
      if excl then rec st
      else Expr.withAddr e fun pa =>
        let hit : { b : Bool // b = true → st.1.Inv → letFlagsSpec e ≤ st.1.flags } :=
          if st.1.isEmpty then ⟨false, fun h _ => Bool.noConfusion h⟩
          else probeLetHit st.1 pa e
        if hh : hit.1 then
          Squash.mk ⟨st.1, (u8_max_eq_left (hit.2 hh st.2.2)).symm, st.2.2⟩
        else
          Squash.lift (rec st) fun r =>
            if r.1.isFoundLet then Squash.mk r
            else
              have hle : letFlagsSpec e ≤ r.1.flags := by
                rw [r.2.1]; exact u8_le_max_right _ _
              Squash.mk ⟨r.1.recordNoLet pa e,
                by rw [LetSt.recordNoLet_flags, r.2.1],
                LetSt.recordNoLet_inv r.2.2 pa hle⟩

@[specialize md] def letGoX {md : Mode} (st : LetOk md) (e : @& Expr md) :
    LetOut st.1.flags e :=
  match e with
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ =>
    Squash.mk ⟨st.1, by simp [letFlagsSpec, u8_max_zero_right], st.2.2⟩
  | .letE _ _ _ _ =>
    Squash.mk ⟨.foundLet, by
      change (2 : UInt8) = max st.1.flags 2
      exact (u8_max_two_right (Nat.le_trans st.2.1 (by decide))).symm, trivial⟩
  | .proj _ _ sub =>
    let st1 : LetOk md := ⟨st.1.markProj, LetSt.markProj_le st.2.1, LetSt.markProj_inv st.2.2⟩
    (enterLet st1 sub fun s => letGoX s sub).cast (by
      rw [LetSt.markProj_flags, letFlagsSpec, u8_max_assoc])
  | .app f a =>
    Squash.lift (enterLet st a fun s => letGoX s a) fun r₁ =>
      if hfl : r₁.1.isFoundLet then
        Squash.mk ⟨.foundLet, by
          have ha2 : letFlagsSpec a = 2 :=
            u8_eq_two_of_max_eq_two st.2.1 ((LetSt.flags_eq_two_of_foundLet hfl).symm.trans r₁.2.1)
          change (2 : UInt8) = max st.1.flags (letFlagsSpec (.app f a))
          rw [letFlagsSpec, ha2, u8_max_two_right (letFlagsSpec_le_two f),
            u8_max_two_right (Nat.le_trans st.2.1 (by decide))], trivial⟩
      else
        have hle₁ : r₁.1.flags ≤ 1 :=
          LetSt.flags_le_one_of_not_foundLet (Bool.eq_false_iff.mpr hfl)
        (enterLet ⟨r₁.1, hle₁, r₁.2.2⟩ f fun s => letGoX s f).cast (by
          rw [r₁.2.1, letFlagsSpec, u8_max_assoc, u8_max_comm (letFlagsSpec a)])
  | .lam ty body _ =>
    Squash.lift (enterLet st ty fun s => letGoX s ty) fun r₁ =>
      if hfl : r₁.1.isFoundLet then
        Squash.mk ⟨.foundLet, by
          have ht2 : letFlagsSpec ty = 2 :=
            u8_eq_two_of_max_eq_two st.2.1 ((LetSt.flags_eq_two_of_foundLet hfl).symm.trans r₁.2.1)
          change (2 : UInt8) = max st.1.flags (letFlagsSpec (.lam ty body _))
          rw [letFlagsSpec, ht2, u8_max_two_left (letFlagsSpec_le_two body),
            u8_max_two_right (Nat.le_trans st.2.1 (by decide))], trivial⟩
      else
        have hle₁ : r₁.1.flags ≤ 1 :=
          LetSt.flags_le_one_of_not_foundLet (Bool.eq_false_iff.mpr hfl)
        (enterLet ⟨r₁.1, hle₁, r₁.2.2⟩ body fun s => letGoX s body).cast (by
          rw [r₁.2.1, letFlagsSpec, u8_max_assoc])
  | .forallE ty body _ =>
    Squash.lift (enterLet st ty fun s => letGoX s ty) fun r₁ =>
      if hfl : r₁.1.isFoundLet then
        Squash.mk ⟨.foundLet, by
          have ht2 : letFlagsSpec ty = 2 :=
            u8_eq_two_of_max_eq_two st.2.1 ((LetSt.flags_eq_two_of_foundLet hfl).symm.trans r₁.2.1)
          change (2 : UInt8) = max st.1.flags (letFlagsSpec (.forallE ty body _))
          rw [letFlagsSpec, ht2, u8_max_two_left (letFlagsSpec_le_two body),
            u8_max_two_right (Nat.le_trans st.2.1 (by decide))], trivial⟩
      else
        have hle₁ : r₁.1.flags ≤ 1 :=
          LetSt.flags_le_one_of_not_foundLet (Bool.eq_false_iff.mpr hfl)
        (enterLet ⟨r₁.1, hle₁, r₁.2.2⟩ body fun s => letGoX s body).cast (by
          rw [r₁.2.1, letFlagsSpec, u8_max_assoc])
termination_by structural e

@[inline] def resLetOut {md : Mode} {e : Expr md} (r : LetOut 0 e) : UInt8 :=
  Quotient.lift (fun x => x.1.flags) (fun x y _ => by rw [x.2.1, y.2.1]) r

theorem resLetOut_eq {md : Mode} {e : Expr md} (r : LetOut 0 e) :
    resLetOut r = letFlagsSpec e := by
  induction r using Quotient.ind with
  | _ x => show x.1.flags = letFlagsSpec e; rw [x.2.1, u8_max_zero_left]

@[noinline, specialize md] def letFlagsMemo {md : Mode} (e : @& Expr md) : UInt8 :=
  resLetOut (letGoX ⟨.empty0, by change (0 : UInt8) ≤ 1; decide, trivial⟩ e)

theorem letFlagsMemo_eq {md : Mode} (e : Expr md) : letFlagsMemo e = letFlagsSpec e :=
  resLetOut_eq _

/-- Zero-allocation register-only fuel-32 `letFlags` walk.
`st` packs `(remainingBudget <<< 2) ||| flags` where low 2 bits encode:
`0` = running (`seenProj = false`), `1` = running (`seenProj = true`),
`2` = done (`foundLet`), `3` = bail (budget exhausted). -/
@[specialize md] def letFlagsFuelGo {md : Mode} (e : @& Expr md) (st : UInt32) : UInt32 :=
  match e with
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => st
  | .letE _ _ _ _ => 2
  | .proj _ _ sub =>
    if st < 4 then 3
    else letFlagsFuelGo sub ((st - 4) ||| 1)
  | .app f a =>
    if st < 4 then 3
    else
      let st1 := letFlagsFuelGo a (st - 4)
      if (st1 &&& 3) ≥ 2 then st1
      else letFlagsFuelGo f st1
  | .lam ty body _ =>
    if st < 4 then 3
    else
      let st1 := letFlagsFuelGo ty (st - 4)
      if (st1 &&& 3) ≥ 2 then st1
      else letFlagsFuelGo body st1
  | .forallE ty body _ =>
    if st < 4 then 3
    else
      let st1 := letFlagsFuelGo ty (st - 4)
      if (st1 &&& 3) ≥ 2 then st1
      else letFlagsFuelGo body st1
termination_by structural e

private theorem u32_and3_toNat (x : UInt32) : (x &&& 3).toNat = x.toNat % 4 := by
  rw [UInt32.toNat_and, show (3 : UInt32).toNat = 2 ^ 2 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem u32_sub4_and3 {st : UInt32} (hge : ¬ st < 4) :
    ((st - 4) &&& 3).toNat = (st &&& 3).toNat := by
  have h4 : 4 ≤ st.toNat := by
    have := mt UInt32.lt_iff_toNat_lt.mpr hge
    simp only [show (4 : UInt32).toNat = 4 by decide] at this; omega
  have hle : (4 : UInt32) ≤ st := UInt32.le_iff_toNat_le.mpr (by simpa using h4)
  rw [u32_and3_toNat, u32_and3_toNat, UInt32.toNat_sub_of_le _ _ hle,
    show (4 : UInt32).toNat = 4 by decide]
  omega

private theorem u32_or1_and3 {st : UInt32} (hle : (st &&& 3).toNat ≤ 1) :
    ((st ||| 1) &&& 3).toNat = 1 := by
  have hdist : ((st ||| 1) &&& 3) = ((st &&& 3) ||| ((1 : UInt32) &&& 3)) := by
    apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    simp only [UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or]
    cases st.toNat.testBit i <;> cases (1 : UInt32).toNat.testBit i <;>
      cases (3 : UInt32).toNat.testBit i <;> rfl
  rw [hdist, show (1 : UInt32) &&& 3 = 1 by decide]
  have h01 : (st &&& 3) = 0 ∨ (st &&& 3) = 1 := by
    have : (st &&& 3).toNat = 0 ∨ (st &&& 3).toNat = 1 := by omega
    rcases this with h0 | h1
    · exact Or.inl (UInt32.toNat_inj.mp h0)
    · exact Or.inr (UInt32.toNat_inj.mp h1)
  rcases h01 with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

private theorem letFlagsFuelGo_spec : ∀ {md : Mode} (e : Expr md) (st : UInt32),
    (st &&& 3).toNat ≤ 1 →
    ((letFlagsFuelGo e st) &&& 3).toNat = 3 ∨
    ((letFlagsFuelGo e st) &&& 3).toNat = max (st &&& 3).toNat (letFlagsSpec e).toNat
  | _, .bvar _, st, _ | _, .fvar _ _, st, _ | _, .sort _, st, _
  | _, .const _ _, st, _ | _, .lit _, st, _ => by
    right; simp [letFlagsFuelGo, letFlagsSpec]
  | _, .letE _ _ _ _, st, hst => by
    right
    simp only [letFlagsFuelGo, letFlagsSpec, show ((2 : UInt32) &&& 3).toNat = 2 by decide,
      show (2 : UInt8).toNat = 2 by decide]
    omega
  | _, .proj _ _ sub, st, hst => by
    unfold letFlagsFuelGo
    by_cases hlt : st < 4
    · left; simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hsub : ((st - 4) &&& 3).toNat ≤ 1 := by rw [u32_sub4_and3 hlt]; exact hst
      have hor : (((st - 4) ||| 1) &&& 3).toNat = 1 := u32_or1_and3 hsub
      rcases letFlagsFuelGo_spec sub ((st - 4) ||| 1) (by omega) with hb | heq
      · left; exact hb
      · right
        rw [heq, hor, letFlagsSpec, u8_max_toNat, show (1 : UInt8).toNat = 1 by decide]
        omega
  | _, .app f a, st, hst => by
    unfold letFlagsFuelGo
    by_cases hlt : st < 4
    · left; simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hsub : ((st - 4) &&& 3).toNat = (st &&& 3).toNat := u32_sub4_and3 hlt
      rcases letFlagsFuelGo_spec a (st - 4) (by omega) with hb | haeq
      · have hge2 : (letFlagsFuelGo a (st - 4) &&& 3) ≥ 2 := by
          rw [ge_iff_le, UInt32.le_iff_toNat_le, hb]; decide
        simp [hge2, hb]
      · by_cases hge2 : (letFlagsFuelGo a (st - 4) &&& 3) ≥ 2
        · simp only [hge2, ↓reduceIte]
          have h2n : 2 ≤ (letFlagsFuelGo a (st - 4) &&& 3).toNat := by
            simpa [ge_iff_le, UInt32.le_iff_toNat_le] using hge2
          have hf2 : (letFlagsSpec f).toNat ≤ 2 := by
            simpa [UInt8.le_iff_toNat_le] using letFlagsSpec_le_two f
          have ha2 : (letFlagsSpec a).toNat ≤ 2 := by
            simpa [UInt8.le_iff_toNat_le] using letFlagsSpec_le_two a
          right; rw [haeq, hsub, letFlagsSpec, u8_max_toNat]; omega
        · simp only [hge2, ↓reduceIte]
          have hlt2 : (letFlagsFuelGo a (st - 4) &&& 3).toNat < 2 := by
            have := mt UInt32.le_iff_toNat_le.mpr hge2
            simp only [show (2 : UInt32).toNat = 2 by decide] at this; omega
          rcases letFlagsFuelGo_spec f (letFlagsFuelGo a (st - 4)) (by omega) with hb | hfeq
          · left; exact hb
          · right; rw [hfeq, haeq, hsub, letFlagsSpec, u8_max_toNat]; omega
  | _, .lam ty body _, st, hst => by
    unfold letFlagsFuelGo
    by_cases hlt : st < 4
    · left; simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hsub : ((st - 4) &&& 3).toNat = (st &&& 3).toNat := u32_sub4_and3 hlt
      rcases letFlagsFuelGo_spec ty (st - 4) (by omega) with hb | hteq
      · have hge2 : (letFlagsFuelGo ty (st - 4) &&& 3) ≥ 2 := by
          rw [ge_iff_le, UInt32.le_iff_toNat_le, hb]; decide
        simp [hge2, hb]
      · by_cases hge2 : (letFlagsFuelGo ty (st - 4) &&& 3) ≥ 2
        · simp only [hge2, ↓reduceIte]
          have h2n : 2 ≤ (letFlagsFuelGo ty (st - 4) &&& 3).toNat := by
            simpa [ge_iff_le, UInt32.le_iff_toNat_le] using hge2
          have ht2 : (letFlagsSpec ty).toNat ≤ 2 := by
            simpa [UInt8.le_iff_toNat_le] using letFlagsSpec_le_two ty
          have hb2 : (letFlagsSpec body).toNat ≤ 2 := by
            simpa [UInt8.le_iff_toNat_le] using letFlagsSpec_le_two body
          right; rw [hteq, hsub, letFlagsSpec, u8_max_toNat]; omega
        · simp only [hge2, ↓reduceIte]
          have hlt2 : (letFlagsFuelGo ty (st - 4) &&& 3).toNat < 2 := by
            have := mt UInt32.le_iff_toNat_le.mpr hge2
            simp only [show (2 : UInt32).toNat = 2 by decide] at this; omega
          rcases letFlagsFuelGo_spec body (letFlagsFuelGo ty (st - 4)) (by omega) with hb | hbeq
          · left; exact hb
          · right; rw [hbeq, hteq, hsub, letFlagsSpec, u8_max_toNat]; omega
  | _, .forallE ty body _, st, hst => by
    unfold letFlagsFuelGo
    by_cases hlt : st < 4
    · left; simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hsub : ((st - 4) &&& 3).toNat = (st &&& 3).toNat := u32_sub4_and3 hlt
      rcases letFlagsFuelGo_spec ty (st - 4) (by omega) with hb | hteq
      · have hge2 : (letFlagsFuelGo ty (st - 4) &&& 3) ≥ 2 := by
          rw [ge_iff_le, UInt32.le_iff_toNat_le, hb]; decide
        simp [hge2, hb]
      · by_cases hge2 : (letFlagsFuelGo ty (st - 4) &&& 3) ≥ 2
        · simp only [hge2, ↓reduceIte]
          have h2n : 2 ≤ (letFlagsFuelGo ty (st - 4) &&& 3).toNat := by
            simpa [ge_iff_le, UInt32.le_iff_toNat_le] using hge2
          have ht2 : (letFlagsSpec ty).toNat ≤ 2 := by
            simpa [UInt8.le_iff_toNat_le] using letFlagsSpec_le_two ty
          have hb2 : (letFlagsSpec body).toNat ≤ 2 := by
            simpa [UInt8.le_iff_toNat_le] using letFlagsSpec_le_two body
          right; rw [hteq, hsub, letFlagsSpec, u8_max_toNat]; omega
        · simp only [hge2, ↓reduceIte]
          have hlt2 : (letFlagsFuelGo ty (st - 4) &&& 3).toNat < 2 := by
            have := mt UInt32.le_iff_toNat_le.mpr hge2
            simp only [show (2 : UInt32).toNat = 2 by decide] at this; omega
          rcases letFlagsFuelGo_spec body (letFlagsFuelGo ty (st - 4)) (by omega) with hb | hbeq
          · left; exact hb
          · right; rw [hbeq, hteq, hsub, letFlagsSpec, u8_max_toNat]; omega

@[noinline, specialize md] def letFlagsFast {md : Mode} (e : @& Expr md) : UInt8 :=
  let tag := letFlagsFuelGo e 128 &&& 3
  if tag == 3 then letFlagsMemo e else tag.toUInt8

private theorem letFlagsFast_eq {md : Mode} (e : Expr md) :
    letFlagsFast e = letFlagsSpec e := by
  unfold letFlagsFast
  dsimp only
  rcases letFlagsFuelGo_spec e 128 (by decide) with hb | heq
  · have h3 : (letFlagsFuelGo e 128 &&& 3) = 3 := UInt32.toNat_inj.mp hb
    simp [h3, letFlagsMemo_eq]
  · have hfl2 : (letFlagsSpec e).toNat ≤ 2 := by
      simpa [UInt8.le_iff_toNat_le] using letFlagsSpec_le_two e
    have h0 : ((128 : UInt32) &&& 3).toNat = 0 := by decide
    rw [h0] at heq
    have hne : (letFlagsFuelGo e 128 &&& 3) ≠ 3 := by
      intro h3
      have h3n := congrArg UInt32.toNat h3
      simp only [show (3 : UInt32).toNat = 3 by decide] at h3n
      omega
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, heq]
    omega

/-- Fast Lean-C implementation of `exprMetaFO`:
- `bvarBound`: O(1) via `Expr.bvarB` (with O(DAG) `bvarBoundMemo` on saturation)
- `fvarBound`: O(1) when closed (`fvarBRaw == 0`), else fuel-5 + O(DAG) `PtrSet`
- `(hasLetProj, hasLet)`: O(1) on leaves/`.letE`, else fuel-32 register walk +
  O(DAG) `PtrSet` walk short-circuiting immediately on `.letE`.
Marked `@[inline]` so callers projecting only a subset of fields (such as
`bvarBound`/`fvarBound` in `inferIOFinal`/`inferFinal`) dead-code-eliminate
unused walks and avoid `ExprMeta` struct allocation. -/
@[inline] def exprMetaFOFast {md : Mode} (e : Expr md) : ExprMeta :=
  let fl := letFlagsFast e
  ⟨e.bvarB, fvarBoundFOFast e, fl != 0, fl == 2⟩

@[csimp] theorem exprMetaFO_eq_fast : @exprMetaFO = @exprMetaFOFast := by
  funext md e
  unfold exprMetaFOFast
  cases hm : exprMetaFO e with
  | mk bb fb hlp hl =>
    have hbb : bb = e.bvarB := by
      have h1 := exprMetaFO_bvarBound_eq e
      rw [hm] at h1
      exact h1.trans (Expr.bvarB_eq e).symm
    have hfb : fb = fvarBoundFOFast e := by
      have h1 := fvarBoundFOFast_eq e
      rw [hm] at h1
      exact h1
    have hlp' : hlp = (letFlagsFast e != 0) := by
      have h1 := exprMetaFO_hasLetProj_eq e
      rw [hm, ← letFlagsFast_eq e] at h1
      exact h1
    have hl' : hl = (letFlagsFast e == 2) := by
      have h1 := exprMetaFO_hasLet_eq e
      rw [hm, ← letFlagsFast_eq e] at h1
      exact h1
    simp [hbb, hfb, hlp', hl']

@[inline] def hasFvarFOFast {md : Mode} (e : Expr md) : Bool :=
  e.fvarBRaw != 0

@[csimp] theorem hasFvarFO_eq_fast : @hasFvarFO = @hasFvarFOFast := by
  funext md e
  unfold hasFvarFO fvarBoundFO hasFvarFOFast
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', bne_iff_ne, ne_eq]
  constructor
  · intro h hz
    have h0 := (fvarBRaw_eq_zero_iff_meta e).mp hz
    rw [h0] at h; cases h
  · intro hne
    cases h : Nat.beq (exprMetaFO e).fvarBound 0 with
    | false => rfl
    | true => exact absurd ((fvarBRaw_eq_zero_iff_meta e).mpr (Nat.eq_of_beq_eq_true h)) hne

private theorem levelMaxParamFO_ne_zero : ∀ (u : Level),
    (levelMaxParamFO u != 0) = levelHasParam u
  | .zero => rfl
  | .succ u => levelMaxParamFO_ne_zero u
  | .param _ => rfl
  | .max u v => by
    simp only [levelMaxParamFO, levelHasParam, natMaxFO_eq_max_sf,
      ← levelMaxParamFO_ne_zero u, ← levelMaxParamFO_ne_zero v]
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega
  | .imax u v => by
    simp only [levelMaxParamFO, levelHasParam, natMaxFO_eq_max_sf,
      ← levelMaxParamFO_ne_zero u, ← levelMaxParamFO_ne_zero v]
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega

private theorem levelListMaxParamFO_ne_zero : ∀ (us : List Level),
    (levelListMaxParamFO us != 0) = levelsHaveParam us
  | [] => rfl
  | u :: us => by
    simp only [levelListMaxParamFO, levelsHaveParam, natMaxFO_eq_max_sf,
      ← levelMaxParamFO_ne_zero u, ← levelListMaxParamFO_ne_zero us]
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega

private theorem not_natBeq_zero_eq_bne_sf (n : Nat) : (!Nat.beq n 0) = (n != 0) := by
  cases n <;> rfl

private theorem pwMaxParamFO_pos_of_hasParams (pw : PropWhen) (h : pw.hasParams = true) :
    pwMaxParamFO pw ≠ 0 := by
  unfold pwMaxParamFO
  cases pw with
  | never => simp at h
  | ifAllZero ps =>
    simp only [PropWhen.hasParams_ifAllZero] at h
    rw [PropWhen.toList?_ifAllZero]
    have hne : PropWhen.canon ps ≠ [] := by
      intro hz
      have hi : (PropWhen.canon ps).isEmpty = true := by rw [hz]; rfl
      rw [PropWhen.isEmpty_canon] at hi
      rw [hi] at h; cases h
    cases hc : PropWhen.canon ps with
    | nil => exact absurd hc hne
    | cons p rest =>
      cases rest with
      | nil => simp
      | cons q qs => simp only [natMaxFO_eq_max_sf]; omega

private theorem exprMaxLevelParamFO_ne_zero : ∀ {md : Mode} (e : Expr md),
    (!Nat.beq (exprMaxLevelParamFO e) 0) = e.hasLP
  | _, .bvar _ => by simp [exprMaxLevelParamFO, Expr.hasLP_bvar]
  | _, .lit _ => by simp [exprMaxLevelParamFO, Expr.hasLP_lit]
  | _, .sort u => by
    simp only [exprMaxLevelParamFO, Expr.hasLP_sort, not_natBeq_zero_eq_bne_sf, levelMaxParamFO_ne_zero u]
  | _, .const n us => by
    simp only [exprMaxLevelParamFO, Expr.hasLP_const]
    cases us with
    | nil => rfl
    | cons u rest =>
      cases rest with
      | nil =>
        simp only [levelsHaveParam, Bool.or_false, not_natBeq_zero_eq_bne_sf, levelMaxParamFO_ne_zero u]
      | cons u2 us2 =>
        have h1 := levelMaxParamFO_ne_zero u
        have h2 := levelListMaxParamFO_ne_zero (u2 :: us2)
        simp only [levelsHaveParam] at h2 ⊢
        simp only [not_natBeq_zero_eq_bne_sf, natMaxFO_eq_max_sf, ← h1, ← h2]
        rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega
  | _, .fvar _ ty => by
    simp only [exprMaxLevelParamFO, Expr.hasLP_fvar, exprMaxLevelParamFO_ne_zero ty]
  | _, .app f a => by
    have hf := exprMaxLevelParamFO_ne_zero f
    have ha := exprMaxLevelParamFO_ne_zero a
    simp only [exprMaxLevelParamFO, Expr.hasLP_app, not_natBeq_zero_eq_bne_sf, natMaxFO_eq_max_sf, ← hf, ← ha]
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega
  | _, .lam ty body m => by
    have hty := exprMaxLevelParamFO_ne_zero ty
    have hb := exprMaxLevelParamFO_ne_zero body
    simp only [exprMaxLevelParamFO, Expr.hasLP_lam, not_natBeq_zero_eq_bne_sf, natMaxFO_eq_max_sf, ← hty, ← hb]
    cases hp : m.pw.hasParams with
    | true =>
      have hpos := pwMaxParamFO_pos_of_hasParams m.pw hp
      simp only [↓reduceIte, Bool.or_true, bne_iff_ne]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]
      rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega
  | _, .forallE ty body m => by
    have hty := exprMaxLevelParamFO_ne_zero ty
    have hb := exprMaxLevelParamFO_ne_zero body
    simp only [exprMaxLevelParamFO, Expr.hasLP_forallE, not_natBeq_zero_eq_bne_sf, natMaxFO_eq_max_sf, ← hty, ← hb]
    cases hp : m.pw.hasParams with
    | true =>
      have hpos := pwMaxParamFO_pos_of_hasParams m.pw hp
      simp only [↓reduceIte, Bool.or_true, bne_iff_ne]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]
      rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega
  | _, .letE ty val body _ => by
    have hty := exprMaxLevelParamFO_ne_zero ty
    have hv := exprMaxLevelParamFO_ne_zero val
    have hb := exprMaxLevelParamFO_ne_zero body
    simp only [exprMaxLevelParamFO, Expr.hasLP_letE, not_natBeq_zero_eq_bne_sf, natMaxFO_eq_max_sf, ← hty, ← hv, ← hb]
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega
  | _, .proj _ _ sub => by
    simp only [exprMaxLevelParamFO, Expr.hasLP_proj, exprMaxLevelParamFO_ne_zero sub]

@[inline] def exprHasLevelParamFOFast {md : Mode} (e : Expr md) : Bool :=
  e.hasLP

@[csimp] theorem exprHasLevelParamFO_eq_fast :
    @exprHasLevelParamFO = @exprHasLevelParamFOFast := by
  funext md e
  exact exprMaxLevelParamFO_ne_zero e

@[csimp] theorem fvarBoundDeepFO_eq_fast : @fvarBoundDeepFO = @fvarBoundFOFast := by
  funext md e
  exact fvarBoundFOFast_eq e

/-- O(1)-guarded `abstract1GoFO` for Lean C (`@[csimp]`): uses `Expr.fvarBRaw`
directly without ever walking `.fvar` type annotations (`fvarBoundFO`). -/
def abstract1GoFOFast {md : Mode} (d : Nat) (k : Nat) (e : Expr md) : Expr md :=
  let r := e.fvarBRaw
  if r < satRange && Nat.ble r d then e
  else
    match e with
    | .bvar _ => e
    | .fvar idx _ => if Nat.beq idx d then .bvar k else e
    | .sort _ => e
    | .const _ _ => e
    | .app f a =>
      .app (abstract1GoFOFast d k f) (abstract1GoFOFast d k a)
    | .lam ty body m =>
      .lam (abstract1GoFOFast d k ty) (abstract1GoFOFast d (k + 1) body) m
    | .forallE ty body m =>
      .forallE (abstract1GoFOFast d k ty) (abstract1GoFOFast d (k + 1) body) m
    | .letE ty val body lmeta =>
      .letE (abstract1GoFOFast d k ty) (abstract1GoFOFast d k val)
        (abstract1GoFOFast d (k + 1) body) lmeta
    | .lit _ => e
    | .proj s i sub => .proj s i (abstract1GoFOFast d k sub)

private theorem abstract1GoFO_self_of_fvarBRaw_le : ∀ {md : Mode} (d k : Nat) (e : Expr md),
    e.fvarBRaw < satRange → e.fvarBRaw ≤ d → abstract1GoFO d k e = e
  | _, d, k, e, hlt, hle => by
    unfold abstract1GoFO
    split
    · rfl
    · cases e with
      | bvar _ | sort _ | const _ _ | lit _ => rfl
      | fvar idx ty =>
        simp only [Expr.fvarBRaw_fvar] at hlt hle
        have hne : Nat.beq idx d = false := by
          cases hb : Nat.beq idx d with
          | false => rfl
          | true => have := Nat.eq_of_beq_eq_true hb; omega
        simp [hne]
      | app f a =>
        simp only [Expr.fvarBRaw_app] at hlt hle
        dsimp only
        rw [abstract1GoFO_self_of_fvarBRaw_le d k f (by omega) (by omega),
            abstract1GoFO_self_of_fvarBRaw_le d k a (by omega) (by omega)]
      | lam ty b m =>
        simp only [Expr.fvarBRaw_lam] at hlt hle
        dsimp only
        rw [abstract1GoFO_self_of_fvarBRaw_le d k ty (by omega) (by omega),
            abstract1GoFO_self_of_fvarBRaw_le d (k + 1) b (by omega) (by omega)]
      | forallE ty b m =>
        simp only [Expr.fvarBRaw_forallE] at hlt hle
        dsimp only
        rw [abstract1GoFO_self_of_fvarBRaw_le d k ty (by omega) (by omega),
            abstract1GoFO_self_of_fvarBRaw_le d (k + 1) b (by omega) (by omega)]
      | letE ty v b l =>
        simp only [Expr.fvarBRaw_letE] at hlt hle
        dsimp only
        rw [abstract1GoFO_self_of_fvarBRaw_le d k ty (by omega) (by omega),
            abstract1GoFO_self_of_fvarBRaw_le d k v (by omega) (by omega),
            abstract1GoFO_self_of_fvarBRaw_le d (k + 1) b (by omega) (by omega)]
      | proj s i sub =>
        simp only [Expr.fvarBRaw_proj] at hlt hle
        dsimp only
        rw [abstract1GoFO_self_of_fvarBRaw_le d k sub hlt hle]

private theorem abstract1GoFOFast_self_of_fvarBound_le : ∀ {md : Mode} (d k : Nat) (e : Expr md),
    (exprMetaFO e).fvarBound ≤ d → abstract1GoFOFast d k e = e
  | _, d, k, e, hle => by
    unfold abstract1GoFOFast
    dsimp only
    split
    · rfl
    · cases e with
      | bvar _ | sort _ | const _ _ | lit _ => rfl
      | fvar idx ty =>
        simp only [exprMetaFO, natMaxFO_eq_max_sf] at hle
        have hne : Nat.beq idx d = false := by
          cases hb : Nat.beq idx d with
          | false => rfl
          | true => have := Nat.eq_of_beq_eq_true hb; omega
        simp [hne]
      | app f a =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at hle
        dsimp only
        rw [abstract1GoFOFast_self_of_fvarBound_le d k f (by omega),
            abstract1GoFOFast_self_of_fvarBound_le d k a (by omega)]
      | lam ty b m =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at hle
        dsimp only
        rw [abstract1GoFOFast_self_of_fvarBound_le d k ty (by omega),
            abstract1GoFOFast_self_of_fvarBound_le d (k + 1) b (by omega)]
      | forallE ty b m =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at hle
        dsimp only
        rw [abstract1GoFOFast_self_of_fvarBound_le d k ty (by omega),
            abstract1GoFOFast_self_of_fvarBound_le d (k + 1) b (by omega)]
      | letE ty v b l =>
        simp only [exprMetaFO] at hle
        have hm1 : (if Nat.ble (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound then (exprMetaFO v).fvarBound else (exprMetaFO ty).fvarBound) = max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound := natMaxFO_eq_max_sf _ _
        rw [hm1] at hle
        have hm2 : (if Nat.ble (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound then (exprMetaFO b).fvarBound else max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) = max (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound := natMaxFO_eq_max_sf _ _
        rw [hm2] at hle
        dsimp only
        rw [abstract1GoFOFast_self_of_fvarBound_le d k ty (by omega),
            abstract1GoFOFast_self_of_fvarBound_le d k v (by omega),
            abstract1GoFOFast_self_of_fvarBound_le d (k + 1) b (by omega)]
      | proj s i sub =>
        simp only [exprMetaFO] at hle
        dsimp only
        rw [abstract1GoFOFast_self_of_fvarBound_le d k sub hle]

private theorem abstract1GoFO_eq_fast_aux : ∀ {md : Mode} (d k : Nat) (e : Expr md),
    abstract1GoFO d k e = abstract1GoFOFast d k e
  | _, d, k, e => by
    by_cases h1 : Nat.ble (fvarBoundFO e) d = true
    · have hle : (exprMetaFO e).fvarBound ≤ d := Nat.le_of_ble_eq_true h1
      rw [show abstract1GoFO d k e = e by unfold abstract1GoFO; simp [h1]]
      exact (abstract1GoFOFast_self_of_fvarBound_le d k e hle).symm
    · by_cases h2 : (decide (e.fvarBRaw < satRange) && Nat.ble e.fvarBRaw d) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        rw [abstract1GoFO_self_of_fvarBRaw_le d k e h2.1 (Nat.le_of_ble_eq_true h2.2)]
        unfold abstract1GoFOFast
        simp [h2.1, h2.2]
      · unfold abstract1GoFO abstract1GoFOFast
        dsimp only
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        cases e with
        | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => rfl
        | app f a => dsimp only; rw [abstract1GoFO_eq_fast_aux d k f, abstract1GoFO_eq_fast_aux d k a]
        | lam ty b m => dsimp only; rw [abstract1GoFO_eq_fast_aux d k ty, abstract1GoFO_eq_fast_aux d (k + 1) b]
        | forallE ty b m => dsimp only; rw [abstract1GoFO_eq_fast_aux d k ty, abstract1GoFO_eq_fast_aux d (k + 1) b]
        | letE ty v b l =>
          dsimp only
          rw [abstract1GoFO_eq_fast_aux d k ty, abstract1GoFO_eq_fast_aux d k v,
              abstract1GoFO_eq_fast_aux d (k + 1) b]
        | proj s i sub => dsimp only; rw [abstract1GoFO_eq_fast_aux d k sub]

@[csimp] theorem abstract1GoFO_eq_fast : @abstract1GoFO = @abstract1GoFOFast := by
  funext md d k e
  exact abstract1GoFO_eq_fast_aux d k e

@[inline] def abstract1FOFast {md : Mode} (e : Expr md) (d : Nat) (k : Nat := 0) : Expr md :=
  abstract1GoFOFast d k e

@[csimp] theorem abstract1FO_eq_fast : @abstract1FO = @abstract1FOFast := by
  funext md e d k
  unfold abstract1FO abstract1FOFast
  rw [← abstract1GoFO_eq_fast_aux d k e]
  unfold abstract1GoFO
  by_cases h : Nat.ble (fvarBoundFO e) d = true <;> simp [h]

/-- O(1)-guarded `abstractRangeGoFO` for Lean C (`@[csimp]`). -/
def abstractRangeGoFOFast {md : Mode} (d hi : Nat) (c : Nat) (e : Expr md) : Expr md :=
  let r := e.fvarBRaw
  if r < satRange && Nat.ble r d then e
  else
    match e with
    | .bvar _ => e
    | .fvar idx _ =>
      if Nat.ble d idx && Nat.blt idx hi then .bvar (c + (hi - 1 - idx)) else e
    | .sort _ => e
    | .const _ _ => e
    | .app f a =>
      .app (abstractRangeGoFOFast d hi c f) (abstractRangeGoFOFast d hi c a)
    | .lam ty body m =>
      .lam (abstractRangeGoFOFast d hi c ty) (abstractRangeGoFOFast d hi (c + 1) body) m
    | .forallE ty body m =>
      .forallE (abstractRangeGoFOFast d hi c ty) (abstractRangeGoFOFast d hi (c + 1) body) m
    | .letE ty val body lmeta =>
      .letE (abstractRangeGoFOFast d hi c ty) (abstractRangeGoFOFast d hi c val)
        (abstractRangeGoFOFast d hi (c + 1) body) lmeta
    | .lit _ => e
    | .proj s i sub => .proj s i (abstractRangeGoFOFast d hi c sub)

private theorem abstractRangeGoFO_self_of_fvarBRaw_le : ∀ {md : Mode} (d hi c : Nat) (e : Expr md),
    e.fvarBRaw < satRange → e.fvarBRaw ≤ d → abstractRangeGoFO d hi c e = e
  | _, d, hi, c, e, hlt, hle => by
    unfold abstractRangeGoFO
    split
    · rfl
    · cases e with
      | bvar _ | sort _ | const _ _ | lit _ => rfl
      | fvar idx ty =>
        simp only [Expr.fvarBRaw_fvar] at hlt hle
        have hnb : Nat.ble d idx = false := by
          cases hb : Nat.ble d idx with
          | false => rfl
          | true => have := Nat.le_of_ble_eq_true hb; omega
        simp [hnb]
      | app f a =>
        simp only [Expr.fvarBRaw_app] at hlt hle
        dsimp only
        rw [abstractRangeGoFO_self_of_fvarBRaw_le d hi c f (by omega) (by omega),
            abstractRangeGoFO_self_of_fvarBRaw_le d hi c a (by omega) (by omega)]
      | lam ty b m =>
        simp only [Expr.fvarBRaw_lam] at hlt hle
        dsimp only
        rw [abstractRangeGoFO_self_of_fvarBRaw_le d hi c ty (by omega) (by omega),
            abstractRangeGoFO_self_of_fvarBRaw_le d hi (c + 1) b (by omega) (by omega)]
      | forallE ty b m =>
        simp only [Expr.fvarBRaw_forallE] at hlt hle
        dsimp only
        rw [abstractRangeGoFO_self_of_fvarBRaw_le d hi c ty (by omega) (by omega),
            abstractRangeGoFO_self_of_fvarBRaw_le d hi (c + 1) b (by omega) (by omega)]
      | letE ty v b l =>
        simp only [Expr.fvarBRaw_letE] at hlt hle
        dsimp only
        rw [abstractRangeGoFO_self_of_fvarBRaw_le d hi c ty (by omega) (by omega),
            abstractRangeGoFO_self_of_fvarBRaw_le d hi c v (by omega) (by omega),
            abstractRangeGoFO_self_of_fvarBRaw_le d hi (c + 1) b (by omega) (by omega)]
      | proj s i sub =>
        simp only [Expr.fvarBRaw_proj] at hlt hle
        dsimp only
        rw [abstractRangeGoFO_self_of_fvarBRaw_le d hi c sub hlt hle]

private theorem abstractRangeGoFOFast_self_of_fvarBound_le : ∀ {md : Mode} (d hi c : Nat) (e : Expr md),
    (exprMetaFO e).fvarBound ≤ d → abstractRangeGoFOFast d hi c e = e
  | _, d, hi, c, e, hle => by
    unfold abstractRangeGoFOFast
    dsimp only
    split
    · rfl
    · cases e with
      | bvar _ | sort _ | const _ _ | lit _ => rfl
      | fvar idx ty =>
        simp only [exprMetaFO, natMaxFO_eq_max_sf] at hle
        have hnb : Nat.ble d idx = false := by
          cases hb : Nat.ble d idx with
          | false => rfl
          | true => have := Nat.le_of_ble_eq_true hb; omega
        simp [hnb]
      | app f a =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at hle
        dsimp only
        rw [abstractRangeGoFOFast_self_of_fvarBound_le d hi c f (by omega),
            abstractRangeGoFOFast_self_of_fvarBound_le d hi c a (by omega)]
      | lam ty b m =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at hle
        dsimp only
        rw [abstractRangeGoFOFast_self_of_fvarBound_le d hi c ty (by omega),
            abstractRangeGoFOFast_self_of_fvarBound_le d hi (c + 1) b (by omega)]
      | forallE ty b m =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at hle
        dsimp only
        rw [abstractRangeGoFOFast_self_of_fvarBound_le d hi c ty (by omega),
            abstractRangeGoFOFast_self_of_fvarBound_le d hi (c + 1) b (by omega)]
      | letE ty v b l =>
        simp only [exprMetaFO] at hle
        have hm1 : (if Nat.ble (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound then (exprMetaFO v).fvarBound else (exprMetaFO ty).fvarBound) = max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound := natMaxFO_eq_max_sf _ _
        rw [hm1] at hle
        have hm2 : (if Nat.ble (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound then (exprMetaFO b).fvarBound else max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) = max (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound := natMaxFO_eq_max_sf _ _
        rw [hm2] at hle
        dsimp only
        rw [abstractRangeGoFOFast_self_of_fvarBound_le d hi c ty (by omega),
            abstractRangeGoFOFast_self_of_fvarBound_le d hi c v (by omega),
            abstractRangeGoFOFast_self_of_fvarBound_le d hi (c + 1) b (by omega)]
      | proj s i sub =>
        simp only [exprMetaFO] at hle
        dsimp only
        rw [abstractRangeGoFOFast_self_of_fvarBound_le d hi c sub hle]

private theorem abstractRangeGoFO_eq_fast_aux : ∀ {md : Mode} (d hi c : Nat) (e : Expr md),
    abstractRangeGoFO d hi c e = abstractRangeGoFOFast d hi c e
  | _, d, hi, c, e => by
    by_cases h1 : Nat.ble (fvarBoundFO e) d = true
    · have hle : (exprMetaFO e).fvarBound ≤ d := Nat.le_of_ble_eq_true h1
      rw [show abstractRangeGoFO d hi c e = e by unfold abstractRangeGoFO; simp [h1]]
      exact (abstractRangeGoFOFast_self_of_fvarBound_le d hi c e hle).symm
    · by_cases h2 : (decide (e.fvarBRaw < satRange) && Nat.ble e.fvarBRaw d) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        rw [abstractRangeGoFO_self_of_fvarBRaw_le d hi c e h2.1 (Nat.le_of_ble_eq_true h2.2)]
        unfold abstractRangeGoFOFast
        simp [h2.1, h2.2]
      · unfold abstractRangeGoFO abstractRangeGoFOFast
        dsimp only
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        cases e with
        | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => rfl
        | app f a => dsimp only; rw [abstractRangeGoFO_eq_fast_aux d hi c f, abstractRangeGoFO_eq_fast_aux d hi c a]
        | lam ty b m => dsimp only; rw [abstractRangeGoFO_eq_fast_aux d hi c ty, abstractRangeGoFO_eq_fast_aux d hi (c + 1) b]
        | forallE ty b m => dsimp only; rw [abstractRangeGoFO_eq_fast_aux d hi c ty, abstractRangeGoFO_eq_fast_aux d hi (c + 1) b]
        | letE ty v b l =>
          dsimp only
          rw [abstractRangeGoFO_eq_fast_aux d hi c ty, abstractRangeGoFO_eq_fast_aux d hi c v,
              abstractRangeGoFO_eq_fast_aux d hi (c + 1) b]
        | proj s i sub => dsimp only; rw [abstractRangeGoFO_eq_fast_aux d hi c sub]

@[csimp] theorem abstractRangeGoFO_eq_fast : @abstractRangeGoFO = @abstractRangeGoFOFast := by
  funext md d hi c e
  exact abstractRangeGoFO_eq_fast_aux d hi c e

@[inline] def abstractRangeFOFast {md : Mode} (e : Expr md) (d k : Nat) (c : Nat := 0) : Expr md :=
  if Nat.beq k 0 then e
  else if Nat.beq k 1 then abstract1GoFOFast d c e
  else abstractRangeGoFOFast d (d + k) c e

@[csimp] theorem abstractRangeFO_eq_fast : @abstractRangeFO = @abstractRangeFOFast := by
  funext md e d k c
  unfold abstractRangeFO abstractRangeFOFast
  by_cases hk0 : Nat.beq k 0 = true
  · simp [hk0]
  · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
    rw [← abstract1GoFO_eq_fast_aux d c e, ← abstractRangeGoFO_eq_fast_aux d (d + k) c e]
    by_cases hfb : Nat.ble (fvarBoundFO e) d = true
    · simp only [hfb, ↓reduceIte]
      by_cases hk1 : Nat.beq k 1 = true
      · simp only [hk1, ↓reduceIte]; unfold abstract1GoFO; simp [hfb]
      · simp only [hk1, Bool.false_eq_true, ↓reduceIte]; unfold abstractRangeGoFO; simp [hfb]
    · simp [hfb]

/-! ## `EqFast` `@[csimp]`s -/

private theorem levelEqFO_eq_beq_ef : ∀ (a b : Level), levelEqFO a b = (a == b)
  | .zero, b => by cases b <;> rfl
  | .succ l₁, b => by
    cases b with
    | succ l₂ =>
      simp only [levelEqFO, levelEqFO_eq_beq_ef l₁ l₂]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Level.succ.injEq]
    | zero | max _ _ | imax _ _ | param _ => rfl
  | .max a₁ b₁, b => by
    cases b with
    | max a₂ b₂ =>
      simp only [levelEqFO, levelEqFO_eq_beq_ef a₁ a₂, levelEqFO_eq_beq_ef b₁ b₂]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Level.max.injEq]
    | zero | succ _ | imax _ _ | param _ => rfl
  | .imax a₁ b₁, b => by
    cases b with
    | imax a₂ b₂ =>
      simp only [levelEqFO, levelEqFO_eq_beq_ef a₁ a₂, levelEqFO_eq_beq_ef b₁ b₂]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Level.imax.injEq]
    | zero | succ _ | max _ _ | param _ => rfl
  | .param p₁, b => by
    cases b with
    | param p₂ =>
      simp only [levelEqFO]; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Level.param.injEq]
      exact ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl _⟩
    | zero | succ _ | max _ _ | imax _ _ => rfl

private theorem levelListEqFO_eq_beq_ef : ∀ (xs ys : List Level), levelListEqFO xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [levelListEqFO, levelEqFO_eq_beq_ef x y, levelListEqFO_eq_beq_ef xs ys]
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq]

private theorem natListEqFO_eq_beq_ef : ∀ (xs ys : List Nat), natListEqFO xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [natListEqFO, natListEqFO_eq_beq_ef xs ys]
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨Nat.eq_of_beq_eq_true h1, h2⟩,
           fun ⟨h1, h2⟩ => ⟨by subst h1; exact Nat.beq_refl _, h2⟩⟩

private theorem pwEqFO_eq_beq_ef (a b : PropWhen) : pwEqFO a b = (a == b) := by
  unfold pwEqFO
  cases a with
  | never =>
    cases b with
    | never => simp [PropWhen.toList?_never]
    | ifAllZero ys =>
      simp only [PropWhen.toList?_never, PropWhen.toList?_ifAllZero]
      exact (beq_false_of_ne (Ne.symm (PropWhen.ifAllZero_ne_never ys))).symm
  | ifAllZero xs =>
    cases b with
    | never =>
      simp only [PropWhen.toList?_never, PropWhen.toList?_ifAllZero]
      exact (beq_false_of_ne (PropWhen.ifAllZero_ne_never xs)).symm
    | ifAllZero ys =>
      simp only [PropWhen.toList?_ifAllZero, natListEqFO_eq_beq_ef]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
      constructor
      · intro h
        exact PropWhen.eq_of_toList (PropWhen.ifAllZero_ne_never xs) (PropWhen.ifAllZero_ne_never ys)
          (by simpa [PropWhen.toList_ifAllZero] using h)
      · intro h
        have := congrArg PropWhen.toList? h
        simpa [PropWhen.toList?_ifAllZero] using this

private theorem litEqFO_eq_beq_ef (a b : Literal) : litEqFO a b = (a == b) := by
  cases a with
  | natVal n₁ =>
    cases b with
    | natVal n₂ =>
      simp only [litEqFO]; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Literal.natVal.injEq]
      exact ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl _⟩
    | strVal _ => rfl
  | strVal s₁ =>
    cases b with
    | natVal _ => rfl
    | strVal s₂ =>
      have hs := congrFun (congrFun stringEqFO_eq_fast s₁) s₂
      unfold stringEqFOFast at hs
      simp only [litEqFO, hs]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Literal.strVal.injEq]

private theorem binderMetaEqFO_eq_beq_ef (a b : BinderMeta) : binderMetaEqFO a b = (a == b) := by
  cases a with | mk pa da =>
  cases b with | mk pb db =>
  simp only [binderMetaEqFO, pwEqFO_eq_beq_ef]
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, BinderMeta.mk.injEq]
  exact ⟨fun h => ⟨h, Subsingleton.elim da db⟩, fun h => h.1⟩

private theorem letMetaEqFO_eq_beq_ef (a b : LetMeta) : letMetaEqFO a b = (a == b) := by
  cases a with | mk na da =>
  cases b with | mk nb db =>
  cases na <;> cases nb <;>
    (simp only [letMetaEqFO, boolEqFO]; rw [Bool.eq_iff_iff];
     simp [LetMeta.mk.injEq, Subsingleton.elim da db])

private theorem exprEqFO_eq_beq_aux : ∀ {md : Mode} (a b : Expr md), exprEqFO a b = (a == b)
  | _, .bvar i₁, b => by
    cases b with
    | bvar i₂ =>
      simp only [exprEqFO]; rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Expr.bvar.injEq]
      exact ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl _⟩
    | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .fvar i₁ t₁, b => by
    cases b with
    | fvar i₂ t₂ =>
      simp only [exprEqFO, exprEqFO_eq_beq_aux t₁ t₂]; rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Expr.fvar.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨Nat.eq_of_beq_eq_true h1, h2⟩,
             fun ⟨h1, h2⟩ => ⟨by subst h1; exact Nat.beq_refl _, h2⟩⟩
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .sort u₁, b => by
    cases b with
    | sort u₂ =>
      simp only [exprEqFO, levelEqFO_eq_beq_ef]; rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, Expr.sort.injEq]
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .const n₁ us₁, b => by
    cases b with
    | const n₂ us₂ =>
      have hk := congrFun (congrFun (congrFun keyEqFO_eq_fast _) n₁) n₂
      unfold keyEqFOFast at hk
      simp only [exprEqFO, hk, levelListEqFO_eq_beq_ef]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Expr.const.injEq]
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .app f₁ a₁, b => by
    cases b with
    | app f₂ a₂ =>
      simp only [exprEqFO, exprEqFO_eq_beq_aux f₁ f₂, exprEqFO_eq_beq_aux a₁ a₂]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Expr.app.injEq]
      exact ⟨fun ⟨h2, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .lam t₁ b₁ m₁, b => by
    cases b with
    | lam t₂ b₂ m₂ =>
      simp only [exprEqFO, binderMetaEqFO_eq_beq_ef, exprEqFO_eq_beq_aux t₁ t₂, exprEqFO_eq_beq_aux b₁ b₂]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Expr.lam.injEq]
      exact ⟨fun ⟨⟨hm, ht⟩, hb⟩ => ⟨ht, hb, hm⟩, fun ⟨ht, hb, hm⟩ => ⟨⟨hm, ht⟩, hb⟩⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .forallE t₁ b₁ m₁, b => by
    cases b with
    | forallE t₂ b₂ m₂ =>
      simp only [exprEqFO, binderMetaEqFO_eq_beq_ef, exprEqFO_eq_beq_aux t₁ t₂, exprEqFO_eq_beq_aux b₁ b₂]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Expr.forallE.injEq]
      exact ⟨fun ⟨⟨hm, ht⟩, hb⟩ => ⟨ht, hb, hm⟩, fun ⟨ht, hb, hm⟩ => ⟨⟨hm, ht⟩, hb⟩⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .letE t₁ v₁ b₁ l₁, b => by
    cases b with
    | letE t₂ v₂ b₂ l₂ =>
      simp only [exprEqFO, letMetaEqFO_eq_beq_ef, exprEqFO_eq_beq_aux t₁ t₂,
        exprEqFO_eq_beq_aux v₁ v₂, exprEqFO_eq_beq_aux b₁ b₂]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Expr.letE.injEq]
      exact ⟨fun ⟨⟨⟨hl, ht⟩, hv⟩, hb⟩ => ⟨ht, hv, hb, hl⟩, fun ⟨ht, hv, hb, hl⟩ => ⟨⟨⟨hl, ht⟩, hv⟩, hb⟩⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | lit _ | proj _ _ _ => rfl
  | _, .lit l₁, b => by
    cases b with
    | lit l₂ =>
      simp only [exprEqFO, litEqFO_eq_beq_ef]; rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, Expr.lit.injEq]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | proj _ _ _ => rfl
  | _, .proj s₁ i₁ e₁, b => by
    cases b with
    | proj s₂ i₂ e₂ =>
      have hk := congrFun (congrFun (congrFun keyEqFO_eq_fast _) s₁) s₂
      unfold keyEqFOFast at hk
      simp only [exprEqFO, hk, exprEqFO_eq_beq_aux e₁ e₂]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, Expr.proj.injEq]
      exact ⟨fun ⟨⟨hi, hs⟩, he⟩ => ⟨hs, Nat.eq_of_beq_eq_true hi, he⟩,
             fun ⟨hs, hi, he⟩ => ⟨⟨by subst hi; exact Nat.beq_refl _, hs⟩, he⟩⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ => rfl

@[inline] def exprEqFOFast {md : Mode} (a b : Expr md) : Bool := a == b

@[csimp] theorem exprEqFO_eq_fast : @exprEqFO = @exprEqFOFast := by
  funext md a b
  exact exprEqFO_eq_beq_aux a b

end Ix.Kernel
