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
`Expr.hasLP`, `abstract1GoFOFast`, `abstractRangeGoFOFast`, `exprEqFOFast`).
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

private theorem bvarBRaw_eq_meta_of_lt : ∀ {md : Mode} (e : Expr md),
    e.bvarBRaw < satRange → e.bvarBRaw = (exprMetaFO e).bvarBound
  | _, .bvar i, h => by
    simp only [Expr.bvarBRaw_bvar, exprMetaFO] at h ⊢
    omega
  | _, .fvar _ _, _ => by simp [Expr.bvarBRaw_fvar, exprMetaFO]
  | _, .sort _, _ => by simp [Expr.bvarBRaw_sort, exprMetaFO]
  | _, .const _ _, _ => by simp [Expr.bvarBRaw_const, exprMetaFO]
  | _, .lit _, _ => by simp [Expr.bvarBRaw_lit, exprMetaFO]
  | _, .app f a, h => by
    simp only [Expr.bvarBRaw_app, exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at h ⊢
    have hf := bvarBRaw_eq_meta_of_lt f (by omega)
    have ha := bvarBRaw_eq_meta_of_lt a (by omega)
    rw [hf, ha]
  | _, .lam ty b m, h => by
    simp only [Expr.bvarBRaw_lam, exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at h ⊢
    have hty := bvarBRaw_eq_meta_of_lt ty (by omega)
    have hblt : b.bvarBRaw < satRange := by
      by_cases hs : b.bvarBRaw = satRange
      · simp [hs] at h; omega
      · have := b.bvarBRaw_lt; simp only [satRange] at hs ⊢; omega
    have hb := bvarBRaw_eq_meta_of_lt b hblt
    have hne : b.bvarBRaw ≠ satRange := Nat.ne_of_lt hblt
    simp only [hne, ↓reduceIte]; rw [hty, hb]
  | _, .forallE ty b m, h => by
    simp only [Expr.bvarBRaw_forallE, exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at h ⊢
    have hty := bvarBRaw_eq_meta_of_lt ty (by omega)
    have hblt : b.bvarBRaw < satRange := by
      by_cases hs : b.bvarBRaw = satRange
      · simp [hs] at h; omega
      · have := b.bvarBRaw_lt; simp only [satRange] at hs ⊢; omega
    have hb := bvarBRaw_eq_meta_of_lt b hblt
    have hne : b.bvarBRaw ≠ satRange := Nat.ne_of_lt hblt
    simp only [hne, ↓reduceIte]; rw [hty, hb]
  | _, .letE ty v b l, h => by
    simp only [Expr.bvarBRaw_letE, exprMetaFO] at h ⊢
    have hty := bvarBRaw_eq_meta_of_lt ty (by omega)
    have hv := bvarBRaw_eq_meta_of_lt v (by omega)
    have hblt : b.bvarBRaw < satRange := by
      by_cases hs : b.bvarBRaw = satRange
      · simp [hs] at h; omega
      · have := b.bvarBRaw_lt; simp only [satRange] at hs ⊢; omega
    have hb := bvarBRaw_eq_meta_of_lt b hblt
    have hne : b.bvarBRaw ≠ satRange := Nat.ne_of_lt hblt
    simp only [hne, ↓reduceIte]
    have hm1 : (if Nat.ble (exprMetaFO ty).bvarBound (exprMetaFO v).bvarBound then (exprMetaFO v).bvarBound else (exprMetaFO ty).bvarBound) = max (exprMetaFO ty).bvarBound (exprMetaFO v).bvarBound := natMaxFO_eq_max_sf _ _
    rw [hm1]
    have hm2 : (if Nat.ble (max (exprMetaFO ty).bvarBound (exprMetaFO v).bvarBound) ((exprMetaFO b).bvarBound - 1) then (exprMetaFO b).bvarBound - 1 else max (exprMetaFO ty).bvarBound (exprMetaFO v).bvarBound) = max (max (exprMetaFO ty).bvarBound (exprMetaFO v).bvarBound) ((exprMetaFO b).bvarBound - 1) := natMaxFO_eq_max_sf _ _
    rw [hm2, hty, hv, hb]
  | _, .proj _ _ sub, h => by
    simp only [Expr.bvarBRaw_proj, exprMetaFO] at h ⊢
    exact bvarBRaw_eq_meta_of_lt sub h

@[inline] def bvarBoundFOFast {md : Mode} (e : Expr md) : Nat :=
  let r := e.bvarBRaw
  if r < satRange then r else (exprMetaFO e).bvarBound

@[csimp] theorem bvarBoundFO_eq_fast : @bvarBoundFO = @bvarBoundFOFast := by
  funext md e
  unfold bvarBoundFO bvarBoundFOFast
  by_cases h : e.bvarBRaw < satRange
  · simp only [h, ↓reduceIte]; exact (bvarBRaw_eq_meta_of_lt e h).symm
  · simp only [h, ↓reduceIte]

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

/-- O(1)-pruned hereditary `fvarBoundFO` (short-circuits every closed subtree via `Expr.fvarBRaw == 0`). -/
def fvarBoundFOFast {md : Mode} (e : Expr md) : Nat :=
  if e.fvarBRaw == 0 then 0
  else match e with
    | .fvar idx ty => max (idx + 1) (fvarBoundFOFast ty)
    | .app f a => max (fvarBoundFOFast f) (fvarBoundFOFast a)
    | .lam ty b _ => max (fvarBoundFOFast ty) (fvarBoundFOFast b)
    | .forallE ty b _ => max (fvarBoundFOFast ty) (fvarBoundFOFast b)
    | .letE ty v b _ => max (max (fvarBoundFOFast ty) (fvarBoundFOFast v)) (fvarBoundFOFast b)
    | .proj _ _ sub => fvarBoundFOFast sub
    | .bvar _ | .sort _ | .const _ _ | .lit _ => 0

private theorem fvarBoundFOFast_eq : ∀ {md : Mode} (e : Expr md),
    (exprMetaFO e).fvarBound = fvarBoundFOFast e
  | _, e => by
    unfold fvarBoundFOFast
    by_cases hz : e.fvarBRaw = 0
    · simp [hz, (fvarBRaw_eq_zero_iff_meta e).mp hz]
    · have hbeq : (e.fvarBRaw == 0) = false := beq_false_of_ne hz
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases e with
      | bvar _ => simp [Expr.fvarBRaw_bvar] at hz
      | sort _ => simp [Expr.fvarBRaw_sort] at hz
      | const _ _ => simp [Expr.fvarBRaw_const] at hz
      | lit _ => simp [Expr.fvarBRaw_lit] at hz
      | fvar idx ty =>
        simp only [exprMetaFO, natMaxFO_eq_max_sf, fvarBoundFOFast_eq ty]
      | app f a =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf,
          fvarBoundFOFast_eq f, fvarBoundFOFast_eq a]
      | lam ty b _ =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf,
          fvarBoundFOFast_eq ty, fvarBoundFOFast_eq b]
      | forallE ty b _ =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf,
          fvarBoundFOFast_eq ty, fvarBoundFOFast_eq b]
      | letE ty v b _ =>
        simp only [exprMetaFO]
        have hm1 : (if Nat.ble (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound then (exprMetaFO v).fvarBound else (exprMetaFO ty).fvarBound) = max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound := natMaxFO_eq_max_sf _ _
        rw [hm1]
        have hm2 : (if Nat.ble (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound then (exprMetaFO b).fvarBound else max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) = max (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound := natMaxFO_eq_max_sf _ _
        rw [hm2, fvarBoundFOFast_eq ty, fvarBoundFOFast_eq v, fvarBoundFOFast_eq b]
      | proj _ _ sub =>
        simp only [exprMetaFO, fvarBoundFOFast_eq sub]

@[csimp] theorem fvarBoundFO_eq_fast : @fvarBoundFO = @fvarBoundFOFast := by
  funext md e
  exact fvarBoundFOFast_eq e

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
