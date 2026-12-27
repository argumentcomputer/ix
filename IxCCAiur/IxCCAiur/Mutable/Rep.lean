import Aiur.Mutable.AST
import IxCC.Fir.Syntax

set_option autoImplicit false

/-! # Mutable Aiur Representation for Perceus/FBIP (`IxCCAiur.Mutable.Rep`)

Value representation, intrusive reference-counted + free-list heap cell layout,
injective naming conventions, constructor table lookup, and validity proof for
lowering `IxCC.Own.Plain` to `Aiur.Mutable`:

- `enum OptCell { None, Some(&mut Cell) }` — optional mutable cell pointer (free-list head and reset slots)
- `enum Val { N(Field, Field), E, C0(Field), Arr0, P(&mut Cell) }` — uniform tagged value
  (64-bit `Nat` / `UInt8` / `UInt16` / `UInt32` / `UInt64` carried as 32-bit limbs `(lo, hi)`,
  empty array `Arr0` distinct from nullary user constructors `C0`)
- `enum ObjBody { Shell, Arr(Field, &mut [Val]), B<idx>(Val, ..., Val), ... }` — heap object payload
  for dynamic arrays (`(len, data)` where `slice_len(data)` is capacity) and non-nullary constructors
- `enum Cell { Live(Field, ObjBody), Free(OptCell) }` — intrusive RC + free-list node in a single mutable cell bucket

Because recursive references from `Cell` go strictly through `MutTy.mutPtr` and
`MutTy.mutSlice` (both finite-width pointer leaves), every enum declaration has a
finite inline layout (`repEnums_valid`).
-/

namespace IxCCAiur.Mutable

open Aiur.Mutable
open IxCC.Fir (FunId)
open IxCC.Key (CtorKey)

/-- Full 64-bit `Nat` and fixed-width word (`UInt8`/`UInt16`/`UInt32`/`UInt64`) limit:
values `< 2^64` are represented as 32-bit limb pairs `(lo, hi)` with `lo, hi < limbLimit`. -/
def natLimit : Nat := 2 ^ 64

/-- Exclusive upper bound (`2^32`) for each 32-bit limb of a 64-bit value. -/
def limbLimit : Nat := 2 ^ 32

/-- Exclusive upper bound (`2^31`) for single-`Field` runtime quantities (cell reference
counts, array lengths, capacities, and indices). -/
def rcLimit : Nat := 2 ^ 31

/-- Exclusive upper bound (`2^63`) for public Goldilocks `Field` inputs/outputs at `entryE`. -/
def fieldEntryLimit : Nat := 2 ^ 63

/-! ## Injective Naming Helpers -/

/-- Decimal digits of `n`, most significant first (provably injective). -/
def natDigits (n : Nat) : List Char :=
  if _h : n < 10 then [Nat.digitChar n]
  else natDigits (n / 10) ++ [Nat.digitChar (n % 10)]
termination_by n
decreasing_by omega

def funName (f : FunId) : String := String.ofList ('f' :: natDigits f)
def entryName (i : Nat) : String := String.ofList ('m' :: 'a' :: 'i' :: 'n' :: natDigits i)
def jpFunName (f : FunId) (uid : Nat) : String :=
  String.ofList ('j' :: natDigits f ++ '_' :: natDigits uid)
def localName (n : Nat) : String := String.ofList ('l' :: natDigits n)
def entryParamName (n : Nat) : String := String.ofList ('x' :: natDigits n)
def slotName (s : Nat) : String := String.ofList ('s' :: natDigits s)
def bodyCtorName (idx : Nat) : String := String.ofList ('B' :: natDigits idx)
def bodyCtorOfIdx (idx : Nat) : String := bodyCtorName idx
def fieldPatName (j : Nat) : String := String.ofList ('_' :: 'f' :: natDigits j)
def flParamName : String := "fl"

private theorem digitChar_inj {a b : Nat} (ha : a < 10) (hb : b < 10)
    (h : Nat.digitChar a = Nat.digitChar b) : a = b := by
  have : ∀ x : Fin 10, ∀ y : Fin 10, Nat.digitChar x.1 = Nat.digitChar y.1 → x = y := by decide
  have := this ⟨a, ha⟩ ⟨b, hb⟩ h
  exact congrArg Fin.val this

private theorem digitChar_ne_underscore {a : Nat} (ha : a < 10) : Nat.digitChar a ≠ '_' := by
  have : ∀ x : Fin 10, Nat.digitChar x.1 ≠ '_' := by decide
  exact this ⟨a, ha⟩

private theorem digitChar_ne_l {a : Nat} (ha : a < 10) : Nat.digitChar a ≠ 'l' := by
  have : ∀ x : Fin 10, Nat.digitChar x.1 ≠ 'l' := by decide
  exact this ⟨a, ha⟩

theorem natDigits_ne_nil (n : Nat) : natDigits n ≠ [] := by
  unfold natDigits
  split <;> simp

theorem natDigits_no_underscore : ∀ n c, c ∈ natDigits n → c ≠ '_' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    unfold natDigits at hc
    split at hc
    · simp only [List.mem_singleton] at hc
      subst hc
      exact digitChar_ne_underscore ‹_›
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hl | rfl
      · exact ih (n / 10) (by omega) c hl
      · exact digitChar_ne_underscore (Nat.mod_lt n (by omega))

theorem natDigits_no_l : ∀ n c, c ∈ natDigits n → c ≠ 'l' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    unfold natDigits at hc
    split at hc
    · simp only [List.mem_singleton] at hc
      subst hc
      exact digitChar_ne_l ‹_›
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hl | rfl
      · exact ih (n / 10) (by omega) c hl
      · exact digitChar_ne_l (Nat.mod_lt n (by omega))

theorem natDigits_inj : ∀ {i j : Nat}, natDigits i = natDigits j → i = j := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro j h
    unfold natDigits at h
    split at h <;> split at h
    · simp only [List.cons.injEq, and_true] at h
      exact digitChar_inj ‹_› ‹_› h
    · next hi hj =>
      have hlen := congrArg List.length h
      simp only [List.length_singleton, List.length_append] at hlen
      have hpos : 0 < (natDigits (j / 10)).length :=
        List.length_pos_of_ne_nil (natDigits_ne_nil (j / 10))
      omega
    · next hi hj =>
      have hlen := congrArg List.length h
      simp only [List.length_singleton, List.length_append] at hlen
      have hpos : 0 < (natDigits (i / 10)).length :=
        List.length_pos_of_ne_nil (natDigits_ne_nil (i / 10))
      omega
    · next hi hj =>
      have hl := List.append_inj_right' h rfl
      simp only [List.cons.injEq, and_true] at hl
      have hmod : i % 10 = j % 10 :=
        digitChar_inj (Nat.mod_lt i (by omega)) (Nat.mod_lt j (by omega)) hl
      rw [hl] at h
      have hp := List.append_cancel_right h
      have hdiv : i / 10 = j / 10 := ih (i / 10) (by omega) hp
      omega

private theorem split_at_sep {α : Type} {sep : α} :
    ∀ {a₁ a₂ b₁ b₂ : List α},
      (∀ x ∈ a₁, x ≠ sep) → (∀ x ∈ a₂, x ≠ sep) →
      a₁ ++ sep :: b₁ = a₂ ++ sep :: b₂ → a₁ = a₂ ∧ b₁ = b₂
  | [], [], _, _, _, _, h => by simpa using h
  | [], x :: _, _, _, _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1.symm (h2 x List.mem_cons_self)
  | x :: _, [], _, _, h1, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (h1 x List.mem_cons_self)
  | x :: xs, y :: ys, b₁, b₂, h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, htail⟩ := h
    obtain ⟨ha, hb⟩ := split_at_sep
      (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
      (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) htail
    exact ⟨congrArg (x :: ·) ha, hb⟩

theorem funName_inj {i j : FunId} (h : funName i = funName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [funName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj h1

theorem entryName_inj {i j : Nat} (h : entryName i = entryName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [entryName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj h1

theorem jpFunName_inj {f₁ f₂ : FunId} {u₁ u₂ : Nat}
    (h : jpFunName f₁ u₁ = jpFunName f₂ u₂) : f₁ = f₂ ∧ u₁ = u₂ := by
  have h1 := congrArg String.toList h
  simp only [jpFunName, String.toList_ofList, List.cons_append, List.cons.injEq, true_and] at h1
  obtain ⟨hf, hu⟩ := split_at_sep (natDigits_no_underscore f₁) (natDigits_no_underscore f₂) h1
  exact ⟨natDigits_inj hf, natDigits_inj hu⟩

theorem localName_inj {i j : Nat} (h : localName i = localName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [localName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj h1

theorem entryParamName_inj {i j : Nat} (h : entryParamName i = entryParamName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [entryParamName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj h1

theorem slotName_inj {i j : Nat} (h : slotName i = slotName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [slotName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj h1

theorem bodyCtorName_inj {i j : Nat} (h : bodyCtorName i = bodyCtorName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [bodyCtorName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj h1

theorem bodyCtorOfIdx_inj {i j : Nat} (h : bodyCtorOfIdx i = bodyCtorOfIdx j) : i = j :=
  bodyCtorName_inj h

theorem fieldPatName_inj {i j : Nat} (h : fieldPatName i = fieldPatName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [fieldPatName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj h1

theorem bodyCtorName_ne_shell (idx : Nat) : bodyCtorName idx ≠ "Shell" := by
  intro h
  have h1 := congrArg String.toList h
  simp [bodyCtorName] at h1

theorem bodyCtorName_ne_arr (idx : Nat) : bodyCtorName idx ≠ "Arr" := by
  intro h
  have h1 := congrArg String.toList h
  simp [bodyCtorName] at h1

theorem localName_ne_slotName (n s : Nat) : localName n ≠ slotName s := by
  intro h
  have h1 := congrArg String.toList h
  simp [localName, slotName] at h1

theorem localName_ne_fl (n : Nat) : localName n ≠ flParamName := by
  intro h
  have h1 := congrArg String.toList h
  simp [localName, flParamName] at h1

theorem slotName_ne_fl (s : Nat) : slotName s ≠ flParamName := by
  intro h
  have h1 := congrArg String.toList h
  simp [slotName, flParamName] at h1

theorem entryParamName_ne_fl (n : Nat) : entryParamName n ≠ flParamName := by
  intro h
  have h1 := congrArg String.toList h
  simp [entryParamName, flParamName] at h1

theorem funName_ne_fl (f : FunId) : funName f ≠ flParamName := by
  intro h
  have h1 := congrArg String.toList h
  simp only [funName, flParamName, String.toList_ofList] at h1
  have h2 : natDigits f = ['l'] := by
    have : 'f' :: natDigits f = ['f', 'l'] := h1
    exact (List.cons.inj this).2
  have hl : 'l' ∈ natDigits f := by rw [h2]; exact List.mem_cons_self
  exact natDigits_no_l f 'l' hl rfl

theorem funName_ne_entryName (f : FunId) (i : Nat) : funName f ≠ entryName i := by
  intro h
  have h1 := congrArg String.toList h
  simp [funName, entryName] at h1

theorem funName_ne_jpFunName (f g : FunId) (uid : Nat) : funName f ≠ jpFunName g uid := by
  intro h
  have h1 := congrArg String.toList h
  simp [funName, jpFunName] at h1

theorem entryName_ne_jpFunName (i : Nat) (f : FunId) (uid : Nat) :
    entryName i ≠ jpFunName f uid := by
  intro h
  have h1 := congrArg String.toList h
  simp [entryName, jpFunName] at h1

theorem fieldPatName_ne_fl (j : Nat) : fieldPatName j ≠ flParamName := by
  intro h
  have h1 := congrArg String.toList h
  simp [fieldPatName, flParamName] at h1

theorem fieldPatName_ne_localName (j n : Nat) : fieldPatName j ≠ localName n := by
  intro h
  have h1 := congrArg String.toList h
  simp [fieldPatName, localName] at h1

theorem fieldPatName_ne_slotName (j s : Nat) : fieldPatName j ≠ slotName s := by
  intro h
  have h1 := congrArg String.toList h
  simp [fieldPatName, slotName] at h1

/-! ## `Aiur.Mutable` Types and Enum Declarations -/

def optCellEnumName : String := "OptCell"
def valEnumName : String := "Val"
def objBodyEnumName : String := "ObjBody"
def cellEnumName : String := "Cell"

def optCellTy : MutTy := .enum optCellEnumName
def mutOptCellTy : MutTy := .mutPtr optCellTy
def valTy : MutTy := .enum valEnumName
def mutValSliceTy : MutTy := .mutSlice valTy
def objBodyTy : MutTy := .enum objBodyEnumName
def cellTy : MutTy := .enum cellEnumName
def mutCellTy : MutTy := .mutPtr cellTy
def unitTy : MutTy := .tuple []

def optCellDecl : MutEnumDecl :=
  { name := optCellEnumName
    constructors := [
      { name := "None", fields := [] },
      { name := "Some", fields := [mutCellTy] }
    ] }

def valDecl : MutEnumDecl :=
  { name := valEnumName
    constructors := [
      { name := "N", fields := [.field, .field] },
      { name := "E", fields := [] },
      { name := "C0", fields := [.field] },
      { name := "Arr0", fields := [] },
      { name := "P", fields := [mutCellTy] }
    ] }

/-- Non-nullary constructor payloads `B<idx>(Val, ..., Val)` indexed by position in `ctors`. -/
def payloadCtorDeclsAux : Nat → List IxCC.Lam.CtorInfo → List MutConstructorDecl
  | _, [] => []
  | idx, info :: rest =>
    if info.arity > 0 then
      { name := bodyCtorName idx, fields := List.replicate info.arity valTy } ::
        payloadCtorDeclsAux (idx + 1) rest
    else
      payloadCtorDeclsAux (idx + 1) rest

def payloadCtorDecls (ctors : List IxCC.Lam.CtorInfo) : List MutConstructorDecl :=
  payloadCtorDeclsAux 0 ctors

def objBodyDecl (ctors : List IxCC.Lam.CtorInfo) : MutEnumDecl :=
  { name := objBodyEnumName
    constructors :=
      { name := "Shell", fields := [] } ::
      { name := "Arr", fields := [.field, mutValSliceTy] } ::
      payloadCtorDecls ctors }

def cellDecl : MutEnumDecl :=
  { name := cellEnumName
    constructors := [
      { name := "Live", fields := [.field, objBodyTy] },
      { name := "Free", fields := [optCellTy] }
    ] }

/-- Complete `Aiur.Mutable` enum declarations for the Perceus/FBIP heap representation. -/
def repEnums (ctors : List IxCC.Lam.CtorInfo) : MutDeclarations :=
  [optCellDecl, valDecl, objBodyDecl ctors, cellDecl]

/-! ## Constructor Table Lookup and Distinctness -/

/-- Decidable duplicate detector (returns `true` iff every element is distinct). -/
def allDistinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

theorem allDistinct_iff_nodup {α : Type} [DecidableEq α] :
    ∀ (l : List α), allDistinct l = true ↔ l.Nodup
  | [] => by simp [allDistinct]
  | x :: xs => by
    have hmem : (xs.contains x = false) ↔ x ∉ xs := by simp
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', hmem,
      List.nodup_cons, allDistinct_iff_nodup xs]

def ctorEntryAux : Nat → List IxCC.Lam.CtorInfo → CtorKey → Option (Nat × IxCC.Lam.CtorInfo)
  | _, [], _ => none
  | idx, e :: rest, k =>
    if e.key == k then some (idx, e) else ctorEntryAux (idx + 1) rest k

def ctorEntry? (ctors : List IxCC.Lam.CtorInfo) (key : CtorKey) :
    Option (Nat × IxCC.Lam.CtorInfo) :=
  ctorEntryAux 0 ctors key

def ctorIdx? (ctors : List IxCC.Lam.CtorInfo) (key : CtorKey) : Option Nat :=
  (ctorEntry? ctors key).map Prod.fst

theorem ctorEntryAux_sound :
    ∀ (base : Nat) (l : List IxCC.Lam.CtorInfo) (k : CtorKey)
      (idx : Nat) (e : IxCC.Lam.CtorInfo),
      ctorEntryAux base l k = some (idx, e) →
      base ≤ idx ∧ l[idx - base]? = some e ∧ e.key = k
  | _, [], _, _, _, h => by simp [ctorEntryAux] at h
  | base, x :: xs, k, idx, e, h => by
    unfold ctorEntryAux at h
    by_cases hk : x.key = k
    · simp only [hk, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.le_refl _, by simp, hk⟩
    · simp only [hk, beq_iff_eq, ↓reduceIte] at h
      obtain ⟨hle, hget, heq⟩ := ctorEntryAux_sound (base + 1) xs k idx e h
      have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
      refine ⟨by omega, ?_, heq⟩
      rw [hsub]
      simpa using hget

theorem ctorEntry?_sound {ctors : List IxCC.Lam.CtorInfo} {k : CtorKey}
    {idx : Nat} {e : IxCC.Lam.CtorInfo}
    (h : ctorEntry? ctors k = some (idx, e)) :
    ctors[idx]? = some e ∧ e.key = k := by
  obtain ⟨_, hget, heq⟩ := ctorEntryAux_sound 0 ctors k idx e h
  simpa using ⟨hget, heq⟩

theorem ctorEntryAux_complete :
    ∀ (base : Nat) (l : List IxCC.Lam.CtorInfo) (k : CtorKey)
      (j : Nat) (e : IxCC.Lam.CtorInfo),
      (l.map (·.key)).Nodup → l[j]? = some e → e.key = k →
      ctorEntryAux base l k = some (base + j, e)
  | _, [], _, _, _, _, hget, _ => by simp at hget
  | base, x :: xs, k, 0, e, _, hget, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp [ctorEntryAux, hk]
  | base, x :: xs, k, j + 1, e, hnd, hget, hk => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hmem : e ∈ xs := List.mem_of_getElem? hget
    have hne : x.key ≠ k := by
      intro heq
      apply hnd.1
      rw [heq, ← hk]
      exact List.mem_map.mpr ⟨e, hmem, rfl⟩
    unfold ctorEntryAux
    simp only [hne, beq_iff_eq, ↓reduceIte]
    have ih := ctorEntryAux_complete (base + 1) xs k j e hnd.2 hget hk
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem ctorEntry?_complete {ctors : List IxCC.Lam.CtorInfo} {idx : Nat}
    {e : IxCC.Lam.CtorInfo} (hnd : (ctors.map (·.key)).Nodup)
    (hget : ctors[idx]? = some e) :
    ctorEntry? ctors e.key = some (idx, e) := by
  simpa [ctorEntry?] using ctorEntryAux_complete 0 ctors e.key idx e hnd hget rfl

theorem ctorIdx?_sound {ctors : List IxCC.Lam.CtorInfo} {k : CtorKey} {idx : Nat}
    (h : ctorIdx? ctors k = some idx) :
    ∃ e, ctors[idx]? = some e ∧ e.key = k := by
  unfold ctorIdx? at h
  cases he : ctorEntry? ctors k with
  | none => simp [he] at h
  | some p =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨p.2, ctorEntry?_sound he⟩

theorem ctorIdx?_inj {ctors : List IxCC.Lam.CtorInfo} {k₁ k₂ : CtorKey} {idx : Nat}
    (h₁ : ctorIdx? ctors k₁ = some idx) (h₂ : ctorIdx? ctors k₂ = some idx) :
    k₁ = k₂ := by
  obtain ⟨e₁, hg₁, hk₁⟩ := ctorIdx?_sound h₁
  obtain ⟨e₂, hg₂, hk₂⟩ := ctorIdx?_sound h₂
  rw [hg₁, Option.some.injEq] at hg₂
  subst hg₂
  exact hk₁.symm.trans hk₂

/-! ## Lookup and Validity Proofs for `repEnums` -/

@[simp] theorem repEnums_findEnum_optCell (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findEnum? optCellEnumName = some optCellDecl := rfl

@[simp] theorem repEnums_findEnum_val (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findEnum? valEnumName = some valDecl := rfl

@[simp] theorem repEnums_findEnum_objBody (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findEnum? objBodyEnumName = some (objBodyDecl ctors) := rfl

@[simp] theorem repEnums_findEnum_cell (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findEnum? cellEnumName = some cellDecl := rfl

private theorem payloadCtorDeclsAux_mem :
    ∀ (base : Nat) (ctors : List IxCC.Lam.CtorInfo) (c : MutConstructorDecl),
      c ∈ payloadCtorDeclsAux base ctors →
      ∃ idx, base ≤ idx ∧ c.name = bodyCtorName idx ∧ ∀ ty ∈ c.fields, ty = valTy
  | _, [], _, h => by simp [payloadCtorDeclsAux] at h
  | base, info :: rest, c, h => by
    unfold payloadCtorDeclsAux at h
    split at h
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact ⟨base, Nat.le_refl _, rfl, fun ty hty => List.eq_of_mem_replicate hty⟩
      · obtain ⟨idx, hle, hnm, hf⟩ := payloadCtorDeclsAux_mem (base + 1) rest c hrest
        exact ⟨idx, by omega, hnm, hf⟩
    · obtain ⟨idx, hle, hnm, hf⟩ := payloadCtorDeclsAux_mem (base + 1) rest c h
      exact ⟨idx, by omega, hnm, hf⟩

private theorem payloadCtorDeclsAux_names_nodup :
    ∀ (base : Nat) (ctors : List IxCC.Lam.CtorInfo),
      ((payloadCtorDeclsAux base ctors).map MutConstructorDecl.name).Nodup
  | _, [] => List.nodup_nil
  | base, info :: rest => by
    unfold payloadCtorDeclsAux
    split
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, payloadCtorDeclsAux_names_nodup (base + 1) rest⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨c, hc, hname⟩ := hmem
      obtain ⟨idx, hle, hcn, _⟩ := payloadCtorDeclsAux_mem (base + 1) rest c hc
      have heq : idx = base := bodyCtorName_inj (hcn.symm.trans hname)
      omega
    · exact payloadCtorDeclsAux_names_nodup (base + 1) rest

private theorem payloadCtorDeclsAux_find? :
    ∀ (base : Nat) (ctors : List IxCC.Lam.CtorInfo) (j : Nat) (info : IxCC.Lam.CtorInfo),
      ctors[j]? = some info → info.arity > 0 →
      (payloadCtorDeclsAux base ctors).find? (·.name == bodyCtorName (base + j)) =
        some { name := bodyCtorName (base + j), fields := List.replicate info.arity valTy }
  | _, [], _, _, hget, _ => by simp at hget
  | base, x :: xs, 0, info, hget, hpos => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp [payloadCtorDeclsAux, hpos]
  | base, x :: xs, j + 1, info, hget, hpos => by
    simp only [List.getElem?_cons_succ] at hget
    have hadd : base + (j + 1) = (base + 1) + j := by omega
    rw [hadd]
    unfold payloadCtorDeclsAux
    split
    · have hne : bodyCtorName base ≠ bodyCtorName (base + 1 + j) := by
        intro heq
        have := bodyCtorName_inj heq
        omega
      have hbeq : (bodyCtorName base == bodyCtorName (base + 1 + j)) = false :=
        beq_false_of_ne hne
      simp only [List.find?_cons, hbeq]
      exact payloadCtorDeclsAux_find? (base + 1) xs j info hget hpos
    · exact payloadCtorDeclsAux_find? (base + 1) xs j info hget hpos

theorem repEnums_findConstructor_body {ctors : List IxCC.Lam.CtorInfo} {idx : Nat}
    {info : IxCC.Lam.CtorInfo} (hget : ctors[idx]? = some info) (hpos : info.arity > 0) :
    (repEnums ctors).findConstructor? objBodyEnumName (bodyCtorName idx) =
      some { name := bodyCtorName idx, fields := List.replicate info.arity valTy } := by
  unfold MutDeclarations.findConstructor?
  rw [repEnums_findEnum_objBody]
  simp only [bind, Option.bind, objBodyDecl, payloadCtorDecls, List.find?_cons]
  have hneShell : ("Shell" == bodyCtorName idx) = false :=
    beq_false_of_ne (Ne.symm (bodyCtorName_ne_shell idx))
  have hneArr : ("Arr" == bodyCtorName idx) = false :=
    beq_false_of_ne (Ne.symm (bodyCtorName_ne_arr idx))
  rw [hneShell, hneArr]
  simpa using payloadCtorDeclsAux_find? 0 ctors idx info hget hpos

private theorem duplicateName_none_of_nodup :
    ∀ (xs seen : List String), xs.Nodup → (∀ x ∈ xs, x ∉ seen) →
      Aiur.duplicateName xs seen = none
  | [], _, _, _ => rfl
  | x :: xs, seen, hnd, hdisj => by
    rw [List.nodup_cons] at hnd
    have hx : x ∉ seen := hdisj x List.mem_cons_self
    simp only [Aiur.duplicateName, hx, ↓reduceIte]
    apply duplicateName_none_of_nodup xs (x :: seen) hnd.2
    intro y hy
    simp only [List.mem_cons, not_or]
    exact ⟨fun heq => hnd.1 (heq ▸ hy), hdisj y (List.mem_cons_of_mem x hy)⟩

private theorem checkNames_optCellTy (ctors : List IxCC.Lam.CtorInfo) :
    optCellTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, optCellTy]

private theorem checkNames_valTy (ctors : List IxCC.Lam.CtorInfo) :
    valTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, valTy]

private theorem checkNames_mutValSliceTy (ctors : List IxCC.Lam.CtorInfo) :
    mutValSliceTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, mutValSliceTy, valTy]

private theorem checkNames_objBodyTy (ctors : List IxCC.Lam.CtorInfo) :
    objBodyTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, objBodyTy]

private theorem checkNames_cellTy (ctors : List IxCC.Lam.CtorInfo) :
    cellTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, cellTy]

private theorem checkNames_mutCellTy (ctors : List IxCC.Lam.CtorInfo) :
    mutCellTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, mutCellTy, cellTy]

private theorem forIn_yield_ok {α ε : Type} {f : α → PUnit → Except ε (ForInStep PUnit)} :
    ∀ (xs : List α), (∀ x ∈ xs, f x PUnit.unit = .ok (.yield PUnit.unit)) →
      forIn xs PUnit.unit f = .ok PUnit.unit
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hrest := forIn_yield_ok xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simpa [List.forIn_cons, hx, bind, Except.bind] using hrest

private theorem checkMutEnum_optCell (ctors : List IxCC.Lam.CtorInfo) :
    checkMutEnum (repEnums ctors) optCellDecl = .ok () := by
  unfold checkMutEnum
  simp [optCellDecl, optCellEnumName, Aiur.duplicateName, List.forIn_cons, List.forIn_nil,
    checkNames_mutCellTy, bind, Except.bind, pure, Except.pure]

private theorem checkMutEnum_val (ctors : List IxCC.Lam.CtorInfo) :
    checkMutEnum (repEnums ctors) valDecl = .ok () := by
  unfold checkMutEnum
  simp [valDecl, valEnumName, Aiur.duplicateName, List.forIn_cons, List.forIn_nil,
    MutTy.checkNames, checkNames_mutCellTy, bind, Except.bind, pure, Except.pure]

private theorem checkMutEnum_cell (ctors : List IxCC.Lam.CtorInfo) :
    checkMutEnum (repEnums ctors) cellDecl = .ok () := by
  unfold checkMutEnum
  simp [cellDecl, cellEnumName, Aiur.duplicateName, List.forIn_cons, List.forIn_nil,
    MutTy.checkNames, checkNames_objBodyTy, checkNames_optCellTy,
    bind, Except.bind, pure, Except.pure]

private theorem checkMutEnum_objBody (ctors : List IxCC.Lam.CtorInfo) :
    checkMutEnum (repEnums ctors) (objBodyDecl ctors) = .ok () := by
  have hnodup : ((objBodyDecl ctors).constructors.map MutConstructorDecl.name).Nodup := by
    simp only [objBodyDecl, payloadCtorDecls, List.map_cons, List.nodup_cons]
    refine ⟨?_, ?_, payloadCtorDeclsAux_names_nodup 0 ctors⟩
    · intro hmem
      simp only [List.mem_cons, List.mem_map] at hmem
      rcases hmem with hEq | ⟨c, hc, hname⟩
      · exact absurd hEq (by decide)
      · obtain ⟨idx, _, hcn, _⟩ := payloadCtorDeclsAux_mem 0 ctors c hc
        exact bodyCtorName_ne_shell idx (hcn.symm.trans hname)
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨c, hc, hname⟩ := hmem
      obtain ⟨idx, _, hcn, _⟩ := payloadCtorDeclsAux_mem 0 ctors c hc
      exact bodyCtorName_ne_arr idx (hcn.symm.trans hname)
  have hdup : Aiur.duplicateName
      ((objBodyDecl ctors).constructors.map MutConstructorDecl.name) [] = none :=
    duplicateName_none_of_nodup _ [] hnodup (fun _ _ => List.not_mem_nil)
  have hne : (objBodyDecl ctors).name ≠ "Field" := by
    change objBodyEnumName ≠ "Field"
    decide
  have hneEmpty : (objBodyDecl ctors).constructors.isEmpty = false := rfl
  unfold checkMutEnum
  simp only [hne, ↓reduceIte, hneEmpty, Bool.false_eq_true, hdup,
    bind, Except.bind, pure, Except.pure]
  have hloop :
      forIn (m := Except Aiur.DeclError) (objBodyDecl ctors).constructors PUnit.unit
        (fun ctor _ => do
          for type in ctor.fields do type.checkNames (repEnums ctors)
          pure (ForInStep.yield PUnit.unit)) = .ok () := by
    apply forIn_yield_ok
    intro ctor hctor
    have hinner :
        forIn (m := Except Aiur.DeclError) ctor.fields PUnit.unit
          (fun ty _ => do ty.checkNames (repEnums ctors); pure (ForInStep.yield PUnit.unit)) =
          .ok () := by
      apply forIn_yield_ok
      intro ty hty
      simp only [objBodyDecl, payloadCtorDecls, List.mem_cons] at hctor
      rcases hctor with rfl | rfl | hrest
      · simp at hty
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
        rcases hty with rfl | rfl
        · simp [MutTy.checkNames, bind, Except.bind, pure, Except.pure]
        · simp [checkNames_mutValSliceTy, bind, Except.bind, pure, Except.pure]
      · obtain ⟨_, _, _, hf⟩ := payloadCtorDeclsAux_mem 0 ctors ctor hrest
        simp [hf ty hty, checkNames_valTy, bind, Except.bind, pure, Except.pure]
    simp only [bind, Except.bind, pure, Except.pure] at hinner ⊢
    rw [hinner]
  simp only [bind, Except.bind, pure, Except.pure] at hloop ⊢
  rw [hloop]

private def optCellLayout : MutLayout :=
  .enum optCellEnumName [
    ("None", .tuple []),
    ("Some", .tuple [.mutPtr cellTy])
  ]

private def valLayout : MutLayout :=
  .enum valEnumName [
    ("N", .tuple [.field, .field]),
    ("E", .tuple []),
    ("C0", .tuple [.field]),
    ("Arr0", .tuple []),
    ("P", .tuple [.mutPtr cellTy])
  ]

private theorem expand_field (decls : MutDeclarations) (d : Nat) :
    decls.expand d .field = .ok .field := by
  cases d <;> simp [MutDeclarations.expand, MutTy.layoutWith]

private theorem expand_mutPtr (decls : MutDeclarations) (d : Nat) (t : MutTy) :
    decls.expand d (.mutPtr t) = .ok (.mutPtr t) := by
  cases d <;> simp [MutDeclarations.expand, MutTy.layoutWith]

private theorem expand_mutSlice (decls : MutDeclarations) (d : Nat) (t : MutTy) :
    decls.expand d (.mutSlice t) = .ok (.mutSlice t) := by
  cases d <;> simp [MutDeclarations.expand, MutTy.layoutWith]

private theorem expand_valTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    (repEnums ctors).expand (d + 1) valTy = .ok valLayout := by
  simp [MutDeclarations.expand, MutTy.layoutWith, valTy, valDecl, valLayout, mutCellTy,
    expand_field, expand_mutPtr, List.mapM_cons, List.mapM_nil,
    bind, Except.bind, pure, Except.pure]

private theorem expand_optCellTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    (repEnums ctors).expand (d + 1) optCellTy = .ok optCellLayout := by
  simp [MutDeclarations.expand, MutTy.layoutWith, optCellTy, optCellDecl, optCellLayout, mutCellTy,
    expand_mutPtr, List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure]

private theorem mapM_expand_valTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    ∀ (tys : List MutTy), (∀ ty ∈ tys, ty = valTy) →
      ∃ layouts, tys.mapM ((repEnums ctors).expand (d + 1)) = .ok layouts
  | [], _ => ⟨[], rfl⟩
  | ty :: tys, h => by
    have hty : ty = valTy := h ty List.mem_cons_self
    obtain ⟨ls, hls⟩ := mapM_expand_valTy ctors d tys (fun t ht => h t (List.mem_cons_of_mem ty ht))
    refine ⟨valLayout :: ls, ?_⟩
    simp [List.mapM_cons, hty, expand_valTy, hls, bind, Except.bind, pure, Except.pure]

private theorem expand_objBodyTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    ∃ layout, (repEnums ctors).expand (d + 2) objBodyTy = .ok layout := by
  let step : MutConstructorDecl → Except Aiur.DeclError (String × MutLayout) := fun ctor => do
    return (ctor.name, MutLayout.tuple (← ctor.fields.mapM ((repEnums ctors).expand (d + 1))))
  have hmap : ∀ (cs : List MutConstructorDecl),
      (∀ c ∈ cs, ∀ ty ∈ c.fields, ty = valTy) →
      ∃ res, cs.mapM step = .ok res := by
    intro cs
    induction cs with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons c cs ih =>
      intro hcs
      obtain ⟨ls, hls⟩ := mapM_expand_valTy ctors d c.fields (hcs c List.mem_cons_self)
      obtain ⟨rest, hrest⟩ := ih (fun c' hc' => hcs c' (List.mem_cons_of_mem c hc'))
      have hstep : step c = .ok (c.name, MutLayout.tuple ls) := by
        simp [step, hls, bind, Except.bind, pure, Except.pure]
      refine ⟨(c.name, .tuple ls) :: rest, ?_⟩
      rw [List.mapM_cons, hstep, hrest]
      rfl
  obtain ⟨rest, hrest⟩ := hmap (payloadCtorDecls ctors) (fun c hc ty hty => by
    obtain ⟨_, _, _, hf⟩ := payloadCtorDeclsAux_mem 0 ctors c hc
    exact hf ty hty)
  have hshell : step { name := "Shell", fields := [] } = .ok ("Shell", .tuple []) := rfl
  have harr : step { name := "Arr", fields := [.field, mutValSliceTy] } =
      .ok ("Arr", .tuple [.field, .mutSlice valTy]) := by
    simp [step, mutValSliceTy, expand_field, expand_mutSlice, List.mapM_cons, List.mapM_nil,
      bind, Except.bind, pure, Except.pure]
  have hall : (objBodyDecl ctors).constructors.mapM step =
      .ok (("Shell", .tuple []) :: ("Arr", .tuple [.field, .mutSlice valTy]) :: rest) := by
    simp only [objBodyDecl, List.mapM_cons, hshell, harr, hrest, bind, Except.bind, pure, Except.pure]
  refine ⟨.enum objBodyEnumName
    (("Shell", .tuple []) :: ("Arr", .tuple [.field, .mutSlice valTy]) :: rest), ?_⟩
  unfold MutDeclarations.expand
  simp only [MutTy.layoutWith, objBodyTy, repEnums_findEnum_objBody]
  change (do
    let constructors ← (objBodyDecl ctors).constructors.mapM step
    return MutLayout.enum objBodyEnumName constructors) = _
  rw [hall]
  rfl

private theorem layout_optCellTy (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).layout optCellTy = .ok optCellLayout := by
  unfold MutDeclarations.layout
  rw [checkNames_optCellTy]
  exact expand_optCellTy ctors 4

private theorem layout_valTy (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).layout valTy = .ok valLayout := by
  unfold MutDeclarations.layout
  rw [checkNames_valTy]
  exact expand_valTy ctors 4

private theorem layout_objBodyTy (ctors : List IxCC.Lam.CtorInfo) :
    ∃ layout, (repEnums ctors).layout objBodyTy = .ok layout := by
  obtain ⟨layout, hlayout⟩ := expand_objBodyTy ctors 3
  refine ⟨layout, ?_⟩
  unfold MutDeclarations.layout
  rw [checkNames_objBodyTy]
  exact hlayout

private theorem layout_cellTy (ctors : List IxCC.Lam.CtorInfo) :
    ∃ layout, (repEnums ctors).layout cellTy = .ok layout := by
  obtain ⟨bodyLayout, hbody⟩ := expand_objBodyTy ctors 2
  refine ⟨.enum cellEnumName [
    ("Live", .tuple [.field, bodyLayout]),
    ("Free", .tuple [optCellLayout])
  ], ?_⟩
  unfold MutDeclarations.layout
  rw [checkNames_cellTy]
  have hopt : (repEnums ctors).expand 4 optCellTy = .ok optCellLayout :=
    expand_optCellTy ctors 3
  have hfield : (repEnums ctors).expand 4 .field = .ok .field :=
    expand_field (repEnums ctors) 4
  change (repEnums ctors).expand 5 cellTy = _
  unfold MutDeclarations.expand
  simp only [MutTy.layoutWith, cellTy, repEnums_findEnum_cell, cellDecl,
    List.mapM_cons, List.mapM_nil, hfield, hbody, hopt, bind, Except.bind, pure, Except.pure]

/-- For every constructor table `ctors`, `repEnums ctors` passes `checkMutDeclarations`:
unique enum and constructor names, known field types, and finite inline layouts. -/
theorem repEnums_valid (ctors : List IxCC.Lam.CtorInfo) :
    checkMutDeclarations (repEnums ctors) = .ok () := by
  have hdup : Aiur.duplicateName ((repEnums ctors).map MutEnumDecl.name) [] = none := rfl
  unfold checkMutDeclarations
  rw [hdup]
  simp only [bind, Except.bind, pure, Except.pure]
  have hfor1 :
      forIn (m := Except Aiur.DeclError) (repEnums ctors) PUnit.unit
        (fun decl _ => do
          checkMutEnum (repEnums ctors) decl
          pure (ForInStep.yield PUnit.unit)) = .ok () := by
    apply forIn_yield_ok
    intro decl hdecl
    simp only [repEnums, List.mem_cons, List.not_mem_nil, or_false] at hdecl
    rcases hdecl with rfl | rfl | rfl | rfl
    · simp [checkMutEnum_optCell, bind, Except.bind, pure, Except.pure]
    · simp [checkMutEnum_val, bind, Except.bind, pure, Except.pure]
    · simp [checkMutEnum_objBody, bind, Except.bind, pure, Except.pure]
    · simp [checkMutEnum_cell, bind, Except.bind, pure, Except.pure]
  have hfor2 :
      forIn (m := Except Aiur.DeclError) (repEnums ctors) PUnit.unit
        (fun decl _ => do
          let _ ← (repEnums ctors).layout (.enum decl.name)
          pure (ForInStep.yield PUnit.unit)) = .ok () := by
    apply forIn_yield_ok
    intro decl hdecl
    simp only [repEnums, List.mem_cons, List.not_mem_nil, or_false] at hdecl
    rcases hdecl with rfl | rfl | rfl | rfl
    · simp only [show MutTy.enum optCellDecl.name = optCellTy from rfl, layout_optCellTy,
        bind, Except.bind, pure, Except.pure]
    · simp only [show MutTy.enum valDecl.name = valTy from rfl, layout_valTy,
        bind, Except.bind, pure, Except.pure]
    · obtain ⟨l, hl⟩ := layout_objBodyTy ctors
      simp only [show MutTy.enum (objBodyDecl ctors).name = objBodyTy from rfl, hl,
        bind, Except.bind, pure, Except.pure]
    · obtain ⟨l, hl⟩ := layout_cellTy ctors
      simp only [show MutTy.enum cellDecl.name = cellTy from rfl, hl,
        bind, Except.bind, pure, Except.pure]
  simp only [bind, Except.bind, pure, Except.pure] at hfor1 hfor2 ⊢
  rw [hfor1, hfor2]

/-! ## Structural Predicates for Generated Mutable Aiur Code -/

/-- True iff `expr` contains no immutable heap operations (`.store` or `.load`). -/
def noImmutablePtrs {α : Type} : MutExpr α → Bool
  | .store _ | .load _ => false
  | .literal _ | .var _ => true
  | .tuple items | .construct _ _ items | .call _ items =>
      (items.map noImmutablePtrs).all id
  | .project value _ | .alloc value | .read value | .sliceLen value
  | .neg value | .hint _ value _ =>
      noImmutablePtrs value
  | .letValue _ value body | .write value body | .allocSlice value body
  | .sliceRead value body | .binary _ value body
  | .assertEq _ value body | .ptrEq value body | .mutPtrEq value body =>
      noImmutablePtrs value && noImmutablePtrs body
  | .sliceWrite a b c | .sliceSub a b c =>
      noImmutablePtrs a && noImmutablePtrs b && noImmutablePtrs c
  | .matchValue scrutinee arms =>
      noImmutablePtrs scrutinee && (arms.map fun arm => noImmutablePtrs arm.2).all id
termination_by expr => sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
      first
      | omega
      | cases arm; simp_all only [Prod.mk.sizeOf_spec]; omega

@[simp] theorem noImmutablePtrs_literal {α : Type} (v : α) :
    noImmutablePtrs (.literal v) = true := by simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_var {α : Type} (x : String) :
    noImmutablePtrs (.var x : MutExpr α) = true := by simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_tuple {α : Type} (xs : List (MutExpr α)) :
    noImmutablePtrs (.tuple xs) = true ↔ ∀ x ∈ xs, noImmutablePtrs x = true := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_construct {α : Type} (e c : String) (xs : List (MutExpr α)) :
    noImmutablePtrs (.construct e c xs) = true ↔ ∀ x ∈ xs, noImmutablePtrs x = true := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_call {α : Type} (f : String) (xs : List (MutExpr α)) :
    noImmutablePtrs (.call f xs) = true ↔ ∀ x ∈ xs, noImmutablePtrs x = true := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_alloc {α : Type} (v : MutExpr α) :
    noImmutablePtrs (.alloc v) = noImmutablePtrs v := by simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_read {α : Type} (v : MutExpr α) :
    noImmutablePtrs (.read v) = noImmutablePtrs v := by simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_write {α : Type} (p v : MutExpr α) :
    noImmutablePtrs (.write p v) = (noImmutablePtrs p && noImmutablePtrs v) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_allocSlice {α : Type} (init len : MutExpr α) :
    noImmutablePtrs (.allocSlice init len) = (noImmutablePtrs init && noImmutablePtrs len) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_sliceLen {α : Type} (s : MutExpr α) :
    noImmutablePtrs (.sliceLen s) = noImmutablePtrs s := by simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_sliceRead {α : Type} (s idx : MutExpr α) :
    noImmutablePtrs (.sliceRead s idx) = (noImmutablePtrs s && noImmutablePtrs idx) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_sliceWrite {α : Type} (s idx v : MutExpr α) :
    noImmutablePtrs (.sliceWrite s idx v) =
      (noImmutablePtrs s && noImmutablePtrs idx && noImmutablePtrs v) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_sliceSub {α : Type} (s a l : MutExpr α) :
    noImmutablePtrs (.sliceSub s a l) =
      (noImmutablePtrs s && noImmutablePtrs a && noImmutablePtrs l) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_letValue {α : Type} (p : MutPattern α) (v b : MutExpr α) :
    noImmutablePtrs (.letValue p v b) = (noImmutablePtrs v && noImmutablePtrs b) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_binary {α : Type} (op : Aiur.BinOp) (l r : MutExpr α) :
    noImmutablePtrs (.binary op l r) = (noImmutablePtrs l && noImmutablePtrs r) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_assertEq {α : Type} (a : Aiur.Assertion) (l r : MutExpr α) :
    noImmutablePtrs (.assertEq a l r) = (noImmutablePtrs l && noImmutablePtrs r) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_hint {α : Type} (ty : MutTy) (k : MutExpr α) (ch : String) :
    noImmutablePtrs (.hint ty k ch) = noImmutablePtrs k := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_matchValue {α : Type} (s : MutExpr α)
    (arms : List (MutPattern α × MutExpr α)) :
    noImmutablePtrs (.matchValue s arms) = true ↔
      noImmutablePtrs s = true ∧ ∀ arm ∈ arms, noImmutablePtrs arm.2 = true := by
  simp [noImmutablePtrs]

end IxCCAiur.Mutable
