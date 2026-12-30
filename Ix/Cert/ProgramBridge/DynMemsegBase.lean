import Ix.Cert.ProgramBridge.KeyStructuralCore
import Ix.CompileCert.Canon.QSortSorted
import Std.Data.HashMap.RawLemmas
import Std.Data.HashSet.RawLemmas

set_option autoImplicit false

/-! # Shared Base for Dynamic-Channel `MEMSEG` Certificates (`W7` / Phase C2-A)

`AdmissionSpec.BoolAnalysis.build` cannot be evaluated by Lean's kernel: `Hashable Affine` goes
through the opaque `mixHash`, so every `internMap` / `prodSet` lookup is stuck, and `Array.qsort`
is well-founded. Certificates for dynamic-channel circuits therefore reason *propositionally* about
the **unmodified** `BoolAnalysis` code (no `AdmissionSpec.lean`, closure-manifest or pin drift).

This module is the shared, Mathlib-free base used by every tier of that argument:

1. **Library facts.** `LawfulBEq`/`LawfulHashable Affine`; `rawMapEmpty`/`rawSetEmpty` are `WF`;
   `findCoeff?_some_mem`; `getElem!` helpers for `push`/`set!`; `sortedDedup_spec`,
   `sortedContains_eq_true_of_mem`, `sortedHasCommon_eq_true_of_common` (through
   `Ix.CompileCert.Canon.{qsort_perm, mem_qsort, qsort_pairwise}`).
2. **Loop and join-point reasoning.** `forIn_list_inv`, `forIn_array_inv`, `forIn_range_inv`,
   `id_run_bind_of`, `forIn_list_rel`, `forIn_list_witness`. Imperative `Id.run do` bodies are
   handled continuation-style: `extract_lets` lifts the `__do_jp` join points into the context,
   each gets a spec, and `clear_value` hides its body (see `recordPairSt_spec`).
3. **Shared `BuildState` interface.** `BSInv` (well-formedness), `BSMono` (monotonicity of
   interned ids, `affs`, `isBool = true` flags and `prodPairs`), `StHasBool` / `StHasPair`
   (id-free facts transported by `BSMono`), `SameFrame` (only `zeroVars` changed).
4. **Primitive operation specs.** `internSt_spec`, `markBoolSt_spec`, `recordPairSt_spec`
   (`RPFinal`: product pair recorded in both directions, the exact `recordPairMarkedBools` marked
   boolean), `sortPairs_spec`, `setBool_spec`, `insertProd_spec`, `condInsertProd_spec`,
   `extractZeroVars_frame`, `discoverZeroVarsStep_frame`, `discoverZeroVarsFixpoint_frame`.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.AdmissionSpec
open Ix.Cert.ProgramBridge.KeyStructuralCert
open Ix.CompileCert.Canon

/-! ## Section 1: Stdlib, `Affine`, `HashMap.Raw`/`HashSet.Raw`, and Sorted-Array Primitives -/

instance instLawfulBEqAffine : LawfulBEq Affine where
  eq_of_beq {a b} h := by
    rcases a with ⟨ca, ta⟩
    rcases b with ⟨cb, tb⟩
    have h' : (ca == cb && ta == tb) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    rw [h'.1, h'.2]
  rfl {a} := by
    rcases a with ⟨ca, ta⟩
    change (ca == ca && ta == ta) = true
    simp

instance instLawfulHashableAffine : LawfulHashable Affine where
  hash_eq a b h := by
    have heq : a = b := eq_of_beq h
    subst heq
    rfl

theorem rawMapEmpty_wf {α β : Type} [BEq α] [Hashable α] :
    (rawMapEmpty : Std.HashMap.Raw α β).WF :=
  Std.HashMap.Raw.WF.mk
    (Std.DHashMap.Raw.WF.wf (by simp [rawMapEmpty]) (by
      intro _ _
      constructor <;> simp [rawMapEmpty]))

theorem rawSetEmpty_wf {α : Type} [BEq α] [Hashable α] :
    (rawSetEmpty : Std.HashSet.Raw α).WF :=
  ⟨rawMapEmpty_wf⟩

theorem rawSetEmpty_contains {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (a : α) : (rawSetEmpty : Std.HashSet.Raw α).contains a = false :=
  Std.HashSet.Raw.contains_of_isEmpty rawSetEmpty_wf rfl

theorem rawMapEmpty_getElem? {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (a : α) : (rawMapEmpty : Std.HashMap.Raw α β)[a]? = none :=
  Std.HashMap.Raw.getElem?_of_isEmpty rawMapEmpty_wf rfl

theorem findCoeffGo_some_mem (terms : Array (Nat × Nat)) (target : Nat) :
    ∀ (fuel lo hi : Nat) (v : Nat),
      Affine.findCoeffGo terms target fuel lo hi = some v →
      (target, v) ∈ terms.toList
  | 0, _, _, _, h => by simp [Affine.findCoeffGo] at h
  | fuel + 1, lo, hi, v, h => by
    unfold Affine.findCoeffGo at h
    split at h
    · rename_i hlt
      by_cases hmid : (lo + hi) / 2 < terms.size
      · simp only [hmid, ↓reduceDIte] at h
        cases hpair : terms[(lo + hi) / 2] with
        | mk k' v' =>
          rw [hpair] at h
          dsimp only at h
          by_cases hk : k' = target
          · subst hk
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h
            rw [← hpair]
            exact Array.getElem_mem_toList hmid
          · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · exact findCoeffGo_some_mem terms target fuel _ _ v h
            · exact findCoeffGo_some_mem terms target fuel _ _ v h
      · simp only [hmid, ↓reduceDIte] at h
        cases h
    · cases h

theorem findCoeff?_some_mem {a : Affine} {k v : Nat} (h : a.findCoeff? k = some v) :
    (k, v) ∈ a.terms.toList :=
  findCoeffGo_some_mem a.terms k a.terms.size 0 a.terms.size v h

/-! ### `Array` `getElem!` helpers (no dependent-motive rewriting) -/

theorem push_getElem!_lt {α : Type} [Inhabited α] (a : Array α) (x : α) {j : Nat}
    (hj : j < a.size) : (a.push x)[j]! = a[j]! := by
  simp only [getElem!_def, Array.getElem?_push]
  have hne : j ≠ a.size := by omega
  simp [hne]

theorem push_getElem!_size {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  simp

theorem set!_getElem!_self {α : Type} [Inhabited α] (a : Array α) {i : Nat} (v : α)
    (hi : i < a.size) : (a.set! i v)[i]! = v := by
  simp [Array.set!_eq_setIfInBounds, hi]

theorem set!_getElem!_ne {α : Type} [Inhabited α] (a : Array α) {i j : Nat} (v : α)
    (hij : i ≠ j) : (a.set! i v)[j]! = a[j]! := by
  simp [getElem!_def, Array.set!_eq_setIfInBounds, hij]

theorem back!_mem_toList {α : Type} [Inhabited α] (a : Array α) (h : 0 < a.size) :
    a.back! ∈ a.toList := by
  have hb : a.back! = a[a.size - 1]'(by omega) := by
    simp [Array.back!, getElem!_def, Array.getElem?_eq_getElem (show a.size - 1 < a.size by omega)]
  rw [hb]
  exact Array.getElem_mem_toList _

theorem back!_eq_getElem {α : Type} [Inhabited α] (a : Array α) (h : 0 < a.size) :
    a.back! = a[a.size - 1]'(by omega) := by
  simp [Array.back!, getElem!_def, Array.getElem?_eq_getElem (show a.size - 1 < a.size by omega)]

/-! ### Generic `Id` / `forIn` Reasoning Helpers -/

theorem forIn_list_inv {α σ : Type} (P : σ → Prop) :
    ∀ (L : List α) (init : σ) (f : α → σ → Id (ForInStep σ)),
      P init →
      (∀ x ∈ L, ∀ s, P s → P (f x s).run.value) →
      P (forIn (m := Id) L init f).run
  | [], _, _, hinit, _ => hinit
  | x :: xs, init, f, hinit, hstep => by
    rw [List.forIn_cons, Id.run_bind]
    have hx := hstep x (List.mem_cons_self ..) init hinit
    cases hfx : (f x init).run with
    | done s' =>
      rw [hfx] at hx
      exact hx
    | yield s' =>
      rw [hfx] at hx
      exact forIn_list_inv P xs s' f hx (fun y hy s hs => hstep y (List.mem_cons_of_mem x hy) s hs)

/-- `forIn` invariant over an `Array`. -/
theorem forIn_array_inv {α σ : Type} (P : σ → Prop) (xs : Array α) (init : σ)
    (f : α → σ → Id (ForInStep σ)) (hinit : P init)
    (hstep : ∀ x ∈ xs.toList, ∀ s, P s → P (f x s).run.value) :
    P (forIn (m := Id) xs init f).run := by
  rw [← Array.forIn_toList]
  exact forIn_list_inv P xs.toList init f hinit hstep

/-- `forIn` invariant over a `Std.Legacy.Range` `[:n]`. -/
theorem forIn_range_inv {σ : Type} (P : σ → Prop) (n : Nat) (init : σ)
    (f : Nat → σ → Id (ForInStep σ)) (hinit : P init)
    (hstep : ∀ i, i < n → ∀ s, P s → P (f i s).run.value) :
    P (forIn (m := Id) [:n] init f).run := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine forIn_list_inv P _ init f hinit (fun i hi s hs => hstep i ?_ s hs)
  have h := List.mem_range'.mp hi
  obtain ⟨k, hk, rfl⟩ := h
  simp [Std.Legacy.Range.size] at hk ⊢
  omega

/-- `Id` bind: an invariant `R` of the bound value transfers through the continuation. -/
theorem id_run_bind_of {α β : Type} {m : Id α} {k : α → Id β} {R : α → Prop} {Q : β → Prop}
    (hm : R m.run) (hk : ∀ x, R x → Q (k x).run) : Q (m >>= k).run := hk _ hm

theorem forIn_list_rel {α σ : Type} (R : σ → σ → Prop)
    (hrefl : ∀ s, R s s) (htrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ (L : List α) (init : σ) (f : α → σ → Id (ForInStep σ)),
      (∀ x ∈ L, ∀ s, R s (f x s).run.value) →
      R init (forIn (m := Id) L init f).run
  | [], init, _, _ => hrefl init
  | x :: xs, init, f, hstep => by
    rw [List.forIn_cons, Id.run_bind]
    have hx := hstep x (List.mem_cons_self ..) init
    cases hfx : (f x init).run with
    | done s' =>
      rw [hfx] at hx
      exact hx
    | yield s' =>
      rw [hfx] at hx
      exact htrans init s' _ hx
        (forIn_list_rel R hrefl htrans xs s' f (fun y hy s => hstep y (List.mem_cons_of_mem x hy) s))

theorem forIn_list_witness {α σ : Type} (P Q : σ → Prop) :
    ∀ (L : List α) (init : σ) (f : α → σ → Id (ForInStep σ)),
      P init →
      (∀ x ∈ L, ∀ s, P s → ∃ s', (f x s).run = .yield s' ∧ P s') →
      (∀ x ∈ L, ∀ s s', P s → Q s → (f x s).run = .yield s' → Q s') →
      ∀ (x0 : α), x0 ∈ L →
      (∀ s s', P s → (f x0 s).run = .yield s' → Q s') →
      Q (forIn (m := Id) L init f).run
  | [], _, _, _, _, _, _, hx0, _ => by cases hx0
  | x :: xs, init, f, hinit, hpres, hqPres, x0, hx0, hfire => by
    rw [List.forIn_cons, Id.run_bind]
    obtain ⟨s', hfx, hps'⟩ := hpres x (List.mem_cons_self ..) init hinit
    rw [hfx]
    rcases List.mem_cons.mp hx0 with hEq | hmem
    · subst hEq
      have hqs' : Q s' := hfire init s' hinit hfx
      have hinv := forIn_list_inv (fun s => P s ∧ Q s) xs s' f ⟨hps', hqs'⟩ (fun y hy s hs => by
        obtain ⟨s2, hfy, hp2⟩ := hpres y (List.mem_cons_of_mem x0 hy) s hs.1
        rw [hfy]
        exact ⟨hp2, hqPres y (List.mem_cons_of_mem x0 hy) s s2 hs.1 hs.2 hfy⟩)
      exact hinv.2
    · exact forIn_list_witness P Q xs s' f hps'
        (fun y hy => hpres y (List.mem_cons_of_mem x hy))
        (fun y hy => hqPres y (List.mem_cons_of_mem x hy))
        x0 hmem hfire

theorem mem_range'_iff {start len i : Nat} :
    i ∈ List.range' start len 1 ↔ start ≤ i ∧ i < start + len := by
  rw [List.mem_range']
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨i - start, by omega, by omega⟩

/-! ### `sortedDedup`, `sortedContains`, `sortedHasCommon` Specifications -/

private theorem nat_lt_irrefl (a : Nat) : decide (a < a) = false := by
  simp

private theorem nat_lt_trans (a b c : Nat) (h1 : decide (a < b) = true)
    (h2 : decide (b < c) = true) : decide (a < c) = true := by
  simp only [decide_eq_true_eq] at h1 h2 ⊢
  omega

private theorem dedup_loop_spec :
    ∀ (xs : List Nat) (out : Array Nat),
      xs.Pairwise (· ≤ ·) →
      out.toList.Pairwise (· < ·) →
      (∀ a ∈ out.toList, ∀ b ∈ xs, a ≤ b) →
      let res := (forIn (m := Id) xs out fun x acc =>
        if acc.isEmpty || acc.back! != x then pure (.yield (acc.push x))
        else pure (.yield acc)).run
      res.toList.Pairwise (· < ·) ∧
        (∀ y, y ∈ res.toList ↔ y ∈ out.toList ∨ y ∈ xs)
  | [], out, _, hout, _ => by
    refine ⟨hout, fun y => ?_⟩
    simp
  | x :: xs, out, hxs, hout, hle => by
    rw [List.pairwise_cons] at hxs
    obtain ⟨hxle, hxs'⟩ := hxs
    have hstep :
        (forIn (m := Id) (x :: xs) out fun y acc =>
          if acc.isEmpty || acc.back! != y then pure (.yield (acc.push y))
          else pure (.yield acc)).run =
        (forIn (m := Id) xs (if out.isEmpty || out.back! != x then out.push x else out) fun y acc =>
          if acc.isEmpty || acc.back! != y then pure (.yield (acc.push y))
          else pure (.yield acc)).run := by
      rw [List.forIn_cons, Id.run_bind]
      cases (out.isEmpty || out.back! != x) <;> rfl
    dsimp only
    rw [hstep]
    by_cases hpush : (out.isEmpty || out.back! != x) = true
    · simp only [hpush, ↓reduceIte]
      have hout' : (out.push x).toList.Pairwise (· < ·) := by
        rw [Array.toList_push, List.pairwise_append]
        refine ⟨hout, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        rw [hb]
        have hax : a ≤ x := hle a ha x (List.mem_cons_self ..)
        rcases Bool.or_eq_true_iff.mp hpush with hemp | hne
        · have hsz0 : out.size = 0 := by simpa [Array.isEmpty] using hemp
          have hnil : out.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz0)
          rw [hnil] at ha; cases ha
        · have hne' : out.back! ≠ x := by simpa using hne
          by_cases haxEq : a = x
          · exfalso
            rw [haxEq] at ha
            have hneEmp : 0 < out.size := by
              cases hsz : out.size with
              | zero =>
                have hnil : out.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz)
                rw [hnil] at ha; cases ha
              | succ _ => omega
            have hbackEq := back!_eq_getElem out hneEmp
            obtain ⟨i, hi, hai⟩ := List.getElem_of_mem ha
            have hiLt : i < out.size := by simpa using hi
            by_cases hlast : i = out.size - 1
            · have hbe : out.back! = x := by
                rw [hbackEq, ← hai]
                simp [hlast]
              exact hne' hbe
            · have hlt : out.toList[i]'hi <
                  out.toList[out.size - 1]'(by simpa using Nat.sub_lt hneEmp (by omega)) :=
                (List.pairwise_iff_getElem.mp hout) i (out.size - 1) hi _ (by omega)
              have hbackLe : out.back! ≤ x :=
                hle out.back! (back!_mem_toList out hneEmp) x (List.mem_cons_self ..)
              have hbe : out.back! = out.toList[out.size - 1]'(by simpa using Nat.sub_lt hneEmp (by omega)) := by
                rw [hbackEq]; simp
              rw [hai, ← hbe] at hlt
              omega
          · omega
      have hle' : ∀ a ∈ (out.push x).toList, ∀ b ∈ xs, a ≤ b := by
        intro a ha b hb
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hle a ha b (List.mem_cons_of_mem x hb)
        · exact hxle b hb
      have ih := dedup_loop_spec xs (out.push x) hxs' hout' hle'
      refine ⟨ih.1, fun y => ?_⟩
      rw [ih.2, Array.toList_push, List.mem_append, List.mem_singleton, List.mem_cons]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h
    · have hpushF : (out.isEmpty || out.back! != x) = false := Bool.eq_false_iff.mpr hpush
      simp only [hpushF, Bool.false_eq_true, ↓reduceIte]
      have hneEmp : out.isEmpty = false := by
        cases he : out.isEmpty
        · rfl
        · rw [he] at hpushF; simp at hpushF
      have hbackEq : out.back! = x := by
        rw [hneEmp] at hpushF
        simpa using hpushF
      have hxInOut : x ∈ out.toList := by
        have hpos : 0 < out.size := by
          cases hsz : out.size with
          | zero => simp [Array.isEmpty, hsz] at hneEmp
          | succ _ => omega
        rw [← hbackEq]
        exact back!_mem_toList out hpos
      have hle' : ∀ a ∈ out.toList, ∀ b ∈ xs, a ≤ b := fun a ha b hb =>
        hle a ha b (List.mem_cons_of_mem x hb)
      have ih := dedup_loop_spec xs out hxs' hout hle'
      refine ⟨ih.1, fun y => ?_⟩
      rw [ih.2, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hxInOut
        · exact Or.inr h

theorem sortedDedup_spec (arr : Array Nat) :
    (sortedDedup arr).toList.Pairwise (· < ·) ∧
      ∀ x, x ∈ (sortedDedup arr).toList ↔ x ∈ arr.toList := by
  unfold sortedDedup
  dsimp only
  have hpw : (arr.qsort (· < ·)).toList.Pairwise (· ≤ ·) := by
    have hq := qsort_pairwise arr (fun a b => decide (a < b)) nat_lt_irrefl nat_lt_trans
    exact List.Pairwise.imp (fun {a b} h => by
      have : ¬ (b < a) := by simpa using h
      omega) hq
  have hrun : (Id.run do
      let s := arr.qsort (· < ·)
      let mut out : Array Nat := Array.mkEmpty s.size
      for x in s do
        if out.isEmpty || out.back! != x then
          out := out.push x
      return out) =
      (forIn (m := Id) (arr.qsort (· < ·)).toList (Array.mkEmpty (arr.qsort (· < ·)).size)
        fun x acc =>
          if acc.isEmpty || acc.back! != x then pure (.yield (acc.push x))
          else pure (.yield acc)).run := by
    simp only [Id.run_bind, Id.run_pure, ← Array.forIn_toList]
  change (Id.run do
      let s := arr.qsort (· < ·)
      let mut out : Array Nat := Array.mkEmpty s.size
      for x in s do
        if out.isEmpty || out.back! != x then
          out := out.push x
      return out).toList.Pairwise (· < ·) ∧ _
  rw [hrun]
  have hspec := dedup_loop_spec (arr.qsort (· < ·)).toList
    (Array.mkEmpty (arr.qsort (· < ·)).size) hpw (by simp) (by simp)
  refine ⟨hspec.1, fun x => ?_⟩
  rw [hspec.2]
  have hemp : (Array.mkEmpty (arr.qsort (· < ·)).size : Array Nat).toList = [] := rfl
  rw [hemp]
  simp only [List.not_mem_nil, false_or]
  exact ⟨fun hm => Array.mem_toList_iff.mpr ((mem_qsort (lt := (· < ·))).mp (Array.mem_toList_iff.mp hm)),
         fun hm => Array.mem_toList_iff.mpr ((mem_qsort (lt := (· < ·))).mpr (Array.mem_toList_iff.mp hm))⟩

private theorem sortedContainsGo_complete (arr : Array Nat)
    (hsort : arr.toList.Pairwise (· < ·)) (target : Nat) :
    ∀ (fuel lo hi idx : Nat) (hidx : idx < arr.size),
      lo ≤ idx → idx < hi → hi ≤ arr.size →
      arr[idx] = target → hi - lo ≤ fuel →
      sortedContainsGo arr target fuel lo hi = true
  | 0, lo, hi, idx, _, hlo, hhi, _, _, hfuel => by omega
  | fuel + 1, lo, hi, idx, hidx, hlo, hhi, hle, heq, hfuel => by
    unfold sortedContainsGo
    have hlth : lo < hi := by omega
    have hmid : (lo + hi) / 2 < arr.size := by omega
    simp only [hlth, ↓reduceIte, hmid, ↓reduceDIte]
    let mid := (lo + hi) / 2
    change (if (arr[mid]'hmid == target) = true then true
      else if arr[mid]'hmid < target then sortedContainsGo arr target fuel (mid + 1) hi
      else sortedContainsGo arr target fuel lo mid) = true
    by_cases hmEq : arr[mid]'hmid = target
    · simp [hmEq]
    · have hmNe : (arr[mid]'hmid == target) = false := beq_false_of_ne hmEq
      simp only [hmNe, Bool.false_eq_true, ↓reduceIte]
      have hpw := List.pairwise_iff_getElem.mp hsort
      by_cases hlt : arr[mid]'hmid < target
      · simp only [hlt, ↓reduceIte]
        have hmidLtIdx : mid < idx := by
          by_cases hlt' : mid < idx
          · exact hlt'
          · exfalso
            have hleIdx : idx ≤ mid := by omega
            rcases Nat.eq_or_lt_of_le hleIdx with rfl | hstrict
            · exact hmEq heq
            · have := hpw idx mid (by simpa using hidx) (by simpa using hmid) hstrict
              simp only [Array.getElem_toList] at this
              omega
        exact sortedContainsGo_complete arr hsort target fuel (mid + 1) hi idx hidx
          (by omega) hhi hle heq (by omega)
      · simp only [hlt, ↓reduceIte]
        have hidxLtMid : idx < mid := by
          by_cases hlt' : idx < mid
          · exact hlt'
          · exfalso
            have hleMid : mid ≤ idx := by omega
            rcases Nat.eq_or_lt_of_le hleMid with rfl | hstrict
            · exact hmEq heq
            · have := hpw mid idx (by simpa using hmid) (by simpa using hidx) hstrict
              simp only [Array.getElem_toList] at this
              omega
        exact sortedContainsGo_complete arr hsort target fuel lo mid idx hidx
          hlo hidxLtMid (by omega) heq (by omega)

theorem sortedContains_eq_true_of_mem {arr : Array Nat}
    (hsort : arr.toList.Pairwise (· < ·)) {x : Nat} (hx : x ∈ arr.toList) :
    sortedContains arr x = true := by
  obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hx
  have hidx' : idx < arr.size := by simpa using hidx
  exact sortedContainsGo_complete arr hsort x arr.size 0 arr.size idx hidx'
    (Nat.zero_le _) hidx' (Nat.le_refl _) (by simpa using heq) (by omega)

private theorem sortedHasCommonGo_complete (a b : Array Nat)
    (ha : a.toList.Pairwise (· < ·)) (hb : b.toList.Pairwise (· < ·))
    (x : Nat) (ia ib : Nat) (hia : ia < a.size) (hib : ib < b.size)
    (hea : a[ia] = x) (heb : b[ib] = x) :
    ∀ (fuel i j : Nat),
      i ≤ ia → j ≤ ib → (a.size - i) + (b.size - j) ≤ fuel →
      sortedHasCommonGo a b fuel i j = true
  | 0, i, j, hi, hj, hfuel => by omega
  | fuel + 1, i, j, hi, hj, hfuel => by
    unfold sortedHasCommonGo
    have hiLt : i < a.size := by omega
    have hjLt : j < b.size := by omega
    simp only [hiLt, hjLt, ↓reduceDIte]
    by_cases heq : a[i] = b[j]
    · simp [heq]
    · have hne : (a[i] == b[j]) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hpwa := List.pairwise_iff_getElem.mp ha
      have hpwb := List.pairwise_iff_getElem.mp hb
      have haLe : a[i] ≤ x := by
        rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · omega
        · have := hpwa i ia (by simpa using hiLt) (by simpa using hia) hlt
          simp only [Array.getElem_toList] at this
          omega
      have hbLe : b[j] ≤ x := by
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · omega
        · have := hpwb j ib (by simpa using hjLt) (by simpa using hib) hlt
          simp only [Array.getElem_toList] at this
          omega
      by_cases hlt : a[i] < b[j]
      · simp only [hlt, ↓reduceIte]
        have hiStrict : i < ia := by
          rcases Nat.eq_or_lt_of_le hi with rfl | hs
          · omega
          · exact hs
        exact sortedHasCommonGo_complete a b ha hb x ia ib hia hib hea heb
          fuel (i + 1) j (by omega) hj (by omega)
      · simp only [hlt, ↓reduceIte]
        have hjStrict : j < ib := by
          rcases Nat.eq_or_lt_of_le hj with rfl | hs
          · omega
          · exact hs
        exact sortedHasCommonGo_complete a b ha hb x ia ib hia hib hea heb
          fuel i (j + 1) hi (by omega) (by omega)

theorem sortedHasCommon_eq_true_of_common {a b : Array Nat}
    (ha : a.toList.Pairwise (· < ·)) (hb : b.toList.Pairwise (· < ·))
    {x : Nat} (hxa : x ∈ a.toList) (hxb : x ∈ b.toList) :
    sortedHasCommon a b = true := by
  obtain ⟨ia, hia, hea⟩ := List.getElem_of_mem hxa
  obtain ⟨ib, hib, heb⟩ := List.getElem_of_mem hxb
  exact sortedHasCommonGo_complete a b ha hb x ia ib
    (by simpa using hia) (by simpa using hib) (by simpa using hea) (by simpa using heb)
    (a.size + b.size) 0 0 (Nat.zero_le _) (Nat.zero_le _) (by omega)


/-! ## Section 2: Shared `BoolAnalysis.BuildState` Invariants & Primitive Operation Specs

The shared interface for every tier:

* `BSInv st` — well-formedness carried through every `BuildState` update: `internMap` is
  `Std.HashMap.Raw.WF`, every interned id is in bounds and points back at its affine, `prodSet`
  is `WF`, and every `prodSet` member is also a `prodPairs` member.
* `BSMono s₁ s₂` — monotonicity: interned ids, the `affs` prefix, `isBool = true` flags and
  `prodPairs` membership all survive.
* `StHasBool st a` / `StHasPair st a b` — id-free fact predicates, transported by `BSMono`.

`zeroVars`, `leEdges` and `zwoCols` are deliberately absent: tiers that need them add their own
invariants on top. -/

open BoolAnalysis

/-- Well-formedness invariant of `BoolAnalysis.BuildState`. -/
structure BSInv (st : BuildState) : Prop where
  internWF : st.internMap.WF
  boolSz : st.isBool.size = st.affs.size
  intern_sound : ∀ (a : Affine) (id : Nat), st.internMap[a]? = some id →
    id < st.affs.size ∧ st.affs[id]! = a
  prodWF : st.prodSet.WF
  prodSet_sound : ∀ (p : Nat × Nat), st.prodSet.contains p = true → p ∈ st.prodPairs.toList

/-- Monotonicity ordering on `BuildState`. -/
structure BSMono (s1 s2 : BuildState) : Prop where
  intern : ∀ (a : Affine) (id : Nat), s1.internMap[a]? = some id → s2.internMap[a]? = some id
  affs : ∀ (id : Nat), id < s1.affs.size → id < s2.affs.size ∧ s2.affs[id]! = s1.affs[id]!
  bools : ∀ (id : Nat), s1.isBool[id]! = true → s2.isBool[id]! = true
  pairs : ∀ (p : Nat × Nat), p ∈ s1.prodPairs.toList → p ∈ s2.prodPairs.toList

theorem BSMono.refl (st : BuildState) : BSMono st st :=
  ⟨fun _ _ h => h, fun _ h => ⟨h, rfl⟩, fun _ h => h, fun _ h => h⟩

theorem BSMono.trans {s1 s2 s3 : BuildState} (h12 : BSMono s1 s2) (h23 : BSMono s2 s3) :
    BSMono s1 s3 where
  intern a id h := h23.intern a id (h12.intern a id h)
  affs id h :=
    let ⟨h2, he2⟩ := h12.affs id h
    let ⟨h3, he3⟩ := h23.affs id h2
    ⟨h3, he3.trans he2⟩
  bools id h := h23.bools id (h12.bools id h)
  pairs p h := h23.pairs p (h12.pairs p h)

/-- `a` is interned with its `isBool` flag set. -/
def StHasBool (st : BuildState) (a : Affine) : Prop :=
  ∃ id, st.internMap[a]? = some id ∧ st.isBool[id]! = true

/-- `(id a, id b)` is a member of `prodPairs`. -/
def StHasPair (st : BuildState) (a b : Affine) : Prop :=
  ∃ ai bi, st.internMap[a]? = some ai ∧ st.internMap[b]? = some bi ∧ (ai, bi) ∈ st.prodPairs.toList

theorem StHasBool.mono {s1 s2 : BuildState} {a : Affine} (h : StHasBool s1 a)
    (hm : BSMono s1 s2) : StHasBool s2 a :=
  let ⟨id, hid, hb⟩ := h
  ⟨id, hm.intern a id hid, hm.bools id hb⟩

theorem StHasPair.mono {s1 s2 : BuildState} {a b : Affine} (h : StHasPair s1 a b)
    (hm : BSMono s1 s2) : StHasPair s2 a b :=
  let ⟨ai, bi, hai, hbi, hp⟩ := h
  ⟨ai, bi, hm.intern a ai hai, hm.intern b bi hbi, hm.pairs _ hp⟩

/-! ### Record-update helpers -/

theorem bsInv_empty : BSInv ({} : BuildState) where
  internWF := rawMapEmpty_wf
  boolSz := rfl
  intern_sound a id h := by
    have h0 : ({} : BuildState).internMap[a]? = none := rawMapEmpty_getElem? a
    rw [h0] at h; cases h
  prodWF := rawSetEmpty_wf
  prodSet_sound p h := by
    have h0 : ({} : BuildState).prodSet.contains p = false := rawSetEmpty_contains p
    rw [h0] at h; cases h

/-- Any update that leaves `internMap`, `affs`, `prodSet`, `prodPairs` fixed preserves `BSInv`. -/
theorem BSInv.of_eq {s1 s2 : BuildState} (hi : BSInv s1) (hI : s2.internMap = s1.internMap)
    (hA : s2.affs = s1.affs) (hBs : s2.isBool.size = s1.isBool.size)
    (hS : s2.prodSet = s1.prodSet) (hP : s2.prodPairs = s1.prodPairs) :
    BSInv s2 where
  internWF := hI ▸ hi.internWF
  boolSz := by rw [hBs, hA]; exact hi.boolSz
  intern_sound a id h := by rw [hI] at h; rw [hA]; exact hi.intern_sound a id h
  prodWF := hS ▸ hi.prodWF
  prodSet_sound p h := by rw [hS] at h; rw [hP]; exact hi.prodSet_sound p h

theorem BSMono.of_eq {s1 s2 : BuildState} (hI : s2.internMap = s1.internMap)
    (hA : s2.affs = s1.affs) (hB : ∀ (id : Nat), s1.isBool[id]! = true → s2.isBool[id]! = true)
    (hP : ∀ p ∈ s1.prodPairs.toList, p ∈ s2.prodPairs.toList) : BSMono s1 s2 where
  intern a id h := by rw [hI]; exact h
  affs id h := by rw [hA]; exact ⟨h, rfl⟩
  bools := hB
  pairs := hP

theorem set!_true_mono (xs : Array Bool) (i j : Nat) (h : xs[j]! = true) :
    (xs.set! i true)[j]! = true := by
  by_cases hij : i = j
  · subst hij
    by_cases hi : i < xs.size
    · exact set!_getElem!_self xs true hi
    · simp [hi] at h ⊢
  · rw [set!_getElem!_ne xs true hij]; exact h

/-- Setting `isBool[id] := true`. -/
theorem setBool_spec (st : BuildState) (id : Nat) (hi : BSInv st) :
    let st' : BuildState := { st with isBool := st.isBool.set! id true }
    BSInv st' ∧ BSMono st st' := by
  refine ⟨hi.of_eq rfl rfl (by simp) rfl rfl, BSMono.of_eq rfl rfl (fun j h => set!_true_mono _ _ _ h)
    (fun _ h => h)⟩

theorem setBool_true (st : BuildState) {id : Nat} (hid : id < st.isBool.size) :
    ({ st with isBool := st.isBool.set! id true } : BuildState).isBool[id]! = true :=
  set!_getElem!_self st.isBool true hid

/-- Inserting `p` into `prodSet` and pushing it onto `prodPairs`. -/
theorem insertProd_spec (st : BuildState) (p : Nat × Nat) (hi : BSInv st) :
    let st' : BuildState := { st with prodSet := st.prodSet.insert p, prodPairs := st.prodPairs.push p }
    BSInv st' ∧ BSMono st st' ∧ p ∈ st'.prodPairs.toList := by
  refine ⟨{
    internWF := hi.internWF
    boolSz := hi.boolSz
    intern_sound := hi.intern_sound
    prodWF := hi.prodWF.insert
    prodSet_sound := fun q hq => by
      simp only [Std.HashSet.Raw.contains_insert hi.prodWF, Bool.or_eq_true, beq_iff_eq] at hq
      simp only [Array.toList_push, List.mem_append, List.mem_singleton]
      rcases hq with rfl | hq
      · exact Or.inr rfl
      · exact Or.inl (hi.prodSet_sound q hq)
  }, BSMono.of_eq rfl rfl (fun _ h => h) (fun q hq => by
      simp only [Array.toList_push, List.mem_append]; exact Or.inl hq), by simp⟩

/-- Same as `insertProd_spec` but with `prodPairs` pushed before `prodSet` (record field order
as written in `buildInnerStep`). -/
theorem insertProd_spec' (st : BuildState) (p : Nat × Nat) (hi : BSInv st) :
    let st' : BuildState := { st with prodPairs := st.prodPairs.push p, prodSet := st.prodSet.insert p }
    BSInv st' ∧ BSMono st st' ∧ p ∈ st'.prodPairs.toList :=
  insertProd_spec st p hi

/-- `prodSet.contains p` implies membership in `prodPairs`. -/
theorem mem_prodPairs_of_contains {st : BuildState} (hi : BSInv st) {p : Nat × Nat}
    (h : st.prodSet.contains p = true) : p ∈ st.prodPairs.toList :=
  hi.prodSet_sound p h

/-- Conditional insertion `if !contains p then insert p else st` always yields membership. -/
theorem condInsertProd_spec (st : BuildState) (p : Nat × Nat) (hi : BSInv st) :
    let st' : BuildState := if (!st.prodSet.contains p) = true then
        { st with prodSet := st.prodSet.insert p, prodPairs := st.prodPairs.push p } else st
    BSInv st' ∧ BSMono st st' ∧ p ∈ st'.prodPairs.toList := by
  dsimp only
  split
  · exact insertProd_spec st p hi
  · rename_i h
    have hc : st.prodSet.contains p = true := by simpa using h
    exact ⟨hi, BSMono.refl st, hi.prodSet_sound p hc⟩

/-- Same as `condInsertProd_spec` with record fields in `recordPairSt` / `buildInnerStep` order. -/
theorem condInsertProd_spec' (st : BuildState) (p : Nat × Nat) (hi : BSInv st) :
    let st' : BuildState := if (!st.prodSet.contains p) = true then
        { st with prodPairs := st.prodPairs.push p, prodSet := st.prodSet.insert p } else st
    BSInv st' ∧ BSMono st st' ∧ p ∈ st'.prodPairs.toList :=
  condInsertProd_spec st p hi

/-- `zeroVars` updates preserve both invariants. -/
theorem setZero_spec (st : BuildState) (z : Std.HashSet.Raw Nat) (hi : BSInv st) :
    let st' : BuildState := { st with zeroVars := z }
    BSInv st' ∧ BSMono st st' :=
  ⟨hi.of_eq rfl rfl rfl rfl rfl, BSMono.of_eq rfl rfl (fun _ h => h) (fun _ h => h)⟩

/-! ### `internSt`, `markBoolSt` -/

theorem internSt_spec (st : BuildState) (a : Affine) (hi : BSInv st) :
    BSInv (internSt st a).2 ∧ BSMono st (internSt st a).2 ∧
    (internSt st a).2.internMap[a]? = some (internSt st a).1 ∧
    (internSt st a).1 < (internSt st a).2.affs.size := by
  unfold internSt
  cases hm : st.internMap[a]? with
  | some id =>
    exact ⟨hi, BSMono.refl st, hm, (hi.intern_sound a id hm).1⟩
  | none =>
    dsimp only
    refine ⟨{
      internWF := hi.internWF.insert
      boolSz := by simp [hi.boolSz]
      intern_sound := fun x id hget => by
        rw [Std.HashMap.Raw.getElem?_insert hi.internWF] at hget
        by_cases hax : a = x
        · subst hax
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
          subst hget
          exact ⟨by simp, push_getElem!_size st.affs a⟩
        · simp only [beq_false_of_ne hax, Bool.false_eq_true, ↓reduceIte] at hget
          obtain ⟨hlt, heq⟩ := hi.intern_sound x id hget
          exact ⟨by simp; omega, by rw [push_getElem!_lt st.affs a hlt]; exact heq⟩
      prodWF := hi.prodWF
      prodSet_sound := hi.prodSet_sound
    }, {
      intern := fun x id hget => by
        rw [Std.HashMap.Raw.getElem?_insert hi.internWF]
        have hne : a ≠ x := by
          intro h; subst h; rw [hm] at hget; cases hget
        simp [beq_false_of_ne hne, hget]
      affs := fun id hlt => ⟨by simp; omega, push_getElem!_lt st.affs a hlt⟩
      bools := fun id hb => by
        by_cases hlt : id < st.isBool.size
        · rw [push_getElem!_lt st.isBool false hlt]; exact hb
        · simp [getElem!_def, Array.getElem?_eq_none (show st.isBool.size ≤ id by omega)] at hb
      pairs := fun _ h => h
    }, by simp [Std.HashMap.Raw.getElem?_insert hi.internWF], by simp⟩

theorem markBoolSt_spec (st : BuildState) (x : Affine) (hi : BSInv st) :
    BSInv (markBoolSt st x).2 ∧ BSMono st (markBoolSt st x).2 ∧ StHasBool (markBoolSt st x).2 x := by
  unfold markBoolSt
  obtain ⟨hi1, hm1, hget, hlt⟩ := internSt_spec st x hi
  generalize hr : internSt st x = r at hi1 hm1 hget hlt
  rcases r with ⟨id, s1⟩
  dsimp only at hi1 hm1 hget hlt ⊢
  split
  · rename_i hb
    exact ⟨hi1, hm1, id, hget, hb⟩
  · obtain ⟨hi2, hm2⟩ := setBool_spec s1 id hi1
    refine ⟨hi2, hm1.trans hm2, id, hget, setBool_true s1 (by rw [hi1.boolSz]; exact hlt)⟩

theorem markTwo_spec (st : BuildState) (x y : Affine) (hi : BSInv st) :
    BSInv (markBoolSt (markBoolSt st x).2 y).2 ∧ BSMono st (markBoolSt (markBoolSt st x).2 y).2 ∧
    StHasBool (markBoolSt (markBoolSt st x).2 y).2 x ∧ StHasBool (markBoolSt (markBoolSt st x).2 y).2 y := by
  obtain ⟨hi1, hm1, hb1⟩ := markBoolSt_spec st x hi
  obtain ⟨hi2, hm2, hb2⟩ := markBoolSt_spec _ y hi1
  exact ⟨hi2, hm1.trans hm2, hb1.mono hm2, hb2⟩

/-! ### `recordPairSt` -/

/-- Exact list of affines marked boolean by `recordPairSt st a b`. -/
def recordPairMarkedBools (a b : Affine) : List Affine :=
  if (b == a.sub (Affine.constant 1)) = true then [a, (Affine.constant 1).sub a]
  else if (a == b.sub (Affine.constant 1)) = true then [b, (Affine.constant 1).sub b]
  else if (a.add b == Affine.constant 1) = true then [a, b]
  else if (b == a.add (Affine.constant 1)) = true then [a.neg, (Affine.constant 1).sub a.neg]
  else if (a == b.add (Affine.constant 1)) = true then [b.neg, (Affine.constant 1).sub b.neg]
  else if (a.add b == (Affine.constant 1).neg) = true then [a.neg, b.neg]
  else []

/-- Post-condition of `recordPairSt st0 a b`. -/
def RPFinal (st0 : BuildState) (a b : Affine) (s : BuildState) : Prop :=
  BSInv s ∧ BSMono st0 s ∧ StHasPair s a b ∧ StHasPair s b a ∧
    ∀ x ∈ recordPairMarkedBools a b, StHasBool s x

private theorem markTwo_branch {st s : BuildState} {x y : Affine} {L : List Affine}
    (hs : BSInv s) (hms : BSMono st s) (hL : ∀ z ∈ L, z = x ∨ z = y) :
    BSInv (markBoolSt (markBoolSt s x).2 y).2 ∧ BSMono st (markBoolSt (markBoolSt s x).2 y).2 ∧
      ∀ z ∈ L, StHasBool (markBoolSt (markBoolSt s x).2 y).2 z := by
  obtain ⟨hi2, hm2, hb1, hb2⟩ := markTwo_spec s x y hs
  refine ⟨hi2, hms.trans hm2, fun z hz => ?_⟩
  rcases hL z hz with rfl | rfl
  · exact hb1
  · exact hb2

/-- Final product-pair stage, stated on an already-interned pair `(aid, bid)`. -/
private theorem rpTail_final {st s2 : BuildState} {a b : Affine} {aid bid : Nat}
    (hm : BSMono st s2) (hga : s2.internMap[a]? = some aid)
    (hgb : s2.internMap[b]? = some bid) (hbs : ∀ x ∈ recordPairMarkedBools a b, StHasBool s2 x)
    {s3 : BuildState} (hm3 : BSMono s2 s3) (hp3 : (aid, bid) ∈ s3.prodPairs.toList)
    {s4 : BuildState} (hi4 : BSInv s4) (hm4 : BSMono s3 s4) (hp4 : (bid, aid) ∈ s4.prodPairs.toList) :
    RPFinal st a b s4 := by
  have hm34 := hm3.trans hm4
  exact ⟨hi4, hm.trans hm34,
    ⟨aid, bid, hm34.intern a aid hga, hm34.intern b bid hgb, hm4.pairs _ hp3⟩,
    ⟨bid, aid, hm34.intern b bid hgb, hm34.intern a aid hga, hp4⟩,
    fun x hx => (hbs x hx).mono hm34⟩

theorem recordPairSt_spec (st : BuildState) (a b : Affine) (hi : BSInv st) :
    RPFinal st a b (recordPairSt st a b).2 := by
  unfold recordPairSt
  extract_lets one st' added jp1 added' jpTail na nb jpMark
  have hone : one = Affine.constant 1 := rfl
  have hna : na = a.neg := rfl
  have hnb : nb = b.neg := rfl
  have hst' : st' = st := rfl
  have hjp1 : ∀ (r : Unit) (s : BuildState) (ad : Bool), (jp1 r s ad).run.2 = s := fun _ _ _ => rfl
  clear_value jp1
  -- tail: intern `a`, `b`, then record both product directions
  have hjpTail : ∀ (r : Unit) (s : BuildState) (ad : Bool), BSInv s → BSMono st s →
      (∀ x ∈ recordPairMarkedBools a b, StHasBool s x) → RPFinal st a b (jpTail r s ad).run.2 := by
    intro r s ad hs hms hbs
    simp only [jpTail]
    obtain ⟨hiA, hmA, hgetA, hltA⟩ := internSt_spec s a hs
    generalize internSt s a = pA at hiA hmA hgetA hltA ⊢
    obtain ⟨aid, s1⟩ := pA
    dsimp only at hiA hmA hgetA hltA ⊢
    obtain ⟨hiB, hmB, hgetB, hltB⟩ := internSt_spec s1 b hiA
    generalize internSt s1 b = pB at hiB hmB hgetB hltB ⊢
    obtain ⟨bid, s2⟩ := pB
    dsimp only at hiB hmB hgetB hltB ⊢
    have hga := hmB.intern a aid hgetA
    have hm02 : BSMono st s2 := (hms.trans hmA).trans hmB
    have hbs2 : ∀ x ∈ recordPairMarkedBools a b, StHasBool s2 x :=
      fun x hx => ((hbs x hx).mono hmA).mono hmB
    split
    · obtain ⟨hi3, hm3, hp3⟩ := insertProd_spec' s2 (aid, bid) hiB
      split
      · obtain ⟨hi4, hm4, hp4⟩ := insertProd_spec' _ (bid, aid) hi3
        rw [hjp1]
        exact rpTail_final hm02 hga hgetB hbs2 hm3 hp3 hi4 hm4 hp4
      · rename_i hc
        rw [hjp1]
        exact rpTail_final hm02 hga hgetB hbs2 hm3 hp3 hi3 (BSMono.refl _)
          (hi3.prodSet_sound _ (by simpa using hc))
    · rename_i hc0
      have hp3 : (aid, bid) ∈ s2.prodPairs.toList := hiB.prodSet_sound _ (by simpa using hc0)
      split
      · obtain ⟨hi4, hm4, hp4⟩ := insertProd_spec' s2 (bid, aid) hiB
        rw [hjp1]
        exact rpTail_final hm02 hga hgetB hbs2 (BSMono.refl _) hp3 hi4 hm4 hp4
      · rename_i hc
        rw [hjp1]
        exact rpTail_final hm02 hga hgetB hbs2 (BSMono.refl _) hp3 hiB (BSMono.refl _)
          (hiB.prodSet_sound _ (by simpa using hc))
  clear_value jpTail
  -- marking stage
  have hjpMark : ∀ (r : Unit) (s : BuildState) (ad : Bool), BSInv s → BSMono st s →
      RPFinal st a b (jpMark r s ad).run.2 := by
    intro r s ad hs hms
    simp only [jpMark]
    clear_value one na nb
    subst hone hna hnb
    by_cases c1 : (b == a.sub (Affine.constant 1)) = true
    · simp only [c1, ↓reduceIte]
      obtain ⟨hi2, hm2, hbs⟩ := markTwo_branch (L := recordPairMarkedBools a b) hs hms
        (fun z hz => by
          simp only [recordPairMarkedBools, c1, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          exact hz)
      exact hjpTail _ _ _ hi2 hm2 hbs
    simp only [c1, Bool.false_eq_true, ↓reduceIte]
    by_cases c2 : (a == b.sub (Affine.constant 1)) = true
    · simp only [c2, ↓reduceIte]
      obtain ⟨hi2, hm2, hbs⟩ := markTwo_branch (L := recordPairMarkedBools a b) hs hms
        (fun z hz => by
          simp only [recordPairMarkedBools, c1, c2, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          exact hz)
      exact hjpTail _ _ _ hi2 hm2 hbs
    simp only [c2, Bool.false_eq_true, ↓reduceIte]
    by_cases c3 : (a.add b == Affine.constant 1) = true
    · simp only [c3, ↓reduceIte]
      obtain ⟨hi2, hm2, hbs⟩ := markTwo_branch (L := recordPairMarkedBools a b) hs hms
        (fun z hz => by
          simp only [recordPairMarkedBools, c1, c2, c3, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          exact hz)
      exact hjpTail _ _ _ hi2 hm2 hbs
    simp only [c3, Bool.false_eq_true, ↓reduceIte]
    by_cases c4 : (b == a.add (Affine.constant 1)) = true
    · simp only [c4, ↓reduceIte]
      obtain ⟨hi2, hm2, hbs⟩ := markTwo_branch (L := recordPairMarkedBools a b) hs hms
        (fun z hz => by
          simp only [recordPairMarkedBools, c1, c2, c3, c4, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          exact hz)
      exact hjpTail _ _ _ hi2 hm2 hbs
    simp only [c4, Bool.false_eq_true, ↓reduceIte]
    by_cases c5 : (a == b.add (Affine.constant 1)) = true
    · simp only [c5, ↓reduceIte]
      obtain ⟨hi2, hm2, hbs⟩ := markTwo_branch (L := recordPairMarkedBools a b) hs hms
        (fun z hz => by
          simp only [recordPairMarkedBools, c1, c2, c3, c4, c5, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          exact hz)
      exact hjpTail _ _ _ hi2 hm2 hbs
    simp only [c5, Bool.false_eq_true, ↓reduceIte]
    by_cases c6 : (a.add b == (Affine.constant 1).neg) = true
    · simp only [c6, ↓reduceIte]
      obtain ⟨hi2, hm2, hbs⟩ := markTwo_branch (L := recordPairMarkedBools a b) hs hms
        (fun z hz => by
          simp only [recordPairMarkedBools, c1, c2, c3, c4, c5, c6, Bool.false_eq_true,
            ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hz
          exact hz)
      exact hjpTail _ _ _ hi2 hm2 hbs
    simp only [c6, Bool.false_eq_true, ↓reduceIte]
    refine hjpTail _ _ _ hs hms (fun x hx => ?_)
    simp only [recordPairMarkedBools, c1, c2, c3, c4, c5, c6, Bool.false_eq_true, ↓reduceIte,
      List.not_mem_nil] at hx
  clear_value jpMark
  -- zero-variable stage
  clear_value st'
  subst hst'
  split
  · split
    · split
      · obtain ⟨hz, hmz⟩ := setZero_spec st' (st'.zeroVars.insert _) hi
        exact hjpMark _ _ _ hz hmz
      · exact hjpMark _ _ _ hi (BSMono.refl st')
    · exact hjpMark _ _ _ hi (BSMono.refl st')
  · exact hjpMark _ _ _ hi (BSMono.refl st')

/-- Unbundled form of `recordPairSt_spec`. -/
theorem recordPairSt_props (st : BuildState) (a b : Affine) (hi : BSInv st) :
    BSInv (recordPairSt st a b).2 ∧ BSMono st (recordPairSt st a b).2 ∧
    StHasPair (recordPairSt st a b).2 a b ∧ StHasPair (recordPairSt st a b).2 b a ∧
    (∀ x ∈ recordPairMarkedBools a b, StHasBool (recordPairSt st a b).2 x) :=
  recordPairSt_spec st a b hi

/-! ### `sortPairs` -/

theorem sortPairs_spec (st : BuildState) (hi : BSInv st) :
    BSInv (sortPairs st) ∧ BSMono st (sortPairs st) := by
  unfold sortPairs
  have hmem : ∀ p, p ∈ (st.prodPairs.qsort (fun (p1, q1) (p2, q2) =>
      decide (st.affs[p1]!.terms.size + st.affs[q1]!.terms.size <
        st.affs[p2]!.terms.size + st.affs[q2]!.terms.size))).toList ↔ p ∈ st.prodPairs.toList :=
    fun p => by
      simp only [Array.mem_toList_iff]
      exact mem_qsort
  refine ⟨{
    internWF := hi.internWF
    boolSz := hi.boolSz
    intern_sound := hi.intern_sound
    prodWF := hi.prodWF
    prodSet_sound := fun p hp => (hmem p).mpr (hi.prodSet_sound p hp)
  }, BSMono.of_eq rfl rfl (fun _ h => h) (fun p hp => (hmem p).mpr hp)⟩

/-! ### Frame lemmas: `extractZeroVars`, `discoverZeroVarsStep`, `discoverZeroVarsFixpoint`

These only ever rewrite `zeroVars`; every other `BuildState` field is untouched. -/

/-- `s'` agrees with `s` on every field except `zeroVars`. -/
def SameFrame (s s' : BuildState) : Prop :=
  s'.internMap = s.internMap ∧ s'.affs = s.affs ∧ s'.isBool = s.isBool ∧
    s'.prodPairs = s.prodPairs ∧ s'.prodSet = s.prodSet

theorem SameFrame.refl (s : BuildState) : SameFrame s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SameFrame.trans {s1 s2 s3 : BuildState} (h12 : SameFrame s1 s2) (h23 : SameFrame s2 s3) :
    SameFrame s1 s3 :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1,
    h23.2.2.2.1.trans h12.2.2.2.1, h23.2.2.2.2.trans h12.2.2.2.2⟩

theorem SameFrame.bsInv {s s' : BuildState} (h : SameFrame s s') (hi : BSInv s) : BSInv s' :=
  hi.of_eq h.1 h.2.1 (by rw [h.2.2.1]) h.2.2.2.2 h.2.2.2.1

theorem SameFrame.bsMono {s s' : BuildState} (h : SameFrame s s') : BSMono s s' :=
  BSMono.of_eq h.1 h.2.1 (fun id hb => by rw [h.2.2.1]; exact hb) (fun p hp => by rw [h.2.2.2.1]; exact hp)

theorem SameFrame.setZero (s : BuildState) (z : Std.HashSet.Raw Nat) :
    SameFrame s { s with zeroVars := z } := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem extractZeroVars_frame (d : Affine) (s : BuildState) :
    SameFrame s (extractZeroVars d s).2 := by
  unfold extractZeroVars
  extract_lets c0 cols zvars added added'
  split
  · exact SameFrame.refl s
  · split
    · split
      · exact SameFrame.refl s
      · exact SameFrame.setZero s _
    · split
      · exact SameFrame.refl s
      · refine id_run_bind_of (Q := fun r : Bool × BuildState => SameFrame s r.2)
          (R := fun p : Option (Bool × BuildState) × Array Nat =>
            p.1 = none ∨ p.1 = some (false, s)) ?_ ?_
        · refine forIn_array_inv (fun p : Option (Bool × BuildState) × Array Nat =>
            p.1 = none ∨ p.1 = some (false, s)) _ _ _ (Or.inl rfl) ?_
          intro x _ p _
          obtain ⟨k, coeff⟩ := x
          dsimp only
          repeat' split
          all_goals first | exact Or.inl rfl | exact Or.inr rfl
        · intro r hr
          dsimp only
          rcases hr with h | h
          · rw [h]
            dsimp only
            exact id_run_bind_of (Q := fun r : Bool × BuildState => SameFrame s r.2)
              (R := fun _ => True) trivial (fun _ _ => SameFrame.setZero s _)
          · rw [h]
            exact SameFrame.refl s

theorem extractZeroVars_frame_of_eq {d : Affine} {s : BuildState} {e : Bool × BuildState}
    (h : extractZeroVars d s = e) : SameFrame s e.2 := by
  rw [← h]; exact extractZeroVars_frame d s

theorem discoverZeroVarsStep_frame (baseProdLen : Nat) (linearZeros : Array Affine)
    (st0 : BuildState) : SameFrame st0 (discoverZeroVarsStep baseProdLen linearZeros st0).2 := by
  unfold discoverZeroVarsStep
  extract_lets st zc zc'
  refine id_run_bind_of (Q := fun r : Bool × BuildState => SameFrame st0 r.2)
    (R := fun p : BuildState × Bool => SameFrame st0 p.1) ?_ ?_
  · refine forIn_range_inv (fun p : BuildState × Bool => SameFrame st0 p.1) _ _ _
      (SameFrame.refl st0) ?_
    intro idx _ p hp
    dsimp only
    split
    · exact hp
    · split
      · generalize hE : extractZeroVars _ p.1 = e
        have hf := extractZeroVars_frame_of_eq hE
        obtain ⟨added, st'⟩ := e
        dsimp only at hf ⊢
        split
        · exact hp.trans hf
        · exact hp
      · exact hp
  · intro r1 h1
    dsimp only
    refine id_run_bind_of (Q := fun r : Bool × BuildState => SameFrame st0 r.2)
      (R := fun p : BuildState × Bool => SameFrame st0 p.1) ?_ ?_
    · refine forIn_array_inv (fun p : BuildState × Bool => SameFrame st0 p.1) _ _ _ h1 ?_
      intro lz _ p hp
      try dsimp only
      generalize hE : extractZeroVars _ p.1 = e
      have hf := extractZeroVars_frame_of_eq hE
      obtain ⟨added, st'⟩ := e
      dsimp only at hf ⊢
      split
      · exact hp.trans hf
      · exact hp
    · intro r2 h2
      exact h2

theorem discoverZeroVarsFixpoint_frame (baseProdLen : Nat) (linearZeros : Array Affine) :
    ∀ (fuel : Nat) (st : BuildState) (anyAdded : Bool),
      SameFrame st (discoverZeroVarsFixpoint baseProdLen linearZeros fuel st anyAdded).2
  | 0, st, _ => SameFrame.refl st
  | fuel + 1, st, anyAdded => by
    unfold discoverZeroVarsFixpoint
    have hstep := discoverZeroVarsStep_frame baseProdLen linearZeros st
    generalize discoverZeroVarsStep baseProdLen linearZeros st = res at hstep ⊢
    rcases res with ⟨zChanged, st'⟩
    dsimp only at hstep ⊢
    split
    · exact hstep.trans (discoverZeroVarsFixpoint_frame baseProdLen linearZeros fuel st' true)
    · exact hstep

/-! ## Section 3: Axiom Fences -/

section BaseAxiomFences

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.sortedDedup_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sortedDedup_spec

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.sortedContains_eq_true_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sortedContains_eq_true_of_mem

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.sortedHasCommon_eq_true_of_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sortedHasCommon_eq_true_of_common

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.internSt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms internSt_spec

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.recordPairSt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recordPairSt_spec

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.sortPairs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sortPairs_spec

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.discoverZeroVarsFixpoint_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms discoverZeroVarsFixpoint_frame

end BaseAxiomFences

end Ix.Cert.ProgramBridge.DynamicMemsegCert
