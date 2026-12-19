import Ix.Cert.ProgramBridge.DynMemsegSoundAlg

set_option autoImplicit false

/-! # Per-Row Semantic Soundness of `BoolAnalysis` (`W7` / Phase C2, Tier C)

`Pinned.keyCircuitHasForbiddenMemseg c = false` for a dynamic-channel lookup with negative-term
channel tags needs the dominating positive column to survive `ba.dropZeroVars`, i.e. an UPPER
bound on `ba.zeroVars` for `ba := BoolAnalysis.build nodes zeros affs`.

A syntactic closed-set argument fails (`sortPairs` re-sorts derived pairs into the `baseProdLen`
window scanned by `discoverZeroVarsStep`), so this module proves that `BoolAnalysis` is
**semantically sound on every row**: if a row `ρ` (current-row `Main` column values) satisfies
every `zeros` constraint that `BoolAnalysis` consumes (`RowSatZeros`), then

* every `zeroVars` column vanishes on `ρ`,
* every `isBool` affine evaluates to `0` or `1` on `ρ`,
* every `prodPairs` / `prodSet` pair has a vanishing factor on `ρ`,
* every `zwoCols` entry `s ∋ c` satisfies `ρ s ≡ 0 → ρ c ≡ 0`.

The invariant (`RowSound`, `ZwoSound`) is preserved by the initial zero scan of `buildInner`,
`sortPairs`, `recordPairSt`, `extractZeroVars`, `discoverZeroVarsStep`/`Fixpoint`, every rule of
`buildInnerStep` and `buildInnerFixpoint`. Headline: `zeroVars_contains_false_of_row`.

Module layout:
* `DynMemsegSoundAlg`: row semantics `ev` of `Affine` and its homomorphism laws.
* `DynMemsegSoundCore` (this file): the row model, `RowSound`, the primitive operations
  (`internSt`, `markBoolSt`, `recordPairSt`, `sortPairs`), `extractZeroVars` and `discoverZeroVars*`.
* `DynMemsegSoundCopy`: `buildInnerStep = stepCopy`, with loop bodies as named definitions.
* `DynMemsegSoundStep`: every `buildInnerStep` rule, `buildInnerStep_sound`,
  `buildInnerFixpoint_sound`.
* `DynMemsegSound`: the `buildInner` zero scan and the headline.

`leEdges` is write-only inside `buildInnerStep`/`buildInnerFixpoint` (never read back), so it
carries no invariant here.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.AdmissionSpec
open BoolAnalysis
open Ix.CompileCert.Canon

/-! ## Section 1: Arithmetic and Container Helpers -/

theorem P_eq : GOLDILOCKS_P_NAT = 18446744069414584321 := rfl

/-- Boolean row value. -/
def IsB (x : Nat) : Prop := x = 0 ∨ x = 1

theorem ev_one (ρ : Nat → Nat) : ev ρ (Affine.constant 1) = 1 := by
  rw [ev_constant, P_eq]

theorem ev_zero (ρ : Nat → Nat) : ev ρ (Affine.constant 0) = 0 := by
  rw [ev_constant, P_eq]

theorem ev_default (ρ : Nat → Nat) : ev ρ (default : Affine) = 0 := by
  rw [ev_eq_sum]
  rfl

theorem lt_of_getElem!_true {xs : Array Bool} {j : Nat} (h : xs[j]! = true) : j < xs.size := by
  by_cases hj : j < xs.size
  · exact hj
  · simp [getElem!_def, Array.getElem?_eq_none (Nat.le_of_not_lt hj)] at h

theorem getElem!_set!_true_imp (xs : Array Bool) (i j : Nat) (h : (xs.set! i true)[j]! = true) :
    xs[j]! = true ∨ j = i := by
  by_cases hij : i = j
  · exact Or.inr hij.symm
  · rw [set!_getElem!_ne xs true hij] at h
    exact Or.inl h

theorem getElem!_push_false_imp (xs : Array Bool) (j : Nat) (h : (xs.push false)[j]! = true) :
    xs[j]! = true := by
  by_cases hj : j < xs.size
  · rw [push_getElem!_lt xs false hj] at h
    exact h
  · have hlt := lt_of_getElem!_true h
    simp only [Array.size_push] at hlt
    have hje : j = xs.size := by omega
    subst hje
    rw [push_getElem!_size] at h
    cases h

theorem set_contains_insert {s : Std.HashSet.Raw Nat} (hs : s.WF) (x y : Nat) :
    (s.insert x).contains y = true ↔ x = y ∨ s.contains y = true := by
  rw [Std.HashSet.Raw.contains_insert hs]
  simp only [Bool.or_eq_true, beq_iff_eq]

/-! ### `HashMap` of `HashSet` invariants -/

/-- Every entry `k ↦ s` of `m` is a `WF` set all of whose members `x` satisfy `R k x`. -/
structure MapSetInv (m : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) (R : Nat → Nat → Prop) :
    Prop where
  wf : m.WF
  val : ∀ k s, m[k]? = some s → s.WF ∧ ∀ x, s.contains x = true → R k x

theorem MapSetInv.empty (R : Nat → Nat → Prop) : MapSetInv rawMapEmpty R :=
  ⟨rawMapEmpty_wf, fun k s h => by rw [rawMapEmpty_getElem?] at h; cases h⟩

theorem MapSetInv.getD {m : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)} {R : Nat → Nat → Prop}
    (h : MapSetInv m R) (k : Nat) :
    (m.getD k rawSetEmpty).WF ∧ ∀ x, (m.getD k rawSetEmpty).contains x = true → R k x := by
  rw [Std.HashMap.Raw.getD_eq_getD_getElem? h.wf]
  cases hk : m[k]? with
  | none =>
    simp only [Option.getD_none]
    exact ⟨rawSetEmpty_wf, fun x hx => by rw [rawSetEmpty_contains] at hx; cases hx⟩
  | some s =>
    simp only [Option.getD_some]
    exact h.val k s hk

theorem MapSetInv.insert {m : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)} {R : Nat → Nat → Prop}
    (h : MapSetInv m R) (k : Nat) (s : Std.HashSet.Raw Nat) (hs : s.WF)
    (hR : ∀ x, s.contains x = true → R k x) : MapSetInv (m.insert k s) R := by
  refine ⟨h.wf.insert, fun k' s' hk' => ?_⟩
  rw [Std.HashMap.Raw.getElem?_insert h.wf] at hk'
  by_cases hkk : k = k'
  · subst hkk
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hk'
    subst hk'
    exact ⟨hs, hR⟩
  · simp only [beq_false_of_ne hkk, Bool.false_eq_true, ↓reduceIte] at hk'
    exact h.val k' s' hk'

theorem MapSetInv.insert_getD {m : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)}
    {R : Nat → Nat → Prop} (h : MapSetInv m R) (k x : Nat) (hx : R k x) :
    MapSetInv (m.insert k ((m.getD k rawSetEmpty).insert x)) R := by
  obtain ⟨hwf, hR⟩ := h.getD k
  refine h.insert k _ hwf.insert (fun y hy => ?_)
  rcases (set_contains_insert hwf x y).mp hy with rfl | hy
  · exact hx
  · exact hR y hy

theorem MapSetInv.of_toArray {m : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)} {R : Nat → Nat → Prop}
    (h : MapSetInv m R) {k : Nat} {s : Std.HashSet.Raw Nat} (hm : (k, s) ∈ m.toArray.toList) :
    s.WF ∧ ∀ x, s.contains x = true → R k x :=
  h.val k s ((Std.HashMap.Raw.mem_toArray_iff_getElem?_eq_some h.wf).mp (Array.mem_toList_iff.mp hm))

theorem MapSetInv.of_toList {m : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)} {R : Nat → Nat → Prop}
    (h : MapSetInv m R) {k : Nat} {s : Std.HashSet.Raw Nat} (hm : (k, s) ∈ m.toList) :
    s.WF ∧ ∀ x, s.contains x = true → R k x :=
  h.val k s ((Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some h.wf).mp hm)

/-- `forIn` invariant over a `Std.HashSet.Raw` (element membership is exposed). -/
theorem forIn_set_inv {σ : Type} (P : σ → Prop) (s : Std.HashSet.Raw Nat) (hs : s.WF) (init : σ)
    (f : Nat → σ → Id (ForInStep σ)) (hinit : P init)
    (hstep : ∀ x, s.contains x = true → ∀ st, P st → P (f x st).run.value) :
    P (forIn (m := Id) s init f).run := by
  rw [Std.HashSet.Raw.forIn_eq_forIn_toList hs]
  refine forIn_list_inv P _ init f hinit (fun x hx st hst => hstep x ?_ st hst)
  exact Std.HashSet.Raw.mem_iff_contains.mp ((Std.HashSet.Raw.mem_toList hs).mp hx)

/-- `forIn` invariant over a `Std.HashMap.Raw` (entry lookup is exposed). -/
theorem forIn_map_inv {β σ : Type} (P : σ → Prop) (m : Std.HashMap.Raw Nat β) (hm : m.WF)
    (init : σ) (f : Nat × β → σ → Id (ForInStep σ)) (hinit : P init)
    (hstep : ∀ k v, m[k]? = some v → ∀ st, P st → P (f (k, v) st).run.value) :
    P (forIn (m := Id) m init f).run := by
  rw [Std.HashMap.Raw.forIn_eq_forIn_toList hm]
  refine forIn_list_inv P _ init f hinit (fun x hx st hst => ?_)
  obtain ⟨k, v⟩ := x
  exact hstep k v ((Std.HashMap.Raw.mem_toList_iff_getElem?_eq_some hm).mp hx) st hst

/-- A loop whose body only exits (`done`) into an "exited" state `E` and otherwise yields a
non-exited state on `good` elements: if the final state is not exited, every element was good. -/
theorem forIn_list_all_good {α σ : Type} (good : α → Prop) (E : σ → Prop) :
    ∀ (L : List α) (init : σ) (f : α → σ → Id (ForInStep σ)),
      ¬ E init →
      (∀ x ∈ L, ∀ s, ¬ E s →
        (∀ s', (f x s).run = .yield s' → good x ∧ ¬ E s') ∧
        (∀ s', (f x s).run = .done s' → E s')) →
      ¬ E (forIn (m := Id) L init f).run → ∀ x ∈ L, good x
  | [], _, _, _, _, _ => fun x hx => by cases hx
  | y :: ys, init, f, hinit, hstep, hfin => by
    rw [List.forIn_cons, Id.run_bind] at hfin
    obtain ⟨hy, hd⟩ := hstep y (List.mem_cons_self ..) init hinit
    cases hfy : (f y init).run with
    | done s' =>
      rw [hfy] at hfin
      exact absurd (hd s' hfy) hfin
    | yield s' =>
      rw [hfy] at hfin
      obtain ⟨hgy, hs'⟩ := hy s' hfy
      have ih := forIn_list_all_good good E ys s' f hs'
        (fun x hx s hs => hstep x (List.mem_cons_of_mem y hx) s hs) hfin
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hgy
      · exact ih x hx

/-! ## Section 2: Row Model and the `RowSound` Invariant -/

/-- Product of row values of a factor list. -/
def prodEval (ρ : Nat → Nat) (fs : List Affine) : Nat :=
  fs.foldr (fun f acc => ev ρ f * acc) 1

/-- The row `ρ` satisfies every `zeros` constraint consumed by `BoolAnalysis`: each factorization
`collectMulFactorsExt nodes z affs = some (0, fs)` with only current-row factors has a vanishing
product mod `p`. -/
def RowSatZeros (nodes : Array NodeView) (zeros : Array Nat) (affs : Array (Option Affine))
    (ρ : Nat → Nat) : Prop :=
  ∀ z ∈ zeros.toList, ∀ fs : Array Affine, collectMulFactorsExt nodes z affs = some (0, fs) →
    fs.all Affine.isCurOnly = true → prodEval ρ fs.toList % GOLDILOCKS_P_NAT = 0

theorem prodEval_zero (ρ : Nat → Nat) :
    ∀ (fs : List Affine), prodEval ρ fs % GOLDILOCKS_P_NAT = 0 → ∃ f ∈ fs, ev ρ f = 0
  | [], h => by simp [prodEval, P_eq] at h
  | f :: fs, h => by
    have h' : (ev ρ f * prodEval ρ fs) % GOLDILOCKS_P_NAT = 0 := h
    rcases goldilocks_p_dvd_mul h' with hf | hr
    · rw [Nat.mod_eq_of_lt (ev_lt ρ f)] at hf
      exact ⟨f, List.mem_cons_self .., hf⟩
    · obtain ⟨g, hg, hg0⟩ := prodEval_zero ρ fs hr
      exact ⟨g, List.mem_cons_of_mem f hg, hg0⟩

/-- Per-row soundness invariant of a `BuildState`. -/
structure RowSound (ρ : Nat → Nat) (st : BuildState) : Prop where
  bs : BSInv st
  pos : 0 < st.affs.size
  ev0 : ev ρ st.affs[0]! = 0
  zwf : st.zeroVars.WF
  zeros : ∀ c : Nat, st.zeroVars.contains c = true → ρ c % GOLDILOCKS_P_NAT = 0
  bools : ∀ id : Nat, st.isBool[id]! = true → IsB (ev ρ st.affs[id]!)
  pairs : ∀ p ∈ st.prodPairs.toList, p.1 < st.affs.size ∧ p.2 < st.affs.size ∧
    (ev ρ st.affs[p.1]! = 0 ∨ ev ρ st.affs[p.2]! = 0)

/-- `zwoCols` soundness: `s ∋ c` means `ρ s ≡ 0 → ρ c ≡ 0`. -/
def ZwoSound (ρ : Nat → Nat) (zwo : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat)) : Prop :=
  MapSetInv zwo (fun s c => ρ s % GOLDILOCKS_P_NAT = 0 → ρ c % GOLDILOCKS_P_NAT = 0)

variable {ρ : Nat → Nat}

theorem RowSound.aff_of_intern {st : BuildState} (h : RowSound ρ st) {a : Affine} {id : Nat}
    (hm : st.internMap[a]? = some id) : st.affs[id]! = a :=
  (h.bs.intern_sound a id hm).2

theorem RowSound.bool_of_intern {st : BuildState} (h : RowSound ρ st) {a : Affine} {id : Nat}
    (hm : st.internMap[a]? = some id) (hb : st.isBool[id]! = true) : IsB (ev ρ a) := by
  have := h.bools id hb
  rwa [h.aff_of_intern hm] at this

theorem RowSound.pairAt {st : BuildState} (h : RowSound ρ st) (idx : Nat) :
    (st.prodPairs[idx]!).1 < st.affs.size ∧ (st.prodPairs[idx]!).2 < st.affs.size ∧
      (ev ρ st.affs[(st.prodPairs[idx]!).1]! = 0 ∨ ev ρ st.affs[(st.prodPairs[idx]!).2]! = 0) := by
  by_cases hi : idx < st.prodPairs.size
  · rw [getElem!_pos st.prodPairs idx hi]
    exact h.pairs _ (Array.getElem_mem_toList hi)
  · rw [getElem!_neg st.prodPairs idx hi]
    exact ⟨h.pos, h.pos, Or.inl h.ev0⟩

theorem RowSound.pair_of_contains {st : BuildState} (h : RowSound ρ st) {i j : Nat}
    (hc : st.prodSet.contains (i, j) = true) :
    ev ρ st.affs[i]! = 0 ∨ ev ρ st.affs[j]! = 0 :=
  (h.pairs _ (h.bs.prodSet_sound _ hc)).2.2

theorem RowSound.boolCol {st : BuildState} (h : RowSound ρ st) {col id : Nat}
    (hm : st.internMap[Affine.mainCur col]? = some id) (hb : st.isBool[id]! = true) :
    IsB (ρ col % GOLDILOCKS_P_NAT) := by
  have := h.bool_of_intern hm hb
  rwa [ev_mainCur] at this

/-! ### Transport lemmas -/

/-- Interning-style growth: only `internMap`/`affs`/`isBool` grow, no new `isBool = true`. -/
theorem RowSound.grow {s1 s2 : BuildState} (h : RowSound ρ s1) (hbs : BSInv s2)
    (hm : BSMono s1 s2) (hz : s2.zeroVars = s1.zeroVars) (hp : s2.prodPairs = s1.prodPairs)
    (hb : ∀ id : Nat, s2.isBool[id]! = true → s1.isBool[id]! = true) : RowSound ρ s2 where
  bs := hbs
  pos := (hm.affs 0 h.pos).1
  ev0 := by rw [(hm.affs 0 h.pos).2]; exact h.ev0
  zwf := by rw [hz]; exact h.zwf
  zeros c hc := by rw [hz] at hc; exact h.zeros c hc
  bools id hid := by
    have h1 := hb id hid
    have hlt : id < s1.affs.size := by
      have := lt_of_getElem!_true h1
      rw [h.bs.boolSz] at this
      exact this
    rw [(hm.affs id hlt).2]
    exact h.bools id h1
  pairs p hp' := by
    rw [hp] at hp'
    obtain ⟨h1, h2, h3⟩ := h.pairs p hp'
    refine ⟨(hm.affs _ h1).1, (hm.affs _ h2).1, ?_⟩
    rw [(hm.affs _ h1).2, (hm.affs _ h2).2]
    exact h3

theorem RowSound.setBool {st : BuildState} (h : RowSound ρ st) (id : Nat)
    (hb : IsB (ev ρ st.affs[id]!)) :
    RowSound ρ { st with isBool := st.isBool.set! id true } where
  bs := (setBool_spec st id h.bs).1
  pos := h.pos
  ev0 := h.ev0
  zwf := h.zwf
  zeros := h.zeros
  bools j hj := by
    rcases getElem!_set!_true_imp st.isBool id j hj with hj | rfl
    · exact h.bools j hj
    · exact hb
  pairs := h.pairs

theorem RowSound.insertPair {st : BuildState} (h : RowSound ρ st) (i j : Nat)
    (hi : i < st.affs.size) (hj : j < st.affs.size)
    (hz : ev ρ st.affs[i]! = 0 ∨ ev ρ st.affs[j]! = 0) :
    RowSound ρ { st with prodSet := st.prodSet.insert (i, j), prodPairs := st.prodPairs.push (i, j) } where
  bs := (insertProd_spec st (i, j) h.bs).1
  pos := h.pos
  ev0 := h.ev0
  zwf := h.zwf
  zeros := h.zeros
  bools := h.bools
  pairs p hp := by
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact h.pairs p hp
    · exact ⟨hi, hj, hz⟩

/-- Conditional pair insertion (`if !contains p then insert p`), as written in the source. -/
theorem RowSound.condInsertPair {st : BuildState} (h : RowSound ρ st) (i j : Nat)
    (hi : i < st.affs.size) (hj : j < st.affs.size)
    (hz : ev ρ st.affs[i]! = 0 ∨ ev ρ st.affs[j]! = 0) :
    RowSound ρ (if (!st.prodSet.contains (i, j)) = true then
      { st with prodSet := st.prodSet.insert (i, j), prodPairs := st.prodPairs.push (i, j) }
      else st) := by
  split
  · exact h.insertPair i j hi hj hz
  · exact h

theorem RowSound.withZero {st : BuildState} (h : RowSound ρ st) (z : Std.HashSet.Raw Nat)
    (hwf : z.WF) (hz : ∀ c, z.contains c = true → ρ c % GOLDILOCKS_P_NAT = 0) :
    RowSound ρ { st with zeroVars := z } where
  bs := (setZero_spec st z h.bs).1
  pos := h.pos
  ev0 := h.ev0
  zwf := hwf
  zeros := hz
  bools := h.bools
  pairs := h.pairs

theorem RowSound.setZero {st : BuildState} (h : RowSound ρ st) (v : Nat)
    (hv : ρ v % GOLDILOCKS_P_NAT = 0) :
    RowSound ρ { st with zeroVars := st.zeroVars.insert v } :=
  h.withZero _ h.zwf.insert (fun c hc => by
    rcases (set_contains_insert h.zwf v c).mp hc with rfl | hc
    · exact hv
    · exact h.zeros c hc)

/-! ## Section 3: Primitive Operations -/

theorem internSt_frame (st : BuildState) (a : Affine) :
    (internSt st a).2.zeroVars = st.zeroVars ∧ (internSt st a).2.prodPairs = st.prodPairs ∧
      ∀ id : Nat, (internSt st a).2.isBool[id]! = true → st.isBool[id]! = true := by
  unfold internSt
  split
  · exact ⟨rfl, rfl, fun _ h => h⟩
  · exact ⟨rfl, rfl, fun id h => getElem!_push_false_imp st.isBool id h⟩

theorem internSt_sound {st : BuildState} (h : RowSound ρ st) (a : Affine) :
    RowSound ρ (internSt st a).2 ∧ BSMono st (internSt st a).2 ∧
      (internSt st a).2.affs[(internSt st a).1]! = a ∧
      (internSt st a).1 < (internSt st a).2.affs.size := by
  obtain ⟨hi, hm, hget, hlt⟩ := internSt_spec st a h.bs
  obtain ⟨hz, hp, hb⟩ := internSt_frame st a
  exact ⟨h.grow hi hm hz hp hb, hm, (hi.intern_sound a _ hget).2, hlt⟩

theorem markBoolSt_sound {st : BuildState} (h : RowSound ρ st) (x : Affine) (hx : IsB (ev ρ x)) :
    RowSound ρ (markBoolSt st x).2 ∧ BSMono st (markBoolSt st x).2 := by
  unfold markBoolSt
  obtain ⟨h1, hm1, hget, hlt⟩ := internSt_sound h x
  generalize internSt st x = r at h1 hm1 hget hlt
  obtain ⟨id, s1⟩ := r
  dsimp only at h1 hm1 hget hlt ⊢
  split
  · exact ⟨h1, hm1⟩
  · refine ⟨h1.setBool id (by rw [hget]; exact hx), hm1.trans (setBool_spec s1 id h1.bs).2⟩

theorem markTwo_sound {st : BuildState} (h : RowSound ρ st) (x y : Affine) (hx : IsB (ev ρ x))
    (hy : IsB (ev ρ y)) : RowSound ρ (markBoolSt (markBoolSt st x).2 y).2 :=
  (markBoolSt_sound (markBoolSt_sound h x hx).1 y hy).1

theorem sortPairs_sound {st : BuildState} (h : RowSound ρ st) : RowSound ρ (sortPairs st) := by
  obtain ⟨hi, _⟩ := sortPairs_spec st h.bs
  refine ⟨hi, h.pos, h.ev0, h.zwf, h.zeros, h.bools, fun p hp => h.pairs p ?_⟩
  unfold sortPairs at hp
  have hmem := (Array.mem_toList_iff.mp hp)
  exact Array.mem_toList_iff.mpr (mem_qsort.mp hmem)

/-! ### Arithmetic facts for `recordPairSt` boolean marking -/

section RecordArith

theorem arith_sub_one {A B : Nat} (hA : A < GOLDILOCKS_P_NAT)
    (hB : B = (A + (GOLDILOCKS_P_NAT - 1)) % GOLDILOCKS_P_NAT) (h : A = 0 ∨ B = 0) :
    IsB A ∧ IsB ((1 + (GOLDILOCKS_P_NAT - A)) % GOLDILOCKS_P_NAT) := by
  unfold IsB; rw [P_eq] at *; omega

theorem arith_add_eq_one {A B : Nat} (hA : A < GOLDILOCKS_P_NAT) (_hB' : B < GOLDILOCKS_P_NAT)
    (hB : (A + B) % GOLDILOCKS_P_NAT = 1) (h : A = 0 ∨ B = 0) : IsB A ∧ IsB B := by
  unfold IsB; rw [P_eq] at *; omega

theorem arith_add_one {A B : Nat} (hA : A < GOLDILOCKS_P_NAT)
    (hB : B = (A + 1) % GOLDILOCKS_P_NAT) (h : A = 0 ∨ B = 0) :
    IsB ((GOLDILOCKS_P_NAT - A) % GOLDILOCKS_P_NAT) ∧
      IsB ((1 + (GOLDILOCKS_P_NAT - (GOLDILOCKS_P_NAT - A) % GOLDILOCKS_P_NAT)) % GOLDILOCKS_P_NAT) := by
  unfold IsB; rw [P_eq] at *; omega

theorem arith_add_eq_neg_one {A B : Nat} (hA : A < GOLDILOCKS_P_NAT) (hB' : B < GOLDILOCKS_P_NAT)
    (hB : (A + B) % GOLDILOCKS_P_NAT = GOLDILOCKS_P_NAT - 1) (h : A = 0 ∨ B = 0) :
    IsB ((GOLDILOCKS_P_NAT - A) % GOLDILOCKS_P_NAT) ∧ IsB ((GOLDILOCKS_P_NAT - B) % GOLDILOCKS_P_NAT) := by
  unfold IsB; rw [P_eq] at *; omega

theorem arith_self_zero {A B : Nat} (hA : A < GOLDILOCKS_P_NAT) (_hB' : B < GOLDILOCKS_P_NAT)
    (hAB : A = B ∨ A = (GOLDILOCKS_P_NAT - B) % GOLDILOCKS_P_NAT) (h : A = 0 ∨ B = 0) : A = 0 := by
  rw [P_eq] at *; omega

theorem singleVar_zero {a : Affine} {v : Nat} (hv : isSingleVar? a = some v) (h0 : ev ρ a = 0) :
    ρ v % GOLDILOCKS_P_NAT = 0 := by
  have hlt : ρ v % GOLDILOCKS_P_NAT < GOLDILOCKS_P_NAT := Nat.mod_lt _ (by rw [P_eq]; omega)
  rcases ev_isSingleVar ρ hv with h | h <;> rw [h0] at h <;> rw [P_eq] at * <;> omega

end RecordArith

theorem recordPairSt_sound {st : BuildState} (h : RowSound ρ st) (a b : Affine)
    (hab : ev ρ a = 0 ∨ ev ρ b = 0) :
    RowSound ρ (recordPairSt st a b).2 ∧ BSMono st (recordPairSt st a b).2 := by
  refine ⟨?_, (recordPairSt_spec st a b h.bs).2.1⟩
  have hA := ev_lt ρ a
  have hB := ev_lt ρ b
  unfold recordPairSt
  extract_lets one st' added jp1 added' jpTail na nb jpMark
  have hone : one = Affine.constant 1 := rfl
  have hna : na = a.neg := rfl
  have hnb : nb = b.neg := rfl
  have hst' : st' = st := rfl
  have hjp1 : ∀ (r : Unit) (s : BuildState) (ad : Bool), (jp1 r s ad).run.2 = s := fun _ _ _ => rfl
  clear_value jp1
  have hjpTail : ∀ (r : Unit) (s : BuildState) (ad : Bool), RowSound ρ s →
      RowSound ρ (jpTail r s ad).run.2 := by
    intro r s ad hs
    simp only [jpTail]
    obtain ⟨hsA, -, hgetA, hltA⟩ := internSt_sound hs a
    generalize internSt s a = pA at hsA hgetA hltA ⊢
    obtain ⟨aid, s1⟩ := pA
    dsimp only at hsA hgetA hltA ⊢
    obtain ⟨hsB, hmB, hgetB, hltB⟩ := internSt_sound hsA b
    generalize internSt s1 b = pB at hsB hmB hgetB hltB ⊢
    obtain ⟨bid, s2⟩ := pB
    dsimp only at hsB hmB hgetB hltB ⊢
    have hA2 : s2.affs[aid]! = a := by rw [(hmB.affs aid hltA).2]; exact hgetA
    have hlt2 : aid < s2.affs.size := (hmB.affs aid hltA).1
    have hz1 : ev ρ s2.affs[aid]! = 0 ∨ ev ρ s2.affs[bid]! = 0 := by rw [hA2, hgetB]; exact hab
    have hz2 : ev ρ s2.affs[bid]! = 0 ∨ ev ρ s2.affs[aid]! = 0 := hz1.symm
    split
    · have h3 := hsB.insertPair aid bid hlt2 hltB hz1
      split
      · rw [hjp1]
        exact h3.insertPair bid aid hltB hlt2 hz2
      · rw [hjp1]; exact h3
    · split
      · rw [hjp1]; exact hsB.insertPair bid aid hltB hlt2 hz2
      · rw [hjp1]; exact hsB
  clear_value jpTail
  have hjpMark : ∀ (r : Unit) (s : BuildState) (ad : Bool), RowSound ρ s →
      RowSound ρ (jpMark r s ad).run.2 := by
    intro r s ad hs
    simp only [jpMark]
    clear_value one na nb
    subst hone hna hnb
    by_cases c1 : (b == a.sub (Affine.constant 1)) = true
    · simp only [c1, ↓reduceIte]
      have hb : b = a.sub (Affine.constant 1) := eq_of_beq c1
      have hev : ev ρ b = (ev ρ a + (GOLDILOCKS_P_NAT - 1)) % GOLDILOCKS_P_NAT := by
        rw [hb, ev_sub, ev_one]
      obtain ⟨hx, hy⟩ := arith_sub_one hA hev hab
      refine hjpTail _ _ _ (markTwo_sound hs _ _ hx ?_)
      rw [ev_sub, ev_one]; exact hy
    simp only [c1, Bool.false_eq_true, ↓reduceIte]
    by_cases c2 : (a == b.sub (Affine.constant 1)) = true
    · simp only [c2, ↓reduceIte]
      have ha : a = b.sub (Affine.constant 1) := eq_of_beq c2
      have hev : ev ρ a = (ev ρ b + (GOLDILOCKS_P_NAT - 1)) % GOLDILOCKS_P_NAT := by
        rw [ha, ev_sub, ev_one]
      obtain ⟨hx, hy⟩ := arith_sub_one hB hev hab.symm
      refine hjpTail _ _ _ (markTwo_sound hs _ _ hx ?_)
      rw [ev_sub, ev_one]; exact hy
    simp only [c2, Bool.false_eq_true, ↓reduceIte]
    by_cases c3 : (a.add b == Affine.constant 1) = true
    · simp only [c3, ↓reduceIte]
      have hev : (ev ρ a + ev ρ b) % GOLDILOCKS_P_NAT = 1 := by
        rw [← ev_add, eq_of_beq c3, ev_one]
      obtain ⟨hx, hy⟩ := arith_add_eq_one hA hB hev hab
      exact hjpTail _ _ _ (markTwo_sound hs _ _ hx hy)
    simp only [c3, Bool.false_eq_true, ↓reduceIte]
    by_cases c4 : (b == a.add (Affine.constant 1)) = true
    · simp only [c4, ↓reduceIte]
      have hev : ev ρ b = (ev ρ a + 1) % GOLDILOCKS_P_NAT := by
        rw [eq_of_beq c4, ev_add, ev_one]
      obtain ⟨hx, hy⟩ := arith_add_one hA hev hab
      refine hjpTail _ _ _ (markTwo_sound hs _ _ (by rw [ev_neg]; exact hx) ?_)
      rw [ev_sub, ev_one, ev_neg]; exact hy
    simp only [c4, Bool.false_eq_true, ↓reduceIte]
    by_cases c5 : (a == b.add (Affine.constant 1)) = true
    · simp only [c5, ↓reduceIte]
      have hev : ev ρ a = (ev ρ b + 1) % GOLDILOCKS_P_NAT := by
        rw [eq_of_beq c5, ev_add, ev_one]
      obtain ⟨hx, hy⟩ := arith_add_one hB hev hab.symm
      refine hjpTail _ _ _ (markTwo_sound hs _ _ (by rw [ev_neg]; exact hx) ?_)
      rw [ev_sub, ev_one, ev_neg]; exact hy
    simp only [c5, Bool.false_eq_true, ↓reduceIte]
    by_cases c6 : (a.add b == (Affine.constant 1).neg) = true
    · simp only [c6, ↓reduceIte]
      have hev : (ev ρ a + ev ρ b) % GOLDILOCKS_P_NAT = GOLDILOCKS_P_NAT - 1 := by
        rw [← ev_add, eq_of_beq c6, ev_neg, ev_one, P_eq]
      obtain ⟨hx, hy⟩ := arith_add_eq_neg_one hA hB hev hab
      exact hjpTail _ _ _ (markTwo_sound hs _ _ (by rw [ev_neg]; exact hx) (by rw [ev_neg]; exact hy))
    simp only [c6, Bool.false_eq_true, ↓reduceIte]
    exact hjpTail _ _ _ hs
  clear_value jpMark
  clear_value st'
  subst hst'
  split
  · rename_i hc
    split
    · rename_i v hv
      split
      · apply hjpMark
        apply h.setZero v
        refine singleVar_zero hv (arith_self_zero hA hB ?_ hab)
        rcases Bool.or_eq_true_iff.mp hc with he | he
        · exact Or.inl (by rw [eq_of_beq he])
        · exact Or.inr (by rw [eq_of_beq he, ev_neg])
      · exact hjpMark _ _ _ h
    · exact hjpMark _ _ _ h
  · exact hjpMark _ _ _ h

/-! ## Section 4: `extractZeroVars`, `discoverZeroVarsStep`, `discoverZeroVarsFixpoint` -/

theorem forIn_array_all_good {α σ : Type} (good : α → Prop) (E : σ → Prop) (xs : Array α)
    (init : σ) (f : α → σ → Id (ForInStep σ)) (hinit : ¬ E init)
    (hstep : ∀ x ∈ xs.toList, ∀ s, ¬ E s →
      (∀ s', (f x s).run = .yield s' → good x ∧ ¬ E s') ∧
      (∀ s', (f x s).run = .done s' → E s'))
    (hfin : ¬ E (forIn (m := Id) xs init f).run) : ∀ x ∈ xs.toList, good x := by
  rw [← Array.forIn_toList] at hfin
  exact forIn_list_all_good good E xs.toList init f hinit hstep hfin

/-- Uniform-sign boolean sum vanishing forces every column to vanish. -/
theorem uniform_cols_zero {d : Affine} {c0 : Nat} (hc : d.c = 0)
    (hc0 : c0 = 1 ∨ c0 = GOLDILOCKS_P_MINUS_1) (hsz : d.terms.size < GOLDILOCKS_P_NAT)
    (hgood : ∀ t ∈ d.terms.toList, t.1 % 2 = 0 ∧ t.2 = c0 ∧ IsB (ρ (t.1 / 2) % GOLDILOCKS_P_NAT))
    (hd : ev ρ d = 0) : ∀ t ∈ d.terms.toList, ρ (t.1 / 2) % GOLDILOCKS_P_NAT = 0 := by
  have hsum := ev_uniform_sum ρ d c0 hc (fun t ht => ⟨(hgood t ht).1, (hgood t ht).2.1⟩)
  rw [hd] at hsum
  have hall := uniform_bool_sum_zero
    (xs := d.terms.toList.map (fun t => ρ (t.1 / 2) % GOLDILOCKS_P_NAT))
    (by simpa using hsz) (fun x hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact (hgood t ht).2.2) hc0 hsum.symm
  intro t ht
  exact hall _ (List.mem_map.mpr ⟨t, ht, rfl⟩)

theorem boolMatch_true {st : BuildState} (h : RowSound ρ st) (col : Nat) (o : Option Nat)
    (ho : st.internMap[Affine.mainCur col]? = o) (b : Bool)
    (hb : (∃ id, o = some id ∧ b = st.isBool[id]!) ∨ (o = none ∧ b = false)) (hbt : b = true) :
    IsB (ρ col % GOLDILOCKS_P_NAT) := by
  rcases hb with ⟨id, rfl, rfl⟩ | ⟨_, rfl⟩
  · exact h.boolCol ho hbt
  · cases hbt

theorem extractZeroVars_sound {s : BuildState} (h : RowSound ρ s) (d : Affine) (hd : ev ρ d = 0) :
    RowSound ρ (extractZeroVars d s).2 := by
  unfold extractZeroVars
  extract_lets c0 cols zvars added added'
  split
  · exact h
  · rename_i hg
    have hc : d.c = 0 := by
      apply Classical.byContradiction; intro hne
      exact hg (by simp [hne])
    have hsz : d.terms.size < GOLDILOCKS_P_NAT := by
      apply Classical.byContradiction; intro hge
      exact hg (by simp [Nat.le_of_not_lt hge])
    split
    · rename_i v hv
      split
      · exact h
      · exact h.setZero v (singleVar_zero hv hd)
    · split
      · exact h
      · rename_i hc0g
        have hc0 : c0 = 1 ∨ c0 = GOLDILOCKS_P_MINUS_1 := by
          apply Classical.byContradiction; intro hne
          apply hc0g
          simp only [not_or] at hne
          simp [hne.1, hne.2]
        refine id_run_bind_of (Q := fun r : Bool × BuildState => RowSound ρ r.2)
          (R := fun p : Option (Bool × BuildState) × Array Nat =>
            (p.1 = none ∨ p.1 = some (false, s)) ∧
            (∀ col ∈ p.2.toList, ∃ t ∈ d.terms.toList, col = t.1 / 2) ∧
            (p.1 = none → ∀ t ∈ d.terms.toList,
              t.1 % 2 = 0 ∧ t.2 = c0 ∧ IsB (ρ (t.1 / 2) % GOLDILOCKS_P_NAT))) ?_ ?_
        · refine ⟨?_, ?_, ?_⟩
          · refine forIn_array_inv (fun p : Option (Bool × BuildState) × Array Nat =>
              p.1 = none ∨ p.1 = some (false, s)) _ _ _ (Or.inl rfl) ?_
            intro x _ p _
            obtain ⟨k, coeff⟩ := x
            dsimp only
            repeat' split
            all_goals first | exact Or.inl rfl | exact Or.inr rfl
          · refine forIn_array_inv (fun p : Option (Bool × BuildState) × Array Nat =>
              ∀ col ∈ p.2.toList, ∃ t ∈ d.terms.toList, col = t.1 / 2) _ _ _ ?_ ?_
            · intro col hcol
              simp [cols] at hcol
            · intro x hx p hp
              obtain ⟨k, coeff⟩ := x
              dsimp only
              repeat' split
              all_goals first
                | exact hp
                | (intro col hcol
                   have hcol' : col ∈ (p.2.push (k / 2)).toList := hcol
                   rw [Array.toList_push, List.mem_append, List.mem_singleton] at hcol'
                   rcases hcol' with hcol' | rfl
                   · exact hp col hcol'
                   · exact ⟨(k, coeff), hx, rfl⟩)
          · intro hnone
            refine forIn_array_all_good _ (fun p : Option (Bool × BuildState) × Array Nat =>
              p.1 ≠ none) d.terms _ _ (fun hne => hne rfl) ?_ (fun hne => hne hnone)
            intro x _ p hp
            obtain ⟨k, coeff⟩ := x
            refine ⟨fun s' hs' => ?_, fun s' hs' => ?_⟩
            · revert hs'
              dsimp only
              split
              · intro hs'; cases hs'
              · rename_i hkc
                have hk : k % 2 = 0 ∧ coeff = c0 := by
                  simpa [Bool.or_eq_true, bne_iff_ne, not_or] using hkc
                cases hm : s.internMap[Affine.mainCur (k / 2)]? with
                | none =>
                  intro hs'
                  simp at hs'
                | some id =>
                  intro hs'
                  dsimp only at hs'
                  split at hs'
                  · simp at hs'
                  · rename_i hb
                    cases hs'
                    exact ⟨⟨hk.1, hk.2, h.boolCol hm (by simpa using hb)⟩, fun hne => hne rfl⟩
            · revert hs'
              dsimp only
              split
              · intro hs'; cases hs'; exact Option.some_ne_none _
              · cases hm : s.internMap[Affine.mainCur (k / 2)]? with
                | none =>
                  intro hs'
                  simp at hs'
                  subst hs'
                  exact Option.some_ne_none _
                | some id =>
                  intro hs'
                  dsimp only at hs'
                  split at hs'
                  · cases hs'; exact Option.some_ne_none _
                  · simp at hs'
        · intro r hr
          obtain ⟨hr1, hr2, hr3⟩ := hr
          dsimp only
          rcases hr1 with h1 | h1
          · rw [h1]
            dsimp only
            have hzero := uniform_cols_zero hc hc0 hsz (hr3 h1) hd
            refine id_run_bind_of (Q := fun r : Bool × BuildState => RowSound ρ r.2)
              (R := fun z : Std.HashSet.Raw Nat × Bool => z.1.WF ∧
                ∀ c, z.1.contains c = true → ρ c % GOLDILOCKS_P_NAT = 0) ?_ ?_
            · refine forIn_array_inv (fun z : Std.HashSet.Raw Nat × Bool => z.1.WF ∧
                ∀ c, z.1.contains c = true → ρ c % GOLDILOCKS_P_NAT = 0) _ _ _
                ⟨h.zwf, h.zeros⟩ ?_
              intro col hcol z hz
              split
              · refine ⟨hz.1.insert, fun c hc' => ?_⟩
                rcases (set_contains_insert hz.1 col c).mp hc' with hcc | hc'
                · obtain ⟨t, ht, ht'⟩ := hr2 col hcol
                  rw [← hcc, ht']
                  exact hzero t ht
                · exact hz.2 c hc'
              · exact hz
            · intro z hz
              exact h.withZero z.1 hz.1 hz.2
          · rw [h1]
            exact h

theorem eqUpToSign_zero {a b : Affine} (h : a.eqUpToSign b = true)
    (hz : ev ρ a = 0 ∨ ev ρ b = 0) : ev ρ a = 0 := by
  have hA := ev_lt ρ a
  have hB := ev_lt ρ b
  unfold Affine.eqUpToSign at h
  rcases Bool.or_eq_true_iff.mp h with he | he
  · rw [eq_of_beq he] at hz ⊢
    rcases hz with h | h <;> exact h
  · have hn : ev ρ a = (GOLDILOCKS_P_NAT - ev ρ b) % GOLDILOCKS_P_NAT := by
      rw [eq_of_beq he, ev_neg]
    rw [P_eq] at *
    omega

theorem discoverZeroVarsStep_sound {st0 : BuildState} (h : RowSound ρ st0) (bpl : Nat)
    (lz : Array Affine) (hlz : ∀ l ∈ lz.toList, ev ρ l = 0) :
    RowSound ρ (discoverZeroVarsStep bpl lz st0).2 := by
  unfold discoverZeroVarsStep
  extract_lets st zc zc'
  refine id_run_bind_of (Q := fun r : Bool × BuildState => RowSound ρ r.2)
    (R := fun p : BuildState × Bool => RowSound ρ p.1) ?_ ?_
  · refine forIn_range_inv (fun p : BuildState × Bool => RowSound ρ p.1) _ _ _ h ?_
    intro idx _ p hp
    obtain ⟨pst, zc1⟩ := p
    dsimp only at hp ⊢
    have hpair := hp.pairAt idx
    generalize pst.prodPairs[idx]! = pr at hpair ⊢
    obtain ⟨pi, qi⟩ := pr
    dsimp only at hpair ⊢
    split
    · exact hp
    · split
      · rename_i hEq
        have hda := ev_dropZeroVarsOpt ρ pst.affs[pi]! pst.zeroVars hp.zeros
        have hdb := ev_dropZeroVarsOpt ρ pst.affs[qi]! pst.zeroVars hp.zeros
        generalize (dropZeroVarsOpt pst.affs[pi]! pst.zeroVars).getD pst.affs[pi]! = da at hda hEq ⊢
        generalize (dropZeroVarsOpt pst.affs[qi]! pst.zeroVars).getD pst.affs[qi]! = db at hdb hEq ⊢
        have hz : ev ρ da = 0 := eqUpToSign_zero hEq (by rw [hda, hdb]; exact hpair.2.2)
        have hs := extractZeroVars_sound hp da hz
        generalize extractZeroVars da pst = e at hs ⊢
        obtain ⟨added, st'⟩ := e
        dsimp only at hs ⊢
        split
        · exact hs
        · exact hp
      · exact hp
  · intro r1 h1
    dsimp only
    refine id_run_bind_of (Q := fun r : Bool × BuildState => RowSound ρ r.2)
      (R := fun p : BuildState × Bool => RowSound ρ p.1) ?_ ?_
    · refine forIn_array_inv (fun p : BuildState × Bool => RowSound ρ p.1) _ _ _ h1 ?_
      intro l hl p hp
      obtain ⟨pst, zc1⟩ := p
      dsimp only at hp ⊢
      have hs := extractZeroVars_sound hp ((dropZeroVarsOpt l pst.zeroVars).getD l)
        (by rw [ev_dropZeroVarsOpt ρ l _ hp.zeros]; exact hlz l hl)
      generalize extractZeroVars ((dropZeroVarsOpt l pst.zeroVars).getD l) pst = e at hs ⊢
      obtain ⟨added, st'⟩ := e
      dsimp only at hs ⊢
      split
      · exact hs
      · exact hp
    · intro r2 h2
      exact h2

theorem discoverZeroVarsFixpoint_sound (bpl : Nat) (lz : Array Affine)
    (hlz : ∀ l ∈ lz.toList, ev ρ l = 0) :
    ∀ (fuel : Nat) (st : BuildState) (anyAdded : Bool), RowSound ρ st →
      RowSound ρ (discoverZeroVarsFixpoint bpl lz fuel st anyAdded).2
  | 0, _, _, h => h
  | fuel + 1, st, anyAdded, h => by
    unfold discoverZeroVarsFixpoint
    have hstep := discoverZeroVarsStep_sound h bpl lz hlz
    generalize discoverZeroVarsStep bpl lz st = res at hstep ⊢
    rcases res with ⟨zChanged, st'⟩
    dsimp only at hstep ⊢
    split
    · exact discoverZeroVarsFixpoint_sound bpl lz hlz fuel st' true hstep
    · exact hstep

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.recordPairSt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recordPairSt_sound
/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.extractZeroVars_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extractZeroVars_sound
/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.discoverZeroVarsStep_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms discoverZeroVarsStep_sound
/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.discoverZeroVarsFixpoint_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms discoverZeroVarsFixpoint_sound

end Ix.Cert.ProgramBridge.DynamicMemsegCert
