import IxCCAiur.Compression.Refine.StarkVerifier.BoundsClosure

/-! # Shared list, `pow2`, and `lookup_args_max` refinements (`Refine.StarkVerifier.BoundsLists`)

Generic list lemmas (`Lists::drop`, `Lists::lookup`, `Lists::length`), representation helpers
for `SysNode`/`SysLookup`/`SysCircuit`, `StarkVerifier::field_in_list`, `StarkVerifier::pow2`,
and `StarkVerifier::lookup_args_max`. Factored below `BoundsWidths` so `Refine.SysDes.*` can
import them cleanly without depending on ROM/weight analysis. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Aiur.Library.List (RepList nodeEnumName)

/-! ## Generic lists -/

theorem cons_ne_nil' {en : String} {a b : SourceValue F} {vs : List (SourceValue F)} :
    (Value.construct en "Cons" [a, b] : SourceValue F) ≠ .construct en "Nil" vs := by
  intro e; simp at e

theorem cons_inj' {en : String} {a b c d : SourceValue F}
    (e : (Value.construct en "Cons" [a, b] : SourceValue F) = .construct en "Cons" [c, d]) :
    a = c ∧ b = d := by
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at e
  exact e

section Generic

variable {α : Type} {R : Heap F → α → SourceValue F → Prop} (t : Generic.Ty)

theorem listDrop_obs : ∀ (n : Nat) {xs : List α} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, Canon n → RepList (nodeEnumName t) R h xs v →
    ObsFn W (Instance.mk "Lists::drop" [t]).symbol [v, natV n] h r h' cs →
    h' = h ∧ n ≤ xs.length ∧ RepList (nodeEnumName t) R h (xs.drop n) r
  | 0, xs, v, r, h, h', cs, _, hs, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«Lists::drop».obs ob with
      ⟨-, rfl, rfl, -⟩ | ⟨_, _, _, _, _, _, hne, -⟩
    · exact ⟨rfl, Nat.zero_le _, hs⟩
    · exact (hne (by simp)).elim
  | n + 1, xs, v, r, h, h', cs, hn, hs, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«Lists::drop».obs ob with
      ⟨hz, -⟩ | ⟨m, p', _, v1, w, x_rest, -, hsub, e1, ld, rfl, rfl, -⟩
    · exfalso
      have := natCast_inj (b := 0) hn (canon_of_lt (by omega)) (by simpa using Value.field.inj hz)
      omega
    · have hv1 : v1 = natV n := by
        simp only [natV] at hsub
        rw [sub_field] at hsub
        cases hsub
        simp [natV]
      subst hv1
      obtain ⟨rfl, hle, hd⟩ := listDrop_obs n (by unfold Canon at hn ⊢; omega) hs e1
      rcases repList_load hd ld with ⟨-, he⟩ | ⟨y, ys, hv, tp, hxs, he, -, hr⟩
      · exact absurd he cons_ne_nil'
      obtain ⟨rfl, rfl⟩ := cons_inj' he
      have hlen : n < xs.length := by
        have := congrArg List.length hxs
        simp at this
        omega
      refine ⟨rfl, hlen, ?_⟩
      rw [← List.drop_drop, hxs]
      simpa using hr

theorem listLookup_obs {i : Nat} {xs : List α} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hi : Canon i) (hs : RepList (nodeEnumName t) R h xs v)
    (ob : ObsFn W (Instance.mk "Lists::lookup" [t]).symbol [v, natV i] h r h' cs) :
    h' = h ∧ ∃ hlt : i < xs.length, R h xs[i] r := by
  obtain ⟨m, p', _, x_v, w, e1, ld, rfl, rfl, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«Lists::lookup».obs ob
  obtain ⟨rfl, -, hd⟩ := listDrop_obs t i hi hs e1
  rcases repList_load hd ld with ⟨-, he⟩ | ⟨y, ys, hv, tp, hxs, he, hy, -⟩
  · exact absurd he cons_ne_nil'
  obtain ⟨rfl, rfl⟩ := cons_inj' he
  have hlt : i < xs.length := by
    have := congrArg List.length hxs
    simp at this
    omega
  refine ⟨rfl, hlt, ?_⟩
  have : xs[i] = y := by
    have h2 := congrArg List.head? hxs
    simp only [List.head?_drop, List.head?_cons] at h2
    rw [List.getElem?_eq_getElem hlt] at h2
    exact Option.some.inj h2
  rw [this]
  exact hy

theorem listLength_obs : ∀ {xs : List α} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepList (nodeEnumName t) R h xs v →
    ObsFn W (Instance.mk "Lists::length" [t]).symbol [v] h r h' cs →
    h' = h ∧ r = .field (xs.length : F)
  | xs, v, r, h, h', cs, hs, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«Lists::length».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨w, x_rest, x_n, m, _, ld, e1, rfl, hadd, -⟩
    · rcases repList_load hs ld with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _, _⟩
      · exact ⟨rfl, by simp⟩
      · simp at he
    · rcases repList_load hs ld with ⟨-, he⟩ | ⟨y, ys, hv, tp, rfl, he, -, hr⟩
      · simp at he
      obtain ⟨rfl, rfl⟩ := cons_inj' he
      obtain ⟨rfl, rfl⟩ := listLength_obs hr e1
      rw [IxVM.Refinement.Ingress.binop_add hadd]
      exact ⟨rfl, by simp⟩

end Generic

theorem ctor_ne {e1 e2 c1 c2 : String} {a b : List (SourceValue F)} (hc : c1 ≠ c2) :
    (Value.construct e1 c1 a : SourceValue F) ≠ .construct e2 c2 b := by
  intro e
  simp only [Value.construct.injEq] at e
  exact hc e.2.1

/-! ## Circuit nodes, lookups, and lists -/

theorem lookupNode_name : «Lists::lookup<SystemDeserialize::SysNode>» =
    (Instance.mk "Lists::lookup" [.named "SystemDeserialize::SysNode" []]).symbol := by
  decide +kernel

theorem sysNodeNodeEnum_eq' :
    sysNodeNodeEnum = nodeEnumName (.named "SystemDeserialize::SysNode" []) := rfl

theorem sysNodeLookup_get : ∀ (ns : SysNodeList) (i : Nat) (hi : i < (sysNodesL ns).length),
    sysNodeLookup ns i = (sysNodesL ns)[i]
  | .nil, _, hi => by simp [sysNodesL] at hi
  | .cons x rest, 0, _ => by simp [sysNodeLookup, sysNodesL]
  | .cons x rest, i + 1, hi => by
    simp only [sysNodeLookup, sysNodesL, List.getElem_cons_succ]
    exact sysNodeLookup_get rest i (by simpa [sysNodesL] using hi)

theorem tuple2 {a b c d : SourceValue F}
    (e : (Value.tuple [a, b] : SourceValue F) = .tuple [c, d]) : a = c ∧ b = d := by
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e
  exact e

theorem natL_not_cons {h : Heap F} {l : NatList} {v w : SourceValue F} (hl : RepNatList h l v)
    (ld : loadValue h v = .ok w)
    (hne : ∀ vs : List (SourceValue F), vs.length = 2 →
      w ≠ .construct «Lists::Node<Field>» "Cons" vs) : l = .nil := by
  unfold RepNatList at hl
  rw [Refine.StarkVerifier.fieldNodeEnum_eq] at hl
  rcases repList_load hl ld with ⟨he, -⟩ | ⟨_, _, hv, tp, -, rfl, -, -⟩
  · cases l with
    | nil => rfl
    | cons _ _ => simp [NatList.toL] at he
  · exact absurd rfl (hne [hv, tp] rfl)

theorem natL_ne_nil {h : Heap F} {l : NatList} {v w : SourceValue F} (hl : RepNatList h l v)
    (ld : loadValue h v = .ok w)
    (hne : ∀ vs : List (SourceValue F), vs.length = 0 →
      w ≠ .construct «Lists::Node<Field>» "Nil" vs) : ∃ x l', l = .cons x l' := by
  unfold RepNatList at hl
  rw [Refine.StarkVerifier.fieldNodeEnum_eq] at hl
  rcases repList_load hl ld with ⟨-, rfl⟩ | ⟨x, xs, hv, tp, he, -, -, -⟩
  · exact absurd rfl (hne [] rfl)
  · cases l with
    | nil => simp [NatList.toL] at he
    | cons x' l' => exact ⟨x', l', rfl⟩

theorem lookupNodeEnum_eq : lookupNodeEnum = «Lists::Node<SystemDeserialize::SysLookup>» := by
  decide +kernel

theorem isZero_sub_canon {a b : Nat} (ha : Canon a) (hb : Canon b) :
    ((a : F) - (b : F) = 0) ↔ a = b := by
  rw [sub_eq_zero]
  exact ⟨fun e => natCast_inj ha hb e, fun e => by rw [e]⟩

theorem natInList_le_one (xs : NatList) (t : Nat) : natInList xs t ≤ 1 := by
  induction xs with
  | nil => simp [natInList]
  | cons x rest ih =>
    simp only [natInList]
    split <;> omega

theorem lkL_nil {h : Heap F} {l : SysLookupList} {v : SourceValue F} (hl : RepSysLookups h l v)
    (ld : loadValue h v =
      .ok (.construct «Lists::Node<SystemDeserialize::SysLookup>» "Nil" [])) : l = .nil := by
  unfold RepSysLookups at hl
  rw [lookupNodeEnum_eq] at hl
  have e := repList_nil hl ld
  cases l with
  | nil => rfl
  | cons _ _ => simp [lookupsL] at e

theorem lkL_cons {h : Heap F} {l : SysLookupList} {v x y : SourceValue F}
    (hl : RepSysLookups h l v)
    (ld : loadValue h v =
      .ok (.construct «Lists::Node<SystemDeserialize::SysLookup>» "Cons" [x, y])) :
    ∃ lk l', l = .cons lk l' ∧ RepSysLookup h lk x ∧ RepSysLookups h l' y := by
  unfold RepSysLookups at hl
  rw [lookupNodeEnum_eq] at hl
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [lookupsL] at he
  | cons lk l' =>
    simp only [lookupsL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨lk, l', rfl, hx, ?_⟩
    unfold RepSysLookups
    rw [lookupNodeEnum_eq]
    exact ht

/-- **`StarkVerifier::field_in_list(xs, target)`** is `natInList`. -/
theorem field_in_list_refines (xs : NatList) : ∀ {t : Nat} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, Canon t → RepNatList h xs v →
    ObsFn W "StarkVerifier::field_in_list" [v, natV t] h r h' cs →
    h' = h ∧ r = natV (natInList xs t) := by
  induction xs with
  | nil =>
    intro t v r h h' cs ht hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::field_in_list».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨x, rest, m, cs1, d, ld, hsub, iz, hr, hh, -⟩ |
      ⟨x, rest, w, m, cs1, d, cs2, ld, hsub, iz, hne, rec, -⟩
    · exact ⟨hh, by simp [hr, natInList, natV]⟩
    · obtain ⟨_, _, he, -⟩ := natL_cons hl ld
      cases he
    · obtain ⟨_, _, he, -⟩ := natL_cons hl ld
      cases he
  | cons x0 rest0 ih =>
    intro t v r h h' cs ht hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::field_in_list».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨x, rest, m, cs1, d, ld, hsub, iz, hr, hh, -⟩ |
      ⟨x, rest, w, m, cs1, d, cs2, ld, hsub, iz, hne, rec, -⟩
    · cases natL_nil hl ld
    · obtain ⟨n, l', he, rfl, hc, -⟩ := natL_cons hl ld
      cases he
      simp only [natV] at hsub
      rw [sub_field] at hsub
      cases hsub
      obtain ⟨hz, rfl⟩ := fields_is_zero iz.erase
      have hx : x0 = t := (isZero_sub_canon hc ht).mp (by
        by_contra hne'
        simp only [hne', ↓reduceIte] at hz
        exact zero_ne_one_F (Value.field.inj hz).symm)
      subst hx hr
      exact ⟨hh, by simp [natInList, natV]⟩
    · obtain ⟨n, l', he, rfl, hc, hl'⟩ := natL_cons hl ld
      cases he
      simp only [natV] at hsub
      rw [sub_field] at hsub
      cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero iz.erase
      have hx : x0 ≠ t := by
        intro e
        apply hne
        rw [(isZero_sub_canon hc ht).mpr e]
        simp
      obtain ⟨hh, rfl⟩ := ih ht hl' rec
      exact ⟨hh, by simp [natInList, hx]⟩

theorem circuitNodeEnum_eq' :
    circuitNodeEnum = «Lists::Node<SystemDeserialize::SysCircuit>» := by decide +kernel

theorem circL_nil {h : Heap F} {l : SysCircuitList} {v : SourceValue F}
    (hl : RepSysCircuits h l v)
    (ld : loadValue h v =
      .ok (.construct «Lists::Node<SystemDeserialize::SysCircuit>» "Nil" [])) : l = .nil := by
  unfold RepSysCircuits at hl
  rw [circuitNodeEnum_eq'] at hl
  have e := repList_nil hl ld
  cases l with
  | nil => rfl
  | cons _ _ => simp [circuitsL] at e

theorem circL_cons {h : Heap F} {l : SysCircuitList} {v x y : SourceValue F}
    (hl : RepSysCircuits h l v)
    (ld : loadValue h v =
      .ok (.construct «Lists::Node<SystemDeserialize::SysCircuit>» "Cons" [x, y])) :
    ∃ c l', l = .cons c l' ∧ RepSysCircuit h c x ∧ RepSysCircuits h l' y := by
  unfold RepSysCircuits at hl
  rw [circuitNodeEnum_eq'] at hl
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [circuitsL] at he
  | cons c l' =>
    simp only [circuitsL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨c, l', rfl, hx, ?_⟩
    unfold RepSysCircuits
    rw [circuitNodeEnum_eq']
    exact ht

theorem circuit_mk {c : SysCircuit} {h : Heap F} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : SourceValue F}
    (hc : RepSysCircuit h c (.construct "SystemDeserialize::SysCircuit" "Mk"
      [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9])) :
    RepSysNodes h c.nodes a0 ∧ RepSysLookups h c.lookups a4 ∧ a6 = natV c.mainWidth ∧
      a8 = natV c.prepHeight ∧ Canon c.mainWidth ∧ Canon c.prepHeight := by
  obtain ⟨nv, zv, lv, hv, _, _, _, cm, _, cph, _, hn, -, hl⟩ := hc
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
  obtain ⟨rfl, -, -, -, rfl, -, rfl, -, rfl, -⟩ := hv
  exact ⟨hn, hl, rfl, rfl, cm, cph⟩

theorem natL_store_nil (h : Heap F) :
    RepNatList (h ++ [.construct «Lists::Node<Field>» "Nil" []]) .nil
      (.ptr (.enum «Lists::Node<Field>») h.length) := by
  unfold RepNatList
  rw [Refine.StarkVerifier.fieldNodeEnum_eq]
  exact .nil (by simp)

theorem natL_store_cons {h : Heap F} {n : Nat} {l : NatList} {p : SourceValue F} (hc : Canon n)
    (hl : RepNatList h l p) :
    RepNatList (h ++ [.construct «Lists::Node<Field>» "Cons" [natV n, p]]) (.cons n l)
      (.ptr (.enum «Lists::Node<Field>») h.length) := by
  have hl' := repNatList_mono (Heap.Extends.snoc h (.construct «Lists::Node<Field>» "Cons" [natV n, p])) hl
  unfold RepNatList at hl' ⊢
  rw [Refine.StarkVerifier.fieldNodeEnum_eq] at hl' ⊢
  exact .cons (by simp) ⟨rfl, hc⟩ hl'

theorem headerLength_name : «Lists::length<ProofDeserialize::ShardHeader>» =
    (Instance.mk "Lists::length" [.named "ProofDeserialize::ShardHeader" []]).symbol := by
  decide +kernel

theorem fieldLength_name : «Lists::length<Field>» =
    (Instance.mk "Lists::length" [.field]).symbol := by
  decide +kernel

theorem natListLen_toL : ∀ l : NatList, natListLen l = l.toL.length
  | .nil => rfl
  | .cons _ rest => by simp [natListLen, NatList.toL, natListLen_toL rest]; omega

/-! ## `pow2` -/

theorem pow2NatExact_eq : ∀ n : Nat, pow2NatExact n = 2 ^ n
  | 0 => rfl
  | n + 1 => by rw [pow2NatExact, pow2NatExact_eq n, Nat.pow_succ]; ring

/-- **`StarkVerifier::pow2(l)`** is `2^l`. -/
theorem pow2_refines_b : ∀ (l : Nat) {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon l → ObsFn W "StarkVerifier::pow2" [natV l] h r h' cs →
    h' = h ∧ r = natV (pow2NatExact l)
  | 0, r, h, h', cs, _, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::pow2».obs ob with
      ⟨hx, hr, hh, -⟩ | ⟨y, cs1, v, hne, hsub, rec, hmul, -⟩
    · exact ⟨hh, by simp [hr, pow2NatExact, natV]⟩
    · exact absurd (by simp [natV]) hne
  | l + 1, r, h, h', cs, hc, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::pow2».obs ob with
      ⟨hx, hr, hh, -⟩ | ⟨y, cs1, v, hne, hsub, rec, hmul, -⟩
    · exfalso
      have := natCast_inj (b := 0) hc (canon_of_lt (by omega)) (by simpa using Value.field.inj hx)
      omega
    · simp only [natV] at hsub
      rw [sub_field] at hsub
      cases hsub
      rw [show (Value.field (((l + 1 : Nat) : F) - 1) : SourceValue F) = natV l by simp [natV]]
        at rec
      obtain ⟨rfl, rfl⟩ := pow2_refines_b l (canon_of_lt (by unfold Canon at hc; rw [p_eq] at hc; omega)) rec
      simp only [natV] at hmul
      rw [mul_field] at hmul
      cases hmul
      refine ⟨rfl, ?_⟩
      simp [natV, pow2NatExact]

/-! ## `lookup_args_max` -/

/-- **`StarkVerifier::lookup_args_max(lookups, acc)`** is `lookupArgsMax lookups acc`. -/
theorem lookup_args_max_refines (lks : SysLookupList) : ∀ {acc : Nat} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, acc < 2 ^ 32 → RepSysLookups h lks v →
    (∀ lk ∈ lookupsL lks, lk.args.toL.length < 2 ^ 16) →
    ObsFn W "StarkVerifier::lookup_args_max" [v, natV acc] h r h' cs →
    h' = h ∧ r = natV (lookupArgsMax lks acc) ∧ lookupArgsMax lks acc < 2 ^ 32 := by
  induction lks with
  | nil =>
    intro acc v r h h' cs hacc hl _ ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookup_args_max».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ld, -⟩
    · subst hr
      exact ⟨hh, by simp [lookupArgsMax], by simpa [lookupArgsMax] using hacc⟩
    · obtain ⟨_, _, he, -⟩ := lkL_cons hl ld
      cases he
  | cons lk0 rest0 ih =>
    intro acc v r h h' cs hacc hl hargs ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookup_args_max».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ld, len, fm, rec⟩
    · cases lkL_nil hl ld
    · obtain ⟨lk, rest, he, ⟨av, hlv, -, ha⟩, hrest⟩ := lkL_cons hl ld
      cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlv
      obtain ⟨-, rfl⟩ := hlv
      rw [fieldLength_name] at len
      obtain ⟨rfl, rfl⟩ := listLength_obs _ ha len
      have hn := hargs lk0 (by simp [lookupsL])
      rw [show (Value.field ((lk0.args.toL.length : Nat) : F) : SourceValue F) =
        natV lk0.args.toL.length from rfl] at fm
      obtain ⟨rfl, -, -, rfl⟩ := field_max_refines (canon_of_lt (by omega))
        (canon_of_lt (by omega)) fm.erase
      have hm : max2Nat acc lk0.args.toL.length < 2 ^ 32 := by
        unfold max2Nat; split_ifs <;> omega
      have hargs' : ∀ lk ∈ lookupsL rest0, lk.args.toL.length < 2 ^ 16 :=
        fun lk hm' => hargs lk (by simp [lookupsL, hm'])
      obtain ⟨hh, rfl, hlt⟩ := ih hm hrest hargs' rec
      refine ⟨hh, ?_, ?_⟩
      · simp [lookupArgsMax, budgetNatListLenAux_eq, natListLen_toL, max2Nat]
      · simpa [lookupArgsMax, budgetNatListLenAux_eq, natListLen_toL, max2Nat] using hlt

end Refine.StarkVerifier
