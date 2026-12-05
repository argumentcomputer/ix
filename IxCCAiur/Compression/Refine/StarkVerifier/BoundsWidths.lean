import IxCCAiur.Compression.Refine.StarkVerifier.BoundsClosure

/-! # ROM widths of the key and the closure widths (`Refine.StarkVerifier.BoundsWidths`)

A circuit of the key that holds a memory segment (`<ROM:w>`) has a lookup with three arguments
whose first two are constant nodes, the segment tag `16` and the width `w`
(`lookup_memseg_width`, the first such lookup by `circuit_memseg_width`); `system_rom_widths`
collects the distinct widths of the key, and `assert_closure_widths_ok` checks that every
closure pull names one of them and that there are at most `#shards · #widths` pulls. Each is
stated against the mirror (`lookupMemsegWidth`, `circuitMemsegWidth`, `systemRomWidths`,
`natInList`, `assertClosureWidthsLoop`, `closureWidthsOk`).

`Lists::drop`, `Lists::lookup` and `Lists::length` are proved here at every element type. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Aiur.Library.List (RepList nodeEnumName)
open Refine.ProofDes (headersL messagesL)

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

/-! ## Circuit nodes -/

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

/-- Whether a node is a constant, and its value. -/
def nodeConst : SysNode → NatPair
  | .const c => { fst := 1, snd := c }
  | _ => { fst := 0, snd := 0 }

/-- **`StarkVerifier::node_const_opt(nodes, id)`** on a node inside the list: whether it is a
constant, and its value. -/
theorem node_const_opt_refines {ns : SysNodeList} {i : Nat} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hs : RepSysNodes h ns v) (hi : Canon i)
    (ob : ObsFn W "StarkVerifier::node_const_opt" [v, natV i] h r h' cs) :
    h' = h ∧ i < (sysNodesL ns).length ∧
      r = .tuple [natV (nodeConst (sysNodeLookup ns i)).fst,
        natV (nodeConst (sysNodeLookup ns i)).snd] ∧ Canon (nodeConst (sysNodeLookup ns i)).snd := by
  have hs' : RepList (nodeEnumName (.named "SystemDeserialize::SysNode" [])) RepSysNode h
      (sysNodesL ns) v := hs
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_const_opt».obs ob with
    ⟨m, cs1, c, e1, hr, hh, -⟩ | ⟨w, m, cs1, e1, hne, hr, hh, -⟩
  · rw [lookupNode_name] at e1
    obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hs' e1
    refine ⟨hh, hlt, ?_⟩
    rw [sysNodeLookup_get ns i hlt]
    revert hn
    cases (sysNodesL ns)[i] with
    | const n =>
      rintro ⟨hv, hc⟩
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      subst hv hr
      exact ⟨by simp [nodeConst, natV], hc⟩
    | _ =>
      intro hn
      exfalso
      first
      | (obtain ⟨hv, -⟩ := hn; exact ctor_ne (by decide) hv)
      | exact ctor_ne (by decide) hn
  · rw [lookupNode_name] at e1
    obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hs' e1
    refine ⟨hh, hlt, ?_⟩
    rw [sysNodeLookup_get ns i hlt]
    subst hr
    revert hn
    cases (sysNodesL ns)[i] with
    | const n =>
      rintro ⟨hv, -⟩
      exact (hne _ rfl (by simpa [sysNodeE] using hv)).elim
    | _ => intros; exact ⟨by simp [nodeConst, natV], canon_of_lt (n := 0) (by omega)⟩

/-! ## Memory-segment widths -/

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

theorem lookupMemsegWidth_three (ns : SysNodeList) (lk : SysLookup) (a0 a1 a2 : Nat)
    (h : lk.args = .cons a0 (.cons a1 (.cons a2 .nil))) :
    lookupMemsegWidth ns lk =
      { fst := (nodeConst (sysNodeLookup ns a0)).fst * (nodeConst (sysNodeLookup ns a1)).fst *
          (if (nodeConst (sysNodeLookup ns a0)).snd = 16 then 1 else 0)
        snd := (nodeConst (sysNodeLookup ns a0)).fst * (nodeConst (sysNodeLookup ns a1)).fst *
          (if (nodeConst (sysNodeLookup ns a0)).snd = 16 then 1 else 0) *
          (nodeConst (sysNodeLookup ns a1)).snd } := by
  unfold lookupMemsegWidth
  rw [h]
  simp only
  generalize sysNodeLookup ns a0 = N0
  generalize sysNodeLookup ns a1 = N1
  cases N0 <;> cases N1 <;> (try split) <;> simp_all [nodeConst]

theorem lookupMemsegWidth_other (ns : SysNodeList) (lk : SysLookup)
    (h : ∀ a0 a1 a2, lk.args ≠ .cons a0 (.cons a1 (.cons a2 .nil))) :
    lookupMemsegWidth ns lk = { fst := 0, snd := 0 } := by
  unfold lookupMemsegWidth
  split
  · next a0 a1 a2 he => exact absurd he (h a0 a1 a2)
  · rfl

theorem lookupNodeEnum_eq : lookupNodeEnum = «Lists::Node<SystemDeserialize::SysLookup>» := by
  decide +kernel

theorem isZero_sub_canon {a b : Nat} (ha : Canon a) (hb : Canon b) :
    ((a : F) - (b : F) = 0) ↔ a = b := by
  rw [sub_eq_zero]
  exact ⟨fun e => natCast_inj ha hb e, fun e => by rw [e]⟩

theorem nodeConst_fst_le (n : SysNode) : (nodeConst n).fst ≤ 1 := by
  cases n <;> simp [nodeConst]

/-- **`StarkVerifier::lookup_memseg_width(nodes, lk)`** is `lookupMemsegWidth`. -/
theorem lookup_memseg_width_refines {ns : SysNodeList} {lk : SysLookup} {nv lv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hn : RepSysNodes h ns nv) (hl : RepSysLookup h lk lv)
    (ob : ObsFn W "StarkVerifier::lookup_memseg_width" [nv, lv] h r h' cs) :
    h' = h ∧ r = .tuple [natV (lookupMemsegWidth ns lk).fst, natV (lookupMemsegWidth ns lk).snd] ∧
      Canon (lookupMemsegWidth ns lk).snd := by
  obtain ⟨av, rfl, -, ha⟩ := hl
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lookup_memseg_width».obs ob with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlk, ld1, ld2, ld3, ld4,
      n0, n1, mul1, sub1, iz, mul2, hr, mul3, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, hlk, ld1, ld2, ld3, ld4, hne, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, hlk, ld1, ld2, ld3, hne, hr, hh, -⟩ |
    ⟨_, _, _, _, _, hlk, ld1, ld2, hne, hr, hh, -⟩ |
    ⟨_, _, _, hlk, ld1, hne, hr, hh, -⟩
  · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlk
    obtain ⟨-, rfl⟩ := hlk
    obtain ⟨a0, l1, he1, rfl, c0, hl1⟩ := natL_cons ha ld1
    obtain ⟨a1, l2, rfl, rfl, c1, hl2⟩ := natL_cons hl1 ld2
    obtain ⟨a2, l3, rfl, rfl, -, hl3⟩ := natL_cons hl2 ld3
    obtain rfl := natL_nil hl3 ld4
    obtain ⟨rfl, -, e0, k0⟩ := node_const_opt_refines hn c0 n0
    obtain ⟨rfl, -, e1, k1⟩ := node_const_opt_refines hn c1 n1
    obtain ⟨rfl, rfl⟩ := tuple2 e0
    obtain ⟨rfl, rfl⟩ := tuple2 e1
    simp only [natV] at mul1 sub1
    rw [mul_field] at mul1; cases mul1
    rw [sub_field] at sub1; cases sub1
    obtain ⟨rfl, rfl⟩ := fields_is_zero iz.erase
    rw [mul_field] at mul2; cases mul2
    simp only [natV] at mul3
    rw [mul_field] at mul3; cases mul3
    subst hr
    refine ⟨hh, ?_, ?_⟩
    · rw [lookupMemsegWidth_three ns lk a0 a1 a2 he1]
      have hz := isZero_sub_canon k0 (canon_of_lt (n := 16) (by omega))
      by_cases h16 : (nodeConst (sysNodeLookup ns a0)).snd = 16
      · have : ((nodeConst (sysNodeLookup ns a0)).snd : F) - 16 = 0 := by
          rw [h16]; simp
        simp [this, h16, natV]
      · have : ¬ (((nodeConst (sysNodeLookup ns a0)).snd : F) - 16 = 0) := by
          intro e; apply h16; exact hz.mp (by simpa using e)
        simp [this, h16, natV]
    · rw [lookupMemsegWidth_three ns lk a0 a1 a2 he1]
      have f0 := nodeConst_fst_le (sysNodeLookup ns a0)
      have f1 := nodeConst_fst_le (sysNodeLookup ns a1)
      simp only
      split_ifs
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp f0 with e | e <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp f1 with e' | e' <;>
          simp [e, e'] <;> first | exact k1 | exact canon_of_lt (by omega)
      · simpa using canon_of_lt (n := 0) (by omega)
  · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlk
    obtain ⟨-, rfl⟩ := hlk
    obtain ⟨a0, l1, he1, rfl, -, hl1⟩ := natL_cons ha ld1
    obtain ⟨a1, l2, rfl, rfl, -, hl2⟩ := natL_cons hl1 ld2
    obtain ⟨a2, l3, rfl, rfl, -, hl3⟩ := natL_cons hl2 ld3
    obtain ⟨x, l4, rfl⟩ := natL_ne_nil hl3 ld4 hne
    rw [lookupMemsegWidth_other ns lk (by intro b0 b1 b2 e; rw [he1] at e; simp at e)]
    subst hr
    exact ⟨hh, by simp [natV], canon_of_lt (n := 0) (by omega)⟩
  · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlk
    obtain ⟨-, rfl⟩ := hlk
    obtain ⟨a0, l1, he1, rfl, -, hl1⟩ := natL_cons ha ld1
    obtain ⟨a1, l2, rfl, rfl, -, hl2⟩ := natL_cons hl1 ld2
    obtain rfl := natL_not_cons hl2 ld3 hne
    rw [lookupMemsegWidth_other ns lk (by intro b0 b1 b2 e; rw [he1] at e; simp at e)]
    subst hr
    exact ⟨hh, by simp [natV], canon_of_lt (n := 0) (by omega)⟩
  · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlk
    obtain ⟨-, rfl⟩ := hlk
    obtain ⟨a0, l1, he1, rfl, -, hl1⟩ := natL_cons ha ld1
    obtain rfl := natL_not_cons hl1 ld2 hne
    rw [lookupMemsegWidth_other ns lk (by intro b0 b1 b2 e; rw [he1] at e; simp at e)]
    subst hr
    exact ⟨hh, by simp [natV], canon_of_lt (n := 0) (by omega)⟩
  · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlk
    obtain ⟨-, rfl⟩ := hlk
    have he1 := natL_not_cons ha ld1 hne
    rw [lookupMemsegWidth_other ns lk (by intro b0 b1 b2 e; rw [he1] at e; simp at e)]
    subst hr
    exact ⟨hh, by simp [natV], canon_of_lt (n := 0) (by omega)⟩

theorem lookupMemsegWidth_fst_le (ns : SysNodeList) (lk : SysLookup) :
    (lookupMemsegWidth ns lk).fst ≤ 1 := by
  unfold lookupMemsegWidth
  split
  · split <;> simp
  · simp

theorem circuitMemsegWidth_fst_le (ns : SysNodeList) :
    ∀ lks : SysLookupList, (circuitMemsegWidth ns lks).fst ≤ 1
  | .nil => by simp [circuitMemsegWidth]
  | .cons lk rest => by
    simp only [circuitMemsegWidth]
    split
    · exact lookupMemsegWidth_fst_le ns lk
    · exact circuitMemsegWidth_fst_le ns rest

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

/-- **`StarkVerifier::circuit_memseg_width(nodes, lookups)`** is `circuitMemsegWidth`. -/
theorem circuit_memseg_width_refines (ns : SysNodeList) (lks : SysLookupList) :
    ∀ {nv lv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepSysNodes h ns nv → RepSysLookups h lks lv →
    ObsFn W "StarkVerifier::circuit_memseg_width" [nv, lv] h r h' cs →
    h' = h ∧ r = .tuple [natV (circuitMemsegWidth ns lks).fst,
      natV (circuitMemsegWidth ns lks).snd] ∧ Canon (circuitMemsegWidth ns lks).snd := by
  induction lks with
  | nil =>
    intro nv lv r h h' cs hn hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_memseg_width».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨lk, rest, m, cs1, w, ld, e1, hr, hh, -⟩ |
      ⟨lk, rest, m, cs1, found, w, cs2, ld, e1, hne, e2, -⟩
    · subst hr
      exact ⟨hh, by simp [circuitMemsegWidth, natV], canon_of_lt (n := 0) (by omega)⟩
    · obtain ⟨_, _, he, -⟩ := lkL_cons hl ld
      cases he
    · obtain ⟨_, _, he, -⟩ := lkL_cons hl ld
      cases he
  | cons lk0 rest0 ih =>
    intro nv lv r h h' cs hn hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_memseg_width».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨lk, rest, m, cs1, w, ld, e1, hr, hh, -⟩ |
      ⟨lk, rest, m, cs1, found, w, cs2, ld, e1, hne, e2, -⟩
    · cases lkL_nil hl ld
    · obtain ⟨lk1, rest1, he, hlk, hrest⟩ := lkL_cons hl ld
      cases he
      obtain ⟨rfl, e, hc⟩ := lookup_memseg_width_refines hn hlk e1
      obtain ⟨e0, rfl⟩ := tuple2 e
      have h1 : (lookupMemsegWidth ns lk0).fst = 1 :=
        natCast_inj (canon_of_lt (by have := lookupMemsegWidth_fst_le ns lk0; omega))
          (canon_of_lt (by omega)) (by simpa using (Value.field.inj e0).symm)
      subst hr
      refine ⟨hh, ?_, ?_⟩
      · simp [circuitMemsegWidth, h1, natV]
      · simpa [circuitMemsegWidth, h1] using hc
    · obtain ⟨lk1, rest1, he, hlk, hrest⟩ := lkL_cons hl ld
      cases he
      obtain ⟨rfl, e, -⟩ := lookup_memseg_width_refines hn hlk e1
      obtain ⟨rfl, rfl⟩ := tuple2 e
      have h1 : (lookupMemsegWidth ns lk0).fst ≠ 1 := by
        intro e1; apply hne; rw [e1]; simp [natV]
      obtain ⟨hh, hr, hc⟩ := ih hn hrest e2
      refine ⟨hh, ?_, ?_⟩
      · simpa [circuitMemsegWidth, h1] using hr
      · simpa [circuitMemsegWidth, h1] using hc

/-! ## `field_in_list` -/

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

/-! ## `system_rom_widths` -/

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

/-- **`StarkVerifier::system_rom_widths(circuits)`** holds `systemRomWidths circuits`, in an
extension of the heap. -/
theorem system_rom_widths_refines (C : SysCircuitList) : ∀ {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepSysCircuits h C v →
    ObsFn W "StarkVerifier::system_rom_widths" [v] h r h' cs →
    Heap.Extends h h' ∧ RepNatList h' (systemRomWidths C) r := by
  induction C with
  | nil =>
    intro v r h h' cs hc ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::system_rom_widths».obs ob with
      ⟨ld, hr, hh⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · subst hr hh
      exact ⟨Heap.Extends.snoc _ _, by simpa [systemRomWidths] using natL_store_nil h⟩
    all_goals
      obtain ⟨_, _, he, -⟩ := circL_cons hc ld
      cases he
  | cons c0 rest0 ih =>
    intro v r h h' cs hc ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::system_rom_widths».obs ob with
      ⟨ld, hr, hh⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, e1, e2, e3, hr, hh, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, e1, e2, e3, hne, hr, hh, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, e1, e2, hne, hr, hh, -⟩
    · cases circL_nil hc ld
    · obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld
      cases he
      obtain ⟨hn, hl, -, -, -, -⟩ := circuit_mk hcc
      obtain ⟨rfl, e, hcw⟩ := circuit_memseg_width_refines _ _ hn hl e1
      obtain ⟨e0, rfl⟩ := tuple2 e
      have h1 : (circuitMemsegWidth c0.nodes c0.lookups).fst = 1 := by
        have : (circuitMemsegWidth c0.nodes c0.lookups).fst ≤ 1 := circuitMemsegWidth_fst_le _ _
        exact natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega))
          (by simpa using (Value.field.inj e0).symm)
      obtain ⟨ext, htail⟩ := ih hrest e2
      obtain ⟨rfl, e3'⟩ := field_in_list_refines _ hcw htail e3
      have hle1 := natInList_le_one (systemRomWidths rest0)
        (circuitMemsegWidth c0.nodes c0.lookups).snd
      have hin : natInList (systemRomWidths rest0) (circuitMemsegWidth c0.nodes c0.lookups).snd
          = 1 := natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega))
            (by simpa using (Value.field.inj e3').symm)
      subst hr hh
      refine ⟨ext, ?_⟩
      simpa [systemRomWidths, h1, hin] using htail
    · obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld
      cases he
      obtain ⟨hn, hl, -, -, -, -⟩ := circuit_mk hcc
      obtain ⟨rfl, e, hcw⟩ := circuit_memseg_width_refines _ _ hn hl e1
      obtain ⟨e0, rfl⟩ := tuple2 e
      have h1 : (circuitMemsegWidth c0.nodes c0.lookups).fst = 1 := by
        have : (circuitMemsegWidth c0.nodes c0.lookups).fst ≤ 1 := circuitMemsegWidth_fst_le _ _
        exact natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega))
          (by simpa using (Value.field.inj e0).symm)
      obtain ⟨ext, htail⟩ := ih hrest e2
      obtain ⟨rfl, rfl⟩ := field_in_list_refines _ hcw htail e3
      have hin : natInList (systemRomWidths rest0) (circuitMemsegWidth c0.nodes c0.lookups).snd
          ≠ 1 := by
        intro e; apply hne; rw [e]; simp [natV]
      subst hr hh
      refine ⟨ext.trans (Heap.Extends.snoc _ _), ?_⟩
      simpa [systemRomWidths, h1, hin] using natL_store_cons hcw htail
    · obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld
      cases he
      obtain ⟨hn, hl, -, -, -, -⟩ := circuit_mk hcc
      obtain ⟨rfl, e, -⟩ := circuit_memseg_width_refines _ _ hn hl e1
      obtain ⟨rfl, rfl⟩ := tuple2 e
      have h1 : (circuitMemsegWidth c0.nodes c0.lookups).fst ≠ 1 := by
        intro e; apply hne; rw [e]; simp [natV]
      obtain ⟨ext, htail⟩ := ih hrest e2
      subst hr hh
      exact ⟨ext, by simpa [systemRomWidths, h1] using htail⟩

/-! ## `assert_closure_widths_loop`, `assert_closure_widths_ok` -/

theorem glValBytes_lt (x : U64Bytes) : glValBytes x < p := by
  rw [CompressWrapSpec.glValBytes_eq_mod, CompressWrapSpec.glPrime_val]
  exact Nat.mod_lt _ (by decide)

theorem natV_glValBytes (x : U64Bytes) :
    (natV (u64Nat x) : SourceValue F) = natV (glValBytes x) := by
  rw [CompressWrapSpec.glValBytes_eq_mod, CompressWrapSpec.glPrime_val, u64BytesToNat_eq]
  simp only [natV, Value.field.injEq]
  exact (ZMod.natCast_mod _ _).symm

/-- **`StarkVerifier::assert_closure_widths_loop(ms, rom_widths, pairs)`** returns the pair count
`assertClosureWidthsLoop` returns, and the mirror accepts. -/
theorem assert_closure_widths_loop_le (n : Nat) : ∀ (ms : BatchMessageList) {rw : NatList}
    {k : Nat} {mv wv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    (messagesL ms).length ≤ n → RepMessages h ms mv → RepNatList h rw wv →
    k + (messagesL ms).length < p →
    ObsFn W "StarkVerifier::assert_closure_widths_loop" [mv, wv, natV k] h r h' cs →
    h' = h ∧ (assertClosureWidthsLoop ms rw k).fst = 1 ∧
      r = natV (assertClosureWidthsLoop ms rw k).snd ∧
      (assertClosureWidthsLoop ms rw k).snd ≤ k + (messagesL ms).length := by
  induction n with
  | zero =>
    intro ms rw k mv wv r h h' cs hn hm hw hk ob
    cases ms with
    | cons _ _ => simp [messagesL] at hn
    | nil =>
      rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_closure_widths_loop».obs ob with
        ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
      · subst hr
        exact ⟨hh, by simp [assertClosureWidthsLoop], by simp [assertClosureWidthsLoop],
          by simp [assertClosureWidthsLoop]⟩
      · obtain ⟨_, _, he, -⟩ := msgL_cons hm ld
        cases he
  | succ n ih =>
    intro ms rw k mv wv r h h' cs hn hm hw hk ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_closure_widths_loop».obs ob with
      ⟨ld, hr, hh, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, ld2, tl, gv, fil, hfil, hadd,
        rec, -⟩
    · obtain rfl := msgL_nil hm ld
      subst hr
      exact ⟨hh, by simp [assertClosureWidthsLoop], by simp [assertClosureWidthsLoop],
        by simp [assertClosureWidthsLoop]⟩
    · obtain ⟨pull, ms1, rfl, ⟨pav, hpv, hpargs, -⟩, hm1⟩ := msgL_cons hm ld
      obtain ⟨rfl, rfl⟩ := obtain_mk hpv
      obtain ⟨push, ms2, rfl, -, hm2⟩ := msgL_cons hm1 ld2
      obtain ⟨rfl, pc, pw, pa, hpa, -, opw, -, hpt⟩ := three_limbs_refines hpargs tl
      obtain ⟨rfl, rfl, rfl⟩ := tuple3 hpt
      obtain ⟨rfl, rfl⟩ := gl_val_nat opw gv
      rw [natV_glValBytes] at fil
      obtain ⟨rfl, rfl⟩ := field_in_list_refines _ (glValBytes_lt pw) hw fil
      have hin : natInList rw (glValBytes pw) = 1 :=
        natCast_inj (canon_of_lt (by have := natInList_le_one rw (glValBytes pw); omega))
          (canon_of_lt (by omega)) (by simpa using Value.field.inj hfil)
      simp only [natV] at hadd
      rw [add_field] at hadd
      cases hadd
      have hrec : (Value.field ((k : F) + 1) : SourceValue F) = natV (k + 1) := by simp [natV]
      rw [hrec] at rec
      have hlen : (messagesL ms2).length ≤ n := by
        simp [messagesL] at hn
        omega
      have hk' : k + 1 + (messagesL ms2).length < p := by
        simp [messagesL] at hk
        omega
      obtain ⟨hh, h1, hr, hle⟩ := ih ms2 hlen hm2 hw hk' rec
      have hmir : assertClosureWidthsLoop (.cons pull (.cons push ms2)) rw k =
          assertClosureWidthsLoop ms2 rw (k + 1) := by
        rw [assertClosureWidthsLoop]
        simp only [hpa]
        simp [hin]
      rw [hmir]
      refine ⟨hh, h1, hr, ?_⟩
      simp [messagesL]
      omega

theorem headerLength_name : «Lists::length<ProofDeserialize::ShardHeader>» =
    (Instance.mk "Lists::length" [.named "ProofDeserialize::ShardHeader" []]).symbol := by
  decide +kernel

theorem fieldLength_name : «Lists::length<Field>» =
    (Instance.mk "Lists::length" [.field]).symbol := by
  decide +kernel

theorem natListLen_toL : ∀ l : NatList, natListLen l = l.toL.length
  | .nil => rfl
  | .cons _ rest => by simp [natListLen, NatList.toL, natListLen_toL rest]; omega

/-- **`StarkVerifier::assert_closure_widths_ok(circuits, headers, ms)`** returns `1` and the mirror's
check `closureWidthsOk` accepts. -/
theorem assert_closure_widths_ok_refines {C : SysCircuitList} {H : ShardHeaderList}
    {M : BatchMessageList} {cv hv mv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hc : RepSysCircuits h C cv) (hh : RepHeaders h H hv) (hm : RepMessages h M mv)
    (hmw : (messagesL M).length < 2 ^ 56)
    (ob : ObsFn W "StarkVerifier::assert_closure_widths_ok" [cv, hv, mv] h r h' cs) :
    r = .field 1 ∧ closureWidthsOk C H M = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, srw, loop, lenh, lenw, hmul, hadd,
    lt, hlt, hr, -, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_closure_widths_ok».obs ob
  obtain ⟨ext, hrw⟩ := system_rom_widths_refines C hc srw
  rw [show (Value.field 0 : SourceValue F) = natV 0 by simp [natV]] at loop
  obtain ⟨rfl, h1, rfl, hle⟩ := assert_closure_widths_loop_le _ M (le_refl _)
    (repMessages_mono ext hm) hrw (by simp; rw [p_eq]; omega) loop
  rw [headerLength_name] at lenh
  obtain ⟨rfl, rfl⟩ := listLength_obs _ (repHeaders_mono ext hh) lenh
  rw [fieldLength_name] at lenw
  obtain ⟨rfl, rfl⟩ := listLength_obs _ hrw lenw
  rw [mul_field] at hmul
  cases hmul
  rw [add_field] at hadd
  cases hadd
  obtain ⟨-, -, rfl, -⟩ := less_than_fields lt.erase
  refine ⟨hr, ?_⟩
  have hs := flag_one hlt
  have hkc : Canon (assertClosureWidthsLoop M (systemRomWidths C) 0).snd :=
    canon_of_lt (by omega)
  rw [val_natCast hkc] at hs
  have e : ((headersL H).length : F) * (((systemRomWidths C).toL.length : Nat) : F) + 1 =
      (((headersL H).length * (systemRomWidths C).toL.length + 1 : Nat) : F) := by simp
  rw [e, ZMod.val_natCast] at hs
  have hk2 := lt_of_lt_of_le hs (Nat.mod_le _ _)
  unfold closureWidthsOk
  simp only [h1, shardHeaderListLen_eq, natListLen_toL]
  have : ¬ ((assertClosureWidthsLoop M (systemRomWidths C) 0).snd >
      (headersL H).length * (systemRomWidths C).toL.length) := by omega
  simp [this]

/-- **The closure-widths leaf** (`ClosureWidthsLeaf`). -/
theorem closureWidthsLeaf : ClosureWidthsLeaf := by
  intro S H M cv hv mv r h h' cs hc _ hh _ hm hmw ob _
  exact ⟨ob.heap_extends, fun _ =>
    (assert_closure_widths_ok_refines hc hh hm hmw.1 ob).2⟩

end Refine.StarkVerifier
