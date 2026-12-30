module
public import Ix.Aggr.TreeOrder

/-! # Pure Topological Post-Order Certificates for Aggregation Trees (`Ix.Cli.AggrTreeCert`)

Provides a pure, decidable, `partial`-free, Mathlib-free, `IxVM_A`-free topological post-order
certificate (`AggrTreeCert`) for aggregation DAGs and ordered leaf lists:

* `AggrTreeCert` / `topoOrder`: finite node list pairing each node with its declared direct
  dependencies in post-order (dependencies strictly before dependents).
* `checkTopoPostOrder`: pure executable validator checking duplicate-freedom and strict
  earlier-index coverage of every declared dependency.
* `buildTopoCert`: pure fuel-bounded (zero `partial`) constructive builder peeling one ready
  node at a time, proved sound (`buildTopoCert_check`) and membership-preserving
  (`buildTopoCert_mem_iff`).
* `wellFounded_dep_of_topoCert` (and subject-restricted `wellFounded_dep_on_of_topoCert` /
  `wellFounded_checkEnv_of_topoCert`): derives `WellFounded` directly from `Nat.lt_wfRel` via
  node positions in `cert.topoOrder`.
* `wellFounded_of_inorderDischarged_cross`: derives `WellFounded` via `Nat.lt_wfRel` from a
  closed `Aggr.InorderDischarged` leaf list using canonical first-owner indices.
* Soundness bridges (`topoCert_checkEnv_sound`, `topoCert_linked_checkEnv_sound`,
  `topoCert_catalog_sound`) supplying `WellFounded Dep` to callers of
  `Aggr.aggrDerivation19_{checkEnv,linked_checkEnv,catalog}_sound` (and matching the
  `hWf : WellFounded (fun y x => sem.Dep x y)` hypothesis of `Ix.Cert.Aggr.aggregated_root_*`).
* Constructive cycle-rejection controls (`checkTopoPostOrder_rejects_selfLoop`,
  `checkTopoPostOrder_rejects_twoCycle`).

Zero `partial`, zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

set_option autoImplicit false

universe u v

public section
namespace Ix.Cli.AggrTreeCert

open Aggr

/-! ## 1. Certificate Data Structure & Position Lookup -/

/-- A topological post-order certificate: nodes paired with their declared direct dependencies,
listed with dependencies strictly before dependents. -/
structure AggrTreeCert (α : Type u) where
  /-- Post-order list of `(node, directDeps)` entries. -/
  topoOrder : List (α × List α)
  deriving Repr

/-- Node sequence carried by a certificate. -/
@[expose] def AggrTreeCert.nodes {α : Type u} (cert : AggrTreeCert α) : List α :=
  cert.topoOrder.map Prod.fst

/-- Structural index lookup returning the first position of `x` in `xs`, if present. -/
@[expose] def indexOfAux {α : Type u} [BEq α] (x : α) : List α → Nat → Option Nat
  | [], _ => none
  | a :: rest, i => if a == x then some i else indexOfAux x rest (i + 1)

/-- Zero-based first position of `x` in `xs`, if present. -/
@[expose] def indexOf {α : Type u} [BEq α] (x : α) (xs : List α) : Option Nat :=
  indexOfAux x xs 0

/-- Natural-number rank of `x` in `cert.nodes` (`cert.nodes.length` when absent). -/
@[expose] def topoRank {α : Type u} [BEq α] (cert : AggrTreeCert α) (x : α) : Nat :=
  (indexOf x cert.nodes).getD cert.nodes.length

/-! ## 2. Pure Post-Order Validator -/

/-- Auxiliary validator maintaining `seen` (nodes strictly earlier than the current suffix). -/
@[expose] def checkTopoPostOrderAux {α : Type u} [BEq α] (seen : List α) :
    List (α × List α) → Bool
  | [] => true
  | (x, deps) :: rest =>
    !seen.contains x &&
    deps.all (fun d => seen.contains d) &&
    checkTopoPostOrderAux (x :: seen) rest

/-- Pure decidable validator for `AggrTreeCert`: checks that node keys are pairwise distinct and
every declared dependency of each node appears strictly earlier in `cert.topoOrder`. -/
@[expose] def checkTopoPostOrder {α : Type u} [BEq α] (cert : AggrTreeCert α) : Bool :=
  checkTopoPostOrderAux [] cert.topoOrder

private theorem indexOfAux_eq_some_add {α : Type u} [BEq α] (x : α) :
    ∀ (xs : List α) (base i : Nat),
      indexOfAux x xs base = some i → base ≤ i ∧ i < base + xs.length
  | [], _, _, h => by simp [indexOfAux] at h
  | a :: rest, base, i, h => by
    simp only [indexOfAux] at h
    split at h
    · cases h
      exact ⟨Nat.le_refl base, by simp⟩
    · obtain ⟨h1, h2⟩ := indexOfAux_eq_some_add x rest (base + 1) i h
      exact ⟨Nat.le_of_succ_le h1, by simp only [List.length_cons]; omega⟩

private theorem indexOfAux_getElem {α : Type u} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (xs : List α) (base i : Nat),
      indexOfAux x xs base = some i →
      ∃ hlt : i - base < xs.length, xs[i - base] = x
  | [], _, _, h => by simp [indexOfAux] at h
  | a :: rest, base, i, h => by
    simp only [indexOfAux] at h
    split at h
    · rename_i heq
      cases h
      exact ⟨by simp, by simpa using eq_of_beq heq⟩
    · obtain ⟨hlt, hget⟩ := indexOfAux_getElem x rest (base + 1) i h
      have hge := (indexOfAux_eq_some_add x rest (base + 1) i h).1
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      have hsub : i - base = (i - (base + 1)) + 1 := by omega
      simp only [hsub, List.getElem_cons_succ]
      exact hget

private theorem indexOfAux_isSome_of_mem {α : Type u} [BEq α] [LawfulBEq α] {x : α} :
    ∀ (xs : List α) (base : Nat), x ∈ xs → ∃ i, indexOfAux x xs base = some i
  | [], _, hm => nomatch hm
  | a :: rest, base, hm => by
    simp only [indexOfAux]
    by_cases hax : a = x
    · subst hax
      exact ⟨base, by simp⟩
    · have hbeq : (a == x) = false := beq_false_of_ne hax
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact indexOfAux_isSome_of_mem rest (base + 1)
        ((List.mem_cons.mp hm).resolve_left (fun h => hax h.symm))

private theorem indexOfAux_eq_of_getElem_nodup {α : Type u} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α) (base k : Nat) (hk : k < xs.length),
      xs.Nodup → indexOfAux xs[k] xs base = some (base + k)
  | [], _, _, hk, _ => nomatch hk
  | a :: rest, base, 0, _, _ => by
    simp [indexOfAux]
  | a :: rest, base, k + 1, hk, hnd => by
    obtain ⟨hna, hndr⟩ := List.nodup_cons.mp hnd
    have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
    have hne : a ≠ rest[k] := fun h => hna (h ▸ List.getElem_mem hk')
    simp only [List.getElem_cons_succ, indexOfAux, beq_false_of_ne hne,
      Bool.false_eq_true, ↓reduceIte]
    rw [indexOfAux_eq_of_getElem_nodup rest (base + 1) k hk' hndr]
    congr 1
    omega

private theorem checkTopoPostOrderAux_spec {α : Type u} [BEq α] [LawfulBEq α] :
    ∀ (seen : List α) (es : List (α × List α)),
      checkTopoPostOrderAux seen es = true →
      (es.map Prod.fst).Nodup ∧
      (∀ x ∈ es.map Prod.fst, x ∉ seen) ∧
      (∀ (i : Nat) (hi : i < es.length) (d : α),
        d ∈ es[i].2 →
        d ∈ seen ∨ ∃ (j : Nat) (hj : j < i), (es[j]'(Nat.lt_trans hj hi)).1 = d)
  | _, [], _ => ⟨List.nodup_nil, (fun _ hm => nomatch hm), (fun _ hi _ => nomatch hi)⟩
  | seen, (x, deps) :: rest, h => by
    simp only [checkTopoPostOrderAux, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨hxNotSeen, hdeps⟩, hrest⟩ := h
    obtain ⟨hndRest, hdisjRest, hdepRest⟩ := checkTopoPostOrderAux_spec (x :: seen) rest hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hxIn => hdisjRest x hxIn List.mem_cons_self, hndRest⟩,
      fun y hy => ?_, fun i hi d hd => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hyRest
      · exact hxNotSeen
      · exact fun hys => hdisjRest y hyRest (List.mem_cons_of_mem x hys)
    · cases i with
      | zero =>
        exact Or.inl (hdeps d hd)
      | succ i' =>
        have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
        rcases hdepRest i' hi' d hd with hds | ⟨j, hj, hjeq⟩
        · rcases List.mem_cons.mp hds with rfl | hds'
          · exact Or.inr ⟨0, Nat.zero_lt_succ i', rfl⟩
          · exact Or.inl hds'
        · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, hjeq⟩

/-- Full specification of `checkTopoPostOrder cert = true`: unique node keys and every declared
dependency of entry `i` occurs at some strictly earlier index `j < i`. -/
theorem checkTopoPostOrder_spec {α : Type u} [BEq α] [LawfulBEq α]
    {cert : AggrTreeCert α} (hChk : checkTopoPostOrder cert = true) :
    cert.nodes.Nodup ∧
    ∀ (i : Nat) (hi : i < cert.topoOrder.length) (d : α),
      d ∈ cert.topoOrder[i].2 →
      ∃ (j : Nat) (hj : j < i), (cert.topoOrder[j]'(Nat.lt_trans hj hi)).1 = d := by
  obtain ⟨hnd, _, hdep⟩ := checkTopoPostOrderAux_spec [] cert.topoOrder hChk
  exact ⟨hnd, fun i hi d hd => (hdep i hi d hd).elim (fun h => nomatch h) id⟩

/-- Strict rank decrease along every declared edge of a valid `AggrTreeCert`. -/
theorem topoRank_lt_of_checkTopoPostOrder {α : Type u} [BEq α] [LawfulBEq α]
    {cert : AggrTreeCert α} (hChk : checkTopoPostOrder cert = true)
    {x y : α} {deps : List α}
    (hmem : (x, deps) ∈ cert.topoOrder) (hy : y ∈ deps) :
    topoRank cert y < topoRank cert x := by
  obtain ⟨hnd, hdep⟩ := checkTopoPostOrder_spec hChk
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
  have hdy : y ∈ cert.topoOrder[i].2 := by rw [heq]; exact hy
  obtain ⟨j, hj, hjeq⟩ := hdep i hi y hdy
  have hiN : i < cert.nodes.length := by simpa [AggrTreeCert.nodes] using hi
  have hjN : j < cert.nodes.length := by simpa [AggrTreeCert.nodes] using Nat.lt_trans hj hi
  have hxNode : cert.nodes[i] = x := by
    simp only [AggrTreeCert.nodes, List.getElem_map, heq]
  have hyNode : cert.nodes[j] = y := by
    simp only [AggrTreeCert.nodes, List.getElem_map, hjeq]
  have hix : indexOf x cert.nodes = some i := by
    unfold indexOf
    rw [← hxNode]
    simpa only [Nat.zero_add] using indexOfAux_eq_of_getElem_nodup cert.nodes 0 i hiN hnd
  have hiy : indexOf y cert.nodes = some j := by
    unfold indexOf
    rw [← hyNode]
    simpa only [Nat.zero_add] using indexOfAux_eq_of_getElem_nodup cert.nodes 0 j hjN hnd
  simp only [topoRank, hix, hiy, Option.getD_some]
  exact hj

/-! ## 3. Well-Foundedness via `Nat.lt_wfRel` -/

/-- **Topological post-order certificate → `WellFounded Dep` via `Nat.lt_wfRel`.**
Whenever `checkTopoPostOrder cert = true` and every `Dep x y` edge is declared in
`cert.topoOrder`, the dependency relation `fun y x => Dep x y` is well-founded. -/
theorem wellFounded_dep_of_topoCert {α : Type u} [BEq α] [LawfulBEq α]
    {cert : AggrTreeCert α} {Dep : α → α → Prop}
    (hChk : checkTopoPostOrder cert = true)
    (hCover : ∀ x y, Dep x y → ∃ deps, (x, deps) ∈ cert.topoOrder ∧ y ∈ deps) :
    WellFounded (fun y x => Dep x y) := by
  have hWfNat : WellFounded (fun y x : α => topoRank cert y < topoRank cert x) :=
    InvImage.wf (topoRank cert) Nat.lt_wfRel.wf
  refine Subrelation.wf (fun {y x} hDep => ?_) hWfNat
  obtain ⟨deps, hmem, hy⟩ := hCover x y hDep
  exact topoRank_lt_of_checkTopoPostOrder hChk hmem hy

/-- Subject-restricted variant: derives `WellFounded (fun y x => S x ∧ S y ∧ Dep x y)` from
`checkTopoPostOrder cert = true` and coverage of edges inside `S`. -/
theorem wellFounded_dep_on_of_topoCert {α : Type u} [BEq α] [LawfulBEq α]
    {cert : AggrTreeCert α} {S : α → Prop} {Dep : α → α → Prop}
    (hChk : checkTopoPostOrder cert = true)
    (hCover : ∀ x y, S x → S y → Dep x y → ∃ deps, (x, deps) ∈ cert.topoOrder ∧ y ∈ deps) :
    WellFounded (fun y x => S x ∧ S y ∧ Dep x y) :=
  wellFounded_dep_of_topoCert hChk (fun x y ⟨hx, hy, hDep⟩ => hCover x y hx hy hDep)

/-- `Aggr.CheckEnvAcyclic`-shaped variant restricting edges away from open assumptions `A`. -/
theorem wellFounded_checkEnv_of_topoCert {α : Type u} [BEq α] [LawfulBEq α]
    {cert : AggrTreeCert α} {S A : α → Prop} {Dep : α → α → Prop}
    (hChk : checkTopoPostOrder cert = true)
    (hCover : ∀ x y, S x → S y → ¬ A y → Dep x y →
      ∃ deps, (x, deps) ∈ cert.topoOrder ∧ y ∈ deps) :
    WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ Dep x y) :=
  wellFounded_dep_of_topoCert hChk (fun x y ⟨hx, hy, hna, hDep⟩ => hCover x y hx hy hna hDep)

/-- Minimal-index owner of `x` in an ordered leaf list (`leaves.length` when absent). -/
noncomputable def firstOwnerRank {α : Type u} {β : Type v}
    (subj : β → α → Prop) : List β → α → Nat
  | [], _ => 0
  | b :: rest, x =>
    if @decide (subj b x) (Classical.propDecidable _) then 0
    else firstOwnerRank subj rest x + 1

private theorem firstOwnerRank_le {α : Type u} {β : Type v}
    (subj : β → α → Prop) (x : α) :
    ∀ (leaves : List β) (j : Nat) (hj : j < leaves.length),
      subj leaves[j] x → firstOwnerRank subj leaves x ≤ j
  | [], _, hj, _ => nomatch hj
  | b :: rest, 0, _, hs => by
    simp only [List.getElem_cons_zero] at hs
    simp [firstOwnerRank, hs]
  | b :: rest, j + 1, hj, hs => by
    simp only [List.getElem_cons_succ] at hs
    simp only [firstOwnerRank]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (firstOwnerRank_le subj x rest j (Nat.lt_of_succ_lt_succ hj) hs)

private theorem firstOwnerRank_spec {α : Type u} {β : Type v}
    (subj : β → α → Prop) (x : α) :
    ∀ (leaves : List β),
      (∃ (j : Nat) (hj : j < leaves.length), subj leaves[j] x) →
      ∃ (hi : firstOwnerRank subj leaves x < leaves.length),
        subj (leaves[firstOwnerRank subj leaves x]'hi) x
  | [], ⟨_, hj, _⟩ => nomatch hj
  | b :: rest, ⟨j, hj, hs⟩ => by
    unfold firstOwnerRank
    by_cases hb : subj b x
    · simp only [hb, decide_true, ↓reduceIte]
      exact ⟨Nat.zero_lt_succ _, hb⟩
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases j with
      | zero => exact absurd (by simpa using hs) hb
      | succ j' =>
        obtain ⟨hi, hsi⟩ := firstOwnerRank_spec subj x rest
          ⟨j', Nat.lt_of_succ_lt_succ hj, by simpa using hs⟩
        exact ⟨Nat.succ_lt_succ hi, by simpa using hsi⟩

/-- **Derived `WellFounded` from a closed `Aggr.InorderDischarged` leaf list via `Nat.lt_wfRel`.**
When every dependency `Dep x y` of a subject proved by leaf `i` appears as an assumption of
leaf `i`, the canonical first-owner index strictly decreases along `Dep`, yielding
`WellFounded (fun y x => rootS x ∧ Dep x y)`. -/
theorem wellFounded_of_inorderDischarged_cross {α : Type u} {β : Type v}
    {subj asm : β → α → Prop} {leaves : List β} {rootS rootA : α → Prop} {Dep : α → α → Prop}
    (hOrd : InorderDischarged subj asm leaves rootS rootA)
    (hClosed : ∀ x, ¬ rootA x)
    (hDepAsm : ∀ (i : Nat) (hi : i < leaves.length) (x y : α),
      subj leaves[i] x → Dep x y → asm leaves[i] y) :
    WellFounded (fun y x => rootS x ∧ Dep x y) := by
  have hWfNat : WellFounded (fun y x : α =>
      firstOwnerRank subj leaves y < firstOwnerRank subj leaves x) :=
    InvImage.wf (firstOwnerRank subj leaves) Nat.lt_wfRel.wf
  refine Subrelation.wf (fun {y x} ⟨hx, hDep⟩ => ?_) hWfNat
  obtain ⟨hi, hSi⟩ := firstOwnerRank_spec subj x leaves ((hOrd.subjects_iff_getElem x).mp hx)
  have hAsm : asm (leaves[firstOwnerRank subj leaves x]'hi) y := hDepAsm _ hi x y hSi hDep
  obtain ⟨j, hj, hSj⟩ := hOrd.discharged_left_closed hClosed hi hAsm
  exact Nat.lt_of_le_of_lt (firstOwnerRank_le subj y leaves j (Nat.lt_trans hj hi) hSj) hj

/-! ## 4. Constructive Fuel-Bounded Certificate Builder (Zero `partial`) -/

/-- Pop the first entry whose declared dependencies all appear in `emitted`. -/
@[expose] def popReady {α : Type u} [BEq α] (emitted : List α) :
    List (α × List α) → Option ((α × List α) × List (α × List α))
  | [] => none
  | p :: rest =>
    if p.2.all (fun d => emitted.contains d) then some (p, rest)
    else (popReady emitted rest).map (fun (q, rem) => (q, p :: rem))

/-- Fuel-bounded topological post-order builder (zero `partial`). -/
@[expose] def buildTopoAux {α : Type u} [BEq α] :
    Nat → List α → List (α × List α) → List (α × List α) → Option (AggrTreeCert α)
  | 0, _, acc, remaining =>
    if remaining.isEmpty then some ⟨acc.reverse⟩ else none
  | fuel + 1, emitted, acc, remaining =>
    if remaining.isEmpty then some ⟨acc.reverse⟩
    else
      match popReady emitted remaining with
      | none => none
      | some (p, rest) =>
        if emitted.contains p.1 then none
        else buildTopoAux fuel (p.1 :: emitted) (p :: acc) rest

/-- Construct an `AggrTreeCert` from an unordered finite dependency graph `(node, directDeps)`.
Returns `none` on duplicate node keys or cycles (including self-loops and missing targets). -/
@[expose] def buildTopoCert {α : Type u} [BEq α] (graph : List (α × List α)) :
    Option (AggrTreeCert α) :=
  buildTopoAux graph.length [] [] graph

private theorem popReady_spec {α : Type u} [BEq α] {emitted : List α} :
    ∀ {xs : List (α × List α)} {p : α × List α} {rest : List (α × List α)},
      popReady emitted xs = some (p, rest) →
      p.2.all (fun d => emitted.contains d) = true ∧
      (∀ q, q ∈ xs ↔ q = p ∨ q ∈ rest)
  | [], _, _, h => by simp [popReady] at h
  | a :: as, p, rest, h => by
    simp only [popReady] at h
    split at h
    · rename_i hok
      cases h
      exact ⟨hok, fun _ => List.mem_cons⟩
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨q, rem⟩, hpop, rfl, rfl⟩ := h
      obtain ⟨hok, hiff⟩ := popReady_spec hpop
      refine ⟨hok, fun z => ?_⟩
      simp only [List.mem_cons, hiff]
      constructor
      · rintro (rfl | rfl | hmem)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)
      · rintro (rfl | rfl | hmem)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)

private theorem checkTopoPostOrderAux_append_one {α : Type u} [BEq α] [LawfulBEq α]
    {p : α × List α} :
    ∀ (seen : List α) (prefix_ : List (α × List α)),
      checkTopoPostOrderAux seen prefix_ = true →
      (p.1 ∉ seen ∧ p.1 ∉ prefix_.map Prod.fst) →
      (∀ d ∈ p.2, d ∈ seen ∨ d ∈ prefix_.map Prod.fst) →
      checkTopoPostOrderAux seen (prefix_ ++ [p]) = true
  | seen, [], _, ⟨hn, _⟩, hd => by
    simp only [List.nil_append, checkTopoPostOrderAux, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, List.all_eq_true, decide_eq_true_eq,
      and_true]
    exact ⟨hn, fun d hdm => (hd d hdm).elim id (fun h => nomatch h)⟩
  | seen, (x, deps) :: rest, h, ⟨hn, hnp⟩, hd => by
    simp only [List.cons_append, checkTopoPostOrderAux, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨hx, hdx⟩, hrest⟩ := h
    have hne : p.1 ≠ x := fun heq => hnp (heq ▸ List.mem_cons_self)
    have hnp' : p.1 ∉ rest.map Prod.fst := fun hm => hnp (List.mem_cons_of_mem x hm)
    refine ⟨⟨hx, hdx⟩, checkTopoPostOrderAux_append_one (x :: seen) rest hrest
      ⟨fun hm => (List.mem_cons.mp hm).elim hne hn, hnp'⟩ (fun d hdm => ?_)⟩
    rcases hd d hdm with hds | hdp
    · exact Or.inl (List.mem_cons_of_mem x hds)
    · rcases List.mem_cons.mp hdp with rfl | hdp'
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hdp'

private theorem buildTopoAux_spec {α : Type u} [BEq α] [LawfulBEq α] :
    ∀ (fuel : Nat) (emitted : List α) (acc remaining : List (α × List α))
      {cert : AggrTreeCert α},
      emitted = acc.map Prod.fst →
      checkTopoPostOrderAux [] acc.reverse = true →
      buildTopoAux fuel emitted acc remaining = some cert →
      checkTopoPostOrder cert = true ∧
      (∀ q, q ∈ cert.topoOrder ↔ q ∈ acc ∨ q ∈ remaining)
  | 0, _, acc, remaining, _, _, hchk, h => by
    unfold buildTopoAux at h
    split at h
    · rename_i hemp
      cases h
      have hr : remaining = [] := List.isEmpty_iff.mp hemp
      exact ⟨hchk, fun q => by simp [hr, List.mem_reverse]⟩
    · cases h
  | fuel + 1, emitted, acc, remaining, cert, hem, hchk, h => by
    unfold buildTopoAux at h
    split at h
    · rename_i hemp
      cases h
      have hr : remaining = [] := List.isEmpty_iff.mp hemp
      exact ⟨hchk, fun q => by simp [hr, List.mem_reverse]⟩
    · cases hpop : popReady emitted remaining with
      | none => simp [hpop] at h
      | some pr =>
        obtain ⟨p, rest⟩ := pr
        simp only [hpop] at h
        split at h
        · cases h
        · rename_i hfresh
          obtain ⟨hdeps, hiff⟩ := popReady_spec hpop
          have hpNotMem : p.1 ∉ acc.reverse.map Prod.fst := by
            rw [List.map_reverse, List.mem_reverse, ← hem]
            simpa [List.contains_eq_mem] using hfresh
          have hchk' : checkTopoPostOrderAux [] (acc.reverse ++ [p]) = true :=
            checkTopoPostOrderAux_append_one [] acc.reverse hchk
              ⟨(fun hm => nomatch hm), hpNotMem⟩
              (fun d hdm => Or.inr (by
                rw [List.map_reverse, List.mem_reverse, ← hem]
                have hd := List.all_eq_true.mp hdeps d hdm
                simpa [List.contains_eq_mem] using hd))
          have hrev : (p :: acc).reverse = acc.reverse ++ [p] := List.reverse_cons
          obtain ⟨hc, hm⟩ := buildTopoAux_spec fuel (p.1 :: emitted) (p :: acc) rest
            (by simp [hem]) (by rwa [hrev]) h
          refine ⟨hc, fun q => ?_⟩
          rw [hm q]
          simp only [List.mem_cons, hiff q]
          constructor
          · rintro ((rfl | ha) | hr)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl ha
            · exact Or.inr (Or.inr hr)
          · rintro (ha | (rfl | hr))
            · exact Or.inl (Or.inr ha)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr hr

/-- Any certificate returned by `buildTopoCert` passes `checkTopoPostOrder`. -/
theorem buildTopoCert_check {α : Type u} [BEq α] [LawfulBEq α]
    {graph : List (α × List α)} {cert : AggrTreeCert α}
    (h : buildTopoCert graph = some cert) :
    checkTopoPostOrder cert = true :=
  (buildTopoAux_spec graph.length [] [] graph rfl rfl h).1

/-- Any certificate returned by `buildTopoCert` contains the exact same entries as `graph`. -/
theorem buildTopoCert_mem_iff {α : Type u} [BEq α] [LawfulBEq α]
    {graph : List (α × List α)} {cert : AggrTreeCert α}
    (h : buildTopoCert graph = some cert) (p : α × List α) :
    p ∈ cert.topoOrder ↔ p ∈ graph := by
  simpa using (buildTopoAux_spec graph.length [] [] graph rfl rfl h).2 p

/-- Build a certificate and immediately obtain `WellFounded (fun y x => Dep x y)`. -/
theorem wellFounded_of_buildTopoCert {α : Type u} [BEq α] [LawfulBEq α]
    {graph : List (α × List α)} {cert : AggrTreeCert α} {Dep : α → α → Prop}
    (h : buildTopoCert graph = some cert)
    (hCover : ∀ x y, Dep x y → ∃ deps, (x, deps) ∈ graph ∧ y ∈ deps) :
    WellFounded (fun y x => Dep x y) :=
  wellFounded_dep_of_topoCert (buildTopoCert_check h) fun x y hDep =>
    let ⟨deps, hm, hy⟩ := hCover x y hDep
    ⟨deps, (buildTopoCert_mem_iff h (x, deps)).mpr hm, hy⟩

/-! ## 5. Ordered-Leaf & `aggregated_root_sound` Bridges -/

/-- Every valid `AggrTreeCert` yields a closed `Aggr.InorderDischarged` witness over its own
post-order entry list (every node's declared dependencies are owned by strictly earlier entries). -/
theorem checkTopoPostOrder_inorder_discharged {α : Type u} [BEq α] [LawfulBEq α]
    {cert : AggrTreeCert α} (hChk : checkTopoPostOrder cert = true) :
    InorderDischarged (fun (p : α × List α) z => z = p.1) (fun p z => z ∈ p.2)
      cert.topoOrder (fun z => z ∈ cert.nodes) (fun _ => False) where
  subjects_iff x := by
    simp only [AggrTreeCert.nodes, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  assumptions_sub _ h := False.elim h
  discharged_left i hi x hx := by
    obtain ⟨j, hj, hjeq⟩ := (checkTopoPostOrder_spec hChk).2 i hi x hx
    exact Or.inr ⟨j, hj, hjeq.symm⟩

/-- Constructive unlinked `CheckEnv` soundness bridge consuming `AggrTreeCert` in place of a
global `WellFounded (fun y x => sem.Dep x y)` assumption (matching `aggregated_root_checkEnv_sound`). -/
theorem topoCert_checkEnv_sound
    {α β γ δ ε κ ι : Type} [BEq α] [LawfulBEq α]
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {Valid : δ → (β → Prop) → α → Prop}
    {cert : AggrTreeCert α}
    (hChk : checkTopoPostOrder cert = true)
    (hCover : ∀ x y, sem.Dep x y → ∃ deps, (x, deps) ∈ cert.topoOrder ∧ y ∈ deps)
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    {mode : ValidatorMode δ} {S : α → Prop} {Ax : β → Prop}
    (hDis : mode.isBindingDischarged = true)
    (hDeriv : AggrDerivation19 sem batchClaim
      (.checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False))) :
    ∀ x, S x → Valid mode.bindingOf Ax x :=
  aggrDerivation19_checkEnv_sound (wellFounded_dep_of_topoCert hChk hCover) hStep hDis hDeriv

/-- Constructive linked Mode-3a `CheckEnv` soundness bridge consuming `AggrTreeCert` in place of
`WellFounded (fun y x => sem.Dep x y)` (matching `aggregated_root_linked_checkEnv_sound`). -/
theorem topoCert_linked_checkEnv_sound
    {α β γ δ ε κ ι : Type} [BEq α] [LawfulBEq α]
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {Valid : δ → (β → Prop) → (ι → Prop) → α → Prop}
    {cert : AggrTreeCert α}
    (hChk : checkTopoPostOrder cert = true)
    (hCover : ∀ x y, sem.Dep x y → ∃ deps, (x, deps) ∈ cert.topoOrder ∧ y ∈ deps)
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x)
    {b : δ} {S : α → Prop} {Ax : β → Prop} {Linked : ι → Prop}
    (hDeriv : AggrDerivation19 sem batchClaim
      (.checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked)) :
    ∀ x, S x → Valid b Ax Linked x :=
  aggrDerivation19_linked_checkEnv_sound (wellFounded_dep_of_topoCert hChk hCover) hStep hDeriv

/-- Constructive `Catalog` soundness bridge consuming `AggrTreeCert` in place of
`WellFounded (fun y x => sem.Dep x y)` (matching `aggregated_root_catalog_sound`). -/
theorem topoCert_catalog_sound
    {α β γ δ ε κ ι : Type} [BEq α] [LawfulBEq α]
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {Valid : δ → (β → Prop) → α → Prop}
    {cert : AggrTreeCert α}
    (hChk : checkTopoPostOrder cert = true)
    (hCover : ∀ x y, sem.Dep x y → ∃ deps, (x, deps) ∈ cert.topoOrder ∧ y ∈ deps)
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    {members : (δ × (α → Prop) × (β → Prop)) → Prop}
    (hDeriv : AggrDerivation19 sem batchClaim (.catalogStmt members)) :
    ∀ b S Ax, members (b, S, Ax) → ∀ x, S x → Valid b Ax x :=
  aggrDerivation19_catalog_sound (wellFounded_dep_of_topoCert hChk hCover) hStep hDeriv

/-! ## 6. Constructive Negative Controls -/

/-- `checkTopoPostOrder` rejects every self-loop `(x, deps)` with `x ∈ deps`. -/
theorem checkTopoPostOrder_rejects_selfLoop {α : Type u} [BEq α] [LawfulBEq α]
    {cert : AggrTreeCert α} {x : α} {deps : List α}
    (hmem : (x, deps) ∈ cert.topoOrder) (hself : x ∈ deps) :
    checkTopoPostOrder cert = false := by
  cases h : checkTopoPostOrder cert with
  | false => rfl
  | true =>
    have hlt := topoRank_lt_of_checkTopoPostOrder h hmem hself
    exact absurd hlt (Nat.lt_irrefl _)

/-- `checkTopoPostOrder` rejects every mutual 2-cycle (`x` depends on `y` and `y` depends on `x`). -/
theorem checkTopoPostOrder_rejects_twoCycle {α : Type u} [BEq α] [LawfulBEq α]
    {cert : AggrTreeCert α} {x y : α} {dx dy : List α}
    (hx : (x, dx) ∈ cert.topoOrder) (hy : (y, dy) ∈ cert.topoOrder)
    (hxy : y ∈ dx) (hyx : x ∈ dy) :
    checkTopoPostOrder cert = false := by
  cases h : checkTopoPostOrder cert with
  | false => rfl
  | true =>
    have h1 := topoRank_lt_of_checkTopoPostOrder h hx hxy
    have h2 := topoRank_lt_of_checkTopoPostOrder h hy hyx
    exact absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl _)

end Ix.Cli.AggrTreeCert
end
