import Aiur.Optimized.Grouping.Payload
import Std.Data.HashMap
import Std.Data.HashSet

namespace Aiur.Optimized.Grouping
open Circuit
variable {F : Type} [Field F] [DecidableEq F]

deriving instance DecidableEq for Lookup
deriving instance DecidableEq for Member

def Member.project (m : Member F) (v : Nat) : Polynomial F := .var (m.columns[v]?.getD 0)

def Implied (constraints : List (Polynomial F)) (p : Polynomial F) : Prop :=
  p.Identical (.const 0) ∨ ∃ q ∈ constraints, p.Identical q

instance (constraints : List (Polynomial F)) (p : Polynomial F) : Decidable (Implied constraints p) := by
  unfold Implied
  infer_instance

theorem Implied.sound {cs : List (Polynomial F)} {p : Polynomial F} (h : Implied cs p)
    (a : Nat → F) (valid : Satisfies cs a) : p.denote a = 0 := by
  rcases h with h | ⟨q, hq, same⟩
  · exact h.denote a
  · exact (same.denote a).trans (valid q hq)

/-- A cheap structural filter; coefficients are deliberately ignored so this
does not require a hashing interface on the field. Collisions still undergo
the full polynomial comparison and have no bearing on correctness. -/
def equationKey : Polynomial F → UInt64
  | .const _ => 1
  | .var v => v.toUInt64 * 1099511628211 + 3
  | .add a b => ((equationKey a * 1099511628211) ^^^ equationKey b) + 5
  | .sub a b => ((equationKey a * 1099511628211) ^^^ equationKey b) + 7
  | .mul a b => ((equationKey a * 1099511628211) ^^^ equationKey b) + 11

/-- O(1)-lookup HashMap mirror of `replacement bindings`, inserting right-to-left
so the first matching entry in `bindings` wins identically to `List.find?`. -/
def replacementMap (bindings : List (Nat × Polynomial F)) : Std.HashMap Nat (Polynomial F) :=
  bindings.foldr (fun (k, val) acc => acc.insert k val) {}

theorem replacementMap_getElem?_eq (bindings : List (Nat × Polynomial F)) (v : Nat) :
    (replacementMap bindings)[v]? = (bindings.find? (fun b => b.1 == v)).map Prod.snd := by
  induction bindings with
  | nil => simp [replacementMap]
  | cons b rest ih =>
      rcases b with ⟨k, val⟩
      simp only [replacementMap, List.foldr_cons, List.find?_cons]
      rw [Std.HashMap.getElem?_insert]
      by_cases hkv : k = v
      · subst hkv; simp
      · have h1 : (k == v) = false := beq_false_of_ne hkv
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem replacementMap_getD_eq (bindings : List (Nat × Polynomial F)) (v : Nat) :
    (replacementMap bindings).getD v (.var v) = replacement bindings v := by
  induction bindings with
  | nil => simp [replacementMap, replacement]
  | cons b rest ih =>
      rcases b with ⟨k, val⟩
      simp only [replacementMap, List.foldr_cons, replacement, List.find?_cons]
      rw [Std.HashMap.getD_insert]
      by_cases hkv : k = v
      · subst hkv; simp
      · have h1 : (k == v) = false := beq_false_of_ne hkv
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem replacementMap_map_simplify (bindings : List (Nat × Polynomial F)) (v : Nat) :
    (replacementMap (bindings.map fun (k, p) => (k, p.simplify))).getD v (.var v) =
      (replacement bindings v).simplify := by
  induction bindings with
  | nil => simp [replacementMap, replacement, Polynomial.simplify]
  | cons b rest ih =>
      rcases b with ⟨k, val⟩
      simp only [List.map_cons, replacementMap, List.foldr_cons, replacement, List.find?_cons]
      rw [Std.HashMap.getD_insert]
      by_cases hkv : k = v
      · subst hkv; simp
      · have h1 : (k == v) = false := beq_false_of_ne hkv
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem replacement_simplify_of_all {bindings : List (Nat × Polynomial F)}
    (hall : ∀ b ∈ bindings, b.2.simplify = b.2) (v : Nat) :
    (replacement bindings v).simplify = replacement bindings v := by
  unfold replacement
  cases hf : bindings.find? (fun b => b.1 == v) with
  | none => rfl
  | some b => exact hall b (List.mem_of_find?_eq_some hf)

/-- Fused `Polynomial.subst` + `Polynomial.simplify` taking a pre-simplified
replacement `f` (`∀ v, f v = (g v).simplify`) and short-circuiting `0 * b = 0`
without traversing `b`. -/
def substSimpPre (f : Nat → Polynomial F) : Polynomial F → Polynomial F
  | .const value => .const value
  | .var id => f id
  | .add a b =>
      match substSimpPre f a, substSimpPre f b with
      | .const a, .const b => .const (a + b)
      | .const a, b => if a = 0 then b else .add (.const a) b
      | a, .const b => if b = 0 then a else .add a (.const b)
      | a, b => .add a b
  | .sub a b =>
      let a := substSimpPre f a
      let b := substSimpPre f b
      if a == b then .const 0 else
      match a, b with
      | .const a, .const b => .const (a - b)
      | a, .const b => if b = 0 then a else .sub a (.const b)
      | a, b => .sub a b
  | .mul a b =>
      let a' := substSimpPre f a
      match a' with
      | .const c =>
          if c = 0 then .const 0
          else
            match substSimpPre f b with
            | .const b => .const (c * b)
            | b => if c = 1 then b else .mul (.const c) b
      | _ =>
          match substSimpPre f b with
          | .const b => if b = 0 then .const 0 else if b = 1 then a' else .mul a' (.const b)
          | b => .mul a' b

theorem substSimpPre_eq {f g : Nat → Polynomial F}
    (h : ∀ v, f v = (g v).simplify) (p : Polynomial F) :
    substSimpPre f p = (p.subst g).simplify := by
  induction p with
  | const _ => rfl
  | var v => exact h v
  | add a b iha ihb =>
      simp only [substSimpPre, Polynomial.subst, Polynomial.simplify, iha, ihb]
      rfl
  | sub a b iha ihb =>
      simp only [substSimpPre, Polynomial.subst, Polynomial.simplify, iha, ihb]
      rfl
  | mul a b iha ihb =>
      simp only [substSimpPre, Polynomial.subst, Polynomial.simplify, iha]
      cases (Polynomial.subst g a).simplify with
      | const c =>
          by_cases hc : c = 0
          · subst hc
            cases (Polynomial.subst g b).simplify <;> simp
          · simp only [hc, ↓reduceIte, ihb]
            cases (Polynomial.subst g b).simplify <;> simp [hc]
      | var _ | add _ _ | sub _ _ | mul _ _ =>
          simp only [ihb]
          cases (Polynomial.subst g b).simplify <;> rfl

theorem substSimpPre_eq_identical {f g f' g' : Nat → Polynomial F}
    (hf : ∀ v, f' v = (f v).simplify) (hg : ∀ v, g' v = (g v).simplify)
    (p q : Polynomial F) :
    (p.subst f).Identical (q.subst g) ↔ substSimpPre f' p = substSimpPre g' q := by
  simp only [Polynomial.Identical, Polynomial.normalForm, substSimpPre_eq hf, substSimpPre_eq hg]

theorem substSimpPre_eq_zero {f f' : Nat → Polynomial F}
    (hf : ∀ v, f' v = (f v).simplify) (p : Polynomial F) :
    (p.subst f).Identical (.const 0) ↔ substSimpPre f' p = .const 0 := by
  simp only [Polynomial.Identical, Polynomial.normalForm, substSimpPre_eq hf, Polynomial.simplify]

theorem substSimpPre_mapMessage {f f' : Nat → Polynomial F}
    (hf : ∀ v, f' v = (f v).simplify) (m : Message (Polynomial F)) :
    mapMessage Polynomial.simplify (mapMessage (Polynomial.subst f) m) =
      mapMessage (substSimpPre f') m := by
  rw [mapMessage_map]
  congr 1; funext p; exact (substSimpPre_eq hf p).symm

theorem substSimpPre_wireValue {f f' : Nat → Polynomial F}
    (hf : ∀ v, f' v = (f v).simplify) (v : WireValue (Polynomial F)) :
    v.map (Polynomial.simplify ∘ Polynomial.subst f) = v.map (substSimpPre f') := by
  congr 1; funext p; exact (substSimpPre_eq hf p).symm

theorem substSimpPre_payload_identical {f g f' g' : Nat → Polynomial F}
    (hf : ∀ v, f' v = (f v).simplify) (hg : ∀ v, g' v = (g v).simplify)
    (p q : Payload (Polynomial F)) :
    (p.subst f).Identical (q.subst g) ↔ p.map (substSimpPre f') = q.map (substSimpPre g') := by
  simp only [Payload.Identical, Payload.subst, Payload.map_map]
  have h1 : Polynomial.simplify ∘ Polynomial.subst f = substSimpPre f' := by
    funext x; exact (substSimpPre_eq hf x).symm
  have h2 : Polynomial.simplify ∘ Polynomial.subst g = substSimpPre g' := by
    funext x; exact (substSimpPre_eq hg x).symm
  rw [h1, h2]

private theorem mem_hashSet_foldl (xs : List Nat) (s : Std.HashSet Nat) (v : Nat) :
    (xs.foldl (fun acc x => acc.insert x) s).contains v = (s.contains v || xs.contains v) := by
  induction xs generalizing s with
  | nil => simp
  | cons x rest ih =>
      simp only [List.foldl_cons, ih, Std.HashSet.contains_insert, List.contains_cons]
      by_cases hxv : x = v
      · subst hxv; simp
      · have h1 : (x == v) = false := beq_false_of_ne hxv
        have h2 : (v == x) = false := beq_false_of_ne (Ne.symm hxv)
        simp [h1, h2]

/-- Eagerly precomputed O(1)-lookup HashMap mirror of `g.back mode`, computed once
per member (returns a data structure so Lean never eta-expands table construction
inside the per-variable lookup closure). -/
def Layout.backSimpMap (g : Layout F) (mode : Option Nat) : Std.HashMap Nat (Polynomial F) :=
  let baseB := g.baseBindings mode
  let baseMap : Std.HashMap Nat (Polynomial F) := replacementMap baseB
  let baseFn : Nat → Polynomial F := fun v => baseMap.getD v (.var v)
  let backB := g.members.flatMap fun m =>
    (m.writes.map fun (column, value) =>
      (column, if mode = some m.selector then substSimpPre baseFn value else .const 0)) ++
    (if mode = some m.selector then
       m.sharedWrites.map fun (column, value) => (column, substSimpPre baseFn value)
     else [])
  replacementMap (backB ++ baseB)

theorem Layout.backSimpMap_eq (g : Layout F) (mode : Option Nat) (v : Nat) :
    (g.backSimpMap mode).getD v (.var v) = (g.back mode v).simplify := by
  unfold Layout.backSimpMap Layout.back
  have hbaseAtom : ∀ b ∈ g.baseBindings mode, b.2.simplify = b.2 := by
    intro b hb
    unfold Layout.baseBindings at hb
    obtain ⟨m, _, hb⟩ := List.mem_flatMap.mp hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · split at hb
      · cases hb
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; rfl
  have hbaseFn : ∀ u, (replacementMap (g.baseBindings mode)).getD u (.var u) = (g.base mode u).simplify := by
    intro u
    unfold Layout.base
    rw [replacementMap_getD_eq, replacement_simplify_of_all hbaseAtom]
  have hbackB :
      (g.members.flatMap fun m =>
        (m.writes.map fun (column, value) =>
          (column, if mode = some m.selector then
            substSimpPre (fun u => (replacementMap (g.baseBindings mode)).getD u (.var u)) value
          else .const 0)) ++
        (if mode = some m.selector then
           m.sharedWrites.map fun (column, value) =>
             (column, substSimpPre (fun u => (replacementMap (g.baseBindings mode)).getD u (.var u)) value)
         else [])) =
      (g.backBindings mode).map (fun (k, p) => (k, p.simplify)) := by
    unfold Layout.backBindings
    rw [List.map_flatMap]
    congr 1; funext m
    rw [List.map_append]
    congr 1
    · rw [List.map_map]
      congr 1; funext w
      rcases w with ⟨col, val⟩
      dsimp only [Function.comp_def]
      split
      · rw [substSimpPre_eq hbaseFn]
      · rfl
    · split
      · rw [List.map_map]
        congr 1; funext w
        rcases w with ⟨col, val⟩
        dsimp only [Function.comp_def]
        rw [substSimpPre_eq hbaseFn]
      · rfl
  have hbaseMapEq : g.baseBindings mode = (g.baseBindings mode).map (fun (k, p) => (k, p.simplify)) := by
    symm
    have go : ∀ (xs : List (Nat × Polynomial F)), (∀ b ∈ xs, b.2.simplify = b.2) →
        xs.map (fun (k, p) => (k, p.simplify)) = xs := by
      intro xs hx
      induction xs with
      | nil => rfl
      | cons b rest ih =>
          simp only [List.map_cons, ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
          have hb := hx b List.mem_cons_self
          rcases b with ⟨k, p⟩
          simp only [hb]
    exact go _ hbaseAtom
  dsimp only
  conv_lhs => rw [hbackB, hbaseMapEq, ← List.map_append]
  exact replacementMap_map_simplify (g.backBindings mode ++ g.baseBindings mode) v

/-- Precomputed O(1)-lookup tables for `m.embedding`, stored as a plain structure
so Lean computes all three hash tables once per member rather than per variable. -/
structure EmbeddingTable (F : Type) where
  colSet : Std.HashSet Nat
  origMap : Std.HashMap Nat (Polynomial F)
  writesMap : Std.HashMap Nat (Polynomial F)

def EmbeddingTable.eval (t : EmbeddingTable F) (v : Nat) : Polynomial F :=
  match t.writesMap[v]? with
  | some p => p
  | none => if t.colSet.contains v then t.origMap.getD v (.var v) else .const 0

/-- Eagerly precomputed O(1)-lookup table for `m.embedding`, computed once per member. -/
def Member.embeddingSimpTable (m : Member F) : EmbeddingTable F :=
  let colSet : Std.HashSet Nat := m.columns.toList.foldl (fun acc x => acc.insert x) {}
  let origMap : Std.HashMap Nat (Polynomial F) :=
    replacementMap (((List.range m.origin.numVars).map fun v => (m.columns[v]?.getD 0, .var v)) ++
      [(m.selector, .const 1)])
  let baseFn : Nat → Polynomial F :=
    fun col => if colSet.contains col then origMap.getD col (.var col) else .const 0
  let writesMap : Std.HashMap Nat (Polynomial F) :=
    replacementMap ((m.writes ++ m.sharedWrites).map fun (col, val) => (col, substSimpPre baseFn val))
  { colSet, origMap, writesMap }

theorem Member.embeddingSimpTable_eq (m : Member F) (v : Nat) :
    m.embeddingSimpTable.eval v = (m.embedding v).simplify := by
  unfold EmbeddingTable.eval Member.embeddingSimpTable Member.embedding
  set origB : List (Nat × Polynomial F) :=
    ((List.range m.origin.numVars).map fun i => (m.columns[i]?.getD 0, (.var i : Polynomial F))) ++
    [(m.selector, (.const 1 : Polynomial F))]
  set colSet : Std.HashSet Nat := m.columns.toList.foldl (fun acc x => acc.insert x) {}
  set baseFn : Nat → Polynomial F :=
    fun col => if colSet.contains col then (replacementMap origB).getD col (.var col) else .const 0
  set baseOrig : Nat → Polynomial F :=
    fun col => if m.columns.toList.contains col then m.embeddingBase col else .const 0
  have horigAtom : ∀ b ∈ origB, b.2.simplify = b.2 := by
    intro b hb
    rcases List.mem_append.mp hb with h1 | h2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
    · simp only [List.mem_singleton] at h2; subst h2; rfl
  have hcolEq : ∀ col, colSet.contains col = m.columns.toList.contains col := by
    intro col
    have h := mem_hashSet_foldl m.columns.toList ({} : Std.HashSet Nat) col
    simpa [colSet] using h
  have hbaseEq : ∀ col, baseFn col = baseOrig col := by
    intro col
    dsimp only [baseFn, baseOrig]
    rw [hcolEq, replacementMap_getD_eq]
    rfl
  have hbaseSimp : ∀ col, baseFn col = (baseOrig col).simplify := by
    intro col
    rw [hbaseEq]
    dsimp only [baseOrig]
    split
    · exact (replacement_simplify_of_all horigAtom col).symm
    · rfl
  have hfind :
      (((m.writes ++ m.sharedWrites).map fun (col, val) => (col, substSimpPre baseFn val)).find? (fun b => b.1 == v)).map Prod.snd =
      (((m.writes ++ m.sharedWrites).map fun (col, val) => (col, val.subst baseOrig)).find? (fun b => b.1 == v)).map (fun b => b.2.simplify) := by
    induction (m.writes ++ m.sharedWrites) with
    | nil => rfl
    | cons w rest ih =>
        rcases w with ⟨col, val⟩
        simp only [List.map_cons, List.find?_cons]
        by_cases hcv : col = v
        · subst hcv
          simp only [beq_self_eq_true, Option.map_some]
          exact congrArg some (substSimpPre_eq hbaseSimp val)
        · have h1 : (col == v) = false := beq_false_of_ne hcv
          simp only [h1]
          exact ih
  change (match (replacementMap ((m.writes ++ m.sharedWrites).map fun (w : Nat × Polynomial F) => (w.1, substSimpPre baseFn w.2)))[v]? with
    | some p => p | none => baseFn v) =
    (match ((m.writes ++ m.sharedWrites).map fun (w : Nat × Polynomial F) => (w.1, Polynomial.subst baseOrig w.2)).find?
      (fun b : Nat × Polynomial F => b.1 == v) with
    | some w => w.2 | none => baseOrig v).simplify
  rw [replacementMap_getElem?_eq, hfind]
  cases hf : ((m.writes ++ m.sharedWrites).map fun (w : Nat × Polynomial F) => (w.1, Polynomial.subst baseOrig w.2)).find?
      (fun b : Nat × Polynomial F => b.1 == v) with
  | none => exact hbaseSimp v
  | some w => rfl

private theorem mem_normMap_foldl {cs : List (Polynomial F)}
    (m : Std.HashMap UInt64 (List (Polynomial F))) (k : UInt64) (p : Polynomial F) :
    p ∈ (cs.foldl (init := m) fun acc q =>
      let nq := q.normalForm
      let key := equationKey nq
      acc.insert key (nq :: acc.getD key [])).getD k [] ↔
    p ∈ m.getD k [] ∨ ∃ q ∈ cs, equationKey q.normalForm = k ∧ q.normalForm = p := by
  induction cs generalizing m with
  | nil => simp
  | cons q rest ih =>
      simp only [List.foldl_cons, ih]
      rw [Std.HashMap.getD_insert]
      by_cases hkq : equationKey q.normalForm = k
      · simp only [hkq, beq_self_eq_true, ↓reduceIte, List.mem_cons]
        constructor
        · rintro ((rfl | hm) | ⟨r, hr, hkr, hrp⟩)
          · exact Or.inr ⟨q, Or.inl rfl, hkq, rfl⟩
          · exact Or.inl hm
          · exact Or.inr ⟨r, Or.inr hr, hkr, hrp⟩
        · rintro (hm | ⟨r, hr, hkr, hrp⟩)
          · exact Or.inl (Or.inr hm)
          · rcases hr with rfl | hr'
            · exact Or.inl (Or.inl hrp.symm)
            · exact Or.inr ⟨r, hr', hkr, hrp⟩
      · have hne : (equationKey q.normalForm == k) = false := beq_false_of_ne hkq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (hm | ⟨r, hr, hkr, hrp⟩)
          · exact Or.inl hm
          · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, hkr, hrp⟩
        · rintro (hm | ⟨r, hr, hkr, hrp⟩)
          · exact Or.inl hm
          · rcases List.mem_cons.mp hr with rfl | hr'
            · exact (hkq hkr).elim
            · exact Or.inr ⟨r, hr', hkr, hrp⟩

/-- O(1) HashMap-backed, zero-short-circuiting `allImpliedDecidable`. -/
def allImpliedDecidableFast (cs ps : List (Polynomial F))
    (repl fastRepl : Nat → Polynomial F)
    (hfast : ∀ v, fastRepl v = (repl v).simplify) :
    Decidable (∀ p ∈ ps, Implied cs (p.subst repl)) := by
  let normMap : Std.HashMap UInt64 (List (Polynomial F)) :=
    cs.foldl (init := {}) fun acc q =>
      let nq := q.normalForm
      let key := equationKey nq
      acc.insert key (nq :: acc.getD key [])
  let zeroNF : Polynomial F := Polynomial.normalForm (.const (0 : F))
  let checkP : Polynomial F → Bool := fun p =>
    let n := substSimpPre fastRepl p
    decide (n = zeroNF) || (normMap.getD (equationKey n) []).any (fun q => decide (q = n))
  apply decidable_of_iff (ps.all checkP = true)
  simp only [List.all_eq_true, checkP, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro h p hp
    have hsub : substSimpPre fastRepl p = (p.subst repl).normalForm :=
      substSimpPre_eq hfast p
    rcases h p hp with h0 | ⟨_, hmem, rfl⟩
    · exact Or.inl (hsub.symm.trans h0)
    · have h' := (mem_normMap_foldl ({} : Std.HashMap UInt64 (List (Polynomial F)))
        (equationKey (substSimpPre fastRepl p)) (substSimpPre fastRepl p)).mp hmem
      rcases h' with hempty | ⟨q, hq, _, heq⟩
      · simp at hempty
      · exact Or.inr ⟨q, hq, hsub.symm.trans heq.symm⟩
  · intro h p hp
    have hsub : substSimpPre fastRepl p = (p.subst repl).normalForm :=
      substSimpPre_eq hfast p
    rcases h p hp with h0 | ⟨q, hq, heq⟩
    · exact Or.inl (hsub.trans h0)
    · right
      refine ⟨substSimpPre fastRepl p, ?_, rfl⟩
      apply (mem_normMap_foldl ({} : Std.HashMap UInt64 (List (Polynomial F)))
        (equationKey (substSimpPre fastRepl p)) (substSimpPre fastRepl p)).mpr
      right
      exact ⟨q, hq, congrArg equationKey (heq.symm.trans hsub.symm), heq.symm.trans hsub.symm⟩

/-- Normalize and fingerprint source equations once per member. The key only
filters comparisons; the proposition remains full polynomial equality. -/
def allImpliedDecidable (cs ps : List (Polynomial F)) (replacement : Nat → Polynomial F) :
    Decidable (∀ p ∈ ps, Implied cs (p.subst replacement)) :=
  allImpliedDecidableFast cs ps replacement (fun v => (replacement v).simplify) (fun _ => rfl)

/-- Whether any physical slot for member `m` compacts more than one logical lookup. -/
def Member.hasCompacted (m : Member F) : Bool :=
  (List.range m.numLookups).any fun i => (m.bucket (m.slotIndex i)).length > 1

/-- Check one intra-chip compacted slot (`(m.bucket s).length > 1`) for logical
lookup `idx` on payload positions `2 .. minLen - 1`. -/
def Member.CompactedSlotCheck (ctx : ExclCtx F) (g : Layout F) (m : Member F)
    (left right : Nat → Polynomial F) (idx : Nat) (minLen : Nat) : Prop :=
  let s := m.slotIndex idx
  let B := m.bucket s
  let slot := g.slot s
  ((rename m.columns (m.rawPayloadAt idx).1).subst left).Identical ((m.rawPayloadAt idx).1.subst right) ∧
  (∀ k ∈ B, ctx.isBool (m.rawPayloadAt k).1 = true) ∧
  ctx.allPairwiseExcl (B.map fun k => (m.rawPayloadAt k).1) = true ∧
  minLen ≤ slot.args.length ∧
  ∀ w ∈ List.range minLen, 2 ≤ w →
    ((word slot.args w).subst left).Identical
      ((sum (B.map fun k => ctx.gatedWord (m.rawPayloadAt k).1 (word (m.rawPayloadAt k).2 w))).subst right)

instance (ctx : ExclCtx F) (g : Layout F) (m : Member F)
    (left right : Nat → Polynomial F) (idx : Nat) (minLen : Nat) :
    Decidable (m.CompactedSlotCheck ctx g left right idx minLen) := by
  unfold Member.CompactedSlotCheck
  infer_instance

/-- Decidable payload check supporting both uncompacted (exact `Identical`) and
`C2`-compacted (mutually-exclusive `gatedWord` superposition) slots. -/
def Member.PayloadCheckWith (ctx : ExclCtx F) (g : Layout F) (m : Member F)
    (left right : Nat → Polynomial F) : Prop :=
  let source := ofChip m.origin
  mapMessage Polynomial.simplify (mapMessage (Polynomial.subst left) (decodeMessage source.root g.receive)) =
    mapMessage Polynomial.simplify (mapMessage (Polynomial.subst right) source.root) ∧
  (∀ entry ∈ source.calls.zipIdx,
    let ((origEnable, call), i) := entry
    let s := m.slotIndex i
    let slot := g.slot s
    if (m.bucket s).length ≤ 1 then
      (slot.enable.subst left).Identical (origEnable.subst right) ∧
      mapMessage Polynomial.simplify (mapMessage (Polynomial.subst left) (decodeMessage call slot.args)) =
        mapMessage Polynomial.simplify (mapMessage (Polynomial.subst right) call)
    else
      m.CompactedSlotCheck ctx g left right i
        (2 + (call.args.flatMap WireValue.words).length + call.result.words.length)) ∧
  (∀ entry ∈ source.cells.zipIdx,
    let ((origEnable, addr, value), i) := entry
    let idx := source.calls.length + i
    let s := m.slotIndex idx
    let slot := g.slot s
    if (m.bucket s).length ≤ 1 then
      (slot.enable.subst left).Identical (origEnable.subst right) ∧
      ((word slot.args 2).subst left).Identical (addr.subst right) ∧
      (WireValue.mk value.type ((slot.args.drop 3).take value.words.length)).map
          (Polynomial.simplify ∘ Polynomial.subst left) =
        value.map (Polynomial.simplify ∘ Polynomial.subst right)
    else
      m.CompactedSlotCheck ctx g left right idx (3 + value.words.length))

instance (ctx : ExclCtx F) (g : Layout F) (m : Member F)
    (left right : Nat → Polynomial F) :
    Decidable (m.PayloadCheckWith ctx g left right) := by
  unfold Member.PayloadCheckWith
  infer_instance

def Member.PayloadCheck (g : Layout F) (m : Member F) (left right : Nat → Polynomial F) : Prop :=
  if m.hasCompacted then
    m.PayloadCheckWith (ExclCtx.ofConstraints m.origin.constraints) g left right
  else
    ((g.view m).subst left).Identical ((ofChip m.origin).subst right)

instance (g : Layout F) (m : Member F) (left right : Nat → Polynomial F) :
    Decidable (m.PayloadCheck g left right) := by
  unfold Member.PayloadCheck
  split <;> infer_instance

private theorem mapMessage_denote_of_simplify {m₁ m₂ : Message (Polynomial F)}
    {left right : Nat → Polynomial F}
    (h : mapMessage Polynomial.simplify (mapMessage (Polynomial.subst left) m₁) =
         mapMessage Polynomial.simplify (mapMessage (Polynomial.subst right) m₂)) (a : Nat → F) :
    mapMessage (fun p => p.denote (fun v => (left v).denote a)) m₁ =
      mapMessage (fun p => p.denote (fun v => (right v).denote a)) m₂ := by
  have hd := congrArg (mapMessage (fun p => p.denote a)) h
  simpa [mapMessage_map, Function.comp_def, Polynomial.denote_simplify, Polynomial.denote_subst] using hd

private theorem wireValue_denote_of_simplify {v₁ v₂ : WireValue (Polynomial F)}
    {left right : Nat → Polynomial F}
    (h : v₁.map (Polynomial.simplify ∘ Polynomial.subst left) =
         v₂.map (Polynomial.simplify ∘ Polynomial.subst right)) (a : Nat → F) :
    v₁.map (fun p => p.denote (fun v => (left v).denote a)) =
      v₂.map (fun p => p.denote (fun v => (right v).denote a)) := by
  have hd := congrArg (WireValue.map (fun p => p.denote a)) h
  simpa [WireValue.map_map, Function.comp_def, Polynomial.denote_simplify, Polynomial.denote_subst] using hd

private theorem compactedSlot_eval {ctx : ExclCtx F} {g : Layout F} {m : Member F}
    {left right : Nat → Polynomial F} {idx minLen : Nat}
    (hctx : ctx.Valid m.origin.constraints)
    (hidx : idx < m.numLookups)
    (hcheck : m.CompactedSlotCheck ctx g left right idx minLen)
    {a : Nat → F} (origCons : Satisfies m.origin.constraints (fun v => (right v).denote a)) :
    let a' := fun v => (left v).denote a
    let b := fun v => (right v).denote a
    (rename m.columns (m.rawPayloadAt idx).1).denote a' = (m.rawPayloadAt idx).1.denote b ∧
    ((m.rawPayloadAt idx).1.denote b = 1 →
      ∀ w, 2 ≤ w → w < minLen →
        (word (g.slot (m.slotIndex idx)).args w).denote a' = (word (m.rawPayloadAt idx).2 w).denote b) := by
  obtain ⟨hen, hbool, hexcl, _, hwords⟩ := hcheck
  set a' := fun v => (left v).denote a
  set b := fun v => (right v).denote a
  have henEq : (rename m.columns (m.rawPayloadAt idx).1).denote a' = (m.rawPayloadAt idx).1.denote b := by
    simpa [a', b, Polynomial.denote_subst] using hen.denote a
  refine ⟨henEq, fun h1 w hw2 hwlt => ?_⟩
  have hmem : idx ∈ m.bucket (m.slotIndex idx) := by
    simp [Member.bucket, bucketOf, Member.slotIndex, List.mem_filter, List.mem_range, hidx]
  have hwId := (hwords w (List.mem_range.mpr hwlt) hw2).denote a
  simp only [Polynomial.denote_subst] at hwId
  rcases ctx.allPairwiseExcl_cases hctx hbool hexcl origCons with ⟨hall0, _, _⟩ | ⟨k0, hk0mem, hk01, hrest0, _, hgate1⟩
  · have := hall0 idx hmem
    rw [h1] at this
    exact absurd this one_ne_zero
  · have hk0eq : k0 = idx := by
      by_contra hne
      have := hrest0 idx hmem (Ne.symm hne)
      rw [h1] at this
      exact one_ne_zero this
    subst hk0eq
    have hg := hgate1 (fun k => word (m.rawPayloadAt k).2 w)
    exact hwId.trans hg

private theorem mem_zipIdx_of_lt {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) :
    (xs[i]'hi, i) ∈ xs.zipIdx := by
  have hlen : i < xs.zipIdx.length := by simpa using hi
  have hget : xs.zipIdx[i]'hlen = (xs[i]'hi, i) := by simp
  rw [← hget]
  exact List.getElem_mem hlen

theorem Member.PayloadCheck.sound {g : Layout F} {m : Member F}
    {left right : Nat → Polynomial F}
    (h : m.PayloadCheck g left right) (a : Nat → F)
    (origCons : Satisfies m.origin.constraints (fun v => (right v).denote a)) :
    ((g.view m).denote (fun v => (left v).denote a)).ActiveEquiv
      ((ofChip m.origin).denote (fun v => (right v).denote a)) := by
  unfold Member.PayloadCheck at h
  split at h
  · set ctx := ExclCtx.ofConstraints m.origin.constraints
    have hctx : ctx.Valid m.origin.constraints := ExclCtx.ofConstraints_valid _
    set a' := fun v => (left v).denote a
    set b := fun v => (right v).denote a
    obtain ⟨hroot, hcalls, hcells⟩ := h
    refine ⟨mapMessage_denote_of_simplify hroot a, ?_, ?_⟩
    · apply List.forall₂_iff_get.mpr
      refine ⟨by simp [Layout.view, Payload.denote, Payload.map, ofChip], ?_⟩
      intro i hi1 hi2
      have hi : i < m.origin.sends.length := by
        simpa [Payload.denote, Payload.map, ofChip] using hi2
      have hmem : (((ofChip m.origin).calls[i]'(by simpa [ofChip] using hi)), i) ∈
          (ofChip m.origin).calls.zipIdx :=
        mem_zipIdx_of_lt (ofChip m.origin).calls (by simpa [ofChip] using hi)
      have hci := hcalls _ hmem
      set sObj := m.origin.sends[i]'hi
      set call : Message (Polynomial F) := ⟨sObj.channel, sObj.args, sObj.result.map .var⟩
      set s := m.slotIndex i
      set slot := g.slot s
      simp only [ofChip, List.getElem_map] at hci
      simp only [Layout.view, Payload.denote, Payload.map, ofChip, List.get_eq_getElem,
        List.getElem_map, List.getElem_zipIdx, zero_add]
      change (if (m.bucket s).length ≤ 1 then slot.enable else rename m.columns sObj.enable).denote a' =
          sObj.enable.denote b ∧
        ((if (m.bucket s).length ≤ 1 then slot.enable else rename m.columns sObj.enable).denote a' = 1 →
          mapMessage (fun p => p.denote a') (decodeMessage call slot.args) =
            mapMessage (fun p => p.denote b) call)
      by_cases hle : (m.bucket s).length ≤ 1
      · have hci' : (Polynomial.subst left slot.enable).Identical (Polynomial.subst right sObj.enable) ∧
            mapMessage Polynomial.simplify (mapMessage (Polynomial.subst left) (decodeMessage call slot.args)) =
              mapMessage Polynomial.simplify (mapMessage (Polynomial.subst right) call) := by
          simpa only [s, slot, sObj, call, hle, ↓reduceIte] using hci
        simp only [hle, ↓reduceIte]
        refine ⟨?_, fun _ => mapMessage_denote_of_simplify hci'.2 a⟩
        simpa [a', b, Polynomial.denote_subst] using hci'.1.denote a
      · have hci' : m.CompactedSlotCheck ctx g left right i
            (2 + (call.args.flatMap WireValue.words).length + call.result.words.length) := by
          simpa only [s, slot, sObj, call, hle, ↓reduceIte] using hci
        simp only [hle, ↓reduceIte]
        have hidx : i < m.numLookups := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
        have hraw : m.rawPayloadAt i =
            (sObj.enable, [.const 0, .const 0] ++ sObj.args.flatMap WireValue.words ++ sObj.result.words.map .var) := by
          simp [Member.rawPayloadAt, hi, sObj]
        obtain ⟨henEq, hwordsEq⟩ := compactedSlot_eval hctx hidx hci' origCons
        rw [hraw] at henEq hwordsEq
        dsimp only at henEq hwordsEq
        refine ⟨henEq, fun hen1 => ?_⟩
        rw [henEq] at hen1
        rw [mapMessage_decodeMessage]
        have hminLen : 2 + (call.args.flatMap WireValue.words).length + call.result.words.length ≤ slot.args.length :=
          hci'.2.2.2.1
        refine decodeMessage_of_prefix call (mapMessage (fun p => p.denote b) call) rfl
          (by simp [mapMessage, List.map_map, Function.comp_def, Erasure.shape, WireValue.map])
          (by simp [mapMessage, List.flatMap_map, WireValue.map, List.length_flatMap])
          rfl
          (by simp [mapMessage, WireValue.map])
          (slot.args.map fun p => p.denote a')
          (by
            simp only [List.length_map, List.length_append, mapMessage, List.flatMap_map,
              WireValue.map, List.length_flatMap, List.map_map]
            simpa [call, Nat.add_assoc] using hminLen)
          (fun j hj => ?_)
        have hwlt : 2 + j < 2 + (call.args.flatMap WireValue.words).length + call.result.words.length := by
          simp only [List.length_append, mapMessage, List.flatMap_map, WireValue.map,
            List.length_flatMap, List.map_map, List.length_map] at hj ⊢
          omega
        have hweq : (word slot.args (2 + j)).denote a' =
            (word ([.const (0 : F), .const 0] ++ sObj.args.flatMap WireValue.words ++
              sObj.result.words.map .var) (2 + j)).denote b :=
          hwordsEq hen1 (2 + j) (by omega) hwlt
        have hslotLt : 2 + j < slot.args.length := Nat.lt_of_lt_of_le hwlt hminLen
        have hlhs : (word slot.args (2 + j)).denote a' = (slot.args[2 + j]'hslotLt).denote a' := by
          simp [word, hslotLt]
        have hpay : ((call.args.flatMap WireValue.words ++ call.result.words).map fun p => p.denote b) =
            ((mapMessage (fun p => p.denote b) call).args.flatMap WireValue.words ++
              (mapMessage (fun p => p.denote b) call).result.words) := by
          simp [mapMessage, List.map_append, List.flatMap_map, List.map_flatMap, WireValue.map]
        have hrawLt : 2 + j < ([Polynomial.const (0 : F), Polynomial.const 0] ++
            sObj.args.flatMap WireValue.words ++ sObj.result.words.map Polynomial.var).length := by
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
          simpa [call, Nat.add_assoc] using hwlt
        have hrhs : (word ([.const (0 : F), .const 0] ++ sObj.args.flatMap WireValue.words ++
            sObj.result.words.map .var) (2 + j)).denote b =
            ((mapMessage (fun p => p.denote b) call).args.flatMap WireValue.words ++
              (mapMessage (fun p => p.denote b) call).result.words)[j]'hj := by
          simp only [word, List.getElem?_eq_getElem hrawLt, Option.getD_some]
          have hget2 : (([Polynomial.const (0 : F), Polynomial.const 0] ++
              (sObj.args.flatMap WireValue.words ++ sObj.result.words.map Polynomial.var)) :
              List (Polynomial F))[2 + j]'(by rw [← List.append_assoc]; exact hrawLt) =
              (call.args.flatMap WireValue.words ++ call.result.words)[j]'(by
                simp only [List.length_append, List.length_map, call] at hwlt ⊢; omega) := by
            rw [List.getElem_append_right (by simp)]
            simp [call]
          have hget2' : ([.const (0 : F), .const 0] ++ sObj.args.flatMap WireValue.words ++
              sObj.result.words.map .var)[2 + j]'hrawLt =
              (call.args.flatMap WireValue.words ++ call.result.words)[j]'(by
                simp only [List.length_append, List.length_map, call] at hwlt ⊢; omega) := by
            simpa [List.append_assoc] using hget2
          rw [hget2']
          have hmapGet := List.getElem_map (f := fun p : Polynomial F => p.denote b)
            (l := call.args.flatMap WireValue.words ++ call.result.words) (i := j)
            (h := by simp only [List.length_append, List.length_map, call] at hwlt ⊢; omega)
          rw [← hmapGet]
          congr 1
        simp only [List.getElem_map]
        rw [← hlhs, hweq, hrhs]
    · apply List.forall₂_iff_get.mpr
      refine ⟨by simp [Layout.view, Payload.denote, Payload.map, ofChip], ?_⟩
      intro i hi1 hi2
      have hi : i < m.origin.memory.length := by
        simpa [Payload.denote, Payload.map, ofChip] using hi2
      have hmem : (((ofChip m.origin).cells[i]'(by simpa [ofChip] using hi)), i) ∈
          (ofChip m.origin).cells.zipIdx :=
        mem_zipIdx_of_lt (ofChip m.origin).cells (by simpa [ofChip] using hi)
      have hci := hcells _ hmem
      set memObj := m.origin.memory[i]'hi
      set idx := m.origin.sends.length + i
      set s := m.slotIndex idx
      set slot := g.slot s
      simp only [ofChip, List.getElem_map, List.length_map] at hci
      simp only [Layout.view, Payload.denote, Payload.map, ofChip, List.get_eq_getElem,
        List.getElem_map, List.getElem_zipIdx, zero_add, List.length_map]
      change (if (m.bucket s).length ≤ 1 then slot.enable else rename m.columns memObj.enable).denote a' =
          memObj.enable.denote b ∧
        ((if (m.bucket s).length ≤ 1 then slot.enable else rename m.columns memObj.enable).denote a' = 1 →
          (word slot.args 2).denote a' = memObj.address.denote b ∧
          WireValue.map (fun p => p.denote a') ⟨memObj.value.type, (slot.args.drop 3).take memObj.value.words.length⟩ =
            WireValue.map (fun p => p.denote b) memObj.value)
      by_cases hle : (m.bucket s).length ≤ 1
      · have hci' : (Polynomial.subst left slot.enable).Identical (Polynomial.subst right memObj.enable) ∧
            (Polynomial.subst left (word slot.args 2)).Identical (Polynomial.subst right memObj.address) ∧
            (WireValue.mk memObj.value.type ((slot.args.drop 3).take memObj.value.words.length)).map
                (Polynomial.simplify ∘ Polynomial.subst left) =
              memObj.value.map (Polynomial.simplify ∘ Polynomial.subst right) := by
          simpa only [idx, s, slot, memObj, hle, ↓reduceIte] using hci
        simp only [hle, ↓reduceIte]
        refine ⟨?_, fun _ => ⟨?_, wireValue_denote_of_simplify hci'.2.2 a⟩⟩
        · simpa [a', b, Polynomial.denote_subst] using hci'.1.denote a
        · simpa [a', b, Polynomial.denote_subst] using hci'.2.1.denote a
      · have hci' : m.CompactedSlotCheck ctx g left right idx (3 + memObj.value.words.length) := by
          simpa only [idx, s, slot, memObj, hle, ↓reduceIte] using hci
        simp only [hle, ↓reduceIte]
        have hidx : idx < m.numLookups := by simp [idx, Member.numLookups, hi]
        have hnotSend : ¬ idx < m.origin.sends.length := by simp [idx]
        have hsub : idx - m.origin.sends.length = i := Nat.add_sub_cancel_left _ _
        have hraw : m.rawPayloadAt idx =
            (memObj.enable, [.const 0, .const 0, memObj.address] ++ memObj.value.words) := by
          unfold Member.rawPayloadAt
          rw [dif_neg hnotSend, dif_pos (by omega)]
          simp [hsub, memObj]
        obtain ⟨henEq, hwordsEq⟩ := compactedSlot_eval hctx hidx hci' origCons
        rw [hraw] at henEq hwordsEq
        dsimp only at henEq hwordsEq
        refine ⟨henEq, fun hen1 => ?_⟩
        rw [henEq] at hen1
        have hminLen : 3 + memObj.value.words.length ≤ slot.args.length := hci'.2.2.2.1
        constructor
        · have h2 : (word slot.args 2).denote a' =
              (word ([.const (0 : F), .const 0, memObj.address] ++ memObj.value.words) 2).denote b :=
            hwordsEq hen1 2 (le_refl 2) (by omega)
          simpa [word] using h2
        · cases hval : memObj.value with
          | mk vty vwords =>
              rw [hval] at hminLen hwordsEq
              dsimp only at hminLen hwordsEq
              simp only [WireValue.map, WireValue.mk.injEq, true_and]
              apply List.ext_getElem
              · simp only [List.length_map, List.length_take, List.length_drop]
                omega
              · intro j hj1 hj2
                have hjlt : j < vwords.length := by simpa using hj2
                have hw : (word slot.args (3 + j)).denote a' =
                    (word ([.const (0 : F), .const 0, memObj.address] ++ vwords) (3 + j)).denote b :=
                  hwordsEq hen1 (3 + j) (by omega) (by omega)
                have hslotLt : 3 + j < slot.args.length := by omega
                have hrawLt : 3 + j < ([.const (0 : F), .const 0, memObj.address] ++ vwords).length := by
                  simp; omega
                simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
                simp only [word, List.getElem?_eq_getElem hslotLt, List.getElem?_eq_getElem hrawLt,
                  Option.getD_some] at hw
                have hget : ([.const (0 : F), .const 0, memObj.address] ++ vwords)[3 + j]'hrawLt =
                    vwords[j]'hjlt := by
                  rw [List.getElem_append_right (by simp)]
                  simp
                rw [hget] at hw
                exact hw
  · exact Payload.ActiveEquiv.of_eq (by simpa only [Payload.denote_subst] using h.denote a)

/-- Finite checks over actual output expressions and actual constraints.
All conditions are decidable polynomial/structural comparisons. -/
structure Certificate (sources : List (Chip F)) (g : Layout F) : Prop where
  sources_eq : g.members.map Member.origin = sources
  shapes : ∀ m ∈ g.members, m.Shape
  names : ∀ m ∈ g.members, m.name = m.origin.name
  formed : ∀ m ∈ g.members, m.origin.wellFormed = true
  unique : ∀ m ∈ g.members, ∀ n ∈ g.members, m.selector = n.selector → m = n
  project_payload : ∀ m ∈ g.members,
    m.PayloadCheck g (g.back (some m.selector)) m.project
  extend_payload : ∀ m ∈ g.members,
    m.PayloadCheck g m.embedding (fun v => .var v)
  extend_constraints : ∀ m ∈ g.members, ∀ p ∈ g.coreConstraints,
    Implied m.origin.constraints (p.subst m.embedding)
  shared_bools : ∀ m ∈ g.members, ∀ c ∈ g.sharedBoolCols,
    (m.embedding c).Identical (.const 0) ∨
      (ExclCtx.ofConstraints m.origin.constraints).isBool (m.embedding c).simplify = true
  extend_selectors : ∀ m ∈ g.members, ∀ n ∈ g.members,
    (m.embedding n.selector).Identical (.const (selected (some m.selector) n))
  extend_activation : ∀ m ∈ g.members,
    (g.activation.subst m.embedding).Identical (.const 1)
  zero_constraints : Satisfies g.constraints (fun _ => 0)

def compactedSlotCheckDecidableFast (ctx : ExclCtx F) (g : Layout F) (m : Member F)
    (left right leftF rightF : Nat → Polynomial F)
    (hleft : ∀ v, leftF v = (left v).simplify) (hright : ∀ v, rightF v = (right v).simplify)
    (idx minLen : Nat) :
    Decidable (m.CompactedSlotCheck ctx g left right idx minLen) := by
  let s := m.slotIndex idx
  let B := m.bucket s
  let slot := g.slot s
  apply decidable_of_iff (
    substSimpPre leftF (rename m.columns (m.rawPayloadAt idx).1) = substSimpPre rightF (m.rawPayloadAt idx).1 ∧
    (∀ k ∈ B, ctx.isBool (m.rawPayloadAt k).1 = true) ∧
    ctx.allPairwiseExcl (B.map fun k => (m.rawPayloadAt k).1) = true ∧
    minLen ≤ slot.args.length ∧
    ∀ w ∈ List.range minLen, 2 ≤ w →
      substSimpPre leftF (word slot.args w) =
        substSimpPre rightF (sum (B.map fun k => ctx.gatedWord (m.rawPayloadAt k).1 (word (m.rawPayloadAt k).2 w))))
  unfold Member.CompactedSlotCheck
  simp only [s, B, slot, substSimpPre_eq_identical hleft hright]

def payloadCheckWithDecidableFast (ctx : ExclCtx F) (g : Layout F) (m : Member F)
    (left right leftF rightF : Nat → Polynomial F)
    (hleft : ∀ v, leftF v = (left v).simplify) (hright : ∀ v, rightF v = (right v).simplify) :
    Decidable (m.PayloadCheckWith ctx g left right) := by
  let source := ofChip m.origin
  letI (idx minLen : Nat) : Decidable (m.CompactedSlotCheck ctx g left right idx minLen) :=
    compactedSlotCheckDecidableFast ctx g m left right leftF rightF hleft hright idx minLen
  letI (entry : (Polynomial F × Message (Polynomial F)) × Nat) : Decidable (
      let ((origEnable, call), i) := entry
      let s := m.slotIndex i
      let slot := g.slot s
      if (m.bucket s).length ≤ 1 then
        substSimpPre leftF slot.enable = substSimpPre rightF origEnable ∧
        mapMessage (substSimpPre leftF) (decodeMessage call slot.args) =
          mapMessage (substSimpPre rightF) call
      else
        m.CompactedSlotCheck ctx g left right i
          (2 + (call.args.flatMap WireValue.words).length + call.result.words.length)) := by
    dsimp only; split <;> infer_instance
  letI (entry : (Polynomial F × Polynomial F × WireValue (Polynomial F)) × Nat) : Decidable (
      let ((origEnable, addr, value), i) := entry
      let idx := source.calls.length + i
      let s := m.slotIndex idx
      let slot := g.slot s
      if (m.bucket s).length ≤ 1 then
        substSimpPre leftF slot.enable = substSimpPre rightF origEnable ∧
        substSimpPre leftF (word slot.args 2) = substSimpPre rightF addr ∧
        (WireValue.mk value.type ((slot.args.drop 3).take value.words.length)).map (substSimpPre leftF) =
          value.map (substSimpPre rightF)
      else
        m.CompactedSlotCheck ctx g left right idx (3 + value.words.length)) := by
    dsimp only; split <;> infer_instance
  apply decidable_of_iff (
    mapMessage (substSimpPre leftF) (decodeMessage source.root g.receive) =
      mapMessage (substSimpPre rightF) source.root ∧
    (∀ entry ∈ source.calls.zipIdx,
      let ((origEnable, call), i) := entry
      let s := m.slotIndex i
      let slot := g.slot s
      if (m.bucket s).length ≤ 1 then
        substSimpPre leftF slot.enable = substSimpPre rightF origEnable ∧
        mapMessage (substSimpPre leftF) (decodeMessage call slot.args) =
          mapMessage (substSimpPre rightF) call
      else
        m.CompactedSlotCheck ctx g left right i
          (2 + (call.args.flatMap WireValue.words).length + call.result.words.length)) ∧
    (∀ entry ∈ source.cells.zipIdx,
      let ((origEnable, addr, value), i) := entry
      let idx := source.calls.length + i
      let s := m.slotIndex idx
      let slot := g.slot s
      if (m.bucket s).length ≤ 1 then
        substSimpPre leftF slot.enable = substSimpPre rightF origEnable ∧
        substSimpPre leftF (word slot.args 2) = substSimpPre rightF addr ∧
        (WireValue.mk value.type ((slot.args.drop 3).take value.words.length)).map (substSimpPre leftF) =
          value.map (substSimpPre rightF)
      else
        m.CompactedSlotCheck ctx g left right idx (3 + value.words.length)))
  unfold Member.PayloadCheckWith
  simp only [source, substSimpPre_eq_identical hleft hright,
    substSimpPre_mapMessage hleft, substSimpPre_mapMessage hright,
    substSimpPre_wireValue hleft, substSimpPre_wireValue hright]

def payloadCheckDecidableFast (g : Layout F) (m : Member F)
    (left right leftF rightF : Nat → Polynomial F)
    (hleft : ∀ v, leftF v = (left v).simplify) (hright : ∀ v, rightF v = (right v).simplify)
    (ctxOpt : Option (ExclCtx F) := none)
    (hctx : ∀ c, ctxOpt = some c → c = ExclCtx.ofConstraints m.origin.constraints := by intro _ h; cases h) :
    Decidable (m.PayloadCheck g left right) := by
  unfold Member.PayloadCheck
  split
  · match ctxOpt, hctx with
    | some ctx, hctx =>
        rw [← hctx ctx rfl]
        exact payloadCheckWithDecidableFast ctx g m left right leftF rightF hleft hright
    | none, _ =>
        exact payloadCheckWithDecidableFast (ExclCtx.ofConstraints m.origin.constraints)
          g m left right leftF rightF hleft hright
  · exact decidable_of_iff
      ((g.view m).map (substSimpPre leftF) = (ofChip m.origin).map (substSimpPre rightF))
      (substSimpPre_payload_identical hleft hright (g.view m) (ofChip m.origin)).symm

instance (sources : List (Chip F)) (g : Layout F) : Decidable (Certificate sources g) := by
  let gcs := g.coreConstraints
  let gcsAll := g.constraints
  let hasSharedBools := !g.sharedBoolCols.isEmpty
  letI (m : Member F) : Decidable (
      m.Shape ∧
      m.name = m.origin.name ∧
      m.origin.wellFormed = true ∧
      (∀ n ∈ g.members, m.selector = n.selector → m = n) ∧
      m.PayloadCheck g (g.back (some m.selector)) m.project ∧
      m.PayloadCheck g m.embedding (fun v => .var v) ∧
      (∀ p ∈ gcs, Implied m.origin.constraints (p.subst m.embedding)) ∧
      (∀ c ∈ g.sharedBoolCols,
        (m.embedding c).Identical (.const 0) ∨
          (ExclCtx.ofConstraints m.origin.constraints).isBool (m.embedding c).simplify = true) ∧
      (∀ n ∈ g.members, (m.embedding n.selector).Identical (.const (selected (some m.selector) n))) ∧
      (g.activation.subst m.embedding).Identical (.const 1)) := by
    let backMap := g.backSimpMap (some m.selector)
    let backF : Nat → Polynomial F := fun v => backMap.getD v (.var v)
    let embTbl := m.embeddingSimpTable
    let embF : Nat → Polynomial F := fun v => embTbl.eval v
    let projF : Nat → Polynomial F := m.project
    let idF : Nat → Polynomial F := fun v => .var v
    let ctxOpt : Option (ExclCtx F) :=
      if m.hasCompacted || hasSharedBools then some (ExclCtx.ofConstraints m.origin.constraints) else none
    have hctx : ∀ c, ctxOpt = some c → c = ExclCtx.ofConstraints m.origin.constraints := by
      intro c hc
      dsimp only [ctxOpt] at hc
      split at hc
      · injection hc with hc; exact hc.symm
      · cases hc
    letI : Decidable (m.PayloadCheck g (g.back (some m.selector)) m.project) :=
      payloadCheckDecidableFast g m (g.back (some m.selector)) m.project backF projF
        (g.backSimpMap_eq (some m.selector)) (fun _ => rfl) ctxOpt hctx
    letI : Decidable (m.PayloadCheck g m.embedding (fun v => .var v)) :=
      payloadCheckDecidableFast g m m.embedding idF embF idF m.embeddingSimpTable_eq (fun _ => rfl) ctxOpt hctx
    letI : Decidable (∀ p ∈ gcs, Implied m.origin.constraints (p.subst m.embedding)) :=
      allImpliedDecidableFast m.origin.constraints gcs m.embedding embF m.embeddingSimpTable_eq
    letI : Decidable (∀ c ∈ g.sharedBoolCols,
        (m.embedding c).Identical (.const 0) ∨
          (ExclCtx.ofConstraints m.origin.constraints).isBool (m.embedding c).simplify = true) := by
      cases hco : ctxOpt with
      | some ctx =>
          have hceq : ctx = ExclCtx.ofConstraints m.origin.constraints := hctx ctx hco
          apply decidable_of_iff (g.sharedBoolCols.all (fun c =>
            let ec := embF c
            decide (ec = .const 0) || ctx.isBool ec) = true)
          simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, embF, embTbl,
            Polynomial.Identical, Polynomial.normalForm, m.embeddingSimpTable_eq, Polynomial.simplify, hceq]
      | none =>
          have hempty : g.sharedBoolCols = [] := by
            dsimp only [ctxOpt, hasSharedBools] at hco
            cases hsb : g.sharedBoolCols.isEmpty with
            | false => simp [hsb] at hco
            | true => exact List.isEmpty_iff.mp hsb
          exact isTrue (by simp [hempty])
    letI (n : Member F) : Decidable ((m.embedding n.selector).Identical (.const (selected (some m.selector) n))) :=
      decidable_of_iff (embF n.selector = .const (selected (some m.selector) n)) (by
        simp only [embF, embTbl, Polynomial.Identical, Polynomial.normalForm, m.embeddingSimpTable_eq, Polynomial.simplify])
    letI : Decidable ((g.activation.subst m.embedding).Identical (.const 1)) :=
      decidable_of_iff (substSimpPre embF g.activation = .const 1) (by
        simp only [embF, embTbl, Polynomial.Identical, Polynomial.normalForm, substSimpPre_eq m.embeddingSimpTable_eq, Polynomial.simplify])
    infer_instance
  letI : Decidable (Satisfies gcsAll (fun _ => (0 : F))) := by
    unfold Satisfies Scalar.Circuit.Satisfies
    infer_instance
  apply decidable_of_iff ((g.members.map Member.origin = sources) ∧
    (∀ m ∈ g.members,
      m.Shape ∧
      m.name = m.origin.name ∧
      m.origin.wellFormed = true ∧
      (∀ n ∈ g.members, m.selector = n.selector → m = n) ∧
      m.PayloadCheck g (g.back (some m.selector)) m.project ∧
      m.PayloadCheck g m.embedding (fun v => .var v) ∧
      (∀ p ∈ gcs, Implied m.origin.constraints (p.subst m.embedding)) ∧
      (∀ c ∈ g.sharedBoolCols,
        (m.embedding c).Identical (.const 0) ∨
          (ExclCtx.ofConstraints m.origin.constraints).isBool (m.embedding c).simplify = true) ∧
      (∀ n ∈ g.members, (m.embedding n.selector).Identical (.const (selected (some m.selector) n))) ∧
      (g.activation.subst m.embedding).Identical (.const 1)) ∧
    Satisfies gcsAll (fun _ => 0))
  constructor
  · rintro ⟨h0, hm, h10⟩
    exact ⟨h0,
      fun m h => (hm m h).1,
      fun m h => (hm m h).2.1,
      fun m h => (hm m h).2.2.1,
      fun m h => (hm m h).2.2.2.1,
      fun m h => (hm m h).2.2.2.2.1,
      fun m h => (hm m h).2.2.2.2.2.1,
      fun m h => (hm m h).2.2.2.2.2.2.1,
      fun m h => (hm m h).2.2.2.2.2.2.2.1,
      fun m h => (hm m h).2.2.2.2.2.2.2.2.1,
      fun m h => (hm m h).2.2.2.2.2.2.2.2.2,
      h10⟩
  · intro h
    exact ⟨h.sources_eq, fun m hm =>
      ⟨h.shapes m hm, h.names m hm, h.formed m hm, h.unique m hm,
       h.project_payload m hm, h.extend_payload m hm, h.extend_constraints m hm,
       h.shared_bools m hm, h.extend_selectors m hm, h.extend_activation m hm⟩,
      h.zero_constraints⟩

namespace Certificate
variable {sources : List (Chip F)} {g : Layout F}

theorem payload_project (checked : Certificate sources g) (m : Member F) (hm : m ∈ g.members)
    (a : Nat → F) (valid : Satisfies g.constraints a)
    (selectors : ∀ n ∈ g.members, a n.selector = selected (some m.selector) n)
    (origCons : Satisfies m.origin.constraints (fun v => a (m.columns[v]?.getD 0))) :
    ((g.view m).denote a).ActiveEquiv ((ofChip m.origin).denote (fun v => a (m.columns[v]?.getD 0))) := by
  have back := g.back_sound checked.shapes a valid (some m.selector) selectors
  have same := (checked.project_payload m hm).sound a (by simpa [Member.project, Scalar.Circuit.ArithExpr.denote] using origCons)
  simpa only [back, Member.project, Scalar.Circuit.ArithExpr.denote] using same

theorem payload_extend (checked : Certificate sources g) (m : Member F) (hm : m ∈ g.members)
    (a : Nat → F) (origCons : Satisfies m.origin.constraints a) :
    ((g.view m).denote (fun v => (m.embedding v).denote a)).ActiveEquiv ((ofChip m.origin).denote a) := by
  simpa only [Scalar.Circuit.ArithExpr.denote] using
    (checked.extend_payload m hm).sound a (by simpa [Scalar.Circuit.ArithExpr.denote] using origCons)

theorem project_valid (checked : Certificate sources g) (m : Member F) (hm : m ∈ g.members)
    (a : Nat → F) (valid : g.ValidRow rom a) (active : a m.selector = 1) :
    m.origin.ValidAssignment rom (fun v => a (m.columns[v]?.getD 0)) ∧
      ((g.view m).denote a).ActiveEquiv ((ofChip m.origin).denote (fun v => a (m.columns[v]?.getD 0))) := by
  obtain ⟨n, hn, _, selectors⟩ := g.select checked.shapes a valid.1 valid.2.1
  have sameSelector : n.selector = m.selector := by
    have h := selectors m hm
    by_contra hne
    simp [selected, hne, active] at h
  have same := checked.unique n hn m hm sameSelector
  subst n
  let b := fun v : Nat => a (m.columns[v]?.getD 0)
  have on : b m.sourceSelector = 1 := by simpa [b, ← (checked.shapes m hm).1] using active
  have origCons : Satisfies m.origin.constraints b :=
    g.selected_origin_constraints m hm a valid.1 on
  have payload := checked.payload_project m hm a valid.1 selectors origCons
  have memory := valid.2.2 m hm active
  rw [payload.memoryValid_iff rom, ofChip_memory] at memory
  exact ⟨⟨origCons, memory⟩, payload⟩

theorem extend_valid (checked : Certificate sources g) (m : Member F) (hm : m ∈ g.members)
    (a : Nat → F) (valid : m.origin.ValidAssignment rom a) :
    g.ValidRow rom (fun v => (m.embedding v).denote a) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [g.constraints_iff]
    intro p hp
    rcases List.mem_append.mp hp with hcore | hbool
    · have hcs : Satisfies g.coreConstraints (fun v => (m.embedding v).denote a) := by
        intro q hq
        have h := (checked.extend_constraints m hm q hq).sound a valid.1
        simpa only [Polynomial.denote_subst] using h
      exact (g.coreConstraints_iff _).mp hcs p hcore
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hbool
      simp only [sharedBoolConstraint, Scalar.Circuit.ArithExpr.denote]
      rcases checked.shared_bools m hm c hc with h0 | hb
      · have hz : (m.embedding c).denote a = 0 := by
          simpa [Scalar.Circuit.ArithExpr.denote] using h0.denote a
        simp [hz]
      · have h01 := (ExclCtx.ofConstraints m.origin.constraints).isBool_sound
          (ExclCtx.ofConstraints_valid _) hb valid.1
        simp only [Polynomial.denote_simplify] at h01
        rcases h01 with h0 | h1
        · simp [h0]
        · simp [h1]
  · simpa only [Polynomial.denote_subst, Scalar.Circuit.ArithExpr.denote] using
      (checked.extend_activation m hm).denote a
  · intro n hn on
    have sel := (checked.extend_selectors m hm n hn).denote a
    have sameSelector : m.selector = n.selector := by
      by_contra different
      simp [selected, different, Scalar.Circuit.ArithExpr.denote, on] at sel
    have same := checked.unique m hm n hn sameSelector
    subst n
    rw [(checked.payload_extend m hm a valid.1).memoryValid_iff rom, ofChip_memory]
    exact valid.2

/-- The complete emitted row rule is equivalent to the disjunction of the
original source row rules. Selection and source-memory validity are derived,
not premises supplied to this theorem. -/
theorem localRule_iff (checked : Certificate sources g) (rom : WireROM F)
    (root : Message F) (premises : List (Message F)) :
    g.LocalRule rom root premises ↔ ∃ c ∈ sources, c.LocalRule rom root premises := by
  constructor
  · rintro ⟨a, m, hm, valid, active, rootEq, callsEq⟩
    have h := checked.project_valid m hm a valid active
    have finite := m.origin.finiteAssignment (checked.formed m hm)
      (fun v => a (m.columns[v]?.getD 0)) rom
    refine ⟨m.origin, ?_, Row.ofAssignment m.origin.name m.origin.numVars
      (fun v => a (m.columns[v]?.getD 0)), rfl,
      ⟨checked.formed m hm, Row.ofAssignment_length _ _ _, finite.1.mp h.1⟩, ?_, ?_⟩
    · rw [← checked.sources_eq]
      exact List.mem_map.mpr ⟨m, hm, rfl⟩
    · rw [h.2.root_eq, ofChip_root] at rootEq
      exact finite.2.1.symm.trans rootEq
    · rw [h.2.requirements_eq, ofChip_requirements] at callsEq
      exact finite.2.2.symm.trans callsEq
  · rintro ⟨c, hc, row, _, valid, rootEq, callsEq⟩
    rw [← checked.sources_eq] at hc
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc
    have ext := checked.payload_extend m hm row.assignment valid.2.2.1
    refine ⟨fun v => (m.embedding v).denote row.assignment, m, hm,
      checked.extend_valid m hm row.assignment valid.2.2, ?_, ?_, ?_⟩
    · simpa [selected, Scalar.Circuit.ArithExpr.denote] using
        (checked.extend_selectors m hm m hm).denote row.assignment
    · rw [ext.root_eq, ofChip_root]
      exact rootEq
    · rw [ext.requirements_eq, ofChip_requirements]
      exact callsEq

end Certificate
end Aiur.Optimized.Grouping
