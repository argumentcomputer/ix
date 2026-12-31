import Ix.Cert.MultiStark.KeyOfPlan

set_option autoImplicit false

/-! # Shared root-message checks for compiled programs

The callable numbering and shape checks operate on bytecode and Goldilocks
circuit data. Both the tuple and eight-field entry checks use these definitions.
-/

namespace Ix.Cert.IxVMBridge

open Aiur Aiur.Circuit
open Aiur.Tiling.Bridge (Shaped)
open Ix.Cert.MultiStark (Fp)

/-- The type of a tuple of `n` fields. -/
abbrev fieldTupleTy (n : ℕ) : Ty := .tuple (List.replicate n .field)

/-- The unit tuple returned by a verification entry. -/
def unitWireFp : WireValue Fp := ⟨fieldTupleTy 0, []⟩

/-- The active 16-word (`512-bit B2M16`) zero digest. -/
def zeroDigest : Fin 16 → Fp := fun _ => 0

/-- Legacy 8-word (`v6`) zero digest. -/
def zeroDigest8 : Fin 8 → Fp := fun _ => 0

/-! ## A callable numbering computed once

`Ix.Cert.MultiStark.FormalKey.callableIndexOf bc name` is the first position of `name` among the
callables of `bc`; partially applied, it recomputes the list of callables on every call. The
checks call the numbering once per pair of channel names, so the runner evaluates them with
`callableIndexFast bc`, a hash table built once, which `callableIndexFast_eq` shows is the same
function. -/

/-- Insert each name of `l` with its position, counted from `i`, unless it is already present. -/
def indexTable : List String → Nat → Std.HashMap String Nat → Std.HashMap String Nat
  | [], _, m => m
  | s :: rest, i, m => indexTable rest (i + 1) (m.insertIfNew s i)

theorem indexTable_spec (l : List String) (i : Nat) (m : Std.HashMap String Nat) (s : String)
    (fb : Nat) :
    (s ∈ indexTable l i m ↔ s ∈ m ∨ s ∈ l) ∧
    (indexTable l i m).getD s fb =
      if s ∈ m then m.getD s fb else if s ∈ l then i + l.idxOf s else fb := by
  induction l generalizing i m with
  | nil =>
    refine ⟨by simp [indexTable], ?_⟩
    simp only [indexTable, List.not_mem_nil, ite_false]
    split
    · rfl
    · exact Std.HashMap.getD_eq_fallback ‹_›
  | cons a rest ih =>
    obtain ⟨hmem, hget⟩ := ih (i + 1) (m.insertIfNew a i)
    refine ⟨?_, ?_⟩
    · rw [indexTable, hmem, Std.HashMap.mem_insertIfNew, beq_iff_eq, List.mem_cons]
      constructor
      · rintro ((rfl | h) | h) <;> simp_all
      · rintro (h | rfl | h) <;> simp_all
    · rw [indexTable, hget]
      simp only [Std.HashMap.mem_insertIfNew, Std.HashMap.getD_insertIfNew, List.idxOf_cons,
        List.mem_cons, beq_iff_eq]
      by_cases hm : s ∈ m <;> by_cases has : a = s <;> by_cases hr : s ∈ rest <;>
        simp_all [eq_comm (a := s)]
      omega

/-- The callable numbering of `bc`, as a hash table built once. -/
def callableIndexFast {F : Type} (bc : Aiur.Execution.Bytecode F) : String → Nat :=
  let names := Ix.Cert.MultiStark.FormalKey.callableNamesOf bc
  let tbl := indexTable names 0 ∅
  fun s => tbl.getD s names.length

theorem callableIndexFast_eq {F : Type} (bc : Aiur.Execution.Bytecode F) :
    callableIndexFast bc = Ix.Cert.MultiStark.FormalKey.callableIndexOf bc := by
  funext s
  simp only [callableIndexFast, Ix.Cert.MultiStark.FormalKey.callableIndexOf]
  rw [(indexTable_spec _ 0 ∅ s _).2]
  simp only [Std.HashMap.not_mem_empty, ite_false, Nat.zero_add]
  split
  · rfl
  · exact (List.idxOf_eq_length ‹_›).symm

/-! ## A fast shape check

`Shaped.check` compares every send with every map claim and every pair of channel names; the
map claims of the IxVM program number in the hundreds of thousands. `shapedCheckFast` computes
the map claims once and groups the values it compares by key in hash tables
(`groupBy`, `mem_groupBy`): for each key the distinct values of the elements with that key.
`shapedCheckFast_spec` shows it implies `Shaped`. -/

section Fast

variable {α β K : Type} [BEq K] [Hashable K] [LawfulBEq K] [DecidableEq β]

/-- For each key, the distinct values of the elements of `l` with that key. -/
def groupBy (key : α → K) (val : α → β) (l : List α) : Std.HashMap K (List β) :=
  l.foldl (fun m a => m.insert (key a) ((m.getD (key a) []).insert (val a))) ∅

theorem mem_groupBy_aux (key : α → K) (val : α → β) :
    ∀ (l : List α) (m : Std.HashMap K (List β)),
      (∀ a, val a ∈ m.getD (key a) [] → True) →
      ∀ b : α, (val b ∈ m.getD (key b) [] ∨ b ∈ l) →
        val b ∈ (l.foldl (fun m a => m.insert (key a) ((m.getD (key a) []).insert (val a))) m).getD
          (key b) []
  | [], m, _, b, h => by
    rcases h with h | h
    · exact h
    · cases h
  | a :: l, m, _, b, h => by
    refine mem_groupBy_aux key val l _ (fun _ _ => trivial) b ?_
    rw [List.mem_cons] at h
    rw [Std.HashMap.getD_insert]
    by_cases hk : key a == key b
    · simp only [hk, ↓reduceIte]
      have hkeq : key a = key b := LawfulBEq.eq_of_beq hk
      rcases h with h | rfl | h
      · exact Or.inl (List.mem_insert_of_mem (hkeq ▸ h))
      · exact Or.inl (List.mem_insert_self)
      · exact Or.inr h
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      rcases h with h | rfl | h
      · exact Or.inl h
      · exact absurd (beq_self_eq_true _) hk
      · exact Or.inr h

theorem mem_groupBy (key : α → K) (val : α → β) {l : List α} {b : α} (hb : b ∈ l) :
    val b ∈ (groupBy key val l).getD (key b) [] :=
  mem_groupBy_aux key val l ∅ (fun _ _ => trivial) b (Or.inr hb)

end Fast

/-- **The shape check, with the map claims computed once and the comparisons grouped by
key.** -/
def shapedCheckFast (source : Circuit.System Fp) (chips : List (Chip Fp))
    (idOf : String → Nat) (root : Message Fp) (bound : Nat) : Bool :=
  let claims := source.mapClaims
  let claimShapes := groupBy (K := String) Message.channel Erasure.messageShape claims
  let chipSigs := groupBy (K := String) Chip.name Erasure.signature chips
  let sends := chips.flatMap Chip.sends
  let ch := Aiur.Tiling.Bridge.channels source chips root
  let byId := groupBy (K := Nat) idOf id ch
  (sends.all fun s => (chipSigs.getD s.channel []).all fun sig =>
    decide ((s.args.map Erasure.shape, Erasure.shape s.result) = sig)) &&
  (sends.all fun s => (claimShapes.getD s.channel []).all fun sh =>
    decide (sh = (s.args.map Erasure.shape, Erasure.shape s.result))) &&
  ((chipSigs.getD root.channel []).all fun sig => decide (Erasure.messageShape root = sig)) &&
  ((claimShapes.getD root.channel []).all fun sh => decide (sh = Erasure.messageShape root)) &&
  (chips.all fun c => c.memory.all fun m =>
    decide (m.value.type = .tuple (List.replicate m.value.words.length .field))) &&
  (ch.all fun x => (byId.getD (idOf x) []).length ≤ 1) &&
  (ch.all fun x => decide (idOf x < bound))

theorem shapedCheckFast_spec {source : Circuit.System Fp} {chips : List (Chip Fp)}
    {idOf : String → Nat} {root : Message Fp} {bound : Nat}
    (h : shapedCheckFast source chips idOf root bound = true) :
    Shaped source chips idOf root bound := by
  simp only [shapedCheckFast, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_flatMap] at h
  obtain ⟨⟨⟨⟨⟨⟨hcalls, hmaps⟩, hrootChip⟩, hrootMaps⟩, hmem⟩, hids⟩, hbound⟩ := h
  have hsend : ∀ c ∈ chips, ∀ s ∈ c.sends, ∃ a, a ∈ chips ∧ s ∈ a.sends := fun c hc s hs => ⟨c, hc, hs⟩
  refine ⟨?_, ?_, ?_, ?_, hmem, ?_, ?_⟩
  · intro c hc s hs c' hc' hname
    have := mem_groupBy (K := String) Chip.name Erasure.signature hc'
    rw [hname] at this
    exact hcalls s (hsend c hc s hs) _ this
  · intro c hc s hs mc hmc hname
    have := mem_groupBy (K := String) Message.channel Erasure.messageShape hmc
    rw [hname] at this
    exact hmaps s (hsend c hc s hs) _ this
  · intro c hc hname
    have := mem_groupBy (K := String) Chip.name Erasure.signature hc
    rw [hname] at this
    exact hrootChip _ this
  · intro mc hmc hname
    have := mem_groupBy (K := String) Message.channel Erasure.messageShape hmc
    rw [hname] at this
    exact hrootMaps _ this
  · intro x hx y hy hxy
    have hx' := mem_groupBy (K := Nat) idOf id hx
    have hy' := mem_groupBy (K := Nat) idOf id hy
    rw [hxy] at hx'
    have hle := hids y hy
    match hl : (groupBy (K := Nat) idOf id
        (Aiur.Tiling.Bridge.channels source chips root)).getD (idOf y) [] with
    | [] => rw [hl] at hx'; cases hx'
    | [z] =>
      rw [hl] at hx' hy'
      simp only [List.mem_singleton, id] at hx' hy'
      rw [hx', hy']
    | _ :: _ :: _ => rw [hl] at hle; simp at hle
  · intro x hx
    exact hbound x hx

/-- `Shaped` gives `Shaped.check`. -/
theorem shapedCheck_of_shaped {source : Circuit.System Fp} {chips : List (Chip Fp)}
    {idOf : String → Nat} {root : Message Fp} {bound : Nat}
    (h : Shaped source chips idOf root bound) :
    Shaped.check source chips idOf root bound = true := by
  obtain ⟨calls, maps, rootChip, rootMaps, memory, ids, idBound⟩ := h
  simp only [Shaped.check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, memory⟩, ?_⟩, idBound⟩
  · intro c hc s hs c' hc'
    by_cases hn : c'.name = s.channel
    · exact Or.inr (calls c hc s hs c' hc' hn)
    · exact Or.inl hn
  · intro c hc s hs mc hmc
    by_cases hn : mc.channel = s.channel
    · exact Or.inr (maps c hc s hs mc hmc hn)
    · exact Or.inl hn
  · intro c hc
    by_cases hn : c.name = root.channel
    · exact Or.inr (rootChip c hc hn)
    · exact Or.inl hn
  · intro mc hmc
    by_cases hn : mc.channel = root.channel
    · exact Or.inr (rootMaps mc hmc hn)
    · exact Or.inl hn
  · intro x hx y hy
    by_cases hn : idOf x = idOf y
    · exact Or.inr (ids x hx y hy hn)
    · exact Or.inl hn

/-! ## Field tuples and shape congruence -/

theorem checkNames_fieldTuple (decls : Declarations) (n : ℕ) :
    (fieldTupleTy n).checkNames decls = .ok () := by
  have key : ∀ k, List.foldlM (fun _ a => Ty.checkNames decls a) PUnit.unit
      (List.replicate k Ty.field) = .ok () := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.foldlM_cons, Ty.checkNames]
      exact ih
  unfold fieldTupleTy
  rw [Ty.checkNames]
  simpa using key n

theorem layoutWith_fieldTuple (resolve : String → Except DeclError Layout) (n : ℕ) :
    (fieldTupleTy n).layoutWith resolve = .ok (.tuple (List.replicate n .field)) := by
  unfold fieldTupleTy
  rw [Ty.layoutWith]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.mapM_cons] at ih ⊢
    rw [Ty.layoutWith]
    revert ih
    cases h : List.mapM (Ty.layoutWith resolve) (List.replicate n Ty.field) <;>
      simp [bind, Except.bind, pure, Except.pure]

theorem layout_fieldTuple (decls : Declarations) (n : ℕ) :
    decls.layout (fieldTupleTy n) = .ok (.tuple (List.replicate n .field)) := by
  unfold Declarations.layout
  rw [checkNames_fieldTuple]
  show Declarations.expand decls (decls.length + 1) (fieldTupleTy n) = _
  rw [Declarations.expand]
  exact layoutWith_fieldTuple _ n

theorem decodeList_fields (ws : List Fp) :
    Layout.decodeList (List.replicate ws.length Layout.field) ws = some (ws.map Value.field) := by
  induction ws with
  | nil => rw [List.length_nil, List.replicate_zero, Aiur.Layout.decodeList]; rfl
  | cons w ws ih =>
    rw [List.length_cons, List.replicate_succ, Aiur.Layout.decodeList]
    simp [Aiur.Layout.width, Aiur.Layout.decode, ih]

theorem wellFormed_fields {A : Type} (decls : Declarations) (ws : List Fp) :
    (Value.tuple (ws.map Value.field) : Value Fp A).wellFormed decls = true := by
  rw [Value.wellFormed]
  simp only [List.map_map, List.all_eq_true, List.mem_map, Function.comp_apply]
  rintro _ ⟨w, -, rfl⟩
  rw [Value.wellFormed]
  rfl

theorem type_fields {A : Type} (ws : List Fp) :
    (Value.tuple (ws.map Value.field) : Value Fp A).type = fieldTupleTy ws.length := by
  rw [Value.type, List.map_map]
  unfold fieldTupleTy
  congr 1
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, Function.comp_apply, List.length_cons, List.replicate_succ, ih]
    rw [Value.type]

/-- **A tuple of field words decodes**, whatever its words are. -/
theorem decode_fieldTuple (decls : Declarations) (ws : List Fp) :
    WireValue.decode decls ⟨fieldTupleTy ws.length, ws⟩ = some (.tuple (ws.map Value.field)) := by
  unfold WireValue.decode
  simp only [layout_fieldTuple, Except.toOption]
  show (do
    let decoded ← Layout.decode (Layout.tuple (List.replicate ws.length Layout.field)) ws
    if decoded.hasType decls (fieldTupleTy ws.length) then some decoded else none) = _
  rw [Layout.decode, decodeList_fields]
  simp [Value.hasType, wellFormed_fields, bind, pure]
  exact type_fields ws

theorem shaped_congr {source : Circuit.System Fp} {chips : List (Chip Fp)}
    {idOf : String → Nat} {r r' : Message Fp} {bound : ℕ} (hc : r.channel = r'.channel)
    (hs : Erasure.messageShape r = Erasure.messageShape r') :
    Shaped.check source chips idOf r bound = Shaped.check source chips idOf r' bound := by
  unfold Shaped.check Aiur.Tiling.Bridge.channels
  rw [hc, hs]

theorem pointerFree_fieldTuple (decls : Declarations) (n : ℕ) :
    (fieldTupleTy n).pointerFree decls = true := by
  unfold Ty.pointerFree
  rw [layout_fieldTuple]
  simp only
  rw [Layout.pointerFree]
  simp only [List.map_replicate, List.all_eq_true, List.mem_replicate]
  rintro _ ⟨-, rfl⟩
  rw [Layout.pointerFree]
  rfl

end Ix.Cert.IxVMBridge
