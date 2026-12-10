import Ix.Cert.MultiStark.IxVMKey

set_option autoImplicit false

/-! # The runnable root-message checks of `verify_claim`

The root message of `verify_claim(d)` and the checks `rootChecksB` on a certified compilation of
`IxVM_A.source`, evaluated at the zero digest. This module holds definitions only, so a runner can
evaluate the checks on the real compilation; `Ix.Cert.IxVMBridge.RootFacts` proves that they give
the root-message facts for every digest (`rootChecksB_spec`, `rootFacts_of_checks`).
-/

namespace Ix.Cert.IxVMBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.Tiling.Bridge (Shaped)
open Aiur.Tiling.Grouped (allChips)

/-- The type of a tuple of `n` fields. -/
abbrev fieldTupleTy (n : ℕ) : Ty := .tuple (List.replicate n .field)

/-- The argument of `verify_claim(d)`: the tuple of the eight words of `d`. -/
def digestWire (d : (Fin 8 → IxVM_A.F)) : WireValue IxVM_A.F := ⟨fieldTupleTy 8, List.ofFn d⟩

/-- The output of `verify_claim`: the unit tuple. -/
def unitWireFp : WireValue IxVM_A.F := ⟨fieldTupleTy 0, []⟩

/-- The source message of `verify_claim(d)`. -/
def entryMessage (d : (Fin 8 → IxVM_A.F)) : Message IxVM_A.F := ⟨IxVM_A.entry, [digestWire d], unitWireFp⟩

/-- The root message of `verify_claim(d)`: its message in the compiled system. -/
def rootMessage {id : String → Except String Nat} (cert : IxVM_A.CompiledCert id) (d : (Fin 8 → IxVM_A.F)) :
    Message IxVM_A.F :=
  Erasure.message cert.compiled.system (entryMessage d)

/-- The zero digest. -/
def zeroDigest : Fin 8 → IxVM_A.F := fun _ => 0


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
def shapedCheckFast (source : Circuit.System IxVM_A.F) (chips : List (Chip IxVM_A.F))
    (idOf : String → Nat) (root : Message IxVM_A.F) (bound : Nat) : Bool :=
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

theorem shapedCheckFast_spec {source : Circuit.System IxVM_A.F} {chips : List (Chip IxVM_A.F)}
    {idOf : String → Nat} {root : Message IxVM_A.F} {bound : Nat}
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
theorem shapedCheck_of_shaped {source : Circuit.System IxVM_A.F} {chips : List (Chip IxVM_A.F)}
    {idOf : String → Nat} {root : Message IxVM_A.F} {bound : Nat}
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

/-- **The checks of the root message, as one runnable test.** -/
def rootChecksB {id : String → Except String Nat} (cert : IxVM_A.CompiledCert id)
    (callableId : String → Nat) (idx : ℕ) : Bool :=
  !cert.cfg.recursive IxVM_A.entry &&
    !cert.cfg.names.contains IxVM_A.entry &&
    (match cert.compiled.system.findChip? IxVM_A.entry with
      | some target =>
        decide (Erasure.messageShape (entryMessage zeroDigest) = Erasure.signature target)
      | none => true) &&
    shapedCheckFast (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan) callableId
      (rootMessage cert zeroDigest) (2 ^ 63) &&
    (match (Depth.system cert.cfg cert.prepared.system).checkContext
        (Erasure.rawROM ⟨[]⟩) (rootMessage cert zeroDigest) with
      | .ok () => true
      | .error _ => false) &&
    callableId IxVM_A.entry == idx

end Ix.Cert.IxVMBridge
