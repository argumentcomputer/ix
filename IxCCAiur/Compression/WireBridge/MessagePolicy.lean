import IxCCAiur.Compression.WireBridge.ClosurePairs
import IxCCAiur.Compression.WireBridge.RowBudget

/-! # The message policy of the two verifiers (`WireBridge.MessagePolicy`)

CertiFRI's message policy `Pinned.messagesOk` checks the closure pairs (`checkClosurePairs`), at
most `shards · |widths|` pairs, and the width of every pair among `Pinned.keyRomWidths`, the
distinct `MEMSEG` widths of the key's circuits. The mirror checks the same with
`assertClosurePairs`, `assertClosureWidthsLoop` and `systemRomWidths`.

* `circuitMemsegWidth_eq`: the mirror's `MEMSEG` width of a circuit is CertiFRI's
  `keyCircuitMemsegWidth?`, when every lookup argument names a node of the circuit.
* `systemRomWidths_perm`: the two lists of widths hold the same widths, each once.
* `messagesOk_of_mirror`: the mirror's checks of a batch's messages give `Pinned.messagesOk` of
  the decoded messages.

The side condition on the lookup arguments is a real difference: the mirror reads a node past the
last as the constant `0` (`sysNodeLookup`), where CertiFRI reads none. `lookupWidth_differs` gives
a lookup `[16, 5, 0]` over the one node `16` on which the mirror finds the width `0` and CertiFRI
no width. Every key that passes `Pinned.keyOk` meets the condition (`argsInRange_of_keyOk`):
`System.admissible` bounds every lookup argument by the plain prefix of the nodes.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open CertiFri CertiFri.P3 CertiFri.P3.Wire

/-! ## The width of one lookup -/

/-- The value of a constant node of the mirror. -/
def sConst : SysNode → Option Nat
  | .const v => some v
  | _ => none

/-- The value of a constant node of CertiFRI. -/
def nConst : Stark.Node Goldilocks → Option Nat
  | .const a => some a.toNat
  | _ => none

/-- The width of a lookup whose first two arguments name nodes of values `o0` and `o1`. -/
def widthOf (o0 o1 : Option Nat) : Option Nat :=
  match o0, o1 with
  | some v, some w => if v == Ix.Cert.MultiStark.MEMSEG_CHANNEL then some w else none
  | _, _ => none

theorem sConst_of_nodeRel {s : SysNode} {n : Stark.Node Goldilocks} (h : NodeRel s n) :
    sConst s = nConst n := by
  cases s <;> cases n <;> first | rfl | exact absurd h id | exact congrArg some h

theorem widthOf_some {s0 s1 : SysNode} {w : Nat} (h : widthOf (sConst s0) (sConst s1) = some w) :
    s0 = .const 16 ∧ s1 = .const w := by
  cases s0 <;> cases s1 <;> simp_all [sConst, widthOf, Ix.Cert.MultiStark.MEMSEG_CHANNEL]

/-- The width of one lookup, as `Pinned.keyCircuitMemsegWidth?` computes it. -/
def lookupWidth? (nodes : Array (Stark.Node Goldilocks)) (lk : Stark.Lookup) : Option Nat :=
  if lk.args.size == 3 then
    match lk.args[0]?, lk.args[1]? with
    | some t, some w =>
      match nodes[t]?, nodes[w]? with
      | some (Stark.Node.const tv), some (Stark.Node.const wv) =>
        if tv.toNat == Ix.Cert.MultiStark.MEMSEG_CHANNEL then some wv.toNat else none
      | _, _ => none
    | _, _ => none
  else none

theorem arr_findSome {α β : Type} (xs : Array α) (f : α → Option β) :
    xs.findSome? f = xs.toList.findSome? f := by
  cases xs
  simp

theorem keyCircuitMemsegWidth?_eq (c : KeyCircuit) :
    Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? c =
      c.graph.lookups.toList.findSome? (lookupWidth? c.graph.nodes) := by
  unfold Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth?
  exact arr_findSome _ _

theorem lookupWidth?_three {nodes : Array (Stark.Node Goldilocks)} {lk : Stark.Lookup}
    {a0 a1 a2 : Nat} {n0 n1 : Stark.Node Goldilocks} (ha : lk.args.toList = [a0, a1, a2])
    (h0 : nodes[a0]? = some n0) (h1 : nodes[a1]? = some n1) :
    lookupWidth? nodes lk = widthOf (nConst n0) (nConst n1) := by
  have hs : lk.args.size = 3 := by
    rw [← Array.length_toList, ha]
    rfl
  have hs' : (lk.args.size == 3) = true := by simp [hs]
  have g0 : lk.args[0]? = some a0 := by
    rw [← Array.getElem?_toList, ha]
    rfl
  have g1 : lk.args[1]? = some a1 := by
    rw [← Array.getElem?_toList, ha]
    rfl
  cases n0 <;> cases n1 <;> simp only [lookupWidth?, hs', ↓reduceIte, g0, g1, h0, h1] <;> rfl

/-- The mirror's width of a lookup from its first two nodes, as `lookupMemsegWidth` computes it. -/
def memsegPair (s0 s1 : SysNode) : NatPair :=
  match s0, s1 with
  | .const 16, .const w => { fst := 1, snd := w }
  | _, _ => { fst := 0, snd := 0 }

theorem memsegPair_eq (s0 s1 : SysNode) :
    memsegPair s0 s1 =
      match widthOf (sConst s0) (sConst s1) with
      | some w => { fst := 1, snd := w }
      | none => { fst := 0, snd := 0 } := by
  cases hw : widthOf (sConst s0) (sConst s1) with
  | some w =>
    obtain ⟨rfl, rfl⟩ := widthOf_some hw
    rfl
  | none =>
    unfold memsegPair
    split
    · simp_all [sConst, widthOf, Ix.Cert.MultiStark.MEMSEG_CHANNEL]
    · rfl

theorem lookupMemsegWidth_three {nodes : SysNodeList} {m : SysLookup} {a0 a1 a2 : Nat}
    (ha : m.args = .cons a0 (.cons a1 (.cons a2 .nil))) :
    lookupMemsegWidth nodes m = memsegPair (sysNodeLookup nodes a0) (sysNodeLookup nodes a1) := by
  unfold lookupMemsegWidth memsegPair
  rw [ha]
  rfl

theorem lookupMemsegWidth_of_ne {nodes : SysNodeList} {m : SysLookup}
    (h : ∀ a0 a1 a2, m.args ≠ .cons a0 (.cons a1 (.cons a2 .nil))) :
    lookupMemsegWidth nodes m = { fst := 0, snd := 0 } := by
  obtain ⟨mult, args⟩ := m
  match args, h with
  | .nil, _ => rfl
  | .cons _ .nil, _ => rfl
  | .cons _ (.cons _ .nil), _ => rfl
  | .cons a0 (.cons a1 (.cons a2 .nil)), h => exact absurd rfl (h a0 a1 a2)
  | .cons _ (.cons _ (.cons _ (.cons _ _))), _ => rfl

theorem natList_three : ∀ {l : NatList}, (natListToList l).length = 3 →
    ∃ a0 a1 a2, l = .cons a0 (.cons a1 (.cons a2 .nil))
  | .cons a0 (.cons a1 (.cons a2 .nil)), _ => ⟨a0, a1, a2, rfl⟩
  | .nil, h => by simp [natListToList] at h
  | .cons _ .nil, h => by simp [natListToList] at h
  | .cons _ (.cons _ .nil), h => by simp [natListToList] at h
  | .cons _ (.cons _ (.cons _ (.cons _ _))), h => by simp [natListToList] at h

theorem sysNodeLookup_rel : ∀ (nodes : SysNodeList) (ns : List (Stark.Node Goldilocks)) (i : Nat)
    (n : Stark.Node Goldilocks), LRel NodeRel (sysNodeListToList nodes) ns → ns[i]? = some n →
      NodeRel (sysNodeLookup nodes i) n
  | .nil, [], _, _, _, h => by simp at h
  | .nil, _ :: _, _, _, hr, _ => absurd hr id
  | .cons _ _, [], _, _, hr, _ => absurd hr id
  | .cons _ _, _ :: _, 0, _, ⟨hr, _⟩, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact hr
  | .cons _ ms, _ :: ns, i + 1, n, ⟨_, hr⟩, h => by
    simp only [List.getElem?_cons_succ] at h
    exact sysNodeLookup_rel ms ns i n hr h

/-- **One lookup**: the mirror's width of a lookup is CertiFRI's, when its arguments name nodes. -/
theorem lookupMemsegWidth_eq {nodes : SysNodeList} {ns : Array (Stark.Node Goldilocks)}
    {m : SysLookup} {l : Stark.Lookup}
    (hn : LRel NodeRel (sysNodeListToList nodes) ns.toList) (hl : natListToList m.args = l.args.toList)
    (hr : ∀ a ∈ l.args, a < ns.size) :
    lookupMemsegWidth nodes m =
      match lookupWidth? ns l with
      | some w => { fst := 1, snd := w }
      | none => { fst := 0, snd := 0 } := by
  by_cases h3 : ∃ a0 a1 a2, m.args = .cons a0 (.cons a1 (.cons a2 .nil))
  · obtain ⟨a0, a1, a2, ha⟩ := h3
    have hla : l.args.toList = [a0, a1, a2] := by
      rw [← hl, ha]
      rfl
    have i0 : a0 < ns.size := hr a0 (by rw [← Array.mem_toList_iff, hla]; simp)
    have i1 : a1 < ns.size := hr a1 (by rw [← Array.mem_toList_iff, hla]; simp)
    have h0 : ns[a0]? = some ns[a0] := Array.getElem?_eq_getElem i0
    have h1 : ns[a1]? = some ns[a1] := Array.getElem?_eq_getElem i1
    have e0 := sConst_of_nodeRel (sysNodeLookup_rel nodes ns.toList a0 _ hn
      (by rw [Array.getElem?_toList]; exact h0))
    have e1 := sConst_of_nodeRel (sysNodeLookup_rel nodes ns.toList a1 _ hn
      (by rw [Array.getElem?_toList]; exact h1))
    rw [lookupMemsegWidth_three ha, memsegPair_eq, lookupWidth?_three hla h0 h1, e0, e1]
  · rw [lookupMemsegWidth_of_ne (fun a0 a1 a2 h => h3 ⟨a0, a1, a2, h⟩)]
    have hs : l.args.size ≠ 3 := by
      intro hs
      apply h3
      rw [← Array.length_toList, ← hl] at hs
      exact natList_three hs
    have : lookupWidth? ns l = none := by simp [lookupWidth?, hs]
    rw [this]

/-- Every lookup argument of the circuit names one of its nodes. -/
def ArgsIn (c : KeyCircuit) : Prop :=
  ∀ l ∈ c.graph.lookups.toList, ∀ a ∈ l.args, a < c.graph.nodes.size

theorem circuitMemsegWidth_list (nodes : SysNodeList) (ns : Array (Stark.Node Goldilocks))
    (hn : LRel NodeRel (sysNodeListToList nodes) ns.toList) :
    ∀ (lks : SysLookupList) (ls : List Stark.Lookup),
      LRel LookupRel (sysLookupListToList lks) ls → (∀ l ∈ ls, ∀ a ∈ l.args, a < ns.size) →
      circuitMemsegWidth nodes lks =
        match ls.findSome? (lookupWidth? ns) with
        | some w => { fst := 1, snd := w }
        | none => { fst := 0, snd := 0 }
  | .nil, [], _, _ => rfl
  | .nil, _ :: _, hr, _ => absurd hr id
  | .cons _ _, [], hr, _ => absurd hr id
  | .cons m rest, l :: ls, ⟨hm, hr⟩, hin => by
    have e := lookupMemsegWidth_eq hn hm.2 (hin l List.mem_cons_self)
    have ih := circuitMemsegWidth_list nodes ns hn rest ls hr
      (fun l' hl' => hin l' (List.mem_cons_of_mem _ hl'))
    simp only [circuitMemsegWidth, List.findSome?_cons, e, ih]
    cases lookupWidth? ns l <;> rfl

/-- **One circuit**: the mirror's `MEMSEG` width of a circuit is CertiFRI's. -/
theorem circuitMemsegWidth_eq {m : StarkWire.SysCircuit} {c : KeyCircuit} (h : CircuitRel m c)
    (hin : ArgsIn c) :
    circuitMemsegWidth m.nodes m.lookups =
      match Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? c with
      | some w => { fst := 1, snd := w }
      | none => { fst := 0, snd := 0 } := by
  rw [keyCircuitMemsegWidth?_eq]
  exact circuitMemsegWidth_list _ _ h.2.2.2.2.2.2.1 _ _ h.2.2.2.2.2.2.2.2.1 hin

/-! ## The arguments of an accepted key -/

theorem plainPrefixLen_go_le (nodes : Array (Stark.Node Goldilocks)) (i : Nat) :
    Stark.Admissible.plainPrefixLen.go nodes i ≤ nodes.size := by
  unfold Stark.Admissible.plainPrefixLen.go
  split
  · split
    · exact plainPrefixLen_go_le nodes (i + 1)
    · omega
  · exact Nat.le_refl _
termination_by nodes.size - i

theorem argsIn_of_plain {c : KeyCircuit}
    (h : Stark.Admissible.circuitLookupsPlainOk c.toCircuit = true) : ArgsIn c := by
  intro l hl a ha
  unfold Stark.Admissible.circuitLookupsPlainOk at h
  rw [Array.all_eq_true'] at h
  have hl' := h l (Array.mem_toList_iff.mp hl)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at hl'
  exact Nat.lt_of_lt_of_le (hl'.2 a ha) (plainPrefixLen_go_le _ 0)

/-- **The keys `Pinned.keyOk` accepts name nodes by every lookup argument**: `System.admissible`
bounds every argument by the plain prefix of the circuit's nodes (`lookupsPlainOk`). -/
theorem argsIn_of_keyOk {k : Key} (hk : Ix.Cert.MultiStark.Pinned.keyOk k = true) :
    ∀ kc ∈ k.circuits.toList, ArgsIn kc := by
  obtain ⟨-, -, S, hS, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hk
  intro kc hkc
  simp only [Stark.System.admissible, Bool.and_eq_true] at hadm
  have hl := hadm.2
  unfold Stark.Admissible.lookupsPlainOk at hl
  rw [pinnedSystem_circuits hS, Array.all_eq_true'] at hl
  exact argsIn_of_plain (hl kc.toCircuit (Array.mem_map.mpr ⟨kc, Array.mem_toList_iff.mp hkc, rfl⟩))

/-! ## A lookup on which the two widths differ -/

/-- The one node of the circuit: the constant `16`. -/
def nodesSixteen : SysNodeList := .cons (.const 16) .nil

/-- A lookup `[16, w, a]` whose width argument `5` names no node. -/
def lookupPastEnd : SysLookup := { multNode := 0, args := .cons 0 (.cons 5 (.cons 0 .nil)) }

/-- CertiFRI's form of `nodesSixteen`. -/
def nodesSixteenC : Array (Stark.Node Goldilocks) := #[.const ⟨16, by decide⟩]

/-- CertiFRI's form of `lookupPastEnd`. -/
def lookupPastEndC : Stark.Lookup := { multiplicity := 0, args := #[0, 5, 0] }

/-- **The two widths differ past the last node**: the mirror reads the missing node `5` as the
constant `0` and finds the width `0`; CertiFRI finds no width. -/
theorem lookupWidth_differs :
    lookupMemsegWidth nodesSixteen lookupPastEnd = { fst := 1, snd := 0 } ∧
      lookupWidth? nodesSixteenC lookupPastEndC = none := by
  constructor <;> decide

/-! ## The widths of a key -/

theorem mem_of_natInList : ∀ {l : NatList} {x : Nat}, natInList l x = 1 → x ∈ natListToList l
  | .nil, _, h => by simp [natInList] at h
  | .cons y rest, x, h => by
    rcases natInList_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_natInList h)

/-- The mirror's widths: distinct, and those of the circuits. -/
theorem systemRomWidths_spec : ∀ (cs : SysCircuitList) (kcs : List KeyCircuit),
    LRel CircuitRel (sysCircuitListToList cs) kcs → (∀ kc ∈ kcs, ArgsIn kc) →
      (natListToList (systemRomWidths cs)).Nodup ∧
        ∀ x, x ∈ natListToList (systemRomWidths cs) ↔
          ∃ kc ∈ kcs, Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc = some x
  | .nil, [], _, _ => ⟨List.nodup_nil, fun x => by simp [systemRomWidths, natListToList]⟩
  | .nil, _ :: _, hr, _ => absurd hr id
  | .cons _ _, [], hr, _ => absurd hr id
  | .cons c rest, kc :: kcs, ⟨hc, hr⟩, hin => by
    obtain ⟨ihn, ihm⟩ :=
      systemRomWidths_spec rest kcs hr (fun k hk => hin k (List.mem_cons_of_mem _ hk))
    have e := circuitMemsegWidth_eq hc (hin kc List.mem_cons_self)
    have step : systemRomWidths (.cons c rest) =
        match Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc with
        | some w =>
          if natInList (systemRomWidths rest) w == 1 then systemRomWidths rest
          else .cons w (systemRomWidths rest)
        | none => systemRomWidths rest := by
      simp only [systemRomWidths, e]
      cases Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc <;> rfl
    rw [step]
    rcases hw : Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc with _ | w
    · dsimp only
      refine ⟨ihn, fun x => ?_⟩
      rw [ihm]
      constructor
      · rintro ⟨k, hk, hkx⟩; exact ⟨k, List.mem_cons_of_mem _ hk, hkx⟩
      · rintro ⟨k, hk, hkx⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · rw [hw] at hkx; cases hkx
        · exact ⟨k, hk, hkx⟩
    · dsimp only
      split
      · rename_i hmem
        simp only [beq_iff_eq] at hmem
        have hwm := (ihm w).mp (mem_of_natInList hmem)
        refine ⟨ihn, fun x => ?_⟩
        rw [ihm]
        constructor
        · rintro ⟨k, hk, hkx⟩; exact ⟨k, List.mem_cons_of_mem _ hk, hkx⟩
        · rintro ⟨k, hk, hkx⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · rw [hw] at hkx
            cases hkx
            exact hwm
          · exact ⟨k, hk, hkx⟩
      · rename_i hmem
        simp only [beq_iff_eq] at hmem
        have hnm : w ∉ natListToList (systemRomWidths rest) := fun h => hmem (natInList_of_mem h)
        refine ⟨List.nodup_cons.mpr ⟨hnm, ihn⟩, fun x => ?_⟩
        rw [show natListToList (.cons w (systemRomWidths rest)) =
          w :: natListToList (systemRomWidths rest) from rfl, List.mem_cons, ihm]
        constructor
        · rintro (rfl | ⟨k, hk, hkx⟩)
          · exact ⟨kc, List.mem_cons_self, hw⟩
          · exact ⟨k, List.mem_cons_of_mem _ hk, hkx⟩
        · rintro ⟨k, hk, hkx⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · rw [hw] at hkx
            cases hkx
            exact Or.inl rfl
          · exact Or.inr ⟨k, hk, hkx⟩

/-- The fold of `Pinned.keyRomWidths`: distinct widths, those of the accumulator and the
circuits. -/
theorem romFold_spec : ∀ (l : List KeyCircuit) (acc : Array Nat), acc.toList.Nodup →
    (l.foldl (fun out c =>
        match Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? c with
        | some w => if out.contains w then out else out.push w
        | none => out) acc).toList.Nodup ∧
      ∀ x, x ∈ (l.foldl (fun out c =>
          match Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? c with
          | some w => if out.contains w then out else out.push w
          | none => out) acc).toList ↔
        x ∈ acc.toList ∨ ∃ kc ∈ l, Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc = some x
  | [], acc, h => ⟨h, fun x => by simp⟩
  | c :: l, acc, h => by
    simp only [List.foldl_cons]
    cases hw : Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? c with
    | none =>
      dsimp only
      obtain ⟨hn, hm⟩ := romFold_spec l acc h
      refine ⟨hn, fun x => ?_⟩
      rw [hm]
      constructor
      · rintro (hx | ⟨k, hk, hkx⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hkx⟩
      · rintro (hx | ⟨k, hk, hkx⟩)
        · exact Or.inl hx
        · rcases List.mem_cons.mp hk with rfl | hk
          · rw [hw] at hkx; cases hkx
          · exact Or.inr ⟨k, hk, hkx⟩
    | some w =>
      dsimp only
      by_cases hc : acc.contains w = true
      · rw [ite_eq_left hc]
        have hwm : w ∈ acc.toList := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hc)
        obtain ⟨hn, hm⟩ := romFold_spec l acc h
        refine ⟨hn, fun x => ?_⟩
        rw [hm]
        constructor
        · rintro (hx | ⟨k, hk, hkx⟩)
          · exact Or.inl hx
          · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hkx⟩
        · rintro (hx | ⟨k, hk, hkx⟩)
          · exact Or.inl hx
          · rcases List.mem_cons.mp hk with rfl | hk
            · rw [hw] at hkx; cases hkx; exact Or.inl hwm
            · exact Or.inr ⟨k, hk, hkx⟩
      · rw [ite_eq_right hc]
        have hwm : w ∉ acc.toList := fun hm =>
          hc (Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hm))
        have hnd : (acc.push w).toList.Nodup := by
          rw [Array.toList_push, List.nodup_append]
          refine ⟨h, by simp, ?_⟩
          intro a ha b hb hab
          rw [List.mem_singleton] at hb
          subst hb hab
          exact hwm ha
        obtain ⟨hn, hm⟩ := romFold_spec l (acc.push w) hnd
        refine ⟨hn, fun x => ?_⟩
        rw [hm, Array.toList_push, List.mem_append, List.mem_singleton]
        constructor
        · rintro ((hx | rfl) | ⟨k, hk, hkx⟩)
          · exact Or.inl hx
          · exact Or.inr ⟨c, List.mem_cons_self, hw⟩
          · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hkx⟩
        · rintro (hx | ⟨k, hk, hkx⟩)
          · exact Or.inl (Or.inl hx)
          · rcases List.mem_cons.mp hk with rfl | hk
            · rw [hw] at hkx; cases hkx; exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨k, hk, hkx⟩

/-- `Pinned.keyRomWidths`: distinct, and the widths of the key's circuits. -/
theorem keyRomWidths_spec (k : Key) :
    (Ix.Cert.MultiStark.Pinned.keyRomWidths k).toList.Nodup ∧
      ∀ x, x ∈ (Ix.Cert.MultiStark.Pinned.keyRomWidths k).toList ↔
        ∃ kc ∈ k.circuits.toList, Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc = some x := by
  unfold Ix.Cert.MultiStark.Pinned.keyRomWidths
  rw [← Array.foldl_toList]
  obtain ⟨hn, hm⟩ := romFold_spec k.circuits.toList #[] List.nodup_nil
  refine ⟨hn, fun x => (hm x).trans ?_⟩
  simp

/-- **The widths of the two keys**: the mirror's `systemRomWidths` is a permutation of CertiFRI's
`keyRomWidths`. -/
theorem systemRomWidths_perm {m : SysKey} {k : Key} (hrel : SysKeyRel m k)
    (hin : ∀ kc ∈ k.circuits.toList, ArgsIn kc) :
    (natListToList (systemRomWidths m.circuits)).Perm
      (Ix.Cert.MultiStark.Pinned.keyRomWidths k).toList := by
  obtain ⟨hn1, hm1⟩ := systemRomWidths_spec m.circuits k.circuits.toList hrel.2.1 hin
  obtain ⟨hn2, hm2⟩ := keyRomWidths_spec k
  exact (List.perm_ext_iff_of_nodup hn1 hn2).mpr fun x => (hm1 x).trans (hm2 x).symm

/-! ## The widths of the pairs -/

theorem natListLen_eq : ∀ l : NatList, natListLen l = (natListToList l).length
  | .nil => rfl
  | .cons _ rest => by
    simp only [natListLen, natListToList, List.length_cons, natListLen_eq rest]
    omega

/-- The mirror's width loop, inverted: it counts the pairs, and the pull of every pair has three
arguments, the second a width of the list. -/
theorem closureWidths_spec : ∀ (ms : BatchMessageList) (ws : NatList) (pairs : Nat),
    (assertClosureWidthsLoop ms ws pairs).fst ≠ 0 →
      (assertClosureWidthsLoop ms ws pairs).snd = pairs + (batchMessageListToList ms).length / 2 ∧
        ∀ j, j < (batchMessageListToList ms).length / 2 →
          ∃ pull, (batchMessageListToList ms)[2 * j]? = some pull ∧
            ∃ pc pw pa, pull.args = .cons pc (.cons pw (.cons pa .nil)) ∧
              natInList ws (glValBytes pw) = 1
  | .nil, _, pairs, _ => ⟨by simp [assertClosureWidthsLoop, batchMessageListToList], fun j hj => by
      simp [batchMessageListToList] at hj⟩
  | .cons _ .nil, _, _, h => by simp [assertClosureWidthsLoop] at h
  | .cons pull (.cons push rest), ws, pairs, h => by
    have h' := h
    simp only [assertClosureWidthsLoop] at h'
    split at h'
    next pc pw pa hpa =>
      split at h'
      · rename_i hw
        have hstep : assertClosureWidthsLoop (.cons pull (.cons push rest)) ws pairs =
            assertClosureWidthsLoop rest ws (pairs + 1) := by
          simp only [assertClosureWidthsLoop, hpa, hw, ↓reduceIte]
        simp only [beq_iff_eq] at hw
        rw [hstep] at h ⊢
        obtain ⟨ih1, ih2⟩ := closureWidths_spec rest ws (pairs + 1) h
        refine ⟨?_, fun j hj => ?_⟩
        · rw [ih1]
          simp only [batchMessageListToList, List.length_cons]
          omega
        · simp only [batchMessageListToList, List.length_cons] at hj
          cases j with
          | zero =>
            exact ⟨pull, by simp [batchMessageListToList], pc, pw, pa, hpa, hw⟩
          | succ j =>
            obtain ⟨p, hp, rest'⟩ := ih2 j (by omega)
            refine ⟨p, ?_, rest'⟩
            rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
            simpa [batchMessageListToList] using hp
      · exact absurd rfl h'
    next => exact absurd rfl h'

theorem lrel_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β} {j : Nat} {a : α},
      LRel R as bs → as[j]? = some a → ∃ b, bs[j]? = some b ∧ R a b
  | [], [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, hr, _ => absurd hr id
  | [], _ :: _, _, _, hr, _ => absurd hr id
  | _ :: _, y :: _, 0, _, ⟨hr, _⟩, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨y, rfl, hr⟩
  | _ :: _, _ :: _, _ + 1, _, ⟨_, hr⟩, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact lrel_getElem? hr h

/-- **The message policy**: for a key whose lookup arguments name nodes and has no unsegmented
`<ROM:w>` circuit, and messages `msgs` related to the mirror's `ms` (with words of bytes), the
mirror's checks of `ms` (`assertClosurePairs`, `assertClosureWidthsLoop` at `systemRomWidths` and
the pair bound) give CertiFRI's `Pinned.messagesOk` for `shards` shards. -/
theorem messagesOk_of_mirror {m : SysKey} {k : Key} (hrel : SysKeyRel m k)
    (hin : ∀ kc ∈ k.circuits.toList, ArgsIn kc)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    {ms : BatchMessageList}
    {msgs : Array (Stark.BatchMessage Goldilocks)} {shards : Nat}
    (hmr : LRel MessageRel (batchMessageListToList ms) msgs.toList)
    (hB : ∀ mm ∈ batchMessageListToList ms, MsgB mm)
    (hpairs : assertClosurePairs ms u64Zero u64Zero 0 = 1)
    (hw : (assertClosureWidthsLoop ms (systemRomWidths m.circuits) 0).fst ≠ 0)
    (hcount : (assertClosureWidthsLoop ms (systemRomWidths m.circuits) 0).snd ≤
      shards * natListLen (systemRomWidths m.circuits)) :
    Ix.Cert.MultiStark.Pinned.messagesOk k shards msgs = true := by
  have hlen : (batchMessageListToList ms).length = msgs.size := hmr.length_eq
  have hperm := systemRomWidths_perm hrel hin
  obtain ⟨hsnd, hpull⟩ := closureWidths_spec ms (systemRomWidths m.circuits) 0 hw
  have hixr : LRel IxMessageRel (batchMessageListToList ms) (msgs.map toIxMessage).toList := by
    rw [Array.toList_map]
    clear hlen hsnd hpull hB hpairs
    generalize batchMessageListToList ms = l at hmr ⊢
    generalize msgs.toList = l' at hmr ⊢
    induction l generalizing l' with
    | nil => cases l' with
      | nil => trivial
      | cons _ _ => exact absurd hmr id
    | cons x xs ih => cases l' with
      | nil => exact absurd hmr id
      | cons y ys => exact ⟨hmr.1, ih ys hmr.2⟩
  have hcp := checkClosurePairs_of_assert hixr hB hpairs
  unfold Ix.Cert.MultiStark.Pinned.messagesOk
  simp only [hunseg, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨hcp, ?_⟩, fun i hi => ?_⟩
  · have e1 : (Ix.Cert.MultiStark.Pinned.keyRomWidths k).size =
        natListLen (systemRomWidths m.circuits) := by
      rw [natListLen_eq, hperm.length_eq, Array.length_toList]
    rw [e1, ← hlen]
    rw [hsnd] at hcount
    omega
  · rw [← hlen] at hi
    obtain ⟨pull, hp, pc, pw, pa, hpa, hnat⟩ := hpull i hi
    obtain ⟨b, hb, hrb⟩ := lrel_getElem? hmr hp
    rw [Array.getElem?_toList] at hb
    have hargs := hrb.1
    rw [hpa] at hargs
    obtain ⟨c, w, a, hba, -, hrw, -⟩ := words3_of hargs
    rw [glValBytes_of_rel hrw] at hnat
    have hmem := hperm.subset (mem_of_natInList hnat)
    have hx : msgs[2 * i]?.bind (fun x => x.args[1]?) = some w := by
      rw [hb]
      show b.args[1]? = some w
      rw [hba]
      rfl
    rw [hx]
    exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hmem)

end WireBridge
