import IxCCAiur.Compression.WireBridge.ClosurePairs
import IxCCAiur.Compression.WireBridge.RowBudget

/-! # The message policy of the two verifiers (`WireBridge.MessagePolicy`)

CertiFRI's message policy `Pinned.messagesOk` checks the closure pairs (`checkClosurePairs`), at
most `shards · |widths|` pairs, no forbidden non-canonical `MEMSEG = 16` lookup, single-shard
restriction on unsegmented ROMs, and the width of every pair among `Pinned.keyRomWidths`, the
distinct canonical `MEMSEG` widths of the key's circuits (`AdmissionSpec.circuitMemsegWidth?`).
The mirror checks the same with `assertClosurePairs`, `assertClosureWidthsLoop`,
`assertNoForbiddenMemseg`, `assertUnsegmentedRomShardsOk`, and `systemRomWidths` (over
`CompressWrapPure.circuitMemsegWidth`).

* `sysCircuit_eq_of_circuitRel`: `CircuitRel m kc` uniquely determines the mirror's `SysCircuit`
  as `keyCircuitToSysCircuit kc`.
* `systemRomWidths_subset_keyRomWidths`: under the computable key-only parity check
  `keyRomWidthsMirrorOk k = true`, the mirror's `systemRomWidths` is a duplicate-free subset of
  CertiFRI's `Pinned.keyRomWidths`, so every width is contained and
  `natListLen (systemRomWidths m.circuits) ≤ (Pinned.keyRomWidths k).size`.
* `messagesOk_of_mirror`: the mirror's checks of a batch's messages give `Pinned.messagesOk` of
  the decoded messages.

`lookupWidth_differs` records the node-lookup boundary difference: past the last node,
`sysNodeLookup` returns the constant `0`, whereas CertiFRI's array lookup returns `none`. Every
key accepted by `Pinned.keyOk` keeps all lookup arguments in bounds (`argsIn_of_keyOk`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open CertiFri CertiFri.P3 CertiFri.P3.Wire

/-! ## Exact structural conversion from `KeyCircuit` to `StarkWire.SysCircuit` -/

/-- Convert a CertiFRI `Stark.Node Goldilocks` to the mirror's `SysNode`. -/
def nodeToSysNode : Stark.Node Goldilocks → SysNode
  | .const a => .const a.toNat
  | .var c => .var (sourceCode c.source) (if c.next then 1 else 0) c.index
  | .pub i => .pub i
  | .isFirstRow => .isFirstRow
  | .isLastRow => .isLastRow
  | .isTransition => .isTransition
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b
  | .neg a => .neg a

/-- Convert a `List SysNode` to `SysNodeList`. -/
def listToSysNodeList : List SysNode → SysNodeList
  | [] => .nil
  | x :: xs => .cons x (listToSysNodeList xs)

/-- Convert a `List Nat` to `NatList`. -/
def listToNatList : List Nat → NatList
  | [] => .nil
  | x :: xs => .cons x (listToNatList xs)

/-- Convert a CertiFRI `Stark.Lookup` to the mirror's `SysLookup`. -/
def lookupToSysLookup (l : Stark.Lookup) : SysLookup :=
  { multNode := l.multiplicity, args := listToNatList l.args.toList }

/-- Convert a `List SysLookup` to `SysLookupList`. -/
def listToSysLookupList : List SysLookup → SysLookupList
  | [] => .nil
  | x :: xs => .cons x (listToSysLookupList xs)

/-- Convert a CertiFRI `KeyCircuit` to the unique `StarkWire.SysCircuit` related by `CircuitRel`. -/
def keyCircuitToSysCircuit (kc : KeyCircuit) : StarkWire.SysCircuit :=
  { nodes := listToSysNodeList (kc.graph.nodes.toList.map nodeToSysNode)
    nodeCount := kc.graph.nodes.size
    zeros := listToNatList kc.graph.zeros.toList
    maxDegree := kc.maxConstraintDegree
    lookups := listToSysLookupList (kc.graph.lookups.toList.map lookupToSysLookup)
    lookupGroupSize := kc.lookupGroupSize
    mainWidth := kc.mainWidth
    prepWidth := kc.preprocessedWidth
    prepHeight := kc.preprocessedHeight
    stage2Width := kc.stage2Width }

theorem sysNode_eq_of_nodeRel {m : SysNode} {n : Stark.Node Goldilocks} (h : NodeRel m n) :
    m = nodeToSysNode n := by
  cases m <;> cases n <;> simp only [NodeRel, nodeToSysNode] at h ⊢
  all_goals first
    | exact absurd h id
    | rfl
    | (subst h; rfl)
    | (obtain ⟨rfl, rfl⟩ := h; rfl)
    | (obtain ⟨rfl, rfl, rfl⟩ := h; rfl)

theorem sysNodeList_eq_of_lrel :
    ∀ (ms : SysNodeList) (ns : List (Stark.Node Goldilocks)),
      LRel NodeRel (sysNodeListToList ms) ns →
      ms = listToSysNodeList (ns.map nodeToSysNode)
  | .nil, [], _ => rfl
  | .nil, _ :: _, hr => absurd hr id
  | .cons _ _, [], hr => absurd hr id
  | .cons m rest, n :: ns, ⟨hm, hr⟩ => by
    simp only [List.map_cons, listToSysNodeList]
    rw [sysNode_eq_of_nodeRel hm, sysNodeList_eq_of_lrel rest ns hr]

theorem natList_eq_of_toList :
    ∀ (ms : NatList) (ns : List Nat),
      natListToList ms = ns → ms = listToNatList ns
  | .nil, [], _ => rfl
  | .nil, _ :: _, h => by cases h
  | .cons _ _, [], h => by cases h
  | .cons x rest, y :: ys, h => by
    simp only [natListToList, List.cons.injEq] at h
    obtain ⟨rfl, hrest⟩ := h
    simp only [listToNatList, natList_eq_of_toList rest ys hrest]

theorem sysLookup_eq_of_lookupRel {m : SysLookup} {l : Stark.Lookup} (h : LookupRel m l) :
    m = lookupToSysLookup l := by
  cases m with
  | mk mult args =>
    unfold lookupToSysLookup
    obtain ⟨h1, h2⟩ := h
    dsimp only at h1 h2
    rw [h1, natList_eq_of_toList args l.args.toList h2]

theorem sysLookupList_eq_of_lrel :
    ∀ (ms : SysLookupList) (ls : List Stark.Lookup),
      LRel LookupRel (sysLookupListToList ms) ls →
      ms = listToSysLookupList (ls.map lookupToSysLookup)
  | .nil, [], _ => rfl
  | .nil, _ :: _, hr => absurd hr id
  | .cons _ _, [], hr => absurd hr id
  | .cons m rest, l :: ls, ⟨hm, hr⟩ => by
    simp only [List.map_cons, listToSysLookupList]
    rw [sysLookup_eq_of_lookupRel hm, sysLookupList_eq_of_lrel rest ls hr]

/-- **`CircuitRel m kc` uniquely determines `m` as `keyCircuitToSysCircuit kc`.** -/
theorem sysCircuit_eq_of_circuitRel {m : StarkWire.SysCircuit} {kc : KeyCircuit}
    (h : CircuitRel m kc) : m = keyCircuitToSysCircuit kc := by
  cases m with
  | mk nodes nodeCount zeros maxDegree lookups lookupGroupSize mainWidth prepWidth prepHeight stage2Width =>
    obtain ⟨hmw, hpw, hph, hmd, hlgs, hnc, hnodes, hzeros, hlks, hs2w⟩ := h
    dsimp only at hmw hpw hph hmd hlgs hnc hnodes hzeros hlks hs2w
    unfold keyCircuitToSysCircuit
    rw [sysNodeList_eq_of_lrel nodes kc.graph.nodes.toList hnodes, hnc,
      natList_eq_of_toList zeros kc.graph.zeros.toList hzeros, hmd,
      sysLookupList_eq_of_lrel lookups kc.graph.lookups.toList hlks, hlgs, hmw, hpw, hph, hs2w]

/-! ## Node lookup relation and out-of-bounds witness -/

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

/-- Every lookup argument of the circuit names one of its nodes. -/
def ArgsIn (c : KeyCircuit) : Prop :=
  ∀ l ∈ c.graph.lookups.toList, ∀ a ∈ l.args, a < c.graph.nodes.size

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

/-- The one node of the circuit: the constant `16`. -/
def nodesSixteen : SysNodeList := .cons (.const 16) .nil

/-- CertiFRI's form of `nodesSixteen`. -/
def nodesSixteenC : Array (Stark.Node Goldilocks) := #[.const ⟨16, by decide⟩]

/-- **Past the last node, the two node lookups differ**: the mirror reads the missing node `5` as
the constant `0`; CertiFRI returns `none`. -/
theorem lookupWidth_differs :
    sysNodeLookup nodesSixteen 5 = .const 0 ∧ nodesSixteenC[5]? = none := by
  constructor <;> decide

/-! ## The widths of a key -/

/-- The mirror's per-circuit canonical segmented `<ROM:w>` width (`CompressWrapPure.circuitMemsegWidth`),
evaluated directly on a CertiFRI `KeyCircuit`. -/
def mirrorKeyCircuitMemsegWidth (kc : KeyCircuit) : NatPair :=
  let c := keyCircuitToSysCircuit kc
  match c.lookups with
  | .nil => { fst := 0, snd := 0 }
  | .cons _ _ => circuitMemsegWidth c (buildAffs c.nodes .nil 0)

/-- Computable key-only parity check: every canonical segmented `<ROM:w>` width accepted by the
mirror's `circuitMemsegWidth` on a circuit of `k` is also accepted by CertiFRI's
`Pinned.keyCircuitMemsegWidth?` (`AdmissionSpec.circuitMemsegWidth?`). -/
def keyRomWidthsMirrorOk (k : Key) : Bool :=
  k.circuits.toList.all fun kc =>
    match kc.graph.lookups.toList with
    | [] => true
    | _ :: _ =>
      let mw := mirrorKeyCircuitMemsegWidth kc
      mw.fst != 1 || Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc == some mw.snd

theorem mirrorKeyCircuitMemsegWidth_eq {m : StarkWire.SysCircuit} {kc : KeyCircuit}
    (h : CircuitRel m kc) :
    (match m.lookups with
      | .nil => { fst := 0, snd := 0 }
      | .cons _ _ => circuitMemsegWidth m (buildAffs m.nodes .nil 0)) =
      mirrorKeyCircuitMemsegWidth kc := by
  rw [sysCircuit_eq_of_circuitRel h]
  rfl

theorem mem_of_natInList : ∀ {l : NatList} {x : Nat}, natInList l x = 1 → x ∈ natListToList l
  | .nil, _, h => by simp [natInList] at h
  | .cons y rest, x, h => by
    rcases natInList_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_natInList h)

/-- The mirror's widths: distinct, and exactly those reported by `mirrorKeyCircuitMemsegWidth`. -/
theorem systemRomWidths_spec : ∀ (cs : SysCircuitList) (kcs : List KeyCircuit),
    LRel CircuitRel (sysCircuitListToList cs) kcs →
      (natListToList (systemRomWidths cs)).Nodup ∧
        ∀ x, x ∈ natListToList (systemRomWidths cs) ↔
          ∃ kc ∈ kcs,
            (mirrorKeyCircuitMemsegWidth kc).fst = 1 ∧ (mirrorKeyCircuitMemsegWidth kc).snd = x
  | .nil, [], _ => ⟨List.nodup_nil, fun x => by simp [systemRomWidths, natListToList]⟩
  | .nil, _ :: _, hr => absurd hr id
  | .cons _ _, [], hr => absurd hr id
  | .cons c rest, kc :: kcs, ⟨hc, hr⟩ => by
    obtain ⟨ihn, ihm⟩ := systemRomWidths_spec rest kcs hr
    have e := mirrorKeyCircuitMemsegWidth_eq hc
    have step : systemRomWidths (.cons c rest) =
        let mw := mirrorKeyCircuitMemsegWidth kc
        if mw.fst == 1 then
          if natInList (systemRomWidths rest) mw.snd == 1 then systemRomWidths rest
          else .cons mw.snd (systemRomWidths rest)
        else systemRomWidths rest := by
      rw [show systemRomWidths (.cons c rest) =
          let mw : NatPair := match c.lookups with
            | .nil => { fst := 0, snd := 0 }
            | .cons _ _ => circuitMemsegWidth c (buildAffs c.nodes .nil 0)
          let tail := systemRomWidths rest
          if mw.fst == 1 then
            if natInList tail mw.snd == 1 then tail else .cons mw.snd tail
          else tail from rfl]
      dsimp only
      rw [e]
    rw [step]
    dsimp only
    by_cases h1 : (mirrorKeyCircuitMemsegWidth kc).fst = 1
    · have h1b : ((mirrorKeyCircuitMemsegWidth kc).fst == 1) = true := by simp [h1]
      rw [ite_eq_left h1b]
      set w := (mirrorKeyCircuitMemsegWidth kc).snd
      by_cases hmem : (natInList (systemRomWidths rest) w == 1) = true
      · rw [ite_eq_left hmem]
        simp only [beq_iff_eq] at hmem
        have hwm := (ihm w).mp (mem_of_natInList hmem)
        refine ⟨ihn, fun x => ?_⟩
        rw [ihm]
        constructor
        · rintro ⟨k, hk, hkf, hks⟩; exact ⟨k, List.mem_cons_of_mem _ hk, hkf, hks⟩
        · rintro ⟨k, hk, hkf, hks⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · rw [← hks]; exact hwm
          · exact ⟨k, hk, hkf, hks⟩
      · rw [ite_eq_right hmem]
        simp only [beq_iff_eq] at hmem
        have hnm : w ∉ natListToList (systemRomWidths rest) := fun h => hmem (natInList_of_mem h)
        refine ⟨List.nodup_cons.mpr ⟨hnm, ihn⟩, fun x => ?_⟩
        rw [show natListToList (.cons w (systemRomWidths rest)) =
          w :: natListToList (systemRomWidths rest) from rfl, List.mem_cons, ihm]
        constructor
        · rintro (rfl | ⟨k, hk, hkf, hks⟩)
          · exact ⟨kc, List.mem_cons_self, h1, rfl⟩
          · exact ⟨k, List.mem_cons_of_mem _ hk, hkf, hks⟩
        · rintro ⟨k, hk, hkf, hks⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact Or.inl hks.symm
          · exact Or.inr ⟨k, hk, hkf, hks⟩
    · have h1b : ((mirrorKeyCircuitMemsegWidth kc).fst == 1) = false := by
        simp [beq_eq_false_iff_ne, h1]
      rw [ite_eq_right (by simp [h1b])]
      refine ⟨ihn, fun x => ?_⟩
      rw [ihm]
      constructor
      · rintro ⟨k, hk, hkf, hks⟩; exact ⟨k, List.mem_cons_of_mem _ hk, hkf, hks⟩
      · rintro ⟨k, hk, hkf, hks⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact absurd hkf h1
        · exact ⟨k, hk, hkf, hks⟩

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

private theorem nodup_length_le_of_subset :
    ∀ {l₁ l₂ : List Nat}, l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hx : x ∈ l₂ := hsub x List.mem_cons_self
    have hsub' : ∀ y, y ∈ xs → y ∈ l₂.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem _ hy))
    have ih := nodup_length_le_of_subset hnd.2 hsub'
    have her : (l₂.erase x).length = l₂.length - 1 := List.length_erase_of_mem hx
    have hpos : 0 < l₂.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-- **The widths of the two keys**: under `keyRomWidthsMirrorOk k = true`, the mirror's
`systemRomWidths` is a duplicate-free subset of CertiFRI's `keyRomWidths`, and its length is at
most `(keyRomWidths k).size`. -/
theorem systemRomWidths_subset_keyRomWidths {m : SysKey} {k : Key} (hrel : SysKeyRel m k)
    (hrom : keyRomWidthsMirrorOk k = true) :
    (∀ x, x ∈ natListToList (systemRomWidths m.circuits) →
        x ∈ (Ix.Cert.MultiStark.Pinned.keyRomWidths k).toList) ∧
      (natListToList (systemRomWidths m.circuits)).length ≤
        (Ix.Cert.MultiStark.Pinned.keyRomWidths k).size := by
  obtain ⟨hn1, hm1⟩ := systemRomWidths_spec m.circuits k.circuits.toList hrel.2.1
  obtain ⟨_, hm2⟩ := keyRomWidths_spec k
  have hsub : ∀ x, x ∈ natListToList (systemRomWidths m.circuits) →
      x ∈ (Ix.Cert.MultiStark.Pinned.keyRomWidths k).toList := by
    intro x hx
    obtain ⟨kc, hkc, hfst, hsnd⟩ := (hm1 x).mp hx
    rw [hm2]
    refine ⟨kc, hkc, ?_⟩
    unfold keyRomWidthsMirrorOk at hrom
    rw [List.all_eq_true] at hrom
    have hkc' := hrom kc hkc
    cases hlks : kc.graph.lookups.toList with
    | nil =>
      simp [mirrorKeyCircuitMemsegWidth, keyCircuitToSysCircuit, hlks, listToSysLookupList] at hfst
    | cons _ _ =>
      simp only [hlks, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hkc'
      rcases hkc' with hne | heq
      · exact absurd hfst hne
      · rw [← hsnd]; exact heq
  refine ⟨hsub, ?_⟩
  rw [← Array.length_toList]
  exact nodup_length_le_of_subset hn1 hsub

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

/-- **The message policy**: for a key satisfying `keyRomWidthsMirrorOk`, with no forbidden
non-canonical `MEMSEG = 16` lookup and no unsegmented `<ROM:w>` circuit, and messages `msgs`
related to the mirror's `ms` (with words of bytes), the mirror's checks of `ms`
(`assertClosurePairs`, `assertClosureWidthsLoop` at `systemRomWidths` and the pair bound) give
CertiFRI's `Pinned.messagesOk` for `shards` shards. -/
theorem messagesOk_of_mirror {m : SysKey} {k : Key} (hrel : SysKeyRel m k)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hnomem : Ix.Cert.MultiStark.Pinned.keyHasForbiddenMemseg k = false)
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
  obtain ⟨hsub, hlenW⟩ := systemRomWidths_subset_keyRomWidths hrel hrom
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
  simp only [hunseg, hnomem, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨hcp, ?_⟩, fun i hi => ?_⟩
  · have e1 : natListLen (systemRomWidths m.circuits) ≤
        (Ix.Cert.MultiStark.Pinned.keyRomWidths k).size := by
      rw [natListLen_eq]; exact hlenW
    have hmul : shards * natListLen (systemRomWidths m.circuits) ≤
        shards * (Ix.Cert.MultiStark.Pinned.keyRomWidths k).size :=
      Nat.mul_le_mul_left shards e1
    rw [← hlen]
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
    have hmem := hsub _ (mem_of_natInList hnat)
    have hx : msgs[2 * i]?.bind (fun x => x.args[1]?) = some w := by
      rw [hb]
      show b.args[1]? = some w
      rw [hba]
      rfl
    rw [hx]
    exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hmem)

end WireBridge
