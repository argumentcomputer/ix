import Ix.Cert.Aggr.RelativizedQrom
import Ix.Cert.Aggr.V7ReceiptTree

/-! # Reconstructing ordered v7 receipts from extracted node witnesses

The database extractor can stop at an internal node when its depth reaches
zero. `Full` excludes precisely that truncation. The interpretation of each
successful witness must identify its own output, its ordered child requests
and the local verifier checks and execution. The reconstruction uses only
that node and its extracted children. It never searches by digest.

This is a deterministic consequence of successful, locally valid extraction.
Obtaining those witnesses from a terminal verifier run is a separate premise.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Ix.Cert.Aggr.V7Child.ReceiptTree

open Ix.Cert.Aggr.RelativizedQrom

/-- One node stores immediate child outputs, without their subtrees. -/
inductive Layer where
  | leaf (claim : Ix.Claim) (env : ByteArray)
  | wrap (r : EntryReceipt) (child : PairChild)
  | pair (r : EntryReceipt) (left right : PairChild)
  | quad (r : EntryReceipt) (a b c d : PairChild)

def layer : ReceiptTree → Layer
  | .leaf c env => .leaf c env
  | .wrap r x => .wrap r x.output
  | .pair r x y => .pair r x.output y.output
  | .quad r a b c d => .quad r a.output b.output c.output d.output

def Layer.output : Layer → PairChild
  | .leaf c env => .leaf c env
  | .wrap r _ | .pair r _ _ | .quad r _ _ _ _ => .recursive r.statement r.envelope

/-- Even a hiding receipt requests transparent children. -/
def Layer.slots : Layer → List (Bool × PairChild)
  | .leaf .. => []
  | .wrap _ x => [(false, x)]
  | .pair _ x y => [(false, x), (false, y)]
  | .quad _ a b c d => [(false, a), (false, b), (false, c), (false, d)]

def Layer.runs (s : Checked) (k : WrapKeys) (vm : ByteArray → Prop) : Layer → Prop
  | .leaf _ env => vm env
  | .wrap r _ | .pair r _ _ | .quad r _ _ _ _ => r.observed s k

/-- The two checks inspect this node and its immediate child outputs only.
Quantifying over fillings with these outputs reuses the actual checks. -/
def Layer.Evidence (s : Checked) (k : WrapKeys) (zkKey : ByteArray) (vm : ByteArray → Prop)
    (zk : Bool) (w : Layer) : Prop :=
  w.runs s k vm ∧ ∀ t : ReceiptTree, t.layer = w →
    t.matchesCalls k zk = true ∧ t.verifyHere k zkKey zk = .ok ()

variable {N W : Type} {s : Checked} {k : WrapKeys} {zkKey : ByteArray}
  {vm : ByteArray → Prop} {zk : Bool}

private theorem layer_congr {x t : ReceiptTree} (same : x.layer = t.layer) :
    x.output = t.output ∧ x.matchesCalls k zk = t.matchesCalls k zk := by
  cases x <;> cases t <;> simp [layer] at same
  · obtain ⟨rfl, rfl⟩ := same
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, a⟩ := same
    exact ⟨rfl, by simp only [matchesCalls, a]⟩
  · obtain ⟨rfl, a, b⟩ := same
    exact ⟨rfl, by simp only [matchesCalls, a, b]⟩
  · obtain ⟨rfl, a, b, c, d⟩ := same
    exact ⟨rfl, by simp only [matchesCalls, a, b, c, d]⟩

/-- One instance of the verifier and call checks suffices. No evidence
about the executions or acceptance of descendants is required here. -/
theorem evidence_iff (t : ReceiptTree) :
    t.layer.Evidence s k zkKey vm zk ↔ t.layer.runs s k vm ∧
      t.matchesCalls k zk = true ∧ t.verifyHere k zkKey zk = .ok () := by
  refine ⟨fun h => ⟨h.1, h.2 t rfl⟩, fun h => ⟨h.1, ?_⟩⟩
  intro x same
  obtain ⟨out, calls⟩ := layer_congr (k := k) (zk := zk) same
  rw [calls, verifyHere, out]
  exact h.2

/-- Traversal may stop at a leaf before the budget is exhausted. At the
cutoff there must be no unvisited children. -/
def Full (childrenOf : N → List N) : N → Nat → Prop
  | n, 0 => childrenOf n = []
  | n, d + 1 => ∀ c ∈ childrenOf n, Full childrenOf c d

private def attach : Layer → List ReceiptTree → Option ReceiptTree
  | .leaf c e, [] => some (.leaf c e)
  | .wrap r _, [x] => some (.wrap r x)
  | .pair r _ _, [x, y] => some (.pair r x y)
  | .quad r _ _ _ _, [a, b, c, d] => some (.quad r a b c d)
  | _, _ => none

/-- Missing children and subtrees extending past the supplied depth fail.
The theorem below ties the filled slots to the precise requested outputs. -/
def rebuild (project : W → Layer) : Nat → ExtractedTree W → Option ReceiptTree
  | 0, .node w [] => attach (project w) []
  | 0, .node _ (_ :: _) => none
  | d + 1, .node w ts => (mapMOption (rebuild project d) ts).bind (attach (project w))

private def childKey (t : ReceiptTree) := (false, t.output)

private theorem headSlot {cs : List ReceiptTree} {a : PairChild} {slots : List (Bool × PairChild)}
    (h : cs.map childKey = (false, a) :: slots) :
    ∃ t ts, cs = t :: ts ∧ t.output = a ∧ ts.map childKey = slots := by
  cases cs with
  | nil => contradiction
  | cons x xs =>
    simp only [List.map_cons, childKey, List.cons.injEq, Prod.mk.injEq] at h
    exact ⟨x, xs, rfl, h.1.2, h.2⟩

private theorem fill {w : Layer} {cs : List ReceiptTree} (order : cs.map childKey = w.slots) :
    ∃ t, attach w cs = some t ∧ t.layer = w ∧ t.children = cs := by
  cases w with
  | leaf c e =>
    have nil : cs = [] := List.map_eq_nil_iff.mp order
    subst cs
    exact ⟨.leaf c e, rfl, rfl, rfl⟩
  | wrap r x =>
    obtain ⟨a, as, rfl, rfl, h⟩ := headSlot order
    have nil : as = [] := List.map_eq_nil_iff.mp h
    subst as
    exact ⟨.wrap r a, rfl, rfl, rfl⟩
  | pair r x y =>
    obtain ⟨a, as, rfl, rfl, ha⟩ := headSlot order
    obtain ⟨b, bs, rfl, rfl, hb⟩ := headSlot ha
    have nil : bs = [] := List.map_eq_nil_iff.mp hb
    subst bs
    exact ⟨.pair r a b, rfl, rfl, rfl⟩
  | quad r x y z u =>
    obtain ⟨a, as, rfl, rfl, ha⟩ := headSlot order
    obtain ⟨b, bs, rfl, rfl, hb⟩ := headSlot ha
    obtain ⟨c, cs, rfl, rfl, hc⟩ := headSlot hb
    obtain ⟨d, ds, rfl, rfl, hd⟩ := headSlot hc
    have nil : ds = [] := List.map_eq_nil_iff.mp hd
    subst ds
    exact ⟨.quad r a b c d, rfl, rfl, rfl⟩

private theorem complete {w : Layer} {cs : List ReceiptTree}
    (evidence : w.Evidence s k zkKey vm zk) (order : cs.map childKey = w.slots)
    (rest : ∀ t ∈ cs, t.checkReceipts k zkKey false = true ∧ t.Executions s k vm) :
    ∃ t, attach w cs = some t ∧ t.output = w.output ∧
      t.checkReceipts k zkKey zk = true ∧ t.Executions s k vm := by
  obtain ⟨t, built, rfl, rfl⟩ := fill order
  obtain ⟨calls, ok⟩ := evidence.2 t rfl
  have ran := evidence.1
  refine ⟨t, built, by cases t <;> rfl, ?_⟩
  rw [checkReceipts.eq_def, calls, ok]
  cases t <;> simp only [children, List.forall_mem_cons] at rest
  · exact ⟨rfl, ran⟩
  · exact ⟨by simp only [rest.1.1]; rfl, ran, rest.1.2⟩
  · obtain ⟨⟨ca, ra⟩, ⟨cb, rb⟩, _⟩ := rest
    exact ⟨by simp only [ca, cb]; rfl, ran, ra, rb⟩
  · obtain ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ⟨cc, rc⟩, ⟨cd, rd⟩, _⟩ := rest
    exact ⟨by simp only [ca, cb, cc, cd]; rfl, ran, ra, rb, rc, rd⟩

private theorem collect {α : Type} {xs : List N} {ys : List α}
    {f : N → Option α} {g : α → Option ReceiptTree} {P : α → Prop}
    {Q : ReceiptTree → Prop} {key : N → Bool × PairChild}
    (mapped : mapMOption f xs = some ys) (valid : ∀ y ∈ ys, P y)
    (each : ∀ i ∈ xs, ∀ y, f i = some y → P y →
      ∃ t, g y = some t ∧ childKey t = key i ∧ Q t) :
    ∃ ts, mapMOption g ys = some ts ∧ ts.map childKey = xs.map key ∧ ∀ t ∈ ts, Q t := by
  induction xs generalizing ys with
  | nil =>
    simp only [mapMOption, Option.some.injEq] at mapped
    subst ys
    exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | cons i is ih =>
    cases hi : f i with
    | none => simp [mapMOption, hi] at mapped
    | some y =>
      cases hr : mapMOption f is with
      | none => simp [mapMOption, hi, hr] at mapped
      | some us =>
        simp only [mapMOption, hi, hr, Option.some.injEq] at mapped
        subst ys
        obtain ⟨t, built, eq, qt⟩ := each i List.mem_cons_self y hi (valid y List.mem_cons_self)
        obtain ⟨ts, built', eq', qts⟩ := ih hr
          (fun u hu => valid u (List.mem_cons_of_mem _ hu))
          (fun j hj => each j (List.mem_cons_of_mem _ hj))
        exact ⟨t :: ts, by simp only [mapMOption, built, built'], by simp only [List.map_cons, eq, eq'],
          List.forall_mem_cons.mpr ⟨qt, qts⟩⟩

private theorem transparentSlot {a : Bool × PairChild} {w : Layer} (h : a ∈ w.slots) :
    a.1 = false := by
  cases w <;> simp only [Layer.slots, List.mem_cons, List.not_mem_nil, or_false] at h
  · subst a; rfl
  · rcases h with rfl | rfl <;> rfl
  · rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- A successful full traversal with valid local witnesses yields the
actual receipt checks and executions. The key may retain a separate
node identity for each occurrence, even for byte-identical children. -/
theorem fromExtraction {X Y : Type*}
    {read : (X → Option Y) → N → Option W} {next : (X → Option Y) → N → List N}
    {db : X → Option Y} {valid : W → Prop} {n : N} {d : Nat} {rose : ExtractedTree W}
    (key : N → Bool × PairChild) (project : W → Layer)
    (localOk : ∀ i w, read db i = some w → valid w →
      (project w).output = (key i).2 ∧ (next db i).map key = (project w).slots ∧
      (project w).Evidence s k zkKey vm (key i).1)
    (depth : Full (next db) n d)
    (extracted : extractFromDbGen read next db n d = some rose) (good : rose.AllValid valid) :
    ∃ t, rebuild project d rose = some t ∧ t.output = (key n).2 ∧
      t.checkReceipts k zkKey (key n).1 = true ∧ t.Executions s k vm := by
  induction d generalizing n rose with
  | zero =>
    cases hw : read db n with
    | none => simp [extractFromDbGen, hw] at extracted
    | some w =>
      simp only [extractFromDbGen, hw, Option.map_some, Option.some.injEq] at extracted
      subst rose
      rw [ExtractedTree.AllValid] at good
      obtain ⟨out, slots, evidence⟩ := localOk n w hw good.1
      rw [Full] at depth
      rw [depth, List.map_nil] at slots
      obtain ⟨t, filled, eq, result⟩ := complete (cs := []) evidence slots (fun _ h => by cases h)
      exact ⟨t, by rw [rebuild]; exact filled, eq.trans out, result⟩
  | succ d ih =>
    cases hw : read db n with
    | none => simp [extractFromDbGen, hw] at extracted
    | some w =>
      cases hm : mapMOption (fun c => extractFromDbGen read next db c d) (next db n) with
      | none => simp [extractFromDbGen, hw, hm] at extracted
      | some ts =>
        simp only [extractFromDbGen, hw, hm, Option.some.injEq] at extracted
        subst rose
        rw [ExtractedTree.AllValid] at good
        obtain ⟨out, slots, evidence⟩ := localOk n w hw good.1
        rw [Full] at depth
        obtain ⟨cs, built, order, done⟩ := collect (g := rebuild project d) (key := key)
          (Q := fun x => x.checkReceipts k zkKey false = true ∧ x.Executions s k vm)
          hm good.2 (by
            intro i hi y hy vy
            have mode : (key i).1 = false :=
              transparentSlot (w := project w) (slots ▸ List.mem_map_of_mem hi)
            obtain ⟨t, ht, output, checked, ran⟩ := ih (depth i hi) hy vy
            rw [mode] at checked
            exact ⟨t, ht, Prod.ext mode.symm output, checked, ran⟩)
        obtain ⟨t, filled, eq, result⟩ := complete evidence (order.trans slots) done
        exact ⟨t, by rw [rebuild, built, Option.bind_some]; exact filled, eq.trans out, result⟩

/-- info: 'Ix.Cert.Aggr.V7Child.ReceiptTree.fromExtraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fromExtraction

/-- info: 'Ix.Cert.Aggr.V7Child.ReceiptTree.evidence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evidence_iff

/- Structural controls for repeated slots, a truncated internal node and
a missing leaf. No verifier success is postulated for these witnesses. -/
section

private def fixtureRead (r : EntryReceipt) (c : Ix.Claim)
    (db : Unit → Option Unit) : Nat → Option Layer
  | 0 => some (.quad r (.recursive r.statement r.envelope) (.leaf c ⟨#[5]⟩)
      (.recursive r.statement r.envelope) (.leaf c ⟨#[7]⟩))
  | 1 => some (.pair r (.leaf c ⟨#[4]⟩) (.leaf c ⟨#[5]⟩))
  | 2 => some (.wrap r (.leaf c ⟨#[6]⟩))
  | 4 => some (.leaf c ⟨#[4]⟩)
  | 5 => some (.leaf c ⟨#[5]⟩)
  | 6 => (db ()).map fun _ => .leaf c ⟨#[6]⟩
  | 7 => some (.leaf c ⟨#[7]⟩)
  | _ => none

private def fixtureNext (_ : Unit → Option Unit) : Nat → List Nat
  | 0 => [1, 5, 2, 7]
  | 1 => [4, 5]
  | 2 => [6]
  | _ => []

private def fixture (r : EntryReceipt) (c : Ix.Claim) (record : Option Unit) (d : Nat) :=
  extractFromDbGen (fixtureRead r c) fixtureNext (fun _ => record) 0 d

example (r : EntryReceipt) (c : Ix.Claim) :
    ((fixture r c (some ()) 2).bind (rebuild id 2)).map leaves =
      some [(c, ⟨#[4]⟩), (c, ⟨#[5]⟩), (c, ⟨#[5]⟩), (c, ⟨#[6]⟩), (c, ⟨#[7]⟩)] := by
  rfl

example (r : EntryReceipt) (c : Ix.Claim) :
    (fixture r c (some ()) 1).isSome = true ∧
    (fixture r c (some ()) 1).bind (rebuild id 1) = none := ⟨rfl, rfl⟩

example (r : EntryReceipt) (c : Ix.Claim) : fixture r c none 2 = none := rfl

end

end Ix.Cert.Aggr.V7Child.ReceiptTree
