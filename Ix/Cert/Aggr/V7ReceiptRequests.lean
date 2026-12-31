import Ix.Cert.Aggr.V7ReceiptTraversal

/-! # Position-indexed v7 receipt requests

A proposed opening supplies local calls and child outputs for an aggregation
receipt. The requested statement, envelope, hiding mode and slot number come
from the parent. A VM receipt has no child slots. The proposal has no database
argument. The walk checks its declared answers in occurrence order.

This is an interface for checking a proposed extraction. It does not produce
the trace of an aggregation circuit from a proof. The proposal must account
for the queries needed to justify the actual local execution.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Ix.Cert.Aggr.V7Child.ReceiptTree

open Aiur Aiur.Generic
open Ix.Cert.Aggr.RelativizedQrom
open _root_.MultiStark (F)

/-- A label for one occurrence. Equal outputs at different positions
remain separate requests. The newest slot is stored first. -/
structure Request (A : Type) where
  context : A
  revPath : List Nat
  mode : Bool
  output : PairChild

/-- Only the immediate child outputs, in argument order. -/
inductive JoinInputs where
  | wrap (child : PairChild)
  | pair (left right : PairChild)
  | quad (a b c d : PairChild)

structure JoinOpening where
  heap : Heap F
  calls : Calls
  inputs : JoinInputs

namespace Request

variable {A : Type} {X Y : Type*}

def root (a : A) (zk : Bool) (out : ByteArray × ByteArray) : Request A :=
  ⟨a, [], zk, .recursive out.1 out.2⟩

def label (n : Request A) := (n.mode, n.output)

/-- Use the statement and proof of this request. A proposed parent supplies
the child outputs. This does not recover a prover's hidden proof bytes. -/
def asLayer (n : Request A) (opening : JoinOpening) : Layer :=
  match n.output with
  | .leaf c e => .leaf c e
  | .recursive statement env =>
    let r : EntryReceipt := ⟨statement, env, opening.heap, opening.calls⟩
    match opening.inputs with
    | .wrap a => .wrap r a
    | .pair a b => .pair r a b
    | .quad a b c d => .quad r a b c d

theorem asLayer_output (n : Request A) (opening : JoinOpening) :
    (n.asLayer opening).output = n.output := by
  unfold asLayer
  cases n.output <;> cases opening.inputs <;> rfl

/-- The plan can depend on the public output and position. An entry is
interpreted only with its declared answers. The proof-side read checks that same list again. The traversal log
accounts for one walk and does not measure the work of producing the proposal. -/
structure Plan (A : Type) (X Y : Type*) where
  queries : Request A → List (X × Y)
  openJoin : Request A → List Y → JoinOpening

def Plan.layer (p : Plan A X Y) (n : Request A) : Layer :=
  n.asLayer (p.openJoin n ((p.queries n).map Prod.snd))

private def number (n : Request A) (i : Nat) (slot : Bool × PairChild) : Request A :=
  ⟨n.context, i :: n.revPath, slot.1, slot.2⟩

def Plan.children (p : Plan A X Y) (n : Request A) : List (Request A) :=
  (p.layer n).slots.zipIdx.map fun z => number n z.2 z.1

/-- Child selection uses no additional database reads. -/
def Plan.next (p : Plan A X Y) (_db : X → Option Y) := p.children

theorem child_at (p : Plan A X Y) (n : Request A) (i : Nat) :
    (p.children n)[i]? = (p.layer n).slots[i]?.map (number n i) := by
  simp [Plan.children, List.getElem?_zipIdx, Option.map_map, Function.comp_def]

theorem labels (p : Plan A X Y) (n : Request A) :
    (p.children n).map label = (p.layer n).slots := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, child_at]
  cases (p.layer n).slots[i]? <;> rfl

/-- Local witness required by the adaptive extractor. Each declared query
must have its own recorded answer, including at a leaf. -/
def Plan.read [DecidableEq Y] (p : Plan A X Y) (db : X → Option Y) (n : Request A) :
    Option (Bool × Layer) :=
  if (p.queries n).all (fun q => decide (db q.1 = some q.2)) then some (n.mode, p.layer n)
  else none

variable [DecidableEq Y]

theorem read_iff {p : Plan A X Y} {db : X → Option Y} {n : Request A} {w : Bool × Layer} :
    p.read db n = some w ↔
    (∀ q ∈ p.queries n, db q.1 = some q.2) ∧ (n.mode, p.layer n) = w := by
  simp only [Plan.read, List.all_eq_true, decide_eq_true_eq]
  split
  · rename_i ok
    exact ⟨fun h => ⟨ok, Option.some.inj h⟩, fun h => congrArg some h.2⟩
  · rename_i bad
    exact ⟨fun h => by contradiction, fun h => False.elim (bad h.1)⟩

theorem readable (p : Plan A X Y) (db : X → Option Y) (n : Request A)
    (recorded : ∀ q ∈ p.queries n, db q.1 = some q.2) : (p.read db n).isSome = true := by
  rw [read_iff.mpr ⟨recorded, rfl⟩]
  rfl

/-- Output, mode and all numbered child requests are obtained by construction. -/
theorem local_link {p : Plan A X Y} {db : X → Option Y} {n : Request A} {w : Bool × Layer}
    (read : p.read db n = some w) :
    w.2.output = n.output ∧ (p.next db n).map label = w.2.slots ∧ w.1 = n.mode := by
  obtain rfl := (read_iff.mp read).2
  exact ⟨asLayer_output _ _, labels _ _, rfl⟩

def Valid (s : Checked) (k : WrapKeys) (zkKey : ByteArray) (vm : ByteArray → Prop)
    (w : Bool × Layer) : Prop :=
  w.2.Evidence s k zkKey vm w.1

theorem reconstructed {s : Checked} {k : WrapKeys} {zkKey : ByteArray}
    {vm : ByteArray → Prop} {p : Plan A X Y} {db : X → Option Y} {n : Request A}
    {d : Nat} {rose : ExtractedTree (Bool × Layer)}
    (full : Full p.children n d)
    (found : extractFromDbGen p.read p.next db n d = some rose)
    (good : rose.AllValid (Valid s k zkKey vm)) :
    ∃ t, rebuild Prod.snd d rose = some t ∧ t.output = n.output ∧
      t.checkReceipts k zkKey n.mode = true ∧ t.Executions s k vm := by
  refine fromExtraction label Prod.snd (fun i w read typed => ?_) full found good
  obtain ⟨out, slots, mode⟩ := local_link read
  refine ⟨out, slots, ?_⟩
  change w.2.Evidence s k zkKey vm i.mode
  rw [← mode]
  exact typed

/-- Successful traversal and the validity of the reached openings suffice.
An unrelated proposal elsewhere in the database imposes no obligation.
The query trace and exact credit refer to the same traversal. -/
theorem of_walk {s : Checked} {k : WrapKeys} {zkKey : ByteArray}
    {vm : ByteArray → Prop} {p : Plan A X Y} {db : X → Option Y} {n : Request A}
    {budget : V7VerifierQueryBudget} {d : Nat} {qs : List (X × Y)} {credit : Nat}
    (passed : walk p.next p.queries budget db n d = some (qs, credit))
    (valid : ∀ m, Reached p.children n m → (p.layer m).Evidence s k zkKey vm m.mode) :
    qs = treeQueryList p.next p.queries db n d ∧ qs.length + credit = budget.nvTreeResolve ∧
      ∃ t : ReceiptTree, t.output = n.output ∧ t.checkReceipts k zkKey n.mode = true ∧ t.Executions s k vm := by
  obtain ⟨recorded, full, log, used⟩ := (walk_eq_some_iff _ _ _ _ _ _).mp passed
  obtain ⟨rose, found⟩ := extractFromDbGen_some_of_treePreimagesInDbGen
    p.read p.next p.queries (readable p) db d n recorded.2
  have good : rose.AllValid (Valid s k zkKey vm) := by
    apply valid_of_reached found
    intro m here w read
    rw [← (read_iff.mp read).2]
    exact valid m here
  obtain ⟨t, _, out, ok, runs⟩ := reconstructed full found good
  exact ⟨log, used, t, out, ok, runs⟩

/- Two identical outputs have different path indices. The left and right
requests use different recorded answers, in order, and both count. -/
private def sample : Request Unit := root () true ("s".toUTF8, "proof".toUTF8)

private def repeated : PairChild := .leaf (.contains Address.zero Address.zero) ByteArray.empty

private def testPlan : Plan Unit Nat Nat where
  queries n := match n.revPath with
    | [] => [(0, 4)]
    | i :: _ => [(i+1, i+5)]
  openJoin _ _ := ⟨[], [], .pair repeated repeated⟩

private def answers (x : Nat) := some (x + 4)
private def testWalk (credit depth : Nat) (db : Nat → Option Nat) :=
  walk testPlan.next testPlan.queries ⟨1, credit⟩ db sample depth

#guard (testPlan.children sample).map (·.revPath) == [[0], [1]]
#guard (testPlan.children sample).all (fun n => !n.mode)
#guard testWalk 4 1 answers == some ([(0,4), (1,5), (2,6)], 1)
#guard (testWalk 2 1 answers).isNone
#guard (testWalk 4 0 answers).isNone
#guard (testWalk 4 1 (fun i => if i == 2 then none else answers i)).isNone
#guard (testWalk 4 1 (fun i => if i == 1 then some 6 else answers i)).isNone
#guard (testPlan.read answers sample).isSome
#guard (testPlan.read (fun _ => none) sample).isNone

/-- info: 'Ix.Cert.Aggr.V7Child.ReceiptTree.Request.read_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_iff

/-- info: 'Ix.Cert.Aggr.V7Child.ReceiptTree.Request.local_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms local_link

/-- info: 'Ix.Cert.Aggr.V7Child.ReceiptTree.Request.reconstructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reconstructed

/-- info: 'Ix.Cert.Aggr.V7Child.ReceiptTree.Request.of_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_walk

end Request
end Ix.Cert.Aggr.V7Child.ReceiptTree
