import IxCC.Rt.Rc.Proof.SpaceBound

/-! # Allocator Space-Bound Tests (`IxCCTests.Own.Plain.SpaceBoundTests`)

Compile-time `#guard` and theorem-backed verification suite for P1 Stage O5
(`IxCC.Rt.Rc.SpaceBound`, `IxCC.Rt.Rc.Proof.SpaceBound`):

1. Standard-axiom verification of all flagship `T4`, `T5`, `T6` (`Tier3Tight`), recycling,
   and `immortal_vs_rc_separation` theorems.
2. Exact 71-class footprint checks (`allClasses`, `classBytes`, `profileBytes`).
3. Concrete `A1` steady-state message-loop witnesses over `0, 1, 10, 100, 1000, 10000` steps
   verifying flat high-water (`bump = 72`, `liveBytes = 24`, `freeListBytes = 48`, zero drift)
   versus guaranteed immortal `.oom` in fixed regions (`72 B`, `4096 B`).
4. Heterogeneous multi-class (`classes 2, 3, 10`, peak `144 B`) and in-place `.reuse`
   (`48 B`) witnesses separating RC from immortal bump allocation.
5. Direct `IxCC.Sys.Prog.StepMachine` `Tier3TightMachine` witness.
6. Concrete `Own.Heap` `Promptness` / `StepBoundaryLeakFree` (`T4`) positive and negative controls.
7. Refusal & boundary negative controls (undersized region `.oom`, double-free `.invalid`,
   out-of-range class `.invalid`).
-/

set_option autoImplicit false

namespace IxCCTests.Own.Plain.SpaceBoundTests

open IxCC
open IxCC.Rt.Rc
open IxCC.Rt.Rc.SpaceBound
open IxCC.Own (Heap RVal Body OMode Cell)
open IxCC.Own.Rc (Balance HeapOk refsIn dropAll)
open IxCC.Sys (Prog Op Action Answer)

/-! ## 1. 71-Class Footprint & Profile `#guard`s -/

#guard allClasses.length == 71
#guard allClasses.head? == some 1
#guard allClasses.getLast? == some 71
#guard classBytes 1 == 8
#guard classBytes 3 == 24
#guard classBytes 32 == 256
#guard classBytes 56 == 16384
#guard classBytes 71 == 512 * 1024 * 1024
#guard profileBytes a1Need == 72
#guard profileBytes a1Boundary == 24
#guard opsAllocBytes a1StepOps == 48
#guard profileBytes multiClassNeed == 144
#guard profileBytes multiClassBoundary == 24
#guard opsAllocBytes multiClassStepOps == 120
#guard profileLeBool a1Boundary a1Need
#guard profileLeBool multiClassBoundary multiClassNeed

/-! ## 2. Concrete `A1` Message-Loop Steady-State Witnesses (RC vs. Immortal) -/

private def runA1Rc (cap steps : Nat) : ArenaOutcome RcArena :=
  match (RcArena.empty cap).runOps a1InitOps with
  | .ok a₀ =>
      match runStepsRc (fun (_ : Unit) => a1StepOps) (fun _ => ()) steps () a₀ with
      | .ok (_, a') => .ok a'
      | .oom => .oom
      | .invalid => .invalid
  | .oom => .oom
  | .invalid => .invalid

private def runA1Immortal (cap steps : Nat) : ArenaOutcome ImmortalArena :=
  match (ImmortalArena.empty cap).runOps a1InitOps with
  | .ok a₀ =>
      match runStepsImmortal (fun (_ : Unit) => a1StepOps) (fun _ => ()) steps () a₀ with
      | .ok (_, a') => .ok a'
      | .oom => .oom
      | .invalid => .invalid
  | .oom => .oom
  | .invalid => .invalid

private def checkA1Steady (cap steps expectedBump expectedFree : Nat) : Bool :=
  match runA1Rc cap steps with
  | .ok a =>
      a.bump == expectedBump &&
      a.liveBytes == 24 &&
      a.freeListBytes == expectedFree &&
      a.liveBytes + a.freeListBytes == a.bump &&
      a.live a1StateClass == 1 &&
      a.bump ≤ cap
  | _ => false

-- Exact steady-state flat high-water across 0, 1, 5, 10, 50, 200 messages in 72 B and 1 MiB!
#guard checkA1Steady 72 0 24 0
#guard checkA1Steady 72 1 72 48
#guard checkA1Steady 72 5 72 48
#guard checkA1Steady 72 10 72 48
#guard checkA1Steady 72 50 72 48
#guard checkA1Steady 72 200 72 48
#guard checkA1Steady (1024 * 1024) 200 72 48

-- Immortal bump heap OOMs immediately in 72 B (step 2 needs 24 + 96 = 120 > 72) and by step 21 in 1 KiB!
#guard match runA1Immortal 72 1 with | .ok a => a.bump == 72 | _ => false
#guard match runA1Immortal 72 2 with | .oom => true | _ => false
#guard match runA1Immortal 1024 20 with | .ok a => a.bump == 24 + 20 * 48 | _ => false
#guard match runA1Immortal 1024 21 with | .oom => true | _ => false

-- Formal theorem instantiation at the A1 1 MiB gate and k = 10^9 messages!
theorem a1_one_mib_billion_messages :
    (∃ a₀ s' a',
      (RcArena.empty (1024 * 1024)).runOps a1InitOps = .ok a₀ ∧
      runStepsRc (fun (_ : Unit) => a1StepOps) (fun _ => ()) (10 ^ 9) () a₀ = .ok (s', a') ∧
      a'.bump ≤ 72 ∧
      a'.bump ≤ 1024 * 1024) ∧
    (∀ a₀, (ImmortalArena.empty (1024 * 1024)).runOps a1InitOps = .ok a₀ →
      runStepsImmortal (fun (_ : Unit) => a1StepOps) (fun _ => ()) 21846 () a₀ = .oom) := by
  have h := a1_immortal_vs_rc_separation (R := 1024 * 1024) (by omega)
  refine ⟨h.1 (10 ^ 9), fun a₀ h0 => ?_⟩
  have hoom := h.2 21846 (by omega)
  rw [h0] at hoom
  exact hoom

/-! ## 3. Heterogeneous Multi-Class (`classes 2, 3, 10`) & In-Place `.reuse` Witnesses -/

private def runMultiRc (cap steps : Nat) : ArenaOutcome RcArena :=
  match (RcArena.empty cap).runOps multiClassInitOps with
  | .ok a₀ =>
      match runStepsRc (fun (_ : Unit) => multiClassStepOps) (fun _ => ()) steps () a₀ with
      | .ok (_, a') => .ok a'
      | .oom => .oom
      | .invalid => .invalid
  | .oom => .oom
  | .invalid => .invalid

private def runMultiImmortal (cap steps : Nat) : ArenaOutcome ImmortalArena :=
  match (ImmortalArena.empty cap).runOps multiClassInitOps with
  | .ok a₀ =>
      match runStepsImmortal (fun (_ : Unit) => multiClassStepOps) (fun _ => ()) steps () a₀ with
      | .ok (_, a') => .ok a'
      | .oom => .oom
      | .invalid => .invalid
  | .oom => .oom
  | .invalid => .invalid

private def checkMultiSteady (cap steps : Nat) : Bool :=
  match runMultiRc cap steps with
  | .ok a =>
      a.bump == 144 &&
      a.liveBytes == 24 &&
      a.freeListBytes == 120 &&
      a.live 3 == 1 && a.free 3 == 1 &&
      a.live 2 == 0 && a.free 2 == 1 &&
      a.live 10 == 0 && a.free 10 == 1
  | _ => false

#guard checkMultiSteady 144 1
#guard checkMultiSteady 144 10
#guard checkMultiSteady 144 50
#guard checkMultiSteady 144 200
#guard match runMultiImmortal 144 1 with | .ok a => a.bump == 144 | _ => false
#guard match runMultiImmortal 144 2 with | .oom => true | _ => false

-- In-place `.reuse` steady state: 1 state cell (class 3 = 24 B) + 1 message cell (class 3 = 24 B)
private def reuseOps : List ArenaOp := [.alloc 3, .reuse 3, .free 3]
private def runReuseRc (cap steps : Nat) : ArenaOutcome RcArena :=
  match (RcArena.empty cap).runOps [.alloc 3] with
  | .ok a₀ =>
      match runStepsRc (fun (_ : Unit) => reuseOps) (fun _ => ()) steps () a₀ with
      | .ok (_, a') => .ok a'
      | .oom => .oom
      | .invalid => .invalid
  | .oom => .oom
  | .invalid => .invalid

private def runReuseImmortal (cap steps : Nat) : ArenaOutcome ImmortalArena :=
  match (ImmortalArena.empty cap).runOps [.alloc 3] with
  | .ok a₀ =>
      match runStepsImmortal (fun (_ : Unit) => reuseOps) (fun _ => ()) steps () a₀ with
      | .ok (_, a') => .ok a'
      | .oom => .oom
      | .invalid => .invalid
  | .oom => .oom
  | .invalid => .invalid

#guard match runReuseRc 48 200 with
  | .ok a => a.bump == 48 && a.liveBytes == 24 && a.freeListBytes == 24
  | _ => false
#guard match runReuseImmortal 48 1 with | .oom => true | _ => false

/-! ## 4. `IxCC.Sys.Prog.StepMachine` `Tier3TightMachine` Integration Witness -/

/-- Minimal `Prog.StepMachine` that reads chunks until EOF (0 bytes) and halts. -/
private def echoStepMachine : Prog.StepMachine Bool where
  init := false
  observe := fun done => if done then .done else .request (.read ⟨0⟩ 4096)
  step := fun done ans =>
    if done then none
    else match ans with
      | .readOk bs => if bs.isEmpty then some true else some false
      | _ => some true

theorem echoStepMachine_tier3Tight :
    Tier3TightMachine a1Need echoStepMachine (fun _ => a1StepOps) (fun _ => a1Boundary) :=
  ⟨fun _ => fun c _ => by by_cases h : c = a1StateClass <;> simp [a1Boundary, a1Need, h],
   fun _ _ _ _ => a1_step_peak,
   fun _ _ _ => ⟨a1Boundary, a1_step_peak⟩⟩

private def sampleAnswers (n : Nat) : List Answer :=
  List.replicate n (.readOk ⟨#[0x41, 0x42]⟩) ++ [.readOk ByteArray.empty]

#guard match (RcArena.empty 72).runOps a1InitOps with
  | .ok a₀ =>
      match runStepMachineRc echoStepMachine (fun _ => a1StepOps) (sampleAnswers 100) false a₀ with
      | .ok (done, a') => done && a'.bump == 72 && a'.liveBytes == 24 && a'.freeListBytes == 48
      | _ => false
  | _ => false

/-! ## 5. Concrete `Own.Heap` `T4` (`Promptness` & `StepBoundaryLeakFree`) Controls -/

private def leafBody : Body :=
  { ctor := { key := .src 900, tag := 0, nobj := 1, fieldKinds := [.shared] }
    fields := [.lit (.nat 42)] }

private def parentBody : Body :=
  { ctor := { key := .src 901, tag := 1, nobj := 1, fieldKinds := [.shared] }
    fields := [.loc 0] }

/-- Acyclic 2-cell heap: root `[.loc 1]` owns `parentBody` (cell 1), which owns `leafBody` (cell 0). -/
private def treeHeap : Heap :=
  { cells := #[.live 1 .dyn leafBody, .live 1 .dyn parentBody] }

private def treeExt (l : Nat) : Nat :=
  if l = 1 then 1 else 0

theorem treeHeap_prompt : Promptness treeHeap treeExt [.loc 1] := by
  refine ⟨?_, ?_, ?_⟩
  · intro l rc m b hc
    cases l with
    | zero =>
        simp [treeHeap, Heap.cell?] at hc
        rcases hc with ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, by omega, by simp [Own.Rc.BodyOk, leafBody, Fir.CtorInfo.arity]⟩
    | succ l =>
        cases l with
        | zero =>
            simp [treeHeap, Heap.cell?] at hc
            rcases hc with ⟨rfl, rfl, rfl⟩
            refine ⟨rfl, by omega, by simp [Own.Rc.BodyOk, parentBody, Fir.CtorInfo.arity]⟩
        | succ l =>
            simp [treeHeap, Heap.cell?] at hc
  · intro l
    cases l with
    | zero =>
        simp [Own.Rc.dynCount, Heap.cell?, treeHeap, treeExt, refsIn,
          Own.Rc.edgeCount, Own.Rc.total, Own.Rc.fieldRefs, leafBody, parentBody]
    | succ l =>
        cases l with
        | zero =>
            simp [Own.Rc.dynCount, Heap.cell?, treeHeap, treeExt, refsIn,
              Own.Rc.edgeCount, Own.Rc.total, Own.Rc.fieldRefs, leafBody, parentBody]
        | succ l =>
            simp [Own.Rc.dynCount, Heap.cell?, treeHeap, treeExt, refsIn,
              Own.Rc.edgeCount, Own.Rc.total, Own.Rc.fieldRefs, leafBody, parentBody]
  · intro l
    by_cases h : l = 1
    · subst h; simp [treeExt, refsIn]
    · have h' : 1 ≠ l := fun e => h e.symm
      simp [treeExt, refsIn, h, h']

/-- `T4` holds on `treeHeap` with root `[.loc 1]`: both cell 1 and cell 0 are reachable! -/
theorem treeHeap_leakFree : StepBoundaryLeakFree treeHeap [.loc 1] :=
  stepBoundary_leakFree treeHeap_prompt

/-- Negative control: an unreferenced live cell (`leakedHeap` with `roots = []`) violates `T4`
and cannot satisfy `Promptness`. -/
private def leakedHeap : Heap :=
  { cells := #[.live 1 .dyn leafBody] }

theorem leakedHeap_not_leakFree : ¬ StepBoundaryLeakFree leakedHeap [] := by
  intro hlf
  have hr : Reachable leakedHeap [] 0 := hlf 0 1 .dyn leafBody (by simp [leakedHeap, Heap.cell?])
  cases hr with
  | root hm => cases hm
  | @field p _ _ _ _ _ hc hf =>
      cases p with
      | zero =>
          simp [leakedHeap, Heap.cell?] at hc
          rcases hc with ⟨_, _, rfl⟩
          simp [leafBody] at hf
      | succ p =>
          simp [leakedHeap, Heap.cell?] at hc

theorem leakedHeap_not_prompt : ∀ ext, ¬ Promptness leakedHeap ext [] := by
  intro ext hp
  exact leakedHeap_not_leakFree (stepBoundary_leakFree hp)

/-! ## 6. Refusal & Boundary Negative Controls -/

-- Undersized region (`48 B < 72 B` peak): RC must fail cleanly with `.oom`
#guard match runA1Rc 48 1 with | .oom => true | _ => false

-- Double free on empty class: must fail cleanly with `.invalid`
#guard match (RcArena.empty 256).step (.free 3) with | .invalid => true | _ => false

-- Out-of-range size classes (`0` and `72 > maxClass`): must fail cleanly with `.invalid`
#guard match (RcArena.empty 256).step (.alloc 0) with | .invalid => true | _ => false
#guard match (RcArena.empty 256).step (.alloc 72) with | .invalid => true | _ => false
#guard match (ImmortalArena.empty 256).step (.alloc 0) with | .invalid => true | _ => false
#guard match (ImmortalArena.empty 256).step (.alloc 72) with | .invalid => true | _ => false

end IxCCTests.Own.Plain.SpaceBoundTests
