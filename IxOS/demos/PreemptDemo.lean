/-!
# Zero-Manual-Yield Cooperative Preemption & Runaway Kill Demo (`PreemptDemo.lean`)

Compiled **100% from Lean to native x86-64 `.ixsip`** via
`ix` -> replay-verified `ixcc --ixos-fuel` -> `ixos-compile pack` (ZERO C compiler!).

Notice NONE of `spinSum`, `heavyActor`, `fastActor`, or `runawayActor` contain a single
manual `yield`! Every loop back-edge and recursive call receives a compiler-inserted 11-byte
fuel safepoint (`sub qword ptr [r15 - 16], 1; jle .Lslow_yield`) emitted by
`IxCC.X86.FuelSafepoint`, enabling:
  1. True single-core fairness (`fastActor` overtakes `heavyActor` on `--cores 1`!);
  2. Immediate forcible kill (`ixosctl kill`) of a 5-billion-iteration runaway pure-Lean loop
     with 0 leaked slabs;
  3. Multi-core concurrent preemption & core migration (6 tight pure-Lean loops on 4 cores)
     preserving all GPRs + XMMs across thousands of automatic yields.
-/

namespace PreemptMod

inductive ActorEvent (A B : Type) where
  | init
  | okWord  (val : UInt64)
  | okObj   (obj : A) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : B) (info : UInt64)

inductive ActorStep (S Out : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendFrozen (chanIdx : UInt64) (val : Out) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : Out) (next : S)
  | recv       (chanIdx : UInt64) (next : S)
  | callWord   (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen (slotIdx : UInt64) (val : Out) (retOwned : UInt64) (next : S)
  | callOwned  (slotIdx : UInt64) (val : Out) (retOwned : UInt64) (next : S)

inductive TaskState where
  | init
  | done

/-- Pure-Lean tight tail-recursive loop with ZERO manual yields:
computes `1 + 2 + ... + n = n * (n + 1) / 2` in `UInt64` (exact for `n ≤ 2^31`). -/
private def spinLoop (n acc : UInt64) : UInt64 :=
  match _ : n.toNat with
  | 0 => acc
  | _ + 1 => spinLoop (n - 1) (acc + n)
termination_by n.toNat
decreasing_by
  have hle : (1 : UInt64) ≤ n := by
    change (1 : UInt64).toNat ≤ n.toNat
    simp; omega
  have hsub : (n - 1).toNat = n.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le n 1 hle]
    simp
  omega

/-- Standalone `EntryKind.pure` compute kernel (`Nat -> Nat`), compiled with `--ixos-fuel`. -/
def spinSum (n : Nat) : Nat :=
  (spinLoop n.toUInt64 0).toNat

/-- Heavy pure-Lean actor (`2,000,000` tight loop iterations, ZERO manual yields).
Logs `tag=202 v0=2000001000000 v1=0`. -/
def heavyActor (st : TaskState) (_ev : ActorEvent UInt64 UInt64) :
    ActorStep TaskState UInt64 :=
  match st with
  | TaskState.init =>
    let total := spinLoop 2000000 0
    ActorStep.log 202 total 0 TaskState.done
  | TaskState.done =>
    ActorStep.exit 0

/-- Fast pure-Lean actor (`100` iterations, ZERO manual yields).
Logs `tag=201 v0=5050 v1=0`. On `--cores 1`, overtakes `heavyActor`! -/
def fastActor (st : TaskState) (_ev : ActorEvent UInt64 UInt64) :
    ActorStep TaskState UInt64 :=
  match st with
  | TaskState.init =>
    let total := spinLoop 100 0
    ActorStep.log 201 total 0 TaskState.done
  | TaskState.done =>
    ActorStep.exit 0

/-- Runaway pure-Lean actor (`5,000,000,000` iterations, ZERO manual yields).
Demonstrates immediate mid-loop forcible kill (`ixosctl kill`) via compiler-inserted safepoints! -/
def runawayActor (st : TaskState) (_ev : ActorEvent UInt64 UInt64) :
    ActorStep TaskState UInt64 :=
  match st with
  | TaskState.init =>
    let total := spinLoop 5000000000 0
    ActorStep.log 299 total 0 TaskState.done
  | TaskState.done =>
    ActorStep.exit 0

private def mix1 (x k : UInt64) : UInt64 :=
  let a := (x ^^^ (x >>> 7)) * 1664525 + 1013904223
  ((a ^^^ (a >>> 11)) * 2654435761) ^^^ (k + 1315423911)

private def mix4 (x k : UInt64) : UInt64 :=
  mix1 (mix1 (mix1 (mix1 x k) (k + 1)) (k + 2)) (k + 3)

private def mix12 (x k : UInt64) : UInt64 :=
  mix4 (mix4 (mix4 x k) (k + 4)) (k + 8)

/-- Heavy unrolled multi-op pure-Lean loop (12 `mix1`s inlined into the loop body = 24 `imul` +
shifts/xors per iteration, producing a large static DAG cost `> 128` so `FuelSafepoint` emits
8-byte `subq $imm32, -16(%r15); jbe` and `--fuel-quantum 32` exercises multi-turn debt carry!). -/
private def heavyMixLoop (n acc : UInt64) : UInt64 :=
  match _ : n.toNat with
  | 0 => acc
  | _ + 1 => heavyMixLoop (n - 1) (mix12 acc n)
termination_by n.toNat
decreasing_by
  have hle : (1 : UInt64) ≤ n := by
    change (1 : UInt64).toNat ≤ n.toNat
    simp; omega
  have hsub : (n - 1).toNat = n.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le n 1 hle]
    simp
  omega

/-- Heavy-block actor (`500` iterations of 12 `mix1`s, static DAG cost `> 128`).
Logs `tag=203 v0=(result >>> 1) v1=500`. -/
def heavyBlockActor (st : TaskState) (_ev : ActorEvent UInt64 UInt64) :
    ActorStep TaskState UInt64 :=
  match st with
  | TaskState.init =>
    let h := heavyMixLoop 500 1
    ActorStep.log 203 (h >>> 1) 500 TaskState.done
  | TaskState.done =>
    ActorStep.exit 0

end PreemptMod
