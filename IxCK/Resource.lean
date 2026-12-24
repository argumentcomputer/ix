module

public import IxCK.Resource.ModeSource
public import IxCK.Resource.Syntax
public import IxCK.Resource.Eval
public import IxCK.Resource.Read
public import IxCK.Resource.Statement
public import IxCK.Resource.Oracle
public import IxCK.Resource.Check

/-!
# IxCK.Resource

The Ixon v5 resource-mode model and certified mode checker. Ixon v5 records carry binder
modes (`AllMode = BinderMode × ResultMode`), `let` modes (`LetMode`), constructor field modes
(`FieldMode`), and definition assertions (`DefAsserts`), hashed into each constant's address.
Kernel typing erases modes completely; typing claims never assert mode safety.

### Modules
* `IxCK.Resource.ModeSource`: positional extraction of a record's modes.
* `IxCK.Resource.Syntax`: erased first-order run programs (`Prog`), value classes (`Cls`:
  `irr` types/proofs, `imm` enums/`BitVec ≤ 64`/wrappers, `leaf` immutable `Nat`/`Fin` heap
  leaves not region-confined, `val` general heap cells), and mode skeletons (`Skel`).
* `IxCK.Resource.Eval`: call-by-value fueled reference evaluator `runR` with four monitors:
  - `erasedRead`: reading an erased binding or projecting an erased field;
  - `revokedUse`: using a reference revoked by a unique ownership transfer;
  - `borrowEscape`: returning, escaping, or giving away a value confined to a closing borrow region;
  - `onceReentry`: invoking a `once` view a second time.
  Runs that go `stuck` or out of fuel are not violations.
* `IxCK.Resource.Read`: reads records into a `Prog` using a kernel class oracle (recognizing
  case shapes through sharing; rejecting unannotated recursor auxiliaries on `@[erased]` fields).
* `IxCK.Resource.Statement`: `InputsOk`, `ExternOk`, `ModeSafe` (no run from valid inputs/externs
  triggers any of the four monitors), and `CheckSound`.
* `IxCK.Resource.Oracle`: fueled kernel class oracle (positive answers only; fuel exhaustion declines).
* `IxCK.Resource.Check`: abstract checker `check` with an all-default fast path, returning
  accept, refuse-with-witness, or decline-at-limit.

### Soundness & Boundaries
* `IxCK/Resource/Proof/` certifies `defaultOk` (all-default fast path), `readsRespectErasure`
  (accepted erased bindings/fields are never read), and `checkSound : ∀ KernelRead, CheckSound
  KernelRead` (audited in `IxCK/Resource/Audit.lean` under `[propext, Classical.choice,
  Quot.sound]` only).
* Nothing in `IxCK.Resource` is imported by `IxCK.Kernel` or `ix verify`. `ix compile` runs
  `Ix.ModeCheck.checkArtifact` on annotated source and `IxCC.Src.KernelFront.defaultModeCheck`
  checks it after kernel acceptance. `ModeSafe` concerns `runR` and gives no guarantee for
  generated machine code.
-/
