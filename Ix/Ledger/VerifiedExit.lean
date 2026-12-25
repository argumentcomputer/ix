module

public import Ix.Ledger.AcceptPaths
meta import Ix.Ledger.AcceptPaths

/-! # Verified Exit Codes & Immutable Verifier Bundle (`Ix.Ledger.VerifiedExit`)

Minimal Mathlib-free, FFI-free module defining:
1. `AcceptPathId`: exact 84-constructor enumeration (`R01`–`R84`), `#guard`-bijected with
   `Ix.Ledger.AcceptPaths.expectedIds`;
2. `VerifierBundle`: immutable record of the three executable verifier entrypoints
   (`verifyPureStark`, `verifyBatch`, `admitRoleTable`) threaded through CLI commands in place
   of global mutable `IO.Ref` `.install` hooks;
3. `VerifiedExitCode`: private-constructor exit-code wrapper that can only be produced as
   non-zero (`nonZero`), from a compile-time-proved `.release` row (`runProved`), or from an
   explicitly tagged pending/non-release row (`runPending`).

This module imports ONLY `Ix.Ledger.AcceptPaths` so it stays inside the minimal Nix closure
and TCB-disjointness fences. -/

public section

namespace Ix.Ledger.VerifiedExit

/-- Exhaustive enumeration of all 84 accept-path ledger IDs (`R01`–`R84`). -/
inductive AcceptPathId where
  | R01 | R02 | R03 | R04 | R05 | R06 | R07 | R08 | R09 | R10
  | R11 | R12 | R13 | R14 | R15 | R16 | R17 | R18 | R19 | R20
  | R21 | R22 | R23 | R24 | R25 | R26 | R27 | R28 | R29 | R30
  | R31 | R32 | R33 | R34 | R35 | R36 | R37 | R38 | R39 | R40
  | R41 | R42 | R43 | R44 | R45 | R46 | R47 | R48 | R49 | R50
  | R51 | R52 | R53 | R54 | R55 | R56 | R57 | R58 | R59 | R60
  | R61 | R62 | R63 | R64 | R65 | R66 | R67 | R68 | R69 | R70
  | R71 | R72 | R73 | R74 | R75 | R76 | R77 | R78 | R79 | R80
  | R81 | R82 | R83 | R84
  deriving BEq, DecidableEq, Repr, Inhabited

namespace AcceptPathId

/-- Canonical ledger string `"R01"`..`"R84"`. -/
@[expose] def toString : AcceptPathId → String
  | .R01 => "R01" | .R02 => "R02" | .R03 => "R03" | .R04 => "R04" | .R05 => "R05"
  | .R06 => "R06" | .R07 => "R07" | .R08 => "R08" | .R09 => "R09" | .R10 => "R10"
  | .R11 => "R11" | .R12 => "R12" | .R13 => "R13" | .R14 => "R14" | .R15 => "R15"
  | .R16 => "R16" | .R17 => "R17" | .R18 => "R18" | .R19 => "R19" | .R20 => "R20"
  | .R21 => "R21" | .R22 => "R22" | .R23 => "R23" | .R24 => "R24" | .R25 => "R25"
  | .R26 => "R26" | .R27 => "R27" | .R28 => "R28" | .R29 => "R29" | .R30 => "R30"
  | .R31 => "R31" | .R32 => "R32" | .R33 => "R33" | .R34 => "R34" | .R35 => "R35"
  | .R36 => "R36" | .R37 => "R37" | .R38 => "R38" | .R39 => "R39" | .R40 => "R40"
  | .R41 => "R41" | .R42 => "R42" | .R43 => "R43" | .R44 => "R44" | .R45 => "R45"
  | .R46 => "R46" | .R47 => "R47" | .R48 => "R48" | .R49 => "R49" | .R50 => "R50"
  | .R51 => "R51" | .R52 => "R52" | .R53 => "R53" | .R54 => "R54" | .R55 => "R55"
  | .R56 => "R56" | .R57 => "R57" | .R58 => "R58" | .R59 => "R59" | .R60 => "R60"
  | .R61 => "R61" | .R62 => "R62" | .R63 => "R63" | .R64 => "R64" | .R65 => "R65"
  | .R66 => "R66" | .R67 => "R67" | .R68 => "R68" | .R69 => "R69" | .R70 => "R70"
  | .R71 => "R71" | .R72 => "R72" | .R73 => "R73" | .R74 => "R74" | .R75 => "R75"
  | .R76 => "R76" | .R77 => "R77" | .R78 => "R78" | .R79 => "R79" | .R80 => "R80"
  | .R81 => "R81" | .R82 => "R82" | .R83 => "R83" | .R84 => "R84"

/-- Parse `"R01"`..`"R84"` back to `AcceptPathId`. -/
@[expose] def ofString? : String → Option AcceptPathId
  | "R01" => some .R01 | "R02" => some .R02 | "R03" => some .R03 | "R04" => some .R04
  | "R05" => some .R05 | "R06" => some .R06 | "R07" => some .R07 | "R08" => some .R08
  | "R09" => some .R09 | "R10" => some .R10 | "R11" => some .R11 | "R12" => some .R12
  | "R13" => some .R13 | "R14" => some .R14 | "R15" => some .R15 | "R16" => some .R16
  | "R17" => some .R17 | "R18" => some .R18 | "R19" => some .R19 | "R20" => some .R20
  | "R21" => some .R21 | "R22" => some .R22 | "R23" => some .R23 | "R24" => some .R24
  | "R25" => some .R25 | "R26" => some .R26 | "R27" => some .R27 | "R28" => some .R28
  | "R29" => some .R29 | "R30" => some .R30 | "R31" => some .R31 | "R32" => some .R32
  | "R33" => some .R33 | "R34" => some .R34 | "R35" => some .R35 | "R36" => some .R36
  | "R37" => some .R37 | "R38" => some .R38 | "R39" => some .R39 | "R40" => some .R40
  | "R41" => some .R41 | "R42" => some .R42 | "R43" => some .R43 | "R44" => some .R44
  | "R45" => some .R45 | "R46" => some .R46 | "R47" => some .R47 | "R48" => some .R48
  | "R49" => some .R49 | "R50" => some .R50 | "R51" => some .R51 | "R52" => some .R52
  | "R53" => some .R53 | "R54" => some .R54 | "R55" => some .R55 | "R56" => some .R56
  | "R57" => some .R57 | "R58" => some .R58 | "R59" => some .R59 | "R60" => some .R60
  | "R61" => some .R61 | "R62" => some .R62 | "R63" => some .R63 | "R64" => some .R64
  | "R65" => some .R65 | "R66" => some .R66 | "R67" => some .R67 | "R68" => some .R68
  | "R69" => some .R69 | "R70" => some .R70 | "R71" => some .R71 | "R72" => some .R72
  | "R73" => some .R73 | "R74" => some .R74 | "R75" => some .R75 | "R76" => some .R76
  | "R77" => some .R77 | "R78" => some .R78 | "R79" => some .R79 | "R80" => some .R80
  | "R81" => some .R81 | "R82" => some .R82 | "R83" => some .R83 | "R84" => some .R84
  | _ => none

/-- Canonical ordered array of all 84 accept-path identifiers. -/
@[expose] def all : Array AcceptPathId := #[
  .R01, .R02, .R03, .R04, .R05, .R06, .R07, .R08, .R09, .R10,
  .R11, .R12, .R13, .R14, .R15, .R16, .R17, .R18, .R19, .R20,
  .R21, .R22, .R23, .R24, .R25, .R26, .R27, .R28, .R29, .R30,
  .R31, .R32, .R33, .R34, .R35, .R36, .R37, .R38, .R39, .R40,
  .R41, .R42, .R43, .R44, .R45, .R46, .R47, .R48, .R49, .R50,
  .R51, .R52, .R53, .R54, .R55, .R56, .R57, .R58, .R59, .R60,
  .R61, .R62, .R63, .R64, .R65, .R66, .R67, .R68, .R69, .R70,
  .R71, .R72, .R73, .R74, .R75, .R76, .R77, .R78, .R79, .R80,
  .R81, .R82, .R83, .R84
]

/-- Look up the ledger entry corresponding to `id`. -/
@[expose] def entry (id : AcceptPathId) : AcceptPaths.AcceptPathEntry :=
  (AcceptPaths.findById? id.toString).getD
    { id := "", group := .ixOther, command := "", verdictSite := "",
      disposition := .remove, theoremStatus := .nonRelease "" }

/-- True iff `id` corresponds to a `.proved` `.release` ledger row. -/
@[expose] def isProvedRelease (id : AcceptPathId) : Bool :=
  AcceptPaths.isProvedRelease id.entry

#guard all.size == 84
#guard all.map toString == AcceptPaths.expectedIds
#guard all.all fun id => ofString? id.toString == some id
#guard AcceptPaths.expectedIds.map ofString? == all.map some

end AcceptPathId

/-- Immutable bundle of the three core executable verifier backends threaded directly into CLI
commands (eliminating mutable global `IO.Ref` `.install` hooks).

All signatures use core `ByteArray`/`Bool` types so `Ix.Ledger.VerifiedExit` imports only
`Ix.Ledger.AcceptPaths` and remains free of Mathlib, `Ixon`, and `CertiFri` dependencies. -/
structure VerifierBundle where
  /-- Pure-Lean Protocol `v6` STARK batch verifier (`vkBytes → claimsBytes → rawProofBytes`). -/
  verifyPureStark : ByteArray → ByteArray → ByteArray → Bool
  /-- Lean Protocol `v6` batch verifier (`keyBytes → claimsBytes → rawProofBytes`). -/
  verifyBatch : ByteArray → ByteArray → ByteArray → Bool
  /-- Kernel role-table admission check (`bindingAddr → bindingBytes → envIxeBytes`). -/
  admitRoleTable : ByteArray → ByteArray → ByteArray → Bool

namespace VerifierBundle

/-- Fail-closed default bundle rejecting every proof and role table. -/
@[expose] def rejectAll : VerifierBundle where
  verifyPureStark := fun _ _ _ => false
  verifyBatch := fun _ _ _ => false
  admitRoleTable := fun _ _ _ => false

end VerifierBundle

/-- Exit code with a private constructor so exit `0` can only be produced through
`runProved` (for a compile-time-verified `.proved` `.release` row) or `runPending`
(explicitly tagged with its `AcceptPathId`). `nonZero` coerces `0` to `1`. -/
structure VerifiedExitCode where
  private mk ::
  code : UInt32
  deriving BEq, DecidableEq, Repr

namespace VerifiedExitCode

/-- Construct a guaranteed non-zero exit code (mapping `0` to `1`). -/
def nonZero (c : UInt32) : VerifiedExitCode :=
  if c == 0 then ⟨1⟩ else ⟨c⟩

/-- Extract the raw process exit status. -/
def toUInt32 (v : VerifiedExitCode) : UInt32 := v.code

/-- Exit code for a `.proved` `.release` accept path (`h` proves ledger status at compile time). -/
def runProved (id : AcceptPathId)
    (_h : id.isProvedRelease = true)
    (ok : Bool) (errCode : UInt32 := 1) : VerifiedExitCode :=
  if ok then ⟨0⟩ else nonZero errCode

/-- Exit code for an explicitly tagged pending, ZK-in-progress, or non-release path. -/
def runPending (id : AcceptPathId) (ok : Bool) (errCode : UInt32 := 1) :
    VerifiedExitCode :=
  let _ := id
  if ok then ⟨0⟩ else nonZero errCode

theorem nonZero_ne_zero (c : UInt32) : (nonZero c).code ≠ 0 := by
  unfold nonZero
  split <;> simp_all

theorem runProved_zero_iff (id : AcceptPathId) (h : id.isProvedRelease = true)
    (ok : Bool) (errCode : UInt32) :
    (runProved id h ok errCode).code = 0 ↔ ok = true := by
  cases ok <;> simp [runProved, nonZero_ne_zero]

theorem runPending_zero_iff (id : AcceptPathId) (ok : Bool) (errCode : UInt32) :
    (runPending id ok errCode).code = 0 ↔ ok = true := by
  cases ok <;> simp [runPending, nonZero_ne_zero]

#guard (nonZero 0).toUInt32 == 1
#guard (nonZero 2).toUInt32 == 2
#guard (runProved .R61 (by decide) true).toUInt32 == 0
#guard (runProved .R61 (by decide) false 4).toUInt32 == 4
#guard (runPending .R01 true).toUInt32 == 0
#guard (runPending .R01 false 0).toUInt32 == 1
#guard !VerifierBundle.rejectAll.verifyPureStark .empty .empty .empty
#guard !VerifierBundle.rejectAll.verifyBatch .empty .empty .empty
#guard !VerifierBundle.rejectAll.admitRoleTable .empty .empty .empty

end VerifiedExitCode

end Ix.Ledger.VerifiedExit

end
