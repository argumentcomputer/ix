import IxCCAiur.IxVM.V7VectorRun
import Batteries.Tactic.OpenPrivate

/-! # Replaying an opened vectorized VM trace against its public v7 row

The row is read from the transparent proof body. Its entire contents,
including trailing zero words, must equal the encoded circuit root.
The memo check uses that same root. A valid width ROM is supplied
separately. The verifier does not reconstruct private traces.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace IxCCAiur.IxVM.V7LeafMemo

open Aiur
open Ix.Cert.Aggr.V7Child (digestAt)
open Ix.Cert.MultiStark (Fp baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)
open Ix.Cert.ProgramBridge (CompiledVectorizedCertOf)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.V7VerifiedLeaf (Applied)
open private encode_fields16RootMessage from IxCCAiur.IxVM.CompiledChain

variable {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}

/-- Actual physical trace data. ROM functionality is a separate premise. -/
structure Opening where
  rom : WidthROM Fp
  rows : List (Optimized.Vectorize.VecPlanRow Fp)

/-- No padding or dropping unrecognized fields. In particular this test
rejects legacy ten-field messages and recursive 34-field messages. -/
def matchesRoot (vcert : CompiledVectorizedCertOf source entry id)
    (callableId : String → Nat) (row : List Fp) : Bool :=
  Tiling.Bridge.encode callableId (fields16RootMessage vcert.base (digestAt row 2)) == row

theorem matchesRoot_iff {vcert : CompiledVectorizedCertOf source entry id}
    {callableId : String → Nat} {row : List Fp} :
    matchesRoot vcert callableId row = true ↔
      row = Ix.Cert.IxVMBridge.claimFp (callableId entry) (digestAt row 2) := by
  rw [matchesRoot, beq_iff_eq, encode_fields16RootMessage]
  exact eq_comm

theorem matchesRoot_length {vcert : CompiledVectorizedCertOf source entry id}
    {callableId : String → Nat} {row : List Fp}
    (ok : matchesRoot vcert callableId row = true) : row.length = 18 := by
  simpa [Ix.Cert.IxVMBridge.claimFp] using congrArg List.length (matchesRoot_iff.mp ok)

/-- Check the upper bounds and the balance of the supplied rows at the
untrimmed public input, using the certificate's own plan. -/
def checkRow (vcert : CompiledVectorizedCertOf source entry id) (callableId : String → Nat)
    (cap : Nat) (row : List Fp) (o : Opening) : Bool :=
  matchesRoot vcert callableId row &&
  decide (o.rom.entries.length ≤ cap) &&
  decide (vcert.vplan.weightedRowCount o.rows ≤ cap) &&
  (vcert.vplan.checkMemo (Circuit.Erasure.rawROM o.rom)
    (fields16RootMessage vcert.base (digestAt row 2)) o.rows).isOk

/-- A check on a supplied execution. Callers must also verify the
envelope against the expected key and claim. -/
def check (vcert : CompiledVectorizedCertOf source entry id) (callableId : String → Nat)
    (cap : Nat) (env : ByteArray) (o : Opening) : Bool :=
  match bodyClaims false (env.extract 141 env.size) with
  | some rows =>
    match rows.toList with
    | [row] => checkRow vcert callableId cap (row.toList.map baseToFp) o
    | _ => false
  | none => false

variable {vcert : CompiledVectorizedCertOf source entry id} {callableId : String → Nat}
    {cap idx : Nat} {o : Opening} {env : ByteArray}

/-- The verified root check gives the signed invocation, exact argument
wires, and unit return for every sixteen-field payload. -/
theorem run_of_row {row : List Fp}
    (root : rootChecksFields16B vcert.base callableId idx = true)
    (limit : cap ≤ 2 ^ 39) (valid : o.rom.Valid)
    (ok : checkRow vcert callableId cap row o = true) :
    V7VerifiedLeaf.Run cap vcert.base (row.drop 2) := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨encoded, romBound⟩, rowBound⟩, checked⟩ := ok
  let d := digestAt row 2
  have eq : row.drop 2 = List.ofFn d :=
    congrArg (fun xs => xs.drop 2) (matchesRoot_iff.mp encoded)
  rw [eq]
  have pass : vcert.vplan.checkMemo (Circuit.Erasure.rawROM o.rom)
      (fields16RootMessage vcert.base d) o.rows = .ok () := by
    cases h : vcert.vplan.checkMemo (Circuit.Erasure.rawROM o.rom)
        (fields16RootMessage vcert.base d) o.rows with
    | error e => rw [h] at checked; contradiction
    | ok u => rfl
  let facts := rootFactsFields16_of_checks root
  exact V7VectorRun.run_of_checkMemo vcert valid romBound (facts.signed d)
    (facts.rooted d) (facts.outside d) rowBound limit pass (facts.arguments d) facts.decoded

def Replayed (vcert : CompiledVectorizedCertOf source entry id) (callableId : String → Nat)
    (cap : Nat) (env : ByteArray) : Prop :=
  ∃ o : Opening, o.rom.Valid ∧ check vcert callableId cap env o = true

/-- An opening at the host claim, independent of envelope parsing. All 16
words of the host digest are used to build the exact circuit message. -/
def MemoAt (vcert : CompiledVectorizedCertOf source entry id) (cap : Nat)
    (claim : Ix.Claim) : Prop :=
  ∃ o : Opening, o.rom.Valid ∧ o.rom.entries.length ≤ cap ∧
    vcert.vplan.weightedRowCount o.rows ≤ cap ∧
    vcert.vplan.checkMemo (Circuit.Erasure.rawROM o.rom)
      (fields16RootMessage vcert.base (V7VerifiedLeaf.digest claim)) o.rows = .ok ()

private theorem digestAt_claim (index : Nat) (d : Ix.Cert.IxVMBridge.Digest16) :
    digestAt (Ix.Cert.IxVMBridge.claimFp index d) 2 = d := by
  funext i
  fin_cases i <;> rfl

private theorem checkRow_iff (d : Ix.Cert.IxVMBridge.Digest16)
    (root : rootChecksFields16B vcert.base callableId idx = true) :
    checkRow vcert callableId cap (Ix.Cert.IxVMBridge.claimFp idx d) o = true ↔
      o.rom.entries.length ≤ cap ∧ vcert.vplan.weightedRowCount o.rows ≤ cap ∧
      vcert.vplan.checkMemo (Circuit.Erasure.rawROM o.rom)
        (fields16RootMessage vcert.base d) o.rows = .ok () := by
  have hi : callableId entry = idx := beq_iff_eq.mp (Bool.and_eq_true_iff.mp root).2
  have encoded : matchesRoot vcert callableId (Ix.Cert.IxVMBridge.claimFp idx d) = true := by
    apply matchesRoot_iff.mpr
    rw [digestAt_claim, hi]
  have checked {α : Type} (r : Except α Unit) : r.isOk = true ↔ r = .ok () := by
    cases r <;> simp [Except.isOk, Except.toBool]
  simp only [checkRow, encoded, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    digestAt_claim, and_assoc, checked]

private theorem check_singleton {row}
    (body : bodyClaims false (env.extract 141 env.size) = some #[row]) :
    check vcert callableId cap env o =
      checkRow vcert callableId cap (row.toList.map baseToFp) o := by
  unfold check
  rw [body]

/-- Under the real envelope and root checks, an opening replays exactly
when it is a bounded memo for the host claim. The reverse direction lets
a producer supply ordinary trace data without assuming parser success. -/
theorem replayed_iff {k : Ix.Cert.Aggr.V7Child.WrapKeys} {claim : Ix.Claim}
    (verified : V7VerifiedLeaf.Accepted k claim env)
    (root : rootChecksFields16B vcert.base callableId k.vmIdx.val = true) :
    Replayed vcert callableId cap env ↔ MemoAt vcert cap claim := by
  obtain ⟨row, _, body, _, layout, _⟩ := V7VerifiedLeaf.accepted_row verified
  unfold Replayed MemoAt
  apply exists_congr
  intro o
  refine and_congr_right fun _ => ?_
  simp only [check_singleton body, layout]
  exact checkRow_iff (V7VerifiedLeaf.digest claim) root

theorem Replayed.applied (h : Replayed vcert callableId cap env)
    (root : rootChecksFields16B vcert.base callableId idx = true)
    (limit : cap ≤ 2 ^ 39) : Applied cap vcert.base env := by
  obtain ⟨o, valid, ok⟩ := h
  unfold check at ok
  cases body : bodyClaims false (env.extract 141 env.size) with
  | none => simp [body] at ok
  | some rows =>
    rw [body] at ok
    cases rows with
    | mk list =>
      cases list with
      | nil => contradiction
      | cons row rest =>
        cases rest with
        | nil => exact ⟨row, body, run_of_row root limit valid ok⟩
        | cons => contradiction

/-- info: 'IxCCAiur.IxVM.V7LeafMemo.matchesRoot_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms matchesRoot_iff

/-- info: 'IxCCAiur.IxVM.V7LeafMemo.run_of_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_of_row

/-- info: 'IxCCAiur.IxVM.V7LeafMemo.Replayed.applied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Replayed.applied

/-- info: 'IxCCAiur.IxVM.V7LeafMemo.replayed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms replayed_iff

end IxCCAiur.IxVM.V7LeafMemo
