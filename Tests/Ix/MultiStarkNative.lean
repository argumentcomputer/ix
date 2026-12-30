import Lean.Elab.Term
import Ix.Cert.MultiStark.ConsumerChecks
import Cryptix.CertiFRI.Stark.ConstraintsPlain

/-! # The Ix batch verifier on the `Tests/Fixtures/MultiStark` fixtures

The fixtures are batch proofs written by `multi-stark` (generator:
`crates/stark-verifier/tests/multi_stark_fixtures.rs`). The accepted recursive fixtures carry the
stage-1 pinning flag. The `unpinned_two_shard` key also has a one-shard proof, to exercise the
generic unpinned verifier separately from production key admission. The checks run when the
module is elaborated (`#guard`).

* Acceptance by `Ix.Cert.MultiStark.verifyBatchBytes` of the valid pinned fixtures and the
  genuine unpinned one-shard control. Production acceptance requires the pinned key checks.
* Rejection of `unpinned_two_shard`: with inactive fixed tables waived, Ix's verifier accepts the
  batch itself, and the unpinned shard
  rule (one shard below `128` unique-decoding bits) rejects it.
* Rejection after a flipped byte of the proof, of a claimed value at `z₀`, of the claims or of
  the key, after truncation, with the key's pinning flag cleared or set, with the key moved to
  the production parameters without pinning, and on the proofs the generator changes on
  purpose: a fixed table at another height (`prep_first/logdeg_*`), a nonzero commit
  proof-of-work witness at zero bits (`single_no_prep/nonzero_cpow`), a key below the security
  floor (`single_no_prep/below_floor`).
* The values of CertiFRI's key checks on every pinned fixture key under the Aiur bounds.
* The row budgets and batch decisions of `Tests/Fixtures/MultiStark/admission`, written by
  `stark_key::admission`: the Lean budgets (`Pinned.aiurBoundsOf`), the division-free comparison
  (`Pinned.circuitBudgetOk`) and the unpinned shard rule (`unpinnedShardsOk`) agree with Rust.
-/

namespace Tests.Ix.MultiStarkNative

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Wire (Key KeyParams decodeKey encodeKey)
open Ix.Cert.MultiStark

/-- The bytes whose codes are the characters of `s`, each below `256`. -/
def ofCharCodes (s : String) : ByteArray :=
  ⟨(s.toList.map fun c => c.toNat.toUInt8).toArray⟩

open Lean Elab Term in
/-- `include_bytes "path"`: the contents of the file at `path`, relative to the source file,
read when the term is elaborated. -/
elab "include_bytes " path:str : term => do
  let ctx ← readThe Lean.Core.Context
  let some dir := (System.FilePath.mk ctx.fileName).parent
    | throwError "cannot compute the directory of `{ctx.fileName}`"
  let bytes ← IO.FS.readBinFile (dir / path.getString)
  let s := String.ofList (bytes.toList.map fun b => Char.ofNat b.toNat)
  return Lean.mkApp (Lean.mkConst ``ofCharCodes) (Lean.mkStrLit s)

open Lean Elab Term in
/-- `include_text "path"`: the contents of the text file at `path`, relative to the source
file, read when the term is elaborated. -/
elab "include_text " path:str : term => do
  let ctx ← readThe Lean.Core.Context
  let some dir := (System.FilePath.mk ctx.fileName).parent
    | throwError "cannot compute the directory of `{ctx.fileName}`"
  let s ← IO.FS.readFile (dir / path.getString)
  return Lean.mkStrLit s

/-- A key, expected claims and a batch proof. -/
structure Fixture where
  system : ByteArray
  claims : ByteArray
  proof : ByteArray

def groupedPrep : Fixture where
  system := include_bytes "../Fixtures/MultiStark/system.bin"
  claims := include_bytes "../Fixtures/MultiStark/claims.bin"
  proof := include_bytes "../Fixtures/MultiStark/proof.bin"

def twoShard : Fixture where
  system := include_bytes "../Fixtures/MultiStark/two_shard/system.bin"
  claims := include_bytes "../Fixtures/MultiStark/two_shard/claims.bin"
  proof := include_bytes "../Fixtures/MultiStark/two_shard/proof.bin"

def unpinnedTwoShard : Fixture where
  system := include_bytes "../Fixtures/MultiStark/unpinned_two_shard/system.bin"
  claims := include_bytes "../Fixtures/MultiStark/unpinned_two_shard/claims.bin"
  proof := include_bytes "../Fixtures/MultiStark/unpinned_two_shard/proof.bin"

def unpinnedOneShard : Fixture :=
  { unpinnedTwoShard with proof := include_bytes "../Fixtures/MultiStark/unpinned_two_shard/one_shard.bin" }

def singleNoPrep : Fixture where
  system := include_bytes "../Fixtures/MultiStark/single_no_prep/system.bin"
  claims := include_bytes "../Fixtures/MultiStark/single_no_prep/claims.bin"
  proof := include_bytes "../Fixtures/MultiStark/single_no_prep/proof.bin"

def memsegTwoShard : Fixture where
  system := include_bytes "../Fixtures/MultiStark/memseg_two_shard/system.bin"
  claims := include_bytes "../Fixtures/MultiStark/memseg_two_shard/claims.bin"
  proof := include_bytes "../Fixtures/MultiStark/memseg_two_shard/proof.bin"

def prepFirst : Fixture where
  system := include_bytes "../Fixtures/MultiStark/prep_first/system.bin"
  claims := include_bytes "../Fixtures/MultiStark/prep_first/claims.bin"
  proof := include_bytes "../Fixtures/MultiStark/prep_first/proof.bin"

def prepFirstLogDeg : List ByteArray :=
  [include_bytes "../Fixtures/MultiStark/prep_first/logdeg_0/proof.bin",
   include_bytes "../Fixtures/MultiStark/prep_first/logdeg_1/proof.bin",
   include_bytes "../Fixtures/MultiStark/prep_first/logdeg_3/proof.bin",
   include_bytes "../Fixtures/MultiStark/prep_first/logdeg_4/proof.bin"]

def nonzeroCpow : ByteArray :=
  include_bytes "../Fixtures/MultiStark/single_no_prep/nonzero_cpow/proof.bin"

def belowFloor : Fixture where
  system := include_bytes "../Fixtures/MultiStark/single_no_prep/below_floor/system.bin"
  claims := include_bytes "../Fixtures/MultiStark/single_no_prep/below_floor/claims.bin"
  proof := include_bytes "../Fixtures/MultiStark/single_no_prep/below_floor/proof.bin"

/-- The fixtures whose keys carry the pinning flag and which the verifier accepts. -/
def acceptedPinned : List (String × Fixture) :=
  [("grouped_prep", groupedPrep), ("memseg_two_shard", memsegTwoShard), ("prep_first", prepFirst),
   ("single_no_prep", singleNoPrep)]

def pinned : List (String × Fixture) := acceptedPinned ++ [("two_shard", twoShard)]

def verify (f : Fixture) : Bool := verifyBatchBytes f.system f.claims f.proof

/-- The bytes with the low bit of the byte at `i` flipped. -/
def flipByte (bs : ByteArray) (i : Nat) : ByteArray :=
  if h : i < bs.size then bs.set i (bs[i] ^^^ 1) h else bs

/-- The key of a fixture with its parameters changed by `g`. -/
def mapParams (f : Fixture) (g : KeyParams → KeyParams) : ByteArray :=
  match decodeKey f.system with
  | some k => encodeKey { k with params := g k.params }
  | none => ByteArray.empty

/-- The production parameters `(2, 128, 20)` without stage-1 pinning. -/
def v6Unpinned : KeyParams := ⟨2, 0, 0, 1, 128, 0, 20, false⟩

/-- Changes to a fixture, each of which must make the verifier reject. -/
def commonChanges (f : Fixture) : List (String × Bool) :=
  let n := f.proof.size
  [("proof byte 12", verifyBatchBytes f.system f.claims (flipByte f.proof 12)),
   ("proof tail byte", verifyBatchBytes f.system f.claims (flipByte f.proof (n - 50))),
   ("truncated proof", verifyBatchBytes f.system f.claims (f.proof.extract 0 (n - 24))),
   ("claims last byte",
     verifyBatchBytes f.system (flipByte f.claims (f.claims.size - 1)) f.proof),
   ("key digest byte", verifyBatchBytes (flipByte f.system 6) f.claims f.proof),
   ("pinning flag toggled",
     verifyBatchBytes (mapParams f fun p => { p with stage1Pinning := !p.stage1Pinning })
       f.claims f.proof)]

/-- `commonChanges`, and for a pinned batch a changed value at `z₀`: the last value claimed at
`z₀` is the last extension element of the proof; flipping the low bit of its first byte keeps it
canonical. -/
def pinnedChanges (f : Fixture) : List (String × Bool) :=
  commonChanges f ++
    [("pinned value", verifyBatchBytes f.system f.claims (flipByte f.proof (f.proof.size - 24))),
     ("production parameters, unpinned",
       verifyBatchBytes (mapParams f fun _ => v6Unpinned) f.claims f.proof)]

/-- The names of the changes after which the verifier still accepts. -/
def acceptedChanges (changes : List (String × Bool)) : List String :=
  changes.filterMap fun (name, ok) => if ok then some name else none

/-! ## Acceptance -/

#guard acceptedPinned.all fun (_, f) => verify f
#guard verify unpinnedOneShard
#guard !Pinned.ixVerifyAccepts unpinnedOneShard.system unpinnedOneShard.claims unpinnedOneShard.proof

-- Every pinned fixture key is decoded by CertiFRI with the flag and rejected by Ix's own decoder.
#guard pinned.all fun (_, f) =>
  (match decodeKey f.system with | some k => k.params.stage1Pinning | none => false) &&
    (match StarkSystem.fromBytes f.system with | .ok _ => false | .error _ => true)

-- The unpinned keys are decoded by Ix's decoder.
#guard [unpinnedOneShard, unpinnedTwoShard].all fun f =>
  match StarkSystem.fromBytes f.system with | .ok _ => true | .error _ => false

-- `two_shard` leaves its fixed table inactive in its second shard: the Aiur profile rejects it,
-- CertiFRI's profile that allows inactive fixed tables accepts it.
#guard !verify twoShard
#guard match decodeKey twoShard.system with
  | some k => { Pinned.aiurProfile k with rejectInactivePreprocessed := false }.verifyBytesPinned
      twoShard.system twoShard.claims (Pinned.proofMessagesBytes twoShard.proof) twoShard.proof
  | none => false

-- `unpinned_two_shard` (like `two_shard`, its second shard leaves the fixed table inactive, and
-- its toy preprocessed table pulls on channel `2 = ROM_CHANNEL` without canonical `<ROM:w>`
-- segmentation): Wave 18 F34/F40 rejects multi-shard unsegmented `ROM = 2` pulls even when
-- inactive fixed tables are waived, in addition to the unpinned shard rule (`!unpinnedShardsOk`).
#guard !verify unpinnedTwoShard
#guard !verifyBatchBytesWithFloor unpinnedTwoShard.system unpinnedTwoShard.claims
  unpinnedTwoShard.proof none false true
#guard match StarkSystem.fromBytes unpinnedTwoShard.system, decodeClaims unpinnedTwoShard.claims,
    BatchProof.fromBytes unpinnedTwoShard.proof with
  | .ok sys, .ok _, .ok batch =>
    batch.preamble.headers.size == 2 && !unpinnedShardsOk sys 2 &&
      systemHasUnsegmentedRom sys &&
      verifyBatchWithFloor sys batch (32 - sys.params.logBlowup) false true == none
  | _, _, _ => false

/-! ## Rejection -/

#guard acceptedPinned.all fun (_, f) => acceptedChanges (pinnedChanges f) == []
#guard acceptedChanges (commonChanges unpinnedOneShard) == []

-- The production parameters without pinning are a key Ix's verifier handles (not the pinned
-- one); with pinning they pass the pinned verifier's floor.
#guard acceptedPinned.all fun (_, f) =>
  match decodeKey (mapParams f fun _ => { v6Unpinned with stage1Pinning := true }) with
  | some k => Pinned.keyFloorOk k.params
  | none => false

#guard prepFirstLogDeg.all fun p => !verifyBatchBytes prepFirst.system prepFirst.claims p

-- A nonzero commit proof-of-work witness at zero bits is rejected.
#guard !verifyBatchBytes singleNoPrep.system singleNoPrep.claims nonzeroCpow

-- A key below the security floor is rejected.
#guard !verify belowFloor

/-! ## CertiFRI's key checks on the pinned fixture keys -/

/-- `System.admissible`, `pinningOk` at `L = 5` over `GoldilocksExt3`, `mainWidthOk` and
`openingOk`, under the Aiur bounds of the key, and the whole key check `Pinned.keyOk`. -/
def keyChecks (f : Fixture) : Option (Bool × Bool × Bool × Bool × Bool) := do
  let k ← decodeKey f.system
  let sys ← k.toPinnedSystem
  let B := Pinned.aiurBounds k
  pure (sys.admissible, Admissible.pinningOk Goldilocks.order 3 5 B sys,
    Admissible.mainWidthOk sys, Admissible.openingOk 3 sys, Pinned.keyOk k)

#guard pinned.all fun (_, f) => keyChecks f == some (true, true, true, true, true)

/-- The wire-width check, whether the key has no fixed trace (`Pinned.noFixedOk`), the checks of
the generated-key statements every Aiur key passes (`Pinned.keyedBaseOk`), the integer-balance
check (`Pinned.keyedBalanceOk`), `constraintsPlainOk`, and whether the key bytes are the
encoding of the decoded key. -/
def keyedChecks (f : Fixture) : Option (Bool × Bool × Bool × Bool × Bool × Bool) := do
  let k ← decodeKey f.system
  let sys ← k.toPinnedSystem
  pure (k.wireOk, Pinned.noFixedOk k, Pinned.keyedBaseOk k, Pinned.keyedBalanceOk k,
    Admissible.constraintsPlainOk sys, encodeKey k == f.system)

-- The fixtures with a fixed table are keyed keys, `memseg_two_shard` has none; all pass every
-- check of the generated-key statements.
#guard [groupedPrep, twoShard, prepFirst].all fun f =>
  keyedChecks f == some (true, false, true, true, true, true)
#guard [memsegTwoShard, singleNoPrep].all fun f => keyedChecks f == some (true, true, true, true, true, true)

-- The statement checks hold on the statements of the accepted fixtures, read from their bytes.
#guard acceptedPinned.all fun (_, f) =>
  Pinned.statementOkBytes f.system f.claims (Pinned.proofMessagesBytes f.proof)

/-! ## The statement: claims and messages -/

/-- The claims and messages of a fixture, and `Model.statementOk` on them. -/
def statementOf (f : Fixture) : Option Bool := do
  let k ← decodeKey f.system
  let sys ← k.toPinnedSystem
  let cs ← Wire.decodeClaims f.claims
  let ms ← Wire.pinnedBatchMessagesOf f.proof
  pure (Model.statementOk sys cs ms)

#guard acceptedPinned.all fun (_, f) => statementOf f == some true

-- The messages of `memseg_two_shard` are one closure pair, read from the proof.
#guard (Wire.pinnedBatchMessagesOf memsegTwoShard.proof).map (·.size) == some 2

-- With the messages the proof carries the statement verifier accepts; with other messages
-- (none, the pair swapped, a changed boundary, undecodable bytes) it rejects.
#guard Pinned.verifyBatchBytesPinnedWith memsegTwoShard.system memsegTwoShard.claims
  (Pinned.proofMessagesBytes memsegTwoShard.proof) memsegTwoShard.proof

def memsegMessageChanges : List ByteArray :=
  match Wire.pinnedBatchMessagesOf memsegTwoShard.proof with
  | some ms =>
    [Wire.encodeMessages #[], Wire.encodeMessages ms.reverse,
     Wire.encodeMessages (ms.modify 1 fun m =>
       { m with args := m.args.modify 2 (· + Goldilocks.one) }),
     ByteArray.empty]
  | none => []

#guard memsegMessageChanges.length == 4
#guard memsegMessageChanges.all fun m =>
  !Pinned.verifyBatchBytesPinnedWith memsegTwoShard.system memsegTwoShard.claims m
    memsegTwoShard.proof

-- A batch without messages is not accepted for the closure pair of `memseg_two_shard`.
#guard !Pinned.verifyBatchBytesPinnedWith groupedPrep.system groupedPrep.claims
  (Pinned.proofMessagesBytes memsegTwoShard.proof) groupedPrep.proof

/-! ## Row budgets and batch decisions against `stark_key::admission` -/

def admissionKeys : List (String × ByteArray) :=
  [("one_circuit", include_bytes "../Fixtures/MultiStark/admission/one_circuit.bin"),
   ("four_by_256_len16", include_bytes "../Fixtures/MultiStark/admission/four_by_256_len16.bin"),
   ("sixteen_by_512_len32",
     include_bytes "../Fixtures/MultiStark/admission/sixteen_by_512_len32.bin"),
   ("four_by_1024_len48", include_bytes "../Fixtures/MultiStark/admission/four_by_1024_len48.bin"),
   ("unpinned_ud_160", include_bytes "../Fixtures/MultiStark/admission/unpinned_ud_160.bin"),
   ("unpinned_johnson", include_bytes "../Fixtures/MultiStark/admission/unpinned_johnson.bin"),
   ("unpinned_ud_160_wide",
     include_bytes "../Fixtures/MultiStark/admission/unpinned_ud_160_wide.bin")]

def vectorsTxt : String := include_text "../Fixtures/MultiStark/admission/vectors.txt"
def batchesTxt : String := include_text "../Fixtures/MultiStark/admission/batches.txt"

/-- The non-empty lines of a text file, split at spaces. -/
def rows (s : String) : List (List String) :=
  (s.splitOn "\n").filterMap fun l =>
    let ws := (l.splitOn " ").filter (· ≠ "")
    if ws.isEmpty then none else some ws

def keyOf (name : String) : Option Key :=
  (admissionKeys.find? (·.1 == name)).bind fun (_, b) => decodeKey b

/-- The key `name` as Ix's decoder reads it; defined for the keys without pinning. -/
def unpinnedSystemOf (name : String) : Option StarkSystem :=
  (admissionKeys.find? (·.1 == name)).bind fun (_, b) =>
    match StarkSystem.fromBytes b with | .ok sys => some sys | .error _ => none

/-- A line `name rows lookupRows admitted` of `vectors.txt`: the key's row budgets, and, for a
pinned key, whether it is admitted. -/
def vectorOk : List String → Bool
  | [name, rowsS, lookupS, admS] =>
    match keyOf name, rowsS.toNat?, lookupS.toNat? with
    | some k, some r, some lr =>
      match Pinned.pinnedBuild k with
      | some sys =>
        let B := Pinned.aiurBoundsOf k sys
        B.rows == r && B.lookupRows == lr &&
          (!k.params.stage1Pinning || Pinned.keyAdmissionOk k == (admS == "true"))
      | none => false
    | _, _, _ => false
  | _ => false

/-- A line `name shards logDegree rows lookupRows ok` of `batches.txt`: a batch of `shards`
shards, every circuit active at log height `logDegree`. For a pinned key the decision is the
height bound and the division-free budget comparison `Pinned.circuitBudgetOk`; for an unpinned
key, the shard rule `unpinnedShardsOk` (unique-decoding bits and the key's lookup rounds). -/
def batchOk : List String → Bool
  | [name, shardsS, ldS, rowsS, lookupS, okS] =>
    match keyOf name, shardsS.toNat?, ldS.toNat?, rowsS.toNat?, lookupS.toNat? with
    | some k, some s, some ld, some r, some lr =>
      match Pinned.pinnedBuild k with
      | some sys =>
        let lookups := (k.circuits.toList.map fun c => c.graph.lookups.size).sum
        let rowsOk := r == s * k.circuits.size * 2 ^ ld && lr == s * lookups * 2 ^ ld
        let ok :=
          if k.params.stage1Pinning then
            decide (ld ≤ sys.maxLogDegree) && Pinned.circuitBudgetOk k sys r lr
          else (unpinnedSystemOf name).any fun us => unpinnedShardsOk us s
        rowsOk && ok == (okS == "true")
      | none => false
    | _, _, _, _, _ => false
  | _ => false

#guard (rows vectorsTxt).length == 7 && (rows vectorsTxt).all vectorOk
#guard (rows batchesTxt).length == 10 && (rows batchesTxt).all batchOk

-- `unpinned_ud_160` and `unpinned_ud_160_wide` both reach `128` unique-decoding bits; the lookup
-- rounds of the wide key (`16 · 512` lookups of `32` arguments) exceed the budget at `2^16`
-- shards, so it admits only batches of one shard. `unpinned_johnson` is below `128` bits.
#guard ["unpinned_ud_160", "unpinned_ud_160_wide", "unpinned_johnson"].map
    (fun n => (unpinnedSystemOf n).map fun s => (udBits128Ok s.params, unpinnedRoundsOk s)) ==
  [some (true, true), some (true, false), some (false, true)]

end Tests.Ix.MultiStarkNative
