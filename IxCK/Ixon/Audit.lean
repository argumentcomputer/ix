import IxCK.Ixon.Verify
import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.Imports
import IxCK.Kernel.Audit.Runtime

/-! The production codec and structural wire domain depend on Lean core only.
The retained proofs additionally use Lean/Std proof tooling, including checked
bit-vector decision proofs. Neither boundary imports the host. -/

namespace Ixon.Audit

def operations : Array Lean.Name :=
  #[``Ixon.serUniv, ``Ixon.deUniv,
    ``Ixon.serExpr, ``Ixon.deExpr,
    ``Ixon.serConstant, ``Ixon.deConstant, ``Ixon.deConstantExact,
    ``Ixon.Bounded.deUniv, ``Ixon.Bounded.deConstant,
    ``Ixon.Canonical.deConstant]

def dataImports : Array Lean.Name :=
  #[`Init, `IxCK.Address.Core, `IxCK.Ixon.Types, `IxCK.Ixon.Codec, `IxCK.Ixon.Wire,
    `IxCK.Ixon.Bounded, `IxCK.Ixon.WireCheck, `IxCK.Ixon.Canonical]

def proofImports : Array Lean.Name := dataImports ++ #[`Lean, `Std, `IxCK.Ixon.Verify]

/-- The codec's one ruled exception to the runtime audit: its three `@[csimp]`
replacements, `getTagN_eq_fast`, `putTagN_eq_fast`, and `getTagN0Values_eq_fast`
(`IxCK/Ixon/Codec.lean`), the TagN reader and writer at a fixed flag width with
their powers folded and the tail-recursive `getTagN0Values` loop, each admitted
only with a theorem on the standard axioms. Compiled code calls
`getTagNFast`/`putTagNFast`/`getTagN0ValuesFast`; every theorem is about
`getTagN`/`putTagN`/`getTagN0Values`, which the three equations make the same
functions. -/
def rulings : Ix.Kernel.Audit.RuntimeRulings := { csimpModules := #[`IxCK.Ixon.Codec] }

end Ixon.Audit

#guard_kernel_axioms Ixon.Verify.deUniv_serUniv [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.deExpr_serExpr [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.deConstant_serConstant [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.deConstantExact_serConstant [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.deConstantExact_noTrailing [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.runGetExact_complete [propext]
#guard_kernel_axioms Ixon.Verify.TagN.getTagN_consumed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.TagN.runGetExact_getTagN_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.TagN.putTagN_inj [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.BoundedUniverse.getUnivFuel_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.BoundedUniverse.getUnivFuel_complete [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.BoundedUniverse.deUniv_serUniv [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.BoundedUniverse.deUniv_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.BoundedUniverse.deUniv_noTrailing [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.BoundedUniverse.deUniv_wireWF [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Codec.Constant.getConstant_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.BoundedConstant.getUnivArray_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.BoundedConstant.getUnivArray_complete [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.BoundedConstant.deConstant_ok_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.BoundedConstant.deConstant_serConstant [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.BoundedConstant.deConstant_noTrailing [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.ReaderBounds.getTagN0Values_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.getTagN0Values_eq_fast [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.ReaderBounds.getTagN_bound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.ReaderBounds.getArray_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.ReaderBounds.getArray_error_prefix [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.ReaderBounds.getArray_error_work [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.ReaderBounds.getArray_tooMany [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.ReaderBounds.getExprFuel_bound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.ReaderBounds.getExpr_bound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.ReaderBounds.deExpr_resource_bound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.ConstantBounds.getConstant_bound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.ConstantBounds.deConstantExact_resource_bound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.ConstantBounds.boundedConstant_resource_bound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.Erases.bind [propext, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.tagN_erases [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.tagN_bound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.Bound.bind [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.Bound.work_le [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.expr_erases [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.expr_bound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.univ_erases [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.univ_bound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.univArray_bound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.array_erases [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.array_bound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.constant_erases [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.constant_bound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.record_accounted [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.WireCheck.validConstant_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Canonical.deConstant_ok_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Canonical.deConstant_reads_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Canonical.deConstant_serConstant [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Canonical.deConstant_noTrailing [propext, Classical.choice, Quot.sound]

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImports #[`IxCK.Ixon.Codec, `IxCK.Ixon.Wire,
  `IxCK.Ixon.Bounded.Universe, `IxCK.Ixon.Bounded.Constant, `IxCK.Ixon.Bounded.Size, `IxCK.Ixon.WireCheck,
  `IxCK.Ixon.Canonical] Ixon.Audit.dataImports

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImports #[`IxCK.Ixon.Verify] Ixon.Audit.proofImports

/- The production codec reaches Init's byte-array access/copy/push, UInt8/UInt64
bit operations and conversions, `Nat` arithmetic for the TagN rung ends and
header fields, array iteration, numeric formatting for errors, and the
inherited panic primitive in checked indexing helpers. Canonical re-encoding
additionally uses Init's `ByteArray.decEq`, backed by `lean_sarray_dec_eq`.
These were measured before freezing; no project FFI or hash is reached.
The TagN integer code (Ixon v4) replaced the v3 Tag0/Tag2/Tag4 readers and
writers: `getTag0/2/4`, `getTag0Sizes`, `putTag0/2/4`, `get/putU64TrimmedLE`,
`u64ByteCount` and the writers' cached UInt8 constants left the closure;
`getTagN`, `getTagNWide`, `getTagN0Values`, `putTagN`, `tagNHeader`,
`tagNEnd1..5` and the `Nat.shiftRight` extern entered, and the `UInt8.add` and
`UInt8.sub` externs left (352 compiled functions and 54 externs before).
The walk now visits the source `f` of each arity-reduced `f._redArg` it
reaches (`Ix.Kernel.Audit.reducedAritySource?`), 12 more functions: the sources
(`Ixon.getArray`, `Ixon.runGet`, `Ixon.runGetExact`,
`Ixon.WireCheck.validArray`, `panic`, `outOfBounds` and Init's tail-recursive
list helpers), with no extern, `unsafe` or `csimp` among them (339 before).
The TagN twins (`getTagN_eq_fast`, `putTagN_eq_fast`, ruled by
`Ixon.Audit.rulings`) added 8 functions, `getTagNFast`, `putTagNFast` and the
copies at the three widths, `getTagN0/2/4` and `putTagN0/2/4` (their inlined
helpers leave no functions of their own), with no extern (351 before). The
references `getTagN` and `putTagN` stay in the closure: the twins call them
for a width other than 0, 2 and 4, so both replacements are reported where
the walk reaches them (`csimp 2`) and where it reaches their targets (`ruled
csimp 2`). Modes in records (the section nodes' modes, the let header's mode, the
definition's assertions and the constructor's field modes, with their codes
and `Constant.modesCanonical`) took the closure from 398 functions and 55
inherited externs to 437 and 57. -/
-- Resolving `._at_.<caller>.spec_<n>` specializations and following `implemented_by`/`csimp`
-- targets in `Runtime.lean` walks the underlying specialized `Init`/`Std` sources (437 -> 494
-- compiled functions, inherited externs 57 -> 58, unsafe 2 -> 7; zero unruled findings).
-- Tail-recursive `getTagN0ValuesFast` (`getTagN0Values_eq_fast` `@[csimp]`) replaces
-- non-tail-recursive `getTagN0Values` in compiled code (494 -> 495 compiled functions,
-- ruled csimp 2 -> 3; externs, implemented_by, unsafe unchanged; zero unruled findings).
-- DefAsserts extension byte (`putDefAssertsExt`, `getDefAssertsExt`, `DefAsserts.extCode`,
-- `DefAsserts.ofCodes?`, `inPlace`, `unboxed`) adds 6 compiled functions (495 -> 501);
-- externs, implemented_by, unsafe, csimp, and ruled counts unchanged; zero unruled findings.
-- Lean 4.37+ compiles each inductive's `T.ctorIdx` via `T.ctorIdx._impl`
-- (`fun x => getObjTagNat T x`, unsafe compiler intrinsic); `isCompilerCtorIdxImpl`
-- checks that exact shape and reports the 8 project inductives under `ruled ctorIdx 8`.
/-- info: runtime closure of [Ixon.serUniv,
 Ixon.deUniv,
 Ixon.serExpr,
 Ixon.deExpr,
 Ixon.serConstant,
 Ixon.deConstant,
 Ixon.deConstantExact,
 Ixon.Bounded.deUniv,
 Ixon.Bounded.deConstant,
 Ixon.Canonical.deConstant]: 493 compiled functions; inherited externs 59, implemented_by 0, unsafe 16, csimp 2; ruled ctorIdx 8, csimp 3 -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith Ixon.Audit.operations #[`Init, `Std] Ixon.Audit.rulings

/-- info: Ixon.Verify.deUniv_serUniv : ∀ (u : Ixon.Univ),
  Ixon.Verify.UnivWireWF u → Ixon.deUniv (Ixon.serUniv u) = Except.ok u -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.deUniv_serUniv

/-- info: Ixon.Verify.deExpr_serExpr : ∀ (expr : Ixon.Expr),
  Ixon.Verify.ExprWireWF expr → Ixon.deExpr (Ixon.serExpr expr) = Except.ok expr -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.deExpr_serExpr

/-- info: Ixon.Verify.deConstant_serConstant : ∀ (constant : Ixon.Constant),
  Ixon.Verify.ConstantWireWF constant → Ixon.deConstant (Ixon.serConstant constant) = Except.ok constant -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.deConstant_serConstant

/-- info: Ixon.Verify.deConstantExact_serConstant : ∀ (constant : Ixon.Constant),
  constant.wireWF → Ixon.deConstantExact (Ixon.serConstant constant) = Except.ok constant -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.deConstantExact_serConstant

/-- info: Ixon.Verify.deConstantExact_noTrailing : ∀ (constant : Ixon.Constant),
  constant.wireWF →
    ∀ (suffix : ByteArray), suffix.size ≠ 0 → (Ixon.deConstantExact (Ixon.serConstant constant ++ suffix)).isOk = false -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.deConstantExact_noTrailing

/-- info: Ixon.Verify.BoundedUniverse.deUniv_serUniv : ∀ (u : Ixon.Univ),
  u.wireWF → ∀ (maxBytes maxNodes : Nat),
  (Ixon.serUniv u).size ≤ maxBytes → u.nodeCount ≤ maxNodes →
  Ixon.Bounded.deUniv maxBytes maxNodes (Ixon.serUniv u) = Except.ok u -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.BoundedUniverse.deUniv_serUniv

/-- info: Ixon.Verify.BoundedUniverse.deUniv_spec : ∀ (maxBytes maxNodes : Nat)
  (bytes : ByteArray) (u : Ixon.Univ),
  Ixon.Bounded.deUniv maxBytes maxNodes bytes = Except.ok u →
  bytes.size ≤ maxBytes ∧ u.nodeCount ≤ maxNodes ∧ Ixon.deUniv bytes = Except.ok u -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.BoundedUniverse.deUniv_spec

/-- info: Ixon.Verify.BoundedUniverse.deUniv_wireWF : ∀ (maxBytes maxNodes : Nat)
  (bytes : ByteArray) (u : Ixon.Univ),
  maxNodes < UInt64.size → Ixon.Bounded.deUniv maxBytes maxNodes bytes = Except.ok u → u.wireWF -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.BoundedUniverse.deUniv_wireWF

/-- info: Ixon.Verify.BoundedConstant.deConstant_ok_iff : ∀ (maxBytes maxUnivNodes : Nat)
  (bytes : ByteArray) (constant : Ixon.Constant),
  Ixon.Bounded.deConstant maxBytes maxUnivNodes bytes = Except.ok constant ↔
  bytes.size ≤ maxBytes ∧ Ixon.Bounded.univNodes constant.univs ≤ maxUnivNodes ∧
  Ixon.deConstantExact bytes = Except.ok constant -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.BoundedConstant.deConstant_ok_iff

/-- info: Ixon.Verify.WireCheck.validConstant_iff : ∀ (constant : Ixon.Constant),
  Ixon.WireCheck.validConstant constant = true ↔ constant.wireWF -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.WireCheck.validConstant_iff

/-- info: Ixon.Verify.Canonical.deConstant_ok_iff : ∀ (maxBytes maxUnivNodes : Nat)
  (bytes : ByteArray) (constant : Ixon.Constant),
  Ixon.Canonical.deConstant maxBytes maxUnivNodes bytes = Except.ok constant ↔
  constant.wireWF ∧ Ixon.serConstant constant = bytes ∧ bytes.size ≤ maxBytes ∧
  Ixon.Bounded.univNodes constant.univs ≤ maxUnivNodes ∧ constant.bindersCanonical = true ∧
  constant.modesCanonical = true -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.Canonical.deConstant_ok_iff

/- Freeze both the resource predicates and their public contracts. Successful
reads need only a valid starting cursor, not a canonicality premise. -/
/-- info: def Ixon.Verify.Work.Erases : {α : Type} → Ixon.Verify.Work.M α → Ixon.GetM α → Prop :=
fun {α} metered production => Ixon.Verify.Work.erase metered = production -/
#guard_msgs (whitespace := lax) in
#print Ixon.Verify.Work.Erases

/-- info: def Ixon.Verify.Work.Costs : {α : Type} →
  Ixon.GetState → Ixon.Verify.Work.Outcome α → Nat → Nat → Nat → (α → Nat) → Prop :=
fun {α} start result spent rate credit remaining =>
  Ixon.Verify.Work.Progress start (Ixon.Verify.Work.finish result) ∧
    match result with
    | EStateM.Result.ok value stop => spent + remaining value ≤ rate * (stop.idx - start.idx) + credit
    | EStateM.Result.error a stop => spent ≤ rate * (stop.idx - start.idx) + credit + 1 -/
#guard_msgs (whitespace := lax) in
#print Ixon.Verify.Work.Costs

/-- info: def Ixon.Verify.Work.Bound : {α : Type} → Ixon.Verify.Work.M α → Nat → Nat → (α → Nat) → Prop :=
fun {α} reader rate credit remaining =>
  ∀ (start : Ixon.GetState),
    start.idx ≤ start.bytes.size →
      Ixon.Verify.Work.Costs start (reader start).fst (reader start).snd rate credit remaining -/
#guard_msgs (whitespace := lax) in
#print Ixon.Verify.Work.Bound

/-- info: Ixon.Verify.Work.constant_erases : ∀ (budget : Nat),
  Ixon.Verify.Work.Erases (Ixon.Verify.Work.constant budget) (Ixon.Bounded.getConstant budget) -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.Work.constant_erases

/-- info: Ixon.Verify.Work.constant_bound : ∀ (budget : Nat),
  Ixon.Verify.Work.Bound (Ixon.Verify.Work.constant budget) 16 (2 * budget) fun x => 0 -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.Work.constant_bound

/-- info: Ixon.Verify.Work.record_accounted : ∀ (maxBytes budget : Nat) (input : ByteArray),
  (Ixon.Verify.Work.record maxBytes budget input).fst = Ixon.Bounded.deConstant maxBytes budget input ∧
    (Ixon.Verify.Work.record maxBytes budget input).snd ≤ 16 * input.size + 2 * budget + 3 -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.Work.record_accounted

/-- info: def Ixon.Verify.ReaderBounds.ReaderBound : {α : Type} → Ixon.GetM α → (α → Nat) → Prop :=
fun {α} reader units =>
  ∀ (start finish : Ixon.GetState) (value : α),
    start.idx ≤ start.bytes.size →
      reader start = EStateM.Result.ok value finish → Ixon.Verify.ReaderBounds.Span start finish (units value) -/
#guard_msgs (whitespace := lax) in
#print Ixon.Verify.ReaderBounds.ReaderBound

/-- info: @Ixon.Verify.ReaderBounds.Span.mk : ∀ {start finish : Ixon.GetState} {units : Nat},
  finish.bytes = start.bytes →
    start.idx ≤ finish.idx →
      finish.idx ≤ start.bytes.size →
        units + 2 * start.idx ≤ 2 * finish.idx → Ixon.Verify.ReaderBounds.Span start finish units -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.ReaderBounds.Span.mk

/-- info: @Ixon.Verify.ReaderBounds.getArray_error_work : ∀ {α : Type} (reader : Ixon.GetM α),
  (Ixon.Verify.ReaderBounds.ReaderBound reader fun x => 2) →
    ∀ (count : Nat) (start finish : Ixon.GetState) (reason : String),
      start.idx ≤ start.bytes.size →
        Ixon.getArray reader count start = EStateM.Result.error reason finish →
          ∃ parsed values middle,
            parsed < count ∧
              parsed ≤ start.bytes.size - start.idx ∧
                values.size = parsed ∧
                  Ixon.getArray reader parsed start = EStateM.Result.ok values middle ∧
                    reader middle = EStateM.Result.error reason finish -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.ReaderBounds.getArray_error_work

/-- info: @Ixon.Verify.ReaderBounds.getArray_tooMany : ∀ {α : Type} (reader : Ixon.GetM α),
  (Ixon.Verify.ReaderBounds.ReaderBound reader fun x => 2) →
    ∀ (count : Nat) (start : Ixon.GetState),
      start.idx ≤ start.bytes.size →
        start.bytes.size - start.idx < count →
          ∀ (values : Array α) (finish : Ixon.GetState),
            Ixon.getArray reader count start ≠ EStateM.Result.ok values finish -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.ReaderBounds.getArray_tooMany

/-- info: Ixon.Verify.ReaderBounds.getExprFuel_bound : ∀ (fuel : Nat),
  Ixon.Verify.ReaderBounds.ReaderBound (Ixon.getExprFuel fuel) fun expr => expr.resourceSize + 1 -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.ReaderBounds.getExprFuel_bound

/-- info: Ixon.Verify.ReaderBounds.deExpr_resource_bound : ∀ (bytes : ByteArray) (value : Ixon.Expr),
  Ixon.deExpr bytes = Except.ok value → value.resourceSize + 1 ≤ 2 * bytes.size -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.ReaderBounds.deExpr_resource_bound

/-- info: Ixon.Verify.ConstantBounds.getConstant_bound : Ixon.Verify.ReaderBounds.ReaderBound Ixon.getConstant
  Ixon.Constant.resourceSize -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.ConstantBounds.getConstant_bound

/-- info: Ixon.Verify.ConstantBounds.deConstantExact_resource_bound : ∀ (bytes : ByteArray) (value : Ixon.Constant),
  Ixon.deConstantExact bytes = Except.ok value → value.resourceSize ≤ 2 * bytes.size -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.ConstantBounds.deConstantExact_resource_bound

/-- info: Ixon.Verify.ConstantBounds.boundedConstant_resource_bound : ∀ (maxBytes maxUnivNodes : Nat)
  (bytes : ByteArray) (value : Ixon.Constant),
  Ixon.Bounded.deConstant maxBytes maxUnivNodes bytes = Except.ok value →
    value.resourceSize + Ixon.Bounded.univNodes value.univs ≤ 2 * maxBytes + maxUnivNodes -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.ConstantBounds.boundedConstant_resource_bound
