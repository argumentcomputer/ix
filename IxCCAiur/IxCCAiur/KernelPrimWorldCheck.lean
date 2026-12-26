import IxCCAiur.KernelPrimCore
import IxCCAiur.CompressionIntrinsicsDefs
import Aiur.Library.U64
import Aiur.Library.U32
import Aiur.Library.List
import Aiur.Library.Bytes
import Aiur.Library.Field
import Aiur.Library.Field.Goldilocks
import Aiur.Library.Field.Goldilocks.Emulated
import Aiur.Library.Blake3

/-! # Demand-Driven KernelPrim Linker & World Check (`IxCCAiur.KernelPrimWorldCheck`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.KernelPrimLink

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower (Expr Pat Fn moduleName)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.CompressionIntrinsics
  (AliasSpec LinkConfig usesGoldilocksLibrary usesBlake3Library usesStarkIOLibrary
   usesKzgIOLibrary usesIxvmIOLibrary checkCompressionWorld)
open IxCC.AiurBackend.KernelPrimSpec (kernelPrimModule checkKernelPrimWorld)

/-! ## Section 4: Demand-Driven Deduplicated Multi-Field Linker & World Check -/

mutual

private def exprHasPrefix (pfx : String) : Expr → Bool
  | .call nm _ xs => nm.startsWith pfx || exprListHasPrefix pfx xs
  | .global nm _ => nm.startsWith pfx
  | .literal _ | .var _ | .control _ _ => false
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => exprListHasPrefix pfx xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => exprHasPrefix pfx x
  | .letValue _ x b | .binary _ x b => exprHasPrefix pfx x || exprHasPrefix pfx b
  | .matchValue x arms => exprHasPrefix pfx x || armsHasPrefix pfx arms

private def exprListHasPrefix (pfx : String) : List Expr → Bool
  | [] => false
  | x :: xs => exprHasPrefix pfx x || exprListHasPrefix pfx xs

private def armsHasPrefix (pfx : String) : List (Pat × Expr) → Bool
  | [] => false
  | (_, b) :: rest => exprHasPrefix pfx b || armsHasPrefix pfx rest

end

mutual

private def tyHasPrefix (pfx : String) : Lower.Ty → Bool
  | .named nm args => nm.startsWith pfx || tyListHasPrefix pfx args
  | .tuple ts => tyListHasPrefix pfx ts
  | .array t _ | .ptr t => tyHasPrefix pfx t
  | _ => false

private def tyListHasPrefix (pfx : String) : List Lower.Ty → Bool
  | [] => false
  | t :: ts => tyHasPrefix pfx t || tyListHasPrefix pfx ts

end

private def fnHasPrefix (pfx : String) (f : Fn) : Bool :=
  exprHasPrefix pfx f.body ||
  tyHasPrefix pfx f.result ||
  f.params.any (fun p => tyHasPrefix pfx p.2)

/-- True iff any function in `fns` references `KernelPrim::*`. -/
def usesKernelPrimLibrary (fns : List Fn) : Bool :=
  fns.any (fnHasPrefix "KernelPrim::")

/-- Deduplicated `Aiur.Modules.Program Nat` composition extending
`CompressionIntrinsics.linkedProgramNat` with demand-linked `KernelPrimSpec.kernelPrimModule`. -/
def linkedProgramWithKernelPrimNat (cfg : LinkConfig) (lp : LoweredProgram)
    (forceKernelPrim : Bool := false) : Aiur.Modules.Program Nat :=
  let prog := match cfg.aliasSpec? with
    | some spec => spec.prog
    | none => lp.program
  let fns := prog.functions
  let needKernelPrim := forceKernelPrim || usesKernelPrimLibrary fns
  let needBlake3 := cfg.linkBlake3 || usesBlake3Library fns
  let needGoldilocks := cfg.emulateGoldilocks || usesGoldilocksLibrary fns
  let needStarkIO := cfg.witnessIO || usesStarkIOLibrary fns
  let needKzgIO := cfg.witnessIO || usesKzgIOLibrary fns
  let needIxvmIO := cfg.witnessIO || usesIxvmIOLibrary fns
  let needBytes := needKernelPrim || needBlake3 || needStarkIO || needKzgIO || needIxvmIO ||
    fns.any (fnHasPrefix "Bytes::")
  let needLists := needBytes || needKernelPrim || needBlake3 || needStarkIO || needKzgIO ||
    needIxvmIO || fns.any (fnHasPrefix "Lists::")
  let needU64 := lp.tier == .u64 || needKernelPrim || needBlake3
  let needU32 := lp.tier == .u32 || needU64 || needKzgIO || needIxvmIO
  let needU8 := needU32 || needGoldilocks || needBytes || needStarkIO || needIxvmIO
  let needU8Byte := lp.tier == .byte256
  let needFields := FieldLower.usesFieldsLibrary fns || needBlake3 || needGoldilocks
  let acc : Aiur.Modules.Program Nat := {}
  let acc := if needU8Byte then acc.append TypedLower.u8ByteModule else acc
  let acc := if needU8 then acc.append Aiur.Library.U8.source else acc
  let acc := if needU32 then acc.append Aiur.Library.U32.declarations else acc
  let acc := if needU64 then acc.append Aiur.Library.U64.declarations else acc
  let acc := if needLists then acc.append Aiur.Library.List.declarations else acc
  let acc := if needFields then acc.append Aiur.Library.Field.declarations else acc
  let acc := if needBytes then acc.append Aiur.Library.Bytes.declarations else acc
  let acc := if needBlake3 then acc.append Aiur.Library.Blake3.declarations else acc
  let acc := if needGoldilocks then
    acc.append (if cfg.emulateGoldilocks then Aiur.Library.Field.Goldilocks.Emulated.declarations
                else Aiur.Library.Field.Goldilocks.declarations)
    else acc
  let acc := if needStarkIO then acc.append WitnessIO.starkIOModule else acc
  let acc := if needKzgIO then acc.append WitnessIO.kzgIOModule else acc
  let acc := if needIxvmIO then acc.append WitnessIO.ixvmIOModule else acc
  let acc := if needKernelPrim then acc.append kernelPrimModule else acc
  let progMod : Aiur.Modules.Program Nat :=
    { modules := [{ name := moduleName, body := .definitions { program := prog } }] }
  let acc := acc.append progMod
  match cfg.aliasSpec?.bind (·.extraModule?) with
  | some extraMod => acc.append { modules := [extraMod] }
  | none => acc

/-- Specialize `linkedProgramWithKernelPrimNat` over any prime field `F`
(Goldilocks, BN254 `Fr`, BLS12-381 `Fr`, or arbitrary `ZMod p`). -/
def linkedProgramWithKernelPrim (F : Type) [NatCast F] (cfg : LinkConfig)
    (lp : LoweredProgram) (forceKernelPrim : Bool := false) : Aiur.Modules.Program F :=
  (linkedProgramWithKernelPrimNat cfg lp forceKernelPrim).toField F

/-- Executable world check extending `CompressionIntrinsics.checkCompressionWorld` with
demand-gated `KernelPrimSpec.checkKernelPrimWorld`. -/
def checkKernelPrimLinkedWorld {F : Type} [Field F] [DecidableEq F]
    (s : Aiur.Generic.Source F) (lp : LoweredProgram)
    (aliasSpec? : Option AliasSpec := none) : Bool :=
  checkCompressionWorld s lp aliasSpec? &&
  (!usesKernelPrimLibrary lp.program.functions || checkKernelPrimWorld s)

theorem checkKernelPrimLinkedWorld_sound {F : Type} [Field F] [DecidableEq F]
    {s : Aiur.Generic.Source F} {lp : LoweredProgram} {aliasSpec? : Option AliasSpec}
    (h : checkKernelPrimLinkedWorld s lp aliasSpec? = true) :
    checkCompressionWorld s lp aliasSpec? = true ∧
    (usesKernelPrimLibrary lp.program.functions = true → checkKernelPrimWorld s = true) := by
  unfold checkKernelPrimLinkedWorld at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun hu => ?_⟩
  rcases h.2 with h0 | h1
  · exact absurd hu (by simp [h0])
  · exact h1


end IxCC.AiurBackend.KernelPrimLink
