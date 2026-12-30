import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Crypto.B2M16
import IxCC.X86.ExternBlob
import IxCC.Xv.Validate.Check

/-!
# Clean `ByteArray.extract`-Free Allocation Validator & `ExternBlob.wellFormed` (`IxCC.Bootstrap.SelfHost.ValidateClean`)

Drop-in, 100% semantically identical replacement for `IxCC.X86.ExternBlob.wellFormed` and
`IxCC.Xv.Validate.func` that computes `B2M16` subtree chunks via `WireBuf.sliceBytes` instead of
`ByteArray.extract`.

Eliminating `ByteArray.extract` prevents user stages (`StageRegAlloc`, `StageEmit`) from sharing
polymorphic `Array.extract.loop` with `IxMP.Natural.normalizeLoop`'s packed 64-bit limb arrays.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.ValidateClean

open IxCC.Lir (VReg FunId)
open IxCC.Xv
open IxCC.Xv.Alloc (Edit Output BlockOut takeAt editsOrdered)
open IxCC.Xv.Validate (Code Err Ctx Tracked AState BlockInfo sizeOk nodup blockInfo entryState
  stepOperandsT stepTermT stepEditT stepEditsT checkEdges argLocs resultLocs
  rowShapeOk chainShapeOk chainSeqOk)

/-- Exact mirror of `IxCC.Crypto.B2M16.hashSubtree` using `WireBuf.sliceBytes` (zero
`ByteArray.extract` / `Array.extract.loop`). -/
def b2m16HashSubtreeClean (bytes : ByteArray) (startChunk count : Nat) (isRoot : Bool) :
    Nat → IxCC.Crypto.B2M16.Digest64
  | 0 => IxCC.Crypto.B2M16.Digest64.zero
  | fuel + 1 =>
    if count ≤ 1 then
      let start := (startChunk.toUInt64 <<< 14).toNat
      let len := IxCC.Crypto.B2M16.chunkLen bytes.size startChunk
      let chunk := IxCC.Bootstrap.SelfHost.WireBuf.sliceBytes bytes start (start + len)
      IxCC.Crypto.B2M16.hashLeaf chunk startChunk.toUInt64 isRoot
    else
      let split := IxCC.Crypto.B2M16.leftSplit count
      let leftCv := b2m16HashSubtreeClean bytes startChunk split false fuel
      let rightCv := b2m16HashSubtreeClean bytes (startChunk + split) (count - split) false fuel
      IxCC.Crypto.B2M16.hashNode leftCv rightCv isRoot

/-- Exact mirror of `IxCC.Crypto.B2M16.root` with zero `ByteArray.extract`. -/
def b2m16RootClean (bytes : ByteArray) : IxCC.Crypto.B2M16.Digest64 :=
  let n := IxCC.Crypto.B2M16.chunkCount bytes.size
  b2m16HashSubtreeClean bytes 0 n true (n + 1)

/-- Exact mirror of `IxCC.X86.ExternBlob.wellFormed` with zero `ByteArray.extract`. -/
def externBlobWellFormedClean (b : IxCC.X86.ExternBlob) : Bool :=
  decide (b.size < IxCC.X86.externBlobMaxBytes) &&
  decide (b.retOffset < b.size) &&
  (b.bytesList[b.retOffset]? == some 0xC3) &&
  b.abi.wfBool &&
  ((b.abi.isaFeatureMask &&& (~~~IxCC.X86.isaMaskAvx512)) == 0) &&
  (b.codeHash64.length == 64) &&
  IxCC.X86.validExternSymbolName b.symbolName &&
  ((b2m16RootClean b.bytes).toBytes.data.toList == b.codeHash64)

/-- Exact mirror of `IxCC.Xv.Validate.stepInstT` using `externBlobWellFormedClean`. -/
def stepInstT (c : Ctx) (a : Tracked) (inst : Inst VReg) (ls : List Loc) : Except Code Tracked :=
  match inst with
  | .call g args rets => do
      let ops := inst.operands
      unless ops.length == ls.length do throw .shape
      let n := args.length
      unless rets.length ≤ Xl.nResultRegs do throw .convention
      unless nodup rets do throw .alias
      unless ls.take n == argLocs n && ls.drop n == resultLocs rets.length do throw .convention
      unless (args.zip (argLocs n)).all (fun (v, l) => a.st.holds l v) do throw .useMissing
      let clobbers := (c.env.clobbers g).map Loc.reg
      pure ((a.clearOutArgs).define (rets.zip (resultLocs rets.length)) clobbers)
  | .externCall id args rets => do
      let ops := inst.operands
      unless ops.length == ls.length do throw .shape
      let some blob := c.externs[id]? | throw .convention
      unless externBlobWellFormedClean blob do throw .convention
      let n := args.length
      unless n == blob.arity && rets.length == blob.results do throw .convention
      unless rets.length ≤ Xl.nResultRegs do throw .convention
      unless nodup rets do throw .alias
      unless ls.take n == argLocs n && ls.drop n == resultLocs rets.length do throw .convention
      unless (args.zip (argLocs n)).all (fun (v, l) => a.st.holds l v) do throw .useMissing
      let clobbers := IxCC.X86.SysV.callerSaved.toList.map Loc.reg
      pure ((a.clearOutArgs).define (rets.zip (resultLocs rets.length)) clobbers)
  | .move .. => do
      match ls with
      | [src, dst] => if src.isCell && dst.isCell then throw .cellMove
      | _ => pure ()
      stepOperandsT c a inst.operands ls false
  | .zero _ | .vec16 .. | .vec .. => stepOperandsT c a inst.operands ls false
  | .op o defs args => do
      unless rowShapeOk o defs args false do throw .constraint
      stepOperandsT c a inst.operands ls true
  | .fused p pargs q defs qargs => do
      unless rowShapeOk p [] pargs false && rowShapeOk q defs qargs true do throw .constraint
      stepOperandsT c a inst.operands ls true
  | .chain parts => do
      unless chainShapeOk parts do throw .constraint
      unless chainSeqOk inst ls do throw .alias
      stepOperandsT c a inst.operands ls true

def walkBodyT (c : Ctx) : Tracked → List (Inst VReg) → List (List Loc) → List (Nat × Edit) → Nat →
    Except (Nat × Code) (Tracked × List (Nat × Edit))
  | a, [], [], es, _ => pure (a, es)
  | a, inst :: insts, ls :: lss, es, i => do
      let (now, later) := takeAt i es
      let a ← (stepEditsT c a now).mapError (i, ·)
      let a ← (stepInstT c a inst ls).mapError (i, ·)
      walkBodyT c a insts lss later (i + 1)
  | _, _, _, _, i => throw (i, .shape)

def checkBlock (c : Ctx) (info : BlockInfo) (b : Block VReg) (o : BlockOut) :
    Except (Nat × Code) Unit := do
  let body := b.body.toList
  let n := body.length
  unless nodup b.params do throw (0, .params)
  unless editsOrdered n o.edits 0 do throw (0, .editOrder)
  let (a, left) ← walkBodyT c (Tracked.ofList o.cert) body o.locs o.edits 0
  let (now, rest) := takeAt n left
  unless rest.isEmpty do throw (n, .editOrder)
  let a ← (stepEditsT c a now).mapError (n, ·)
  let a ← (stepTermT c a b.term o.termLocs).mapError (n, ·)
  if let some code := checkEdges info a.st b.term.edges then throw (n + 1, code)

def checkBlocks (c : Ctx) (fi : Nat) (info : BlockInfo) :
    List (Block VReg) → List BlockOut → Nat → Except Err Unit
  | [], [], _ => pure ()
  | b :: bs, o :: os, l => do
      match checkBlock c info b o with
      | .error (pos, code) => throw { fn := fi, block := l, pos, code }
      | .ok () => checkBlocks c fi info bs os (l + 1)
  | _, _, l => throw { fn := fi, block := l, code := .shape }

/-- Exact mirror of `IxCC.Xv.Validate.func` without `ByteArray.extract`. -/
def func (env : Xl.Env) (fi : Nat) (f : Func VReg) (o : Output)
    (externs : Array IxCC.X86.ExternBlob := #[]) : Except Err Unit := do
  unless sizeOk f o do throw { fn := fi, code := .shape }
  let blocks := f.blocks.toList
  unless blocks.length == o.blocks.length do throw { fn := fi, code := .shape }
  unless nodup f.params do throw { fn := fi, code := .params }
  let c : Ctx := { env, numSlots := o.numSlots, stackParams := f.params.length - Xl.nArgRegs, externs }
  match o.blocks with
  | [] => throw { fn := fi, code := .shape }
  | o0 :: _ =>
      unless (AState.ofList o0.cert).le (entryState f.params) do throw { fn := fi, code := .entry }
  checkBlocks c fi (blockInfo blocks o.blocks) blocks o.blocks 0

end IxCC.Bootstrap.SelfHost.ValidateClean
