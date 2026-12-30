import Aiur.AST
import Aiur.Artifact
import Aiur.Execution.Bytecode
import Aiur.Execution.Compile
import Aiur.Execution.Encode
import Mathlib.Data.ZMod.Basic
import Aiur.Modules.Link
import IxMP.Field.Goldilocks
import Std.Data.HashMap

/-!
# `IxCCAiurNative.ArtifactDecode`: Fail-Closed `.ixa` & `Aiur` Frontend Decoder

Decodes `Aiur` programs into validated Goldilocks (`p = 2^64 - 2^32 + 1`) `CheckedProgram`
structures from ANY of three pure-Lean sources (zero Rust, zero FFI):
1. Compiled `.ixa` (`IXAIURP\0` format v2) or execution (`IXAIURX\0`) byte arrays via `Aiur.Ixon.GetM`;
2. Direct `Aiur.Program Aiur.Library.U32.Goldilocks.F` (monomorphic AST);
3. Direct `Aiur.Modules.Program Nat` (`aiur_modules% "..."` toplevel programs).

Also encodes `PF_R` `.rodata` `IOBuffer` + static hint + entry-argument arenas consumed
zero-copy at `rodataBase = 0x0800_0000` by the compiled native x86-64 `ProverShell` binary.
-/

set_option autoImplicit false

namespace IxCCAiurNative

open Aiur
open Aiur.Execution
open Aiur.Ixon

/-- Goldilocks prime modulus `p = 2^64 - 2^32 + 1 = 0xFFFFFFFF00000001`. -/
def glModulusNat : Nat := 18446744069414584321

/-- Goldilocks prime as `UInt64` (`0xFFFFFFFF00000001`). -/
def glModU64 : UInt64 := 0xFFFFFFFF00000001

/-- Goldilocks reduction constant `ε = 2^32 - 1 = 0xFFFFFFFF`. -/
def glEpsU64 : UInt64 := 0x00000000FFFFFFFF

/-- Canonicalize any `Nat` into a Goldilocks `UInt64` in `[0, p)`. -/
@[inline] def glOfNat (n : Nat) : UInt64 :=
  UInt64.ofNat (n % glModulusNat)

/-- Goldilocks prime field `ZMod (2^64 - 2^32 + 1)`, definitionally equal to
`Aiur.Library.U32.Goldilocks.F`. -/
abbrev AiurGoldilocksF := ZMod glModulusNat

/-- Convert an `AiurGoldilocksF` (`ZMod p`) element into canonical `UInt64`. -/
@[inline] def glOfAiurF (x : AiurGoldilocksF) : UInt64 :=
  UInt64.ofNat x.val

/-- Convert canonical `UInt64` into `AiurGoldilocksF`. -/
@[inline] def aiurFOfGl (x : UInt64) : AiurGoldilocksF :=
  (x.toNat : AiurGoldilocksF)

/-- Convert `Aiur.Execution.Instruction F` to `Instruction UInt64` using `enc`. -/
def mapInstruction {F : Type} (enc : F → UInt64) : Instruction F → Instruction UInt64
  | .literal d v => .literal d (enc v)
  | .copy ds ss => .copy ds ss
  | .neg d s => .neg d s
  | .binary d op l r => .binary d op l r
  | .guard ts msg => .guard (ts.map fun (r, v) => (r, enc v)) msg
  | .branch ts target => .branch (ts.map fun (r, v) => (r, enc v)) target
  | .jump target => .jump target
  | .call fn args dsts => .call fn args dsts
  | .store ty vals d => .store ty vals d
  | .load ty ptr dsts => .load ty ptr dsts
  | .hint ty kty key dsts ch => .hint ty kty key dsts ch
  | .assertEq l r a => .assertEq l r a
  | .ret vals => .ret vals
  | .fail msg => .fail msg
  | .ptrEq d l r => .ptrEq d l r

/-- Convert `Aiur.Execution.Bytecode F` into canonical `UInt64` bytecode. -/
def mapBytecode {F : Type} (enc : F → UInt64) (bc : Bytecode F) : Bytecode UInt64 :=
  { functions := bc.functions.map fun fn =>
      { fn with code := fn.code.map (mapInstruction enc) }
    enums := bc.enums
    tables := bc.tables.map fun t =>
      { t with rows := t.rows.map fun r => r.map enc }
    maps := bc.maps
    entries := bc.entries }

/-! ## Validated `CheckedProgram` Representation -/

/-- Validated flat-width metadata for one `Aiur` function. -/
structure CheckedFunction where
  id : Nat
  name : String
  params : List Ty
  result : Ty
  inWords : Nat
  outWords : Nat
  registers : Nat
  code : Array (Instruction UInt64)
  deriving Repr, BEq

/-- Validated static map descriptor with flat input/output widths. -/
structure CheckedMap where
  callableId : Nat
  name : String
  params : List Ty
  result : Ty
  inWords : Nat
  outWords : Nat
  inputTable : Nat
  outputTable : Nat
  deriving Repr, BEq

/-- Validated static table with canonical `UInt64` rows. -/
structure CheckedTable where
  name : String
  type : Ty
  width : Nat
  rows : Array (Array UInt64)
  deriving Repr, BEq

/-- Entrypoint signature & callable resolution. -/
structure CheckedEntry where
  name : String
  fnId : Nat
  inWords : Nat
  outWords : Nat
  deriving Repr, BEq

/-- Fully validated Goldilocks `Aiur` execution program ready for `ExecMir` lowering. -/
structure CheckedProgram where
  functions : Array CheckedFunction
  enums : Declarations
  tables : Array CheckedTable
  maps : Array CheckedMap
  entries : Array CheckedEntry
  deriving Repr, BEq

/-- Compute exact flat Goldilocks word width of a `Ty` using `Declarations`. -/
def tyFlatWidth (decls : Declarations) (ty : Ty) : Except String Nat :=
  match decls.layout ty with
  | .ok lay => .ok lay.width
  | .error e => .error s!"layout error for {reprStr ty}: {reprStr e}"

/-- Compute sum of flat word widths of a list of `Ty`s. -/
def tysFlatWidth (decls : Declarations) (tys : List Ty) : Except String Nat := do
  let mut total := 0
  for ty in tys do
    total := total + (← tyFlatWidth decls ty)
  pure total

private def checkReg (fnName : String) (numRegs r : Nat) : Except String Unit := do
  unless r < numRegs do
    throw s!"function {fnName}: register r{r} out of bounds (registers = {numRegs})"

private def checkRegs (fnName : String) (numRegs : Nat) (rs : List Nat) : Except String Unit := do
  for r in rs do checkReg fnName numRegs r

private def checkFieldU64 (fnName : String) (v : UInt64) : Except String Unit := do
  unless v.toNat < glModulusNat do
    throw s!"function {fnName}: non-canonical field literal {v.toNat}"

/-- Validate structural invariants of an `Aiur.Execution.Bytecode UInt64` and build
a `CheckedProgram`. Rejects out-of-bounds registers, jump targets, callables, or
non-canonical Goldilocks literals fail-closed. -/
def validateBytecode (bc : Bytecode UInt64) : Except String CheckedProgram := do
  let numFns := bc.functions.length
  let numCallables := numFns + bc.maps.length
  let mut checkedFns : Array CheckedFunction := Array.mkEmpty numFns
  let mut idx := 0
  for fn in bc.functions do
    let inW ← tysFlatWidth bc.enums fn.params
    let outW ← tyFlatWidth bc.enums fn.result
    unless inW ≤ fn.registers do
      throw s!"function {fn.name}: input width {inW} exceeds register count {fn.registers}"
    let nCode := fn.code.size
    unless 0 < nCode do
      throw s!"function {fn.name}: empty bytecode"
    for h : pc in [:nCode] do
      let ins := fn.code[pc]
      match ins with
      | .literal d v =>
          checkReg fn.name fn.registers d
          checkFieldU64 fn.name v
      | .copy ds ss =>
          unless ds.length == ss.length do
            throw s!"function {fn.name}@{pc}: copy length mismatch"
          checkRegs fn.name fn.registers ds
          checkRegs fn.name fn.registers ss
      | .neg d s =>
          checkReg fn.name fn.registers d
          checkReg fn.name fn.registers s
      | .binary d _ l r =>
          checkReg fn.name fn.registers d
          checkReg fn.name fn.registers l
          checkReg fn.name fn.registers r
      | .guard ts _ =>
          for (r, v) in ts do
            checkReg fn.name fn.registers r
            checkFieldU64 fn.name v
      | .branch ts target =>
          for (r, v) in ts do
            checkReg fn.name fn.registers r
            checkFieldU64 fn.name v
          unless target < nCode do
            throw s!"function {fn.name}@{pc}: branch target {target} >= {nCode}"
      | .jump target =>
          unless target < nCode do
            throw s!"function {fn.name}@{pc}: jump target {target} >= {nCode}"
      | .call callee args dsts =>
          unless callee < numCallables do
            throw s!"function {fn.name}@{pc}: call target {callee} >= {numCallables}"
          checkRegs fn.name fn.registers args
          checkRegs fn.name fn.registers dsts
      | .store ty vals d =>
          let w ← tyFlatWidth bc.enums ty
          unless vals.length == w do
            throw s!"function {fn.name}@{pc}: store width mismatch"
          checkRegs fn.name fn.registers vals
          checkReg fn.name fn.registers d
      | .load ty ptr dsts =>
          let w ← tyFlatWidth bc.enums ty
          unless dsts.length == w do
            throw s!"function {fn.name}@{pc}: load width mismatch"
          checkReg fn.name fn.registers ptr
          checkRegs fn.name fn.registers dsts
      | .hint ty kty key dsts _ =>
          let w ← tyFlatWidth bc.enums ty
          let kw ← tyFlatWidth bc.enums kty
          unless dsts.length == w && key.length == kw do
            throw s!"function {fn.name}@{pc}: hint width mismatch"
          checkRegs fn.name fn.registers key
          checkRegs fn.name fn.registers dsts
      | .assertEq l r _ =>
          unless l.length == r.length do
            throw s!"function {fn.name}@{pc}: assertEq width mismatch"
          checkRegs fn.name fn.registers l
          checkRegs fn.name fn.registers r
      | .ret vals =>
          unless vals.length == outW do
            throw s!"function {fn.name}@{pc}: ret width {vals.length} != {outW}"
          checkRegs fn.name fn.registers vals
      | .fail _ => pure ()
      | .ptrEq d l r =>
          checkReg fn.name fn.registers d
          checkReg fn.name fn.registers l
          checkReg fn.name fn.registers r
    checkedFns := checkedFns.push {
      id := idx, name := fn.name, params := fn.params, result := fn.result,
      inWords := inW, outWords := outW, registers := fn.registers, code := fn.code
    }
    idx := idx + 1
  let mut checkedTables : Array CheckedTable := Array.mkEmpty bc.tables.length
  for t in bc.tables do
    let w ← tyFlatWidth bc.enums t.type
    let mut rowsArr : Array (Array UInt64) := Array.mkEmpty t.rows.length
    for row in t.rows do
      unless row.length == w do
        throw s!"table {t.name}: row width {row.length} != {w}"
      for v in row do
        unless v.toNat < glModulusNat do
          throw s!"table {t.name}: non-canonical literal {v.toNat}"
      rowsArr := rowsArr.push row.toArray
    checkedTables := checkedTables.push { name := t.name, type := t.type, width := w, rows := rowsArr }
  let mut checkedMaps : Array CheckedMap := Array.mkEmpty bc.maps.length
  let mut mapIdx := 0
  for m in bc.maps do
    let inW ← tysFlatWidth bc.enums m.params
    let outW ← tyFlatWidth bc.enums m.result
    unless m.input < checkedTables.size && m.output < checkedTables.size do
      throw s!"map {m.name}: table index out of bounds"
    checkedMaps := checkedMaps.push {
      callableId := numFns + mapIdx, name := m.name, params := m.params, result := m.result,
      inWords := inW, outWords := outW, inputTable := m.input, outputTable := m.output
    }
    mapIdx := mapIdx + 1
  let mut checkedEntries : Array CheckedEntry := Array.mkEmpty bc.entries.length
  for (ename, cid) in bc.entries do
    if h : cid < checkedFns.size then
      let f := checkedFns[cid]
      checkedEntries := checkedEntries.push {
        name := ename, fnId := cid, inWords := f.inWords, outWords := f.outWords
      }
    else
      throw s!"entry {ename}: callable {cid} is not a function"
  pure {
    functions := checkedFns
    enums := bc.enums
    tables := checkedTables
    maps := checkedMaps
    entries := checkedEntries
  }

/-- Compile a monomorphic `Aiur.Program AiurGoldilocksF` into `CheckedProgram`. -/
def ofAiurProgram (prog : Aiur.Program AiurGoldilocksF)
    (entries : List String) : Except String CheckedProgram := do
  let bc ← Aiur.Execution.compile prog entries
  validateBytecode (mapBytecode glOfAiurF bc)

/-- Compile a toplevel `Aiur.Modules.Program Nat` (`aiur_modules% "..."`) into `CheckedProgram`. -/
def ofModulesProgram (prog : Aiur.Modules.Program Nat)
    (entries : List String) : Except String CheckedProgram := do
  let source := prog.toField AiurGoldilocksF
  let prepared ← Aiur.Modules.prepare source entries
  let bc ← prepared.compileExecution
  validateBytecode (mapBytecode glOfAiurF bc)

/-! ## Fail-Closed `.ixa` (`IXAIURP\0` v2 & `IXAIURX\0`) Binary Artifact Decoder -/

private def getScalarGl : GetM UInt64 := do
  let n ← getNat
  unless n < glModulusNat do fail s!"scalar {n} >= Goldilocks modulus"
  pure (UInt64.ofNat n)

private def getNats : GetM (List Nat) := do
  return (← getArray getNat).toList

private def getTestsGl : GetM (List (Register × UInt64)) := do
  return (← getArray (do pure (← getNat, ← getScalarGl))).toList

private def getBinOp : GetM BinOp := do
  match ← getTag "binop" 4 with
  | 0 => pure .add
  | 1 => pure .sub
  | 2 => pure .mul
  | _ => pure .div

private def getInstructionGl : GetM (Instruction UInt64) := do
  match ← getTag "instruction" 15 with
  | 0 => return .literal (← getNat) (← getScalarGl)
  | 1 => return .copy (← getNats) (← getNats)
  | 2 => return .neg (← getNat) (← getNat)
  | 3 => return .binary (← getNat) (← getBinOp) (← getNat) (← getNat)
  | 4 => return .guard (← getTestsGl) (← getString)
  | 5 => return .branch (← getTestsGl) (← getNat)
  | 6 => return .jump (← getNat)
  | 7 => return .call (← getNat) (← getNats) (← getNats)
  | 8 => return .store (← getTy) (← getNats) (← getNat)
  | 9 => return .load (← getTy) (← getNat) (← getNats)
  | 10 =>
      let channel ← getString
      let ty ← getTy
      let keyTy ← getTy
      let key ← getNats
      let dest ← getNats
      return .hint ty keyTy key dest channel
  | 11 =>
      let l ← getNats
      let r ← getNats
      let msg ← getOption getString
      let rc ← getBool
      return .assertEq l r ⟨msg, rc⟩
  | 12 => return .ret (← getNats)
  | 13 => return .fail (← getString)
  | _ => return .ptrEq (← getNat) (← getNat) (← getNat)

private def getIOTypeAux : Nat → GetM IOType
  | 0 => fail "IOType nesting exceeds input"
  | fuel + 1 => do
      match ← getTag "ioType" 5 with
      | 0 => pure .field
      | 1 => return .tuple (← getArray (getIOTypeAux fuel)).toList
      | 2 => return .array (← getIOTypeAux fuel) (← getNat)
      | 3 =>
          let name ← getString
          let fields ← getArray (do pure (← getString, ← getIOTypeAux fuel))
          return .record name fields.toList
      | _ =>
          let name ← getString
          let ctors ← getArray (do
            let cname ← getString
            let flds ← getArray (getIOTypeAux fuel)
            pure (cname, flds.toList))
          return .enum name ctors.toList

private def getIOType : GetM IOType := do
  getIOTypeAux ((← remaining) + 1)

private def getHintGl : GetM (FlatHintEntry UInt64) := do
  let channel ← getString
  let ty ← getTy
  let keyTy ← getTy
  let key := (← getArray getScalarGl).toList
  let output := (← getArray getScalarGl).toList
  pure { type := ty, keyType := keyTy, key, output, channel }

private def getProgramGl : GetM (Bytecode UInt64 × List Interface) := do
  let bv ← getNat
  unless bv == bytecodeVersion do
    fail s!"unsupported bytecode version {bv} (expected {bytecodeVersion})"
  let mod ← getNat
  unless mod == glModulusNat do
    fail s!"unsupported field modulus {mod} (expected Goldilocks {glModulusNat})"
  let functions ← getArray do
    let name ← getString
    let params := (← getArray getTy).toList
    let result ← getTy
    let registers ← getNat
    let code ← getArray getInstructionGl
    pure { name, params, result, registers, code }
  let enums ← getArray do
    let name ← getString
    let ctors ← getArray do
      let cname ← getString
      let fields := (← getArray getTy).toList
      pure { name := cname, fields }
    pure { name, constructors := ctors.toList }
  let pool ← getArray (do return (← getArray getScalarGl).toList)
  let tables ← getArray do
    let name ← getString
    let ty ← getTy
    let indices ← getArray getNat
    let mut rows : List (List UInt64) := []
    for idx in indices do
      let some row := pool[idx]? | fail s!"row pool index {idx} out of range ({pool.size})"
      rows := row :: rows
    pure { name, type := ty, rows := rows.reverse }
  let maps ← getArray do
    let name ← getString
    let params := (← getArray getTy).toList
    let result ← getTy
    let input ← getNat
    let output ← getNat
    pure { name, params, result, input, output }
  let entryPairs ← getArray do
    let name ← getString
    let fnId ← getNat
    let inputs := (← getArray getIOType).toList
    let output ← getOption getIOType
    pure ((name, fnId), ({ name, inputs, output } : Interface))
  let entries := entryPairs.toList.map Prod.fst
  let interfaces := entryPairs.toList.map Prod.snd
  pure ({ functions := functions.toList, enums := enums.toList,
          tables := tables.toList, maps := maps.toList, entries }, interfaces)

/-- Decoded `.ixa` (`IXAIURP\0`) package artifact. -/
structure DecodedPackage where
  program : CheckedProgram
  interfaces : List Interface
  hasTrace : Bool
  deriving Repr

private def getPackageBody : GetM (Bytecode UInt64 × List Interface × Bool) := do
  let magic ← getRaw 8
  unless magic == Aiur.Artifact.packageMagic do
    fail "invalid .ixa magic header (expected IXAIURP\\0)"
  let ver ← getNat
  unless ver == Aiur.Artifact.formatVersion do
    fail s!"unsupported .ixa format version {ver} (expected {Aiur.Artifact.formatVersion})"
  let (bc, ifaces) ← getProgramGl
  let hasTrace ← match ← getTag "trace option" 2 with
    | 0 => pure false
    | _ =>
        -- Consume trailing trace bytes when present in standalone package
        let rem ← remaining
        let _ ← getRaw rem
        pure true
  pure (bc, ifaces, hasTrace)

/-- Fail-closed decoder for `.ixa` (`IXAIURP\0` format v2) packages over Goldilocks. -/
def decodePackage (bytes : ByteArray) : Except String DecodedPackage := do
  let (bc, ifaces, hasTrace) ← Aiur.Ixon.decode getPackageBody bytes
  let program ← validateBytecode bc
  pure { program, interfaces := ifaces, hasTrace }

/-- Decoded `.ixax` (`IXAIURX\0`) execution package with invocation arguments & hints. -/
structure DecodedExecution where
  program : CheckedProgram
  args : List UInt64
  invalidArgs : List UInt64
  hints : Array (FlatHintEntry UInt64)
  deriving Repr

/-- Fail-closed decoder for `IXAIURX\0` execution packages over Goldilocks. -/
def decodeExecution (bytes : ByteArray) : Except String DecodedExecution := do
  let getExec : GetM (Bytecode UInt64 × List UInt64 × List UInt64 × Array (FlatHintEntry UInt64)) := do
    let magic ← getRaw 8
    unless magic == Aiur.Artifact.executionMagic do
      fail "invalid execution magic header (expected IXAIURX\\0)"
    let ver ← getNat
    unless ver == Aiur.Artifact.formatVersion do
      fail s!"unsupported execution format version {ver}"
    -- Nested package without trace payload
    let pmagic ← getRaw 8
    unless pmagic == Aiur.Artifact.packageMagic do
      fail "invalid nested package magic"
    let pver ← getNat
    unless pver == Aiur.Artifact.formatVersion do
      fail s!"unsupported nested package format version {pver}"
    let (bc, _) ← getProgramGl
    let traceTag ← getTag "nested trace option" 2
    unless traceTag == 0 do
      fail "nested execution package trace payload unsupported in MVP decoder"
    let args := (← getArray getScalarGl).toList
    let invalidArgs := (← getArray getScalarGl).toList
    let hints ← getArray getHintGl
    pure (bc, args, invalidArgs, hints)
  let (bc, args, invalidArgs, hints) ← Aiur.Ixon.decode getExec bytes
  let program ← validateBytecode bc
  pure { program, args, invalidArgs, hints }

/-! ## Zero-Copy `PF_R` `.rodata` `IOBuffer` & Static Hint Arena Encoder -/

/-- Exact magic identifying the `PF_R` `.rodata` `IOBuffer` header (`"AIURIO01"`). -/
def ioArenaMagic : UInt64 := 0x31304F4952554941

/-- One read-only `IOBuffer` stream channel supplied to native `Aiur` execution. -/
structure IOChannelData where
  channelId : UInt64
  words : Array UInt64
  deriving Repr, BEq, Inhabited

/-- Static key→output hint record embedded in `PF_R` `.rodata`. -/
structure StaticHintRecord where
  channelHash : UInt64
  key : Array UInt64
  output : Array UInt64
  deriving Repr, BEq, Inhabited

/-- Complete read-only invocation & `IOBuffer` bundle placed in `PF_R` `.rodata`
(`rodataBase = 0x0800_0000`). -/
structure NativeIOBundle where
  /-- Flat entry argument words (empty = read from CLI args `<nThreads> <a0> <a1> <a2>`). -/
  entryArgs : Array UInt64 := #[]
  /-- Numbered `IOBuffer` read channels (`0..15`). -/
  channels : Array IOChannelData := #[]
  /-- Optional static key→output hint records. -/
  hints : Array StaticHintRecord := #[]
  deriving Repr, BEq, Inhabited

/-- Append a little-endian `UInt64` to `ByteArray`. -/
def pushU64LE (bs : ByteArray) (v : UInt64) : ByteArray :=
  let n := v.toNat
  bs |>.push (UInt8.ofNat (n % 256))
     |>.push (UInt8.ofNat ((n / 256) % 256))
     |>.push (UInt8.ofNat ((n / 65536) % 256))
     |>.push (UInt8.ofNat ((n / 16777216) % 256))
     |>.push (UInt8.ofNat ((n / 4294967296) % 256))
     |>.push (UInt8.ofNat ((n / 1099511627776) % 256))
     |>.push (UInt8.ofNat ((n / 281474976710656) % 256))
     |>.push (UInt8.ofNat ((n / 72057594037927936) % 256))

/-- Read a little-endian `UInt64` from `ByteArray` at byte offset `off`. -/
def readU64LE? (bs : ByteArray) (off : Nat) : Option UInt64 :=
  if h : off + 8 ≤ bs.data.size then
    let b (k : Nat) (hk : k < 8) : Nat := (bs.data[off + k]'(by omega)).toNat
    let v := b 0 (by decide) + b 1 (by decide) * 256 + b 2 (by decide) * 65536 +
             b 3 (by decide) * 16777216 + b 4 (by decide) * 4294967296 +
             b 5 (by decide) * 1099511627776 + b 6 (by decide) * 281474976710656 +
             b 7 (by decide) * 72057594037927936
    some (UInt64.ofNat v)
  else none

/-- Deterministic 64-bit channel name hash (FNV-1a 64-bit) matching `RuntimeLir`. -/
def hashChannelName (s : String) : UInt64 :=
  s.toUTF8.data.foldl (init := (0xCBF29CE484222325 : UInt64)) fun h b =>
    (h ^^^ b.toUInt64) * 0x00000100000001B3

/-- Serialize `NativeIOBundle` into an 8-byte aligned `PF_R` `.rodata` image mapped at
`rodataBase = 0x0800_0000`:
```text
[+0x00] magic        : u64 = ioArenaMagic
[+0x08] num_args     : u64
[+0x10] num_channels : u64
[+0x18] args_off     : u64 (byte offset from rodataBase)
[+0x20] chan_dir_off : u64 (array of num_channels entries: (chan_id, data_off, word_len) = 24 B each)
[+0x28] hints_off    : u64 (byte offset to hint count + hint records)
[+0x30] b2m16_iv_off : u64 (byte offset to 8×u64 RFC 7693 BLAKE2b-512 IV + 160-byte SIGMA table)
[+0x38] reserved     : u64 = 0
``` -/
def encodeRodataArena (io : NativeIOBundle) : ByteArray := Id.run do
  let hdrSize : Nat := 64
  let argsOff := hdrSize
  let argsBytes := io.entryArgs.size * 8
  let chanDirOff := argsOff + argsBytes
  let chanDirBytes := io.channels.size * 24
  let mut dataCursor := chanDirOff + chanDirBytes
  let mut chanMeta : Array (UInt64 × Nat × Nat) := Array.mkEmpty io.channels.size
  for ch in io.channels do
    chanMeta := chanMeta.push (ch.channelId, dataCursor, ch.words.size)
    dataCursor := dataCursor + ch.words.size * 8
  let hintsOff := dataCursor
  -- Hint section: [count: u64], then per hint: [chHash, keyLen, outLen, key..., out...]
  let mut hintsSize : Nat := 8
  for h in io.hints do
    hintsSize := hintsSize + (3 + h.key.size + h.output.size) * 8
  let b2m16IvOff := hintsOff + hintsSize
  -- Header (64 B)
  let mut out := ByteArray.emptyWithCapacity (b2m16IvOff + 64 + 160 + 64)
  out := pushU64LE out ioArenaMagic
  out := pushU64LE out (UInt64.ofNat io.entryArgs.size)
  out := pushU64LE out (UInt64.ofNat io.channels.size)
  out := pushU64LE out (UInt64.ofNat argsOff)
  out := pushU64LE out (UInt64.ofNat chanDirOff)
  out := pushU64LE out (UInt64.ofNat hintsOff)
  out := pushU64LE out (UInt64.ofNat b2m16IvOff)
  out := pushU64LE out 0
  -- Entry args
  for a in io.entryArgs do
    out := pushU64LE out a
  -- Channel directory (24 B per channel)
  for (cid, doff, wlen) in chanMeta do
    out := pushU64LE out cid
    out := pushU64LE out (UInt64.ofNat doff)
    out := pushU64LE out (UInt64.ofNat wlen)
  -- Channel word data
  for ch in io.channels do
    for w in ch.words do
      out := pushU64LE out w
  -- Hint section
  out := pushU64LE out (UInt64.ofNat io.hints.size)
  for h in io.hints do
    out := pushU64LE out h.channelHash
    out := pushU64LE out (UInt64.ofNat h.key.size)
    out := pushU64LE out (UInt64.ofNat h.output.size)
    for k in h.key do out := pushU64LE out k
    for v in h.output do out := pushU64LE out v
  -- RFC 7693 BLAKE2b-512 IV[0..7] (64 B)
  let ivs : Array UInt64 := #[
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179
  ]
  for iv in ivs do
    out := pushU64LE out iv
  -- RFC 7693 SIGMA table: 12 rounds × 16 bytes = 192 bytes (each byte = word index * 8 for fast load!)
  let sigmaRows : Array (Array UInt8) := #[
    #[0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15],
    #[14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3],
    #[11,  8, 12,  0,  5,  2, 15, 13, 10, 14,  3,  6,  7,  1,  9,  4],
    #[7,  9,  3,  1, 13, 12, 11, 14,  2,  6,  5, 10,  4,  0, 15,  8],
    #[9,  0,  5,  7,  2,  4, 10, 15, 14,  1, 11, 12,  6,  8,  3, 13],
    #[2, 12,  6, 10,  0, 11,  8,  3,  4, 13,  7,  5, 15, 14,  1,  9],
    #[12,  5,  1, 15, 14, 13,  4, 10,  0,  7,  6,  3,  9,  2,  8, 11],
    #[13, 11,  7, 14, 12,  1,  3,  9,  5,  0, 15,  4,  8,  6,  2, 10],
    #[6, 15, 14,  9, 11,  3,  0,  8, 12,  2, 13,  7,  1,  4, 10,  5],
    #[10,  2,  8,  4,  7,  6,  1,  5, 15, 11,  9, 14,  3, 12, 13,  0]
  ]
  for r in [:12] do
    let row := sigmaRows[r % 10]!
    for idx in row do
      out := out.push (idx * 8)
  -- Pad to 64-byte alignment
  while out.size % 64 != 0 do
    out := out.push 0
  return out

/-! ## Subprogram Closure Extraction & `.ixax` Hint Packing -/

/-- Extract the minimal transitive call closure rooted at `entryName` from a `CheckedProgram`,
densely remapping reachable function IDs to `0 .. k - 1` and map callables to `k + mapIdx`.
Enables compiling any individual kernel or shard inside a large `.ixa` package directly! -/
def extractSubprogram (prog : CheckedProgram) (entryName : String) : Except String CheckedProgram := do
  let rootFnId ←
    match prog.entries.find? (·.name == entryName) with
    | some e => pure e.fnId
    | none =>
        match prog.functions.find? (·.name == entryName) with
        | some f => pure f.id
        | none => throw s!"extractSubprogram: function or entry {entryName} not found"
  let numFns := prog.functions.size
  for i in [:numFns] do
    if hI : i < numFns then
      let fid := prog.functions[i].id
      unless fid == i do
        throw s!"extractSubprogram: function[{i}] has mismatched id {fid}"
  unless rootFnId < numFns do
    throw s!"extractSubprogram: root fnId {rootFnId} out of bounds"
  -- BFS over reachable functions starting at rootFnId
  let mut visited : Array Bool := Array.replicate numFns false
  let mut order : Array Nat := #[rootFnId]
  visited := visited.set! rootFnId true
  let mut qHead := 0
  for _ in [:numFns] do
    if qHead >= order.size then break
    let cur := order[qHead]!
    qHead := qHead + 1
    if hCur : cur < numFns then
      for ins in prog.functions[cur].code do
        match ins with
        | .call callee _ _ =>
            if callee < numFns && !visited[callee]! then
              visited := visited.set! callee true
              order := order.push callee
        | _ => pure ()
  let mut oldToNew : Std.HashMap Nat Nat := {}
  for i in [:order.size] do
    oldToNew := oldToNew.insert order[i]! i
  let newNumFns := order.size
  let remapInstr (ins : Instruction UInt64) : Instruction UInt64 :=
    match ins with
    | .call callee args dsts =>
        if callee < numFns then
          .call (oldToNew[callee]?.getD 0) args dsts
        else
          .call (newNumFns + (callee - numFns)) args dsts
    | other => other
  let mut newFns : Array CheckedFunction := Array.mkEmpty newNumFns
  for newId in [:newNumFns] do
    let oldId := order[newId]!
    if hOld : oldId < numFns then
      let f := prog.functions[oldId]
      newFns := newFns.push { f with id := newId, code := f.code.map remapInstr }
  let newMaps := prog.maps.mapIdx fun idx m => { m with callableId := newNumFns + idx }
  let some rootFn := newFns[0]? | throw "extractSubprogram: empty closure"
  pure {
    functions := newFns
    enums := prog.enums
    tables := prog.tables
    maps := newMaps
    entries := #[{ name := entryName, fnId := 0, inWords := rootFn.inWords, outWords := rootFn.outWords }]
  }

/-- Maximum word span allocated per IO channel by `NativeIOBundle.ofFlatHints*` (16M words = 128 MiB),
preventing untrusted `FlatHintEntry` offsets from triggering unbounded `Array.replicate` OOM. -/
def maxFlatHintChannelWords : Nat := 16 * 1024 * 1024

/-- Maximum aggregate words allocated across all IO channels by `NativeIOBundle.ofFlatHints*`
(64M words = 512 MiB). -/
def maxFlatHintTotalWords : Nat := 64 * 1024 * 1024

private def isIoReadHintChannel (ch : String) : Bool :=
  ch == "ixvm.io.read" || ch == "io.read" ||
  ch == "stark.io.read1" || ch == "stark.io.read8" || ch == "stark.io.read64"

private def isInlineHintChannel (ch : String) : Bool :=
  ch == "bytes_le" || ch == "u32.bytes" || ch == "u32.add" || ch == "u32.sub" ||
  ch == "u32.add3" || ch == "u32.lt" || ch == "u64.add2" || ch == "u64.add3" ||
  ch == "goldilocks.inverse" || ch == "goldilocks.ext5_inverse" ||
  ch == "ixcc.divmod" || ch == "ixcc.divmod64"

/-- Fail-closed checked variant of `NativeIOBundle.ofFlatHints`: rejects any untrusted IO hint
whose `(offset, output.length)` exceeds `maxChannelWords` or pushes total allocation across
channels past `maxTotalWords`, preventing `Array.replicate` OOM DoS. -/
def NativeIOBundle.ofFlatHintsChecked (entryArgs : Array UInt64)
    (hints : Array (FlatHintEntry UInt64))
    (maxChannelWords : Nat := maxFlatHintChannelWords)
    (maxTotalWords : Nat := maxFlatHintTotalWords) : Except String NativeIOBundle := do
  let mut chanMax : Std.HashMap UInt64 Nat := {}
  let mut chanOrder : Array UInt64 := #[]
  for h in hints do
    if isIoReadHintChannel h.channel && h.key.length == 2 then
      let chId := h.key[0]!
      let off := h.key[1]!.toNat
      let outLen := h.output.length
      if off > maxChannelWords || outLen > maxChannelWords - off then
        throw s!"NativeIOBundle.ofFlatHintsChecked: channel {chId} range [{off}..+{outLen}) exceeds cap {maxChannelWords}"
      let endPos := off + outLen
      if !chanMax.contains chId then
        chanOrder := chanOrder.push chId
      chanMax := chanMax.insert chId (max (chanMax[chId]?.getD 0) endPos)
  let mut totalWords : Nat := 0
  for chId in chanOrder do
    let sz := chanMax[chId]?.getD 0
    if sz > maxTotalWords || totalWords > maxTotalWords - sz then
      throw s!"NativeIOBundle.ofFlatHintsChecked: total IO channel allocation exceeds cap {maxTotalWords}"
    totalWords := totalWords + sz
  let mut chanIdxMap : Std.HashMap UInt64 Nat := {}
  let mut chanArrays : Array (Array UInt64) := Array.mkEmpty chanOrder.size
  for i in [:chanOrder.size] do
    let chId := chanOrder[i]!
    chanIdxMap := chanIdxMap.insert chId i
    chanArrays := chanArrays.push (Array.replicate (chanMax[chId]?.getD 0) 0)
  let mut staticHints : Array StaticHintRecord := #[]
  for h in hints do
    if isIoReadHintChannel h.channel && h.key.length == 2 then
      let chId := h.key[0]!
      let off := h.key[1]!.toNat
      if let some ci := chanIdxMap[chId]? then
        let mut arr := chanArrays[ci]!
        for (w, k) in h.output.zipIdx do
          if off + k < arr.size then
            arr := arr.set! (off + k) w
        chanArrays := chanArrays.set! ci arr
    else if !isInlineHintChannel h.channel then
      staticHints := staticHints.push {
        channelHash := hashChannelName h.channel
        key := h.key.toArray
        output := h.output.toArray
      }
  let channels := chanOrder.zipIdx.map fun (cid, idx) =>
    ({ channelId := cid, words := chanArrays[idx]! } : IOChannelData)
  pure { entryArgs, channels, hints := staticHints }

/-- Pack decoded `IXAIURX` `FlatHintEntry` records into a zero-copy `PF_R` `.rodata` `NativeIOBundle`:
- Indexed IO reads (`ixvm.io.read`, `stark.io.read1/8/64`, `io.read` with 2-word `(channel, offset)` keys)
  are assembled into dense `IOChannelData` arrays for `O(1)` random-access reads (`aiur_io_read_at`).
  Untrusted records exceeding `maxFlatHintChannelWords` / `maxFlatHintTotalWords` are dropped rather
  than triggering unbounded `Array.replicate` allocation (use `ofFlatHintsChecked` to fail closed).
- Inline arithmetic hints (`bytes_le`, `u32.*`, `u64.*`, `goldilocks.*`, `ixcc.divmod*`) are omitted
  from `.rodata` since `LowerExec` evaluates them natively in hardware.
- Metadata/lookup hints (`ixvm.io.info`, `ixvm.io.tag`, `ixvm.io.claim`, `stark.io.*`, etc.) are
  packed into `StaticHintRecord`s indexed by `hashChannelName`. -/
def NativeIOBundle.ofFlatHints (entryArgs : Array UInt64)
    (hints : Array (FlatHintEntry UInt64)) : NativeIOBundle := Id.run do
  -- Pass 1: find max required length per IO channel (strictly bounded by `maxFlatHintChannelWords`)
  let mut chanMax : Std.HashMap UInt64 Nat := {}
  let mut chanOrder : Array UInt64 := #[]
  for h in hints do
    if isIoReadHintChannel h.channel && h.key.length == 2 then
      let chId := h.key[0]!
      let off := h.key[1]!.toNat
      let outLen := h.output.length
      if off ≤ maxFlatHintChannelWords && outLen ≤ maxFlatHintChannelWords - off then
        let endPos := off + outLen
        if !chanMax.contains chId then
          chanOrder := chanOrder.push chId
        chanMax := chanMax.insert chId (max (chanMax[chId]?.getD 0) endPos)
  -- Allocate dense channel arrays within aggregate `maxFlatHintTotalWords` cap
  let mut chanIdxMap : Std.HashMap UInt64 Nat := {}
  let mut chanArrays : Array (Array UInt64) := Array.mkEmpty chanOrder.size
  let mut keptOrder : Array UInt64 := Array.mkEmpty chanOrder.size
  let mut totalWords : Nat := 0
  for i in [:chanOrder.size] do
    let chId := chanOrder[i]!
    let sz := chanMax[chId]?.getD 0
    if sz ≤ maxFlatHintTotalWords && totalWords ≤ maxFlatHintTotalWords - sz then
      chanIdxMap := chanIdxMap.insert chId keptOrder.size
      keptOrder := keptOrder.push chId
      chanArrays := chanArrays.push (Array.replicate sz 0)
      totalWords := totalWords + sz
  -- Pass 2: populate channel arrays and collect metadata StaticHintRecords
  let mut staticHints : Array StaticHintRecord := #[]
  for h in hints do
    if isIoReadHintChannel h.channel && h.key.length == 2 then
      let chId := h.key[0]!
      let off := h.key[1]!.toNat
      if let some ci := chanIdxMap[chId]? then
        let mut arr := chanArrays[ci]!
        for (w, k) in h.output.zipIdx do
          if off + k < arr.size then
            arr := arr.set! (off + k) w
        chanArrays := chanArrays.set! ci arr
    else if !isInlineHintChannel h.channel then
      staticHints := staticHints.push {
        channelHash := hashChannelName h.channel
        key := h.key.toArray
        output := h.output.toArray
      }
  let channels := keptOrder.zipIdx.map fun (cid, idx) =>
    ({ channelId := cid, words := chanArrays[idx]! } : IOChannelData)
  return { entryArgs, channels, hints := staticHints }

end IxCCAiurNative
