import Aiur.Eval
import IxCC.Crypto.B2M16
import IxMP.Field.Goldilocks
import IxCCAiurNative.ElfEmit

/-!
# `IxCCAiurNative.DifferentialParity`: Reference Oracle, `AIURNAT1` Decoder, & Tamper-Rejection Gate

Provides:
1. **`decodeNativeStdout`**: parses the `AIURNAT1` binary envelope emitted by our zero-libc
   x86-64 `ProverShell` executables (`outWords`, `instrCount`, `totalQueries`, `memoHits`,
   `memoEvictions`, `romStores`, `b2m16Calls`, `ioOutWords`, and per-function `(distinctRows, multSum)`).
2. **`evalReference`**: total fuel-bounded pure-Lean reference bytecode evaluator over
   `IxMP.Field.Goldilocks` + `IxCC.Crypto.B2M16.compress` with `NoMemo` TCO, exact memo
   query counts & multiplicities, width-bucketed interned ROM, `IOBuffer` reads/writes,
   13 `UInt8` `DirectMapOp`s, inline hints, and fail-closed `AssertEq`/`Guard`/`Fail`.
3. **`checkParity` & `verifyTrailerAndTamperRejection`**: verifies 100% bit-exact differential
   parity (outputs + memo counts + `IOBuffer` writes + fail-closed traps) and verifies that
   1-byte bit flips in `.text`, the `0xCC` RX page-tail sled, or the `E9 09` trailer are
   all strictly rejected!
-/

set_option autoImplicit false

namespace IxCCAiurNative

open IxMP.Field
open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.X86.Exe

/-! ## Binary `AIURNAT1` Output Envelope Decoder -/

/-- Decoded execution result from a live native x86-64 `IxCCAiurNative` executable. -/
structure NativeExecOutput where
  status : Nat
  outWords : Array UInt64
  instrCount : Nat
  totalQueries : Nat
  memoHits : Nat
  memoEvictions : Nat
  romStores : Nat
  b2m16Calls : Nat
  ioOutWords : Array UInt64
  /-- Per-function `(distinctRows, sumOfMultiplicities)` in active memo tables. -/
  fnStats : Array (Nat × Nat)
  deriving Repr, BEq

/-- Parse raw `stdout` bytes from a native `ProverShell` `IxCCAiurNative` binary. -/
def decodeNativeStdout (bs : ByteArray) : Except String NativeExecOutput := do
  let readAt (off : Nat) : Except String UInt64 :=
    match readU64LE? bs off with
    | some v => pure v
    | none => throw s!"AIURNAT1: truncated output at byte {off} (size = {bs.size})"
  let magic ← readAt 0x00
  unless magic == nativeOutMagic do
    throw s!"AIURNAT1: bad magic 0x{String.ofList (Nat.toDigits 16 magic.toNat)}"
  let status := (← readAt 0x08).toNat
  let outW := (← readAt 0x10).toNat
  let instrCount := (← readAt 0x18).toNat
  let totalQueries := (← readAt 0x20).toNat
  let memoHits := (← readAt 0x28).toNat
  let memoEvictions := (← readAt 0x30).toNat
  let romStores := (← readAt 0x38).toNat
  let b2m16Calls := (← readAt 0x40).toNat
  let ioCnt := (← readAt 0x48).toNat
  let numFns := (← readAt 0x50).toNat
  let expectedSize := 0x58 + outW * 8 + ioCnt * 8 + numFns * 16
  unless bs.size == expectedSize do
    throw s!"AIURNAT1: size mismatch ({bs.size} != expected {expectedSize})"
  let mut cursor : Nat := 0x58
  let mut outWords : Array UInt64 := Array.mkEmpty outW
  for _ in [:outW] do
    outWords := outWords.push (← readAt cursor)
    cursor := cursor + 8
  let mut ioOutWords : Array UInt64 := Array.mkEmpty ioCnt
  for _ in [:ioCnt] do
    ioOutWords := ioOutWords.push (← readAt cursor)
    cursor := cursor + 8
  let mut fnStats : Array (Nat × Nat) := Array.mkEmpty numFns
  for _ in [:numFns] do
    let dRows := (← readAt cursor).toNat
    let mSum := (← readAt (cursor + 8)).toNat
    fnStats := fnStats.push (dRows, mSum)
    cursor := cursor + 16
  pure {
    status, outWords, instrCount, totalQueries, memoHits, memoEvictions,
    romStores, b2m16Calls, ioOutWords, fnStats
  }

/-! ## Pure-Lean Reference `Aiur` Bytecode Evaluator (`evalReference`) -/

private structure RefFrame where
  fnId : Nat
  blockId : Nat
  opIdx : Nat
  regs : Array UInt64
  initArgs : Array UInt64
  destRegs : List Nat
  deriving Inhabited

private structure RefMemoTable where
  map : Std.HashMap (List UInt64) (Array UInt64 × Nat) := {}
  hits : Nat := 0
  deriving Inhabited

private structure RefRomBucket where
  rows : Array (Array UInt64) := #[]
  index : Std.HashMap (List UInt64) Nat := {}
  deriving Inhabited

private structure RefState where
  frames : List RefFrame
  memos : Array RefMemoTable
  roms : Array RefRomBucket
  ioCursors : Array Nat
  ioOut : Array UInt64 := #[]
  instrCount : Nat := 0
  totalQueries : Nat := 0
  memoHits : Nat := 0
  romStores : Nat := 0
  b2m16Calls : Nat := 0

/-- Pure-Lean reference evaluation of `DirectMapKind` over Goldilocks `UInt64`. -/
private def evalDirectMapRef (kind : DirectMapKind) (args : List UInt64) : Except String (List UInt64) :=
  let checkPair (a b : UInt64) : Except String (Nat × Nat) :=
    if (a ||| b).toNat ≤ 255 then .ok (a.toNat, b.toNat)
    else .error "map input out of byte range"
  match kind, args with
  | .fromField, [x] => if x.toNat < 256 then .ok [x] else .error "from_field out of range"
  | .rangePair, [a, b] => do let _ ← checkPair a b; .ok []
  | .rawXor, [a, b] => do let (va, vb) ← checkPair a b; .ok [UInt64.ofNat (Nat.xor va vb)]
  | .rawAnd, [a, b] => do let (va, vb) ← checkPair a b; .ok [UInt64.ofNat (va &&& vb)]
  | .rawOr, [a, b] => do let (va, vb) ← checkPair a b; .ok [UInt64.ofNat (va ||| vb)]
  | .rawLt, [a, b] => do let (va, vb) ← checkPair a b; .ok [if va < vb then 1 else 0]
  | .rawAdd, [a, b] => do
      let (va, vb) ← checkPair a b
      let s := va + vb
      .ok [UInt64.ofNat (s % 256), UInt64.ofNat (s / 256)]
  | .rawSub, [a, b] => do
      let (va, vb) ← checkPair a b
      .ok [UInt64.ofNat ((va + 256 - vb) % 256), if va < vb then 1 else 0]
  | .rawMul, [a, b] => do
      let (va, vb) ← checkPair a b
      let p := va * vb
      .ok [UInt64.ofNat (p % 256), UInt64.ofNat (p / 256)]
  | .rawXorSplit4, [a, b] => do
      let (va, vb) ← checkPair a b
      let x := Nat.xor va vb
      .ok [UInt64.ofNat (x / 16), UInt64.ofNat ((x % 16) * 16)]
  | .rawXorSplit7, [a, b] => do
      let (va, vb) ← checkPair a b
      let x := Nat.xor va vb
      .ok [UInt64.ofNat (x / 128), UInt64.ofNat ((x % 128) * 2)]
  | .rawSumByte, [x] =>
      if x.toNat < 768 then .ok [UInt64.ofNat (x.toNat % 256)] else .error "sum_byte out of range"
  | .rawBitDecomp, [x] =>
      if x.toNat < 256 then
        .ok ((List.range 8).map fun i => UInt64.ofNat ((x.toNat >>> i) % 2))
      else .error "bit_decomp out of range"
  | _, _ => .error "directMap arity mismatch"

/-- Pure-Lean reference evaluation of `b2m16.compress` (50 Goldilocks 32-bit limbs → 16 limbs)
calling `IxCC.Crypto.B2M16.compress` directly! -/
def evalB2M16LimbsRef (key : Array UInt64) : Except String (Array UInt64) := do
  unless key.size == 50 do throw "b2m16.compress requires 50 limb words"
  let pack (off : Nat) : UInt64 :=
    (key[off]! &&& (0xFFFFFFFF : UInt64)) ||| ((key[off + 1]! &&& (0xFFFFFFFF : UInt64)) <<< 32)
  let h : Digest64 := {
    w0 := pack 0, w1 := pack 2, w2 := pack 4, w3 := pack 6,
    w4 := pack 8, w5 := pack 10, w6 := pack 12, w7 := pack 14
  }
  let m : IxCC.Crypto.B2M16.Block := {
    m0 := pack 16, m1 := pack 18, m2 := pack 20, m3 := pack 22,
    m4 := pack 24, m5 := pack 26, m6 := pack 28, m7 := pack 30,
    m8 := pack 32, m9 := pack 34, m10 := pack 36, m11 := pack 38,
    m12 := pack 40, m13 := pack 42, m14 := pack 44, m15 := pack 46
  }
  let tLo := key[48]!
  let isFin := key[49]! != 0
  let out := IxCC.Crypto.B2M16.compress h m tLo 0 isFin
  let words : Array UInt64 := #[out.w0, out.w1, out.w2, out.w3, out.w4, out.w5, out.w6, out.w7]
  let mut limbs : Array UInt64 := Array.mkEmpty 16
  for w in words do
    limbs := limbs.push (w &&& (0xFFFFFFFF : UInt64))
    limbs := limbs.push (w >>> 32)
  pure limbs

private def packU64BytesRef (bs : List UInt64) : Except String UInt64 := do
  let mut acc : UInt64 := 0
  let mut shift : Nat := 0
  for b in bs do
    if b.toNat > 255 then throw "byte out of range"
    acc := acc ||| (b <<< UInt64.ofNat shift)
    shift := shift + 8
  pure acc

private def unpackBytesRef (w : UInt64) (n : Nat) : List UInt64 :=
  (List.range n).map fun i => (w >>> UInt64.ofNat (8 * i)) &&& 255

private def fp5MulRef (a b : Array UInt64) : Array UInt64 := Id.run do
  let gMul (x y : UInt64) : UInt64 := (Goldilocks.mul ⟨x⟩ ⟨y⟩).val
  let gAdd (x y : UInt64) : UInt64 := (Goldilocks.add ⟨x⟩ ⟨y⟩).val
  let mut c : Array UInt64 := Array.replicate 9 0
  for i in [:5] do
    for j in [:5] do
      let p := gMul a[i]! b[j]!
      c := c.set! (i + j) (gAdd c[i + j]! p)
  #[gAdd c[0]! (gMul c[5]! 3),
    gAdd c[1]! (gMul c[6]! 3),
    gAdd c[2]! (gMul c[7]! 3),
    gAdd c[3]! (gMul c[8]! 3),
    c[4]!]

/-- Pure-Lean reference `Fp5 = Fp[X] / (X^5 - 3)` Frobenius inversion (`0 ↦ 0`). -/
def fp5InvRef (a : Array UInt64) : Array UInt64 :=
  let gMul (x y : UInt64) : UInt64 := (Goldilocks.mul ⟨x⟩ ⟨y⟩).val
  let gAdd (x y : UInt64) : UInt64 := (Goldilocks.add ⟨x⟩ ⟨y⟩).val
  let f1 := #[a[0]!, gMul a[1]! fp5Zeta1, gMul a[2]! fp5Zeta2, gMul a[3]! fp5Zeta3, gMul a[4]! fp5Zeta4]
  let f2 := #[a[0]!, gMul a[1]! fp5Zeta2, gMul a[2]! fp5Zeta4, gMul a[3]! fp5Zeta1, gMul a[4]! fp5Zeta3]
  let t1 := fp5MulRef f1 f2
  let t2 := #[t1[0]!, gMul t1[1]! fp5Zeta2, gMul t1[2]! fp5Zeta4, gMul t1[3]! fp5Zeta1, gMul t1[4]! fp5Zeta3]
  let adj := fp5MulRef t1 t2
  let n0 := gMul a[0]! adj[0]!
  let s := gAdd (gAdd (gMul a[1]! adj[4]!) (gMul a[2]! adj[3]!)) (gAdd (gMul a[3]! adj[2]!) (gMul a[4]! adj[1]!))
  let norm := gAdd n0 (gMul s 3)
  if norm == 0 then #[0, 0, 0, 0, 0]
  else
    let invN := (Goldilocks.inv ⟨norm⟩).val
    adj.map fun x => gMul x invN

/-- Result of pure-Lean reference evaluation (`evalReference`). -/
structure RefExecOutput where
  outWords : Array UInt64
  instrCount : Nat
  totalQueries : Nat
  memoHits : Nat
  romStores : Nat
  b2m16Calls : Nat
  ioOutWords : Array UInt64
  fnStats : Array (Nat × Nat)
  deriving Repr, BEq

/-- Total fuel-bounded pure-Lean reference evaluator for `ExecProgram` over Goldilocks `Fp`.
Matches `LowerExec` + `RuntimeLir` semantics (including `NoMemo` TCO, `Memo` multiplicities,
width-bucketed interned ROM, `IOBuffer` streams, `B2M16`, and fail-closed traps). -/
def evalReference (execProg : ExecProgram) (entryName : String) (args : Array UInt64)
    (io : NativeIOBundle := {}) (fuel : Nat := 5000000) : Except String RefExecOutput := do
  let entryFnId ← resolveEntryFnId execProg entryName
  let entryFn := execProg.functions[entryFnId]!
  unless args.size == entryFn.inWords do
    throw s!"entry {entryName}: expected {entryFn.inWords} args, got {args.size}"
  let mut initRegs := Array.replicate entryFn.registers (0 : UInt64)
  for i in [:entryFn.inWords] do
    initRegs := initRegs.set! i (Goldilocks.canonicalize ⟨args[i]!⟩).val
  let initArgs := (List.range entryFn.inWords).toArray.map (initRegs[·]!)
  let st0 : RefState := {
    frames := [{ fnId := entryFnId, blockId := 0, opIdx := 0, regs := initRegs, initArgs, destRegs := [] }]
    memos := Array.replicate execProg.functions.size {}
    roms := Array.replicate (max 1 execProg.romWidths.size) {}
    ioCursors := Array.replicate io.channels.size 0
  }
  let rec loop : Nat → RefState → Except String RefExecOutput
    | 0, _ => .error "reference evaluator out of fuel"
    | rem + 1, st =>
      match st.frames with
      | [] => .error "empty frame stack"
      | fr :: rest =>
          let fn := execProg.functions[fr.fnId]!
          -- Special B2M16 intercept function
          if fn.policy == .intercept .b2m16Compress then
            match evalB2M16LimbsRef fr.initArgs with
            | .error e => .error e
            | .ok outArr =>
                let st' := { st with b2m16Calls := st.b2m16Calls + 1 }
                match rest with
                | [] =>
                    let fnStats := st'.memos.map fun mt =>
                      (mt.map.size, mt.map.fold (init := 0) fun acc _ (_, m) => acc + m)
                    .ok { outWords := outArr, instrCount := st'.instrCount, totalQueries := st'.totalQueries,
                          memoHits := st'.memoHits, romStores := st'.romStores, b2m16Calls := st'.b2m16Calls,
                          ioOutWords := st'.ioOut, fnStats }
                | parent :: above =>
                    let pRegs := (fr.destRegs.zip outArr.toList).foldl (init := parent.regs) fun rs (d, v) =>
                      if d < rs.size then rs.set! d v else rs
                    loop rem { st' with frames := { parent with regs := pRegs } :: above }
          else
          -- On entry to block 0 op 0 of a memoized function, check memo table!
          let memoHit? :=
            if fr.blockId == 0 && fr.opIdx == 0 && fn.policy.isMemo then
              let mt := st.memos[fr.fnId]!
              mt.map[fr.initArgs.toList]?
            else none
          match memoHit? with
          | some (cachedOut, oldMult) =>
              let mt := st.memos[fr.fnId]!
              let mt' := { map := mt.map.insert fr.initArgs.toList (cachedOut, oldMult + 1), hits := mt.hits + 1 }
              let st' := { st with memos := st.memos.set! fr.fnId mt', memoHits := st.memoHits + 1 }
              match rest with
              | [] =>
                  let fnStats := st'.memos.map fun m =>
                    (m.map.size, m.map.fold (init := 0) fun acc _ (_, mult) => acc + mult)
                  .ok { outWords := cachedOut, instrCount := st'.instrCount, totalQueries := st'.totalQueries,
                        memoHits := st'.memoHits, romStores := st'.romStores, b2m16Calls := st'.b2m16Calls,
                        ioOutWords := st'.ioOut, fnStats }
              | parent :: above =>
                  let pRegs := (fr.destRegs.zip cachedOut.toList).foldl (init := parent.regs) fun rs (d, v) =>
                    if d < rs.size then rs.set! d v else rs
                  loop rem { st' with frames := { parent with regs := pRegs } :: above }
          | none =>
              let blk := fn.blocks[fr.blockId]!
              let st := if fr.opIdx == 0 then { st with instrCount := st.instrCount + blk.instrCount } else st
              if hOp : fr.opIdx < blk.ops.size then
                let op := blk.ops[fr.opIdx]
                let getR (r : Nat) : UInt64 := fr.regs[r]?.getD 0
                let adv (regs' : Array UInt64) (st' : RefState := st) : Except String RefExecOutput :=
                  loop rem { st' with frames := { fr with opIdx := fr.opIdx + 1, regs := regs' } :: rest }
                match op with
                | .literal d v => adv (fr.regs.set! d v)
                | .copy ds ss =>
                    let vals := ss.map getR
                    let regs' := (ds.zip vals).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v
                    adv regs'
                | .neg d s => adv (fr.regs.set! d (Goldilocks.neg ⟨getR s⟩).val)
                | .binary d bop l r =>
                    let vl := Goldilocks.mk (getR l)
                    let vr := Goldilocks.mk (getR r)
                    match bop with
                    | .add => adv (fr.regs.set! d (Goldilocks.add vl vr).val)
                    | .sub => adv (fr.regs.set! d (Goldilocks.sub vl vr).val)
                    | .mul => adv (fr.regs.set! d (Goldilocks.mul vl vr).val)
                    | .div =>
                        if vr.val == 0 then .error "division by zero"
                        else adv (fr.regs.set! d (Goldilocks.mul vl (Goldilocks.inv vr)).val)
                | .ptrEq d l r =>
                    adv (fr.regs.set! d (if getR l == getR r then 1 else 0))
                | .guard _ ts msg =>
                    if ts.all fun (r, v) => getR r == v then adv fr.regs
                    else .error s!"guard failed: {msg}"
                | .assertEq _ ls rs rc =>
                    if !rc || (ls.zip rs).all fun (l, r) => getR l == getR r then adv fr.regs
                    else .error "assertEq failed"
                | .directMap _ kind args dsts =>
                    match evalDirectMapRef kind (args.map getR) with
                    | .error e => .error e
                    | .ok outs =>
                        let regs' := (dsts.zip outs).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v
                        adv regs'
                | .tableMap _ mapIdx args dsts =>
                    match execProg.checked.maps[mapIdx]? with
                    | none => .error s!"tableMap index {mapIdx} out of bounds"
                    | some m =>
                        match execProg.checked.tables[m.inputTable]?, execProg.checked.tables[m.outputTable]? with
                        | some inT, some outT =>
                            let key := (args.map getR).toArray
                            match inT.rows.findIdx? (· == key) with
                            | none => .error s!"tableMap {m.name}: key not found"
                            | some idx =>
                                let outs := outT.rows[idx]!.toList
                                let regs' := (dsts.zip outs).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v
                                adv regs'
                        | _, _ => .error s!"tableMap {m.name}: table index out of bounds"
                | .store _ bucketIdx _ vals dst =>
                    let wArr := (vals.map getR).toArray
                    let bkt := st.roms[bucketIdx]!
                    match bkt.index[wArr.toList]? with
                    | some ptr => adv (fr.regs.set! dst (UInt64.ofNat ptr))
                    | none =>
                        let ptr := bkt.rows.size
                        let bkt' := { rows := bkt.rows.push wArr, index := bkt.index.insert wArr.toList ptr }
                        adv (fr.regs.set! dst (UInt64.ofNat ptr))
                          { st with roms := st.roms.set! bucketIdx bkt', romStores := st.romStores + 1 }
                | .load _ bucketIdx _ ptrReg dsts =>
                    let ptr := (getR ptrReg).toNat
                    let bkt := st.roms[bucketIdx]!
                    if hP : ptr < bkt.rows.size then
                      let vals := bkt.rows[ptr].toList
                      let regs' := (dsts.zip vals).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v
                      adv regs'
                    else .error s!"rom load OOB: {ptr} >= {bkt.rows.size}"
                | .hint _ kind key dsts =>
                    let kVals := key.map getR
                    match kind with
                    | .u64Add2 =>
                        match packU64BytesRef (kVals.take 8), packU64BytesRef ((kVals.drop 8).take 8) with
                        | .ok a, .ok b =>
                            let outs := unpackBytesRef (a + b) 8
                            adv ((dsts.zip outs).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v)
                        | .error e, _ | _, .error e => .error e
                    | .u64Add3 =>
                        match packU64BytesRef (kVals.take 8), packU64BytesRef ((kVals.drop 8).take 8),
                              packU64BytesRef ((kVals.drop 16).take 8) with
                        | .ok a, .ok b, .ok c =>
                            let outs := unpackBytesRef (a + b + c) 8
                            adv ((dsts.zip outs).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v)
                        | .error e, _, _ | _, .error e, _ | _, _, .error e => .error e
                    | .u32Bytes =>
                        match kVals with
                        | [x] =>
                            adv ((dsts.zip (unpackBytesRef x 4)).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v)
                        | _ => .error "u32.bytes arity"
                    | .u32Add =>
                        match kVals with
                        | [a, b] =>
                            if (a ||| b).toNat ≤ 0xFFFFFFFF then
                              let s := a + b
                              adv ((dsts.zip [s &&& 0xFFFFFFFF, s >>> 32]).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v)
                            else .error "u32.add out of range"
                        | _ => .error "u32.add arity"
                    | .u32AddBytes =>
                        match packU64BytesRef (kVals.take 4), packU64BytesRef ((kVals.drop 4).take 4) with
                        | .ok a, .ok b =>
                            adv ((dsts.zip (unpackBytesRef (a + b) 4)).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v)
                        | .error e, _ | _, .error e => .error e
                    | .u32Sub =>
                        match kVals with
                        | [a, b] =>
                            if (a ||| b).toNat ≤ 0xFFFFFFFF then
                              let d := a - b
                              adv ((dsts.zip [d &&& 0xFFFFFFFF, if a < b then 1 else 0]).foldl (init := fr.regs) fun rs (r, v) => rs.set! r v)
                            else .error "u32.sub out of range"
                        | _ => .error "u32.sub arity"
                    | .u32Sub4 =>
                        match kVals with
                        | [a, b] =>
                            adv ((dsts.zip (unpackBytesRef (a - b) 4)).foldl (init := fr.regs) fun rs (r, v) => rs.set! r v)
                        | _ => .error "u32.sub4 arity"
                    | .u32Add3 =>
                        match kVals with
                        | [a, b, c] =>
                            if (a ||| b ||| c).toNat ≤ 0xFFFFFFFF then
                              let s := a + b + c
                              adv ((dsts.zip [s &&& 0xFFFFFFFF, s >>> 32]).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v)
                            else .error "u32.add3 out of range"
                        | _ => .error "u32.add3 arity"
                    | .u32Add3Bytes =>
                        match packU64BytesRef (kVals.take 4), packU64BytesRef ((kVals.drop 4).take 4),
                              packU64BytesRef ((kVals.drop 8).take 4) with
                        | .ok a, .ok b, .ok c =>
                            adv ((dsts.zip (unpackBytesRef (a + b + c) 4)).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v)
                        | .error e, _, _ | _, .error e, _ | _, _, .error e => .error e
                    | .u32Lt =>
                        match kVals with
                        | [a, b] =>
                            if (a ||| b).toNat ≤ 0xFFFFFFFF then
                              adv ((dsts.zip [if a < b then 1 else 0]).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v)
                            else .error "u32.lt out of range"
                        | _ => .error "u32.lt arity"
                    | .u32LtBytes =>
                        match kVals with
                        | [a, b] =>
                            let outs := unpackBytesRef a 4 ++ unpackBytesRef (a - b) 4 ++ unpackBytesRef b 4
                            adv ((dsts.zip outs).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v)
                        | _ => .error "u32.ltBytes arity"
                    | .glInv =>
                        match kVals with
                        | [x] =>
                            let inv := if x == 0 then 0 else (Goldilocks.inv ⟨x⟩).val
                            adv ((dsts.zip [inv]).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v)
                        | _ => .error "goldilocks.inverse arity"
                    | .glExt5Inv =>
                        if kVals.length == 5 && dsts.length == 5 then
                          let outs := (fp5InvRef kVals.toArray).toList
                          adv ((dsts.zip outs).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v)
                        else .error "goldilocks.ext5_inverse arity"
                    | .ioReadAt cnt =>
                        if cnt > CtxOff.retBufWords then
                          .error s!"io.read_at: count {cnt} exceeds retBuf capacity {CtxOff.retBufWords}"
                        else
                        match kVals with
                        | [cid, offU] =>
                            match io.channels.find? (·.channelId == cid) with
                            | none => .error s!"io.read_at: missing channel {cid}"
                            | some ch =>
                                let off := offU.toNat
                                if off ≤ ch.words.size && cnt ≤ ch.words.size - off then
                                  let slice := (List.range cnt).map fun k => ch.words[off + k]!
                                  adv ((dsts.zip slice).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v)
                                else .error s!"io.read_at: OOB channel={cid} off={off} cnt={cnt} len={ch.words.size}"
                        | _ => .error "io.read_at arity"
                    | .bytesLe =>
                        match kVals with
                        | [x] => adv ((dsts.zip (unpackBytesRef x dsts.length)).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v)
                        | _ => .error "bytes_le arity"
                    | .ixccDivmod =>
                        match kVals with
                        | [a, b] =>
                            if b == 0 then .error "divmod by zero"
                            else adv ((dsts.zip [a / b, a % b]).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v)
                        | _ => .error "ixcc.divmod arity"
                    | .ixccDivmod64 =>
                        match kVals with
                        | [hi, lo, d] =>
                            if d == 0 || d ≤ hi then .error "divmod64 overflow/zero"
                            else
                              let n := hi.toNat * 2 ^ 64 + lo.toNat
                              adv ((dsts.zip [UInt64.ofNat (n / d.toNat), UInt64.ofNat (n % d.toNat)]).foldl (init := fr.regs) fun rs (r, v) => rs.set! r v)
                        | _ => .error "ixcc.divmod64 arity"
                    | .ioRead cid cnt =>
                        if cnt > CtxOff.retBufWords then
                          .error s!"io.read: count {cnt} exceeds retBuf capacity {CtxOff.retBufWords}"
                        else
                        match io.channels.findIdx? (·.channelId == cid) with
                        | none => .error s!"io.read: missing channel {cid}"
                        | some idx =>
                            let ch := io.channels[idx]!
                            let cur := st.ioCursors[idx]!
                            if cur ≤ ch.words.size && cnt ≤ ch.words.size - cur then
                              let slice := (List.range cnt).map fun k => ch.words[cur + k]!
                              let regs' := (dsts.zip slice).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v
                              adv regs' { st with ioCursors := st.ioCursors.set! idx (cur + cnt) }
                            else .error s!"io.read: EOF on channel {cid}"
                    | .ioWrite cnt =>
                        if cnt > CtxOff.argBufWords || kVals.length > CtxOff.argBufWords then
                          .error s!"io.write: count {cnt} / len {kVals.length} exceeds argBuf capacity {CtxOff.argBufWords}"
                        else
                        let ioOut' := kVals.foldl Array.push st.ioOut
                        let regs' := dsts.foldl (init := fr.regs) fun rs d => rs.set! d 0
                        adv regs' { st with ioOut := ioOut' }
                    | .b2m16Compress =>
                        match evalB2M16LimbsRef kVals.toArray with
                        | .error e => .error e
                        | .ok limbs =>
                            let regs' := (dsts.zip limbs.toList).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v
                            adv regs' { st with b2m16Calls := st.b2m16Calls + 1 }
                    | .genericTable chHash =>
                        match io.hints.find? (fun h => h.channelHash == chHash && h.key == kVals.toArray && h.output.size == dsts.length) with
                        | none => .error "generic hint lookup failed"
                        | some h =>
                            let regs' := (dsts.zip h.output.toList).foldl (init := fr.regs) fun rs (d, v) => rs.set! d v
                            adv regs'
                | .callFn _ callee callArgs dsts =>
                    let calleeFn := execProg.functions[callee]!
                    let cVals := callArgs.map getR
                    let cRegs := cVals.zipIdx.foldl (init := Array.replicate calleeFn.registers (0 : UInt64))
                      fun rs (v, idx) => rs.set! idx v
                    let child : RefFrame := {
                      fnId := callee, blockId := 0, opIdx := 0,
                      regs := cRegs, initArgs := cVals.toArray, destRegs := dsts
                    }
                    let caller' := { fr with opIdx := fr.opIdx + 1 }
                    loop rem { st with frames := child :: caller' :: rest }
              else
                let getR (r : Nat) : UInt64 := fr.regs[r]?.getD 0
                match blk.term with
                | .jump tgt =>
                    loop rem { st with frames := { fr with blockId := tgt, opIdx := 0 } :: rest }
                | .branch ts tb fb =>
                    let tgt := if ts.all (fun (r, v) => getR r == v) then tb else fb
                    loop rem { st with frames := { fr with blockId := tgt, opIdx := 0 } :: rest }
                | .tailCall callee callArgs retSteps =>
                    let calleeFn := execProg.functions[callee]!
                    let cVals := callArgs.map getR
                    let cRegs := cVals.zipIdx.foldl (init := Array.replicate calleeFn.registers (0 : UInt64))
                      fun rs (v, idx) => rs.set! idx v
                    let reused : RefFrame := {
                      fnId := callee, blockId := 0, opIdx := 0,
                      regs := cRegs, initArgs := cVals.toArray, destRegs := fr.destRegs
                    }
                    loop rem { st with frames := reused :: rest, instrCount := st.instrCount + retSteps }
                | .ret vals =>
                    let outArr := (vals.map getR).toArray
                    let st' :=
                      if fn.policy.isMemo then
                        let mt := st.memos[fr.fnId]!
                        let mt' := { mt with map := mt.map.insert fr.initArgs.toList (outArr, 1) }
                        { st with memos := st.memos.set! fr.fnId mt', totalQueries := st.totalQueries + 1 }
                      else st
                    match rest with
                    | [] =>
                        let fnStats := st'.memos.map fun m =>
                          (m.map.size, m.map.fold (init := 0) fun acc _ (_, mult) => acc + mult)
                        .ok { outWords := outArr, instrCount := st'.instrCount, totalQueries := st'.totalQueries,
                              memoHits := st'.memoHits, romStores := st'.romStores, b2m16Calls := st'.b2m16Calls,
                              ioOutWords := st'.ioOut, fnStats }
                    | parent :: above =>
                        let pRegs := (fr.destRegs.zip outArr.toList).foldl (init := parent.regs) fun rs (d, v) =>
                          if d < rs.size then rs.set! d v else rs
                        loop rem { st' with frames := { parent with regs := pRegs } :: above }
                | .fail _ msg => .error s!"explicit fail: {msg}"
  loop fuel st0

/-! ## Differential Parity & Tampered ELF/Sled Rejection Gates -/

/-- Compare live native x86-64 `NativeExecOutput` against pure-Lean `RefExecOutput`.
When `checkMemoExact = true`, asserts bit-exact parity of outputs, `IOBuffer` writes,
`instrCount`, `totalQueries`, `memoHits`, `romStores`, `b2m16Calls`, and per-function
`(distinctRows, sumOfMultiplicities)`! (When `MemoAdaptive` eviction is active,
`checkMemoExact = false` checks outputs, `IOBuffer`, `romStores`, and `b2m16Calls` while
allowing native adaptive window eviction.) -/
def checkDifferentialParity (native : NativeExecOutput) (ref : RefExecOutput)
    (checkMemoExact : Bool := true) : Except String Unit := do
  unless native.status == 0 do
    throw s!"native status nonzero: {native.status}"
  unless native.outWords == ref.outWords do
    throw s!"OUTPUT MISMATCH: native={reprStr native.outWords} vs ref={reprStr ref.outWords}"
  unless native.ioOutWords == ref.ioOutWords do
    throw s!"IOBUFFER MISMATCH: native={reprStr native.ioOutWords} vs ref={reprStr ref.ioOutWords}"
  unless native.romStores == ref.romStores do
    throw s!"ROM STORES MISMATCH: native={native.romStores} vs ref={ref.romStores}"
  unless native.b2m16Calls == ref.b2m16Calls do
    throw s!"B2M16 CALLS MISMATCH: native={native.b2m16Calls} vs ref={ref.b2m16Calls}"
  if checkMemoExact then
    unless native.instrCount == ref.instrCount do
      throw s!"INSTR COUNT MISMATCH: native={native.instrCount} vs ref={ref.instrCount}"
    unless native.totalQueries == ref.totalQueries do
      throw s!"TOTAL QUERIES MISMATCH: native={native.totalQueries} vs ref={ref.totalQueries}"
    unless native.memoHits == ref.memoHits do
      throw s!"MEMO HITS MISMATCH: native={native.memoHits} vs ref={ref.memoHits}"
    unless native.fnStats == ref.fnStats do
      throw s!"FN MEMO STATS MISMATCH: native={reprStr native.fnStats} vs ref={reprStr ref.fnStats}"
  pure ()

/-- Verify an emitted `ELF64 || E9 09` binary image end-to-end:
extracts the hardened `.ix.cert` trailer, checks the `0xCC` sled, decodes `UnifiedBinaryCertV1`,
and verifies `B2M16(zeroShdr core) == cert.coreB2m16Root`! -/
def verifyEmittedElfImage (image : ByteArray) : Except String UnifiedBinaryCertV1 := do
  let (coreSz, payload) ← (Cert.extractTrailer image).mapError Cert.CertError.render
  let cert ← decodeUnifiedV1 payload
  let coreZeroed := Cert.zeroShdr (image.extract 0 coreSz)
  let actualRoot := IxCC.Crypto.B2M16.AddressV1.b2m16Pure coreZeroed
  unless actualRoot == cert.payload.coreB2m16Root do
    throw "B2M16 core root mismatch"
  unless cert.payload.publicPropertyClaim == aiurNativeClaimRoot do
    throw "publicPropertyClaim mismatch"
  unless cert.payload.fpContract == .noHwFp && cert.payload.bounds.seccompEnabled do
    throw "security contract flags mismatch"
  pure cert

/-- Flip 1 byte at offset `pos` in a `ByteArray`. -/
private def flipByteAt (bs : ByteArray) (pos : Nat) : ByteArray :=
  if h : pos < bs.size then
    bs.set! pos (bs.data[pos] ^^^ 0x01)
  else bs

/-- Negative-control tamper rejection test: verifies that `verifyEmittedElfImage`
1. ACCEPTS the authentic emitted `ELF64 || E9 09` binary;
2. REJECTS a 1-bit flip inside `.text` (B2M16 core digest failure);
3. REJECTS a 1-bit flip inside the `0xCC` RX page-tail trap sled (`badSled`);
4. REJECTS a 1-bit flip inside the `E9 09` trailer payload! -/
def verifyTamperRejection (e : EmittedAiurElf) : Except String Unit := do
  let _ ← verifyEmittedElfImage e.fullElfBytes
  -- 1. Tamper 1 bit in .text
  let textFlipOff := e.proverCert.checked.plan.placement.textOffset + 4
  let badText := flipByteAt e.fullElfBytes textFlipOff
  match verifyEmittedElfImage badText with
  | .ok _ => throw "SECURITY FAILURE: tampered .text was accepted!"
  | .error _ => pure ()
  -- 2. Tamper 1 bit in 0xCC sled (when non-empty)
  let coreSz := e.coreBytes.size
  let pageEnd := alignUp coreSz Cert.certPageSize
  if coreSz < pageEnd then
    let badSled := flipByteAt e.fullElfBytes coreSz
    match verifyEmittedElfImage badSled with
    | .ok _ => throw "SECURITY FAILURE: tampered 0xCC sled was accepted!"
    | .error _ => pure ()
  -- 3. Tamper 1 bit in E9 09 trailer
  let badTrailer := flipByteAt e.fullElfBytes (pageEnd + 8)
  match verifyEmittedElfImage badTrailer with
  | .ok _ => throw "SECURITY FAILURE: tampered E9 09 trailer was accepted!"
  | .error _ => pure ()
  pure ()

end IxCCAiurNative
