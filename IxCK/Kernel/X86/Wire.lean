module

public import IxCK.Kernel.X86.Arena

@[expose] public section

/-!
# Chunked Binary Wire Decoder & Encoder (`IxCK.Kernel.X86.Wire`, format `IXK1`)

Reads and writes DAG-shared declaration batches over packed `Array UInt32` chunk
buffers (4 little-endian bytes per `UInt32` element), designed for `IxCC-x86`:
* Bypasses `--stdin`'s `List UInt8` (`24 B/byte`) blowup and `--rc on`'s `512 MiB`
  single-cell cap by streaming bounded chunks (`≤ 16 MiB` raw = `≤ 32 MiB` boxed
  `Array UInt32` cell at the `cx_<root>.placed` boundary).
* Preserves DAG sharing directly into `LevelArena` and `ExprArena` in a single
  bottom-up linear pass (zero recursion, zero tree expansion).
* Reconstructs arbitrary-precision `Nat` literals from little-endian 32-bit limb
  sequences (exercising `--nat-cells` `IxCC.BigNat` natively).
* Zero `String` literals, zero `USize`, zero `panic!`, zero `Std.HashMap`.
-/

set_option autoImplicit false

namespace Ix.Kernel.X86

/-- Magic header `"IXK1"` as little-endian `UInt32` (`0x314B5849`). -/
def ixk1Magic : UInt32 := 0x314B5849

/-- Packed-word byte cursor over an immutable (possibly immortal) `Array UInt32`. -/
structure WordReader where
  words   : Array UInt32
  byteLen : Nat
  pos     : Nat
  deriving Inhabited

namespace WordReader

@[inline] def remaining (r : WordReader) : Nat := r.byteLen - r.pos

@[inline] def readByteAt (words : Array UInt32) (pos : Nat) : UInt8 :=
  let w := words.getD (pos >>> 2) (0 : UInt32)
  let shift := UInt32.ofNat ((pos &&& 3) * 8)
  ((w >>> shift) &&& (0xFF : UInt32)).toUInt8

@[inline] def readU8 (r : WordReader) : Option (UInt8 × WordReader) :=
  if Nat.blt r.pos r.byteLen then
    some (readByteAt r.words r.pos, { r with pos := r.pos + 1 })
  else none

@[inline] def readU16 (r : WordReader) : Option (UInt32 × WordReader) :=
  if Nat.ble (r.pos + 2) r.byteLen then
    let b0 := (readByteAt r.words r.pos).toUInt32
    let b1 := (readByteAt r.words (r.pos + 1)).toUInt32
    some (b0 ||| (b1 <<< (8 : UInt32)), { r with pos := r.pos + 2 })
  else none

@[inline] def readU32 (r : WordReader) : Option (UInt32 × WordReader) :=
  if Nat.ble (r.pos + 4) r.byteLen then
    let b0 := (readByteAt r.words r.pos).toUInt32
    let b1 := (readByteAt r.words (r.pos + 1)).toUInt32
    let b2 := (readByteAt r.words (r.pos + 2)).toUInt32
    let b3 := (readByteAt r.words (r.pos + 3)).toUInt32
    let v := b0 ||| (b1 <<< (8 : UInt32)) ||| (b2 <<< (16 : UInt32)) ||| (b3 <<< (24 : UInt32))
    some (v, { r with pos := r.pos + 4 })
  else none

def readNatLimbsLoop : Nat → WordReader → Nat → Nat → Option (Nat × WordReader)
  | 0, r, _, acc => some (acc, r)
  | k + 1, r, shift, acc =>
    match r.readU32 with
    | none => none
    | some (w, r1) =>
      let acc' := acc + (w.toNat <<< shift)
      readNatLimbsLoop k r1 (shift + 32) acc'

/-- Read an arbitrary-precision `Nat` encoded as `(numLimbs32 : u16, w0..wk-1 : u32 LE)`. -/
def readBigNat (r : WordReader) : Option (Nat × WordReader) :=
  match r.readU16 with
  | none => none
  | some (k, r1) => readNatLimbsLoop k.toNat r1 0 0

def readBytesLoop : Nat → WordReader → Array UInt8 → Option (Array UInt8 × WordReader)
  | 0, r, acc => some (acc, r)
  | n + 1, r, acc =>
    match r.readU8 with
    | none => none
    | some (b, r1) => readBytesLoop n r1 (acc.push b)

def readU32ArrayLoop : Nat → WordReader → Array UInt32 → Option (Array UInt32 × WordReader)
  | 0, r, acc => some (acc, r)
  | n + 1, r, acc =>
    match r.readU32 with
    | none => none
    | some (v, r1) => readU32ArrayLoop n r1 (acc.push v)

def readLvlRefListLoop (lvlMap : Array LevelId) :
    Nat → WordReader → Array LevelId → Option (Array LevelId × WordReader)
  | 0, r, acc => some (acc, r)
  | n + 1, r, acc =>
    match r.readU32 with
    | none => none
    | some (locIdx, r1) =>
      let lid := lvlMap.getD locIdx.toNat 0
      readLvlRefListLoop lvlMap n r1 (acc.push lid)

end WordReader

/-! ## Decoded Declaration Payload -/

/-- A decoded declaration ready for installation (`EnvX`) or checking (`DualArena`). -/
structure DecodedDecl where
  cid   : ConstId
  entry : ConstEntry
  deriving Inhabited

/-! ## Phase-A Decoder (directly into `EnvX`) -/

def decodeEnvLevelsLoop : Nat → WordReader → EnvX → Array LevelId →
    Option (WordReader × EnvX × Array LevelId)
  | 0, r, env, lmap => some (r, env, lmap)
  | n + 1, r, env, lmap =>
    match r.readU8 with
    | none => none
    | some (tag, r1) =>
      match r1.readU32 with
      | none => none
      | some (a0, r2) =>
        match r2.readU32 with
        | none => none
        | some (a1, r3) =>
          let (env', lid) :=
            if tag == ltagZero then env.mkLvlZero
            else if tag == ltagSucc then env.mkLvlSucc (lmap.getD a0.toNat 0)
            else if tag == ltagMax then
              env.mkLvlMax (lmap.getD a0.toNat 0) (lmap.getD a1.toNat 0)
            else if tag == ltagIMax then
              env.mkLvlIMax (lmap.getD a0.toNat 0) (lmap.getD a1.toNat 0)
            else env.mkLvlParam a0
          decodeEnvLevelsLoop n r3 env' (lmap.push lid)

def decodeEnvExprsLoop (lmap : Array LevelId) :
    Nat → WordReader → EnvX → Array ExprId → Option (WordReader × EnvX × Array ExprId)
  | 0, r, env, emap => some (r, env, emap)
  | n + 1, r, env, emap =>
    match r.readU8 with
    | none => none
    | some (tag, r1) =>
      if tag == etagBVar then
        match r1.readU32 with
        | none => none
        | some (idx, r2) =>
          let (env', eid) := env.mkBVar idx
          decodeEnvExprsLoop lmap n r2 env' (emap.push eid)
      else if tag == etagSort then
        match r1.readU32 with
        | none => none
        | some (li, r2) =>
          let (env', eid) := env.mkSort (lmap.getD li.toNat 0)
          decodeEnvExprsLoop lmap n r2 env' (emap.push eid)
      else if tag == etagConst then
        match r1.readU32 with
        | none => none
        | some (cid, r2) =>
          match r2.readU8 with
          | none => none
          | some (nUs, r3) =>
            match WordReader.readLvlRefListLoop lmap nUs.toNat r3 (Array.emptyWithCapacity nUs.toNat) with
            | none => none
            | some (us, r4) =>
              let (env', eid) := env.mkConst cid us
              decodeEnvExprsLoop lmap n r4 env' (emap.push eid)
      else if tag == etagApp then
        match r1.readU32 with
        | none => none
        | some (fi, r2) =>
          match r2.readU32 with
          | none => none
          | some (ai, r3) =>
            let (env', eid) := env.mkApp (emap.getD fi.toNat 0) (emap.getD ai.toNat 0)
            decodeEnvExprsLoop lmap n r3 env' (emap.push eid)
      else if tag == etagLam then
        match r1.readU32 with
        | none => none
        | some (ti, r2) =>
          match r2.readU32 with
          | none => none
          | some (bi, r3) =>
            match r3.readU16 with
            | none => none
            | some (pw, r4) =>
              let (env', eid) := env.mkLam (emap.getD ti.toNat 0) (emap.getD bi.toNat 0) pw
              decodeEnvExprsLoop lmap n r4 env' (emap.push eid)
      else if tag == etagForallE then
        match r1.readU32 with
        | none => none
        | some (ti, r2) =>
          match r2.readU32 with
          | none => none
          | some (bi, r3) =>
            match r3.readU16 with
            | none => none
            | some (pw, r4) =>
              let (env', eid) := env.mkForallE (emap.getD ti.toNat 0) (emap.getD bi.toNat 0) pw
              decodeEnvExprsLoop lmap n r4 env' (emap.push eid)
      else if tag == etagLetE then
        match r1.readU32 with
        | none => none
        | some (ti, r2) =>
          match r2.readU32 with
          | none => none
          | some (vi, r3) =>
            match r3.readU32 with
            | none => none
            | some (bi, r4) =>
              let (env', eid) := env.mkLetE (emap.getD ti.toNat 0) (emap.getD vi.toNat 0)
                (emap.getD bi.toNat 0)
              decodeEnvExprsLoop lmap n r4 env' (emap.push eid)
      else if tag == etagNatLit then
        match r1.readBigNat with
        | none => none
        | some (val, r2) =>
          let (env', eid) := env.mkNatLit val
          decodeEnvExprsLoop lmap n r2 env' (emap.push eid)
      else if tag == etagStrLit then
        match r1.readU32 with
        | none => none
        | some (slen, r2) =>
          match WordReader.readBytesLoop slen.toNat r2 (Array.emptyWithCapacity slen.toNat) with
          | none => none
          | some (bs, r3) =>
            let (env', eid) := env.mkStrLit bs
            decodeEnvExprsLoop lmap n r3 env' (emap.push eid)
      else if tag == etagProj then
        match r1.readU32 with
        | none => none
        | some (scid, r2) =>
          match r2.readU32 with
          | none => none
          | some (fidx, r3) =>
            match r3.readU32 with
            | none => none
            | some (si, r4) =>
              let (env', eid) := env.mkProj scid fidx (emap.getD si.toNat 0)
              decodeEnvExprsLoop lmap n r4 env' (emap.push eid)
      else none

def decodeRulesLoop (emap : Array ExprId) :
    Nat → WordReader → Array RecRuleX → Option (Array RecRuleX × WordReader)
  | 0, r, acc => some (acc, r)
  | n + 1, r, acc =>
    match r.readU32 with
    | none => none
    | some (ctorCid, r1) =>
      match r1.readU32 with
      | none => none
      | some (nfields, r2) =>
        match r2.readU32 with
        | none => none
        | some (rhsIdx, r3) =>
          match r3.readU8 with
          | none => none
          | some (kFlag, r4) =>
            let rule : RecRuleX :=
              { ctorCid, nfields, rhs := emap.getD rhsIdx.toNat 0, isK := kFlag != 0 }
            decodeRulesLoop emap n r4 (acc.push rule)

def mapExprIdxLoop (emap : Array ExprId) (idxs : Array UInt32) :
    Nat → Nat → Array ExprId → Array ExprId
  | 0, _, acc => acc
  | n + 1, i, acc =>
    if Nat.ble idxs.size i then acc
    else mapExprIdxLoop emap idxs n (i + 1) (acc.push (emap.getD (idxs.getD i 0).toNat 0))

def decodeOptProj (emap : Array ExprId) (hasProj : Bool) (r : WordReader) :
    Option (Option ProjEntryX × WordReader) :=
  if !hasProj then some (none, r)
  else
    match r.readU32 with
    | none => none
    | some (structCid, r1) =>
      match r1.readU32 with
      | none => none
      | some (ctorCid, r2) =>
        match r2.readU32 with
        | none => none
        | some (numParams, r3) =>
          match r3.readU32 with
          | none => none
          | some (numFields, r4) =>
            match WordReader.readU32ArrayLoop numFields.toNat r4 (Array.emptyWithCapacity numFields.toNat) with
            | none => none
            | some (rawIdxs, r5) =>
              let fts := mapExprIdxLoop emap rawIdxs rawIdxs.size 0 (Array.emptyWithCapacity rawIdxs.size)
              some (some { structCid, ctorCid, numParams, numFields, fieldTypes := fts }, r5)

/-- Decode one declaration record directly into `EnvX` (Phase A). -/
def decodeEnvDecl (r : WordReader) (env : EnvX) : Option (WordReader × EnvX × DecodedDecl) :=
  match r.readU8 with
  | none => none
  | some (kind, r1) =>
    match r1.readU32 with
    | none => none
    | some (cid, r2) =>
      match r2.readU32 with
      | none => none
      | some (numLvls, r3) =>
        match r3.readU8 with
        | none => none
        | some (hintKind, r4) =>
          match r4.readU32 with
          | none => none
          | some (hintHeight, r5) =>
            match r5.readU32 with
            | none => none
            | some (numParams, r6) =>
              match r6.readU32 with
              | none => none
              | some (numFields, r7) =>
                match r7.readU32 with
                | none => none
                | some (rulePrefix, r8) =>
                  match r8.readU8 with
                  | none => none
                  | some (flags, r9) =>
                    match r9.readU32 with
                    | none => none
                    | some (lvlCount, r10) =>
                      match decodeEnvLevelsLoop lvlCount.toNat r10 env
                          (Array.emptyWithCapacity lvlCount.toNat) with
                      | none => none
                      | some (r11, env1, lmap) =>
                        match r11.readU32 with
                        | none => none
                        | some (exprCount, r12) =>
                          match decodeEnvExprsLoop lmap exprCount.toNat r12 env1
                              (Array.emptyWithCapacity exprCount.toNat) with
                          | none => none
                          | some (r13, env2, emap) =>
                            match r13.readU32 with
                            | none => none
                            | some (tyIdx, r14) =>
                              match r14.readU32 with
                              | none => none
                              | some (valIdx, r15) =>
                                match r15.readU32 with
                                | none => none
                                | some (ruleCount, r16) =>
                                  match decodeRulesLoop emap ruleCount.toNat r16
                                      (Array.emptyWithCapacity ruleCount.toNat) with
                                  | none => none
                                  | some (rules, r17) =>
                                    let isK := (flags &&& (1 : UInt8)) != 0
                                    let hasProj := (flags &&& (2 : UInt8)) != 0
                                    match decodeOptProj emap hasProj r17 with
                                    | none => none
                                    | some (proj, r18) =>
                                      let ce : ConstEntry :=
                                        { kind, numLvls
                                          typeId := emap.getD tyIdx.toNat 0
                                          valueId := emap.getD valIdx.toNat 0
                                          hintKind, hintHeight, numParams, numFields
                                          rulePrefix, isK, rules, proj }
                                      some (r18, env2, { cid, entry := ce })

/-! ## Phase-B Decoder (into thread-local `DualArena` overlay; zero writes to `EnvX`!) -/

def decodeLocalLevelsLoop : Nat → WordReader → DualArena → Array LevelId →
    Option (WordReader × DualArena × Array LevelId)
  | 0, r, d, lmap => some (r, d, lmap)
  | n + 1, r, d, lmap =>
    match r.readU8 with
    | none => none
    | some (tag, r1) =>
      match r1.readU32 with
      | none => none
      | some (a0, r2) =>
        match r2.readU32 with
        | none => none
        | some (a1, r3) =>
          let (d', lid) :=
            if tag == ltagZero then d.mkLvlZero
            else if tag == ltagSucc then d.mkLvlSucc (lmap.getD a0.toNat 0)
            else if tag == ltagMax then
              d.mkLvlMax (lmap.getD a0.toNat 0) (lmap.getD a1.toNat 0)
            else if tag == ltagIMax then
              d.mkLvlIMax (lmap.getD a0.toNat 0) (lmap.getD a1.toNat 0)
            else d.mkLvlParam a0
          decodeLocalLevelsLoop n r3 d' (lmap.push lid)

def decodeLocalExprsLoop (lmap : Array LevelId) :
    Nat → WordReader → DualArena → Array ExprId → Option (WordReader × DualArena × Array ExprId)
  | 0, r, d, emap => some (r, d, emap)
  | n + 1, r, d, emap =>
    match r.readU8 with
    | none => none
    | some (tag, r1) =>
      if tag == etagBVar then
        match r1.readU32 with
        | none => none
        | some (idx, r2) =>
          let (d', eid) := d.mkBVar idx
          decodeLocalExprsLoop lmap n r2 d' (emap.push eid)
      else if tag == etagSort then
        match r1.readU32 with
        | none => none
        | some (li, r2) =>
          let (d', eid) := d.mkSort (lmap.getD li.toNat 0)
          decodeLocalExprsLoop lmap n r2 d' (emap.push eid)
      else if tag == etagConst then
        match r1.readU32 with
        | none => none
        | some (cid, r2) =>
          match r2.readU8 with
          | none => none
          | some (nUs, r3) =>
            match WordReader.readLvlRefListLoop lmap nUs.toNat r3 (Array.emptyWithCapacity nUs.toNat) with
            | none => none
            | some (us, r4) =>
              let (d', eid) := d.mkConst cid us
              decodeLocalExprsLoop lmap n r4 d' (emap.push eid)
      else if tag == etagApp then
        match r1.readU32 with
        | none => none
        | some (fi, r2) =>
          match r2.readU32 with
          | none => none
          | some (ai, r3) =>
            let (d', eid) := d.mkApp (emap.getD fi.toNat 0) (emap.getD ai.toNat 0)
            decodeLocalExprsLoop lmap n r3 d' (emap.push eid)
      else if tag == etagLam then
        match r1.readU32 with
        | none => none
        | some (ti, r2) =>
          match r2.readU32 with
          | none => none
          | some (bi, r3) =>
            match r3.readU16 with
            | none => none
            | some (pw, r4) =>
              let (d', eid) := d.mkLam (emap.getD ti.toNat 0) (emap.getD bi.toNat 0) pw
              decodeLocalExprsLoop lmap n r4 d' (emap.push eid)
      else if tag == etagForallE then
        match r1.readU32 with
        | none => none
        | some (ti, r2) =>
          match r2.readU32 with
          | none => none
          | some (bi, r3) =>
            match r3.readU16 with
            | none => none
            | some (pw, r4) =>
              let (d', eid) := d.mkForallE (emap.getD ti.toNat 0) (emap.getD bi.toNat 0) pw
              decodeLocalExprsLoop lmap n r4 d' (emap.push eid)
      else if tag == etagLetE then
        match r1.readU32 with
        | none => none
        | some (ti, r2) =>
          match r2.readU32 with
          | none => none
          | some (vi, r3) =>
            match r3.readU32 with
            | none => none
            | some (bi, r4) =>
              let (d', eid) := d.mkLetE (emap.getD ti.toNat 0) (emap.getD vi.toNat 0)
                (emap.getD bi.toNat 0)
              decodeLocalExprsLoop lmap n r4 d' (emap.push eid)
      else if tag == etagNatLit then
        match r1.readBigNat with
        | none => none
        | some (val, r2) =>
          let (d', eid) := d.mkNatLit val
          decodeLocalExprsLoop lmap n r2 d' (emap.push eid)
      else if tag == etagStrLit then
        match r1.readU32 with
        | none => none
        | some (slen, r2) =>
          match WordReader.readBytesLoop slen.toNat r2 (Array.emptyWithCapacity slen.toNat) with
          | none => none
          | some (bs, r3) =>
            let (d', eid) := d.mkStrLit bs
            decodeLocalExprsLoop lmap n r3 d' (emap.push eid)
      else if tag == etagProj then
        match r1.readU32 with
        | none => none
        | some (scid, r2) =>
          match r2.readU32 with
          | none => none
          | some (fidx, r3) =>
            match r3.readU32 with
            | none => none
            | some (si, r4) =>
              let (d', eid) := d.mkProj scid fidx (emap.getD si.toNat 0)
              decodeLocalExprsLoop lmap n r4 d' (emap.push eid)
      else none

/-- Decode one declaration record into a thread-local `DualArena` overlay (Phase B). -/
def decodeLocalDecl (r : WordReader) (d : DualArena) : Option (WordReader × DualArena × DecodedDecl) :=
  match r.readU8 with
  | none => none
  | some (kind, r1) =>
    match r1.readU32 with
    | none => none
    | some (cid, r2) =>
      match r2.readU32 with
      | none => none
      | some (numLvls, r3) =>
        match r3.readU8 with
        | none => none
        | some (hintKind, r4) =>
          match r4.readU32 with
          | none => none
          | some (hintHeight, r5) =>
            match r5.readU32 with
            | none => none
            | some (numParams, r6) =>
              match r6.readU32 with
              | none => none
              | some (numFields, r7) =>
                match r7.readU32 with
                | none => none
                | some (rulePrefix, r8) =>
                  match r8.readU8 with
                  | none => none
                  | some (flags, r9) =>
                    match r9.readU32 with
                    | none => none
                    | some (lvlCount, r10) =>
                      match decodeLocalLevelsLoop lvlCount.toNat r10 d
                          (Array.emptyWithCapacity lvlCount.toNat) with
                      | none => none
                      | some (r11, d1, lmap) =>
                        match r11.readU32 with
                        | none => none
                        | some (exprCount, r12) =>
                          match decodeLocalExprsLoop lmap exprCount.toNat r12 d1
                              (Array.emptyWithCapacity exprCount.toNat) with
                          | none => none
                          | some (r13, d2, emap) =>
                            match r13.readU32 with
                            | none => none
                            | some (tyIdx, r14) =>
                              match r14.readU32 with
                              | none => none
                              | some (valIdx, r15) =>
                                match r15.readU32 with
                                | none => none
                                | some (ruleCount, r16) =>
                                  match decodeRulesLoop emap ruleCount.toNat r16
                                      (Array.emptyWithCapacity ruleCount.toNat) with
                                  | none => none
                                  | some (rules, r17) =>
                                    let isK := (flags &&& (1 : UInt8)) != 0
                                    let hasProj := (flags &&& (2 : UInt8)) != 0
                                    match decodeOptProj emap hasProj r17 with
                                    | none => none
                                    | some (proj, r18) =>
                                      let ce : ConstEntry :=
                                        { kind, numLvls
                                          typeId := emap.getD tyIdx.toNat 0
                                          valueId := emap.getD valIdx.toNat 0
                                          hintKind, hintHeight, numParams, numFields
                                          rulePrefix, isK, rules, proj }
                                      some (r18, d2, { cid, entry := ce })

/-! ## Pure Lean `IXK1` Wire Writer (for self-tests & host exporters) -/

def pushU8 (buf : Array UInt8) (b : UInt8) : Array UInt8 := buf.push b

def pushU16 (buf : Array UInt8) (v : UInt32) : Array UInt8 :=
  (buf.push (v &&& (0xFF : UInt32)).toUInt8).push ((v >>> (8 : UInt32)) &&& (0xFF : UInt32)).toUInt8

def pushU32 (buf : Array UInt8) (v : UInt32) : Array UInt8 :=
  (((buf.push (v &&& (0xFF : UInt32)).toUInt8)
    |>.push ((v >>> (8 : UInt32)) &&& (0xFF : UInt32)).toUInt8)
    |>.push ((v >>> (16 : UInt32)) &&& (0xFF : UInt32)).toUInt8)
    |>.push ((v >>> (24 : UInt32)) &&& (0xFF : UInt32)).toUInt8

def pushBigNatLimbs : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n == 0 then acc
    else
      let lo := UInt32.ofNat (n &&& 0xFFFFFFFF)
      pushBigNatLimbs fuel (n >>> 32) (acc.push lo)

def pushU32ArrayLoop (xs : Array UInt32) : Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, b => b
  | k + 1, i, b =>
    if Nat.ble xs.size i then b
    else pushU32ArrayLoop xs k (i + 1) (pushU32 b (xs.getD i 0))

def pushU32Array (buf : Array UInt8) (xs : Array UInt32) : Array UInt8 :=
  pushU32ArrayLoop xs xs.size 0 buf

def pushBigNat (buf : Array UInt8) (n : Nat) : Array UInt8 :=
  let limbs := pushBigNatLimbs 1024 n (Array.emptyWithCapacity 4)
  let buf1 := pushU16 buf (UInt32.ofNat limbs.size)
  pushU32Array buf1 limbs

def packBytesLoop (bs : Array UInt8) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, acc => acc
  | n + 1, pos, acc =>
    if Nat.ble bs.size pos then acc
    else
      let b0 := (bs.getD pos 0).toUInt32
      let b1 := (bs.getD (pos + 1) 0).toUInt32
      let b2 := (bs.getD (pos + 2) 0).toUInt32
      let b3 := (bs.getD (pos + 3) 0).toUInt32
      let w := b0 ||| (b1 <<< (8 : UInt32)) ||| (b2 <<< (16 : UInt32)) ||| (b3 <<< (24 : UInt32))
      packBytesLoop bs n (pos + 4) (acc.push w)

/-- Pack a raw `Array UInt8` buffer into 4-bytes-per-word `Array UInt32` for `WordReader`. -/
def packBytesToU32 (bs : Array UInt8) : Array UInt32 :=
  let nWords := (bs.size + 3) / 4
  packBytesLoop bs nWords 0 (Array.emptyWithCapacity nWords)

end Ix.Kernel.X86
