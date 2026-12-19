module

public import IxCK.Experimental.X86.Arena

@[expose] public section

/-!
# Chunked Binary Wire Decoder & Encoder (`IxCK.Experimental.X86.Wire`, format `IXK1`)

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

namespace Ix.Experimental.X86

local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-- Magic header `"IXK1"` as little-endian `UInt32` (`0x314B5849`). -/
def ixk1Magic : UInt32 := 0x314B5849

/-- Magic header `"IXKR"` as little-endian `UInt32` (`0x524B5849`): compact Phase-B
`cid`-list batch (`magic : u32, count : u32, cid[0..count-1] : u32`) that checks
declarations already decoded into immortalized `EnvX.consts` with zero wire re-decoding. -/
def ixkRangeMagic : UInt32 := 0x524B5849

/-- Two-constructor static `DataDecl` packed-word byte cursor over an immutable (possibly
immortal) boxed `Array Nat` (4 little-endian bytes per element, matching `--boxed-w32` in the
C harness). Having 2 constructors prevents `DynData` splitting across Phase A, Phase B, and
`runWireRoundTrip`. -/
inductive WordReader where
  | mk (words : Array Nat) (byteLen : Nat) (pos : Nat)
  | alt (words : Array Nat) (byteLen : Nat) (pos : Nat)
  deriving Inhabited

/-- Two-constructor static `DataDecl` for `readBytesLoop` so packed `Array UInt8` never sits
inside a `Prod` next to `WordReader`. -/
inductive BytesRes where
  | ok (r : WordReader) (bs : Array UInt8)
  | err (r : WordReader)

/-- Two-constructor static `DataDecl` for `readLvlRefListLoop` so packed `Array LevelId` never
sits inside a `Prod` next to `WordReader`. -/
inductive LvlRefRes where
  | ok (r : WordReader) (us : Array LevelId)
  | err (r : WordReader)

@[inline] def getMappedId (xs : Array Nat) (idx : UInt32) : UInt32 :=
  if Nat.blt idx.toNat xs.size then
    let v := xs.getD idx.toNat notFound32Nat
    if LevelArena.fitsU31Idx v then (UInt32.ofNat v) ||| (0 : UInt32) else notFound32
  else notFound32

namespace WordReader

@[inline] def ofWords (words : Array Nat) (byteLen : Nat) : WordReader :=
  .mk words byteLen 0

@[inline] def wordsOf : WordReader → Array Nat
  | .mk w _ _ => w
  | .alt w _ _ => w

@[inline] def byteLenOf : WordReader → Nat
  | .mk _ bl _ => bl
  | .alt _ bl _ => bl

@[inline] def posOf : WordReader → Nat
  | .mk _ _ p => p
  | .alt _ _ p => p

@[inline] def withPos (r : WordReader) (p : Nat) : WordReader :=
  match r with
  | .mk w bl _ => .mk w bl p
  | .alt w bl _ => .mk w bl p

@[inline] def remaining (r : WordReader) : Nat := r.byteLenOf - r.posOf

@[inline] def readByteAt (words : Array Nat) (pos : Nat) : UInt8 :=
  let w := UInt32.ofNat (words.getD (pos >>> 2) 0)
  let shift := UInt32.ofNat ((pos &&& 3) * 8)
  ((w >>> shift) &&& (0xFF : UInt32)).toUInt8

@[inline] def readU8 (r : WordReader) : Option (UInt8 × WordReader) :=
  let pos := r.posOf
  if Nat.blt pos r.byteLenOf then
    some (readByteAt r.wordsOf pos, r.withPos (pos + 1))
  else none

@[inline] def readU16 (r : WordReader) : Option (UInt32 × WordReader) :=
  let pos := r.posOf
  if Nat.ble (pos + 2) r.byteLenOf then
    let ws := r.wordsOf
    let b0 := (readByteAt ws pos).toUInt32
    let b1 := (readByteAt ws (pos + 1)).toUInt32
    some (b0 ||| (b1 <<< (8 : UInt32)), r.withPos (pos + 2))
  else none

@[inline] def readU32 (r : WordReader) : Option (UInt32 × WordReader) :=
  let pos := r.posOf
  if Nat.ble (pos + 4) r.byteLenOf then
    let ws := r.wordsOf
    let b0 := (readByteAt ws pos).toUInt32
    let b1 := (readByteAt ws (pos + 1)).toUInt32
    let b2 := (readByteAt ws (pos + 2)).toUInt32
    let b3 := (readByteAt ws (pos + 3)).toUInt32
    let v := b0 ||| (b1 <<< (8 : UInt32)) ||| (b2 <<< (16 : UInt32)) ||| (b3 <<< (24 : UInt32))
    some (v, r.withPos (pos + 4))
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
  | some (k, r1) =>
    if !Nat.ble (k.toNat * 4) r1.remaining then none
    else readNatLimbsLoop k.toNat r1 0 0

def readBytesLoop : Nat → WordReader → Array UInt8 → BytesRes
  | 0, r, acc => .ok r acc
  | n + 1, r, acc =>
    match r.readU8 with
    | none => .err r
    | some (b, r1) => readBytesLoop n r1 (acc.push (b ||| (0 : UInt8)))

def readU32AsNatArrayLoop : Nat → WordReader → Array Nat → Option (Array Nat × WordReader)
  | 0, r, acc => some (acc, r)
  | n + 1, r, acc =>
    match r.readU32 with
    | none => none
    | some (v, r1) => readU32AsNatArrayLoop n r1 (acc.push v.toNat)

def readLvlRefListLoop (lvlMap : Array Nat) :
    Nat → WordReader → Array LevelId → LvlRefRes
  | 0, r, acc => .ok r acc
  | n + 1, r, acc =>
    match r.readU32 with
    | none => .err r
    | some (locIdx, r1) =>
      let lid := getMappedId lvlMap locIdx
      if lid == notFound32 then .err r1
      else readLvlRefListLoop lvlMap n r1 (acc.push lid)

end WordReader

/-- RFC-3629 UTF-8 byte validator (rejects overlongs, UTF-16 surrogates, `> U+10FFFF`, truncated sequences). -/
@[inline] def isUtf8Cont (b : UInt8) : Bool :=
  (b &&& (0xC0 : UInt8)) == (0x80 : UInt8)

def utf8Step3 (bs : Array UInt8) (i n0 : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if k != 0 then utf8Step3 bs i n0 k
    else if Nat.ble bs.size (i + 2) then 0
    else
      let b1 := (bs.getD (i + 1) 0) ||| (0 : UInt8)
      let b2 := (bs.getD (i + 2) 0) ||| (0 : UInt8)
      if !isUtf8Cont b2 then 0
      else
        let n1 := b1.toNat
        if n0 == 0xE0 then
          if Nat.ble 0xA0 n1 && Nat.ble n1 0xBF then 3 else 0
        else if n0 == 0xED then
          if Nat.ble 0x80 n1 && Nat.ble n1 0x9F then 3 else 0
        else if isUtf8Cont b1 then 3 else 0

def utf8Step4 (bs : Array UInt8) (i n0 : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if k != 0 then utf8Step4 bs i n0 k
    else if Nat.ble bs.size (i + 3) then 0
    else
      let b1 := (bs.getD (i + 1) 0) ||| (0 : UInt8)
      let b2 := (bs.getD (i + 2) 0) ||| (0 : UInt8)
      let b3 := (bs.getD (i + 3) 0) ||| (0 : UInt8)
      if !isUtf8Cont b2 then 0
      else if !isUtf8Cont b3 then 0
      else
        let n1 := b1.toNat
        if n0 == 0xF0 then
          if Nat.ble 0x90 n1 && Nat.ble n1 0xBF then 4 else 0
        else if n0 == 0xF4 then
          if Nat.ble 0x80 n1 && Nat.ble n1 0x8F then 4 else 0
        else if isUtf8Cont b1 then 4 else 0

def utf8MultiStep (bs : Array UInt8) (i n0 : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if k != 0 then utf8MultiStep bs i n0 k
    else if Nat.blt n0 0xC2 then 0
    else if Nat.blt n0 0xE0 then
      if Nat.ble bs.size (i + 1) then 0
      else if isUtf8Cont ((bs.getD (i + 1) 0) ||| (0 : UInt8)) then 2 else 0
    else if Nat.blt n0 0xF0 then utf8Step3 bs i n0 1
    else if Nat.blt n0 0xF5 then utf8Step4 bs i n0 1
    else 0

def isValidUtf8Loop (bs : Array UInt8) : Nat → Nat → Bool
  | 0, i => Nat.ble bs.size i
  | fuel + 1, i =>
    if Nat.ble bs.size i then true
    else
      let n0 := ((bs.getD i 0) ||| (0 : UInt8)).toNat
      if Nat.blt n0 0x80 then
        isValidUtf8Loop bs fuel (i + 1)
      else
        let adv := utf8MultiStep bs i n0 1
        if adv == 0 then false
        else isValidUtf8Loop bs fuel (i + adv)

@[inline] def isValidUtf8 (bs : Array UInt8) : Bool :=
  isValidUtf8Loop bs bs.size 0

/-! ## Decoded Declaration Payload -/

/-- A decoded declaration ready for installation (`EnvX`) or checking (`DualArena`). -/
structure DecodedDecl where
  cid   : ConstId
  entry : ConstEntry
  deriving Inhabited

/-! ## Phase-A Decoder (directly into `EnvX`) -/

def decodeEnvLevelsLoop (numLvls : UInt32) : Nat → WordReader → EnvX → Array Nat →
    Option (WordReader × EnvX × Array Nat)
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
          if tag == ltagParam && !u32Lt a0 numLvls then none
          else if Nat.blt ltagParam.toNat tag.toNat then none
          else if tag == ltagZero then
            let (env', lid) := env.mkLvlZero
            if lid == notFound32 then none
            else decodeEnvLevelsLoop numLvls n r3 env' (lmap.push lid.toNat)
          else if tag == ltagSucc then
            let u0 := getMappedId lmap a0
            if u0 == notFound32 then none
            else
              let (env', lid) := env.mkLvlSucc u0
              if lid == notFound32 then none
              else decodeEnvLevelsLoop numLvls n r3 env' (lmap.push lid.toNat)
          else if tag == ltagMax then
            let u0 := getMappedId lmap a0
            let u1 := getMappedId lmap a1
            if u0 == notFound32 || u1 == notFound32 then none
            else
              let (env', lid) := env.mkLvlMax u0 u1
              if lid == notFound32 then none
              else decodeEnvLevelsLoop numLvls n r3 env' (lmap.push lid.toNat)
          else if tag == ltagIMax then
            let u0 := getMappedId lmap a0
            let u1 := getMappedId lmap a1
            if u0 == notFound32 || u1 == notFound32 then none
            else
              let (env', lid) := env.mkLvlIMax u0 u1
              if lid == notFound32 then none
              else decodeEnvLevelsLoop numLvls n r3 env' (lmap.push lid.toNat)
          else
            let (env', lid) := env.mkLvlParam a0
            if lid == notFound32 then none
            else decodeEnvLevelsLoop numLvls n r3 env' (lmap.push lid.toNat)

def decodeEnvExprOneTail (emap : Array Nat) (tag : UInt8) :
    Nat → WordReader → EnvX → Option (WordReader × EnvX × ExprId)
  | 0, _, _ => none
  | k + 1, r1, env =>
    if k != 0 then decodeEnvExprOneTail emap tag k r1 env
    else if tag == etagNatLit then
      match r1.readBigNat with
      | none => none
      | some (val, r2) =>
        let (env', eid) := env.mkNatLit val
        if eid == notFound32 then none else some (r2, env', eid)
    else if tag == etagStrLit then
      match r1.readU32 with
      | none => none
      | some (slen, r2) =>
        if !Nat.ble slen.toNat r2.remaining then none
        else
          match WordReader.readBytesLoop slen.toNat r2 (emptyU8 slen.toNat) with
          | .err _ => none
          | .ok r3 bs =>
            if !isValidUtf8 bs then none
            else
              let (env', eid) := env.mkStrLit bs
              if eid == notFound32 then none else some (r3, env', eid)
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
            let s := getMappedId emap si
            if s == notFound32 then none
            else
              let (env', eid) := env.mkProj scid fidx s
              if eid == notFound32 then none else some (r4, env', eid)
    else none

def decodeEnvExprOneHi (emap : Array Nat) (tag : UInt8) :
    Nat → WordReader → EnvX → Option (WordReader × EnvX × ExprId)
  | 0, _, _ => none
  | k + 1, r1, env =>
    if k != 0 then decodeEnvExprOneHi emap tag k r1 env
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
            let t := getMappedId emap ti
            let b := getMappedId emap bi
            if t == notFound32 || b == notFound32 then none
            else
              let (env', eid) := env.mkLam t b pw
              if eid == notFound32 then none else some (r4, env', eid)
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
            let t := getMappedId emap ti
            let b := getMappedId emap bi
            if t == notFound32 || b == notFound32 then none
            else
              let (env', eid) := env.mkForallE t b pw
              if eid == notFound32 then none else some (r4, env', eid)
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
            let t := getMappedId emap ti
            let v := getMappedId emap vi
            let b := getMappedId emap bi
            if t == notFound32 || v == notFound32 || b == notFound32 then none
            else
              let (env', eid) := env.mkLetE t v b
              if eid == notFound32 then none else some (r4, env', eid)
    else decodeEnvExprOneTail emap tag 1 r1 env

def decodeEnvExprOne (lmap : Array Nat) (r : WordReader) (env : EnvX) (emap : Array Nat) :
    Option (WordReader × EnvX × ExprId) :=
  match r.readU8 with
  | none => none
  | some (tag, r1) =>
    if tag == etagBVar then
      match r1.readU32 with
      | none => none
      | some (idx, r2) =>
        let (env', eid) := env.mkBVar idx
        if eid == notFound32 then none else some (r2, env', eid)
    else if tag == etagSort then
      match r1.readU32 with
      | none => none
      | some (li, r2) =>
        let u := getMappedId lmap li
        if u == notFound32 then none
        else
          let (env', eid) := env.mkSort u
          if eid == notFound32 then none else some (r2, env', eid)
    else if tag == etagConst then
      match r1.readU32 with
      | none => none
      | some (cid, r2) =>
        match r2.readU8 with
        | none => none
        | some (nUs, r3) =>
          if nUs == 0 then
            let (env', eid) := env.mkConst0 cid
            if eid == notFound32 then none else some (r3, env', eid)
          else if nUs == 1 then
            match r3.readU32 with
            | none => none
            | some (li, r4) =>
              let u := getMappedId lmap li
              if u == notFound32 then none
              else
                let (env', eid) := env.mkConst1 cid u
                if eid == notFound32 then none else some (r4, env', eid)
          else
            match WordReader.readLvlRefListLoop lmap nUs.toNat r3 (emptyU32 nUs.toNat) with
            | .err _ => none
            | .ok r4 us =>
              let (env', eid) := env.mkConst cid us
              if eid == notFound32 then none else some (r4, env', eid)
    else if tag == etagApp then
      match r1.readU32 with
      | none => none
      | some (fi, r2) =>
        match r2.readU32 with
        | none => none
        | some (ai, r3) =>
          let f := getMappedId emap fi
          let a := getMappedId emap ai
          if f == notFound32 || a == notFound32 then none
          else
            let (env', eid) := env.mkApp f a
            if eid == notFound32 then none else some (r3, env', eid)
    else decodeEnvExprOneHi emap tag 1 r1 env

def decodeEnvExprsLoop (lmap : Array Nat) :
    Nat → WordReader → EnvX → Array Nat → Option (WordReader × EnvX × Array Nat)
  | 0, r, env, emap => some (r, env, emap)
  | n + 1, r, env, emap =>
    match decodeEnvExprOne lmap r env emap with
    | none => none
    | some (r1, env1, eid) => decodeEnvExprsLoop lmap n r1 env1 (emap.push eid.toNat)

def decodeRulesLoop (emap : Array Nat) :
    Nat → WordReader → Array RecRuleX → Option (Array RecRuleX × WordReader)
  | 0, r, acc => some (acc, r)
  | n + 1, r, acc =>
    match r.readU32 with
    | none => none
    | some (ctorCid, r1) =>
      match r1.readU32 with
      | none => none
      | some (ctorParams, r2) =>
        match r2.readU32 with
        | none => none
        | some (nfields, r3) =>
          match r3.readU32 with
          | none => none
          | some (rhsIdx, r4) =>
            match r4.readU8 with
            | none => none
            | some (rFlags, r5) =>
              let rhs := getMappedId emap rhsIdx
              if rhs == notFound32 then none
              else
                let rule : RecRuleX :=
                  { ctorCid, ctorParams, nfields, rhs
                    isK := (rFlags &&& (1 : UInt8)) != 0
                    isEta := (rFlags &&& (2 : UInt8)) != 0 }
                decodeRulesLoop emap n r5 (acc.push rule)

def mapExprIdxLoop (emap : Array Nat) (idxs : Array Nat) :
    Nat → Nat → Array Nat → Option (Array Nat)
  | 0, _, acc => some acc
  | n + 1, i, acc =>
    if Nat.ble idxs.size i then some acc
    else
      let rawIdx := idxs.getD i notFound32Nat
      if !Nat.blt rawIdx emap.size then none
      else
        let eid := emap.getD rawIdx notFound32Nat
        if !LevelArena.fitsU31Idx eid then none
        else mapExprIdxLoop emap idxs n (i + 1) (acc.push eid)

def decodeOptProj (lmap : Array Nat) (emap : Array Nat) (hasProj : Bool) (r : WordReader) :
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
            match r4.readU32 with
            | none => none
            | some (structSortIdx, r5) =>
              if structSortIdx == notFound32 || !Nat.ble (numFields.toNat * 4) r5.remaining then none
              else
                let sSort := getMappedId lmap structSortIdx
                if sSort == notFound32 then none
                else
                  match WordReader.readU32AsNatArrayLoop numFields.toNat r5 (envEmptyNat (numFields.toNat + 13) numFields.toNat) with
                  | none => none
                  | some (rawIdxs, r6) =>
                    match mapExprIdxLoop emap rawIdxs rawIdxs.size 0 (envEmptyNat (rawIdxs.size + 14) rawIdxs.size) with
                    | none => none
                    | some fts =>
                      some (some { structCid, ctorCid, numParams, numFields, structSort := sSort, fieldTypes := fts }, r6)

def decodeOptExtraMeta (kind : UInt8) (lmap : Array Nat) (hasExtra : Bool) (r : WordReader) :
    Option (ConstId × LevelId × WordReader) :=
  if !hasExtra then some (0, 0, r)
  else
    match r.readU32 with
    | none => none
    | some (auxCid, r1) =>
      match r1.readU32 with
      | none => none
      | some (resSortIdx, r2) =>
        if kind == ckindCtor && resSortIdx == 0 then
          some (auxCid, 0, r2)
        else
          let rs := getMappedId lmap resSortIdx
          if rs == notFound32 then none else some (auxCid, rs, r2)

/-- Decode one declaration record directly into `EnvX` (Phase A). -/
def decodeEnvDecl (r : WordReader) (env : EnvX) : Option (WordReader × EnvX × DecodedDecl) :=
  match r.readU8 with
  | none => none
  | some (kind, r1) =>
    match r1.readU32 with
    | none => none
    | some (cid, r2) =>
      if !LevelArena.fitsU31Idx cid.toNat then none
      else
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
                        if !Nat.ble (lvlCount.toNat * 9) r10.remaining then none
                        else
                          match decodeEnvLevelsLoop numLvls lvlCount.toNat r10 env
                              (envEmptyNat (lvlCount.toNat + 9) lvlCount.toNat) with
                          | none => none
                          | some (r11, env1, lmap) =>
                            match r11.readU32 with
                            | none => none
                            | some (exprCount, r12) =>
                              if !Nat.ble exprCount.toNat r12.remaining then none
                              else
                                match decodeEnvExprsLoop lmap exprCount.toNat r12 env1
                                    (envEmptyNat (exprCount.toNat + 10) exprCount.toNat) with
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
                                        let tyId := getMappedId emap tyIdx
                                        let valId := getMappedId emap valIdx
                                        if tyId == notFound32 || valId == notFound32 ||
                                            !Nat.ble (ruleCount.toNat * 17) r16.remaining then none
                                        else
                                          match decodeRulesLoop emap ruleCount.toNat r16
                                              (emptyRecRules ruleCount.toNat) with
                                          | none => none
                                          | some (rules, r17) =>
                                            let isK := (flags &&& (1 : UInt8)) != 0
                                            let hasProj := (flags &&& (2 : UInt8)) != 0
                                            let isEta := (flags &&& (4 : UInt8)) != 0
                                            let isUnitLike := (flags &&& (8 : UInt8)) != 0
                                            let hasExtra := (flags &&& (16 : UInt8)) != 0
                                            match decodeOptProj lmap emap hasProj r17 with
                                            | none => none
                                            | some (proj, r18) =>
                                              match decodeOptExtraMeta kind lmap hasExtra r18 with
                                              | none => none
                                              | some (etaCtor, resSort, r19) =>
                                                let ce : ConstEntry :=
                                                  { kind, numLvls, typeId := tyId, valueId := valId
                                                    hintKind, hintHeight, numParams, numFields
                                                    rulePrefix, isK, isEta, isUnitLike, etaCtor, resSort
                                                    rules, proj }
                                                some (r19, env2, { cid, entry := ce })

/-! ## Phase-B Decoder (into thread-local `DualArena` overlay; zero writes to `EnvX`!) -/

/-- Two-constructor static `DataDecl` for `decodeLocalDeclFlat` so `DualArena` never sits in a
right-nested `Prod` next to `DecodedDecl` (which would split `Prod` across failure/success). -/
inductive LocalDeclRes where
  | ok (r : WordReader) (d : DualArena) (decl : DecodedDecl)
  | err (d : DualArena)

/-- Two-constructor static `DataDecl` for `decodeLocalLevelsLoop` and `decodeLocalExprsLoop` so
`DualArena` never sits inside a right-nested `Prod` next to `WordReader`. -/
inductive LocalLoopRes where
  | ok (r : WordReader) (d : DualArena) (mp : Array Nat)
  | err (r : WordReader) (d : DualArena)

/-- Two-constructor static `DataDecl` for `decodeLocalExprOne` so `DualArena` never sits inside a
right-nested `Prod` next to `WordReader`. -/
inductive LocalExprRes where
  | ok (r : WordReader) (d : DualArena) (eid : ExprId)
  | err (r : WordReader) (d : DualArena)

def decodeLocalLevelsLoop (numLvls : UInt32) : Nat → WordReader → DualArena → Array Nat →
    LocalLoopRes
  | 0, r, d, lmap => .ok r d lmap
  | n + 1, r, d, lmap =>
    match r.readU8 with
    | none => .err r d
    | some (tag, r1) =>
      match r1.readU32 with
      | none => .err r1 d
      | some (a0, r2) =>
        match r2.readU32 with
        | none => .err r2 d
        | some (a1, r3) =>
          if tag == ltagParam && !u32Lt a0 numLvls then .err r3 d
          else if Nat.blt ltagParam.toNat tag.toNat then .err r3 d
          else if tag == ltagZero then
            let (d', lid) := d.mkLvlZero
            if lid == notFound32 then .err r3 d'
            else decodeLocalLevelsLoop numLvls n r3 d' (lmap.push lid.toNat)
          else if tag == ltagSucc then
            let u0 := getMappedId lmap a0
            if u0 == notFound32 then .err r3 d
            else
              let (d', lid) := d.mkLvlSucc u0
              if lid == notFound32 then .err r3 d'
              else decodeLocalLevelsLoop numLvls n r3 d' (lmap.push lid.toNat)
          else if tag == ltagMax then
            let u0 := getMappedId lmap a0
            let u1 := getMappedId lmap a1
            if u0 == notFound32 || u1 == notFound32 then .err r3 d
            else
              let (d', lid) := d.mkLvlMax u0 u1
              if lid == notFound32 then .err r3 d'
              else decodeLocalLevelsLoop numLvls n r3 d' (lmap.push lid.toNat)
          else if tag == ltagIMax then
            let u0 := getMappedId lmap a0
            let u1 := getMappedId lmap a1
            if u0 == notFound32 || u1 == notFound32 then .err r3 d
            else
              let (d', lid) := d.mkLvlIMax u0 u1
              if lid == notFound32 then .err r3 d'
              else decodeLocalLevelsLoop numLvls n r3 d' (lmap.push lid.toNat)
          else
            let (d', lid) := d.mkLvlParam (a0 ||| (0 : UInt32))
            if lid == notFound32 then .err r3 d'
            else decodeLocalLevelsLoop numLvls n r3 d' (lmap.push lid.toNat)

def decodeLocalExprOneTail (emap : Array Nat) (tag : UInt8) :
    Nat → WordReader → DualArena → LocalExprRes
  | 0, r1, d => .err r1 d
  | k + 1, r1, d =>
    if k != 0 then decodeLocalExprOneTail emap tag k r1 d
    else if tag == etagNatLit then
      match r1.readBigNat with
      | none => .err r1 d
      | some (val, r2) =>
        let p := d.mkNatLit val
        if p.2 == notFound32 then .err r2 p.1
        else .ok r2 p.1 (p.2 ||| (0 : UInt32))
    else if tag == etagStrLit then
      match r1.readU32 with
      | none => .err r1 d
      | some (slen, r2) =>
        if !Nat.ble slen.toNat r2.remaining then .err r2 d
        else
          match WordReader.readBytesLoop slen.toNat r2 (emptyU8 slen.toNat) with
          | .err r3 => .err r3 d
          | .ok r3 bs =>
            if !isValidUtf8 bs then .err r3 d
            else
              let p := d.mkStrLit bs
              if p.2 == notFound32 then .err r3 p.1
              else .ok r3 p.1 (p.2 ||| (0 : UInt32))
    else if tag == etagProj then
      match r1.readU32 with
      | none => .err r1 d
      | some (scid, r2) =>
        match r2.readU32 with
        | none => .err r2 d
        | some (fidx, r3) =>
          match r3.readU32 with
          | none => .err r3 d
          | some (si, r4) =>
            let s := getMappedId emap si
            if s == notFound32 then .err r4 d
            else
              let p := d.mkProj scid fidx s
              if p.2 == notFound32 then .err r4 p.1
              else .ok r4 p.1 (p.2 ||| (0 : UInt32))
    else .err r1 d

def decodeLocalExprOneHi (emap : Array Nat) (tag : UInt8) :
    Nat → WordReader → DualArena → LocalExprRes
  | 0, r1, d => .err r1 d
  | k + 1, r1, d =>
    if k != 0 then decodeLocalExprOneHi emap tag k r1 d
    else if isBinderTag tag then
      match r1.readU32 with
      | none => .err r1 d
      | some (ti, r2) =>
        match r2.readU32 with
        | none => .err r2 d
        | some (bi, r3) =>
          match r3.readU16 with
          | none => .err r3 d
          | some (_, r4) =>
            let t := getMappedId emap ti
            let b := getMappedId emap bi
            if t == notFound32 || b == notFound32 then .err r4 d
            else
              let p := d.mkBinder tag t b
              if p.2 == notFound32 then .err r4 p.1
              else .ok r4 p.1 (p.2 ||| (0 : UInt32))
    else if tag == etagLetE then
      match r1.readU32 with
      | none => .err r1 d
      | some (ti, r2) =>
        match r2.readU32 with
        | none => .err r2 d
        | some (vi, r3) =>
          match r3.readU32 with
          | none => .err r3 d
          | some (bi, r4) =>
            let t := getMappedId emap ti
            let v := getMappedId emap vi
            let b := getMappedId emap bi
            if t == notFound32 || v == notFound32 || b == notFound32 then .err r4 d
            else
              let p := d.mkLetE t v b
              if p.2 == notFound32 then .err r4 p.1
              else .ok r4 p.1 (p.2 ||| (0 : UInt32))
    else decodeLocalExprOneTail emap tag 1 r1 d

def decodeLocalExprOne (lmap : Array Nat) (r : WordReader) (d : DualArena) (emap : Array Nat) :
    LocalExprRes :=
  match r.readU8 with
  | none => .err r d
  | some (tag, r1) =>
    if tag == etagBVar then
      match r1.readU32 with
      | none => .err r1 d
      | some (idx, r2) =>
        let (d', eid) := d.mkBVar idx
        if eid == notFound32 then .err r2 d'
        else .ok r2 d' (eid ||| (0 : UInt32))
    else if tag == etagSort then
      match r1.readU32 with
      | none => .err r1 d
      | some (li, r2) =>
        let u := getMappedId lmap li
        if u == notFound32 then .err r2 d
        else
          let (d', eid) := d.mkSort u
          if eid == notFound32 then .err r2 d'
          else .ok r2 d' (eid ||| (0 : UInt32))
    else if tag == etagConst then
      match r1.readU32 with
      | none => .err r1 d
      | some (cid, r2) =>
        match r2.readU8 with
        | none => .err r2 d
        | some (nUs, r3) =>
          if nUs == 0 then
            let (d', eid) := d.mkConst0 cid
            if eid == notFound32 then .err r3 d'
            else .ok r3 d' (eid ||| (0 : UInt32))
          else if nUs == 1 then
            match r3.readU32 with
            | none => .err r3 d
            | some (li, r4) =>
              let u := getMappedId lmap li
              if u == notFound32 then .err r4 d
              else
                let (d', eid) := d.mkConst1 cid u
                if eid == notFound32 then .err r4 d'
                else .ok r4 d' (eid ||| (0 : UInt32))
          else
            match WordReader.readLvlRefListLoop lmap nUs.toNat r3 (emptyU32 nUs.toNat) with
            | .err r4 => .err r4 d
            | .ok r4 us =>
              let (d', eid) := d.mkConst cid us
              if eid == notFound32 then .err r4 d'
              else .ok r4 d' (eid ||| (0 : UInt32))
    else if tag == etagApp then
      match r1.readU32 with
      | none => .err r1 d
      | some (fi, r2) =>
        match r2.readU32 with
        | none => .err r2 d
        | some (ai, r3) =>
          let f := getMappedId emap fi
          let a := getMappedId emap ai
          if f == notFound32 || a == notFound32 then .err r3 d
          else
            let (d', eid) := d.mkApp f a
            if eid == notFound32 then .err r3 d'
            else .ok r3 d' (eid ||| (0 : UInt32))
    else decodeLocalExprOneHi emap tag 1 r1 d

def decodeLocalExprsLoop (lmap : Array Nat) :
    Nat → WordReader → DualArena → Array Nat → LocalLoopRes
  | 0, r, d, emap => .ok r d emap
  | n + 1, r, d, emap =>
    match decodeLocalExprOne lmap r d emap with
    | .err r1 d1 => .err r1 d1
    | .ok r1 d1 eid => decodeLocalExprsLoop lmap n r1 d1 (emap.push eid.toNat)

/-- Decode one declaration record into a thread-local `DualArena` overlay (Phase B, returning
monovariant static `LocalDeclRes` so `DualArena` stays 100% packed). -/
def decodeLocalDeclFlat (r : WordReader) (d : DualArena) : LocalDeclRes :=
  match r.readU8 with
  | none => .err d
  | some (kind, r1) =>
    match r1.readU32 with
    | none => .err d
    | some (cid, r2) =>
      if !LevelArena.fitsU31Idx cid.toNat then .err d
      else
        match r2.readU32 with
        | none => .err d
        | some (numLvls, r3) =>
          match r3.readU8 with
          | none => .err d
          | some (hintKind, r4) =>
            match r4.readU32 with
            | none => .err d
            | some (hintHeight, r5) =>
              match r5.readU32 with
              | none => .err d
              | some (numParams, r6) =>
                match r6.readU32 with
                | none => .err d
                | some (numFields, r7) =>
                  match r7.readU32 with
                  | none => .err d
                  | some (rulePrefix, r8) =>
                    match r8.readU8 with
                    | none => .err d
                    | some (flags, r9) =>
                      match r9.readU32 with
                      | none => .err d
                      | some (lvlCount, r10) =>
                        if !Nat.ble (lvlCount.toNat * 9) r10.remaining then .err d
                        else
                          match decodeLocalLevelsLoop numLvls lvlCount.toNat r10 d
                              (envEmptyNat (lvlCount.toNat + 9) lvlCount.toNat) with
                          | .err _ d1 => .err d1
                          | .ok r11 d1 lmap =>
                            match r11.readU32 with
                            | none => .err d1
                            | some (exprCount, r12) =>
                              if !Nat.ble exprCount.toNat r12.remaining then .err d1
                              else
                                match decodeLocalExprsLoop lmap exprCount.toNat r12 d1
                                    (envEmptyNat (exprCount.toNat + 10) exprCount.toNat) with
                                | .err _ d2 => .err d2
                                | .ok r13 d2 emap =>
                                  match r13.readU32 with
                                  | none => .err d2
                                  | some (tyIdx, r14) =>
                                    match r14.readU32 with
                                    | none => .err d2
                                    | some (valIdx, r15) =>
                                      match r15.readU32 with
                                      | none => .err d2
                                      | some (ruleCount, r16) =>
                                        let tyId := getMappedId emap tyIdx
                                        let valId := getMappedId emap valIdx
                                        if tyId == notFound32 || valId == notFound32 ||
                                            !Nat.ble (ruleCount.toNat * 17) r16.remaining then .err d2
                                        else
                                          match decodeRulesLoop emap ruleCount.toNat r16
                                              (emptyRecRules ruleCount.toNat) with
                                          | none => .err d2
                                          | some (rules, r17) =>
                                            let isK := (flags &&& (1 : UInt8)) != 0
                                            let hasProj := (flags &&& (2 : UInt8)) != 0
                                            let isEta := (flags &&& (4 : UInt8)) != 0
                                            let isUnitLike := (flags &&& (8 : UInt8)) != 0
                                            let hasExtra := (flags &&& (16 : UInt8)) != 0
                                            match decodeOptProj lmap emap hasProj r17 with
                                            | none => .err d2
                                            | some (proj, r18) =>
                                              match decodeOptExtraMeta kind lmap hasExtra r18 with
                                              | none => .err d2
                                              | some (etaCtor, resSort, r19) =>
                                                let ce : ConstEntry :=
                                                  { kind, numLvls, typeId := tyId, valueId := valId
                                                    hintKind, hintHeight, numParams, numFields
                                                    rulePrefix, isK, isEta, isUnitLike, etaCtor, resSort
                                                    rules, proj }
                                                .ok r19 d2 { cid, entry := ce }

/-- Option wrapper around `decodeLocalDeclFlat` for host Lean test/benchmark callers. -/
def decodeLocalDecl (r : WordReader) (d : DualArena) : Option (WordReader × DualArena × DecodedDecl) :=
  match decodeLocalDeclFlat r d with
  | .ok r1 d1 decl => some (r1, d1, decl)
  | .err _ => none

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
  let limbs := pushBigNatLimbs 1024 n (envEmptyU32 15)
  let buf1 := pushU16 buf (UInt32.ofNat limbs.size)
  pushU32Array buf1 limbs

def packBytesLoop (bs : Array UInt8) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | n + 1, pos, acc =>
    if Nat.ble bs.size pos then acc
    else
      let b0 := (bs.getD pos 0).toUInt32
      let b1 := (bs.getD (pos + 1) 0).toUInt32
      let b2 := (bs.getD (pos + 2) 0).toUInt32
      let b3 := (bs.getD (pos + 3) 0).toUInt32
      let w := b0 ||| (b1 <<< (8 : UInt32)) ||| (b2 <<< (16 : UInt32)) ||| (b3 <<< (24 : UInt32))
      packBytesLoop bs n (pos + 4) (acc.push w.toNat)

/-- Pack a raw `Array UInt8` buffer into 4-bytes-per-word `Array Nat` for `WordReader`. -/
def packBytesToU32 (bs : Array UInt8) : Array Nat :=
  let nWords := (bs.size + 3) / 4
  packBytesLoop bs nWords 0 (envEmptyNat (nWords + 37) nWords)

end Ix.Experimental.X86
