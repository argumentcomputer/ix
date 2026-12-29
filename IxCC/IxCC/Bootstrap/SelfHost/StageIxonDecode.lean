import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.V3EnvCodec
import IxCC.Ixon.V3.Env
import IxCC.Ixon.V3.Wire
import IxCC.Ixon.Merkle

/-!
# Self-Hosted Compiler Stage 0: Fast Streaming Ixon Authentication & Root Resolution

100% `while`-free, `Std.HashMap`-free, `AddrMap`-free `.ixe` envelope decoder:
- Operates directly on the input `req : ByteArray` with zero full-buffer extraction.
- Authenticates every blob, constant, role binding, and the canonical Merkle root using
  zero-allocation register-only pure 64-byte `B2M16` (`V3EnvCodec.b2m16Slice`).
- Validates every constant in a single streaming zero-AST pass enforcing the exact contract of
  `Ixon.Canonical.deConstant` + `IxCC.Ixon.V3.withinKernelDepth` (wire grammar, telescope
  canonicality, TagN canonicality, universe node budget `65536`, canonical binder section,
  canonical modes, exact EOF, cycle-free sharing DAG, and expanded depth `≤ 2560`).
- Resolves `--root` specifications against §4/§5/§6/§7 metadata using a linear-probing table
  keyed directly by the 64-byte `B2M16` name hash bytes, dropping the ~25 MiB metadata before Stage 1.
- Emits compact `V3EnvCodec.DecodedEnvOut` carrying delta-encoded `ObjSpan`s + one bulk
  `ByteArray.copySlice` of the contiguous authenticated blobs+consts region.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.StageIxonDecode

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.V3EnvCodec

/-! ## Direct-Cursor TagN Readers (Zero `GetState` Allocation) -/

@[inline] private def readLE2 (buf : ByteArray) (pos : Nat) : UInt64 :=
  (buf.get! pos).toUInt64 ||| ((buf.get! (pos + 1)).toUInt64 <<< 8)

@[inline] private def readLE3 (buf : ByteArray) (pos : Nat) : UInt64 :=
  (buf.get! pos).toUInt64 |||
  ((buf.get! (pos + 1)).toUInt64 <<< 8) |||
  ((buf.get! (pos + 2)).toUInt64 <<< 16)

@[inline] private def readLE4 (buf : ByteArray) (pos : Nat) : UInt64 :=
  (buf.get! pos).toUInt64 |||
  ((buf.get! (pos + 1)).toUInt64 <<< 8) |||
  ((buf.get! (pos + 2)).toUInt64 <<< 16) |||
  ((buf.get! (pos + 3)).toUInt64 <<< 24)

@[inline] private def readLE8 (buf : ByteArray) (pos : Nat) : UInt64 :=
  (buf.get! pos).toUInt64 |||
  ((buf.get! (pos + 1)).toUInt64 <<< 8) |||
  ((buf.get! (pos + 2)).toUInt64 <<< 16) |||
  ((buf.get! (pos + 3)).toUInt64 <<< 24) |||
  ((buf.get! (pos + 4)).toUInt64 <<< 32) |||
  ((buf.get! (pos + 5)).toUInt64 <<< 40) |||
  ((buf.get! (pos + 6)).toUInt64 <<< 48) |||
  ((buf.get! (pos + 7)).toUInt64 <<< 56)

private def readTagN0 (buf : ByteArray) (pos endOff : Nat) : Except String (UInt64 × Nat) :=
  if pos ≥ endOff then .error "EOF"
  else
    let b := buf.get! pos
    if b < 128 then .ok (b.toUInt64, pos + 1)
    else if b < 192 then
      if pos + 2 > endOff then .error "EOF"
      else
        let v : UInt64 := (128 : UInt64) + (((b - 128).toUInt64 <<< 8) ||| (buf.get! (pos + 1)).toUInt64)
        .ok (v, pos + 2)
    else if b == 192 then
      if pos + 3 > endOff then .error "EOF"
      else .ok (16512 + readLE2 buf (pos + 1), pos + 3)
    else if b == 193 then
      if pos + 4 > endOff then .error "EOF"
      else .ok (82048 + readLE3 buf (pos + 1), pos + 4)
    else if b == 194 then
      if pos + 5 > endOff then .error "EOF"
      else .ok (16859264 + readLE4 buf (pos + 1), pos + 5)
    else if b == 195 then
      if pos + 9 > endOff then .error "EOF"
      else
        let x := readLE8 buf (pos + 1)
        if x ≤ (18446744069397725055 : UInt64) then .ok (4311826560 + x, pos + 9)
        else .error "TagN value exceeds UInt64"
    else .error "invalid TagN0 code"

private def readTagN2 (buf : ByteArray) (pos endOff : Nat) : Except String (UInt8 × UInt64 × Nat) :=
  if pos ≥ endOff then .error "EOF"
  else
    let b := buf.get! pos
    let flag := b >>> 6
    let p := b &&& 0x3F
    if p < 32 then .ok (flag, p.toUInt64, pos + 1)
    else if p < 48 then
      if pos + 2 > endOff then .error "EOF"
      else
        let v : UInt64 := (32 : UInt64) + (((p - 32).toUInt64 <<< 8) ||| (buf.get! (pos + 1)).toUInt64)
        .ok (flag, v, pos + 2)
    else if p == 48 then
      if pos + 3 > endOff then .error "EOF"
      else .ok (flag, 4128 + readLE2 buf (pos + 1), pos + 3)
    else if p == 49 then
      if pos + 4 > endOff then .error "EOF"
      else .ok (flag, 69664 + readLE3 buf (pos + 1), pos + 4)
    else if p == 50 then
      if pos + 5 > endOff then .error "EOF"
      else .ok (flag, 16846880 + readLE4 buf (pos + 1), pos + 5)
    else if p == 51 then
      if pos + 9 > endOff then .error "EOF"
      else
        let x := readLE8 buf (pos + 1)
        if x ≤ (18446744069397737439 : UInt64) then .ok (flag, 4311814176 + x, pos + 9)
        else .error "TagN value exceeds UInt64"
    else .error "invalid TagN2 code"

private def readTagN4 (buf : ByteArray) (pos endOff : Nat) : Except String (UInt8 × UInt64 × Nat) :=
  if pos ≥ endOff then .error "EOF"
  else
    let b := buf.get! pos
    let flag := b >>> 4
    let p := b &&& 0x0F
    if p < 8 then .ok (flag, p.toUInt64, pos + 1)
    else if p < 12 then
      if pos + 2 > endOff then .error "EOF"
      else
        let v : UInt64 := (8 : UInt64) + (((p - 8).toUInt64 <<< 8) ||| (buf.get! (pos + 1)).toUInt64)
        .ok (flag, v, pos + 2)
    else if p == 12 then
      if pos + 3 > endOff then .error "EOF"
      else .ok (flag, 1032 + readLE2 buf (pos + 1), pos + 3)
    else if p == 13 then
      if pos + 4 > endOff then .error "EOF"
      else .ok (flag, 66568 + readLE3 buf (pos + 1), pos + 4)
    else if p == 14 then
      if pos + 5 > endOff then .error "EOF"
      else .ok (flag, 16843784 + readLE4 buf (pos + 1), pos + 5)
    else
      if pos + 9 > endOff then .error "EOF"
      else
        let x := readLE8 buf (pos + 1)
        if x ≤ (18446744069397740535 : UInt64) then .ok (flag, 4311811080 + x, pos + 9)
        else .error "TagN value exceeds UInt64"

private def skipTagN0Loop (buf : ByteArray) (endOff : Nat) : Nat → Nat → Except String Nat
  | 0, pos => .ok pos
  | rem + 1, pos =>
    match readTagN0 buf pos endOff with
    | .error e => .error e
    | .ok (_, pos1) => skipTagN0Loop buf endOff rem pos1

/-! ## Streaming Zero-AST Canonical Constant & Kernel-Depth Validator -/

private def kDepthLimit : Nat := IxCC.Ixon.V3.kernelDepthLimit
private def kUnivLimit  : Nat := IxCC.Ixon.V3.univNodeLimit

private def pushAppArgs (baseDepth : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, stk => stk
  | rem + 1, i, stk =>
    -- Wire order is: base (depth d+k, kind=1), arg_1 (d+k), arg_2 (d+k-1), ..., arg_k (d+1).
    -- Push LIFO: arg_k (d+1), ..., arg_1 (d+k), then base (d+k, kind=1).
    pushAppArgs baseDepth rem (i + 1) (stk.push ((baseDepth + i) * 4))

private def pushBinderTypes (topDepth : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, stk => stk
  | rem + 1, i, stk =>
    -- Wire order is: t_1 (d+1), t_2 (d+2), ..., t_k (d+k), body (d+k, kind=2/3).
    -- Push LIFO after body: t_k (d+k), ..., t_1 (d+1).
    pushBinderTypes topDepth rem (i + 1) (stk.push ((topDepth - i) * 4))

/-- Validate one Ixon v5 expression in a single zero-AST pass, checking wire grammar,
telescope canonicality, and `LetMode` validity, while computing its non-share local height
and recording `(depth, shareIdx)` occurrences for the sharing-DAG depth check. -/
private def valExprChunk (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array Nat → Nat → Array (Nat × UInt64) →
    Except String (Nat × Array Nat × Nat × Array (Nat × UInt64))
  | 0, pos, stk, maxH, deps => .ok (pos, stk, maxH, deps)
  | fuel + 1, pos, stk, maxH, deps =>
    if stk.isEmpty then .ok (pos, stk, maxH, deps)
    else
      let item := stk.back!
      let stk := stk.pop
      let d := item / 4
      let kind := item % 4
      match readTagN4 buf pos endOff with
      | .error e => .error e
      | .ok (flag, val, pos1) =>
        match flag with
        | 0x0 | 0x1 | 0x5 | 0x6 => -- sort, var, str, nat
          let h := d + 1
          if h > kDepthLimit then .error "ixon-v4: record nests deeper than the kernel reads"
          else valExprChunk buf endOff fuel pos1 stk (if h > maxH then h else maxH) deps
        | 0x2 | 0x3 => -- ref, recur
          let h := d + 1
          if h > kDepthLimit then .error "ixon-v4: record nests deeper than the kernel reads"
          else match readTagN0 buf pos1 endOff with
            | .error e => .error e
            | .ok (_, pos2) =>
              let n := val.toNat
              if n > endOff - pos2 then .error "ixon-v4: ref/rec univ count exceeds input"
              else match skipTagN0Loop buf endOff n pos2 with
                | .error e => .error e
                | .ok pos3 =>
                  valExprChunk buf endOff fuel pos3 stk (if h > maxH then h else maxH) deps
        | 0x4 => -- prj
          if d + 1 ≥ kDepthLimit then .error "ixon-v4: record nests deeper than the kernel reads"
          else match readTagN0 buf pos1 endOff with
            | .error e => .error e
            | .ok (_, pos2) =>
              valExprChunk buf endOff fuel pos2 (stk.push ((d + 1) * 4)) maxH deps
        | 0x7 => -- app telescope
          if kind == 1 then .error "getExpr: non-canonical app base"
          else
            let k := val.toNat
            if k == 0 then .error "getExpr: empty app spine"
            else if k > endOff - pos1 then .error "getExpr: app count exceeds input"
            else if d + k ≥ kDepthLimit then .error "ixon-v4: record nests deeper than the kernel reads"
            else
              let stk := pushAppArgs d k 1 stk
              let stk := stk.push ((d + k) * 4 + 1)
              valExprChunk buf endOff fuel pos1 stk maxH deps
        | 0x8 => -- lam telescope
          if kind == 2 then .error "getExpr: non-canonical lam telescope"
          else
            let k := val.toNat
            if k == 0 then .error "getExpr: Lam with zero binders"
            else if k > endOff - pos1 then .error "getExpr: lam count exceeds input"
            else if d + k ≥ kDepthLimit then .error "ixon-v4: record nests deeper than the kernel reads"
            else
              let stk := stk.push ((d + k) * 4 + 2)
              let stk := pushBinderTypes (d + k) k 0 stk
              valExprChunk buf endOff fuel pos1 stk maxH deps
        | 0x9 => -- all telescope
          if kind == 3 then .error "getExpr: non-canonical all telescope"
          else
            let k := val.toNat
            if k == 0 then .error "getExpr: All with zero binders"
            else if k > endOff - pos1 then .error "getExpr: all count exceeds input"
            else if d + k ≥ kDepthLimit then .error "ixon-v4: record nests deeper than the kernel reads"
            else
              let stk := stk.push ((d + k) * 4 + 3)
              let stk := pushBinderTypes (d + k) k 0 stk
              valExprChunk buf endOff fuel pos1 stk maxH deps
        | 0xA => -- letE
          match _root_.Ixon.LetMode.ofHeader? val with
          | none => .error "getExpr: invalid let header"
          | some _ =>
            if d + 1 ≥ kDepthLimit then .error "ixon-v4: record nests deeper than the kernel reads"
            else
              let e := (d + 1) * 4
              let stk := ((stk.push e).push e).push e
              valExprChunk buf endOff fuel pos1 stk maxH deps
        | 0xB => -- share
          if d ≥ kDepthLimit then .error "ixon-v4: record nests deeper than the kernel reads"
          else valExprChunk buf endOff fuel pos1 stk maxH (deps.push (d, val))
        | _ => .error "getExpr: invalid flag"

private def valExprOuter (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array Nat → Nat → Array (Nat × UInt64) →
    Except String (Nat × Array Nat × Nat × Array (Nat × UInt64))
  | 0, pos, stk, maxH, deps => .ok (pos, stk, maxH, deps)
  | chunks + 1, pos, stk, maxH, deps =>
    if stk.isEmpty then .ok (pos, stk, maxH, deps)
    else match valExprChunk buf endOff 256 pos stk maxH deps with
      | .error e => .error e
      | .ok (pos1, stk1, maxH1, deps1) =>
        if stk1.isEmpty then .ok (pos1, stk1, maxH1, deps1)
        else valExprOuter buf endOff chunks pos1 stk1 maxH1 deps1

private def valExpr (buf : ByteArray) (pos endOff : Nat) (stk : Array Nat)
    (deps : Array (Nat × UInt64)) :
    Except String (Nat × Array Nat × Nat × Array (Nat × UInt64)) :=
  let stk := (stk.shrink 0).push 0
  let fuel := (endOff - pos) * 2 + 16
  match valExprOuter buf endOff (fuel / 256) pos stk 0 deps with
  | .error e => .error e
  | .ok (pos1, stk1, maxH1, deps1) =>
    if stk1.isEmpty then .ok (pos1, stk1, maxH1, deps1)
    else match valExprChunk buf endOff (fuel % 256) pos1 stk1 maxH1 deps1 with
      | .error e => .error e
      | .ok (pos2, stk2, maxH2, deps2) =>
        if stk2.isEmpty then .ok (pos2, stk2, maxH2, deps2)
        else .error "ixon-v4: expr validation fuel exhausted"

private def valFieldModesLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Bool → Except String (Nat × Bool)
  | 0, pos, hasShared => .ok (pos, hasShared)
  | rem + 1, pos, hasShared =>
    if pos ≥ endOff then .error "EOF"
    else
      let b := buf.get! pos
      match _root_.Ixon.FieldMode.ofCode? b with
      | none => .error "invalid field mode"
      | some m =>
        valFieldModesLoop buf endOff rem (pos + 1) (hasShared || m == .shared)

private def valDefinition (buf : ByteArray) (pos endOff : Nat) (stk : Array Nat)
    (deps : Array (Nat × UInt64)) :
    Except String (Nat × Nat × Array Nat × Array (Nat × UInt64)) :=
  if pos ≥ endOff then .error "EOF"
  else
    let flags := buf.get! pos
    let kindBits := (flags >>> 2) &&& 3
    let safeBits := flags &&& 3
    if kindBits > 2 || safeBits > 2 then .error "invalid definition kind/safety"
    else
      let hi := flags >>> 4
      let (pos1, extOk, ext) :=
        if (hi &&& 8) == 8 then
          if pos + 1 < endOff then (pos + 2, true, buf.get! (pos + 1))
          else (pos + 1, false, 0)
        else (pos + 1, true, 0)
      if !extOk then .error "EOF"
      else match _root_.Ixon.DefAsserts.ofCodes? hi ext with
        | none => .error "invalid definition assertions"
        | some asserts =>
          if kindBits == 2 && asserts != {} then
            .error "getConstantCanonical: a theorem with assertions"
          else match readTagN0 buf pos1 endOff with
            | .error e => .error e
            | .ok (lvls, pos2) =>
              match valExpr buf pos2 endOff stk deps with
              | .error e => .error e
              | .ok (pos3, stk1, _, deps1) =>
                match valExpr buf pos3 endOff stk1 deps1 with
                | .error e => .error e
                | .ok (pos4, stk2, _, deps2) =>
                  .ok (pos4, lvls.toNat, stk2, deps2)

private def valRulesLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array Nat → Array (Nat × UInt64) →
    Except String (Nat × Array Nat × Array (Nat × UInt64))
  | 0, pos, stk, deps => .ok (pos, stk, deps)
  | rem + 1, pos, stk, deps =>
    match readTagN0 buf pos endOff with
    | .error e => .error e
    | .ok (_, pos1) =>
      match valExpr buf pos1 endOff stk deps with
      | .error e => .error e
      | .ok (pos2, stk1, _, deps1) =>
        valRulesLoop buf endOff rem pos2 stk1 deps1

private def valRecursor (buf : ByteArray) (pos endOff : Nat) (stk : Array Nat)
    (deps : Array (Nat × UInt64)) :
    Except String (Nat × Nat × Array Nat × Array (Nat × UInt64)) :=
  if pos ≥ endOff then .error "EOF"
  else
    let flags := buf.get! pos
    if flags > 3 then .error "invalid recursor flags"
    else match readTagN0 buf (pos + 1) endOff with
      | .error e => .error e
      | .ok (lvls, pos1) =>
        match skipTagN0Loop buf endOff 4 pos1 with -- params, indices, motives, minors
        | .error e => .error e
        | .ok pos2 =>
          match valExpr buf pos2 endOff stk deps with
          | .error e => .error e
          | .ok (pos3, stk1, _, deps1) =>
            match readTagN0 buf pos3 endOff with
            | .error e => .error e
            | .ok (numRules, pos4) =>
              let nr := numRules.toNat
              if nr > (endOff - pos4) / 2 then .error "recursor rule count exceeds input"
              else match valRulesLoop buf endOff nr pos4 stk1 deps1 with
                | .error e => .error e
                | .ok (pos5, stk2, deps2) => .ok (pos5, lvls.toNat, stk2, deps2)

private def valCtorsLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array Nat → Array (Nat × UInt64) →
    Except String (Nat × Array Nat × Array (Nat × UInt64))
  | 0, pos, stk, deps => .ok (pos, stk, deps)
  | rem + 1, pos, stk, deps =>
    if pos ≥ endOff then .error "EOF"
    else
      let flags := buf.get! pos
      if flags > 3 then .error "invalid constructor flags"
      else match skipTagN0Loop buf endOff 3 (pos + 1) with -- lvls, cidx, params
        | .error e => .error e
        | .ok pos1 =>
          match readTagN0 buf pos1 endOff with -- fields
          | .error e => .error e
          | .ok (fields, pos2) =>
            let afterModes : Except String Nat :=
              if (flags &&& 2) == 2 then
                let nf := fields.toNat
                if nf > endOff - pos2 then .error "constructor fieldModes exceeds input"
                else match valFieldModesLoop buf endOff nf pos2 false with
                  | .error e => .error e
                  | .ok (pos3, hasShared) =>
                    if hasShared then .ok pos3
                    else .error "constructor: listed field modes with no shared field"
              else .ok pos2
            match afterModes with
            | .error e => .error e
            | .ok pos3 =>
              match valExpr buf pos3 endOff stk deps with
              | .error e => .error e
              | .ok (pos4, stk1, _, deps1) =>
                valCtorsLoop buf endOff rem pos4 stk1 deps1

private def valInductive (buf : ByteArray) (pos endOff : Nat) (stk : Array Nat)
    (deps : Array (Nat × UInt64)) :
    Except String (Nat × Nat × Array Nat × Array (Nat × UInt64)) :=
  if pos ≥ endOff then .error "EOF"
  else
    let isU := buf.get! pos
    if isU > 1 then .error "expected Bool (0 or 1)"
    else match readTagN0 buf (pos + 1) endOff with
      | .error e => .error e
      | .ok (lvls, pos1) =>
        match skipTagN0Loop buf endOff 2 pos1 with -- params, indices
        | .error e => .error e
        | .ok pos2 =>
          match valExpr buf pos2 endOff stk deps with
          | .error e => .error e
          | .ok (pos3, stk1, _, deps1) =>
            match readTagN0 buf pos3 endOff with
            | .error e => .error e
            | .ok (numCtors, pos4) =>
              let nc := numCtors.toNat
              if nc > (endOff - pos4) / 6 then .error "inductive ctor count exceeds input"
              else match valCtorsLoop buf endOff nc pos4 stk1 deps1 with
                | .error e => .error e
                | .ok (pos5, stk2, deps2) => .ok (pos5, lvls.toNat, stk2, deps2)

private def valMutsLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Nat → Array Nat → Array (Nat × UInt64) →
    Except String (Nat × Nat × Array Nat × Array (Nat × UInt64))
  | 0, pos, maxLvls, stk, deps => .ok (pos, maxLvls, stk, deps)
  | rem + 1, pos, maxLvls, stk, deps =>
    if pos ≥ endOff then .error "EOF"
    else match buf.get! pos with
      | 0 => match valDefinition buf (pos + 1) endOff stk deps with
        | .error e => .error e
        | .ok (pos1, lv, stk1, deps1) =>
          valMutsLoop buf endOff rem pos1 (if lv > maxLvls then lv else maxLvls) stk1 deps1
      | 1 => match valInductive buf (pos + 1) endOff stk deps with
        | .error e => .error e
        | .ok (pos1, lv, stk1, deps1) =>
          valMutsLoop buf endOff rem pos1 (if lv > maxLvls then lv else maxLvls) stk1 deps1
      | 2 => match valRecursor buf (pos + 1) endOff stk deps with
        | .error e => .error e
        | .ok (pos1, lv, stk1, deps1) =>
          valMutsLoop buf endOff rem pos1 (if lv > maxLvls then lv else maxLvls) stk1 deps1
      | _ => .error "getMutConst: invalid tag"

private def valConstantInfo (buf : ByteArray) (pos endOff : Nat) (stk : Array Nat) :
    Except String (Nat × Bool × Nat × Array Nat × Array (Nat × UInt64)) :=
  match readTagN4 buf pos endOff with
  | .error e => .error e
  | .ok (flag, val, pos1) =>
    if flag == _root_.Ixon.Constant.FLAG_MUTS then
      let n := val.toNat
      if n > endOff - pos1 then .error "getConstantInfo: muts count exceeds input"
      else match valMutsLoop buf endOff n pos1 0 stk #[] with
        | .error e => .error e
        | .ok (pos2, maxLvls, stk1, deps) => .ok (pos2, n > 0, maxLvls, stk1, deps)
    else if flag == _root_.Ixon.Constant.FLAG then
      match val with
      | 0 => -- defn
        match valDefinition buf pos1 endOff stk #[] with
        | .error e => .error e
        | .ok (pos2, lv, stk1, deps) => .ok (pos2, true, lv, stk1, deps)
      | 1 => -- recr
        match valRecursor buf pos1 endOff stk #[] with
        | .error e => .error e
        | .ok (pos2, lv, stk1, deps) => .ok (pos2, true, lv, stk1, deps)
      | 2 => -- axio
        if pos1 ≥ endOff then .error "EOF"
        else if buf.get! pos1 > 1 then .error "expected Bool (0 or 1)"
        else match readTagN0 buf (pos1 + 1) endOff with
          | .error e => .error e
          | .ok (lvls, pos2) =>
            match valExpr buf pos2 endOff stk #[] with
            | .error e => .error e
            | .ok (pos3, stk1, _, deps) => .ok (pos3, true, lvls.toNat, stk1, deps)
      | 3 => -- quot
        if pos1 ≥ endOff then .error "EOF"
        else if buf.get! pos1 > 3 then .error "invalid QuotKind tag"
        else match readTagN0 buf (pos1 + 1) endOff with
          | .error e => .error e
          | .ok (lvls, pos2) =>
            match valExpr buf pos2 endOff stk #[] with
            | .error e => .error e
            | .ok (pos3, stk1, _, deps) => .ok (pos3, true, lvls.toNat, stk1, deps)
      | 4 => -- cPrj
        match skipTagN0Loop buf endOff 2 pos1 with
        | .error e => .error e
        | .ok pos2 =>
          if pos2 + 64 > endOff then .error "EOF"
          else .ok (pos2 + 64, false, 0, stk, #[])
      | 5 | 6 | 7 => -- rPrj, iPrj, dPrj
        match readTagN0 buf pos1 endOff with
        | .error e => .error e
        | .ok (_, pos2) =>
          if pos2 + 64 > endOff then .error "EOF"
          else .ok (pos2 + 64, false, 0, stk, #[])
      | _ => .error "getConstantInfo: invalid variant"
    else .error "getConstantInfo: invalid flag"

private def valSharingLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array Nat → Array Nat → Array (Array (Nat × UInt64)) →
    Except String (Nat × Array Nat × Array Nat × Array (Array (Nat × UInt64)))
  | 0, pos, stk, localHs, edges => .ok (pos, stk, localHs, edges)
  | rem + 1, pos, stk, localHs, edges =>
    match valExpr buf pos endOff stk #[] with
    | .error e => .error e
    | .ok (pos1, stk1, localH, deps) =>
      valSharingLoop buf endOff rem pos1 stk1 (localHs.push localH) (edges.push deps)

private def valUnivLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Nat → Array Bool → Except String (Nat × Nat)
  | 0, _, _, _ => .error "getUniv: recursion budget exhausted"
  | fuel + 1, pos, budget, stk =>
    if stk.isEmpty then .ok (pos, budget)
    else
      let forbidSucc := stk.back!
      let stk := stk.pop
      match readTagN2 buf pos endOff with
      | .error e => .error e
      | .ok (flag, val, pos1) =>
        let charge := if flag == 0 && val != 0 then val.toNat else 1
        if charge > budget then .error "getUnivBounded: expanded-node budget exhausted"
        else
          let rem := budget - charge
          match flag with
          | 0 =>
            if val == 0 then valUnivLoop buf endOff fuel pos1 rem stk
            else if forbidSucc then .error "getConstantCanonical: noncanonical succ chain"
            else valUnivLoop buf endOff fuel pos1 rem (stk.push true)
          | 1 | 2 =>
            if val != 0 then .error "getConstantCanonical: noncanonical max/imax payload"
            else valUnivLoop buf endOff fuel pos1 rem ((stk.push false).push false)
          | _ => valUnivLoop buf endOff fuel pos1 rem stk

private def valUnivsLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Nat → Except String Nat
  | 0, pos, _ => .ok pos
  | rem + 1, pos, budget =>
    match valUnivLoop buf endOff (endOff - pos + 16) pos budget #[false] with
    | .error e => .error e
    | .ok (pos1, budget1) => valUnivsLoop buf endOff rem pos1 budget1

private def valIfAllZeroParams (buf : ByteArray) (endOff maxLvls : Nat) :
    Nat → Nat → Option UInt64 → Except String Nat
  | 0, pos, _ => .ok pos
  | rem + 1, pos, prev =>
    match readTagN0 buf pos endOff with
    | .error e => .error e
    | .ok (p, pos1) =>
      let ascOk := match prev with | none => true | some pr => pr < p
      if !ascOk || p.toNat ≥ maxLvls then
        .error "getConstantCanonical: noncanonical ifAllZero params"
      else valIfAllZeroParams buf endOff maxLvls rem pos1 (some p)

private def valBinderNodesLoop (buf : ByteArray) (endOff maxLvls : Nat) :
    Nat → Nat → Except String Nat
  | 0, pos => .ok pos
  | rem + 1, pos =>
    if pos ≥ endOff then .error "EOF"
    else
      let b := buf.get! pos
      if b == 3 then
        match readTagN0 buf (pos + 1) endOff with
        | .error e => .error e
        | .ok (_, pos1) => valBinderNodesLoop buf endOff maxLvls rem pos1
      else
        match _root_.Ixon.AllMode.ofCode? (b >>> 3) with
        | none => .error "getBinderNode: invalid mode"
        | some _ =>
          match b &&& 7 with
          | 0 | 1 | 4 => valBinderNodesLoop buf endOff maxLvls rem (pos + 1)
          | 2 =>
            match readTagN0 buf (pos + 1) endOff with
            | .error e => .error e
            | .ok (cnt, pos1) =>
              let k := cnt.toNat
              if k == 0 || k > endOff - pos1 then
                .error "getConstantCanonical: invalid ifAllZero param count"
              else match valIfAllZeroParams buf endOff maxLvls k pos1 none with
                | .error e => .error e
                | .ok pos2 => valBinderNodesLoop buf endOff maxLvls rem pos2
          | _ => .error "getBinderNode: invalid tag"

private def blockKeyLt (s1 : Bool) (i1 v1 : UInt64) (s2 : Bool) (i2 v2 : UInt64) : Bool :=
  (!s1 && s2) || (s1 == s2 && (i1 < i2 || (i1 == i2 && v1 < v2)))

private def valBindersLoop (buf : ByteArray) (endOff maxLvls : Nat) :
    Nat → Nat → Bool → Bool → UInt64 → UInt64 → Except String Nat
  | 0, pos, _, _, _, _ => .ok pos
  | rem + 1, pos, hasPrev, prevSh, prevIdx, prevVar =>
    if pos ≥ endOff then .error "EOF"
    else
      let sb := buf.get! pos
      if sb > 1 then .error "expected Bool (0 or 1)"
      else
        let shared := sb == 1
        match readTagN0 buf (pos + 1) endOff with
        | .error e => .error e
        | .ok (index, pos1) =>
          match readTagN0 buf pos1 endOff with
          | .error e => .error e
          | .ok (variant, pos2) =>
            match readTagN0 buf pos2 endOff with
            | .error e => .error e
            | .ok (nnodesU, pos3) =>
              let nnodes := nnodesU.toNat
              if (!shared && variant != 0) || nnodes == 0 || nnodes > endOff - pos3 then
                .error "getConstantCanonical: noncanonical binder block"
              else if hasPrev && !blockKeyLt prevSh prevIdx prevVar shared index variant then
                .error "getConstantCanonical: binder blocks not strictly ascending"
              else match valBinderNodesLoop buf endOff maxLvls nnodes pos3 with
                | .error e => .error e
                | .ok pos4 =>
                  valBindersLoop buf endOff maxLvls rem pos4 true shared index variant

/-- Compute memoized expanded heights for all `sharing` entries via iterative DFS, detecting
any sharing cycle and enforcing `height ≤ kDepthLimit`.
`state[i]`: `0` = unvisited, `1` = active, `h + 2` = memoized height `h`. -/
private def dagFinishEntry (localH : Nat) (edges : Array (Nat × UInt64)) (state : Array Nat) :
    Nat → Nat → Nat → Option Nat
  | 0, _, best => if best > kDepthLimit then none else some best
  | rem + 1, i, best =>
    let (d, target) := edges[i]!
    let t := target.toNat
    let th := if t < state.size then state[t]! - 2 else 1
    let cand := d + th
    if cand > kDepthLimit then none
    else dagFinishEntry localH edges state rem (i + 1) (if cand > best then cand else best)

private def dagPushChildren (edges : Array (Nat × UInt64)) (state : Array Nat) :
    Nat → Nat → Array (Nat × Bool) → Option (Array (Nat × Bool))
  | 0, _, stk => some stk
  | rem + 1, i, stk =>
    let t := (edges[i]!.2).toNat
    if t < state.size then
      let st := state[t]!
      if st == 1 then none -- cycle!
      else if st ≥ 2 then dagPushChildren edges state rem (i + 1) stk
      else dagPushChildren edges state rem (i + 1) (stk.push (t, false))
    else dagPushChildren edges state rem (i + 1) stk

private def dagDfsLoop (localHs : Array Nat) (edges : Array (Array (Nat × UInt64))) :
    Nat → Array Nat → Array (Nat × Bool) → Option (Array Nat)
  | 0, _, _ => none
  | fuel + 1, state, stk =>
    if stk.isEmpty then some state
    else
      let (u, after) := stk.back!
      let stk := stk.pop
      if after then
        let es := edges[u]!
        match dagFinishEntry localHs[u]! es state es.size 0 localHs[u]! with
        | none => none
        | some h => dagDfsLoop localHs edges fuel (state.set! u (h + 2)) stk
      else
        let st := state[u]!
        if st ≥ 2 then dagDfsLoop localHs edges fuel state stk
        else if st == 1 then none
        else
          let state := state.set! u 1
          let es := edges[u]!
          match dagPushChildren es state es.size 0 (stk.push (u, true)) with
          | none => none
          | some stk1 => dagDfsLoop localHs edges fuel state stk1

private def initDagStateLoop (localHs : Array Nat) (edges : Array (Array (Nat × UInt64))) :
    Nat → Nat → Array Nat → Array Nat
  | 0, _, state => state
  | rem + 1, i, state =>
    let st := if (edges[i]!).isEmpty then localHs[i]! + 2 else 0
    initDagStateLoop localHs edges rem (i + 1) (state.push st)

private def checkAllSharingDag (localHs : Array Nat) (edges : Array (Array (Nat × UInt64)))
    (dfsFuel : Nat) :
    Nat → Nat → Array Nat → Option (Array Nat)
  | 0, _, state => some state
  | rem + 1, i, state =>
    if state[i]! ≥ 2 then checkAllSharingDag localHs edges dfsFuel rem (i + 1) state
    else match dagDfsLoop localHs edges dfsFuel state #[(i, false)] with
      | none => none
      | some state1 => checkAllSharingDag localHs edges dfsFuel rem (i + 1) state1

private def sumEdgeCountsLoop (edges : Array (Array (Nat × UInt64))) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc => sumEdgeCountsLoop edges rem (i + 1) (acc + (edges[i]!).size)

private def checkRootDepsLoop (deps : Array (Nat × UInt64)) (state : Array Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    let (d, target) := deps[i]!
    let t := target.toNat
    let th := if t < state.size then state[t]! - 2 else 1
    if d + th > kDepthLimit then false
    else checkRootDepsLoop deps state rem (i + 1)

private def validateConstantFast (buf : ByteArray) (start len : Nat) (stk : Array Nat) :
    Except String (Array Nat) :=
  let endOff := start + len
  match valConstantInfo buf start endOff stk with
  | .error e => .error e
  | .ok (pos1, hasRoots, maxLvls, stk1, rootDeps) =>
    match readTagN0 buf pos1 endOff with
    | .error e => .error e
    | .ok (numSharingU, pos2) =>
      let ns := numSharingU.toNat
      if ns > endOff - pos2 then .error "ixon-v4: sharing count exceeds input"
      else match valSharingLoop buf endOff ns pos2 stk1 (Array.mkEmpty ns) (Array.mkEmpty ns) with
        | .error e => .error e
        | .ok (pos3, stk2, localHs, shareEdges) =>
          match readTagN0 buf pos3 endOff with
          | .error e => .error e
          | .ok (numRefsU, pos4) =>
            let nr := numRefsU.toNat
            if nr > (endOff - pos4) / 64 then .error "ixon-v4: refs count exceeds input"
            else
              let pos5 := pos4 + nr * 64
              match readTagN0 buf pos5 endOff with
              | .error e => .error e
              | .ok (numUnivsU, pos6) =>
                let nu := numUnivsU.toNat
                if nu > endOff - pos6 then .error "ixon-v4: univs count exceeds input"
                else match valUnivsLoop buf endOff nu pos6 kUnivLimit with
                  | .error e => .error e
                  | .ok pos7 =>
                    match readTagN0 buf pos7 endOff with
                    | .error e => .error e
                    | .ok (numBlocksU, pos8) =>
                      let nb := numBlocksU.toNat
                      let bindersRes : Except String Nat :=
                        if !hasRoots then
                          if nb == 0 then .ok pos8
                          else .error "getConstantCanonical: projection with non-empty binders"
                        else if maxLvls ≥ _root_.Ixon.maxLevelCount then
                          .error "getConstantCanonical: level count exceeds maxLevelCount"
                        else if nb > (endOff - pos8) / 4 then
                          .error "ixon-v4: binder block count exceeds input"
                        else valBindersLoop buf endOff maxLvls nb pos8 false false 0 0
                      match bindersRes with
                      | .error e => .error e
                      | .ok pos9 =>
                        if pos9 != endOff then
                          .error s!"trailing bytes: consumed {pos9 - start} of {len}"
                        else
                          let initSt := initDagStateLoop localHs shareEdges ns 0 (Array.mkEmpty ns)
                          let dfsFuel := sumEdgeCountsLoop shareEdges ns 0 0 * 2 + ns * 2 + 32
                          match checkAllSharingDag localHs shareEdges dfsFuel ns 0 initSt with
                          | none => .error "ixon-v4: record nests deeper than the kernel reads (or cyclic sharing)"
                          | some finalSt =>
                            if checkRootDepsLoop rootDeps finalSt rootDeps.size 0 then .ok stk2
                            else .error "ixon-v4: record nests deeper than the kernel reads"

/-! ## Fast Merkle Root over Strictly-Ascending `ObjSpan`s -/

private def reduceLevelLoop (level : Array IxAddr) :
    Nat → Nat → Array IxAddr → Array IxAddr
  | 0, _, acc => acc
  | fuel + 1, idx, acc =>
    if idx < level.size then
      let left := level[idx]!
      let right := if idx + 1 < level.size then level[idx + 1]! else IxCC.Ixon.Merkle.zeroAddress
      reduceLevelLoop level fuel (idx + 2) (acc.push (b2m16NodeHash left right))
    else acc

private def buildTreeLoop : Nat → Array IxAddr → IxAddr
  | 0, level => level[0]?.getD IxCC.Ixon.Merkle.zeroAddress
  | fuel + 1, level =>
    if level.size ≤ 1 then level[0]?.getD IxCC.Ixon.Merkle.zeroAddress
    else buildTreeLoop fuel (reduceLevelLoop level (level.size + 1) 0 (Array.mkEmpty ((level.size + 1) / 2)))

private def mapLeafHashesChunk (buf : ByteArray) (spans : Array ObjSpan) :
    Nat → Nat → Array IxAddr → Array IxAddr
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    mapLeafHashesChunk buf spans rem (i + 1) (acc.push (b2m16LeafHashAt buf spans[i]!.addrOff))

private def mapLeafHashesOuter (buf : ByteArray) (spans : Array ObjSpan) :
    Nat → Nat → Array IxAddr → Array IxAddr
  | 0, _, acc => acc
  | chunks + 1, i, acc =>
    mapLeafHashesOuter buf spans chunks (i + 256) (mapLeafHashesChunk buf spans 256 i acc)

private def mapLeafHashesLoop (buf : ByteArray) (spans : Array ObjSpan)
    (n i : Nat) (acc : Array IxAddr) : Array IxAddr :=
  let chunks := n / 256
  let acc1 := mapLeafHashesOuter buf spans chunks i acc
  mapLeafHashesChunk buf spans (n % 256) (i + chunks * 256) acc1

private def rootFromAscendingSpans (buf : ByteArray) (spans : Array ObjSpan) : IxAddr :=
  if spans.isEmpty then IxCC.Ixon.Merkle.zeroAddress
  else if spans.size == 1 then b2m16LeafHashAt buf spans[0]!.addrOff
  else
    let leaves := mapLeafHashesLoop buf spans spans.size 0 (Array.mkEmpty spans.size)
    buildTreeLoop 64 leaves

/-! ## Fast Envelope Section Readers (Blobs, Consts, Assumptions, Binding, Hints) -/

private def readAssumptionsLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Nat → Except String Nat
  | 0, pos, _ => .ok pos
  | rem + 1, pos, prevOff =>
    if pos + 64 > endOff then .error "ixon-v4: truncated assumption address"
    else if prevOff != 0 && cmpBuf64 buf (prevOff - 1) pos != .lt then
      .error "ixon-v4: addresses must be strictly increasing"
    else readAssumptionsLoop buf endOff rem (pos + 64) (pos + 1)

private def readObjectsChunk (buf : ByteArray) (endOff : Nat) (isConsts : Bool)
    (maxObjectBytes : Nat) :
    Nat → Nat → Array ObjSpan → Array Nat → Except String (Nat × Array ObjSpan × Array Nat)
  | 0, pos, acc, stk => .ok (pos, acc, stk)
  | rem + 1, pos, acc, stk =>
    if pos + 64 > endOff then .error "ixon-v4: truncated address"
    else
      let addrOff := pos
      let ascOk :=
        if acc.isEmpty then true
        else cmpBuf64 buf acc.back!.addrOff addrOff == .lt
      if !ascOk then .error "ixon-v4: addresses must be strictly increasing"
      else match readTagN0 buf (pos + 64) endOff with
        | .error e => .error e
        | .ok (sizeU, dataOff) =>
          let sz := sizeU.toNat
          if sz > maxObjectBytes then .error "ixon-v4: object byte budget exceeded"
          else if dataOff + sz > endOff then .error "ixon-v4: truncated object bytes"
          else if !b2m16SliceMatches buf dataOff sz addrOff then
            .error "ixon-v4: object hash mismatch"
          else if isConsts then
            match validateConstantFast buf dataOff sz stk with
            | .error e => .error e
            | .ok stk1 =>
              readObjectsChunk buf endOff true maxObjectBytes rem (dataOff + sz)
                (acc.push { addrOff, dataOff, dataLen := sz }) stk1
          else
            readObjectsChunk buf endOff false maxObjectBytes rem (dataOff + sz)
              (acc.push { addrOff, dataOff, dataLen := sz }) stk

private def readObjectsOuter (buf : ByteArray) (endOff : Nat) (isConsts : Bool)
    (maxObjectBytes : Nat) :
    Nat → Nat → Array ObjSpan → Array Nat → Except String (Nat × Array ObjSpan × Array Nat)
  | 0, pos, acc, stk => .ok (pos, acc, stk)
  | chunks + 1, pos, acc, stk =>
    match readObjectsChunk buf endOff isConsts maxObjectBytes 256 pos acc stk with
    | .error e => .error e
    | .ok (pos1, acc1, stk1) =>
      readObjectsOuter buf endOff isConsts maxObjectBytes chunks pos1 acc1 stk1

private def readObjectsLoop (buf : ByteArray) (endOff : Nat) (isConsts : Bool)
    (maxObjectBytes n pos : Nat) (acc : Array ObjSpan) (stk : Array Nat) :
    Except String (Nat × Array ObjSpan) :=
  match readObjectsOuter buf endOff isConsts maxObjectBytes (n / 256) pos acc stk with
  | .error e => .error e
  | .ok (pos1, acc1, stk1) =>
    match readObjectsChunk buf endOff isConsts maxObjectBytes (n % 256) pos1 acc1 stk1 with
    | .error e => .error e
    | .ok (pos2, acc2, _) => .ok (pos2, acc2)

private def readHintsCheckChunk (buf : ByteArray) (endOff nConsts : Nat) :
    Nat → Nat → Nat → Except String (Nat × Nat)
  | 0, pos, cursor => .ok (pos, cursor)
  | rem + 1, pos, cursor =>
    match readTagN0 buf pos endOff with
    | .error e => .error e
    | .ok (deltaU, pos1) =>
      let delta := deltaU.toNat
      if delta == 0 then .error "ixon-v4: zero hint delta"
      else
        let index := cursor + delta - 1
        if index ≥ nConsts then .error "ixon-v4: hint index out of range"
        else match readTagN0 buf pos1 endOff with
          | .error e => .error e
          | .ok (hint, pos2) =>
            if hint.toNat > UInt32.size + 1 then .error "ixon-v4: hint height out of range"
            else readHintsCheckChunk buf endOff nConsts rem pos2 (index + 1)

private def readHintsCheckOuter (buf : ByteArray) (endOff nConsts : Nat) :
    Nat → Nat → Nat → Except String (Nat × Nat)
  | 0, pos, cursor => .ok (pos, cursor)
  | chunks + 1, pos, cursor =>
    match readHintsCheckChunk buf endOff nConsts 256 pos cursor with
    | .error e => .error e
    | .ok (pos1, cursor1) => readHintsCheckOuter buf endOff nConsts chunks pos1 cursor1

private def readHintsCheckLoop (buf : ByteArray) (endOff nConsts n pos cursor : Nat) :
    Except String Nat :=
  match readHintsCheckOuter buf endOff nConsts (n / 256) pos cursor with
  | .error e => .error e
  | .ok (pos1, cursor1) =>
    match readHintsCheckChunk buf endOff nConsts (n % 256) pos1 cursor1 with
    | .error e => .error e
    | .ok (pos2, _) => .ok pos2

/-! ## Fast §4/§5/§6/§7 Metadata Parser & Root Resolution (Zero `Std.HashMap`) -/

private inductive RootSpec where
  | byName (name : String)
  | byAddr (addr : IxAddr) (name? : Option String)

private def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHexAddrLoop (b : ByteArray) : Nat → Nat → ByteArray → Option IxAddr
  | 0, _, acc => IxCC.Ixon.Address.ofBytes? acc
  | rem + 1, i, acc =>
    let c1 := Char.ofNat (b.get! i).toNat
    let c2 := Char.ofNat (b.get! (i + 1)).toNat
    match hexDigit? c1, hexDigit? c2 with
    | some d1, some d2 => parseHexAddrLoop b rem (i + 2) (acc.push (d1 * 16 + d2).toUInt8)
    | _, _ => none

private def parseHexAddr? (s : String) : Option IxAddr :=
  let bs := s.toUTF8
  if bs.size != 128 then none
  else parseHexAddrLoop bs 64 0 (ByteArray.emptyWithCapacity 64)

private def parseRootSpec (spec : String) : Except String RootSpec :=
  if spec.isEmpty then .error "empty --root specification"
  else
    let parts := spec.splitOn "="
    match parts with
    | [single] =>
      if single.startsWith "0x" || single.startsWith "0X" then
        .error s!"invalid --root address '{single}': expected 128 hex digits without '0x' prefix"
      else match parseHexAddr? single with
        | some addr => .ok (.byAddr addr none)
        | none => .ok (.byName single)
    | [name, hex] =>
      if name.isEmpty then
        .error s!"invalid --root specification '{spec}': empty root name before '='"
      else match parseHexAddr? hex with
        | some addr => .ok (.byAddr addr (some name))
        | none =>
          .error s!"invalid --root address in '{spec}': expected 128-character hex B2M16 address"
    | _ => .error s!"invalid --root specification '{spec}': multiple '=' separators"

private def parseRootSpecsLoop : List String → List RootSpec → Except String (List RootSpec)
  | [], acc => .ok acc.reverse
  | s :: rest, acc =>
    match parseRootSpec s with
    | .error e => .error e
    | .ok sp => parseRootSpecsLoop rest (sp :: acc)

private def nextPow2Loop (target : Nat) : Nat → Nat → Nat
  | 0, p => p
  | fuel + 1, p => if p ≥ target then p else nextPow2Loop target fuel (p * 2)

@[inline] private def hashAddrOff (buf : ByteArray) (off mask : Nat) : Nat :=
  let b0 := (buf.get! off).toNat
  let b1 := (buf.get! (off + 1)).toNat
  let b2 := (buf.get! (off + 2)).toNat
  (b0 ||| (b1 <<< 8) ||| (b2 <<< 16)) &&& mask

private def htInsertLoop (buf : ByteArray) (mask : Nat) (addrOff val : Nat) :
    Nat → Nat → Array Nat → Array Nat → Array Nat × Array Nat
  | 0, _, keys, vals => (keys, vals)
  | fuel + 1, slot, keys, vals =>
    let k := keys[slot]!
    if k == 0 then
      (keys.set! slot (addrOff + 1), vals.set! slot val)
    else if buf64Eq buf (k - 1) addrOff then
      (keys, vals.set! slot val)
    else
      htInsertLoop buf mask addrOff val fuel ((slot + 1) &&& mask) keys vals

private def htLookupLoop (buf : ByteArray) (mask : Nat) (addrOff : Nat)
    (keys vals : Array Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, slot =>
    let k := keys[slot]!
    if k == 0 then none
    else if buf64Eq buf (k - 1) addrOff then some vals[slot]!
    else htLookupLoop buf mask addrOff keys vals fuel ((slot + 1) &&& mask)

private def natFromSliceLELoop (buf : ByteArray) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | rem + 1, pos, shift, acc =>
    natFromSliceLELoop buf rem (pos + 1) (shift + 8) (acc ||| ((buf.get! pos).toNat <<< shift))

private structure Sec4State where
  pos : Nat
  idx : Nat
  htKeys : Array Nat
  htVals : Array Nat
  parents : Array Nat
  comps : Array String

private def readNamesSec4Chunk (buf : ByteArray) (endOff mask : Nat) :
    Nat → Nat → Nat → Array Nat → Array Nat → Array Nat → Array String →
    Except String Sec4State
  | 0, pos, idx, htKeys, htVals, parents, comps =>
    .ok { pos, idx, htKeys, htVals, parents, comps }
  | rem + 1, pos, idx, htKeys, htVals, parents, comps =>
    if pos + 65 > endOff then .error "closure metadata: §4 truncated name entry"
    else
      let nmAddrOff := pos
      let tag := buf.get! (pos + 64)
      let pos1 := pos + 65
      match tag with
      | 0 =>
        let slot := hashAddrOff buf nmAddrOff mask
        let (htKeys1, htVals1) := htInsertLoop buf mask nmAddrOff idx (mask + 1) slot htKeys htVals
        readNamesSec4Chunk buf endOff mask rem pos1 (idx + 1) htKeys1 htVals1
          (parents.push 0) (comps.push "")
      | 1 =>
        if pos1 + 64 > endOff then .error "closure metadata: §4 truncated parent address"
        else
          let pOff := pos1
          match readTagN0 buf (pos1 + 64) endOff with
          | .error e => .error s!"closure metadata: {e}"
          | .ok (lenU, pos2) =>
            let len := lenU.toNat
            if len > endOff - pos2 then .error "closure metadata: §4 truncated string name"
            else match String.fromUTF8? (sliceBytes buf pos2 (pos2 + len)) with
              | none => .error "closure metadata: §4 invalid UTF-8 name"
              | some s =>
                let pSlot := hashAddrOff buf pOff mask
                let pIdx1 := match htLookupLoop buf mask pOff htKeys htVals (mask + 1) pSlot with
                  | some pi => pi + 1
                  | none => 0
                let slot := hashAddrOff buf nmAddrOff mask
                let (htKeys1, htVals1) := htInsertLoop buf mask nmAddrOff idx (mask + 1) slot htKeys htVals
                readNamesSec4Chunk buf endOff mask rem (pos2 + len) (idx + 1) htKeys1 htVals1
                  (parents.push pIdx1) (comps.push s)
      | 2 =>
        if pos1 + 64 > endOff then .error "closure metadata: §4 truncated parent address"
        else
          let pOff := pos1
          match readTagN0 buf (pos1 + 64) endOff with
          | .error e => .error s!"closure metadata: {e}"
          | .ok (lenU, pos2) =>
            let len := lenU.toNat
            if len > endOff - pos2 then .error "closure metadata: §4 truncated nat name"
            else
              let n := natFromSliceLELoop buf len pos2 0 0
              let pSlot := hashAddrOff buf pOff mask
              let pIdx1 := match htLookupLoop buf mask pOff htKeys htVals (mask + 1) pSlot with
                | some pi => pi + 1
                | none => 0
              let slot := hashAddrOff buf nmAddrOff mask
              let (htKeys1, htVals1) := htInsertLoop buf mask nmAddrOff idx (mask + 1) slot htKeys htVals
              readNamesSec4Chunk buf endOff mask rem (pos2 + len) (idx + 1) htKeys1 htVals1
                (parents.push pIdx1) (comps.push (toString n))
      | t => .error s!"closure metadata: §4 invalid name component tag {t}"

private def readNamesSec4Outer (buf : ByteArray) (endOff mask : Nat) :
    Nat → Sec4State → Except String Sec4State
  | 0, st => .ok st
  | chunks + 1, st =>
    match readNamesSec4Chunk buf endOff mask 256 st.pos st.idx st.htKeys st.htVals
        st.parents st.comps with
    | .error e => .error e
    | .ok st1 => readNamesSec4Outer buf endOff mask chunks st1

private def readNamesSec4Loop (buf : ByteArray) (endOff mask n pos idx : Nat)
    (htKeys htVals parents : Array Nat) (comps : Array String) :
    Except String (Nat × Array Nat × Array String) :=
  let st0 : Sec4State := { pos, idx, htKeys, htVals, parents, comps }
  match readNamesSec4Outer buf endOff mask (n / 256) st0 with
  | .error e => .error e
  | .ok st1 =>
    match readNamesSec4Chunk buf endOff mask (n % 256) st1.pos st1.idx st1.htKeys st1.htVals
        st1.parents st1.comps with
    | .error e => .error e
    | .ok st2 => .ok (st2.pos, st2.parents, st2.comps)

private def bytesSuffixEqLoop (full suf : ByteArray) (off : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if full.get! (off + i) != suf.get! i then false
    else bytesSuffixEqLoop full suf off rem (i + 1)

private def strEndsWithBytes (fullBytes suf : ByteArray) : Bool :=
  if suf.size > fullBytes.size then false
  else if suf.isEmpty then fullBytes.isEmpty
  else
    let off := fullBytes.size - suf.size
    -- Check last byte first (rejects ~96% in one byte load!)
    if fullBytes.get! (fullBytes.size - 1) != suf.get! (suf.size - 1) then false
    else bytesSuffixEqLoop fullBytes suf off (suf.size - 1) 0

private def buildFullNameLoop (parents : Array Nat) (comps : Array String) :
    Nat → Nat → List String → String
  | 0, _, acc => ".".intercalate acc
  | fuel + 1, idx, acc =>
    let c := comps[idx]!
    let p1 := parents[idx]!
    if p1 == 0 then
      if c.isEmpty then ".".intercalate acc
      else ".".intercalate (c :: acc)
    else
      buildFullNameLoop parents comps fuel (p1 - 1) (c :: acc)

private def matchWantedLoop (wantedFull : Array String) (wantedBytes : Array ByteArray)
    (parents : Array Nat) (comps : Array String) (nameIdx : Nat) (compBytes : ByteArray)
    (addr : IxAddr) : Nat → Nat → Array (Option IxAddr) → Array (Option IxAddr)
  | 0, _, matched => matched
  | rem + 1, wi, matched =>
    let wb := wantedBytes[wi]!
    if strEndsWithBytes wb compBytes then
      let full := buildFullNameLoop parents comps 128 nameIdx []
      let matched1 := if full == wantedFull[wi]! then matched.set! wi (some addr) else matched
      matchWantedLoop wantedFull wantedBytes parents comps nameIdx compBytes addr rem (wi + 1) matched1
    else
      matchWantedLoop wantedFull wantedBytes parents comps nameIdx compBytes addr rem (wi + 1) matched

private def readNamedSec5Chunk (buf : ByteArray) (endOff : Nat) (consts : Array ObjSpan)
    (parents : Array Nat) (comps : Array String)
    (wantedFull : Array String) (wantedBytes : Array ByteArray) :
    Nat → Nat → Array (Option IxAddr) → Except String (Nat × Array (Option IxAddr))
  | 0, pos, matched => .ok (pos, matched)
  | rem + 1, pos, matched =>
    match readTagN0 buf pos endOff with
    | .error e => .error s!"closure metadata: {e}"
    | .ok (nameIdxU, pos1) =>
      match readTagN0 buf pos1 endOff with
      | .error e => .error s!"closure metadata: {e}"
      | .ok (constRankU, pos2) =>
        match readTagN0 buf pos2 endOff with -- hint
        | .error e => .error s!"closure metadata: {e}"
        | .ok (_, pos3) =>
          match readTagN0 buf pos3 endOff with -- metaLen
          | .error e => .error s!"closure metadata: {e}"
          | .ok (metaLenU, pos4) =>
            let ml := metaLenU.toNat
            if ml > endOff - pos4 then .error "closure metadata: unexpected EOF while skipping bytes"
            else
              let nameIdx := nameIdxU.toNat
              let constRank := constRankU.toNat
              if nameIdx ≥ comps.size then
                .error s!"closure metadata: §5 out-of-bounds name index {nameIdx} (names: {comps.size})"
              else if constRank ≥ consts.size then
                .error s!"closure metadata: §5 out-of-bounds constant rank {constRank} (consts: {consts.size})"
              else
                let compBytes := comps[nameIdx]!.toUTF8
                let addr := spanAddr buf consts[constRank]!
                let matched1 := matchWantedLoop wantedFull wantedBytes parents comps nameIdx
                  compBytes addr wantedFull.size 0 matched
                readNamedSec5Chunk buf endOff consts parents comps wantedFull wantedBytes
                  rem (pos4 + ml) matched1

private def readNamedSec5Outer (buf : ByteArray) (endOff : Nat) (consts : Array ObjSpan)
    (parents : Array Nat) (comps : Array String)
    (wantedFull : Array String) (wantedBytes : Array ByteArray) :
    Nat → Nat → Array (Option IxAddr) → Except String (Nat × Array (Option IxAddr))
  | 0, pos, matched => .ok (pos, matched)
  | chunks + 1, pos, matched =>
    match readNamedSec5Chunk buf endOff consts parents comps wantedFull wantedBytes
        256 pos matched with
    | .error e => .error e
    | .ok (pos1, matched1) =>
      readNamedSec5Outer buf endOff consts parents comps wantedFull wantedBytes
        chunks pos1 matched1

private def readNamedSec5Loop (buf : ByteArray) (endOff : Nat) (consts : Array ObjSpan)
    (parents : Array Nat) (comps : Array String)
    (wantedFull : Array String) (wantedBytes : Array ByteArray)
    (n pos : Nat) (matched : Array (Option IxAddr)) :
    Except String (Nat × Array (Option IxAddr)) :=
  match readNamedSec5Outer buf endOff consts parents comps wantedFull wantedBytes
      (n / 256) pos matched with
  | .error e => .error e
  | .ok (pos1, matched1) =>
    readNamedSec5Chunk buf endOff consts parents comps wantedFull wantedBytes
      (n % 256) pos1 matched1

/-- Validate §4/§5/§6/§7 metadata and resolve only `wantedFull` names to their constant addresses.
Returns `(hasAnyNamed, matchedAddresses)`. -/
private def resolveWantedInMetadata (buf : ByteArray) (metaStart metaEnd : Nat)
    (consts : Array ObjSpan) (wantedFull : Array String) :
    Except String (Bool × Array (Option IxAddr)) :=
  if metaStart == metaEnd then .ok (false, Array.replicate wantedFull.size none)
  else match readTagN0 buf metaStart metaEnd with
    | .error e => .error s!"closure metadata: {e}"
    | .ok (numNamesU, pos1) =>
      let nn := numNamesU.toNat
      if nn > (metaEnd - pos1) / 65 then .error "closure metadata: §4 name count exceeds input"
      else
        let cap := nextPow2Loop (nn * 2 + 16) 32 16
        let mask := cap - 1
        let htKeys := Array.replicate cap 0
        let htVals := Array.replicate cap 0
        match readNamesSec4Loop buf metaEnd mask nn pos1 0 htKeys htVals
            (Array.mkEmpty nn) (Array.mkEmpty nn) with
        | .error e => .error e
        | .ok (pos2, parents, comps) =>
          match readTagN0 buf pos2 metaEnd with
          | .error e => .error s!"closure metadata: {e}"
          | .ok (numNamedU, pos3) =>
            let nnd := numNamedU.toNat
            if nnd > (metaEnd - pos3) / 4 then .error "closure metadata: §5 named count exceeds input"
            else
              let wantedBytes := wantedFull.map String.toUTF8
              match readNamedSec5Loop buf metaEnd consts parents comps wantedFull wantedBytes
                  nnd pos3 (Array.replicate wantedFull.size none) with
              | .error e => .error e
              | .ok (pos4, matched) =>
                let tailOk : Except String Unit :=
                  if pos4 < metaEnd then
                    match readTagN0 buf pos4 metaEnd with
                    | .error e => .error s!"closure metadata: {e}"
                    | .ok (numCommsU, pos5) =>
                      let nc := numCommsU.toNat
                      if nc > (metaEnd - pos5) / 192 then
                        .error "closure metadata: §6 comms count exceeds input"
                      else
                        let pos6 := pos5 + nc * 192
                        if pos6 < metaEnd then
                          match readTagN4 buf pos6 metaEnd with
                          | .error e => .error s!"closure metadata: {e}"
                          | .ok (flag, val, pos7) =>
                            if flag != 0xE || val != 24 then
                              .error s!"closure metadata: unexpected trailing bytes after §6 comms ({metaEnd - pos6} remaining)"
                            else match readTagN0 buf pos7 metaEnd with
                              | .error e => .error s!"closure metadata: {e}"
                              | .ok (pLenU, pos8) =>
                                let pl := pLenU.toNat
                                if pl > metaEnd - pos8 then
                                  .error "closure metadata: truncated §7 section"
                                else if pos8 + pl != metaEnd then
                                  .error s!"closure metadata: unexpected trailing bytes after §7 section ({metaEnd - (pos8 + pl)} remaining)"
                                else .ok ()
                        else .ok ()
                  else .ok ()
                match tailOk with
                | .error e => .error e
                | .ok () => .ok (nnd > 0, matched)

private def collectWantedNames : List RootSpec → Array String → Array String
  | [], acc => acc
  | .byName nm :: rest, acc =>
    if acc.contains nm then collectWantedNames rest acc
    else collectWantedNames rest (acc.push nm)
  | .byAddr _ _ :: rest, acc => collectWantedNames rest acc

private def findWantedAddr (wanted : Array String) (matched : Array (Option IxAddr))
    (name : String) : Nat → Nat → Option IxAddr
  | 0, _ => none
  | rem + 1, i =>
    if wanted[i]! == name then matched[i]!
    else findWantedAddr wanted matched name rem (i + 1)

private def resolveSpecsLoop (buf : ByteArray) (consts : Array ObjSpan)
    (hasNamed : Bool) (wanted : Array String) (matched : Array (Option IxAddr)) :
    List RootSpec → Array String → Array (IxAddr × Option String) →
    Except String (Array (IxAddr × Option String))
  | [], _, out => .ok out
  | spec :: rest, usedNames, out =>
    let i := out.size
    let resolved : Except String (IxAddr × Option String) :=
      match spec with
      | .byAddr addr name? =>
        if (findSpanIdx buf consts addr).isSome then .ok (addr, name?)
        else .error s!"root address {addr} is not present in closure"
      | .byName name =>
        if !hasNamed then
          .error s!"anonymous .ixe closure has no name table; cannot resolve '--root {name}' by name (pass --root <128-hex-addr> or --root <NAME>=<128-hex-addr>)"
        else match findWantedAddr wanted matched name wanted.size 0 with
          | some addr =>
            if (findSpanIdx buf consts addr).isSome then .ok (addr, some name)
            else .error s!"root '{name}' ({addr}) is not present in closure"
          | none =>
            .error s!"no root named '{name}' in closure metadata (pass a valid constant name or 128-hex address)"
    match resolved with
    | .error e => .error e
    | .ok (addr, name?) =>
      let effective := name?.getD s!"root{i}"
      if usedNames.contains effective then .error s!"root {effective} is named twice"
      else resolveSpecsLoop buf consts hasNamed wanted matched rest
        (usedNames.push effective) (out.push (addr, name?))

private def resolveRootsFast (buf : ByteArray) (metaStart metaEnd : Nat)
    (consts : Array ObjSpan) (main? : Option IxAddr) (specs : List String) :
    Except String (Array (IxAddr × Option String)) :=
  match parseRootSpecsLoop specs [] with
  | .error e => .error e
  | .ok parsed =>
    let wanted :=
      if parsed.isEmpty then #["entry"]
      else collectWantedNames parsed #[]
    let needNamed := parsed.isEmpty || !wanted.isEmpty
    let metaRes : Except String (Bool × Array (Option IxAddr)) :=
      if needNamed then resolveWantedInMetadata buf metaStart metaEnd consts wanted
      else .ok (false, #[])
    match metaRes with
    | .error e => .error e
    | .ok (hasNamed, matched) =>
      if parsed.isEmpty then
        match matched[0]? with
        | some (some addr) =>
          if (findSpanIdx buf consts addr).isSome then .ok #[(addr, some "entry")]
          else .error s!"default root 'entry' ({addr}) is not present in closure"
        | _ =>
          match main? with
          | some addr =>
            if (findSpanIdx buf consts addr).isSome then .ok #[(addr, some "main")]
            else .error s!"default main root ({addr}) is not present in closure"
          | none =>
            if !hasNamed then
              .error "no --root given: anonymous .ixe has no name table or main (pass --root <128-hex-addr> or --root <NAME>=<128-hex-addr>, or supply --equations)"
            else
              .error "no --root given and no 'entry' constant found in closure metadata (pass --root <NAME> or --root <NAME>=<128-hex-addr>)"
      else
        resolveSpecsLoop buf consts hasNamed wanted matched parsed #[] #[]

/-! ## Request Framing & Entry Point -/

private def parseStringsLoop (b : ByteArray) :
    Nat → Nat → List String → Except String (List String × Nat)
  | 0, off, acc => .ok (acc.reverse, off)
  | n + 1, off, acc =>
    match readU16LE b off with
    | none => .error "truncated root string length"
    | some len =>
      let off1 := off + 2
      if off1 + len > b.size then .error "truncated root string bytes"
      else match String.fromUTF8? (sliceBytes b off1 (off1 + len)) with
        | none => .error "invalid UTF-8 in root string"
        | some s => parseStringsLoop b n (off1 + len) (s :: acc)

private def decodeAndAuthEnv (req : ByteArray) (ixeStart ixeEnd : Nat)
    (maxEntries : Nat := 200000) (maxObjectBytes : Nat := 1024 * 1024) :
    Except String (Option IxAddr × Option IxCC.Ixon.V3.Binding × Array ObjSpan × Array ObjSpan × Nat × Nat × Nat) :=
  match readTagN4 req ixeStart ixeEnd with
  | .error e => .error e
  | .ok (flag, ver, pos1) =>
    if flag != 0xE || (ver != IxCC.Ixon.V3.envVersion && ver != IxCC.Ixon.V3.boundEnvVersion) then
      .error "ixon-v4: expected environment format 4 (unbound) or 5 (role-bound)"
    else if pos1 + 65 > ixeEnd then .error "ixon-v4: truncated header"
    else
      let rootOff := pos1
      let mainTag := req.get! (pos1 + 64)
      let mainRes : Except String (Option IxAddr × Nat) :=
        match mainTag with
        | 0 => .ok (none, pos1 + 65)
        | 1 =>
          if pos1 + 129 > ixeEnd then .error "ixon-v4: truncated main address"
          else match IxCC.Ixon.Address.ofBytes? (sliceBytes req (pos1 + 65) (pos1 + 129)) with
            | some a => .ok (some a, pos1 + 129)
            | none => .error "ixon-v4: bad main address"
        | _ => .error "ixon-v4: invalid optional address"
      match mainRes with
      | .error e => .error e
      | .ok (main?, pos2) =>
        match readTagN0 req pos2 ixeEnd with
        | .error e => .error e
        | .ok (nAssumpU, pos3) =>
          let nAssump := nAssumpU.toNat
          if nAssump > maxEntries || nAssump > (ixeEnd - pos3) / 64 then
            .error "ixon-v4: count exceeds input or entry budget"
          else match readAssumptionsLoop req ixeEnd nAssump pos3 0 with
            | .error e => .error e
            | .ok pos4 =>
              let bindRes : Except String (Option IxCC.Ixon.V3.Binding × Nat) :=
                if ver == IxCC.Ixon.V3.boundEnvVersion then
                  if pos4 + 64 > ixeEnd then .error "ixon-v4: truncated binding address"
                  else match readTagN0 req (pos4 + 64) ixeEnd with
                    | .error e => .error e
                    | .ok (bSizeU, pos5) =>
                      let bSize := bSizeU.toNat
                      if bSize > IxCC.Ixon.V3.Binding.maxBytes then
                        .error "role binding: the section exceeds the format's size"
                      else if pos5 + bSize > ixeEnd then
                        .error "role binding: truncated section bytes"
                      else if !b2m16SliceMatches req pos5 bSize pos4 then
                        .error "role binding: the section's bytes do not hash to its address"
                      else match IxCC.Ixon.Address.ofBytes? (sliceBytes req pos4 (pos4 + 64)) with
                        | none => .error "role binding: bad address"
                        | some bAddr =>
                          .ok (some { address := bAddr, bytes := sliceBytes req pos5 (pos5 + bSize) },
                               pos5 + bSize)
                else .ok (none, pos4)
              match bindRes with
              | .error e => .error e
              | .ok (binding, pos5) =>
                match readTagN0 req pos5 ixeEnd with
                | .error e => .error e
                | .ok (nBlobsU, blobsStart) =>
                  let nBlobs := nBlobsU.toNat
                  if nBlobs > maxEntries || nBlobs > (ixeEnd - blobsStart) / 65 then
                    .error "ixon-v4: count exceeds input or entry budget"
                  else match readObjectsLoop req ixeEnd false maxObjectBytes nBlobs blobsStart
                      (Array.mkEmpty nBlobs) #[] with
                    | .error e => .error e
                    | .ok (pos6, blobs) =>
                      match readTagN0 req pos6 ixeEnd with
                      | .error e => .error e
                      | .ok (nConstsU, constsStart) =>
                        let nConsts := nConstsU.toNat
                        if nConsts > maxEntries || nConsts > (ixeEnd - constsStart) / 65 then
                          .error "ixon-v4: count exceeds input or entry budget"
                        else match readObjectsLoop req ixeEnd true maxObjectBytes nConsts constsStart
                            (Array.mkEmpty nConsts) (Array.mkEmpty 256) with
                          | .error e => .error e
                          | .ok (constsEnd, consts) =>
                            let merkleRoot := rootFromAscendingSpans req consts
                            if !addrEqAt req rootOff merkleRoot then
                              .error "ixon-v4: constant root mismatch"
                            else
                              let mainOk := match main? with
                                | none => true
                                | some a => (findSpanIdx req consts a).isSome
                              if !mainOk then .error "ixon-v4: main is absent from constants"
                              else match readTagN0 req constsEnd ixeEnd with
                                | .error e => .error e
                                | .ok (nHintsU, pos7) =>
                                  let nHints := nHintsU.toNat
                                  if nHints > consts.size || nHints > (ixeEnd - pos7) / 2 then
                                    .error "ixon-v4: count exceeds input or entry budget"
                                  else match readHintsCheckLoop req ixeEnd consts.size nHints pos7 0 with
                                    | .error e => .error e
                                    | .ok metaStart =>
                                      .ok (main?, binding, blobs, consts, blobsStart, constsEnd, metaStart)

def stageIxonDecodeRun (req : ByteArray) : ByteArray :=
  if req.size < 8 then encodeError 2 "request too short"
  else
    let cmd := req.get! 0
    let flags := req.get! 1
    if cmd > 4 then encodeError 2 s!"unknown command id {cmd}"
    else match readU16LE req 2 with
      | none => encodeError 2 "truncated root count"
      | some numRoots =>
        match parseStringsLoop req numRoots 4 [] with
        | .error e => encodeError 2 e
        | .ok (roots, off1) =>
          match readU32LE req off1 with
          | none => encodeError 2 "truncated .ixe length"
          | some ixeLen =>
            let off2 := off1 + 4
            if off2 + ixeLen > req.size then encodeError 2 "truncated .ixe payload"
            else if ixeLen > 256 * 1024 * 1024 then
              encodeError 1 "ixon-v4: environment byte budget exceeded"
            else
              let ixeEnd := off2 + ixeLen
              let packTail := if ixeEnd < req.size then sliceBytes req ixeEnd req.size else ByteArray.empty
              match decodeAndAuthEnv req off2 ixeEnd 400000 (4 * 1024 * 1024) with
              | .error e => encodeError 1 e
              | .ok (main?, binding, blobs, consts, blobsStart, constsEnd, metaStart) =>
                match resolveRootsFast req metaStart ixeEnd consts main? roots with
                | .error e => encodeError 1 e
                | .ok resolvedRoots =>
                  let out : DecodedEnvOut :=
                    { cmd, flags, packTail, resolvedRoots, binding, blobs, consts,
                      rawData := req, rawOff := blobsStart, rawLen := constsEnd - blobsStart }
                  let payload := encodeDecodedEnvOut out
                  encodeResponse 0 s!"ixonDecode: consts={consts.size} wire={payload.size}B" payload

end IxCC.Bootstrap.SelfHost.StageIxonDecode
