import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.V3EnvCodec
import IxOS.SelfHost.HintsCodec
import IxOS.SelfHost.SrcCodec
import IxCC.Src.Syntax
import IxCC.Src.Pinned
import IxCC.Src.Sort
import IxCC.Ixon.V3.Wire
import IxCC.Ixon.V3.Support
import IxCK.Ixon.WireCheck

/-!
# Self-Hosted Compiler Stage 2: Fast First-Order Zero-`AddrMap` Constant Reading (`HintsOut` → `IngressOut`)

100% `AddrMap`-free, `Std.HashMap`-free, `while`-free, `do`-free, closure-free Stage 2:
- Decodes `HintsOut` zero-copy (`rawData`, sorted `blobs` & `consts` `ObjSpan` tables).
- Reaches constants using flat `constIdx`-indexed arrays (`O(1)` lookup/update) and `O(log N)`
  binary search (`findSpanIdx`), collecting records directly in ascending address order (no final sort).
- Decodes reached constants directly from `(rawData, dataOff, dataLen)` via an explicit-stack
  first-order expression reader (zero `extract`, zero `EStateM`, zero `serConstant` re-serialization,
  zero higher-order callbacks).
- Runs an `O(B)` first-order `bindersCompleteFast` check ONCE per reached constant (replacing
  the `O(B^2)` nested loop called twice in `Ingress.decodeRead` + `Ingress.readConsts`).
- Converts `_root_.Ixon.Constant` directly to `Src.Program` (no `V4.constantOfIx` intermediate
  copy), pre-resolving `c.refs` and `c.univs` once per constant, using `O(log B)` `findBlockFast`,
  lazy memoized `ShareTable` expansion (never expanding theorem proofs), and `O(log N)` `Known`
  resolution instead of 24 linear scans.
- Outputs 100% bit-for-bit identical `SrcCodec.IngressOut` bytes for `StageNatLibCheck`.
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageReadConsts

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.V3EnvCodec
open IxOS.SelfHost.HintsCodec
open IxOS.SelfHost.SrcCodec
open IxCC.Src (CId CRef Term STerm Shared Decl Rule ConstEntry Program Known Pins Width
  PrimOp PropWhen Rel Mode Binder NatMap NatSet msort maxTermDepth)

/-! ## Direct-Cursor First-Order Bounded Constant Decoder (Zero `extract`, Zero `EStateM`) -/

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
      else .ok ((128 : UInt64) + (((b - 128).toUInt64 <<< 8) ||| (buf.get! (pos + 1)).toUInt64), pos + 2)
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
      else .ok (flag, (32 : UInt64) + (((p - 32).toUInt64 <<< 8) ||| (buf.get! (pos + 1)).toUInt64), pos + 2)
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
      else .ok (flag, (8 : UInt64) + (((p - 8).toUInt64 <<< 8) ||| (buf.get! (pos + 1)).toUInt64), pos + 2)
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

private def readTagN0Array (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array UInt64 → Except String (Array UInt64 × Nat)
  | 0, pos, acc => .ok (acc, pos)
  | rem + 1, pos, acc =>
    match readTagN0 buf pos endOff with
    | .error e => .error e
    | .ok (v, pos1) => readTagN0Array buf endOff rem pos1 (acc.push v)

private def foldLamBinders : List _root_.Ixon.Expr → _root_.Ixon.Expr → _root_.Ixon.Expr
  | [], body => body
  | ty :: rest, body => .lam ty (foldLamBinders rest body)

private def foldAllBinders : List _root_.Ixon.Expr → _root_.Ixon.Expr → _root_.Ixon.Expr
  | [], body => body
  | ty :: rest, body => .all ty (foldAllBinders rest body)

private def popBindersRev : Nat → Array _root_.Ixon.Expr → List _root_.Ixon.Expr →
    List _root_.Ixon.Expr × Array _root_.Ixon.Expr
  | 0, vals, acc => (acc, vals)
  | rem + 1, vals, acc =>
    popBindersRev rem vals.pop (vals.back! :: acc)

private inductive REOp where
  | read
  | appBase (k : Nat)
  | appArg (rem : Nat)
  | lamRest (rem k : Nat)
  | lamEnd (k : Nat)
  | allRest (rem k : Nat)
  | allEnd (k : Nat)
  | prjEnd (tyIdx field : UInt64)
  | letEnd (nonDep : Bool) (mode : _root_.Ixon.LetMode)
  deriving Inhabited

private def readExprLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array REOp → Array _root_.Ixon.Expr → Except String (_root_.Ixon.Expr × Nat)
  | 0, _, _, _ => .error "getExpr: recursion budget exhausted"
  | fuel + 1, pos, stk, vals =>
    if stk.isEmpty then
      if vals.size == 1 then .ok (vals[0]!, pos) else .error "getExpr: stack mismatch"
    else
      let op := stk.back!
      let stk := stk.pop
      match op with
      | .read =>
        match readTagN4 buf pos endOff with
        | .error e => .error e
        | .ok (flag, val, pos1) =>
          match flag with
          | 0x0 => readExprLoop buf endOff fuel pos1 stk (vals.push (.sort val))
          | 0x1 => readExprLoop buf endOff fuel pos1 stk (vals.push (.var val))
          | 0x2 =>
            match readTagN0 buf pos1 endOff with
            | .error e => .error e
            | .ok (refIdx, pos2) =>
              let k := val.toNat
              if k > endOff - pos2 then .error "getExpr: ref univ count exceeds input"
              else match readTagN0Array buf endOff k pos2 (Array.mkEmpty k) with
                | .error e => .error e
                | .ok (us, pos3) => readExprLoop buf endOff fuel pos3 stk (vals.push (.ref refIdx us))
          | 0x3 =>
            match readTagN0 buf pos1 endOff with
            | .error e => .error e
            | .ok (recIdx, pos2) =>
              let k := val.toNat
              if k > endOff - pos2 then .error "getExpr: rec univ count exceeds input"
              else match readTagN0Array buf endOff k pos2 (Array.mkEmpty k) with
                | .error e => .error e
                | .ok (us, pos3) => readExprLoop buf endOff fuel pos3 stk (vals.push (.recur recIdx us))
          | 0x4 =>
            match readTagN0 buf pos1 endOff with
            | .error e => .error e
            | .ok (tyIdx, pos2) =>
              readExprLoop buf endOff fuel pos2 ((stk.push (.prjEnd tyIdx val)).push .read) vals
          | 0x5 => readExprLoop buf endOff fuel pos1 stk (vals.push (.str val))
          | 0x6 => readExprLoop buf endOff fuel pos1 stk (vals.push (.nat val))
          | 0x7 =>
            let k := val.toNat
            if k == 0 then .error "getExpr: empty app spine"
            else if k > endOff - pos1 then .error "getExpr: app count exceeds input"
            else readExprLoop buf endOff fuel pos1 ((stk.push (.appBase k)).push .read) vals
          | 0x8 =>
            let k := val.toNat
            if k == 0 then .error "getExpr: Lam with zero binders"
            else if k > endOff - pos1 then .error "getExpr: lam count exceeds input"
            else readExprLoop buf endOff fuel pos1 ((stk.push (.lamRest (k - 1) k)).push .read) vals
          | 0x9 =>
            let k := val.toNat
            if k == 0 then .error "getExpr: All with zero binders"
            else if k > endOff - pos1 then .error "getExpr: all count exceeds input"
            else readExprLoop buf endOff fuel pos1 ((stk.push (.allRest (k - 1) k)).push .read) vals
          | 0xA =>
            match _root_.Ixon.LetMode.ofHeader? val with
            | none => .error "getExpr: invalid let header"
            | some (nonDep, mode) =>
              readExprLoop buf endOff fuel pos1
                ((((stk.push (.letEnd nonDep mode)).push .read).push .read).push .read) vals
          | 0xB => readExprLoop buf endOff fuel pos1 stk (vals.push (.share val))
          | f => .error s!"getExpr: invalid flag {f}"
      | .appBase k =>
        match vals.back! with
        | .app .. => .error "getExpr: non-canonical app base"
        | _ => readExprLoop buf endOff fuel pos ((stk.push (.appArg (k - 1))).push .read) vals
      | .appArg rem =>
        let arg := vals.back!; let vals1 := vals.pop
        let fn := vals1.back!; let vals2 := vals1.pop.push (.app fn arg)
        if rem == 0 then readExprLoop buf endOff fuel pos stk vals2
        else readExprLoop buf endOff fuel pos ((stk.push (.appArg (rem - 1))).push .read) vals2
      | .lamRest rem k =>
        if rem == 0 then readExprLoop buf endOff fuel pos ((stk.push (.lamEnd k)).push .read) vals
        else readExprLoop buf endOff fuel pos ((stk.push (.lamRest (rem - 1) k)).push .read) vals
      | .lamEnd k =>
        let body := vals.back!
        match body with
        | .lam .. => .error "getExpr: non-canonical lam telescope"
        | _ =>
          let (bs, vals1) := popBindersRev k vals.pop []
          readExprLoop buf endOff fuel pos stk (vals1.push (foldLamBinders bs body))
      | .allRest rem k =>
        if rem == 0 then readExprLoop buf endOff fuel pos ((stk.push (.allEnd k)).push .read) vals
        else readExprLoop buf endOff fuel pos ((stk.push (.allRest (rem - 1) k)).push .read) vals
      | .allEnd k =>
        let body := vals.back!
        match body with
        | .all .. => .error "getExpr: non-canonical all telescope"
        | _ =>
          let (bs, vals1) := popBindersRev k vals.pop []
          readExprLoop buf endOff fuel pos stk (vals1.push (foldAllBinders bs body))
      | .prjEnd tyIdx field =>
        let v := vals.back!
        readExprLoop buf endOff fuel pos stk (vals.pop.push (.prj tyIdx field v))
      | .letEnd nonDep mode =>
        let b := vals.back!; let vals1 := vals.pop
        let v := vals1.back!; let vals2 := vals1.pop
        let ty := vals2.back!; let vals3 := vals2.pop
        readExprLoop buf endOff fuel pos stk (vals3.push (.letE nonDep mode ty v b))

private def readExprAt (buf : ByteArray) (pos endOff : Nat) :
    Except String (_root_.Ixon.Expr × Nat) :=
  readExprLoop buf endOff ((endOff - pos) * 4 + 32) pos #[.read] #[]

private def readAddr64At (buf : ByteArray) (pos endOff : Nat) :
    Except String (IxAddr × Nat) :=
  if pos + 64 > endOff then .error "EOF"
  else match IxCC.Ixon.Address.ofBytes? (buf.extract pos (pos + 64)) with
    | some a => .ok (a, pos + 64)
    | none => .error "bad address"

private def readDefAt (buf : ByteArray) (pos endOff : Nat) :
    Except String (_root_.Ixon.Definition × Nat) :=
  if pos ≥ endOff then .error "EOF"
  else
    let flags := buf.get! pos
    let kindBits := (flags >>> 2) &&& 3
    let safeBits := flags &&& 3
    if kindBits > 2 || safeBits > 2 then .error "invalid definition kind/safety"
    else
      let hi := flags >>> 4
      let extRes : Except String (UInt8 × Nat) :=
        if (hi &&& 8) == 8 then
          if pos + 1 < endOff then .ok (buf.get! (pos + 1), pos + 2) else .error "EOF"
        else .ok (0, pos + 1)
      match extRes with
      | .error e => .error e
      | .ok (ext, pos1) =>
        match _root_.Ixon.DefAsserts.ofCodes? hi ext with
        | none => .error "invalid definition assertions"
        | some asserts =>
          let kind : _root_.Ix.DefKind :=
            match kindBits with | 0 => .defn | 1 => .opaq | _ => .thm
          let safety : _root_.Ix.DefinitionSafety :=
            match safeBits with | 0 => .unsaf | 1 => .safe | _ => .part
          match readTagN0 buf pos1 endOff with
          | .error e => .error e
          | .ok (lvls, pos2) =>
            match readExprAt buf pos2 endOff with
            | .error e => .error e
            | .ok (typ, pos3) =>
              match readExprAt buf pos3 endOff with
              | .error e => .error e
              | .ok (val, pos4) => .ok (⟨kind, safety, asserts, lvls, typ, val⟩, pos4)

private def readRulesLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array _root_.Ixon.RecursorRule → Except String (Array _root_.Ixon.RecursorRule × Nat)
  | 0, pos, acc => .ok (acc, pos)
  | rem + 1, pos, acc =>
    match readTagN0 buf pos endOff with
    | .error e => .error e
    | .ok (fields, pos1) =>
      match readExprAt buf pos1 endOff with
      | .error e => .error e
      | .ok (rhs, pos2) => readRulesLoop buf endOff rem pos2 (acc.push ⟨fields, rhs⟩)

private def readRecrAt (buf : ByteArray) (pos endOff : Nat) :
    Except String (_root_.Ixon.Recursor × Nat) :=
  if pos ≥ endOff then .error "EOF"
  else
    let flags := buf.get! pos
    if flags > 3 then .error "invalid recursor flags"
    else
      let k := (flags &&& 1) != 0
      let isUnsafe := (flags &&& 2) != 0
      match readTagN0 buf (pos + 1) endOff with
      | .error e => .error e | .ok (lvls, p1) => match readTagN0 buf p1 endOff with
      | .error e => .error e | .ok (params, p2) => match readTagN0 buf p2 endOff with
      | .error e => .error e | .ok (indices, p3) => match readTagN0 buf p3 endOff with
      | .error e => .error e | .ok (motives, p4) => match readTagN0 buf p4 endOff with
      | .error e => .error e | .ok (minors, p5) => match readExprAt buf p5 endOff with
      | .error e => .error e | .ok (typ, p6) => match readTagN0 buf p6 endOff with
      | .error e => .error e | .ok (nrU, p7) =>
        let nr := nrU.toNat
        if nr > (endOff - p7) / 2 then .error "recursor rule count exceeds input"
        else match readRulesLoop buf endOff nr p7 (Array.mkEmpty nr) with
          | .error e => .error e
          | .ok (rules, p8) =>
            .ok (⟨k, isUnsafe, lvls, params, indices, motives, minors, typ, rules⟩, p8)

private def readFieldModesLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array _root_.Ixon.FieldMode → Except String (Array _root_.Ixon.FieldMode × Nat)
  | 0, pos, acc => .ok (acc, pos)
  | rem + 1, pos, acc =>
    if pos ≥ endOff then .error "EOF"
    else match _root_.Ixon.FieldMode.ofCode? (buf.get! pos) with
      | none => .error "invalid field mode"
      | some m => readFieldModesLoop buf endOff rem (pos + 1) (acc.push m)

private def readCtorsLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array _root_.Ixon.Constructor → Except String (Array _root_.Ixon.Constructor × Nat)
  | 0, pos, acc => .ok (acc, pos)
  | rem + 1, pos, acc =>
    if pos ≥ endOff then .error "EOF"
    else
      let flags := buf.get! pos
      if flags > 3 then .error "invalid constructor flags"
      else
        let isUnsafe := (flags &&& 1) == 1
        match readTagN0 buf (pos + 1) endOff with
        | .error e => .error e | .ok (lvls, p1) => match readTagN0 buf p1 endOff with
        | .error e => .error e | .ok (cidx, p2) => match readTagN0 buf p2 endOff with
        | .error e => .error e | .ok (params, p3) => match readTagN0 buf p3 endOff with
        | .error e => .error e | .ok (fields, p4) =>
          let nf := fields.toNat
          let fmRes : Except String (_root_.Ixon.FieldModes nf × Nat) :=
            if (flags &&& 2) == 2 then
              if nf > endOff - p4 then .error "constructor fieldModes exceeds input"
              else match readFieldModesLoop buf endOff nf p4 (Array.mkEmpty nf) with
                | .error e => .error e
                | .ok (ms, p5) =>
                  match _root_.Ixon.FieldModes.listed? ms with
                  | some fm =>
                    if h : ms.size = nf then .ok (h ▸ fm, p5)
                    else .error "fieldModes size mismatch"
                  | none => .error "constructor: listed field modes with no shared field"
            else .ok (.inherited, p4)
          match fmRes with
          | .error e => .error e
          | .ok (fieldModes, p5) =>
            match readExprAt buf p5 endOff with
            | .error e => .error e
            | .ok (typ, p6) =>
              readCtorsLoop buf endOff rem p6
                (acc.push ⟨isUnsafe, lvls, cidx, params, fields, fieldModes, typ⟩)

private def readIndcAt (buf : ByteArray) (pos endOff : Nat) :
    Except String (_root_.Ixon.Inductive × Nat) :=
  if pos ≥ endOff then .error "EOF"
  else
    let b := buf.get! pos
    if b > 1 then .error "expected Bool (0 or 1)"
    else
      let isUnsafe := b == 1
      match readTagN0 buf (pos + 1) endOff with
      | .error e => .error e | .ok (lvls, p1) => match readTagN0 buf p1 endOff with
      | .error e => .error e | .ok (params, p2) => match readTagN0 buf p2 endOff with
      | .error e => .error e | .ok (indices, p3) => match readExprAt buf p3 endOff with
      | .error e => .error e | .ok (typ, p4) => match readTagN0 buf p4 endOff with
      | .error e => .error e | .ok (ncU, p5) =>
        let nc := ncU.toNat
        if nc > (endOff - p5) / 6 then .error "inductive ctor count exceeds input"
        else match readCtorsLoop buf endOff nc p5 (Array.mkEmpty nc) with
          | .error e => .error e
          | .ok (ctors, p6) => .ok (⟨isUnsafe, lvls, params, indices, typ, ctors⟩, p6)

private def readMutsLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array _root_.Ixon.MutConst → Except String (Array _root_.Ixon.MutConst × Nat)
  | 0, pos, acc => .ok (acc, pos)
  | rem + 1, pos, acc =>
    if pos ≥ endOff then .error "EOF"
    else match buf.get! pos with
      | 0 => match readDefAt buf (pos + 1) endOff with
        | .error e => .error e
        | .ok (d, p1) => readMutsLoop buf endOff rem p1 (acc.push (.defn d))
      | 1 => match readIndcAt buf (pos + 1) endOff with
        | .error e => .error e
        | .ok (ind, p1) => readMutsLoop buf endOff rem p1 (acc.push (.indc ind))
      | 2 => match readRecrAt buf (pos + 1) endOff with
        | .error e => .error e
        | .ok (r, p1) => readMutsLoop buf endOff rem p1 (acc.push (.recr r))
      | t => .error s!"getMutConst: invalid tag {t}"

private def readConstInfoAt (buf : ByteArray) (pos endOff : Nat) :
    Except String (_root_.Ixon.ConstantInfo × Nat) :=
  match readTagN4 buf pos endOff with
  | .error e => .error e
  | .ok (flag, val, p1) =>
    if flag == _root_.Ixon.Constant.FLAG_MUTS then
      let n := val.toNat
      if n > endOff - p1 then .error "getConstantInfo: muts count exceeds input"
      else match readMutsLoop buf endOff n p1 (Array.mkEmpty n) with
        | .error e => .error e
        | .ok (ms, p2) => .ok (.muts ms, p2)
    else if flag == _root_.Ixon.Constant.FLAG then
      match val with
      | 0 => match readDefAt buf p1 endOff with
        | .error e => .error e | .ok (d, p2) => .ok (.defn d, p2)
      | 1 => match readRecrAt buf p1 endOff with
        | .error e => .error e | .ok (r, p2) => .ok (.recr r, p2)
      | 2 =>
        if p1 ≥ endOff then .error "EOF"
        else
          let b := buf.get! p1
          if b > 1 then .error "expected Bool (0 or 1)"
          else match readTagN0 buf (p1 + 1) endOff with
            | .error e => .error e
            | .ok (lvls, p2) => match readExprAt buf p2 endOff with
              | .error e => .error e
              | .ok (typ, p3) => .ok (.axio ⟨b == 1, lvls, typ⟩, p3)
      | 3 =>
        if p1 ≥ endOff then .error "EOF"
        else
          let qk? : Option _root_.Ix.QuotKind := match buf.get! p1 with
            | 0 => some .type | 1 => some .ctor | 2 => some .lift | 3 => some .ind | _ => none
          match qk? with
          | none => .error "invalid QuotKind tag"
          | some qk => match readTagN0 buf (p1 + 1) endOff with
            | .error e => .error e
            | .ok (lvls, p2) => match readExprAt buf p2 endOff with
              | .error e => .error e
              | .ok (typ, p3) => .ok (.quot ⟨qk, lvls, typ⟩, p3)
      | 4 => match readTagN0 buf p1 endOff with
        | .error e => .error e | .ok (idx, p2) => match readTagN0 buf p2 endOff with
        | .error e => .error e | .ok (cidx, p3) => match readAddr64At buf p3 endOff with
        | .error e => .error e | .ok (blk, p4) => .ok (.cPrj ⟨idx, cidx, ⟨blk.hash⟩⟩, p4)
      | 5 => match readTagN0 buf p1 endOff with
        | .error e => .error e | .ok (idx, p2) => match readAddr64At buf p2 endOff with
        | .error e => .error e | .ok (blk, p3) => .ok (.rPrj ⟨idx, ⟨blk.hash⟩⟩, p3)
      | 6 => match readTagN0 buf p1 endOff with
        | .error e => .error e | .ok (idx, p2) => match readAddr64At buf p2 endOff with
        | .error e => .error e | .ok (blk, p3) => .ok (.iPrj ⟨idx, ⟨blk.hash⟩⟩, p3)
      | 7 => match readTagN0 buf p1 endOff with
        | .error e => .error e | .ok (idx, p2) => match readAddr64At buf p2 endOff with
        | .error e => .error e | .ok (blk, p3) => .ok (.dPrj ⟨idx, ⟨blk.hash⟩⟩, p3)
      | _ => .error "getConstantInfo: invalid variant"
    else .error "getConstantInfo: invalid flag"

private def readSharingLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array _root_.Ixon.Expr → Except String (Array _root_.Ixon.Expr × Nat)
  | 0, pos, acc => .ok (acc, pos)
  | rem + 1, pos, acc =>
    match readExprAt buf pos endOff with
    | .error e => .error e
    | .ok (e, p1) => readSharingLoop buf endOff rem p1 (acc.push e)

private def readRefsLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array IxAddr → Except String (Array IxAddr × Nat)
  | 0, pos, acc => .ok (acc, pos)
  | rem + 1, pos, acc =>
    match readAddr64At buf pos endOff with
    | .error e => .error e
    | .ok (a, p1) => readRefsLoop buf endOff rem p1 (acc.push a)

private def addSuccUniv : Nat → IxCC.Ixon.Univ → IxCC.Ixon.Univ
  | 0, u => u
  | n + 1, u => .succ (addSuccUniv n u)

private def readUnivFuel (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Nat → Except String (IxCC.Ixon.Univ × Nat × Nat)
  | 0, _, _ => .error "getUniv: recursion budget exhausted"
  | fuel + 1, pos, budget =>
    match readTagN2 buf pos endOff with
    | .error e => .error e
    | .ok (flag, val, p1) =>
      let charge := if flag == 0 && val != 0 then val.toNat else 1
      if charge > budget then .error "getUnivBounded: expanded-node budget exhausted"
      else
        let rem := budget - charge
        match flag with
        | 0 =>
          if val == 0 then .ok (.zero, p1, rem)
          else match readUnivFuel buf endOff fuel p1 rem with
            | .error e => .error e
            | .ok (base, p2, rem1) => .ok (addSuccUniv val.toNat base, p2, rem1)
        | 1 =>
          match readUnivFuel buf endOff fuel p1 rem with
          | .error e => .error e
          | .ok (l, p2, rem1) => match readUnivFuel buf endOff fuel p2 rem1 with
            | .error e => .error e
            | .ok (r, p3, rem2) => .ok (.max l r, p3, rem2)
        | 2 =>
          match readUnivFuel buf endOff fuel p1 rem with
          | .error e => .error e
          | .ok (l, p2, rem1) => match readUnivFuel buf endOff fuel p2 rem1 with
            | .error e => .error e
            | .ok (r, p3, rem2) => .ok (.imax l r, p3, rem2)
        | _ => .ok (.var val, p1, rem)

private def readUnivsLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Nat → Array IxCC.Ixon.Univ → Except String (Array IxCC.Ixon.Univ × Nat)
  | 0, pos, _, acc => .ok (acc, pos)
  | rem + 1, pos, budget, acc =>
    match readUnivFuel buf endOff (endOff - pos + 1) pos budget with
    | .error e => .error e
    | .ok (u, p1, budget1) => readUnivsLoop buf endOff rem p1 budget1 (acc.push u)

private def readBinderNodesLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array _root_.Ixon.BinderNode → Except String (Array _root_.Ixon.BinderNode × Nat)
  | 0, pos, acc => .ok (acc, pos)
  | rem + 1, pos, acc =>
    if pos ≥ endOff then .error "EOF"
    else
      let b := buf.get! pos
      if b == 3 then
        match readTagN0 buf (pos + 1) endOff with
        | .error e => .error e
        | .ok (v, p1) => readBinderNodesLoop buf endOff rem p1 (acc.push (.share v))
      else match _root_.Ixon.AllMode.ofCode? (b >>> 3) with
        | none => .error "getBinderNode: invalid mode"
        | some m =>
          match b &&& 7 with
          | 0 => readBinderNodesLoop buf endOff rem (pos + 1) (acc.push (.never m))
          | 1 => readBinderNodesLoop buf endOff rem (pos + 1) (acc.push (.zero m))
          | 2 =>
            match readTagN0 buf (pos + 1) endOff with
            | .error e => .error e
            | .ok (cntU, p1) =>
              let k := cntU.toNat
              if k > endOff - p1 then .error "getBinderNode: param count exceeds input"
              else match readTagN0Array buf endOff k p1 (Array.mkEmpty k) with
                | .error e => .error e
                | .ok (ps, p2) => readBinderNodesLoop buf endOff rem p2 (acc.push (.ifAllZero ps m))
          | 4 => readBinderNodesLoop buf endOff rem (pos + 1) (acc.push (.undecided m))
          | _ => .error "getBinderNode: invalid tag"

private def readBindersLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array _root_.Ixon.BinderBlock → Except String (Array _root_.Ixon.BinderBlock × Nat)
  | 0, pos, acc => .ok (acc, pos)
  | rem + 1, pos, acc =>
    if pos ≥ endOff then .error "EOF"
    else
      let sb := buf.get! pos
      if sb > 1 then .error "expected Bool (0 or 1)"
      else match readTagN0 buf (pos + 1) endOff with
        | .error e => .error e | .ok (index, p1) => match readTagN0 buf p1 endOff with
        | .error e => .error e | .ok (variant, p2) => match readTagN0 buf p2 endOff with
        | .error e => .error e | .ok (nnU, p3) =>
          let nn := nnU.toNat
          if nn > endOff - p3 then .error "getBinderBlock: node count exceeds input"
          else match readBinderNodesLoop buf endOff nn p3 (Array.mkEmpty nn) with
            | .error e => .error e
            | .ok (nodes, p4) =>
              readBindersLoop buf endOff rem p4 (acc.push ⟨sb == 1, index, variant, nodes⟩)

private def computeBinderfulLoop (sharing : Array _root_.Ixon.Expr) :
    Nat → Nat → Array Bool → Array Bool
  | 0, _, out => out
  | rem + 1, i, out =>
    computeBinderfulLoop sharing rem (i + 1) (out.push (sharing[i]!.hasBinderUnder out))

private structure FastConst where
  info      : _root_.Ixon.ConstantInfo
  sharing   : Array _root_.Ixon.Expr
  refs      : Array IxAddr
  univs     : Array IxCC.Ixon.Univ
  binders   : Array _root_.Ixon.BinderBlock
  binderful : Array Bool
  deriving Inhabited

private def decodeFastConst (buf : ByteArray) (start len : Nat)
    (maxObjectBytes : Nat := 1024 * 1024) : Except String FastConst :=
  if len > maxObjectBytes then .error "getConstantBounded: byte budget exhausted"
  else
    let endOff := start + len
    match readConstInfoAt buf start endOff with
    | .error e => .error e
    | .ok (info, p1) => match readTagN0 buf p1 endOff with
    | .error e => .error e
    | .ok (nsU, p2) =>
      let ns := nsU.toNat
      if ns > endOff - p2 then .error "sharing count exceeds input"
      else match readSharingLoop buf endOff ns p2 (Array.mkEmpty ns) with
      | .error e => .error e
      | .ok (sharing, p3) => match readTagN0 buf p3 endOff with
      | .error e => .error e
      | .ok (nrU, p4) =>
        let nr := nrU.toNat
        if nr > (endOff - p4) / 64 then .error "refs count exceeds input"
        else match readRefsLoop buf endOff nr p4 (Array.mkEmpty nr) with
        | .error e => .error e
        | .ok (refs, p5) => match readTagN0 buf p5 endOff with
        | .error e => .error e
        | .ok (nuU, p6) =>
          let nu := nuU.toNat
          if nu > endOff - p6 then .error "univs count exceeds input"
          else match readUnivsLoop buf endOff nu p6 IxCC.Ixon.V3.univNodeLimit (Array.mkEmpty nu) with
          | .error e => .error e
          | .ok (univs, p7) => match readTagN0 buf p7 endOff with
          | .error e => .error e
          | .ok (nbU, p8) =>
            let nb := nbU.toNat
            if nb > endOff - p8 then .error "binders count exceeds input"
            else match readBindersLoop buf endOff nb p8 (Array.mkEmpty nb) with
            | .error e => .error e
            | .ok (binders, p9) =>
              if p9 != endOff then .error s!"trailing bytes: consumed {p9 - start} of {len}"
              else
                let binderful := computeBinderfulLoop sharing sharing.size 0 (Array.mkEmpty sharing.size)
                .ok { info, sharing, refs, univs, binders, binderful }

/-! ## First-Order `O(B)` `bindersCompleteFast` & Consumer Budget Checks -/

private def blockKeyLt (a b : _root_.Ixon.BinderBlock) : Bool :=
  (!a.shared && b.shared) ||
    (a.shared == b.shared &&
      (a.index < b.index || (a.index == b.index && a.variant < b.variant)))

private def findBlockLoop (blocks : Array _root_.Ixon.BinderBlock)
    (shared : Bool) (index variant : UInt64) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then none
    else
      let mid := (lo + hi) / 2
      let b := blocks[mid]!
      if b.shared == shared && b.index == index && b.variant == variant then some mid
      else if (!b.shared && shared) || (b.shared == shared && (b.index < index || (b.index == index && b.variant < variant))) then
        findBlockLoop blocks shared index variant fuel (mid + 1) hi
      else
        findBlockLoop blocks shared index variant fuel lo mid

private def findBlockFast (blocks : Array _root_.Ixon.BinderBlock)
    (shared : Bool) (index variant : UInt64) : Option Nat :=
  findBlockLoop blocks shared index variant 32 0 blocks.size

private def blocksAscendingLoop (blocks : Array _root_.Ixon.BinderBlock) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if !blockKeyLt blocks[i]! blocks[i + 1]! then false
    else blocksAscendingLoop blocks rem (i + 1)

private def paramsCanonicalLoop (ps : Array UInt64) (lvls : Nat) : Nat → Nat → Option UInt64 → Bool
  | 0, _, _ => true
  | rem + 1, i, prev =>
    let p := ps[i]!
    let ascOk := match prev with | none => true | some pr => pr < p
    if !ascOk || p.toNat ≥ lvls then false
    else paramsCanonicalLoop ps lvls rem (i + 1) (some p)

private def binderNodeCanonical (lvls : Nat) : _root_.Ixon.BinderNode → Bool
  | .ifAllZero ps _ => !ps.isEmpty && paramsCanonicalLoop ps lvls ps.size 0 none
  | _ => true

private def runHasDupNodesLoop (blocks : Array _root_.Ixon.BinderBlock)
    (nodes : Array _root_.Ixon.BinderNode) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, j =>
    if blocks[j]!.nodes == nodes then true
    else runHasDupNodesLoop blocks nodes rem (j + 1)

private def checkDistinctVariantsLoop (blocks : Array _root_.Ixon.BinderBlock) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | rem + 1, i, runStart =>
    let b := blocks[i]!
    if !b.shared then
      checkDistinctVariantsLoop blocks rem (i + 1) (i + 1)
    else
      let rs :=
        if i > runStart && blocks[runStart]!.shared && blocks[runStart]!.index == b.index then
          runStart
        else i
      if runHasDupNodesLoop blocks b.nodes (i - rs) rs then false
      else checkDistinctVariantsLoop blocks rem (i + 1) rs

private structure BWalk where
  visited  : Array Bool
  count    : Nat
  variants : Array Nat

private structure BFrame where
  shape : Array (Option Nat)
  nodes : Array _root_.Ixon.BinderNode
  idx   : Nat
  deriving Inhabited

private def sumBlockNodesLoop (blocks : Array _root_.Ixon.BinderBlock) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc => sumBlockNodesLoop blocks rem (i + 1) (acc + blocks[i]!.nodes.size + 2)

/-- Pure structural explicit-stack binder node checker (zero `WellFounded.fix`, zero closures!). -/
private def checkNodesLoop (lvls : Nat) (undecidedOnly : Bool) (full : Array Bool)
    (sharing : Array _root_.Ixon.Expr) (blocks : Array _root_.Ixon.BinderBlock) :
    Nat → Array BFrame → BWalk → Option BWalk
  | 0, _, _ => none
  | fuel + 1, stk, walk =>
    if stk.isEmpty then some walk
    else
      let fr := stk.back!
      let stk := stk.pop
      if fr.idx ≥ fr.shape.size then
        checkNodesLoop lvls undecidedOnly full sharing blocks fuel stk walk
      else
        match fr.shape[fr.idx]!, fr.nodes[fr.idx]! with
        | none, .share _ => none
        | none, node =>
          let ok :=
            if undecidedOnly then
              match node with | .undecided _ => true | _ => false
            else binderNodeCanonical lvls node
          if !ok then none
          else
            let stk1 := stk.push { fr with idx := fr.idx + 1 }
            checkNodesLoop lvls undecidedOnly full sharing blocks fuel stk1 walk
        | some _, .never _ | some _, .zero _ | some _, .ifAllZero _ _ | some _, .undecided _ => none
        | some n, .share v =>
          match findBlockFast blocks true n.toUInt64 v with
          | none => none
          | some i =>
            if walk.visited[i]?.getD false then
              let stk1 := stk.push { fr with idx := fr.idx + 1 }
              checkNodesLoop lvls undecidedOnly full sharing blocks fuel stk1 walk
            else if v.toNat != walk.variants[n]?.getD 0 then none
            else match sharing[n]?, blocks[i]? with
              | some entry, some sub =>
                let subShape := entry.numberedNodes full #[]
                if subShape.size != sub.nodes.size then none
                else
                  let walk1 : BWalk :=
                    { visited := walk.visited.set! i true
                      count := walk.count + 1
                      variants := walk.variants.set! n (v.toNat + 1) }
                  let stk1 := (stk.push { fr with idx := fr.idx + 1 }).push
                    { shape := subShape, nodes := sub.nodes, idx := 0 }
                  checkNodesLoop lvls undecidedOnly full sharing blocks fuel stk1 walk1
              | _, _ => none

private def checkBinderRootsLoop (lvls : Nat) (undecidedOnly : Bool) (full : Array Bool)
    (sharing : Array _root_.Ixon.Expr) (blocks : Array _root_.Ixon.BinderBlock)
    (roots : Array _root_.Ixon.Expr) : Nat → Nat → BWalk → Option BWalk
  | 0, _, walk => some walk
  | rem + 1, r, walk =>
    let shape := roots[r]!.numberedNodes full #[]
    if shape.isEmpty then
      checkBinderRootsLoop lvls undecidedOnly full sharing blocks roots rem (r + 1) walk
    else match findBlockFast blocks false r.toUInt64 0 with
      | none => none
      | some i =>
        let root := blocks[i]!
        if shape.size != root.nodes.size then none
        else
          let walk1 := { walk with visited := walk.visited.set! i true, count := walk.count + 1 }
          let fuel := sumBlockNodesLoop blocks blocks.size 0 (shape.size + 4)
          match checkNodesLoop lvls undecidedOnly full sharing blocks fuel
              #[{ shape, nodes := root.nodes, idx := 0 }] walk1 with
          | none => none
          | some walk2 =>
            checkBinderRootsLoop lvls undecidedOnly full sharing blocks roots rem (r + 1) walk2

private def pushRulesRhsLoop (rules : Array _root_.Ixon.RecursorRule) :
    Nat → Nat → Array _root_.Ixon.Expr → Array _root_.Ixon.Expr
  | 0, _, acc => acc
  | rem + 1, i, acc => pushRulesRhsLoop rules rem (i + 1) (acc.push rules[i]!.rhs)

private def pushCtorsTypLoop (ctors : Array _root_.Ixon.Constructor) :
    Nat → Nat → Array _root_.Ixon.Expr → Array _root_.Ixon.Expr
  | 0, _, acc => acc
  | rem + 1, i, acc => pushCtorsTypLoop ctors rem (i + 1) (acc.push ctors[i]!.typ)

private def pushMutBinderRootsLoop (ms : Array _root_.Ixon.MutConst) :
    Nat → Nat → Array _root_.Ixon.Expr → Array _root_.Ixon.Expr
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let acc1 := match ms[i]! with
      | .defn d => (acc.push d.typ).push d.value
      | .indc ind => pushCtorsTypLoop ind.ctors ind.ctors.size 0 (acc.push ind.typ)
      | .recr r => pushRulesRhsLoop r.rules r.rules.size 0 (acc.push r.typ)
    pushMutBinderRootsLoop ms rem (i + 1) acc1

private def infoBinderRootsFast : _root_.Ixon.ConstantInfo → Array _root_.Ixon.Expr
  | .defn d => #[d.typ, d.value]
  | .recr r => pushRulesRhsLoop r.rules r.rules.size 0 #[r.typ]
  | .axio a => #[a.typ]
  | .quot q => #[q.typ]
  | .cPrj _ | .rPrj _ | .iPrj _ | .dPrj _ => #[]
  | .muts ms => pushMutBinderRootsLoop ms ms.size 0 #[]

private def mutMaxLvlsLoop (ms : Array _root_.Ixon.MutConst) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | rem + 1, i, best =>
    let lv := match ms[i]! with
      | .defn d => d.lvls.toNat
      | .indc ind => ind.lvls.toNat
      | .recr r => r.lvls.toNat
    mutMaxLvlsLoop ms rem (i + 1) (if lv > best then lv else best)

private def infoMaxLvlsFast : _root_.Ixon.ConstantInfo → Nat
  | .defn d => d.lvls.toNat
  | .recr r => r.lvls.toNat
  | .axio a => a.lvls.toNat
  | .quot q => q.lvls.toNat
  | .cPrj _ | .rPrj _ | .iPrj _ | .dPrj _ => 0
  | .muts ms => mutMaxLvlsLoop ms ms.size 0 0

private def mutUncheckedLoop (ms : Array _root_.Ixon.MutConst) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, i =>
    let u : Bool := match ms[i]! with
      | .defn d => d.safety != .safe
      | .indc ind => ind.isUnsafe
      | .recr r => r.isUnsafe
    if u then true else mutUncheckedLoop ms rem (i + 1)

private def infoUncheckedSafetyFast : _root_.Ixon.ConstantInfo → Bool
  | .defn d => d.safety != .safe
  | .recr r => r.isUnsafe
  | .axio a => a.isUnsafe
  | .quot _ | .cPrj _ | .rPrj _ | .iPrj _ | .dPrj _ => false
  | .muts ms => mutUncheckedLoop ms ms.size 0

private def bindersCompleteFast (c : FastConst) : Bool :=
  let roots := infoBinderRootsFast c.info
  if roots.isEmpty then c.binders.isEmpty
  else
    let ascOk :=
      if c.binders.size ≤ 1 then true
      else blocksAscendingLoop c.binders (c.binders.size - 1) 0
    if !ascOk then false
    else
      let lvls := infoMaxLvlsFast c.info
      let initWalk : BWalk :=
        { visited := Array.replicate c.binders.size false
          count := 0
          variants := Array.replicate c.sharing.size 0 }
      match checkBinderRootsLoop lvls (infoUncheckedSafetyFast c.info) c.binderful c.sharing
          c.binders roots roots.size 0 initWalk with
      | none => false
      | some walk =>
        walk.count == c.binders.size &&
        checkDistinctVariantsLoop c.binders c.binders.size 0 0

private def mutModesCanonicalLoop (ms : Array _root_.Ixon.MutConst) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    let ok := match ms[i]! with
      | .defn d => d.assertsCanonical
      | _ => true
    if !ok then false else mutModesCanonicalLoop ms rem (i + 1)

private def modesCanonicalFast (info : _root_.Ixon.ConstantInfo) : Bool :=
  match info with
  | .defn d => d.assertsCanonical
  | .muts ms => mutModesCanonicalLoop ms ms.size 0
  | _ => true

private def mutHasThmLoop (ms : Array _root_.Ixon.MutConst) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, i =>
    match ms[i]! with
    | .defn d => if d.kind == .thm then true else mutHasThmLoop ms rem (i + 1)
    | _ => mutHasThmLoop ms rem (i + 1)

private def hasTheoremFast (info : _root_.Ixon.ConstantInfo) : Bool :=
  match info with
  | .defn d => d.kind == .thm
  | .muts ms => mutHasThmLoop ms ms.size 0
  | _ => false

private def ixExprWithinDepth : Nat → _root_.Ixon.Expr → Bool
  | 0, _ => false
  | fuel + 1, e => match e with
    | .prj _ _ v => ixExprWithinDepth fuel v
    | .app f a => ixExprWithinDepth fuel f && ixExprWithinDepth fuel a
    | .lam t b | .all t b => ixExprWithinDepth fuel t && ixExprWithinDepth fuel b
    | .letE _ _ t v b =>
      ixExprWithinDepth fuel t && ixExprWithinDepth fuel v && ixExprWithinDepth fuel b
    | _ => true

private def ixExprWithinCounts : _root_.Ixon.Expr → Bool
  | .ref _ levels | .recur _ levels => levels.size ≤ IxCC.Ixon.V3.countLimit
  | .prj _ _ e => ixExprWithinCounts e
  | .app f a => ixExprWithinCounts f && ixExprWithinCounts a
  | .lam t b | .all t b => ixExprWithinCounts t && ixExprWithinCounts b
  | .letE _ _ t v b => ixExprWithinCounts t && ixExprWithinCounts v && ixExprWithinCounts b
  | _ => true

private def ixExprWithinBudget (e : _root_.Ixon.Expr) : Bool :=
  ixExprWithinDepth IxCC.Ixon.V3.exprDepthLimit e && ixExprWithinCounts e

private def exprArrayWithinBudgetLoop (es : Array _root_.Ixon.Expr) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if !ixExprWithinBudget es[i]! then false
    else exprArrayWithinBudgetLoop es rem (i + 1)

private def mutWithinCountsLoop (ms : Array _root_.Ixon.MutConst) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    let ok := match ms[i]! with
      | .indc ind => ind.ctors.size ≤ IxCC.Ixon.V3.countLimit
      | .recr r => r.rules.size ≤ IxCC.Ixon.V3.countLimit
      | .defn _ => true
    if !ok then false else mutWithinCountsLoop ms rem (i + 1)

private def infoWithinCounts : _root_.Ixon.ConstantInfo → Bool
  | .muts ms => ms.size ≤ IxCC.Ixon.V3.countLimit && mutWithinCountsLoop ms ms.size 0
  | .recr r => r.rules.size ≤ IxCC.Ixon.V3.countLimit
  | _ => true

private def pushMutReadExprsLoop (proofs : Bool) (ms : Array _root_.Ixon.MutConst) :
    Nat → Nat → Array _root_.Ixon.Expr → Array _root_.Ixon.Expr
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let acc1 := match ms[i]! with
      | .defn d => if !proofs && d.kind == .thm then acc.push d.typ else (acc.push d.typ).push d.value
      | .indc ind => pushCtorsTypLoop ind.ctors ind.ctors.size 0 (acc.push ind.typ)
      | .recr r => pushRulesRhsLoop r.rules r.rules.size 0 (acc.push r.typ)
    pushMutReadExprsLoop proofs ms rem (i + 1) acc1

private def infoReadExprsArr (proofs : Bool) (info : _root_.Ixon.ConstantInfo) : Array _root_.Ixon.Expr :=
  match info with
  | .defn d => if !proofs && d.kind == .thm then #[d.typ] else #[d.typ, d.value]
  | .recr r => pushRulesRhsLoop r.rules r.rules.size 0 #[r.typ]
  | .axio a => #[a.typ]
  | .quot q => #[q.typ]
  | .muts ms => pushMutReadExprsLoop proofs ms ms.size 0 #[]
  | _ => #[]

private def usesLoopFast (sharing : Array _root_.Ixon.Expr) :
    Nat → Array _root_.Ixon.Expr → Array Bool → Array _root_.Ixon.Expr → Array UInt64 →
    Array _root_.Ixon.Expr × Array UInt64
  | 0, _, _, shared, refs => (shared, refs)
  | fuel + 1, todo, seen, shared, refs =>
    if todo.isEmpty then (shared, refs)
    else
      let e := todo.back!
      let todo := todo.pop
      match e with
      | .ref i _ | .str i | .nat i =>
        usesLoopFast sharing fuel todo seen shared (refs.push i)
      | .prj i _ b =>
        usesLoopFast sharing fuel (todo.push b) seen shared (refs.push i)
      | .app f a | .lam f a | .all f a =>
        usesLoopFast sharing fuel ((todo.push f).push a) seen shared refs
      | .letE _ _ t v b =>
        usesLoopFast sharing fuel (((todo.push t).push v).push b) seen shared refs
      | .share i =>
        let idx := i.toNat
        if idx < seen.size then
          if seen[idx]! then usesLoopFast sharing fuel todo seen shared refs
          else
            let e' := sharing[idx]!
            usesLoopFast sharing fuel (todo.push e') (seen.set! idx true) (shared.push e') refs
        else usesLoopFast sharing fuel todo seen shared refs
      | _ => usesLoopFast sharing fuel todo seen shared refs

private def usesFast (c : FastConst) (es : Array _root_.Ixon.Expr) :
    Array _root_.Ixon.Expr × Array UInt64 :=
  usesLoopFast c.sharing 4294967296 es (Array.replicate c.sharing.size false) #[] #[]

private def withinReadBudgetFast (proofs : Bool) (c : FastConst)
    (maxSharing : Nat := IxCC.Ixon.V3.sharingLimit) : Bool :=
  if proofs || !hasTheoremFast c.info then
    let es := infoReadExprsArr true c.info
    infoWithinCounts c.info &&
    c.sharing.size ≤ maxSharing &&
    c.refs.size ≤ IxCC.Ixon.V3.countLimit &&
    c.univs.size ≤ IxCC.Ixon.V3.countLimit &&
    exprArrayWithinBudgetLoop es es.size 0 &&
    exprArrayWithinBudgetLoop c.sharing c.sharing.size 0
  else
    let es := infoReadExprsArr false c.info
    let sh := (usesFast c es).1
    infoWithinCounts c.info &&
    exprArrayWithinBudgetLoop es es.size 0 &&
    exprArrayWithinBudgetLoop sh sh.size 0

/-! ## Fast Zero-`AddrMap` First-Order Reachability Walk (`reachFast`) -/

private def pushOptPin (acc : Array IxAddr) : Option Nat → Array IxAddr
  | none => acc
  | some n => acc.push (addrOfNatFast n)

private def pushPrimPinsLoop : List (PrimOp × Nat) → Array IxAddr → Array IxAddr
  | [], acc => acc
  | (_, n) :: rest, acc => pushPrimPinsLoop rest (acc.push (addrOfNatFast n))

private def pushNatPinsLoop : List Nat → Array IxAddr → Array IxAddr
  | [], acc => acc
  | n :: rest, acc => pushNatPinsLoop rest (acc.push (addrOfNatFast n))

private def pinnedAddressesFast (pins : Pins) : Array IxAddr :=
  let acc := Array.mkEmpty 32
  let acc := pushOptPin acc pins.nat
  let acc := pushOptPin acc pins.natZero
  let acc := pushOptPin acc pins.natSucc
  let acc := pushOptPin acc pins.natRec
  let acc := pushOptPin acc pins.bool
  let acc := pushOptPin acc pins.boolTrue
  let acc := pushOptPin acc pins.boolFalse
  let acc := pushOptPin acc pins.eq
  let acc := pushOptPin acc pins.decIsFalse
  let acc := pushOptPin acc pins.decIsTrue
  let acc := pushPrimPinsLoop pins.prims acc
  pushNatPinsLoop pins.stdAxioms acc

private def groupEqnsSortedLoop :
    List (IxAddr × IxAddr) → Option IxAddr → Array IxAddr →
    Array (IxAddr × Array IxAddr) → Array (IxAddr × Array IxAddr)
  | [], none, _, out => out
  | [], some cur, grp, out => out.push (cur, grp)
  | (f, t) :: rest, none, _, out => groupEqnsSortedLoop rest (some f) #[t] out
  | (f, t) :: rest, some cur, grp, out =>
    if f == cur then groupEqnsSortedLoop rest (some cur) (grp.push t) out
    else groupEqnsSortedLoop rest (some f) #[t] (out.push (cur, grp))

private def eqnPairLt (a b : IxAddr × IxAddr) : Bool := cmpAddr a.1 b.1 == .lt

private def buildEqnGroups (eqns : Array (IxAddr × IxAddr)) : Array (IxAddr × Array IxAddr) :=
  let sorted := msort eqnPairLt eqns.toList
  groupEqnsSortedLoop sorted none #[] #[]

private def findEqnGroupLoop (groups : Array (IxAddr × Array IxAddr)) (target : IxAddr) :
    Nat → Nat → Nat → Array IxAddr
  | 0, _, _ => #[]
  | fuel + 1, lo, hi =>
    if lo ≥ hi then #[]
    else
      let mid := (lo + hi) / 2
      let (a, ts) := groups[mid]!
      match cmpAddr a target with
      | .eq => ts
      | .lt => findEqnGroupLoop groups target fuel (mid + 1) hi
      | .gt => findEqnGroupLoop groups target fuel lo mid

private def lookupEqnGroup (groups : Array (IxAddr × Array IxAddr)) (a : IxAddr) : Array IxAddr :=
  findEqnGroupLoop groups a 24 0 groups.size

private def pushEdgesLoop (edges : Array IxAddr) (proofs : Bool) (from_ : IxAddr) :
    Nat → Nat → Array (IxAddr × Bool × IxAddr) → Array (IxAddr × Bool × IxAddr)
  | 0, _, q => q
  | rem + 1, i, q => pushEdgesLoop edges proofs from_ rem (i + 1) (q.push (edges[i]!, proofs, from_))

private def pushUsedRefEdgesLoop (refs : Array IxAddr) (idxs : Array UInt64) (from_ : IxAddr) :
    Nat → Nat → Array (IxAddr × Bool × IxAddr) → Array (IxAddr × Bool × IxAddr)
  | 0, _, q => q
  | rem + 1, i, q =>
    let rIdx := idxs[i]!.toNat
    let q1 := match refs[rIdx]? with
      | some a => q.push (a, false, from_)
      | none => q
    pushUsedRefEdgesLoop refs idxs from_ rem (i + 1) q1

private def pushConstEdges (c : FastConst) (proofs : Bool) (from_ : IxAddr)
    (q : Array (IxAddr × Bool × IxAddr)) : Array (IxAddr × Bool × IxAddr) :=
  match c.info with
  | .cPrj p =>
    match IxCC.Ixon.Address.ofBytes? p.block.hash with
    | some blk => q.push (blk, proofs, from_)
    | none => q
  | .rPrj p =>
    match IxCC.Ixon.Address.ofBytes? p.block.hash with
    | some blk => q.push (blk, proofs, from_)
    | none => q
  | .iPrj p =>
    match IxCC.Ixon.Address.ofBytes? p.block.hash with
    | some blk => q.push (blk, proofs, from_)
    | none => q
  | .dPrj p =>
    match IxCC.Ixon.Address.ofBytes? p.block.hash with
    | some blk => q.push (blk, proofs, from_)
    | none => q
  | _ =>
    if proofs || !hasTheoremFast c.info then
      pushEdgesLoop c.refs proofs from_ c.refs.size 0 q
    else
      let usedRefs := (usesFast c (infoReadExprsArr false c.info)).2
      pushUsedRefEdgesLoop c.refs usedRefs from_ usedRefs.size 0 q

private def pushDefnEqnsLoop (eqnGroups : Array (IxAddr × Array IxAddr)) (blockAddr : IxAddr)
    (ms : Array _root_.Ixon.MutConst) :
    Nat → Nat → Array (IxAddr × Bool × IxAddr) → Array (IxAddr × Bool × IxAddr)
  | 0, _, q => q
  | rem + 1, i, q =>
    let q1 := match ms[i]! with
      | .defn _ =>
        let k := b2m16DPrjAddr blockAddr i.toUInt64
        let ts := lookupEqnGroup eqnGroups k
        pushEdgesLoop ts true blockAddr ts.size 0 q
      | _ => q
    pushDefnEqnsLoop eqnGroups blockAddr ms rem (i + 1) q1

private structure ReadSlot where
  constant : FastConst
  proofs   : Bool
  deriving Inhabited

private def reachLoopFast (rawData : ByteArray) (consts : Array ObjSpan)
    (eqnGroups : Array (IxAddr × Array IxAddr)) :
    Nat → Nat → Array (IxAddr × Bool × IxAddr) → Array (Option ReadSlot) →
    Except String (Array (Option ReadSlot))
  | 0, qi, q, readArr =>
    if qi < q.size then .error "src ingress: the walk exceeded its bound" else .ok readArr
  | fuel + 1, qi, q, readArr =>
    if qi ≥ q.size then .ok readArr
    else
      let (a, proofs, _) := q[qi]!
      match findSpanIdx rawData consts a with
      | none => reachLoopFast rawData consts eqnGroups fuel (qi + 1) q readArr
      | some ci =>
        match readArr[ci]! with
        | some slot =>
          if slot.proofs || !proofs then
            reachLoopFast rawData consts eqnGroups fuel (qi + 1) q readArr
          else if !withinReadBudgetFast true slot.constant then
            .error s!"ixon-v5: constant exceeds the consumer budget (record {a})"
          else
            let readArr1 := readArr.set! ci (some { slot with proofs := true })
            let q1 := pushConstEdges slot.constant true a q
            reachLoopFast rawData consts eqnGroups fuel (qi + 1) q1 readArr1
        | none =>
          let sp := consts[ci]!
          match decodeFastConst rawData sp.dataOff sp.dataLen with
          | .error e => .error s!"{e} (record {a})"
          | .ok c =>
            if !bindersCompleteFast c then
              .error s!"ixon-v5: binder-data section is not complete (record {a})"
            else if !modesCanonicalFast c.info then
              .error s!"ixon-v5: record modes are not canonical (record {a})"
            else if !withinReadBudgetFast proofs c then
              .error s!"ixon-v5: constant exceeds the consumer budget (record {a})"
            else
              let readArr1 := readArr.set! ci (some { constant := c, proofs })
              let q1 := pushConstEdges c proofs a q
              let q2 := match c.info with
                | .defn _ =>
                  let ts := lookupEqnGroup eqnGroups a
                  pushEdgesLoop ts true a ts.size 0 q1
                | .muts ms => pushDefnEqnsLoop eqnGroups a ms ms.size 0 q1
                | _ => q1
              reachLoopFast rawData consts eqnGroups fuel (qi + 1) q2 readArr1

/-! ## Fast Direct First-Order `readConstsFast` -/

private inductive FastItem where
  | defn (d : _root_.Ixon.Definition) (src : Nat) (rootIdx : UInt64)
  | recr (r : _root_.Ixon.Recursor) (src : Nat) (rootIdx : UInt64)
  | indc (ind : _root_.Ixon.Inductive) (src : Nat) (rootIdx : UInt64) (ctors : Array CId)
  | ctor (c : _root_.Ixon.Constructor) (src : Nat) (rootIdx : UInt64) (ind : CId)
  | quot (q : _root_.Ixon.Quotient) (src : Nat) (rootIdx : UInt64)
  | axio (a : _root_.Ixon.Axiom) (src : Nat) (rootIdx : UInt64)
  deriving Inhabited

private def FastItem.src : FastItem → Nat
  | .defn _ s _ | .recr _ s _ | .indc _ s _ _ | .ctor _ s _ _ | .quot _ s _ | .axio _ s _ => s

private structure FastSource where
  constant : FastConst
  members  : Array CId
  proofs   : Bool
  deriving Inhabited

private structure FastLayout where
  refs        : Array CRef
  addrs       : Array IxAddr
  items       : Array FastItem
  sources     : Array FastSource
  constToCId  : Array (Option CId)
  extraByAddr : Array (IxAddr × CId)
  projections : Array IxAddr

private def bindAddr (rawData : ByteArray) (consts : Array ObjSpan)
    (constToCId : Array (Option CId)) (extra : Array (IxAddr × CId))
    (addr : IxAddr) (id : CId) : Array (Option CId) × Array (IxAddr × CId) :=
  match findSpanIdx rawData consts addr with
  | some ci => (constToCId.set! ci (some id), extra)
  | none => (constToCId, extra.push (addr, id))

private def layoutPush (rawData : ByteArray) (consts : Array ObjSpan)
    (l : FastLayout) (ref : CRef) (addr : IxAddr) (item : FastItem) : FastLayout × CId :=
  let id := l.refs.size
  let (c2id, extra) := bindAddr rawData consts l.constToCId l.extraByAddr addr id
  ({ l with refs := l.refs.push ref, addrs := l.addrs.push addr, items := l.items.push item,
            constToCId := c2id, extraByAddr := extra }, id)

private def rangeAddLoop (base : Nat) : Nat → Nat → Array CId → Array CId
  | 0, _, acc => acc
  | rem + 1, i, acc => rangeAddLoop base rem (i + 1) (acc.push (base + i))

private def collectCtorIdsLoop (ms : Array _root_.Ixon.MutConst) :
    Nat → Nat → Nat → Array (Array CId) → Array (Array CId)
  | 0, _, _, acc => acc
  | rem + 1, i, next, acc =>
    match ms[i]! with
    | .indc ind =>
      let ids := rangeAddLoop next ind.ctors.size 0 (Array.mkEmpty ind.ctors.size)
      collectCtorIdsLoop ms rem (i + 1) (next + ind.ctors.size) (acc.push ids)
    | _ => collectCtorIdsLoop ms rem (i + 1) next (acc.push #[])

private def pushMutMembersLoop (rawData : ByteArray) (consts : Array ObjSpan)
    (addr : IxAddr) (src : Nat) (ms : Array _root_.Ixon.MutConst) (ctorIds : Array (Array CId)) :
    Nat → Nat → UInt64 → Array UInt64 → FastLayout → FastLayout × Array UInt64
  | 0, _, _, starts, l => (l, starts)
  | rem + 1, i, rIdx, starts, l =>
    let idx := i.toUInt64
    match ms[i]! with
    | .defn d =>
      let (l1, _) := layoutPush rawData consts l (.member addr i) (b2m16DPrjAddr addr idx) (.defn d src rIdx)
      pushMutMembersLoop rawData consts addr src ms ctorIds rem (i + 1) (rIdx + 2) (starts.push 0) l1
    | .recr r =>
      let (l1, _) := layoutPush rawData consts l (.member addr i) (b2m16RPrjAddr addr idx) (.recr r src rIdx)
      pushMutMembersLoop rawData consts addr src ms ctorIds rem (i + 1) (rIdx + 1 + r.rules.size.toUInt64)
        (starts.push 0) l1
    | .indc ind =>
      let (l1, _) := layoutPush rawData consts l (.member addr i) (b2m16IPrjAddr addr idx)
        (.indc ind src rIdx ctorIds[i]!)
      pushMutMembersLoop rawData consts addr src ms ctorIds rem (i + 1) (rIdx + 1 + ind.ctors.size.toUInt64)
        (starts.push (rIdx + 1)) l1

private def pushIndCtorsLoop (rawData : ByteArray) (consts : Array ObjSpan)
    (addr : IxAddr) (src indMemberIdx : Nat) (indCId : CId) (cBase : UInt64)
    (ctors : Array _root_.Ixon.Constructor) : Nat → Nat → FastLayout → FastLayout
  | 0, _, l => l
  | rem + 1, j, l =>
    let (l1, _) := layoutPush rawData consts l (.ctor addr indMemberIdx j)
      (b2m16CPrjAddr addr indMemberIdx.toUInt64 j.toUInt64)
      (.ctor ctors[j]! src (cBase + j.toUInt64) indCId)
    pushIndCtorsLoop rawData consts addr src indMemberIdx indCId cBase ctors rem (j + 1) l1

private def pushMutCtorsLoop (rawData : ByteArray) (consts : Array ObjSpan)
    (addr : IxAddr) (src base : Nat) (ms : Array _root_.Ixon.MutConst)
    (ctorRootStarts : Array UInt64) : Nat → Nat → FastLayout → FastLayout
  | 0, _, l => l
  | rem + 1, i, l =>
    let l1 := match ms[i]! with
      | .indc ind =>
        pushIndCtorsLoop rawData consts addr src i (base + i) ctorRootStarts[i]! ind.ctors
          ind.ctors.size 0 l
      | _ => l
    pushMutCtorsLoop rawData consts addr src base ms ctorRootStarts rem (i + 1) l1

private def buildLayoutLoop (rawData : ByteArray) (consts : Array ObjSpan)
    (readArr : Array (Option ReadSlot)) : Nat → Nat → FastLayout → FastLayout
  | 0, _, l => l
  | rem + 1, ci, l =>
    let l1 := match readArr[ci]! with
      | none => l
      | some slot =>
        let addr := spanAddr rawData consts[ci]!
        let c := slot.constant
        let src := l.sources.size
        match c.info with
        | .muts ms =>
          let base := l.refs.size
          let memberIds := rangeAddLoop base ms.size 0 (Array.mkEmpty ms.size)
          let ctorIds := collectCtorIdsLoop ms ms.size 0 (base + ms.size) (Array.mkEmpty ms.size)
          let (lA, ctorStarts) := pushMutMembersLoop rawData consts addr src ms ctorIds ms.size 0 0
            (Array.mkEmpty ms.size) l
          let lB := pushMutCtorsLoop rawData consts addr src base ms ctorStarts ms.size 0 lA
          { lB with sources := lB.sources.push { constant := c, members := memberIds, proofs := slot.proofs } }
        | .defn d =>
          let (lA, id) := layoutPush rawData consts l (.member addr 0) addr (.defn d src 0)
          { lA with sources := lA.sources.push { constant := c, members := #[id], proofs := slot.proofs } }
        | .recr r =>
          let (lA, id) := layoutPush rawData consts l (.member addr 0) addr (.recr r src 0)
          { lA with sources := lA.sources.push { constant := c, members := #[id], proofs := slot.proofs } }
        | .axio a =>
          let (lA, _) := layoutPush rawData consts l (.member addr 0) addr (.axio a src 0)
          { lA with sources := lA.sources.push { constant := c, members := #[], proofs := slot.proofs } }
        | .quot q =>
          let (lA, _) := layoutPush rawData consts l (.member addr 0) addr (.quot q src 0)
          { lA with sources := lA.sources.push { constant := c, members := #[], proofs := slot.proofs } }
        | .cPrj _ | .rPrj _ | .iPrj _ | .dPrj _ =>
          { l with projections := l.projections.push addr }
    buildLayoutLoop rawData consts readArr rem (ci + 1) l1

private def findExtraLoop (extra : Array (IxAddr × CId)) (target : IxAddr) :
    Nat → Nat → Nat → Option CId
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then none
    else
      let mid := (lo + hi) / 2
      let (a, id) := extra[mid]!
      match cmpAddr a target with
      | .eq => some id
      | .lt => findExtraLoop extra target fuel (mid + 1) hi
      | .gt => findExtraLoop extra target fuel lo mid

private def resolveByAddr (rawData : ByteArray) (consts : Array ObjSpan)
    (constToCId : Array (Option CId)) (extraSorted : Array (IxAddr × CId))
    (addr : IxAddr) : Option CId :=
  match findSpanIdx rawData consts addr with
  | some ci => constToCId[ci]!
  | none =>
    if extraSorted.isEmpty then none
    else findExtraLoop extraSorted addr 24 0 extraSorted.size

private def checkProjectionsLoop (rawData : ByteArray) (consts : Array ObjSpan)
    (constToCId : Array (Option CId)) (extraSorted : Array (IxAddr × CId))
    (projs : Array IxAddr) : Nat → Nat → Except String Unit
  | 0, _ => .ok ()
  | rem + 1, i =>
    let a := projs[i]!
    match resolveByAddr rawData consts constToCId extraSorted a with
    | some _ => checkProjectionsLoop rawData consts constToCId extraSorted projs rem (i + 1)
    | none => .error s!"src ingress: projection record {a} names no member of a block in the closure"

/-! ## Fast Lazy `ShareTable` & Direct `_root_.Ixon.Expr` → `Src.STerm` Conversion -/

private structure FastShareTable where
  keys0      : Array (Option (Nat × Nat))
  keysVar    : NatMap (List (UInt64 × Nat × Nat))
  entries    : Array STerm
  expansions : Array (Option Term)
  deriving Inhabited

private def FastShareTable.mkEmpty (nSharing : Nat) : FastShareTable :=
  { keys0 := Array.replicate nSharing none, keysVar := .leaf, entries := #[], expansions := #[] }

private def listVarLookup (v : UInt64) : List (UInt64 × Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | (v', j, h) :: rest => if v == v' then some (j, h) else listVarLookup v rest

private def FastShareTable.lookup (tb : FastShareTable) (i variant : UInt64) : Option (Nat × Nat) :=
  let idx := i.toNat
  if variant == 0 then
    if idx < tb.keys0.size then tb.keys0[idx]! else none
  else
    match tb.keysVar.get? idx with
    | some xs => listVarLookup variant xs
    | none => none

private def FastShareTable.pushEntry (tb : FastShareTable) (i variant : UInt64)
    (t : STerm) (h : Nat) : Nat × FastShareTable :=
  let j := tb.entries.size
  let idx := i.toNat
  let tb1 :=
    if variant == 0 then
      { tb with
        keys0 := if idx < tb.keys0.size then tb.keys0.set! idx (some (j, h)) else tb.keys0
        entries := tb.entries.push t
        expansions := tb.expansions.push none }
    else
      let old := (tb.keysVar.get? idx).getD []
      { tb with
        keysVar := tb.keysVar.insert idx ((variant, j, h) :: old)
        entries := tb.entries.push t
        expansions := tb.expansions.push none }
  (j, tb1)

private def expandSTermAux (entries : Array STerm) :
    Nat → Array (Option Term) → STerm → Term × Array (Option Term)
  | _, memo, .var i => (.var i, memo)
  | _, memo, .sort u => (.sort u, memo)
  | _, memo, .const c us => (.const c us, memo)
  | _, memo, .natLit n => (.natLit n, memo)
  | _, memo, .strLit s => (.strLit s, memo)
  | 0, memo, _ => (Term.unreadProof, memo)
  | fuel + 1, memo, .app f a m r =>
    let (f', m1) := expandSTermAux entries fuel memo f
    let (a', m2) := expandSTermAux entries fuel m1 a
    (.app f' a' m r, m2)
  | fuel + 1, memo, .lam b d t =>
    let (d', m1) := expandSTermAux entries fuel memo d
    let (t', m2) := expandSTermAux entries fuel m1 t
    (.lam b d' t', m2)
  | fuel + 1, memo, .pi b d t =>
    let (d', m1) := expandSTermAux entries fuel memo d
    let (t', m2) := expandSTermAux entries fuel m1 t
    (.pi b d' t', m2)
  | fuel + 1, memo, .letE n lm r t v b =>
    let (t', m1) := expandSTermAux entries fuel memo t
    let (v', m2) := expandSTermAux entries fuel m1 v
    let (b', m3) := expandSTermAux entries fuel m2 b
    (.letE n lm r t' v' b', m3)
  | fuel + 1, memo, .proj s i e =>
    let (e', m1) := expandSTermAux entries fuel memo e
    (.proj s i e', m1)
  | fuel + 1, memo, .ref j =>
    if j < memo.size then
      match memo[j]! with
      | some t => (t, memo)
      | none =>
        let (t, m1) := expandSTermAux entries fuel memo entries[j]!
        (t, m1.set! j (some t))
    else (Term.unreadProof, memo)

private def expandRoot (tb : FastShareTable) (t : STerm) : Term × FastShareTable :=
  let (res, exp1) := expandSTermAux tb.entries (maxTermDepth + tb.entries.size + 16) tb.expansions t
  (res, { tb with expansions := exp1 })

private def u64ArrToNatListLoop (ps : Array UInt64) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | rem + 1, i, acc => u64ArrToNatListLoop ps rem (i + 1) (ps[i]!.toNat :: acc)

private def binderNodeDatumIx : _root_.Ixon.BinderNode → PropWhen
  | .never _ => .never
  | .zero _ => .always
  | .ifAllZero params _ => .allZero (u64ArrToNatListLoop params params.size 0 [])
  | .undecided _ => .never
  | .share _ => .never

private def binderNodeMode? : _root_.Ixon.BinderNode → Option _root_.Ixon.AllMode
  | .never m | .zero m | .ifAllZero _ m | .undecided m => some m
  | .share _ => none

private def blockNodesFast (binders : Array _root_.Ixon.BinderBlock)
    (shared : Bool) (index variant : UInt64) : Option (Array _root_.Ixon.BinderNode) :=
  match findBlockFast binders shared index variant with
  | some i => some binders[i]!.nodes
  | none => none

private structure ConvCtx where
  rawData      : ByteArray
  blobs        : Array ObjSpan
  source       : FastSource
  resolvedRefs : Array (Option CId)

private def resolveUnivsLoop (univs : Array IxCC.Ixon.Univ) (us : Array UInt64) :
    Nat → Nat → List IxCC.Ixon.Univ → Except String (List IxCC.Ixon.Univ)
  | 0, _, acc => .ok acc.reverse
  | rem + 1, i, acc =>
    let idx := us[i]!.toNat
    match univs[idx]? with
    | some u => resolveUnivsLoop univs us rem (i + 1) (u :: acc)
    | none => .error s!"src ingress: universe index {us[i]!} out of range"

private def natFromSliceLELoop (buf : ByteArray) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, pos, acc =>
    natFromSliceLELoop buf rem (pos - 1) (acc * 256 + (buf.get! pos).toNat)

private def decodeNatBlobSlice (buf : ByteArray) (off len : Nat) : Except String Nat :=
  if len == 0 then .error "src ingress: ixon-v5: noncanonical Nat literal blob"
  else
    let last := buf.get! (off + len - 1)
    if last == 0 && len != 1 then .error "src ingress: ixon-v5: noncanonical Nat literal blob"
    else .ok (natFromSliceLELoop buf len (off + len - 1) 0)

private def convH (ctx : ConvCtx) (blkNodes : Array _root_.Ixon.BinderNode) :
    Nat → Nat → _root_.Ixon.Expr → FastShareTable →
    Except String (STerm × Nat × Nat × FastShareTable)
  | 0, _, _, _ => .error "src ingress: expression depth budget exhausted"
  | fuel + 1, ord, e, tb =>
    match e with
    | .sort i =>
      match ctx.source.constant.univs[i.toNat]? with
      | some u => .ok (.sort u, 1, ord, tb)
      | none => .error s!"src ingress: universe index {i} out of range"
    | .var i => .ok (.var i.toNat, 1, ord, tb)
    | .ref i us =>
      match ctx.resolvedRefs[i.toNat]? with
      | some (some cid) =>
        match resolveUnivsLoop ctx.source.constant.univs us us.size 0 [] with
        | .error err => .error err
        | .ok ul => .ok (.const cid ul, 1, ord, tb)
      | some none => .error s!"src ingress: unresolved reference index {i}"
      | none => .error s!"src ingress: reference index {i} out of range"
    | .recur i us =>
      match ctx.source.members[i.toNat]? with
      | none => .error s!"src ingress: recursive member index {i} out of range"
      | some cid =>
        match resolveUnivsLoop ctx.source.constant.univs us us.size 0 [] with
        | .error err => .error err
        | .ok ul => .ok (.const cid ul, 1, ord, tb)
    | .prj i field v =>
      match ctx.resolvedRefs[i.toNat]? with
      | some (some s) =>
        match convH ctx blkNodes fuel ord v tb with
        | .error err => .error err
        | .ok (t, h, ord1, tb1) => .ok (.proj s field.toNat t, h + 1, ord1, tb1)
      | some none => .error s!"src ingress: unresolved reference index {i}"
      | none => .error s!"src ingress: reference index {i} out of range"
    | .str i =>
      match ctx.source.constant.refs[i.toNat]? with
      | none => .error s!"src ingress: reference index {i} out of range"
      | some a =>
        match findSpanIdx ctx.rawData ctx.blobs a with
        | none => .error s!"src ingress: missing blob {a}"
        | some bi =>
          let bsp := ctx.blobs[bi]!
          let bs := ctx.rawData.extract bsp.dataOff (bsp.dataOff + bsp.dataLen)
          match String.fromUTF8? bs with
          | some s => .ok (.strLit s, 1, ord, tb)
          | none => .error "src ingress: string blob is not valid UTF-8"
    | .nat i =>
      match ctx.source.constant.refs[i.toNat]? with
      | none => .error s!"src ingress: reference index {i} out of range"
      | some a =>
        match findSpanIdx ctx.rawData ctx.blobs a with
        | none => .error s!"src ingress: missing blob {a}"
        | some bi =>
          let bsp := ctx.blobs[bi]!
          match decodeNatBlobSlice ctx.rawData bsp.dataOff bsp.dataLen with
          | .ok n => .ok (.natLit n, 1, ord, tb)
          | .error err => .error err
    | .app f a =>
      match convH ctx blkNodes fuel ord f tb with
      | .error err => .error err
      | .ok (tf, hf, ord1, tb1) =>
        match convH ctx blkNodes fuel ord1 a tb1 with
        | .error err => .error err
        | .ok (ta, ha, ord2, tb2) =>
          .ok (.app tf ta .strict .rel, (if hf > ha then hf else ha) + 1, ord2, tb2)
    | .lam d b =>
      match blkNodes[ord]? with
      | none => .error s!"src ingress: missing binder node at ord {ord}"
      | some node =>
        match binderNodeMode? node with
        | none => .error s!"src ingress: share node at lam binder position {ord}"
        | some mode =>
          let pw := binderNodeDatumIx node
          match convH ctx blkNodes fuel (ord + 1) d tb with
          | .error err => .error err
          | .ok (td, hd, ord1, tb1) =>
            match convH ctx blkNodes fuel ord1 b tb1 with
            | .error err => .error err
            | .ok (tbod, hb, ord2, tb2) =>
              .ok (.lam { mode, propWhen := pw } td tbod, (if hd > hb then hd else hb) + 1, ord2, tb2)
    | .all d b =>
      match blkNodes[ord]? with
      | none => .error s!"src ingress: missing binder node at ord {ord}"
      | some node =>
        match binderNodeMode? node with
        | none => .error s!"src ingress: share node at all binder position {ord}"
        | some mode =>
          let pw := binderNodeDatumIx node
          match convH ctx blkNodes fuel (ord + 1) d tb with
          | .error err => .error err
          | .ok (td, hd, ord1, tb1) =>
            match convH ctx blkNodes fuel ord1 b tb1 with
            | .error err => .error err
            | .ok (tbod, hb, ord2, tb2) =>
              .ok (.pi { mode, propWhen := pw } td tbod, (if hd > hb then hd else hb) + 1, ord2, tb2)
    | .letE nonDep mode t v b =>
      match convH ctx blkNodes fuel ord t tb with
      | .error err => .error err
      | .ok (tt, ht, ord1, tb1) =>
        match convH ctx blkNodes fuel ord1 v tb1 with
        | .error err => .error err
        | .ok (tv, hv, ord2, tb2) =>
          match convH ctx blkNodes fuel ord2 b tb2 with
          | .error err => .error err
          | .ok (tbd, hb, ord3, tb3) =>
            let m1 := if hv > hb then hv else hb
            let m2 := if ht > m1 then ht else m1
            .ok (.letE nonDep mode .rel tt tv tbd, m2 + 1, ord3, tb3)
    | .share i =>
      let isBinderful := ctx.source.constant.binderful[i.toNat]?.getD false
      let varRes : Except String (UInt64 × Nat) :=
        if isBinderful then
          match blkNodes[ord]? with
          | some (.share v) => .ok (v, ord + 1)
          | _ => .error s!"src ingress: expected share node at ord {ord}"
        else .ok (0, ord)
      match varRes with
      | .error err => .error err
      | .ok (variant, nextOrd) =>
        match tb.lookup i variant with
        | some (j, h) =>
          if h > fuel then .error "src ingress: expression depth budget exhausted"
          else .ok (.ref j, h, nextOrd, tb)
        | none =>
          match ctx.source.constant.sharing[i.toNat]? with
          | none => .error s!"src ingress: share index {i} out of range"
          | some expansion =>
            let subNodesRes : Except String (Array _root_.Ixon.BinderNode) :=
              if isBinderful then
                match blockNodesFast ctx.source.constant.binders true i variant with
                | some ns => .ok ns
                | none => .error s!"src ingress: missing binder block for share ({i}, {variant})"
              else .ok #[]
            match subNodesRes with
            | .error err => .error err
            | .ok subNodes =>
              match convH ctx subNodes fuel 0 expansion tb with
              | .error err => .error err
              | .ok (t, h, subEnd, tb1) =>
                if subEnd != subNodes.size then
                  .error s!"src ingress: share block ({i}, {variant}) consumed {subEnd} of {subNodes.size} nodes"
                else
                  let (j, tb2) := tb1.pushEntry i variant t h
                  .ok (.ref j, h, nextOrd, tb2)

private def convRootFast (ctx : ConvCtx) (rootIdx : UInt64) (e : _root_.Ixon.Expr)
    (tb : FastShareTable) : Except String (STerm × FastShareTable) :=
  let nodes := (blockNodesFast ctx.source.constant.binders false rootIdx 0).getD #[]
  match convH ctx nodes maxTermDepth 0 e tb with
  | .error err => .error err
  | .ok (t, _, endOrd, tb1) =>
    if endOrd != nodes.size then
      .error s!"src ingress: root block {rootIdx} consumed {endOrd} of {nodes.size} nodes"
    else .ok (t, tb1)

private def convRootExpanded (ctx : ConvCtx) (rootIdx : UInt64) (e : _root_.Ixon.Expr)
    (tb : FastShareTable) : Except String (Term × FastShareTable) :=
  match convRootFast ctx rootIdx e tb with
  | .error err => .error err
  | .ok (st, tb1) => .ok (expandRoot tb1 st)

private def defKindOfIx : _root_.Ix.DefKind → IxCC.Ixon.DefKind
  | .defn => .defn | .opaq => .opaq | .thm => .thm

private def safetyOfIx : _root_.Ix.DefinitionSafety → IxCC.Ixon.DefinitionSafety
  | .unsaf => .unsaf | .safe => .safe | .part => .part

private def quotKindOfIx : _root_.Ix.QuotKind → IxCC.Ixon.QuotKind
  | .type => .type | .ctor => .ctor | .lift => .lift | .ind => .ind

private def majorInductiveFast (items : Array FastItem) (r : _root_.Ixon.Recursor)
    (type : Term) : Option CId :=
  let (binders, _) := type.pis
  let majorIdx := (r.params + r.motives + r.minors + r.indices).toNat
  match binders[majorIdx]? with
  | some (_, dom) =>
    match dom.spine.1 with
    | .const c _ =>
      match items[c]? with
      | some (.indc ..) => some c
      | _ => none
    | _ => none
  | none => none

private def convRulesLoop (ctx : ConvCtx) (addr : IxAddr) (rIdx : UInt64)
    (rules : Array _root_.Ixon.RecursorRule) (ctors : Array CId) :
    Nat → Nat → FastShareTable → Array Rule → Except String (Array Rule × FastShareTable)
  | 0, _, tb, acc => .ok (acc, tb)
  | rem + 1, j, tb, acc =>
    let rule := rules[j]!
    match ctors[j]? with
    | none => .error s!"src ingress: recursor {addr} has more rules than constructors"
    | some ctor =>
      match convRootExpanded ctx (rIdx + 1 + j.toUInt64) rule.rhs tb with
      | .error e => .error e
      | .ok (rhs, tb1) =>
        convRulesLoop ctx addr rIdx rules ctors rem (j + 1) tb1
          (acc.push { ctor, fields := rule.fields.toNat, rhs })

private def preResolveRefsLoop (rawData : ByteArray) (consts : Array ObjSpan)
    (constToCId : Array (Option CId)) (extraSorted : Array (IxAddr × CId))
    (refs : Array IxAddr) : Nat → Nat → Array (Option CId) → Array (Option CId)
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let cid? := resolveByAddr rawData consts constToCId extraSorted refs[i]!
    preResolveRefsLoop rawData consts constToCId extraSorted refs rem (i + 1) (acc.push cid?)

private def convItemsLoop (rawData : ByteArray) (blobs consts : Array ObjSpan)
    (layout : FastLayout) (extraSorted : Array (IxAddr × CId)) :
    Nat → Nat → Option Nat → ConvCtx → FastShareTable →
    Array ConstEntry → NatSet → Except String (Array ConstEntry × NatSet)
  | 0, _, _, _, _, acc, byStmt => .ok (acc, byStmt)
  | rem + 1, id, curSrc, curCtx, tb, acc, byStmt =>
    let item := layout.items[id]!
    let srcIdx := item.src
    let (ctx, tb0, curSrc1) :=
      if curSrc == some srcIdx then (curCtx, tb, curSrc)
      else
        let source := layout.sources[srcIdx]!
        let resolvedRefs := preResolveRefsLoop rawData consts layout.constToCId extraSorted
          source.constant.refs source.constant.refs.size 0 (Array.mkEmpty source.constant.refs.size)
        ({ rawData, blobs, source, resolvedRefs },
         FastShareTable.mkEmpty source.constant.sharing.size,
         some srcIdx)
    let ref := layout.refs[id]!
    let addr := layout.addrs[id]!
    let itemRes : Except String (Decl × FastShareTable × Bool) :=
      match item with
      | .defn d _ rIdx =>
        match convRootExpanded ctx rIdx d.typ tb0 with
        | .error e => .error e
        | .ok (ty, tb1) =>
          if d.kind == .thm then
            if ctx.source.proofs then
              match convRootFast ctx (rIdx + 1) d.value tb1 with
              | .error e => .error e
              | .ok (val, tb2) =>
                .ok (.thm (safetyOfIx d.safety) d.lvls.toNat ty
                      { entries := tb2.entries.toList, root := val }, tb2, false)
            else
              .ok (.thm (safetyOfIx d.safety) d.lvls.toNat ty
                    (Shared.ofTerm Term.unreadProof), tb1, true)
          else
            match convRootExpanded ctx (rIdx + 1) d.value tb1 with
            | .error e => .error e
            | .ok (val, tb2) =>
              .ok (.defn (defKindOfIx d.kind) (safetyOfIx d.safety) d.lvls.toNat ty val, tb2, false)
      | .recr r _ rIdx =>
        match convRootExpanded ctx rIdx r.typ tb0 with
        | .error e => .error e
        | .ok (ty, tb1) =>
          match majorInductiveFast layout.items r ty with
          | none => .error s!"src ingress: recursor {addr} has no inductive major"
          | some ind =>
            let ctors := match layout.items[ind]? with
              | some (.indc _ _ _ cs) => cs
              | _ => #[]
            match convRulesLoop ctx addr rIdx r.rules ctors r.rules.size 0 tb1 (Array.mkEmpty r.rules.size) with
            | .error e => .error e
            | .ok (rules, tb2) =>
              .ok (.recr (!r.isUnsafe) r.k r.lvls.toNat r.params.toNat r.motives.toNat
                    r.minors.toNat r.indices.toNat ind rules.toList ty, tb2, false)
      | .indc ind _ rIdx ctors =>
        match convRootExpanded ctx rIdx ind.typ tb0 with
        | .error e => .error e
        | .ok (ty, tb1) =>
          .ok (.induct (!ind.isUnsafe) ind.lvls.toNat ind.params.toNat ind.indices.toNat
                ty ctors.toList, tb1, false)
      | .ctor c _ rIdx ind =>
        match convRootExpanded ctx rIdx c.typ tb0 with
        | .error e => .error e
        | .ok (ty, tb1) =>
          .ok (.ctor (!c.isUnsafe) c.lvls.toNat ind c.cidx.toNat c.params.toNat
                c.fields.toNat ty, tb1, false)
      | .quot q _ rIdx =>
        match convRootExpanded ctx rIdx q.typ tb0 with
        | .error e => .error e
        | .ok (ty, tb1) => .ok (.quot (quotKindOfIx q.kind) q.lvls.toNat ty, tb1, false)
      | .axio a _ rIdx =>
        match convRootExpanded ctx rIdx a.typ tb0 with
        | .error e => .error e
        | .ok (ty, tb1) => .ok (.axio (!a.isUnsafe) a.lvls.toNat ty, tb1, false)
    match itemRes with
    | .error e => .error e
    | .ok (decl, tbNext, isByStmt) =>
      let byStmt1 := if isByStmt then byStmt.insert id else byStmt
      convItemsLoop rawData blobs consts layout extraSorted rem (id + 1) curSrc1 ctx tbNext
        (acc.push { ref, addr, decl }) byStmt1

private def resolveRootsOutLoop (rawData : ByteArray) (consts : Array ObjSpan)
    (constToCId : Array (Option CId)) (extraSorted : Array (IxAddr × CId))
    (roots : Array IxAddr) : Nat → Nat → Array (IxAddr × CId) → Except String (Array (IxAddr × CId))
  | 0, _, acc => .ok acc
  | rem + 1, i, acc =>
    let root := roots[i]!
    match resolveByAddr rawData consts constToCId extraSorted root with
    | some cid => resolveRootsOutLoop rawData consts constToCId extraSorted roots rem (i + 1) (acc.push (root, cid))
    | none =>
      if (findSpanIdx rawData consts root).isSome then
        .error s!"src ingress: root {root} is not in the closure"
      else
        .error s!"src ingress: root {root} is not a record the artifact stores"

private def resolvePinOpt (rawData : ByteArray) (consts : Array ObjSpan)
    (constToCId : Array (Option CId)) (extraSorted : Array (IxAddr × CId)) :
    Option Nat → Option CId
  | none => none
  | some n => resolveByAddr rawData consts constToCId extraSorted (addrOfNatFast n)

private def resolveWordCtorsLoop (rawData : ByteArray) (consts : Array ObjSpan)
    (constToCId : Array (Option CId)) (extraSorted : Array (IxAddr × CId)) :
    List (Width × Nat) → List (Width × CId) → List (Width × CId)
  | [], acc => acc.reverse
  | (w, n) :: rest, acc =>
    match resolveByAddr rawData consts constToCId extraSorted (addrOfNatFast n) with
    | some c => resolveWordCtorsLoop rawData consts constToCId extraSorted rest ((w, c) :: acc)
    | none => resolveWordCtorsLoop rawData consts constToCId extraSorted rest acc

private def lookupWidthPin (w : Width) : List (Width × Nat) → Option Nat
  | [] => none
  | (w', n) :: rest => if w == w' then some n else lookupWidthPin w rest

private def buildKnownFast (rawData : ByteArray) (consts : Array ObjSpan)
    (constToCId : Array (Option CId)) (extraSorted : Array (IxAddr × CId))
    (pins : Pins) : Known :=
  { nat := resolvePinOpt rawData consts constToCId extraSorted pins.nat
    natZero := resolvePinOpt rawData consts constToCId extraSorted pins.natZero
    natSucc := resolvePinOpt rawData consts constToCId extraSorted pins.natSucc
    natRec := resolvePinOpt rawData consts constToCId extraSorted pins.natRec
    bool := resolvePinOpt rawData consts constToCId extraSorted pins.bool
    boolTrue := resolvePinOpt rawData consts constToCId extraSorted pins.boolTrue
    boolFalse := resolvePinOpt rawData consts constToCId extraSorted pins.boolFalse
    eq := resolvePinOpt rawData consts constToCId extraSorted pins.eq
    decIsFalse := resolvePinOpt rawData consts constToCId extraSorted pins.decIsFalse
    decIsTrue := resolvePinOpt rawData consts constToCId extraSorted pins.decIsTrue
    wordCtors := resolveWordCtorsLoop rawData consts constToCId extraSorted pins.wordCtors []
    bitVecOfFin := resolvePinOpt rawData consts constToCId extraSorted pins.bitVecOfFin
    finMk := resolvePinOpt rawData consts constToCId extraSorted pins.finMk
    arrayMk := resolvePinOpt rawData consts constToCId extraSorted pins.arrayMk
    listNil := resolvePinOpt rawData consts constToCId extraSorted pins.listNil
    listCons := resolvePinOpt rawData consts constToCId extraSorted pins.listCons
    prodMk := resolvePinOpt rawData consts constToCId extraSorted pins.prodMk
    uint64 := resolvePinOpt rawData consts constToCId extraSorted (lookupWidthPin .w64 pins.wordTypes)
    stringOfByteArray := resolvePinOpt rawData consts constToCId extraSorted pins.stringOfByteArray
    byteArrayMk := resolvePinOpt rawData consts constToCId extraSorted pins.byteArrayMk
    uint8 := resolvePinOpt rawData consts constToCId extraSorted (lookupWidthPin .w8 pins.wordTypes)
    pins }

/-! ## Entry Point -/

private def collectProposalEqns (props : Array IxCC.Src.Proposal) :
    Nat → Nat → Array (IxAddr × IxAddr) → Array (IxAddr × IxAddr)
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let p := props[i]!
    let acc := match p.theorem? with | some t => acc.push (p.subject, t) | none => acc
    let acc := match p.checker? with | some c => acc.push (p.subject, c) | none => acc
    let acc := match p.comp? with | some cp => acc.push (p.subject, cp) | none => acc
    collectProposalEqns props rem (i + 1) acc

private def pushRootAddrsLoop (namedRoots : Array (IxAddr × Option String)) :
    Nat → Nat → Array IxAddr → Array IxAddr
  | 0, _, acc => acc
  | rem + 1, i, acc => pushRootAddrsLoop namedRoots rem (i + 1) (acc.push namedRoots[i]!.1)

private def pushSeedsQueueLoop (seeds : Array IxAddr) (proofs : Bool) :
    Nat → Nat → Array (IxAddr × Bool × IxAddr) → Array (IxAddr × Bool × IxAddr)
  | 0, _, q => q
  | rem + 1, i, q =>
    let a := seeds[i]!
    pushSeedsQueueLoop seeds proofs rem (i + 1) (q.push (a, proofs, a))

private def pushNatCandsQueueLoop (cands : Array (IxAddr × IxAddr)) :
    Nat → Nat → Array (IxAddr × Bool × IxAddr) → Array (IxAddr × Bool × IxAddr)
  | 0, _, q => q
  | rem + 1, i, q =>
    let a := cands[i]!.1
    pushNatCandsQueueLoop cands rem (i + 1) (q.push (a, false, a))

private def pushNatCandsProofQueueLoop (cands : Array (IxAddr × IxAddr)) :
    Nat → Nat → Array (IxAddr × Bool × IxAddr) → Array (IxAddr × Bool × IxAddr)
  | 0, _, q => q
  | rem + 1, i, q =>
    let a := cands[i]!.2
    pushNatCandsProofQueueLoop cands rem (i + 1) (q.push (a, true, a))

private def extraPairLt (a b : IxAddr × CId) : Bool := cmpAddr a.1 b.1 == .lt

private def handleReadConsts (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeHintsOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let rootAddrs := pushRootAddrsLoop inp.namedRoots inp.namedRoots.size 0 (Array.mkEmpty inp.namedRoots.size)
    let pinned := pinnedAddressesFast inp.pins
    let q0 := pushSeedsQueueLoop rootAddrs false rootAddrs.size 0 #[]
    let q1 := pushSeedsQueueLoop pinned false pinned.size 0 q0
    let q2 := if inp.natCands.isEmpty then q1
              else pushNatCandsQueueLoop inp.natCands inp.natCands.size 0 q1
    let initQueue := if inp.natCands.isEmpty then q2
                     else pushNatCandsProofQueueLoop inp.natCands inp.natCands.size 0 q2
    let eqns := collectProposalEqns inp.proposals inp.proposals.size 0 #[]
    let eqnGroups := buildEqnGroups eqns
    let initRead : Array (Option ReadSlot) := Array.replicate inp.consts.size none
    match reachLoopFast inp.rawData inp.consts eqnGroups 4294967296 0 initQueue initRead with
    | .error e => .error (1, e)
    | .ok readArr =>
      let initLayout : FastLayout :=
        { refs := #[], addrs := #[], items := #[], sources := #[],
          constToCId := Array.replicate inp.consts.size none,
          extraByAddr := #[], projections := #[] }
      let layout := buildLayoutLoop inp.rawData inp.consts readArr inp.consts.size 0 initLayout
      let extraSorted :=
        if layout.extraByAddr.isEmpty then #[]
        else (msort extraPairLt layout.extraByAddr.toList).toArray
      match checkProjectionsLoop inp.rawData inp.consts layout.constToCId extraSorted
          layout.projections layout.projections.size 0 with
      | .error e => .error (1, e)
      | .ok () =>
        let dummyCtx : ConvCtx :=
          { rawData := inp.rawData, blobs := inp.blobs,
            source := default, resolvedRefs := #[] }
        match convItemsLoop inp.rawData inp.blobs inp.consts layout extraSorted
            layout.items.size 0 none dummyCtx (FastShareTable.mkEmpty 0)
            (Array.mkEmpty layout.items.size) .leaf with
        | .error e => .error (1, e)
        | .ok (constEntries, byStatement) =>
          match resolveRootsOutLoop inp.rawData inp.consts layout.constToCId extraSorted
              rootAddrs rootAddrs.size 0 (Array.mkEmpty rootAddrs.size) with
          | .error e => .error (1, e)
          | .ok rootIds =>
            let known := buildKnownFast inp.rawData inp.consts layout.constToCId extraSorted inp.pins
            let p : Program :=
              { Program.ofConsts constEntries.toList with
                roots := rootIds.toList, byStatement, known }
            let out : IngressOut :=
              { cmd := inp.cmd
                flags := inp.flags
                packTail := inp.packTail
                names := inp.names
                nUser := p.roots.length
                natEntries := []
                natDiags := []
                natRepEqns := inp.natRepEqns
                natCands := inp.natCands
                proposals := inp.proposals
                program := p }
            let payload := encodeIngressOut out
            .ok (s!"readConsts: consts={p.size} wire={payload.size}B", payload)

def stageReadConstsRun (req : ByteArray) : ByteArray :=
  match handleReadConsts req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxOS.SelfHost.StageReadConsts
