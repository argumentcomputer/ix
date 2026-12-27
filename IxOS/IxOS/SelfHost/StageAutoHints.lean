import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.V3EnvCodec
import IxOS.SelfHost.HintsCodec
import IxCC.Src.Pinned
import IxCC.Src.Table.Array
import IxCK.Kernel.Ixon.RoleTable

/-!
# Self-Hosted Compiler Stage 1: Single-Pass First-Order Zero-`AddrMap` AutoHints (`DecodedEnvOut` → `HintsOut`)

100% `Std.HashMap`-free, `AddrMap`-free, `while`-free, `do`-free, closure-free single-pass auto-discovery:
- Decodes `DecodedEnvOut` zero-copy and decodes the `0xE8 0x03` role binding into `Src.Pins`.
- Scans `inp.consts` (already strictly ascending by 64-byte `B2M16` address) in ONE pass directly
  over `inp.rawData`, rejecting ~90% of standalone theorems immediately via
  `quickRejectStandaloneTyp` before skipping proof terms or scanning `sharing`/`refs`.
- Discovers `.array`, `.natRep`, `.word`, `.eqn` proposals, `natCands`, and `natRepEqns`
  simultaneously with 100% bit-for-bit identical deterministic output to `IxCC.Src.AutoHints`.
- Uses first-order `ThmCtx` (no `resolve`/`refAt`/`readOne` closures), `O(log N)` binary search
  (`findSpanIdx`), and flat `constIdx`-indexed arrays instead of 65-bit-bignum `AddrMap`.
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageAutoHints

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.V3EnvCodec
open IxOS.SelfHost.HintsCodec
open IxCC.Src (Proposal ProposalKind Width WordOp ArrayOp PrimOp Pins NatMap)

/-! ## Role Binding Decoder (`0xE8 0x03` → `Src.Pins`) -/

private def addrNatAtLoop (bytes : ByteArray) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc => addrNatAtLoop bytes rem (i + 1) (acc * 256 + (bytes.get! i).toNat)

private def readBoundRolesLoop (bytes : ByteArray) :
    Nat → Nat → Option Nat → NatMap Nat → Except String (NatMap Nat)
  | 0, _, _, m => .ok m
  | rem + 1, off, prev, m =>
    let rIdx := (bytes.get! off).toNat
    let okOrder := match prev with | none => true | some p => p < rIdx
    if !okOrder then .error "role binding: role indices not strictly increasing"
    else if off + 65 > bytes.size then
      .error "role binding: truncated role address"
    else
      let n := addrNatAtLoop bytes 64 (off + 1) 0
      readBoundRolesLoop bytes rem (off + 65) (some rIdx) (m.insert rIdx n)

private def mapPrimRoles (m : NatMap Nat) :
    List (PrimOp × Ix.Kernel.Role) → List (PrimOp × Nat) → List (PrimOp × Nat)
  | [], acc => acc.reverse
  | (op, r) :: rest, acc =>
    match m.get? r.idx with
    | some n => mapPrimRoles m rest ((op, n) :: acc)
    | none => mapPrimRoles m rest acc

private def mapStdAxiomRoles (m : NatMap Nat) :
    List (String × Ix.Kernel.Role) → List Nat → List Nat
  | [], acc => acc.reverse
  | (_, r) :: rest, acc =>
    match m.get? r.idx with
    | some n => mapStdAxiomRoles m rest (n :: acc)
    | none => mapStdAxiomRoles m rest acc

private def optNatGt256 : Option Nat → Bool
  | some v => v > (1 <<< 256)
  | none => false

private def hasPinInConsts (rawData : ByteArray) (consts : Array ObjSpan) : Option Nat → Bool
  | none => false
  | some n => (findSpanIdx rawData consts (addrOfNatFast n)).isSome

private def pinsOfBinding (rawData : ByteArray) (consts : Array ObjSpan)
    (binding : Option IxCC.Ixon.V3.Binding) : Except String Pins :=
  match binding with
  | none =>
    if hasPinInConsts rawData consts Pins.v437B2M16.decIsTrue ||
        hasPinInConsts rawData consts Pins.v437B2M16.decIsFalse then
      .ok Pins.v437B2M16
    else if hasPinInConsts rawData consts Pins.v437.decIsTrue ||
        hasPinInConsts rawData consts Pins.v437.decIsFalse then
      .ok Pins.v437
    else
      .ok Pins.fixed
  | some bd =>
    let bytes := bd.bytes
    if bytes.size < 4 || bytes.get! 0 != 0xE8 || bytes.get! 1 != 0x03 then
      .error "role binding: invalid header (expected 0xE8 0x03)"
    else
      let n := (bytes.get! 3).toNat
      if bytes.size < 4 + n * 65 then
        .error "role binding: truncated bound role table"
      else match readBoundRolesLoop bytes n 4 none .leaf with
        | .error e => .error e
        | .ok m =>
          let decT := m.get? Ix.Kernel.Role.decidableIsTrue.idx
          let decF := m.get? Ix.Kernel.Role.decidableIsFalse.idx
          let natP := m.get? Ix.Kernel.Role.nat.idx
          let isV437B2M16 := decT == Pins.v437B2M16.decIsTrue ||
            decF == Pins.v437B2M16.decIsFalse || optNatGt256 natP
          let isV437 := decT == Pins.v437.decIsTrue || decF == Pins.v437.decIsFalse
          let fx := if isV437B2M16 then Pins.v437B2M16 else if isV437 then Pins.v437 else Pins.fixed
          .ok {
            nat               := natP
            natZero           := m.get? Ix.Kernel.Role.natZero.idx
            natSucc           := m.get? Ix.Kernel.Role.natSucc.idx
            natRec            := m.get? Ix.Kernel.Role.natRec.idx
            bool              := m.get? Ix.Kernel.Role.bool.idx
            boolTrue          := m.get? Ix.Kernel.Role.boolTrue.idx
            boolFalse         := m.get? Ix.Kernel.Role.boolFalse.idx
            eq                := m.get? Ix.Kernel.Role.eq.idx
            decIsFalse        := decF
            decIsTrue         := decT
            prims             := mapPrimRoles m IxCC.Src.Pinned.primRoles []
            stdAxioms         := mapStdAxiomRoles m IxCC.Src.Pinned.stdAxiomRoles []
            opaqueByValue     := fx.opaqueByValue
            natLe             := m.get? Ix.Kernel.Role.natLe.idx
            wordTypes         := fx.wordTypes
            wordCtors         := fx.wordCtors
            bitVecOfFin       := fx.bitVecOfFin
            finMk             := fx.finMk
            wordOps           := fx.wordOps
            arrayMk           := fx.arrayMk
            listNil           := fx.listNil
            listCons          := fx.listCons
            prodMk            := fx.prodMk
            stringOfByteArray := fx.stringOfByteArray
            byteArrayMk       := fx.byteArrayMk
          }

/-! ## Direct-Cursor First-Order Ixon TagN / Expr Reader & Zero-Alloc Skipper -/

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

private def readTagN0 (buf : ByteArray) (pos endOff : Nat) : Option (UInt64 × Nat) :=
  if pos ≥ endOff then none
  else
    let b := buf.get! pos
    if b < 128 then some (b.toUInt64, pos + 1)
    else if b < 192 then
      if pos + 2 > endOff then none
      else some ((128 : UInt64) + (((b - 128).toUInt64 <<< 8) ||| (buf.get! (pos + 1)).toUInt64), pos + 2)
    else if b == 192 then
      if pos + 3 > endOff then none
      else some (16512 + readLE2 buf (pos + 1), pos + 3)
    else if b == 193 then
      if pos + 4 > endOff then none
      else some (82048 + readLE3 buf (pos + 1), pos + 4)
    else if b == 194 then
      if pos + 5 > endOff then none
      else some (16859264 + readLE4 buf (pos + 1), pos + 5)
    else if b == 195 then
      if pos + 9 > endOff then none
      else
        let x := readLE8 buf (pos + 1)
        if x ≤ (18446744069397725055 : UInt64) then some (4311826560 + x, pos + 9)
        else none
    else none

private def readTagN4 (buf : ByteArray) (pos endOff : Nat) : Option (UInt8 × UInt64 × Nat) :=
  if pos ≥ endOff then none
  else
    let b := buf.get! pos
    let flag := b >>> 4
    let p := b &&& 0x0F
    if p < 8 then some (flag, p.toUInt64, pos + 1)
    else if p < 12 then
      if pos + 2 > endOff then none
      else some (flag, (8 : UInt64) + (((p - 8).toUInt64 <<< 8) ||| (buf.get! (pos + 1)).toUInt64), pos + 2)
    else if p == 12 then
      if pos + 3 > endOff then none
      else some (flag, 1032 + readLE2 buf (pos + 1), pos + 3)
    else if p == 13 then
      if pos + 4 > endOff then none
      else some (flag, 66568 + readLE3 buf (pos + 1), pos + 4)
    else if p == 14 then
      if pos + 5 > endOff then none
      else some (flag, 16843784 + readLE4 buf (pos + 1), pos + 5)
    else
      if pos + 9 > endOff then none
      else
        let x := readLE8 buf (pos + 1)
        if x ≤ (18446744069397740535 : UInt64) then some (flag, 4311811080 + x, pos + 9)
        else none

@[inline] private def skipTagN0At (buf : ByteArray) (pos endOff : Nat) : Nat :=
  if pos < endOff then
    let b := (buf.get! pos).toNat
    if b < 128 then pos + 1
    else if b < 192 then if pos + 2 ≤ endOff then pos + 2 else endOff + 1
    else if b == 192 then if pos + 3 ≤ endOff then pos + 3 else endOff + 1
    else if b == 193 then if pos + 4 ≤ endOff then pos + 4 else endOff + 1
    else if b == 194 then if pos + 5 ≤ endOff then pos + 5 else endOff + 1
    else if b == 195 then if pos + 9 ≤ endOff then pos + 9 else endOff + 1
    else endOff + 1
  else endOff + 1

private def skipTagN0sAt (buf : ByteArray) (endOff : Nat) : Nat → Nat → Nat
  | 0, pos => pos
  | count + 1, pos =>
    let next := skipTagN0At buf pos endOff
    if next > endOff then endOff + 1
    else skipTagN0sAt buf endOff count next

private def skipExprFastAux (buf : ByteArray) (endOff : Nat) : Nat → Nat → Nat → Nat
  | _, 0, pos => pos
  | 0, _ + 1, _ => endOff + 1
  | fuel + 1, rem + 1, pos =>
    if pos ≥ endOff then endOff + 1
    else
      let b := (buf.get! pos).toNat
      let flag := b >>> 4
      let p := b &&& 0x0F
      match flag with
      | 0x0 | 0x1 | 0x5 | 0x6 | 0xB =>
        let next :=
          if p < 8 then pos + 1
          else if p < 12 then pos + 2
          else if p == 12 then pos + 3
          else if p == 13 then pos + 4
          else if p == 14 then pos + 5
          else pos + 9
        if next > endOff then endOff + 1
        else skipExprFastAux buf endOff fuel rem next
      | 0x2 | 0x3 =>
        match readTagN4 buf pos endOff with
        | none => endOff + 1
        | some (_, valU, next1) =>
          let val := valU.toNat
          if val > endOff - next1 then endOff + 1
          else
            let next2 := skipTagN0sAt buf endOff (val + 1) next1
            if next2 > endOff then endOff + 1
            else skipExprFastAux buf endOff fuel rem next2
      | 0x4 =>
        let next1 :=
          if p < 8 then pos + 1
          else if p < 12 then pos + 2
          else if p == 12 then pos + 3
          else if p == 13 then pos + 4
          else if p == 14 then pos + 5
          else pos + 9
        if next1 > endOff then endOff + 1
        else
          let next2 := skipTagN0At buf next1 endOff
          if next2 > endOff then endOff + 1
          else skipExprFastAux buf endOff fuel (rem + 1) next2
      | 0x7 | 0x8 | 0x9 =>
        match readTagN4 buf pos endOff with
        | none => endOff + 1
        | some (_, valU, next) =>
          let val := valU.toNat
          if val == 0 || val > endOff - next then endOff + 1
          else skipExprFastAux buf endOff fuel (rem + val + 1) next
      | 0xA =>
        let next :=
          if p < 8 then pos + 1
          else if p < 12 then pos + 2
          else if p == 12 then pos + 3
          else if p == 13 then pos + 4
          else if p == 14 then pos + 5
          else pos + 9
        if next > endOff then endOff + 1
        else skipExprFastAux buf endOff fuel (rem + 3) next
      | _ => endOff + 1

private def skipExprAt (buf : ByteArray) (pos endOff : Nat) : Option Nat :=
  let next := skipExprFastAux buf endOff (endOff - pos + 1) 1 pos
  if next > endOff then none else some next

private def readTagN0ArrayLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Array UInt64 → Option (Array UInt64 × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    match readTagN0 buf pos endOff with
    | none => none
    | some (v, pos1) => readTagN0ArrayLoop buf endOff rem pos1 (acc.push v)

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
    let x := vals.back!
    popBindersRev rem vals.pop (x :: acc)

/-- Explicit-stack first-order expression reader (zero closures!). -/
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
    Nat → Nat → Array REOp → Array _root_.Ixon.Expr → Option (_root_.Ixon.Expr × Nat)
  | 0, _, _, _ => none
  | fuel + 1, pos, stk, vals =>
    if stk.isEmpty then
      if vals.size == 1 then some (vals[0]!, pos) else none
    else
      let op := stk.back!
      let stk := stk.pop
      match op with
      | .read =>
        match readTagN4 buf pos endOff with
        | none => none
        | some (flag, val, pos1) =>
          match flag with
          | 0x0 => readExprLoop buf endOff fuel pos1 stk (vals.push (.sort val))
          | 0x1 => readExprLoop buf endOff fuel pos1 stk (vals.push (.var val))
          | 0x2 =>
            match readTagN0 buf pos1 endOff with
            | none => none
            | some (refIdx, pos2) =>
              let k := val.toNat
              if k > endOff - pos2 then none
              else match readTagN0ArrayLoop buf endOff k pos2 (Array.mkEmpty k) with
                | none => none
                | some (us, pos3) => readExprLoop buf endOff fuel pos3 stk (vals.push (.ref refIdx us))
          | 0x3 =>
            match readTagN0 buf pos1 endOff with
            | none => none
            | some (recIdx, pos2) =>
              let k := val.toNat
              if k > endOff - pos2 then none
              else match readTagN0ArrayLoop buf endOff k pos2 (Array.mkEmpty k) with
                | none => none
                | some (us, pos3) => readExprLoop buf endOff fuel pos3 stk (vals.push (.recur recIdx us))
          | 0x4 =>
            match readTagN0 buf pos1 endOff with
            | none => none
            | some (tyIdx, pos2) =>
              readExprLoop buf endOff fuel pos2 ((stk.push (.prjEnd tyIdx val)).push .read) vals
          | 0x5 => readExprLoop buf endOff fuel pos1 stk (vals.push (.str val))
          | 0x6 => readExprLoop buf endOff fuel pos1 stk (vals.push (.nat val))
          | 0x7 =>
            let k := val.toNat
            if k == 0 || k > endOff - pos1 then none
            else readExprLoop buf endOff fuel pos1 ((stk.push (.appBase k)).push .read) vals
          | 0x8 =>
            let k := val.toNat
            if k == 0 || k > endOff - pos1 then none
            else readExprLoop buf endOff fuel pos1 ((stk.push (.lamRest (k - 1) k)).push .read) vals
          | 0x9 =>
            let k := val.toNat
            if k == 0 || k > endOff - pos1 then none
            else readExprLoop buf endOff fuel pos1 ((stk.push (.allRest (k - 1) k)).push .read) vals
          | 0xA =>
            match _root_.Ixon.LetMode.ofHeader? val with
            | none => none
            | some (nonDep, mode) =>
              readExprLoop buf endOff fuel pos1
                ((((stk.push (.letEnd nonDep mode)).push .read).push .read).push .read) vals
          | 0xB => readExprLoop buf endOff fuel pos1 stk (vals.push (.share val))
          | _ => none
      | .appBase k =>
        match vals.back! with
        | .app .. => none
        | _ => readExprLoop buf endOff fuel pos ((stk.push (.appArg (k - 1))).push .read) vals
      | .appArg rem =>
        let arg := vals.back!
        let vals1 := vals.pop
        let fn := vals1.back!
        let vals2 := vals1.pop.push (.app fn arg)
        if rem == 0 then readExprLoop buf endOff fuel pos stk vals2
        else readExprLoop buf endOff fuel pos ((stk.push (.appArg (rem - 1))).push .read) vals2
      | .lamRest rem k =>
        if rem == 0 then readExprLoop buf endOff fuel pos ((stk.push (.lamEnd k)).push .read) vals
        else readExprLoop buf endOff fuel pos ((stk.push (.lamRest (rem - 1) k)).push .read) vals
      | .lamEnd k =>
        let body := vals.back!
        match body with
        | .lam .. => none
        | _ =>
          let (bs, vals1) := popBindersRev k vals.pop []
          readExprLoop buf endOff fuel pos stk (vals1.push (foldLamBinders bs body))
      | .allRest rem k =>
        if rem == 0 then readExprLoop buf endOff fuel pos ((stk.push (.allEnd k)).push .read) vals
        else readExprLoop buf endOff fuel pos ((stk.push (.allRest (rem - 1) k)).push .read) vals
      | .allEnd k =>
        let body := vals.back!
        match body with
        | .all .. => none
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

private def readExprAt (buf : ByteArray) (pos endOff : Nat) : Option (_root_.Ixon.Expr × Nat) :=
  readExprLoop buf endOff ((endOff - pos) * 4 + 32) pos #[.read] #[]

private def skipCtorsAt (buf : ByteArray) (endOff : Nat) : Nat → Nat → Option Nat
  | 0, pos => some pos
  | rem + 1, pos =>
    if pos ≥ endOff then none
    else
      let flags := buf.get! pos
      let pos1 := skipTagN0sAt buf endOff 3 (pos + 1)
      if pos1 > endOff then none
      else match readTagN0 buf pos1 endOff with
        | none => none
        | some (fields, pos2) =>
          let pos3 := if (flags &&& 2) == 2 then pos2 + fields.toNat else pos2
          if pos3 > endOff then none
          else match skipExprAt buf pos3 endOff with
            | none => none
            | some pos4 => skipCtorsAt buf endOff rem pos4

private def skipInductiveAt (buf : ByteArray) (pos endOff : Nat) : Option Nat :=
  if pos ≥ endOff then none
  else
    let pos1 := skipTagN0sAt buf endOff 3 (pos + 1)
    if pos1 > endOff then none
    else match skipExprAt buf pos1 endOff with
      | none => none
      | some pos2 =>
        match readTagN0 buf pos2 endOff with
        | none => none
        | some (nc, pos3) =>
          if nc.toNat > (endOff - pos3) / 6 then none
          else skipCtorsAt buf endOff nc.toNat pos3

private def skipRulesAt (buf : ByteArray) (endOff : Nat) : Nat → Nat → Option Nat
  | 0, pos => some pos
  | rem + 1, pos =>
    let pos1 := skipTagN0At buf pos endOff
    if pos1 > endOff then none
    else match skipExprAt buf pos1 endOff with
      | none => none
      | some pos2 => skipRulesAt buf endOff rem pos2

private def skipRecursorAt (buf : ByteArray) (pos endOff : Nat) : Option Nat :=
  if pos ≥ endOff then none
  else
    let pos1 := skipTagN0sAt buf endOff 5 (pos + 1)
    if pos1 > endOff then none
    else match skipExprAt buf pos1 endOff with
      | none => none
      | some pos2 =>
        match readTagN0 buf pos2 endOff with
        | none => none
        | some (nr, pos3) =>
          if nr.toNat > (endOff - pos3) / 2 then none
          else skipRulesAt buf endOff nr.toNat pos3

private def skipMutConstAt (buf : ByteArray) (pos endOff : Nat) : Option Nat :=
  if pos ≥ endOff then none
  else match buf.get! pos with
    | 0 =>
      if pos + 1 ≥ endOff then none
      else
        let pos1 := skipTagN0At buf (pos + 2) endOff
        if pos1 > endOff then none
        else match skipExprAt buf pos1 endOff with
          | none => none
          | some pos2 => skipExprAt buf pos2 endOff
    | 1 => skipInductiveAt buf (pos + 1) endOff
    | 2 => skipRecursorAt buf (pos + 1) endOff
    | _ => none

private def skipMutConstsLoop (buf : ByteArray) (endOff : Nat) : Nat → Nat → Option Nat
  | 0, pos => some pos
  | rem + 1, pos =>
    match skipMutConstAt buf pos endOff with
    | none => none
    | some pos1 => skipMutConstsLoop buf endOff rem pos1

/-! ## Checking Whether an Address Is a Safe Definition (Zero `AddrMap`) -/

private def checkMutMemberSafeDefn (buf : ByteArray) (off endOff memberIdx : Nat)
    (expectedLvls : UInt64) : Bool :=
  match readTagN4 buf off endOff with
  | none => false
  | some (flag, cntU, pos1) =>
    if flag != _root_.Ixon.Constant.FLAG_MUTS || memberIdx ≥ cntU.toNat then false
    else match skipMutConstsLoop buf endOff memberIdx pos1 with
      | none => false
      | some pos2 =>
        if pos2 + 2 > endOff then false
        else if buf.get! pos2 != 0 then false
        else if (buf.get! (pos2 + 1) &&& 0x0F) != 0x01 then false
        else match readTagN0 buf (pos2 + 2) endOff with
          | some (lvls, _) => lvls == expectedLvls
          | none => false

private def isSafeDefnWithLvls (rawData : ByteArray) (consts : Array ObjSpan)
    (fAddr : IxAddr) (expectedLvls : UInt64) : Option Nat :=
  match findSpanIdx rawData consts fAddr with
  | none => none
  | some ci =>
    let sp := consts[ci]!
    let off := sp.dataOff
    let endOff := off + sp.dataLen
    if sp.dataLen ≥ 2 && rawData.get! off == 0xD0 then
      if (rawData.get! (off + 1) &&& 0x0F) != 0x01 then none
      else match readTagN0 rawData (off + 2) endOff with
        | some (lvls, _) => if lvls == expectedLvls then some ci else none
        | none => none
    else if sp.dataLen ≥ 66 && rawData.get! off == 0xD7 then
      match readTagN0 rawData (off + 1) endOff with
      | none => none
      | some (idxU, pos1) =>
        if pos1 + 64 > endOff then none
        else match IxCC.Ixon.Address.ofBytes? (rawData.extract pos1 (pos1 + 64)) with
          | none => none
          | some blkAddr =>
            match findSpanIdx rawData consts blkAddr with
            | none => none
            | some bci =>
              let bsp := consts[bci]!
              if checkMutMemberSafeDefn rawData bsp.dataOff (bsp.dataOff + bsp.dataLen)
                  idxU.toNat expectedLvls then some ci
              else none
    else none

/-! ## First-Order Theorem Context & Expression Helpers (Zero Closures!) -/

private structure ThmCtx where
  buf       : ByteArray
  endOff    : Nat
  needShare : Bool
  offsets   : Array Nat
  refsOff   : Nat
  numRefs   : Nat

private def emptyThmCtx : ThmCtx :=
  { buf := ByteArray.empty, endOff := 0, needShare := false, offsets := #[], refsOff := 0, numRefs := 0 }

private def tcResolve (tc : ThmCtx) (i : UInt64) : Option _root_.Ixon.Expr :=
  if !tc.needShare then none
  else match tc.offsets[i.toNat]? with
    | none => none
    | some off => match readExprAt tc.buf off tc.endOff with
      | some (e, _) => some e
      | none => none

private def tcRefAt (tc : ThmCtx) (i : UInt64) : Option IxAddr :=
  if i.toNat < tc.numRefs then
    let start := tc.refsOff + i.toNat * 64
    IxCC.Ixon.Address.ofBytes? (tc.buf.extract start (start + 64))
  else none

private def exprHasShareLoop : Nat → List _root_.Ixon.Expr → Bool
  | 0, _ => true
  | _, [] => false
  | fuel + 1, e :: rest =>
    match e with
    | .share _ => true
    | .prj _ _ x => exprHasShareLoop fuel (x :: rest)
    | .app f a => exprHasShareLoop fuel (f :: a :: rest)
    | .lam t b | .all t b => exprHasShareLoop fuel (t :: b :: rest)
    | .letE _ _ t v b => exprHasShareLoop fuel (t :: v :: b :: rest)
    | _ => exprHasShareLoop fuel rest

private def exprHasShare (e : _root_.Ixon.Expr) : Bool :=
  exprHasShareLoop 65536 [e]

private def unshare (tc : ThmCtx) : Nat → _root_.Ixon.Expr → _root_.Ixon.Expr
  | 0, e => e
  | fuel + 1, .share i =>
    match tcResolve tc i with
    | some e' => unshare tc fuel e'
    | none => .share i
  | _, e => e

private def stripAlls (tc : ThmCtx) : Nat → Nat → _root_.Ixon.Expr → Nat × _root_.Ixon.Expr
  | 0, k, e => (k, e)
  | fuel + 1, k, e =>
    match unshare tc 64 e with
    | .all _ body => stripAlls tc fuel (k + 1) body
    | e' => (k, e')

private def spineUnshared (tc : ThmCtx) :
    Nat → _root_.Ixon.Expr → List _root_.Ixon.Expr → _root_.Ixon.Expr × Array _root_.Ixon.Expr
  | 0, e, acc => (e, acc.toArray)
  | fuel + 1, e, acc =>
    match unshare tc 64 e with
    | .app f a => spineUnshared tc fuel f (a :: acc)
    | e' => (e', acc.toArray)

private def isVar (tc : ThmCtx) (e : _root_.Ixon.Expr) (idx : Nat) : Bool :=
  match unshare tc 64 e with
  | .var j => j.toNat == idx
  | _ => false

@[inline] private def addrEqFast (a b : IxAddr) : Bool :=
  match cmpAddr a b with | .eq => true | _ => false

@[inline] private def optAddrEq (a? : Option IxAddr) (b : IxAddr) : Bool :=
  match a? with
  | some a => addrEqFast a b
  | none => false

private def isOfNatVar (tc : ThmCtx) (ofNatAddr? : Option IxAddr)
    (e : _root_.Ixon.Expr) (idx : Nat) : Bool :=
  match spineUnshared tc 64 e [] with
  | (.ref rIdx us, args) =>
    us.isEmpty && args.size == 1 &&
      (match ofNatAddr? with
       | some a => optAddrEq (tcRefAt tc rIdx) a
       | none => false) &&
      isVar tc (args[0]!) idx
  | _ => false

private def quickRejectStandaloneTyp (typ : _root_.Ixon.Expr) : Bool :=
  let (_, body) := stripAlls emptyThmCtx 2048 0 typ
  match body with
  | .share _ => false
  | _ =>
    let (eqHead, eqArgs) := spineUnshared emptyThmCtx 2048 body []
    match eqHead with
    | .share _ => false
    | .ref _ us =>
      if us.size != 1 || eqArgs.size != 3 then true
      else
        let (lhsHead, _) := spineUnshared emptyThmCtx 2048 (eqArgs[1]!) []
        match lhsHead with
        | .share _ | .ref _ _ => false
        | _ => true
    | _ => true

private def stripLetBody (tc : ThmCtx) : Nat → _root_.Ixon.Expr → _root_.Ixon.Expr
  | 0, e => e
  | fuel + 1, e =>
    match unshare tc 64 e with
    | .letE _ _ _ _ b => stripLetBody tc fuel b
    | e' => e'

private def isUnguardedSelfRhs (tc : ThmCtx) (blockAddr? : Option IxAddr)
    (fAddr : IxAddr) (rhs : _root_.Ixon.Expr) : Bool :=
  let (head, _) := spineUnshared tc 2048 (stripLetBody tc 2048 rhs) []
  match head with
  | .ref idx _ => optAddrEq (tcRefAt tc idx) fAddr
  | .recur idx _ =>
    match blockAddr? with
    | some ba => addrEqFast (b2m16DPrjAddr ba idx) fAddr
    | none => false
  | _ => false

/-! ## Compact Zero-`AddrMap` Pin Index (First-Order) -/

private structure PinIndex where
  eqAddr?      : Option IxAddr
  wordOps      : Array (IxAddr × Width × WordOp)
  wordOfNat    : List (Width × IxAddr)
  wordToNat    : List (Width × IxAddr)
  u64Type?     : Option IxAddr
  natDiv?      : Option IxAddr
  natMod?      : Option IxAddr
  natSub?      : Option IxAddr
  natBeq?      : Option IxAddr
  natBle?      : Option IxAddr
  natSucc?     : Option IxAddr
  conds        : List IxAddr
  arrayOps     : List IxAddr
  arrayToLists : List IxAddr
  natRepTo     : List IxAddr
  natRepOfs    : List IxAddr
  prims        : List IxAddr

private def optAddrFast : Option Nat → Option IxAddr
  | none => none
  | some n => some (addrOfNatFast n)

private def widthEqFast : Width → Width → Bool
  | .w8, .w8 | .w16, .w16 | .w32, .w32 | .w64, .w64 => true
  | _, _ => false

private def lookupWidthAddr (w : Width) : List (Width × Nat) → Option IxAddr
  | [] => none
  | (w', n) :: rest => if widthEqFast w w' then some (addrOfNatFast n) else lookupWidthAddr w rest

private def lookupNatDiv : List (PrimOp × Nat) → Option IxAddr
  | [] => none
  | (.div, n) :: _ => some (addrOfNatFast n)
  | _ :: rest => lookupNatDiv rest

private def lookupNatMod : List (PrimOp × Nat) → Option IxAddr
  | [] => none
  | (.mod, n) :: _ => some (addrOfNatFast n)
  | _ :: rest => lookupNatMod rest

private def lookupNatSub : List (PrimOp × Nat) → Option IxAddr
  | [] => none
  | (.sub, n) :: _ => some (addrOfNatFast n)
  | _ :: rest => lookupNatSub rest

private def lookupNatBeq : List (PrimOp × Nat) → Option IxAddr
  | [] => none
  | (.beq, n) :: _ => some (addrOfNatFast n)
  | _ :: rest => lookupNatBeq rest

private def lookupNatBle : List (PrimOp × Nat) → Option IxAddr
  | [] => none
  | (.ble, n) :: _ => some (addrOfNatFast n)
  | _ :: rest => lookupNatBle rest

private def lookupWidthOfNat (w : Width) : List (Width × IxAddr) → Option IxAddr
  | [] => none
  | (w', a) :: rest => if widthEqFast w w' then some a else lookupWidthOfNat w rest

private def mapWordOpsRaw : List ((Width × WordOp) × Nat) → List (IxAddr × Width × WordOp) →
    List (IxAddr × Width × WordOp)
  | [], acc => acc.reverse
  | ((w, op), n) :: rest, acc => mapWordOpsRaw rest ((addrOfNatFast n, w, op) :: acc)

private def collectWordOfNat : List ((Width × WordOp) × Nat) → List (Width × IxAddr) →
    List (Width × IxAddr)
  | [], acc => acc
  | ((w, .ofNat), n) :: rest, acc => collectWordOfNat rest ((w, addrOfNatFast n) :: acc)
  | _ :: rest, acc => collectWordOfNat rest acc

private def collectWordToNat : List ((Width × WordOp) × Nat) → List (Width × IxAddr) →
    List (Width × IxAddr)
  | [], acc => acc
  | ((w, .toNat), n) :: rest, acc => collectWordToNat rest ((w, addrOfNatFast n) :: acc)
  | _ :: rest, acc => collectWordToNat rest acc

private def collectArrayOps : List (ArrayOp × Nat) → List IxAddr → List IxAddr
  | [], acc => acc.reverse
  | (.mk, _) :: rest, acc => collectArrayOps rest acc
  | (_, n) :: rest, acc => collectArrayOps rest (addrOfNatFast n :: acc)

private def collectOptAddrs : List (Option Nat) → List IxAddr → List IxAddr
  | [], acc => acc.reverse
  | none :: rest, acc => collectOptAddrs rest acc
  | some n :: rest, acc => collectOptAddrs rest (addrOfNatFast n :: acc)

private def collectPrimAddrs : List (PrimOp × Nat) → List IxAddr → List IxAddr
  | [], acc => acc.reverse
  | (_, n) :: rest, acc => collectPrimAddrs rest (addrOfNatFast n :: acc)

private def lookupToLimbsPin : List (ArrayOp × Nat) → Option Nat
  | [] => none
  | (.toLimbs, n) :: _ => some n
  | _ :: rest => lookupToLimbsPin rest

private def lookupOfLimbsPin : List (ArrayOp × Nat) → Option Nat
  | [] => none
  | (.ofLimbs, n) :: _ => some n
  | _ :: rest => lookupOfLimbsPin rest

private def dedupLastWins : List (IxAddr × Width × WordOp) → List (IxAddr × Width × WordOp)
  | [] => []
  | [x] => [x]
  | a :: b :: rest =>
    if addrEqFast a.1 b.1 then dedupLastWins (b :: rest)
    else a :: dedupLastWins (b :: rest)

private def mergeWordOps : List (IxAddr × Width × WordOp) → List (IxAddr × Width × WordOp) →
    List (IxAddr × Width × WordOp) → List (IxAddr × Width × WordOp)
  | [], ys, acc => acc.reverseAux ys
  | xs, [], acc => acc.reverseAux xs
  | x :: xs, y :: ys, acc =>
    if cmpAddr x.1 y.1 == .lt then mergeWordOps xs (y :: ys) (x :: acc)
    else mergeWordOps (x :: xs) ys (y :: acc)

private def wrapSingleWordOps : List (IxAddr × Width × WordOp) → List (List (IxAddr × Width × WordOp)) →
    List (List (IxAddr × Width × WordOp))
  | [], acc => acc.reverse
  | x :: xs, acc => wrapSingleWordOps xs ([x] :: acc)

private def mergeWordOpPairs : List (List (IxAddr × Width × WordOp)) →
    List (List (IxAddr × Width × WordOp)) → List (List (IxAddr × Width × WordOp))
  | [], acc => acc.reverse
  | [a], acc => (a :: acc).reverse
  | a :: b :: rest, acc => mergeWordOpPairs rest (mergeWordOps a b [] :: acc)

private def mergeWordOpRounds : Nat → List (List (IxAddr × Width × WordOp)) →
    List (IxAddr × Width × WordOp)
  | _, [] => []
  | _, [a] => a
  | 0, a :: _ => a
  | fuel + 1, runs => mergeWordOpRounds fuel (mergeWordOpPairs runs [])

private def sortWordOps (xs : List (IxAddr × Width × WordOp)) : List (IxAddr × Width × WordOp) :=
  mergeWordOpRounds xs.length (wrapSingleWordOps xs [])

private def PinIndex.of (pins : Pins) : PinIndex :=
  let eqAddr? := optAddrFast pins.eq
  let rawWordOps := mapWordOpsRaw pins.wordOps []
  let sortedWordOps := sortWordOps rawWordOps
  let wordOps := (dedupLastWins sortedWordOps).toArray
  let wordOfNat := collectWordOfNat pins.wordOps []
  let wordToNat := collectWordToNat pins.wordOps []
  let u64Type? := lookupWidthAddr .w64 pins.wordTypes
  let natDiv? := lookupNatDiv pins.prims
  let natMod? := lookupNatMod pins.prims
  let natSub? := lookupNatSub pins.prims
  let natBeq? := lookupNatBeq pins.prims
  let natBle? := lookupNatBle pins.prims
  let natSucc? := optAddrFast pins.natSucc
  let conds :=
    [ addrOfNatFast 0x559de6cf0d74533ecbc4626b11c44afca490bb8093f6d73fec4ce53e4e4834e0,
      addrOfNatFast 0xb38ec1e545ad3d9f2fd077fc9163888f1f0a79899202c6b427c3b9dd0502727492fdc6e844fe0d1d93c714894e251ba70788baf9eb31c39bda58a3bc2bcc5ad9 ]
  let apFixed := IxCC.Src.Table.ArrayPins.fixed
  let apV437 := IxCC.Src.Table.ArrayPins.v437
  let apB2M16 := IxCC.Src.Table.ArrayPins.v437B2M16
  let arrayOps := collectArrayOps (apFixed.arrayOps ++ apV437.arrayOps ++ apB2M16.arrayOps) []
  let arrayToLists := collectOptAddrs [apFixed.arrayToList, apB2M16.arrayToList] []
  let natRepTo := collectOptAddrs
    [lookupToLimbsPin apFixed.arrayOps, lookupToLimbsPin apV437.arrayOps,
     lookupToLimbsPin apB2M16.arrayOps] []
  let natRepOfs := collectOptAddrs
    [lookupOfLimbsPin apFixed.arrayOps, lookupOfLimbsPin apB2M16.arrayOps] []
  let prims := collectPrimAddrs pins.prims []
  { eqAddr?, wordOps, wordOfNat, wordToNat, u64Type?, natDiv?, natMod?, natSub?,
    natBeq?, natBle?, natSucc?, conds, arrayOps, arrayToLists, natRepTo, natRepOfs, prims }

private def findWordOpLoop (wordOps : Array (IxAddr × Width × WordOp)) (target : IxAddr) :
    Nat → Nat → Nat → Option (Width × WordOp)
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then none
    else
      let mid := (lo + hi) / 2
      let (a, w, op) := wordOps[mid]!
      match cmpAddr a target with
      | .eq => some (w, op)
      | .lt => findWordOpLoop wordOps target fuel (mid + 1) hi
      | .gt => findWordOpLoop wordOps target fuel lo mid

private def lookupWordOp (pidx : PinIndex) (a : IxAddr) : Option (Width × WordOp) :=
  findWordOpLoop pidx.wordOps a 16 0 pidx.wordOps.size

private def addrListContains (a : IxAddr) : List IxAddr → Bool
  | [] => false
  | x :: rest => if addrEqFast x a then true else addrListContains a rest

/-! ## First-Order Classifiers (100% Parity with `IxCC.Src.AutoHints`, Zero `do`!) -/

private def classifyArrayTheorem (pidx : PinIndex) (tc : ThmCtx)
    (thmAddr : IxAddr) (lvls : UInt64) (typ : _root_.Ixon.Expr) : Option Proposal :=
  if lvls != 1 || pidx.arrayOps.isEmpty then none
  else match pidx.eqAddr? with
    | none => none
    | some eqAddr =>
      let (_, body) := stripAlls tc 2048 0 typ
      let (eqHead, eqArgs) := spineUnshared tc 2048 body []
      match eqHead with
      | .ref eqIdx eqUs =>
        if eqUs.size != 1 || eqArgs.size != 3 || !optAddrEq (tcRefAt tc eqIdx) eqAddr then none
        else
          let (lhsHead, lhsArgs) := spineUnshared tc 2048 (eqArgs[1]!) []
          match lhsHead with
          | .ref fIdx _ =>
            match tcRefAt tc fIdx with
            | none => none
            | some fAddr =>
              if addrListContains fAddr pidx.arrayOps then
                some { kind := .array, subject := fAddr, theorem? := some thmAddr }
              else if addrListContains fAddr pidx.arrayToLists && lhsArgs.size == 2 then
                let (inner, _) := spineUnshared tc 2048 (lhsArgs[1]!) []
                match inner with
                | .ref gIdx _ =>
                  match tcRefAt tc gIdx with
                  | some gAddr =>
                    if addrListContains gAddr pidx.arrayOps then
                      some { kind := .array, subject := gAddr, theorem? := some thmAddr }
                    else none
                  | none => none
                | _ => none
              else none
          | _ => none
      | _ => none

private def natRepEqnOf? (pidx : PinIndex) (tc : ThmCtx)
    (lvls : UInt64) (typ : _root_.Ixon.Expr) : Option (ArrayOp × Nat × IxAddr) :=
  if lvls != 0 then none
  else match pidx.eqAddr? with
    | none => none
    | some eqAddr =>
      let (k, body) := stripAlls tc 2048 0 typ
      let (eqHead, eqArgs) := spineUnshared tc 2048 body []
      match eqHead with
      | .ref eqIdx eqUs =>
        if eqUs.size != 1 || eqArgs.size != 3 || !optAddrEq (tcRefAt tc eqIdx) eqAddr then none
        else
          let (lhsHead, lhsArgs) := spineUnshared tc 2048 (eqArgs[1]!) []
          match lhsHead with
          | .ref fIdx _ =>
            match tcRefAt tc fIdx with
            | none => none
            | some fAddr =>
              if addrListContains fAddr pidx.natRepOfs && lhsArgs.size == 1 then
                some (.ofLimbs, k, fAddr)
              else if addrListContains fAddr pidx.arrayToLists && lhsArgs.size == 2 then
                let (inner, _) := spineUnshared tc 2048 (lhsArgs[1]!) []
                match inner with
                | .ref gIdx _ =>
                  match tcRefAt tc gIdx with
                  | some gAddr =>
                    if addrListContains gAddr pidx.natRepTo then some (.toLimbs, k, gAddr) else none
                  | none => none
                | _ => none
              else none
          | _ => none
      | _ => none

private def classifyNatRepTheorem (pidx : PinIndex) (tc : ThmCtx)
    (thmAddr : IxAddr) (lvls : UInt64) (typ : _root_.Ixon.Expr) : Option Proposal :=
  match natRepEqnOf? pidx tc lvls typ with
  | some (.toLimbs, 1, s) =>
    some { kind := .array, subject := s, theorem? := some thmAddr }
  | some (.ofLimbs, 2, s) =>
    some { kind := .array, subject := s, theorem? := some thmAddr }
  | _ => none

private def isStatementWordShape (pidx : PinIndex) (tc : ThmCtx)
    (k : Nat) (eqTy : _root_.Ixon.Expr) (lhsArgs : Array _root_.Ixon.Expr)
    (rhs : _root_.Ixon.Expr) : Bool :=
  match pidx.u64Type?, lookupWidthOfNat .w64 pidx.wordOfNat with
  | some u64Type, some u64OfNat =>
    let eqTyOk := match spineUnshared tc 64 eqTy [] with
      | (.ref tyIdx tyUs, tyArgs) => tyUs.isEmpty && tyArgs.isEmpty && optAddrEq (tcRefAt tc tyIdx) u64Type
      | _ => false
    if !eqTyOk then false
    else
      let lhsOk :=
        if k == 1 && lhsArgs.size == 1 then
          isOfNatVar tc (some u64OfNat) (lhsArgs[0]!) 0
        else if k == 2 && lhsArgs.size == 2 then
          isOfNatVar tc (some u64OfNat) (lhsArgs[0]!) 1 &&
            isOfNatVar tc (some u64OfNat) (lhsArgs[1]!) 0
        else if k == 3 && lhsArgs.size == 3 then
          isOfNatVar tc (some u64OfNat) (lhsArgs[0]!) 2 &&
            isOfNatVar tc (some u64OfNat) (lhsArgs[1]!) 1 &&
            isOfNatVar tc (some u64OfNat) (lhsArgs[2]!) 0
        else if k == 4 && lhsArgs.size == 4 then
          isOfNatVar tc (some u64OfNat) (lhsArgs[0]!) 3 &&
            isOfNatVar tc (some u64OfNat) (lhsArgs[1]!) 2 &&
            isOfNatVar tc (some u64OfNat) (lhsArgs[2]!) 1 &&
            isVar tc (lhsArgs[3]!) 0
        else false
      if !lhsOk then false
      else match spineUnshared tc 64 rhs [] with
        | (.ref ofIdx ofUs, ofArgs) =>
          if ofUs.isEmpty && ofArgs.size == 1 && optAddrEq (tcRefAt tc ofIdx) u64OfNat then
            match spineUnshared tc 64 (ofArgs[0]!) [] with
            | (.ref inIdx inUs, inArgs) =>
              if k == 1 then
                inUs.size == 1 && inArgs.size == 4 &&
                  (match tcRefAt tc inIdx with
                   | some a => addrListContains a pidx.conds
                   | none => false)
              else if !inUs.isEmpty || inArgs.size != 2 then false
              else match tcRefAt tc inIdx with
                | none => false
                | some inAddr =>
                  if k == 2 then optAddrEq pidx.natDiv? inAddr
                  else if k == 4 then optAddrEq pidx.natDiv? inAddr || optAddrEq pidx.natMod? inAddr
                  else optAddrEq pidx.natMod? inAddr || optAddrEq pidx.natDiv? inAddr ||
                    optAddrEq pidx.natSub? inAddr
            | _ => false
          else false
        | _ => false
  | _, _ => false

private def isToNatVar (tc : ThmCtx) (toNatAddr : IxAddr) (e : _root_.Ixon.Expr) (idx : Nat) : Bool :=
  match spineUnshared tc 64 e [] with
  | (.ref rIdx us, args) =>
    us.isEmpty && args.size == 1 && optAddrEq (tcRefAt tc rIdx) toNatAddr && isVar tc (args[0]!) idx
  | _ => false

private def matchWordToNatList (pidx : PinIndex) (tc : ThmCtx) (opAddr : IxAddr)
    (lhs rhs : _root_.Ixon.Expr) : List (Width × IxAddr) → Bool
  | [] => false
  | (_, toNatAddr) :: rest =>
    let hit :=
      if !isToNatVar tc toNatAddr rhs 0 then false
      else if (optAddrEq pidx.natBeq? opAddr || optAddrEq pidx.natBle? opAddr) &&
          isToNatVar tc toNatAddr lhs 1 then true
      else if optAddrEq pidx.natBle? opAddr then
        match spineUnshared tc 64 lhs [] with
        | (.ref sIdx sUs, sArgs) =>
          sUs.isEmpty && sArgs.size == 1 &&
            (match pidx.natSucc? with
             | some sn => optAddrEq (tcRefAt tc sIdx) sn
             | none => false) &&
            isToNatVar tc toNatAddr (sArgs[0]!) 1
        | _ => false
      else false
    if hit then true else matchWordToNatList pidx tc opAddr lhs rhs rest

private def isWordDecBoolExpr (pidx : PinIndex) (tc : ThmCtx) (e : _root_.Ixon.Expr) : Bool :=
  match spineUnshared tc 64 e [] with
  | (.ref opIdx opUs, args) =>
    if !opUs.isEmpty || args.size != 2 then false
    else match tcRefAt tc opIdx with
      | none => false
      | some opAddr => matchWordToNatList pidx tc opAddr (args[0]!) (args[1]!) pidx.wordToNat
  | _ => false

private def isWordDecRhs (pidx : PinIndex) (tc : ThmCtx) (rhs : _root_.Ixon.Expr) : Bool :=
  match spineUnshared tc 64 (stripLetBody tc 64 rhs) [] with
  | (.ref _ us, args) =>
    us.isEmpty && args.size == 3 && isWordDecBoolExpr pidx tc (args[1]!)
  | _ => false

private def natLibEntryOf (pidx : PinIndex) (tc : ThmCtx)
    (lvls : UInt64) (typ : _root_.Ixon.Expr) : Option IxAddr :=
  if lvls != 0 then none
  else match pidx.eqAddr? with
    | none => none
    | some eqAddr =>
      let (k, body) := stripAlls tc 2048 0 typ
      if k != 1 && k != 2 then none
      else
        let (eqHead, eqArgs) := spineUnshared tc 2048 body []
        match eqHead with
        | .ref eqIdx eqUs =>
          if eqUs.size != 1 || eqArgs.size != 3 || !optAddrEq (tcRefAt tc eqIdx) eqAddr then none
          else
            let (lhsHead, lhsArgs) := spineUnshared tc 2048 (eqArgs[1]!) []
            match lhsHead with
            | .ref cIdx cUs =>
              if !cUs.isEmpty || lhsArgs.size != k then none
              else
                let okVars :=
                  if k == 1 then isVar tc (lhsArgs[0]!) 0
                  else isVar tc (lhsArgs[0]!) 1 && isVar tc (lhsArgs[1]!) 0
                if !okVars then none
                else
                  let (rhsHead, _) := spineUnshared tc 2048 (eqArgs[2]!) []
                  match rhsHead with
                  | .ref pIdx _ =>
                    match tcRefAt tc pIdx with
                    | some pAddr =>
                      if addrListContains pAddr pidx.prims then tcRefAt tc cIdx else none
                    | none => none
                  | _ => none
            | _ => none
        | _ => none

private def pinnedStrS1 : IxAddr := addrOfNatFast 0xee0f8d432fa54dbd4717136a7c0b45421fa4ee8629426e704f983082572204e6
private def pinnedStrT1 : IxAddr := addrOfNatFast 0xcba8d19f0dc55f79bf2480abf67e2b7eda5ac6a7a17d9c023488f90323348dc6
private def pinnedStrS2 : IxAddr := addrOfNatFast 0xf799ab07a9dc29e3c2d7492e21262e4f38752fd6b00c6813fb14039748e6185e
private def pinnedStrT2 : IxAddr := addrOfNatFast 0x214f8804892b1842280bed545ac968e743fa662e3120a9d7b45e96734032ad08
private def pinnedStrS3 : IxAddr := addrOfNatFast 0x524e32bb31c0c6eff9e3bc2a96a6b5574573e1d62e691fa6d7d6a611ae48e0cc
private def pinnedStrT3 : IxAddr := addrOfNatFast 0x8b6fbccd4b7739ad6d710a5fe4ad151ec01b590a4c1bab827a826b0a216e73b2

private def isPinnedStringEqn (subject thm : IxAddr) : Bool :=
  (addrEqFast subject pinnedStrS1 && addrEqFast thm pinnedStrT1) ||
  (addrEqFast subject pinnedStrS2 && addrEqFast thm pinnedStrT2) ||
  (addrEqFast subject pinnedStrS3 && addrEqFast thm pinnedStrT3)

private structure EqnCand where
  prop    : Proposal
  subjCi  : Nat
  selfRef : Bool
  rhsRefs : Array IxAddr
  deriving Inhabited

private inductive Discovered where
  | direct (prop : Proposal)
  | eqn (cand : EqnCand)

private def collectRhsRefsAux (tc : ThmCtx) (blockAddr? : Option IxAddr) :
    Nat → List _root_.Ixon.Expr → Array Bool → Array Bool → List IxAddr →
    Array Bool × List IxAddr
  | 0, _, _, seenRef, mutRefs => (seenRef, mutRefs)
  | _ + 1, [], _, seenRef, mutRefs => (seenRef, mutRefs)
  | fuel + 1, e :: rest, seenShare, seenRef, mutRefs =>
    match e with
    | .ref idx _ =>
      let i := idx.toNat
      let seenRef' := if i < seenRef.size then seenRef.set! i true else seenRef
      collectRhsRefsAux tc blockAddr? fuel rest seenShare seenRef' mutRefs
    | .recur mIdx _ =>
      let mutRefs' := match blockAddr? with
        | some ba => b2m16DPrjAddr ba mIdx :: mutRefs
        | none => mutRefs
      collectRhsRefsAux tc blockAddr? fuel rest seenShare seenRef mutRefs'
    | .share idx =>
      let i := idx.toNat
      let already := if i < seenShare.size then seenShare[i]! else true
      if already then
        collectRhsRefsAux tc blockAddr? fuel rest seenShare seenRef mutRefs
      else
        let seenShare' := seenShare.set! i true
        match tcResolve tc idx with
        | some e' =>
          collectRhsRefsAux tc blockAddr? fuel (e' :: rest) seenShare' seenRef mutRefs
        | none =>
          collectRhsRefsAux tc blockAddr? fuel rest seenShare' seenRef mutRefs
    | .app f a =>
      collectRhsRefsAux tc blockAddr? fuel (f :: a :: rest) seenShare seenRef mutRefs
    | .lam t b | .all t b =>
      collectRhsRefsAux tc blockAddr? fuel (t :: b :: rest) seenShare seenRef mutRefs
    | .letE _ _ t v b =>
      collectRhsRefsAux tc blockAddr? fuel (t :: v :: b :: rest) seenShare seenRef mutRefs
    | .prj _ _ x =>
      collectRhsRefsAux tc blockAddr? fuel (x :: rest) seenShare seenRef mutRefs
    | _ =>
      collectRhsRefsAux tc blockAddr? fuel rest seenShare seenRef mutRefs

private def pushSeenRefsLoop (tc : ThmCtx) (seenRef : Array Bool) :
    Nat → Nat → Array IxAddr → Array IxAddr
  | 0, _, out => out
  | rem + 1, i, out =>
    let seen := if i < seenRef.size then seenRef[i]! else false
    let out1 :=
      if seen then
        match tcRefAt tc i.toUInt64 with
        | some a => out.push a
        | none => out
      else out
    pushSeenRefsLoop tc seenRef rem (i + 1) out1

private def arrContainsAddrLoop (arr : Array IxAddr) (a : IxAddr) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, i => if addrEqFast arr[i]! a then true else arrContainsAddrLoop arr a rem (i + 1)

private def arrContainsAddr (arr : Array IxAddr) (a : IxAddr) : Bool :=
  arrContainsAddrLoop arr a arr.size 0

private def pushMutRefsLoop : List IxAddr → Array IxAddr → Array IxAddr
  | [], out => out
  | a :: rest, out =>
    pushMutRefsLoop rest (if arrContainsAddr out a then out else out.push a)

private def collectRhsRefs (tc : ThmCtx) (blockAddr? : Option IxAddr)
    (fuel : Nat) (rhs : _root_.Ixon.Expr) : Array IxAddr :=
  let (seenRef, mutRefs) :=
    collectRhsRefsAux tc blockAddr? fuel [rhs]
      (Array.replicate tc.offsets.size false) (Array.replicate tc.numRefs false) []
  let out := pushSeenRefsLoop tc seenRef tc.numRefs 0 #[]
  pushMutRefsLoop mutRefs out

private def checkVarsOrderLoop (tc : ThmCtx) (lhsArgs : Array _root_.Ixon.Expr) (k : Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if !isVar tc (lhsArgs[i]!) (k - 1 - i) then false
    else checkVarsOrderLoop tc lhsArgs k rem (i + 1)

private def classifyTheorem (rawData : ByteArray) (consts : Array ObjSpan) (pidx : PinIndex)
    (tc : ThmCtx) (blockAddr? : Option IxAddr) (fuel : Nat)
    (thmAddr : IxAddr) (lvls : UInt64) (typ : _root_.Ixon.Expr) : Option Discovered :=
  match pidx.eqAddr? with
  | none => none
  | some eqAddr =>
    let (k, body) := stripAlls tc 2048 0 typ
    let (eqHead, eqArgs) := spineUnshared tc 2048 body []
    match eqHead with
    | .ref eqIdx eqUs =>
      if eqUs.size != 1 || eqArgs.size != 3 || !optAddrEq (tcRefAt tc eqIdx) eqAddr then none
      else
        let lhs := eqArgs[1]!
        let rhs := eqArgs[2]!
        let (lhsHead, lhsArgs) := spineUnshared tc 2048 lhs []
        let headRes : Option (IxAddr × Array UInt64) :=
          match lhsHead with
          | .ref fIdx us => match tcRefAt tc fIdx with | some a => some (a, us) | none => none
          | .recur mIdx us => match blockAddr? with | some ba => some (b2m16DPrjAddr ba mIdx, us) | none => none
          | _ => none
        match headRes with
        | none => none
        | some (fAddr, fus) =>
          let wordHit : Option Proposal :=
            if lvls == 0 && fus.isEmpty then
              match lookupWordOp pidx fAddr with
              | some (w, op) =>
                if op.isPrimitive then
                  let ofNatAddr? := lookupWidthOfNat w pidx.wordOfNat
                  let wordMatch := match op with
                    | .ofNat => k == 2 && lhsArgs.size == 1 && isVar tc (lhsArgs[0]!) 1
                    | _ =>
                      if op.arity == 1 then
                        k == 1 && lhsArgs.size == 1 && isOfNatVar tc ofNatAddr? (lhsArgs[0]!) 0
                      else if op.arity == 2 then
                        k == 2 && lhsArgs.size == 2 &&
                          isOfNatVar tc ofNatAddr? (lhsArgs[0]!) 1 &&
                          isOfNatVar tc ofNatAddr? (lhsArgs[1]!) 0
                      else false
                  if wordMatch then some { kind := .word, subject := fAddr, theorem? := some thmAddr }
                  else none
                else none
              | none =>
                if isStatementWordShape pidx tc k (eqArgs[0]!) lhsArgs rhs &&
                    (isSafeDefnWithLvls rawData consts fAddr 0).isSome then
                  some { kind := .word, subject := fAddr, theorem? := some thmAddr }
                else none
            else none
          match wordHit with
          | some wp => some (.direct wp)
          | none =>
            if fus.size != lvls.toNat || lhsArgs.size != k then none
            else if !checkVarsOrderLoop tc lhsArgs k k 0 then none
            else match isSafeDefnWithLvls rawData consts fAddr lvls with
              | none => none
              | some subjCi =>
                if isUnguardedSelfRhs tc blockAddr? fAddr rhs then none
                else if lvls == 0 && k == 2 && isWordDecRhs pidx tc rhs then
                  some (.direct { kind := .eqn, subject := fAddr, theorem? := some thmAddr })
                else
                  let rhsRefs := collectRhsRefs tc blockAddr? fuel rhs
                  let selfRef := arrContainsAddr rhsRefs fAddr
                  some (.eqn { prop := { kind := .eqn, subject := fAddr, theorem? := some thmAddr },
                               subjCi, selfRef, rhsRefs })
    | _ => none

/-! ## Sharing & Refs Scanner (Directly on `rawData`) -/

private def scanSharingLoop (buf : ByteArray) (endOff : Nat) (recordSharing : Bool) :
    Nat → Nat → Array Nat → Option (Array Nat × Nat)
  | 0, pos, offs => some (offs, pos)
  | rem + 1, pos, offs =>
    let offs1 := if recordSharing then offs.push pos else offs
    match skipExprAt buf pos endOff with
    | none => none
    | some pos1 => scanSharingLoop buf endOff recordSharing rem pos1 offs1

private def scanSharingAndRefsAt (buf : ByteArray) (pos endOff : Nat) (recordSharing : Bool) :
    Option (Array Nat × Nat × Nat) :=
  match readTagN0 buf pos endOff with
  | none => none
  | some (nsU, pos1) =>
    let ns := nsU.toNat
    if ns > endOff - pos1 then none
    else match scanSharingLoop buf endOff recordSharing ns pos1
        (if recordSharing then Array.mkEmpty ns else #[]) with
      | none => none
      | some (offs, pos2) =>
        match readTagN0 buf pos2 endOff with
        | none => none
        | some (nrU, refsOff) =>
          let nr := nrU.toNat
          if nr > (endOff - refsOff) / 64 then none
          else some (offs, refsOff, nr)

/-! ## Single-Pass Constant Scanner (Proposals + NatLib + NatRep) -/

private structure ScanAcc where
  direct     : Array Proposal
  eqnCands   : Array EqnCand
  natCands   : Array (IxAddr × IxAddr)
  natRepEqns : List (ArrayOp × Nat)

private def inspectStandaloneAll (rawData : ByteArray) (consts : Array ObjSpan) (pidx : PinIndex)
    (wantNat : Bool) (sp : ObjSpan) (acc : ScanAcc) : ScanAcc :=
  let off := sp.dataOff
  let endOff := off + sp.dataLen
  match readTagN0 rawData (off + 2) endOff with
  | none => acc
  | some (lvls, pos1) =>
    match readExprAt rawData pos1 endOff with
    | none => acc
    | some (typ, pos2) =>
      if quickRejectStandaloneTyp typ then acc
      else match skipExprAt rawData pos2 endOff with
        | none => acc
        | some pos3 =>
          let needShare := exprHasShare typ
          match scanSharingAndRefsAt rawData pos3 endOff needShare with
          | none => acc
          | some (offsets, refsOff, numRefs) =>
            let tc : ThmCtx := { buf := rawData, endOff, needShare, offsets, refsOff, numRefs }
            let thmAddr := spanAddr rawData sp
            let acc1 :=
              match classifyArrayTheorem pidx tc thmAddr lvls typ with
              | some ap => { acc with direct := acc.direct.push ap }
              | none =>
                match classifyNatRepTheorem pidx tc thmAddr lvls typ with
                | some np => { acc with direct := acc.direct.push np }
                | none =>
                  let fuel := sp.dataLen * 2 + 1024
                  match classifyTheorem rawData consts pidx tc none fuel thmAddr lvls typ with
                  | some (.direct p) => { acc with direct := acc.direct.push p }
                  | some (.eqn c) => { acc with eqnCands := acc.eqnCands.push c }
                  | none => acc
            if !wantNat then acc1
            else
              let natCands := match natLibEntryOf pidx tc lvls typ with
                | some c => acc1.natCands.push (c, thmAddr)
                | none => acc1.natCands
              let natRepEqns := match natRepEqnOf? pidx tc lvls typ with
                | some (op, k, _) => (op, k) :: acc1.natRepEqns
                | none => acc1.natRepEqns
              { acc1 with natCands, natRepEqns }

private def readMutsThmsLoop (buf : ByteArray) (endOff : Nat) :
    Nat → Nat → Nat → Array (UInt64 × UInt64 × _root_.Ixon.Expr) →
    Option (Nat × Array (UInt64 × UInt64 × _root_.Ixon.Expr))
  | 0, pos, _, thms => some (pos, thms)
  | rem + 1, pos, i, thms =>
    if pos ≥ endOff then none
    else match buf.get! pos with
      | 0 =>
        if pos + 1 ≥ endOff then none
        else
          let flags := buf.get! (pos + 1)
          match readTagN0 buf (pos + 2) endOff with
          | none => none
          | some (lvls, pos1) =>
            if (flags &&& 0x0F) == 0x09 then
              match readExprAt buf pos1 endOff with
              | none => none
              | some (typ, pos2) =>
                match skipExprAt buf pos2 endOff with
                | none => none
                | some pos3 =>
                  readMutsThmsLoop buf endOff rem pos3 (i + 1) (thms.push (i.toUInt64, lvls, typ))
            else
              match skipExprAt buf pos1 endOff with
              | none => none
              | some pos2 =>
                match skipExprAt buf pos2 endOff with
                | none => none
                | some pos3 => readMutsThmsLoop buf endOff rem pos3 (i + 1) thms
      | 1 =>
        match skipInductiveAt buf (pos + 1) endOff with
        | none => none
        | some pos1 => readMutsThmsLoop buf endOff rem pos1 (i + 1) thms
      | 2 =>
        match skipRecursorAt buf (pos + 1) endOff with
        | none => none
        | some pos1 => readMutsThmsLoop buf endOff rem pos1 (i + 1) thms
      | _ => none

private def thmsAnyHasShareLoop (thms : Array (UInt64 × UInt64 × _root_.Ixon.Expr)) :
    Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, i =>
    if exprHasShare thms[i]!.2.2 then true
    else thmsAnyHasShareLoop thms rem (i + 1)

private def classifyMutsThmsLoop (rawData : ByteArray) (consts : Array ObjSpan) (pidx : PinIndex)
    (blockAddr : IxAddr) (tc : ThmCtx) (fuel : Nat)
    (thms : Array (UInt64 × UInt64 × _root_.Ixon.Expr)) :
    Nat → Nat → ScanAcc → ScanAcc
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let (mIdx, lvls, typ) := thms[i]!
    let thmAddr := b2m16DPrjAddr blockAddr mIdx
    let acc1 :=
      match classifyArrayTheorem pidx tc thmAddr lvls typ with
      | some ap => { acc with direct := acc.direct.push ap }
      | none =>
        match classifyNatRepTheorem pidx tc thmAddr lvls typ with
        | some np => { acc with direct := acc.direct.push np }
        | none =>
          match classifyTheorem rawData consts pidx tc (some blockAddr) fuel thmAddr lvls typ with
          | some (.direct p) => { acc with direct := acc.direct.push p }
          | some (.eqn c) => { acc with eqnCands := acc.eqnCands.push c }
          | none => acc
    classifyMutsThmsLoop rawData consts pidx blockAddr tc fuel thms rem (i + 1) acc1

private def inspectMutsBlock (rawData : ByteArray) (consts : Array ObjSpan) (pidx : PinIndex)
    (sp : ObjSpan) (acc : ScanAcc) : ScanAcc :=
  let off := sp.dataOff
  let endOff := off + sp.dataLen
  match readTagN4 rawData off endOff with
  | none => acc
  | some (flag, cntU, pos1) =>
    if flag != _root_.Ixon.Constant.FLAG_MUTS || cntU.toNat > endOff - pos1 then acc
    else match readMutsThmsLoop rawData endOff cntU.toNat pos1 0 #[] with
      | none => acc
      | some (pos2, thms) =>
        if thms.isEmpty then acc
        else
          let needShare := thmsAnyHasShareLoop thms thms.size 0
          match scanSharingAndRefsAt rawData pos2 endOff needShare with
          | none => acc
          | some (offsets, refsOff, numRefs) =>
            let tc : ThmCtx := { buf := rawData, endOff, needShare, offsets, refsOff, numRefs }
            let blockAddr := spanAddr rawData sp
            let fuel := sp.dataLen * 2 + 1024
            classifyMutsThmsLoop rawData consts pidx blockAddr tc fuel thms thms.size 0 acc

private def scanConstsLoop (rawData : ByteArray) (consts : Array ObjSpan) (pidx : PinIndex)
    (wantNat : Bool) : Nat → Nat → ScanAcc → ScanAcc
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let sp := consts[i]!
    let off := sp.dataOff
    let acc1 :=
      if sp.dataLen ≥ 2 && rawData.get! off == 0xD0 then
        if (rawData.get! (off + 1) &&& 0x0F) == 0x09 then
          inspectStandaloneAll rawData consts pidx wantNat sp acc
        else acc
      else if sp.dataLen ≥ 1 && (rawData.get! off >>> 4) == _root_.Ixon.Constant.FLAG_MUTS then
        inspectMutsBlock rawData consts pidx sp acc
      else acc
    scanConstsLoop rawData consts pidx wantNat rem (i + 1) acc1

/-! ## Zero-`AddrMap` First-Order Equation Candidate Filtering & Canonical Sort -/

private def markSelfRefsLoop (cands : Array EqnCand) : Nat → Nat → Array Bool → Array Bool
  | 0, _, arr => arr
  | rem + 1, i, arr =>
    let c := cands[i]!
    let arr1 := if c.selfRef then arr.set! c.subjCi true else arr
    markSelfRefsLoop cands rem (i + 1) arr1

private def filterSurvivingLoop (cands : Array EqnCand) (hasSelfRef : Array Bool) :
    Nat → Nat → Array EqnCand → Bool → Array EqnCand × Bool
  | 0, _, out, hasMut => (out, hasMut)
  | rem + 1, i, out, hasMut =>
    let c := cands[i]!
    let isPinnedStr := match c.prop.theorem? with
      | some thm => isPinnedStringEqn c.prop.subject thm
      | none => false
    if c.selfRef || isPinnedStr then
      filterSurvivingLoop cands hasSelfRef rem (i + 1) (out.push c) hasMut
    else if !hasSelfRef[c.subjCi]! then
      filterSurvivingLoop cands hasSelfRef rem (i + 1) (out.push c) true
    else
      filterSurvivingLoop cands hasSelfRef rem (i + 1) out hasMut

private def assignSubjIdsLoop (surviving : Array EqnCand) :
    Nat → Nat → Array Nat → Nat → Array Nat × Nat
  | 0, _, ids, nextId => (ids, nextId)
  | rem + 1, i, ids, nextId =>
    let ci := surviving[i]!.subjCi
    if ids[ci]! == 0 then
      assignSubjIdsLoop surviving rem (i + 1) (ids.set! ci (nextId + 1)) (nextId + 1)
    else
      assignSubjIdsLoop surviving rem (i + 1) ids nextId

private def arrContainsNatLoop (row : Array Nat) (v : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, i => if row[i]! == v then true else arrContainsNatLoop row v rem (i + 1)

private def addAdjRefsLoop (rawData : ByteArray) (consts : Array ObjSpan) (subjIds : Array Nat)
    (rhsRefs : Array IxAddr) : Nat → Nat → Array Nat → Array Nat
  | 0, _, row => row
  | rem + 1, i, row =>
    let row1 := match findSpanIdx rawData consts rhsRefs[i]! with
      | none => row
      | some rci =>
        let vid1 := subjIds[rci]!
        if vid1 == 0 then row
        else
          let v := vid1 - 1
          if arrContainsNatLoop row v row.size 0 then row else row.push v
    addAdjRefsLoop rawData consts subjIds rhsRefs rem (i + 1) row1

private def buildAdjLoop (rawData : ByteArray) (consts : Array ObjSpan) (subjIds : Array Nat)
    (surviving : Array EqnCand) : Nat → Nat → Array (Array Nat) → Array (Array Nat)
  | 0, _, adj => adj
  | rem + 1, i, adj =>
    let c := surviving[i]!
    let u := subjIds[c.subjCi]! - 1
    let row := addAdjRefsLoop rawData consts subjIds c.rhsRefs c.rhsRefs.size 0 adj[u]!
    buildAdjLoop rawData consts subjIds surviving rem (i + 1) (adj.set! u row)

private def bfsNeighborsLoop (row : Array Nat) (target : Nat) :
    Nat → Nat → Array Bool → List Nat → Bool × Array Bool × List Nat
  | 0, _, vis, nx => (false, vis, nx)
  | rem + 1, i, vis, nx =>
    let w := row[i]!
    if w == target then (true, vis, nx)
    else
      let seen := if w < vis.size then vis[w]! else true
      if seen then bfsNeighborsLoop row target rem (i + 1) vis nx
      else bfsNeighborsLoop row target rem (i + 1) (vis.set! w true) (w :: nx)

private def bfsFrontierLoop (adj : Array (Array Nat)) (target : Nat) :
    List Nat → Array Bool → List Nat → Bool × Array Bool × List Nat
  | [], vis, nx => (false, vis, nx)
  | u :: rest, vis, nx =>
    let row := if u < adj.size then adj[u]! else #[]
    let (hit, vis1, nx1) := bfsNeighborsLoop row target row.size 0 vis nx
    if hit then (true, vis1, nx1)
    else bfsFrontierLoop adj target rest vis1 nx1

private def bfsReaches (adj : Array (Array Nat)) (target : Nat) :
    Nat → Array Bool → List Nat → Bool
  | 0, _, _ => false
  | _ + 1, _, [] => false
  | fuel + 1, vis, frontier =>
    let (hit, vis', next) := bfsFrontierLoop adj target frontier vis []
    if hit then true
    else bfsReaches adj target fuel vis' next

private def seedBfsLoop (rawData : ByteArray) (consts : Array ObjSpan) (subjIds : Array Nat)
    (src : Nat) (rhsRefs : Array IxAddr) :
    Nat → Nat → Array Bool → List Nat → Bool → Bool × Array Bool × List Nat
  | 0, _, vis, starts, hit => (hit, vis, starts)
  | rem + 1, i, vis, starts, hit =>
    if hit then (true, vis, starts)
    else match findSpanIdx rawData consts rhsRefs[i]! with
      | none => seedBfsLoop rawData consts subjIds src rhsRefs rem (i + 1) vis starts false
      | some rci =>
        let vid1 := subjIds[rci]!
        if vid1 == 0 then
          seedBfsLoop rawData consts subjIds src rhsRefs rem (i + 1) vis starts false
        else
          let v := vid1 - 1
          if v == src then (true, vis, starts)
          else if !vis[v]! then
            seedBfsLoop rawData consts subjIds src rhsRefs rem (i + 1) (vis.set! v true) (v :: starts) false
          else
            seedBfsLoop rawData consts subjIds src rhsRefs rem (i + 1) vis starts false

private def collectCycleKeptLoop (rawData : ByteArray) (consts : Array ObjSpan)
    (subjIds : Array Nat) (adj : Array (Array Nat)) (nextId : Nat) (surviving : Array EqnCand) :
    Nat → Nat → Array Proposal → Array Proposal
  | 0, _, out => out
  | rem + 1, i, out =>
    let c := surviving[i]!
    let isPinnedStr := match c.prop.theorem? with
      | some thm => isPinnedStringEqn c.prop.subject thm
      | none => false
    let keep :=
      if c.selfRef || isPinnedStr then true
      else
        let src := subjIds[c.subjCi]! - 1
        let (directHit, vis, starts) :=
          seedBfsLoop rawData consts subjIds src c.rhsRefs c.rhsRefs.size 0
            (Array.replicate nextId false) [] false
        directHit || bfsReaches adj src nextId vis starts
    let out1 := if keep then out.push c.prop else out
    collectCycleKeptLoop rawData consts subjIds adj nextId surviving rem (i + 1) out1

private def extractCandPropsLoop (cands : Array EqnCand) :
    Nat → Nat → Array Proposal → Array Proposal
  | 0, _, out => out
  | rem + 1, i, out => extractCandPropsLoop cands rem (i + 1) (out.push cands[i]!.prop)

private def filterEqnCandidatesFast (rawData : ByteArray) (consts : Array ObjSpan)
    (cands : Array EqnCand) : Array Proposal :=
  if cands.isEmpty then #[]
  else
    let hasSelfRef := markSelfRefsLoop cands cands.size 0 (Array.replicate consts.size false)
    let (surviving, hasMutual) := filterSurvivingLoop cands hasSelfRef cands.size 0
      (Array.mkEmpty cands.size) false
    if !hasMutual then extractCandPropsLoop surviving surviving.size 0 (Array.mkEmpty surviving.size)
    else
      let (subjIds, nextId) := assignSubjIdsLoop surviving surviving.size 0
        (Array.replicate consts.size 0) 0
      let adj := buildAdjLoop rawData consts subjIds surviving surviving.size 0
        (Array.replicate nextId #[])
      collectCycleKeptLoop rawData consts subjIds adj nextId surviving surviving.size 0
        (Array.mkEmpty surviving.size)

private def kindRank : ProposalKind → Nat
  | .word => 0 | .csimp => 1 | .eqn => 2 | .case => 3 | .lazy => 4
  | .inline => 5 | .guess => 6 | .array => 7 | .limb => 8

private def cmpProposal (a b : Proposal) : Ordering :=
  let ra := kindRank a.kind
  let rb := kindRank b.kind
  if ra < rb then .lt
  else if ra > rb then .gt
  else
    match cmpAddr a.subject b.subject with
    | .eq =>
      match a.theorem?, b.theorem? with
      | some ta, some tb => cmpAddr ta tb
      | none, some _ => .lt
      | some _, none => .gt
      | none, none => .eq
    | o => o

private def mergeProposals : List Proposal → List Proposal → List Proposal → List Proposal
  | [], ys, acc => acc.reverseAux ys
  | xs, [], acc => acc.reverseAux xs
  | x :: xs, y :: ys, acc =>
    if cmpProposal x y == .lt then mergeProposals xs (y :: ys) (x :: acc)
    else mergeProposals (x :: xs) ys (y :: acc)

private def wrapSingleProposals : List Proposal → List (List Proposal) → List (List Proposal)
  | [], acc => acc.reverse
  | x :: xs, acc => wrapSingleProposals xs ([x] :: acc)

private def mergeProposalPairs : List (List Proposal) → List (List Proposal) → List (List Proposal)
  | [], acc => acc.reverse
  | [a], acc => (a :: acc).reverse
  | a :: b :: rest, acc => mergeProposalPairs rest (mergeProposals a b [] :: acc)

private def mergeProposalRounds : Nat → List (List Proposal) → List Proposal
  | _, [] => []
  | _, [a] => a
  | 0, a :: _ => a
  | fuel + 1, runs => mergeProposalRounds fuel (mergeProposalPairs runs [])

private def sortProposals (xs : List Proposal) : List Proposal :=
  mergeProposalRounds xs.length (wrapSingleProposals xs [])

private def buildRootNamesLoop (chosen : Array (IxAddr × Option String)) :
    Nat → Nat → List String → Array (IxAddr × Option String) →
    List String × Array (IxAddr × Option String)
  | 0, _, nms, roots => (nms.reverse, roots)
  | rem + 1, i, nms, roots =>
    let (a, n?) := chosen[i]!
    let nm := match n? with | some s => s | none => s!"root{i}"
    buildRootNamesLoop chosen rem (i + 1) (nm :: nms) (roots.push (a, some nm))

private def prependPropsLoop (arr : Array Proposal) : Nat → List Proposal → List Proposal
  | 0, acc => acc
  | i + 1, acc => prependPropsLoop arr i (arr[i]! :: acc)

private def listPropsToArrLoop : List Proposal → Array Proposal → Array Proposal
  | [], acc => acc
  | p :: rest, acc => listPropsToArrLoop rest (acc.push p)

/-! ## Entry Point -/

private def handleAutoHints (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeDecodedEnvOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let plainRcOnly := (inp.flags &&& 0x08) != 0
    match pinsOfBinding inp.rawData inp.consts inp.binding with
    | .error e => .error (1, e)
    | .ok pins =>
      let chosen := inp.resolvedRoots
      let (names, namedRoots) := buildRootNamesLoop chosen chosen.size 0 [] (Array.mkEmpty chosen.size)
      let pidx := PinIndex.of pins
      let (proposals, natCands, natRepEqns) :=
        if pidx.eqAddr?.isNone then (#[], #[], [])
        else
          let initAcc : ScanAcc := { direct := #[], eqnCands := #[], natCands := #[], natRepEqns := [] }
          let res := scanConstsLoop inp.rawData inp.consts pidx (!plainRcOnly) inp.consts.size 0 initAcc
          let eqnProps := filterEqnCandidatesFast inp.rawData inp.consts res.eqnCands
          let foundList := prependPropsLoop res.direct res.direct.size
            (prependPropsLoop eqnProps eqnProps.size [])
          let sortedList := sortProposals foundList
          let sortedProps := listPropsToArrLoop sortedList (Array.mkEmpty (res.direct.size + eqnProps.size))
          let natRep := if plainRcOnly || res.natCands.isEmpty then [] else res.natRepEqns
          (sortedProps, res.natCands, natRep)
      let out : HintsOut :=
        { cmd := inp.cmd, flags := inp.flags, packTail := inp.packTail, pins,
          names, namedRoots, proposals, natCands, natRepEqns,
          blobs := inp.blobs, consts := inp.consts,
          rawData := inp.rawData, rawOff := inp.rawOff, rawLen := inp.rawLen }
      let payload := encodeHintsOut out
      .ok (s!"autoHints: props={proposals.size} natCands={natCands.size} wire={payload.size}B", payload)

def stageAutoHintsRun (req : ByteArray) : ByteArray :=
  match handleAutoHints req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxOS.SelfHost.StageAutoHints
