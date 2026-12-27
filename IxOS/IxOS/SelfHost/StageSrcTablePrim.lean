import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.SrcCodec
import IxCC.Src.Table.Word
import IxCC.Src.Table.Array
import IxCC.Src.AddrMap

/-!
# Self-Hosted Compiler Stage: Source Table Primitives/Words/Arrays/Limbs (`IngressOut` → `IngressOut`)

100% `for`-loop-free first half of `IxCC.Src.Table.build`:
- `prim` (`checkPrim`)
- `word` (`checkWord` + `statementWordOp?`)
- `array` (`checkArrayThm`) + `autoArrays` (`checkArrayPrim` + `Array.mk`)
- `limb` (`checkLimb`)

Zero `Guess`, zero `checkCase`, zero `checkLazy`, zero `checkEqnC`, zero `checkCsimpC`.
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageSrcTablePrim

open IxCC.Src
open IxCC.Src.Table
open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.SrcCodec

private def addrIndexLoop (p : Program) : Nat → AddrMap CId → AddrMap CId
  | 0, m => m
  | n + 1, m =>
    let c := p.size - 1 - n
    addrIndexLoop p n (m.insert (p.addr c) c)

private def primLoop (cfg : Config) (p : Program) : Nat → NatMap Resolve → NatMap Resolve
  | 0, res => res
  | n + 1, res =>
    let c := p.size - 1 - n
    let res' := match Pinned.primAt? p.known.pins (p.addr c) with
      | some op =>
        match checkPrim p c op cfg.prims with
        | .ok () => res.insert c (.prim op)
        | .error _ => res
      | none => res
    primLoop cfg p n res'

private def wordLoop (cfg : Config) (p : Program) (index : AddrMap CId) :
    List Proposal → NatMap Resolve → NatMap Resolve
  | [], res => res
  | prop :: rest, res =>
    let res' :=
      if prop.kind != .word then res
      else match index.get? prop.subject, prop.theorem?.bind index.get? with
        | some f, some thm =>
          if (res.get? f).isSome then res
          else
            let wop? := match Pinned.wordAt? p.known.pins (p.addr f) with
              | some r => some r
              | none => (statementWordOp? p f thm).map (.w64, ·)
            match wop? with
            | some (w, op) =>
              match checkWord cfg p f w op thm with
              | .ok () => res.insert f (.word w op thm)
              | .error _ => res
            | none => res
        | _, _ => res
    wordLoop cfg p index rest res'

private def arrayHintLoop (apins : ArrayPins) (p : Program) (index : AddrMap CId) :
    List Proposal → NatMap Resolve → NatMap Resolve
  | [], res => res
  | prop :: rest, res =>
    let res' :=
      if prop.kind != .array then res
      else match index.get? prop.subject, prop.theorem?.bind index.get? with
        | some f, some thm =>
          if (res.get? f).isSome then res
          else
            let n := Pinned.addrNat (p.addr f)
            match apins.arrayOps.find? (·.2 == n) with
            | some (op, _) =>
              match checkArrayThm apins p f op thm with
              | .ok () => res.insert f (.array op thm)
              | .error _ => res
            | none => res
        | _, _ => res
    arrayHintLoop apins p index rest res'

private def autoArrayLoop (apins : ArrayPins) (p : Program) : Nat → NatMap Resolve → NatMap Resolve
  | 0, res => res
  | n + 1, res =>
    let c := p.size - 1 - n
    let res' :=
      if (res.get? c).isSome then res
      else
        let addrN := Pinned.addrNat (p.addr c)
        match apins.arrayOps.find? (·.2 == addrN) with
        | some (op, _) =>
          if op == .mk then res
          else match checkArrayPrim apins p c op with
            | .ok () => res.insert c (.array op c)
            | .error _ => res
        | none => res
    autoArrayLoop apins p n res'

private def limbLoop (cfg : Config) (p : Program) (index : AddrMap CId) :
    List Proposal → NatMap Resolve → NatMap Resolve
  | [], res => res
  | prop :: rest, res =>
    let res' :=
      if prop.kind != .limb then res
      else match index.get? prop.subject, prop.theorem?.bind index.get? with
        | some f, some thm =>
          if (res.get? f).isSome then res
          else match Pinned.limbAt? cfg.limbPins (p.addr f) with
            | some op =>
              match checkLimb cfg p cfg.limbPins f op thm with
              | .ok () => res.insert f (.limb op thm)
              | .error _ => res
            | none => res
        | _, _ => res
    limbLoop cfg p index rest res'

private def handleSrcTablePrim (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeIngressOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let cfg : Config := { autoArrays := true, nativeArrays := true }
    let p := inp.program
    let index := addrIndexLoop p p.size AddrMap.empty
    let props := inp.proposals.toList
    let apins := ArrayPins.forProgram p
    let r1 := primLoop cfg p p.size p.table.resolve
    let r2 := if cfg.words then wordLoop cfg p index props r1 else r1
    let r3 := arrayHintLoop apins p index props r2
    let r4 := autoArrayLoop apins p p.size r3
    let r5 := match p.known.arrayMk with
      | some cMk =>
        if (r4.get? cMk).isSome then r4
        else match checkArrayPrim apins p cMk .mk with
          | .ok () => r4.insert cMk (.array .mk cMk)
          | .error _ => r4
      | none => r4
    let r6 := if cfg.words then limbLoop cfg p index props r5 else r5
    let p' := { p with table := { p.table with resolve := r6 } }
    let out : IngressOut := { inp with program := p' }
    let payload := encodeIngressOut out
    .ok (s!"srcTablePrim: resolved={r6.toList.length} wire={payload.size}B", payload)

def stageSrcTablePrimRun (req : ByteArray) : ByteArray :=
  match handleSrcTablePrim req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxOS.SelfHost.StageSrcTablePrim
