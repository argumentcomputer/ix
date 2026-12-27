import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.SrcCodec
import IxOS.SelfHost.SrcEqnClean
import IxCC.Recheck.NatLib

/-!
# Self-Hosted Compiler Stage: Counted-Cells `NatLib` Verification & Attachment (`IngressOut` → `IngressOut`)

Runs ONLY `Recheck.NatLib.{neededOps?, check, libraryOf, attach}` plus a `sameHeaderBinderMode`-free
`libraryProposalsClean` on the already-read `Src.Program`. Zero `AutoHints`, zero `Src.Ingress`,
zero `Ixon.V3.Env`, zero `Blake3`.
-/

set_option autoImplicit false

namespace IxOS.SelfHost.StageNatLibCheck

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.SrcCodec

private def ownUnfoldingClean? (p : IxCC.Src.Program) (index : IxCC.Src.AddrMap IxCC.Src.CId)
    (cache : IxCC.Src.Table.RefsCache) (L : IxCC.Src.NatSet) (c : IxCC.Src.CId)
    (prop : IxCC.Src.Proposal) :
    Option (IxCC.Src.CId × IxCC.Src.Term) × IxCC.Src.Table.RefsCache :=
  match prop.theorem?.bind index.get? with
  | none => (none, cache)
  | some t =>
    match p.decl? t with
    | some (.thm _ _ ty _) =>
      match IxCC.Src.Table.eqApp? p ty.pis.2 with
      | none => (none, cache)
      | some (_, _, rhs) =>
        if !(rhs.mentions c &&
            (IxCC.Src.NatMap.toList (IxCC.Recheck.NatLib.termConsts rhs .leaf)).all fun (d, _) =>
              d == c || L.contains d || IxCC.Recheck.NatLib.codeless p d) then
          (none, cache)
        else if !IxCC.Recheck.NatLib.recursiveByValue p (p.size + 1) c then
          (none, cache)
        else
          let (res, cache') := IxOS.SelfHost.SrcEqnClean.checkEqnCClean p cache c t
          (if res.isOk then some (c, ty) else none, cache')
    | _ => (none, cache)

private def libraryProposalsClean (p : IxCC.Src.Program) (L : IxCC.Src.NatSet)
    (props : Array IxCC.Src.Proposal) : Array IxCC.Src.Proposal :=
  match L with
  | .leaf => props
  | _ =>
    let index := IxCC.Src.Table.addrIndex p
    let about (prop : IxCC.Src.Proposal) : Option IxCC.Src.CId :=
      if prop.kind == .eqn then (index.get? prop.subject).filter L.contains else none
    let (infoRev, _) := props.toList.foldl (init := ([], IxCC.Src.Table.RefsCache.empty p))
      fun (acc, cache) prop =>
        match about prop with
        | none => ((prop, none) :: acc, cache)
        | some c =>
          let (o, cache') := ownUnfoldingClean? p index cache L c prop
          ((prop, some o) :: acc, cache')
    let info := infoRev.reverse
    let own := info.filterMap fun (_, o) => o.bind id
    (info.filterMap fun
      | (prop, none) => some prop
      | (_, some none) => none
      | (prop, some (some (c, ty))) =>
        if own.all fun (d, ty') => d != c || ty'.eqv ty then some prop else none).toArray

private def handleNatLibCheck (req : ByteArray) : Except (UInt8 × String) (String × ByteArray) :=
  match decodeIngressOut req with
  | .error e => .error (2, e)
  | .ok inp =>
    let plainRcOnly := (inp.flags &&& 0x08) != 0
    if plainRcOnly || inp.natCands.isEmpty then
      let out : IngressOut := { inp with natCands := #[] }
      let payload := encodeIngressOut out
      .ok (s!"natLibCheck: skipped wire={payload.size}B", payload)
    else
      let needed? : Option (List IxCC.Lam.Prim) :=
        IxCC.Recheck.NatLib.neededOps? inp.program inp.proposals
      let skipAll := match needed? with | some [] => true | _ => false
      if skipAll then
        let out : IngressOut := { inp with natCands := #[], natRepEqns := [] }
        let payload := encodeIngressOut out
        .ok (s!"natLibCheck: needed=0 wire={payload.size}B", payload)
      else
        let chk := IxCC.Recheck.NatLib.check inp.program inp.natCands.toList
        let entries0 : List IxCC.Recheck.NatLib.Entry := chk.1
        let diags : List (Option IxCC.Lam.Prim × String) := chk.2
        let entries : List IxCC.Recheck.NatLib.Entry := match needed? with
          | some ops => entries0.filter fun (e : IxCC.Recheck.NatLib.Entry) => ops.contains e.op
          | none => entries0
        if entries.isEmpty then
          let out : IngressOut :=
            { inp with natCands := #[], natEntries := [], natDiags := diags }
          let payload := encodeIngressOut out
          .ok (s!"natLibCheck: entries=0 wire={payload.size}B", payload)
        else
          let proposals2 := libraryProposalsClean inp.program
            (IxCC.Recheck.NatLib.libraryOf inp.program entries) inp.proposals
          let p3 := IxCC.Recheck.NatLib.attach inp.program entries
          let out : IngressOut :=
            { inp with
              natCands := #[]
              natEntries := entries.map IxCC.Recheck.NatLib.Entry.op
              natDiags := diags
              proposals := proposals2
              program := p3 }
          let payload := encodeIngressOut out
          .ok (s!"natLibCheck: entries={entries.length} wire={payload.size}B", payload)

def stageNatLibCheckRun (req : ByteArray) : ByteArray :=
  match handleNatLibCheck req with
  | .ok (msg, payload) => encodeResponse 0 msg payload
  | .error (code, msg) => encodeResponse code msg ByteArray.empty

end IxOS.SelfHost.StageNatLibCheck