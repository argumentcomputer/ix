import IxCC.Recheck.Rc.Produce
import IxCC.Src.AutoHints
import IxCC.BigNat.NatEntry
import IxCC.Link.NatLib
import IxCC.Link.Fir

/-! # Producing the `Nat` unit's image (`IxCC.Link.Produce`)

The unit's image is made by this pipeline's front half, exactly as `ixcc compile --rc on` runs it
(`Src.AutoHints.normalizeEquationsJson`, `Recheck.ingress`, `Recheck.Config.forInput`,
`Recheck.RcReplay.produceFir`), from the library's committed closure, frozen by `ix compile`
with the twenty entries `IxCC.BigNat.NatEntry.entryConstNames` as roots (lane N0's probe,
`notes/nat-fir.md`). The image is the `Fir` program right after `Fir.lower` (`rawFir`): the linked
route sinks the linked program as a whole (`runFrontLinked`). Its entries are the exports in root
order; the sixteen with a primitive (`natEntryConsts`) form the entry table.

A pure function of the closure's bytes and the equations: the same compiler on the same closure
makes the same image, byte for byte. -/

set_option autoImplicit false

namespace IxCC.Link

/-- The entry table from the exports, in `entryConstNames` order. -/
def entriesOf (exports : List Fir.FunId) : List (Lam.Prim × Fir.FunId) :=
  natEntryConsts.filterMap fun (op, name) =>
    match BigNat.NatEntry.entryConstNames.idxOf? name with
    | some i => exports[i]?.map (op, ·)
    | none => none

/-- The files the library's closure is frozen from, relative to the IxCC package: `NatEntry` and its
import closure, and the toolchain. A change to any of them makes the committed image stale
(`tests-nat-unit --sources` fails until `nat-unit write` regenerates it). -/
def librarySources : List String :=
  [ "lean-toolchain", "IxCC/BigNat/NatEntry.lean", "IxCC/Nat/Rep.lean", "IxCC/BigNat.lean"
  , "IxCC/BigNat/LimbOps.lean", "IxCC/BigNat/Basic.lean", "IxCC/BigNat/Linear.lean"
  , "IxCC/BigNat/Toom3.lean", "IxCC/BigNat/Mul.lean", "IxCC/BigNat/InvDiv.lean"
  , "IxCC/BigNat/Div.lean", "IxCC/BigNat/Lehmer.lean", "IxCC/BigNat/GcdConv.lean" ]

/-- **The unit's image** from the library's closure and its equations. -/
def produceImage (closure : ByteArray) (equations : Lean.Json) : Except String UnitImage := do
  let roots := BigNat.NatEntry.entryConstNames
  let env ← Ixon.V3.decodeAnonymousEnv closure
  let (hints, _) ← Src.AutoHints.normalizeEquationsJson env equations roots
  let inp ← (Recheck.ingress closure hints []).mapError (·.render)
  let cfg := Recheck.Config.forInput {} inp
  let p ← (Recheck.RcReplay.produceFir cfg inp).mapError (·.render)
  let entries := entriesOf p.rawFir.exports
  unless entries.length == natEntryConsts.length do
    throw s!"nat-unit: {entries.length} of {natEntryConsts.length} entries found among the exports"
  return { prog := p.rawFir, entries }

/-- **The plain-RC certificate of a program with the unit linked**: `RcReplay.produceWith` with the
unit linked into the produced `Fir` (`linkFir`) and the linked program sunk, so its ownership
certificate and back-end decisions cover the unit's functions too. The certificate `runLinked`
replays. -/
def produceLinked (cfg : Recheck.Config) (input : Recheck.Input) (L : NatLib) :
    Except Recheck.Err Recheck.RcReplay.Produced := do
  let cfg := cfg.forInput input
  let front ← Recheck.RcReplay.produceFir cfg input
  let linked ← (linkFir front.rawFir L.prog).mapError fun message =>
    { stage := .fir, code := "fir.link", message }
  let fir := Own.Plain.Sink.run linked.prog
  Recheck.RcReplay.finishPlainRcCert cfg { front with fir, rawFir := linked.prog }

end IxCC.Link
