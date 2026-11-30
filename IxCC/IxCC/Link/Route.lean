import IxCC.Recheck.Rc.Replay
import IxCC.Link.Fir
import IxCC.Link.NatLib
import IxCC.Link.UnitId

/-! # The reference-counted route with the `Nat` unit linked (`IxCC.Link.Route`)

Design note: `plans/ONE-PIPELINE.md`, section 4.4, decision D5(a). `runLinked id L` is
`RcReplay.run` with one step added after `Fir.lower`: the program's `Fir` is linked with the unit's
image (`linkFir`), and the back half (sinking, ownership admission, `Cfg.Rc`, the native lowering,
the back end) runs over the linked program. Before anything else the image's bytes must have the
identity's digest (`UnitId.check`); otherwise the route refuses (`fir.unit`).

Today the native lowering is still the transitional one: a `Nat` primitive's overflow edge is
`fail natOverflow`, and no function of the program calls the unit. Lane N2's lowering, which sends
the slow path of primitive `op` to `slowFn P.size L op`, is what `LinkStatement`
(`IxCC.Link.Statement`) is about; it replaces the lowering call below when it lands, and the
statement does not change.
-/

set_option autoImplicit false

namespace IxCC.Link

open IxCC.Recheck (Config Err)

/-- The front half of the linked route: `RcReplay.runFront` with the unit linked at `Fir`. -/
def runFrontLinked (id : UnitId) (L : NatLib) (cfg : Config) (P : Src.Program) (c : Recheck.RcReplay.Cert) :
    Except Err Recheck.RcReplay.Front := do
  unless id.check L.bytes do
    throw { stage := .fir, code := "fir.unit", message := "the Nat unit's image does not have the pinned digest" }
  let (src, checked) ← Recheck.front cfg P c.base
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let anf ← Recheck.anfOf c.base src lam
  let rawFir ← (Fir.lower anf).mapError Err.ofFir
  let linked ← (linkFir rawFir L.prog).mapError fun message =>
    { stage := .fir, code := "fir.link", message }
  let fir := Own.Plain.Sink.run linked.prog
  let own ← (Own.Plain.Certificate.admit fir c.own).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate₀ := Cfg.Rc.generate fir own.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  let candidate := Cfg.Rc.Raw.withLayout fir candidate₀
  unless Cfg.Rc.checkScopedProgram fir own.bodies candidate own.borrows own.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  let lowered ← (Cfg.Rc.Public.lower { names := cfg.names } fir own.bodies candidate own.borrows own.uniqs).mapError fun message =>
    { stage := .rt, code := "rc.lower", message }
  return {
    src, checked, lam, anf, fir, own, cfg := candidate
    lowered := lowered.runtime, drop := lowered.drop }

/-- **The linked route**: `RcReplay.run` over `runFrontLinked`. -/
def runLinked (id : UnitId) (L : NatLib) (cfg : Config) (P : Src.Program) (c : Recheck.RcReplay.Cert) :
    Except Err Recheck.RcReplay.Artifact := do
  let f ← runFrontLinked id L cfg P c
  let root := (f.src.roots.head?.map (·.1)).getD default
  let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
  let cfg := { cfg with provenance := some provenance }
  let (_, xl, stacked, program, exports) ← Recheck.RcReplay.backTyped cfg f root c.base
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports provenance).mapError Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
  return { front := f, backend, roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows }

end IxCC.Link
