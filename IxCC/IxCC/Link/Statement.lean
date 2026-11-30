import IxCC.Link.Route
import IxCC.Recheck.Rc.Linked
import IxCC.Recheck.Rc.Proof.FrontLanguage

/-! # The linking theorem, as a statement (`IxCC.Link.Statement`)

Design note: `plans/ONE-PIPELINE.md`, sections 4.4 and 6 (`LinkStatement`), with the lead's
ruling on design issue D-N3-1 (`notes/nat-link.md`): the statement takes **two** named hypotheses
about the pinned image, `NatLib.Spec` and `NatLib.TotalBig`.

`LinkStatement id L`: given both hypotheses of the unit `L`, every artifact the linked route
accepts (`runLinked id L`), run under any driver that keeps its contract,

1. **refines the source** on the inputs the route covers whose results observe only naturals
   below `2^63` (`Sem.RefinesOn`, the shape of `RcReplay.object_refines`), and
2. **never reports `natOverflow`** on a covered input whose arguments the entry ABI passes as tagged
   immediates (below `2^63`).

The second clause is restricted to such inputs because the object's entry ABI
(`X86.Linked.call`, the root wrapper's status 3) reports `natOverflow` for an argument at or above
`2^63` whatever the library does: that restriction is a seam of the input ABI, not of linking
(design issue D-N3-3), and it is removed when the root ABI passes big arguments as limb cells.
The first clause is restricted to results below `2^63` for the same reason on the way out (seam
O12, `ResultsBelow`): `Rt.readback` reads a `Nat` result from a tagged word only, so a limb-cell
result observes nothing; it is removed when readback reads limb cells (root-abi). The other two
sources of `natOverflow`, O13 and O14, are not seams: `runLinked` declines such programs
(`natOverflowSites`, `IxCC.Link.Route`).

Not proved: the proof needs lane N1's `Own` semantics with limb cells and lane N2's lowering of
the slow path as a call of `slowFn`; it instantiates the per-primitive family of
`Rt/BigNat/Proof.lean` (`PrimCoreBig`) with `SlowPathEnv` built from the unit's function-level
refinement (`FirLinked.unit`), `Spec` and `TotalBig`.

`TransitionalStatement` is the first clause alone: what the linked route should satisfy while the
lowering still fails with `natOverflow` and nothing calls the unit (design §4.7). -/

set_option autoImplicit false

namespace IxCC.Link

open IxCC.Sem (Lang)
open IxCC.Recheck.RcReplay (Cert Artifact)

/-- No run of `t` on an input of `D` reports `natOverflow`. -/
def NoNatOverflowOn {I T : Type} [Lang I T] (D : I → Prop) (t : T) : Prop :=
  ∀ i, D i → ∀ k, Lang.run t i k ≠ .resource .natOverflow

/-- An input whose `Nat` arguments the entry ABI passes as tagged immediates. -/
def ImmInput (i : Nat × List Nat) : Prop := ∀ n, n ∈ i.2 → n < natImmLimit

mutual

/-- Every natural in an observation is below `b`. -/
def obsNatsBelow (b : Nat) : Sem.Obs → Bool
  | .nat n => decide (n < b)
  | .word _ => true
  | .ctor _ fs => obsListNatsBelow b fs
  | .bytes _ => true

def obsListNatsBelow (b : Nat) : List Sem.Obs → Bool
  | [] => true
  | o :: os => obsNatsBelow b o && obsListNatsBelow b os

end

/-- Every result of `s` on input `i` observes only naturals below `b` (seam O12: the entry ABI reads
a result back from tagged words only, so a limb-cell result observes nothing). -/
def ResultsBelow {I S : Type} [Lang I S] (s : S) (b : Nat) (i : I) : Prop :=
  ∀ k v o, Lang.run s i k = .ok v → Lang.obs v = some o → obsNatsBelow b o = true

/-- **The route's statement** for one accepted artifact: refinement on the covered inputs whose results
observe naturals below `2^63` only (seam O12), and no `natOverflow` on the covered inputs the ABI
passes (seam D-N3-3). -/
def LinkedSound (cert : Cert) (a : Artifact) : Prop :=
  ∀ (driver : X86.Driver), driver.Ok a.backend.encoded.text.size →
    Sem.RefinesOn (fun i => a.front.Covered cert i ∧ ResultsBelow a.front.source natImmLimit i)
        a.front.source (a.linked driver) ∧
      NoNatOverflowOn (fun i => a.front.Covered cert i ∧ ImmInput i) (a.linked driver)

/-- **The linking theorem, as a statement.** -/
def LinkStatement (id : UnitId) (L : NatLib) : Prop :=
  L.Spec → L.TotalBig →
    ∀ (cfg : Recheck.Config) (P : Src.Program) (cert : Cert) (a : Artifact),
      runLinked id L cfg P cert = .ok a → LinkedSound cert a

/-- **The transitional statement**: the linked route refines the source, with `natOverflow` still a
possible resource failure (which refinement allows). No hypothesis about the unit: nothing calls it. -/
def TransitionalStatement (id : UnitId) (L : NatLib) : Prop :=
  ∀ (cfg : Recheck.Config) (P : Src.Program) (cert : Cert) (a : Artifact),
    runLinked id L cfg P cert = .ok a →
      ∀ (driver : X86.Driver), driver.Ok a.backend.encoded.text.size →
        Sem.RefinesOn (fun i => a.front.Covered cert i ∧ ResultsBelow a.front.source natImmLimit i)
          a.front.source (a.linked driver)

/-- The linking theorem gives the transitional one's conclusion. -/
theorem LinkStatement.transitional {id : UnitId} {L : NatLib} (h : LinkStatement id L)
    (hs : L.Spec) (ht : L.TotalBig) : TransitionalStatement id L :=
  fun cfg P cert a ha driver hd => (h hs ht cfg P cert a ha driver hd).1

end IxCC.Link
