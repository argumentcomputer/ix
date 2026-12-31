import Ix.Cert.Aggr.V7PairChildren

/-! Ordered public rows for the four child slots of a v7 join. We split
the decoder calls by position, without deduplicating calls or digests.
Each half reuses the binary join's exact canonical row checks. -/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child

open _root_.MultiStark (F)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)

/-- The decoder calls in execution order, including repeated calls. -/
def quadDecoders (calls : Calls) : Calls :=
  calls.filter (fun c => c.name == decoder)

/-- Recover the four canonical rows grouped as slots (0,1) and (2,3). -/
def quadRows (calls : Calls) : Option ((List F × List F) × (List F × List F)) :=
  let ds := quadDecoders calls
  if ds.length == 4 then Option.map₂ Prod.mk (pairRows (ds.take 2)) (pairRows (ds.drop 2))
  else none

/-- Require four decoder calls and match each pair of rows to its two
transparent child preambles. This checks the supplied trace, not the root proof. -/
def carriesQuadBodies (calls : Calls) (a b c d : ByteArray) : Bool :=
  let ds := quadDecoders calls
  ds.length == 4 && carriesPairBodies (ds.take 2) a b && carriesPairBodies (ds.drop 2) c d

theorem carriesQuadBodies_iff {calls : Calls} {a b c d : ByteArray} :
    carriesQuadBodies calls a b c d = true ↔
      (quadDecoders calls).length = 4 ∧
      carriesPairBodies ((quadDecoders calls).take 2) a b = true ∧
      carriesPairBodies ((quadDecoders calls).drop 2) c d = true := by
  simp only [carriesQuadBodies, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- The same observed trace cannot be matched by another accepted
quadruple with a different role or full commitment in any slot. Neither
distinctness of children nor injectivity of the hash is assumed. -/
theorem quadChildrenBinding {k : WrapKeys} {calls : Calls} {a b c d a' b' c' d' : PairChild}
    (okA : v7Backend.verifyV7Envelope false (a.key k) (a.wire k) a.envelope = .ok ())
    (okB : v7Backend.verifyV7Envelope false (b.key k) (b.wire k) b.envelope = .ok ())
    (okC : v7Backend.verifyV7Envelope false (c.key k) (c.wire k) c.envelope = .ok ())
    (okD : v7Backend.verifyV7Envelope false (d.key k) (d.wire k) d.envelope = .ok ())
    (wire : carriesQuadBodies calls a.envelope b.envelope c.envelope d.envelope = true)
    (okA' : v7Backend.verifyV7Envelope false (a'.key k) (a'.wire k) a'.envelope = .ok ())
    (okB' : v7Backend.verifyV7Envelope false (b'.key k) (b'.wire k) b'.envelope = .ok ())
    (okC' : v7Backend.verifyV7Envelope false (c'.key k) (c'.wire k) c'.envelope = .ok ())
    (okD' : v7Backend.verifyV7Envelope false (d'.key k) (d'.wire k) d'.envelope = .ok ())
    (wire' : carriesQuadBodies calls a'.envelope b'.envelope c'.envelope d'.envelope = true) :
    a.kind = a'.kind ∧ b.kind = b'.kind ∧ c.kind = c'.kind ∧ d.kind = d'.kind ∧
    Address.b2m16 a.statement = Address.b2m16 a'.statement ∧
    Address.b2m16 b.statement = Address.b2m16 b'.statement ∧
    Address.b2m16 c.statement = Address.b2m16 c'.statement ∧
    Address.b2m16 d.statement = Address.b2m16 d'.statement := by
  obtain ⟨_, ab, cd⟩ := carriesQuadBodies_iff.mp wire
  obtain ⟨_, ab', cd'⟩ := carriesQuadBodies_iff.mp wire'
  obtain ⟨ka, kb, da, db⟩ := pairChildrenBinding okA okB ab okA' okB' ab'
  obtain ⟨kc, kd, dc, dd⟩ := pairChildrenBinding okC okD cd okC' okD' cd'
  exact ⟨ka, kb, kc, kd, da, db, dc, dd⟩

end Ix.Cert.Aggr.V7Child
