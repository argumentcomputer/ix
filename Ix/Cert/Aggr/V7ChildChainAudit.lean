import Ix.Cert.Aggr.V7ChildChain

/-! # Controls for observations of v7 recursive wraps

These controls use typed heap pointers and real key and statement hashing.
They exercise the observation selector. A selected call alone is neither
an observed execution nor a valid envelope.
-/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open IxVM.Refinement (packDigest)

private def keys : WrapKeys where
  vmKey := "vm".toUTF8
  vmIdx := ⟨7, by decide⟩
  selfKey := "self".toUTF8
  aggrIdx := ⟨11, by decide⟩

private def out := "claim".toUTF8

private def atKey (i : Nat) : Val := .ptr (.tuple (List.replicate 64 .field)) i

private def sample (kind : F) : Call F :=
  ⟨"AggregationV7::aggr_wrap", wrapArgs kind (atKey 0) (atKey 1) 7 11
      (packDigest (Address.b2m16 keys.allowed)) (packDigest (Address.b2m16 out)),
    [keyCell keys.vmKey, keyCell keys.selfKey]⟩

private def alterAddress (k : ByteArray) : Val :=
  let changed := (Address.b2m16 k).hash.set! 63 (((Address.b2m16 k).hash)[63]! ^^^ 1)
  .tuple (changed.data.toList.map fun b => .field (b.toNat : F))

#guard matchesWrap keys 0 out (sample 0)
#guard matchesWrap keys 1 out (sample 1)
#guard !matchesWrap keys 0 out (sample 1)
#guard !matchesWrap keys 1 "other".toUTF8 (sample 1)
#guard !matchesWrap keys 1 out { sample 1 with name := "AggregationV7::aggr_pair" }
#guard !matchesWrap keys 0 out { sample 0 with args := (sample 0).args.set 3 (natV 8) }
#guard !matchesWrap keys 1 out { sample 1 with args := (sample 1).args.set 4 (natV 12) }
#guard !matchesWrap keys 1 out { sample 1 with heap := [keyCell keys.selfKey, keyCell keys.vmKey] }
#guard !matchesWrap keys 1 out { sample 1 with heap := [keyCell keys.vmKey] }
#guard !matchesWrap keys 0 out { sample 0 with heap := [alterAddress keys.vmKey, keyCell keys.selfKey] }
#guard !matchesWrap keys 1 out { sample 1 with heap := [keyCell keys.vmKey, alterAddress keys.selfKey] }

/-- info: 'Ix.Cert.Aggr.V7Child.ObservedEntry.wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ObservedEntry.wrap

/-- info: 'Ix.Cert.Aggr.V7Child.WrapTrace.leafObservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WrapTrace.leafObservation

/-- info: 'Ix.Cert.Aggr.V7Child.WrapTrace.binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WrapTrace.binding

/-- info: 'Ix.Cert.Aggr.V7Child.terminalBinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminalBinding

end Ix.Cert.Aggr.V7Child
