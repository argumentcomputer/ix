import Ix.Cert.Aggr.V7ReceiptLinks

/-! Controls for public entry selection and positional v7 receipt traversal.
The synthetic receipts below test the bookkeeping only. Successful verifier
calls need independently generated proofs. -/

set_option autoImplicit false
namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open IxVM.Refinement (packDigest)

run_cmd do
  for p in [_root_.MultiStark.V7.aggregateV7CompactProgram, fixedTemplate] do
    let prepared ← Lean.ofExcept (Modules.prepareWithKey (·.val) p [_root_.MultiStark.aggregateV7Entry])
    let src := prepared.environment.source
    unless check src && checkFns src PairDispatch.program &&
        checkFns src Pair.program && checkFns src Quad.program do
      throwError "the receipt checks disagree with a deployed v7 source"

private def keys : WrapKeys := ⟨"vm".toUTF8, ⟨7, by decide⟩, "self".toUTF8, ⟨11, by decide⟩⟩
private def ptr (n : Nat) : Val := .ptr (.tuple (List.replicate 64 .field)) n
private def sample : Call F :=
  ⟨"AggregationV7::aggr_wrap",
    wrapArgs 0 (ptr 0) (ptr 1) 7 11 (packDigest (Address.b2m16 keys.allowed))
      (packDigest (Address.b2m16 "output".toUTF8)),
    [keyCell keys.vmKey, keyCell keys.selfKey]⟩
private def nested : Call F := { sample with name := pairName false }

#guard wrapIdentity keys 0 "output".toUTF8 [sample]
#guard !wrapIdentity keys 0 "output".toUTF8 []
#guard !wrapIdentity keys 0 "output".toUTF8 [nested, sample]
#guard !wrapIdentity keys 0 "output".toUTF8 [sample, nested]
#guard !wrapIdentity keys 1 "output".toUTF8 [sample]
#guard !wrapIdentity keys 0 "other".toUTF8 [sample]
#guard !wrapIdentity keys 0 "output".toUTF8 [{ sample with heap := sample.heap.reverse }]

private def vm (n : UInt8) : ReceiptTree := .leaf (.contains Address.zero Address.zero) ⟨#[n]⟩
private def r : EntryReceipt := ⟨"output".toUTF8, ByteArray.empty, [], [sample]⟩
private def tree : ReceiptTree :=
  .wrap r (.quad r (.pair r (vm 0) (vm 1)) (vm 1) (.wrap r (vm 2)) (vm 3))
private def marker (path : List Nat) :=
  (tree.atPath path).map fun child => child.output.envelope
#guard tree.leaves.map Prod.snd == [⟨#[0]⟩, ⟨#[1]⟩, ⟨#[1]⟩, ⟨#[2]⟩, ⟨#[3]⟩]
#guard marker [0,0,1] == some ⟨#[1]⟩
#guard marker [0,1] == some ⟨#[1]⟩
#guard marker [0,2,0] == some ⟨#[2]⟩
#guard marker [0,3] == some ⟨#[3]⟩
#guard (marker [0,0,2]).isNone && (marker [0,4]).isNone && (marker [1]).isNone
#guard !(vm 0).checkReceipts keys ByteArray.empty false
#guard !(vm 0).checkReceipts keys ByteArray.empty true
#guard !tree.checkReceipts keys ByteArray.empty false

end Ix.Cert.Aggr.V7Child
