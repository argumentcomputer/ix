import Ix.Cert.MultiStarkSource.WorldTransfer
import Ix.Cert.MultiStarkSource.ByteStream
import IxVM_A_Refinement.Ingress.Blake3

set_option autoImplicit false

/-! # The aggregator's `Blake3::hash`

The aggregator and IxVM include the same BLAKE3 library. `blake3Names` lists the functions
and maps the aggregator's `Blake3::hash` reaches; `sourceAgree` checks, by evaluation, that
each is the same in both programs and that their bodies are closed over the list
(`Ix.Cert.MultiStarkSource.WorldTransfer`). The two sources share their static tables, so the
aggregator's world `W` and IxVM's agree on the list (`blake3_agree`), and every derivation of
one of these functions in `W` is one in IxVM's world (`toIxVM`, `toIxVMObs`). IxVM's
refinement proofs about them then hold in `W`: `hash_spec` is IxVM's
`IxVM.Refinement.Ingress.hash_spec`. -/

namespace MultiStarkSource.Aggregate.Hash

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer

/-- `multistark_closure% name` is the list of the functions and maps the aggregator's
function `name` reaches, itself included, computed where it is elaborated. -/
elab "multistark_closure% " s:str : term => do
  letI := Derive.aggregateTarget
  let (fs, ms) := Aiur.Generic.Derive.closure Aggregate.program [s.getString]
  return Lean.toExpr (fs ++ ms)

/-- The functions and maps `Blake3::hash` reaches, and the one generic instance among them,
`Lists::is_empty` at `Field` (the closure names a call by its function, its instance by the
call's type arguments). -/
def blake3Names : List String :=
  multistark_closure% "Blake3::hash" ++ [instanceName [] "Lists::is_empty" (some [.field])]

/-- **The aggregator's world and the standalone BLAKE3 world agree on the BLAKE3 library.** -/
theorem blake3_agree : Agree W IxVM_A_Refinement.Blake3World.source.world (· ∈ blake3Names) :=
  agree_of_sourceAgree (fuel := 2) (by decide +kernel) rfl

/-- A derivation in `W` of a BLAKE3 library function is one in the standalone BLAKE3 world. -/
theorem toIxVM {name : String} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} (hn : name ∈ blake3Names) (ev : EvalFn W name args h r h') :
    EvalFn IxVM_A_Refinement.Blake3World.source.world name args h r h' :=
  EvalFn.transfer blake3_agree ev hn

/-- A derivation in `W` of a BLAKE3 library function is an observed one in the standalone BLAKE3 world. -/
theorem toIxVMObs {name : String} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} (hn : name ∈ blake3Names) (ev : EvalFn W name args h r h') :
    ∃ cs, ObsFn IxVM_A_Refinement.Blake3World.source.world name args h r h' cs :=
  (toIxVM hn ev).observe

/-- **`Blake3::hash`** on a byte stream holding `bytes` returns the model
`Aiur.Library.Blake3.hashModel bytes`, in an extension of the heap. -/
theorem hash_spec {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake3::hash" [inp] h r h') (hs : Leaf.Stream h bytes inp) :
    Heap.Extends h h' ∧
      r = IxVM.Refinement.Ingress.vecV (Aiur.Library.Blake3.hashModel bytes) := by
  obtain ⟨cs, ob⟩ := toIxVMObs (by decide +kernel) ev
  exact IxVM.Refinement.Ingress.hash_spec hs ob

/-- **`Blake3::hash` computes BLAKE3**: on fewer than `2^64` bytes, the bytes of its result
are `Blake3.Pure.digest bytes`. -/
theorem hash_digest_spec {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Blake3::hash" [inp] h r h') (hs : Leaf.Stream h bytes inp)
    (native : _root_.Blake3.Pure.NativeInput bytes) :
    Heap.Extends h h' ∧
      r = IxVM.Refinement.Ingress.vecV (Aiur.Library.Blake3.hashModel bytes) ∧
      _root_.Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) =
        _root_.Blake3.Pure.digest bytes :=
  ⟨(hash_spec ev hs).1, (hash_spec ev hs).2, Aiur.Library.Blake3.hash_model_spec bytes native⟩

end MultiStarkSource.Aggregate.Hash
