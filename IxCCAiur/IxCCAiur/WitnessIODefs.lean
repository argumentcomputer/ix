import IxCCAiur.Blake3Core
import Aiur.Library.U32
import Aiur.Library.List
import Aiur.Library.Bytes
import Aiur.Library.Bytes.Correctness

/-! # Core Witness-Stream Representation & Type Aliases (`IxCCAiur.WitnessIODefs`)

Extracted from `IxCCAiur.WitnessIO` so `IxCCAiur.KernelPrimCore` and downstream
primitive specs can depend on `ByteStreamRel` and witness-stream type aliases without
waiting on `IxCCAiur.Backward` or the full `WitnessIO` soundness suite. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.WitnessIO

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Blake3Spec (byteStreamEnum bv)

section RepresentationsDefs

variable {F : Type} [Field F]

/-- Canonical `Bytes::Stream = &Lists::Node<UInt8::U8>` relation on heap `h`,
definitionally identical to `Blake3Spec.Stream` and `Aiur.Library.Bytes.RepByteStream`. -/
abbrev ByteStreamRel (h : Heap F) (bs : List UInt8) (ptr : SourceValue F) : Prop :=
  Aiur.Library.Bytes.RepByteStream byteStreamEnum h bs ptr

theorem ByteStreamRel.mono {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂)
    {bs : List UInt8} {ptr : SourceValue F} (hr : ByteStreamRel h₁ bs ptr) :
    ByteStreamRel h₂ bs ptr :=
  Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext hr

theorem ByteStreamRel.allocNil (h : Heap F) :
    ByteStreamRel (h ++ [.construct byteStreamEnum "Nil" []]) []
      (.ptr (.enum byteStreamEnum) h.length) :=
  .nil (by simp)

theorem ByteStreamRel.allocCons {h : Heap F} {b : UInt8} {bs : List UInt8}
    {tailPtr : SourceValue F} (htail : ByteStreamRel h bs tailPtr) :
    ByteStreamRel (h ++ [.construct byteStreamEnum "Cons" [bv b, tailPtr]]) (b :: bs)
      (.ptr (.enum byteStreamEnum) h.length) :=
  .cons (by simp) rfl (htail.mono (Heap.Extends.snoc h _))

end RepresentationsDefs

/-- Source-level Formal Aiur type aliases for witness-stream modules. -/
def u8Ty : Lower.Ty := .named "UInt8::U8" []
def u32Ty : Lower.Ty := .named "UInt32::U32" []
def byteStreamTy : Lower.Ty := .named "Bytes::Stream" []

end IxCC.AiurBackend.WitnessIO
