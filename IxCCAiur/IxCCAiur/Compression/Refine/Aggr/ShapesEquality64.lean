import IxCCAiur.Compression.Refine.Aggr.ShapesOrder64
import IxCCAiur.Compression.Refine.Aggr.ShapesBlocks64
import IxCCAiur.Compression.Refine.Aggr.ShapesUnion

/-! The current comparator and the exact equality case of the sixteen-word order. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Aggregate.Leaf (Stream byteV)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open WireBridge (ofBytes)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 RepOptAddr64 CheckEnvCtx64 RepCtx64
  readAddr64 readOptAddr64 parseCheckEnv64 readAddr64_ofBytes b2m16Addr b2m16KeyDigest
  pack_hash_b2m16_spec)

theorem aggrAddressOrder64_eq_one (a b : Addr64) : aggrAddressOrder64 a b = 1 ↔ a = b :=
  (aggrAddressOrder64_spec a b).2.1

theorem addr64_eq_of_natV_one {x y : Addr64}
    (e : natV (if x = y then 1 else 0) = .field 1) : x = y := by
  by_contra h
  simp [h] at e

theorem address_order64_refines {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {a b : Addr64} (hx : RepAddr64 h a x) (hy : RepAddr64 h b y)
    (ob : ObsFn W "Aggregation::aggr_address_order" [x, y] h r h' cs) :
    r = natV (aggrAddressOrder64 a b) ∧ h' = h :=
  address_order_refines hx hy ob

end Refine.Aggregation
