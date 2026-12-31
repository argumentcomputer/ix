import Ix.Cert.Aggr.V7ReceiptLinks

/-! Receipt checks on transparent wrapper fixtures. The calls
are constructed from public data and do not witness a source evaluation. -/
set_option autoImplicit false
namespace Tests.Ix.V7Receipt

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Ix.Cert.Aggr.V7Child
open _root_.MultiStark (F)
open IxVM.Refinement (packDigest digestValue)
open Ix.Cert.MultiStark (baseToFp)

private def rowPtr (n : Nat) : Val := .ptr (.enum wordNode) n
private def addr (n : Nat) : Val := .ptr (.tuple (List.replicate 64 .field)) n

private def rowCall (k : WrapKeys) (kind : F) (xs : List F) : Call F :=
  let cells : Heap F := xs.zipIdx.map fun (x, i) =>
    .construct wordNode "Cons" [wordV x, rowPtr (i+1)]
  ⟨decoder, [.field kind, rowPtr 0, natV k.vmIdx.val, natV k.aggrIdx.val,
    digestValue (packDigest (Address.b2m16 k.allowed))], cells ++ [.construct wordNode "Nil" []]⟩

private def receipt (k : WrapKeys) (stmt env : ByteArray) (kind : F) (xs : List F) : EntryReceipt :=
  let heap := [keyCell k.vmKey, keyCell k.selfKey]
  let args := wrapArgs kind (addr 0) (addr 1) k.vmIdx.val k.aggrIdx.val
    (packDigest (Address.b2m16 k.allowed)) (packDigest (Address.b2m16 stmt))
  ⟨stmt, env, heap, [⟨"AggregationV7::aggr_wrap", args, heap⟩, rowCall k kind xs]⟩

private def payload (wire : ByteArray) : IO (List F) := do
  let some rows := Cryptix.CertiFRI.P3.Wire.decodeClaims wire
    | throw (IO.userError "bad fixture row")
  let [r] := rows.toList | throw (IO.userError "expected a singleton batch")
  return r.toList.map baseToFp

/-- Walk a transparent leaf and two wrapper layers. The wrapper envelope is
reused with two different synthetic call lists to isolate the traversal and
slot checks. No execution or key provenance is inferred from these calls. -/
def check (vmKey aggrKey : ByteArray) (vi ai : Nat) (claim : Ix.Claim)
    (vmWire rootWire vmEnv rootEnv : ByteArray) : IO Unit := do
  let .isTrue hv := Nat.decLt vi _root_.MultiStark.modulus
    | throw (IO.userError "VM index outside the field")
  let .isTrue ha := Nat.decLt ai _root_.MultiStark.modulus
    | throw (IO.userError "aggregation index outside the field")
  let keys : WrapKeys := ⟨vmKey, ⟨vi, hv⟩, aggrKey, ⟨ai, ha⟩⟩
  let stmt := Ix.Claim.ser claim
  let v := ReceiptTree.leaf claim vmEnv
  let vs ← payload vmWire
  let rs ← payload rootWire
  let w0 := receipt keys stmt rootEnv 0 vs
  let w1 := receipt keys stmt rootEnv 1 rs
  let first := ReceiptTree.wrap w0 v
  let second := ReceiptTree.wrap w1 first
  unless second.checkReceipts keys ByteArray.empty false do
    throw (IO.userError "valid nested wrapper receipt check failed")
  unless (second.atPath [0,0]).map (·.output.envelope) == some vmEnv &&
      (second.atPath [0,1]).isNone && (second.atPath [0,0,0]).isNone do
    throw (IO.userError "bad path lookup")
  for bad in [ReceiptTree.wrap (receipt keys stmt rootEnv 0 (vs.take 10)) v,
      ReceiptTree.wrap (receipt keys stmt rootEnv 0 (vs.set 17 (vs.getD 17 0 + 1))) v,
      ReceiptTree.wrap w0 (.leaf claim rootEnv),
      ReceiptTree.wrap {w0 with calls := w0.calls.reverse.drop 1} v,
      ReceiptTree.wrap w0 first, ReceiptTree.wrap w1 v] do
    if bad.checkReceipts keys ByteArray.empty false then
      throw (IO.userError "bad receipt accepted")
  if second.checkReceipts keys keys.selfKey true then
    throw (IO.userError "transparent root reused as hiding")
  IO.println "Nested wrapper receipt check passed. Seven changed witnesses rejected."

end Tests.Ix.V7Receipt
