import Cryptix.CertiFRI.P3.V7Params
import Ix.Cert.V7.Params
import MultiStark.Modules.V7.PureVerifierV7

/-! # Agreement of the v7 FRI checks

Compare the predicate used by the direct verifier with both parameter
registries for every candidate. In particular, the one-shard exception at
136 queries does not cover the gap before the inner floor at 142. -/

set_option autoImplicit false

namespace Ix.Cert.V7.ProfileAgreement

open Cryptix.CertiFRI (FriParams)
open Cryptix.CertiFRI.P3.V7 (Cdhz25Params)
open _root_.MultiStark.V7.PureVerifierV7 (meetsCdhz25FloorFri V7_MAX_BATCH_SHARDS)

def toCryptix (p : V7Params) : Cdhz25Params :=
  ⟨p.logBlowup, p.numQueries, p.commitPowBits, p.queryPowBits,
    p.maxLogArity, p.logFinalPolyLen, p.capHeight⟩

def toFri (p : V7Params) : FriParams :=
  ⟨p.logBlowup, p.logFinalPolyLen, p.maxLogArity, p.numQueries,
    p.commitPowBits, p.queryPowBits⟩

theorem floor (p : V7Params) :
    meetsCdhz25FloorFri p.capHeight (toFri p) = meetsCdhz25Floor p ∧
    meetsCdhz25Floor p = Cryptix.CertiFRI.P3.V7.meetsCdhz25Floor (toCryptix p) := by
  refine ⟨rfl, ?_⟩
  simp only [meetsCdhz25Floor, Cryptix.CertiFRI.P3.V7.meetsCdhz25Floor, toCryptix]
  cases p.logFinalPolyLen == 8 <;> simp

theorem presets :
    toCryptix innerLb3Params = Cryptix.CertiFRI.P3.V7.innerLb3Params ∧
    toCryptix innerLb4Params = Cryptix.CertiFRI.P3.V7.innerLb4Params ∧
    toCryptix ep1Lb4Params = Cryptix.CertiFRI.P3.V7.ep1Lb4Params ∧
    maxBatchShardsFp5 = Cryptix.CertiFRI.P3.V7.maxBatchShardsFp5 ∧
    maxBatchShardsFp5 = V7_MAX_BATCH_SHARDS ∧
    zkFixedOuterShape = Cryptix.CertiFRI.P3.V7.zkFixedOuterShape ∧
    zkLeafSaltBytes = Cryptix.CertiFRI.P3.V7.zkLeafSaltBytes :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- info: 'Ix.Cert.V7.ProfileAgreement.floor' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms floor
/-- info: 'Ix.Cert.V7.ProfileAgreement.presets' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms presets

end Ix.Cert.V7.ProfileAgreement
