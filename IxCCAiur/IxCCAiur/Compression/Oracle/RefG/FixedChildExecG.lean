import IxCCAiur.Compression.Oracle.CallsLog
import IxCCAiur.Compression.Oracle.Wb.MirrorStrictG
import IxCCAiur.Compression.Oracle.ObsFnGBridge
import Ix.Cert.Aggr.RecursionPcdDepth

/-! The execution and log relation shared by the fixed controller and
the downstream aggregation theorems. The relation is independent of the
historical content-fidelity proof graph. -/

set_option autoImplicit false
namespace Oracle.RelativizedAggrCore
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure CompressWrapPureG
open WireBridge (ofBytes)
open CallsLogBase Oracle.CallsLog Oracle.ObsFnGBridge
open Cryptix.CertiFRI.Oracle (Log)
open Cryptix.CertiFRI.P3 (Digest)
open Cryptix.CertiFRI.P3.ByteOracle (ByteAns)
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed (keyWith)
open Cryptix.CertiFRI.P3.Wire (Key encodeKey)
open Ix.Cert.MultiStark.KeyBounds (claimLenOk)
open Ix.Cert.Aggr.Recursion (ByteNode CallsLogged)
open Ix.Cert.Aggr.RecursionIx (IsVmNode)
open Ix.Cert.Aggr.RecursionPcdDepth (entryClaimOk)

/-- Canonical wire encoding of the setup-generated aggregation verifying key at `k.1`. -/
noncomputable abbrev setupVkA (kA : Key) (k : Digest × Digest) : ByteArray :=
  encodeKey (keyWith kA k.1)

/-- Canonical wire encoding of the setup-generated IxVM verifying key at `k.2`. -/
noncomputable abbrev setupVkV (kV : Key) (k : Digest × Digest) : ByteArray :=
  encodeKey (keyWith kV k.2)

/-- Word length of the single claim extracted from `cb` by `AggregatePure.aggrOnlyClaim`. -/
def childClaimLen (cb : ByteArray) : ℕ :=
  u64ListLen (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).claim

/-- A child verification step of fixed-key `aggregation-c^O` against an arbitrary oracle `G`,
paired with a `G`-consistent oracle trace `childTr` containing the child's verifier queries. -/
inductive FixedAggrChildExec (kA kV : Key) (idxA : ℕ) (k : Digest × Digest)
    (G : ByteOracleFn) (c : ByteNode) (childTr : OracleTrace) : Prop where
  /-- Recursive aggregation child (`kind = 1`) verified via `aggrVerifyChildBytesG`. -/
  | aggr (kind : ℕ) (dV dA : Digest32Words) :
      c.1 = setupVkA kA k →
      c.1.size < 2 ^ 40 → c.2.2.size < 2 ^ 40 →
      aggrVerifyChildBytesG G kind dV dA
        (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1 →
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1 →
      claimLenOk kA (childClaimLen c.2.1) = true →
      entryClaimOk idxA c = true →
      TraceConsistent G childTr →
      (∀ e ∈ (aggrVerifyChildBytesGWithLog G kind dV dA
          (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList)
          (ofBytes c.2.2.data.toList)).2, e ∈ childTr) →
      FixedAggrChildExec kA kV idxA k G c childTr
  /-- Fixed-key IxVM leaf verified via `FixedChild.checkKey`, `FixedChild.acceptsG`, and
  `verifyBatchWithFloorG G 1`, logging `(verifyBatchWithFloorGWithLog G 1 ...).2`. -/
  | vmFixed :
      IsVmNode kA kV c →
      c.1 = setupVkV kV k →
      WireBridge.FixedChild.checkKey c.1 = true →
      WireBridgeG.FixedChild.acceptsG G c.1 c.2.1 c.2.2 = true →
      (verifyBatchWithFloorG G 1 (WireBridge.FixedChild.sys c.1)
        (WireBridge.FixedChild.proof c.2.2)).ok = 1 →
      TraceConsistent G childTr →
      (∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (WireBridge.FixedChild.sys c.1)
          (WireBridge.FixedChild.proof c.2.2)).2, e ∈ childTr) →
      FixedAggrChildExec kA kV idxA k G c childTr
  /-- Fixed-key IxVM leaf verified via `FixedChild.checkKey` and `FixedChild.acceptsG`, logging
  `runGTrace G c.1 c.2.2`. -/
  | vmFixedRun :
      IsVmNode kA kV c →
      c.1 = setupVkV kV k →
      WireBridge.FixedChild.checkKey c.1 = true →
      WireBridgeG.FixedChild.acceptsG G c.1 c.2.1 c.2.2 = true →
      TraceConsistent G childTr →
      (∀ e ∈ runGTrace G c.1 c.2.2, e ∈ childTr) →
      FixedAggrChildExec kA kV idxA k G c childTr
  /-- Fixed-key IxVM leaf verified via `FixedChild.RunG`, explicit `FlatIxvmTables`, and
  `verifyBatchWithFloorG G 1`. -/
  | vmFixedTable (tbl : FlatIxvmTables) :
      IsVmNode kA kV c →
      c.1 = setupVkV kV k →
      WireBridgeG.FixedChild.RunG G c.1 c.2.1 c.2.2 →
      (verifyBatchWithFloorG G 1 (WireBridge.FixedChild.sys c.1)
        (WireBridge.FixedChild.proof c.2.2)).ok = 1 →
      WireBridge.FixedChild.keyChecks tbl c.1 (keyWith kV k.2) = true →
      WireBridge.FixedChild.TableChecks tbl c.2.2 →
      TraceConsistent G childTr →
      (∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (WireBridge.FixedChild.sys c.1)
          (WireBridge.FixedChild.proof c.2.2)).2, e ∈ childTr) →
      FixedAggrChildExec kA kV idxA k G c childTr

/-- Fixed-key `aggregation-c^O` per-parent child-execution relation. -/
def oracleGatedFixedGood (kA kV : Key) (idxA : ℕ)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (k : Digest × Digest) (l : Log ByteAns) (n : ByteNode) : Prop :=
  ∀ c ∈ children k l n, ∃ (G : ByteOracleFn) (childTr : OracleTrace),
    FixedAggrChildExec kA kV idxA k G c childTr ∧
    CallsLogged (oracleTraceToLog childTr) (calls k l n c)

end Oracle.RelativizedAggrCore
