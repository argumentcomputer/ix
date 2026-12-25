import Ix.Cert.Aggr.Recursion
import CryptixProofs.CertiFRI.P3.ByteLink

set_option autoImplicit false

/-! # CertiFRI's byte-level verifiers as recursive-system verifiers (`Ix.Cert.Aggr.RecursionBytes`)

CertiFRI states the soundness and knowledge-soundness theorems of its byte-level verifiers
(keyed BLAKE3 with domain separation, the verifiers `Ix.Cert.MultiStark.verifyBatchBytes` runs on
pinned keys) for a computation `verifyM` of the verifier (`ComputesByteVerifier`) in the
experiment `byteExperiment`, with the acceptance event "the verifier accepts against an oracle
agreeing with the final log". These are the verifier, the experiment and the acceptance event of
`Ix.Cert.Aggr.Recursion` (`experiment_ofComputes`, `accepts_ofComputes`), so a CertiFRI
knowledge-soundness bound of that shape is a `KnowledgeSound` statement as it stands.
-/

namespace Ix.Cert.Aggr.Recursion

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle
  Cryptix.CertiFRI.P3.ByteLink

/-- The verifier computed by `verifyM` (`ComputesByteVerifier V N verifyM`), as a `RomVerifier`. -/
def RomVerifier.ofComputes {Att : Type} {V : (DomainSep.KeyedInput → Digest) → Att → Bool}
    {N : ℕ} {verifyM : Att → OracleComp ByteAns Bool} (h : ComputesByteVerifier V N verifyM) :
    RomVerifier ByteAns Att where
  verdict := V
  verifyM := verifyM
  queries := N
  run_eq := h.run_eq
  queryBound := h.queryBound

/-- The experiment of `ofComputes` is CertiFRI's `byteExperiment`. -/
theorem experiment_ofComputes {Att : Type} {V : (DomainSep.KeyedInput → Digest) → Att → Bool}
    {N : ℕ} {verifyM : Att → OracleComp ByteAns Bool} (h : ComputesByteVerifier V N verifyM)
    {A : Type} (adv : OracleComp ByteAns A) (out : A → Att) :
    experiment (RomVerifier.ofComputes h) adv out = byteExperiment verifyM adv out :=
  rfl

/-- Acceptance by `ofComputes` is CertiFRI's acceptance event: the verdict against an oracle that
agrees with the log. -/
theorem accepts_ofComputes {Att : Type} {V : (DomainSep.KeyedInput → Digest) → Att → Bool}
    {N : ℕ} {verifyM : Att → OracleComp ByteAns Bool} (h : ComputesByteVerifier V N verifyM)
    (l : Log ByteAns) (a : Att) :
    Accepts (RomVerifier.ofComputes h) l a ↔
      ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        V G a = true :=
  Iff.rfl

/-- The query bound of `ofComputes` is the bound of `ComputesByteVerifier`. -/
theorem queries_ofComputes {Att : Type} {V : (DomainSep.KeyedInput → Digest) → Att → Bool}
    {N : ℕ} {verifyM : Att → OracleComp ByteAns Bool} (h : ComputesByteVerifier V N verifyM) :
    (RomVerifier.ofComputes h).queries = N :=
  rfl

end Ix.Cert.Aggr.Recursion
