import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMRecursiveChoice

/-!
# Quantitative Single-Outer QROM Bounds & Isolation of Missing Extraction Links (IX-8)

Composes the measured-output decoding bounds (`Machine.minimum_cover`,
`ChildKnowledge.of_minimum_cover`, `UniformChain.step_of_minimum_cover`) with the
typed shared-QRO single-outer soundness theorems (`single_outer_ixvm_qrom`,
`single_outer_ixvm_qrom_eight`, `ep1OuterRec_fixedKeygenFieldBase_stdQro64_shared`,
`ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared`, and
`innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared`), and formally isolates the
exact cryptographic assumptions that remain open for deployed recursion.

## 1. Quantitative Bounds Proved in the Typed Ideal-Sponge Shared-QRO Model

All bounds below hold over ONE shared finite ideal-sponge + Merkle quantum random
oracle `H : SharedSpongeQuery steps chunks rows → PinnedSpongeAns fields slots width`
with joint pre-adversary honest classical keygen (`permOracleV pinnedOpY`), ZERO
`balanceKeyOk`, ZERO `statementOk`, and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`:

| Configuration | Verifiers | Union Verifier Loss | Query Ceiling `n` | Sub-One Extraction Budget |
|---|---:|---|---:|---|
| 1-hop `compiled-trace-v1` (concrete `BatchLogDegLE 23`) | 2 | `(7/8) * (n^2 / 2^127)` | `n^2 ≤ 2^127` (`~63.5b`) | `δ + (1 - 1/m) * ε < 1/8` |
| 1-hop `compiled-trace-v1` (full-cap, no `BatchLogDegLE`) | 2 | `(7/8) * (n^2 / 2^122)` | `n ≤ 2^61` (`~61.0b`) | `δ + (1 - 1/m) * ε < 1/8` |
| 1-hop `lean-tiling2-v1` (concrete `BatchLogDegLE 23`) | 2 | `(7/8) * (n^2 / 2^127)` | `n^2 ≤ 2^127` (`~63.5b`) | `δ + (1 - 1/m) * ε < 1/8` |
| 8-hop `lean-tiling2-v1` (concrete `BatchLogDegLE 23`) | 9 | `(63/64) * (n^2 / 2^125)` | `n^2 ≤ 2^125` (`~62.5b`) | `κ < 1/512` (`8 * κ < 1/64`) |
| 8-hop `lean-tiling2-v1` (full-cap, no `BatchLogDegLE`) | 9 | `(63/64) * (n^2 / 2^120)` | `n ≤ 2^60` (`~60.0b`) | `κ < 1/512` (`8 * κ < 1/64`) |

Here `m = menuSize parent child ≥ 1` is the minimal number of public deterministic
guesses covering all feasible-oracle conflicts (`Conflict parent child`),
`ambiguityFactor parent child = 1 - 1 / m`, `δ` bounds `NoChild parent child`, and
`ε` bounds `Ambiguous parent child` (or `Conflict parent child`).

## 2. Formal Isolation of the Exact Missing QROM Links

1. **`m = 1` vs `m ≥ 2` exact dichotomy (Section 3):**
   - When `m = 1` (`∀ d p, FeasibleChoice parent child d p`), `ambiguityFactor = 0`,
     `A.prob (Conflict) = 0`, an optimal measured-output decoder achieves exact
     equality `A.prob (DecodeMiss read) = A.prob (NoChild)`, and `ChildKnowledge`
     at `q' = q` is equivalent to `∀ A, A.prob (NoChild) ≤ δ`.
   - When `m ≥ 2`, `ambiguityFactor = 1 - 1 / m ≥ 1 / 2`. Whenever every decoder
     recovers at most a `1 / m` fraction of `Conflict`, EVERY measured-output
     decoder pays at least `A.prob (NoChild) + (1 - 1 / m) * A.prob (Conflict)`.
2. **Non-vacuity & refutability of `ChildKnowledge` (Section 4):**
   - **Classical BLAKE3 mirror does NOT discharge `ChildKnowledge`:** given ANY
     `(vk₀, rows₀)` satisfying `RecursionEntryMirrorLenient (keyDigest vk₀) (rowsDigest rows₀)`,
     `classical_blake3_mirror_not_sufficient_for_childKnowledge` constructs a concrete
     model in `CompiledIxVMRecursiveQrom` where `NeedsChild` holds everywhere,
     `A₀.prob (NoChild) = 1`, and `¬ ChildKnowledge parent child 0 q' δ` for ALL
     `q' : ℕ` and ALL `δ < 1`. This isolates the exact decoupling between classical
     hardcoded-BLAKE3 acceptance (`verifyMultiStarkProofPureF`) and QRO-relative
     acceptance (`child.accepted H`).
   - **Tight `(1 - 1 / m)` barrier and `q' = 0` vs `q' = 1` separation:** for every
     `m ≥ 2` with `m ∣ 2 ^ 32` (in particular `m = 2`), `conflict_m_bucket_tight_barrier`
     constructs an explicit model where `NoChild = 0`, `Conflict = 1`, `menuSize = m`,
     EVERY zero-query measured-output decoder has error `≥ 1 - 1 / m` (matching
     `Machine.minimum_cover` with equality), YET 1-query `ChildKnowledge parent child 0 1 0`
     holds with zero error.

## 3. Honest Cryptographic Boundary: Typed Ideal-Sponge QRO vs Deployed Byte-Level BLAKE3

**Proved quantitatively here (typed ideal-sponge QRO):**
- Exact single-outer composition of 1-hop (`compiled-trace-v1` and `lean-tiling2-v1`)
  and 8-hop (`lean-tiling2-v1`) STARK verifiers at both full-cap (`61.0b` / `60.0b`)
  and concrete `BatchLogDegLE 23` (`63.5b` / `62.5b`) query ceilings, parameterized
  by `ChildKnowledge` (and its sharp zero-extra-query `Machine.minimum_cover`
  decomposition `δ + (1 - 1 / m) * ε`).

**Still open for the deployed byte-level BLAKE3 superposition reduction:**
1. **Byte-level BLAKE3 superposition QROM reduction:** the soundness engines operate
   in the typed finite ideal-sponge + Merkle QRO (`SharedSpongeQuery → PinnedSpongeAns`)
   rather than a byte-level multi-block BLAKE3 compression oracle with quantum
   superposition queries (requires a QROM indifferentiability / domain-separation
   reduction for multi-block BLAKE3).
2. **Constructive quantum child extractor (`ChildKnowledge`):** discharging
   `ChildKnowledge` on actual compiled STARK circuits without an external assumption
   requires either (a) proving `NoChild` and `Conflict` / `menuSize` bounds for the
   measured parent proof, or (b) constructing a compressed-oracle / quantum-rewinding
   extractor at `q' > q` whose query blowup across 8 hops stays within the `2^62.5`
   (or `2^60`) total query ceiling.
3. **In-circuit hash vs shared QRO alignment:** the outer circuit verifies concrete
   in-circuit BLAKE3 (`RecursionEntryMirrorLenient`), whereas the QRO child verifier
   evaluates `child.accepted H` against the random oracle `H`; bridging this
   hash-substitution gap in the QROM is explicitly accounted for in `ChildKnowledge`'s
   error `δ` and is not discharged by classical logged-BLAKE3 or explicit-chain
   theorems.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Refine.EndToEnd.CompiledIxVMRecursiveQrom

open Aiur Aiur.Generic
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Pruned Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark (System BatchBounds BatchPreamble)
open Ix.Cert.MultiStark Ix.Cert.MultiStarkRefinement
open Ix.Cert.ProgramBridge Ix.Cert.IxVMBridge Ix.Cert.Security
open IxCCAiur.IxVM.CompiledChain
open Refine.EndToEnd.CompiledIxVMQrom Refine.EndToEnd.CompiledIxVMOuterQrom
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.Outer

noncomputable section

variable {G : Domain} {Q q q' n m : ℕ} {δ ε κ : ℝ}

private theorem prob_mono_bounds {S : Type} [Fintype S] {P R : S → Prop}
    {dp : DecidablePred P} {dr : DecidablePred R} {ψ : QState S}
    (h : ∀ a, P a → R a) : measProb P ψ ≤ measProb R ψ := measProb_mono h ψ

private theorem lookupRows_lt_of_aiurProfile_rec {key : Wire.Key}
    {sys : System Goldilocks Digest} {d : Digest}
    (hbs : Pinned.pinnedBuild key = some sys)
    {pa : Attempt}
    (hcov : BatchCoveredPinned (sys.withFixedCommit d) (Pinned.aiurProfile key).bounds.toBounds pa) :
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63 := by
  have hlk := hcov.rows.lookupRows
  change Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble ≤ (Pinned.aiurProfile key).bounds.lookupRows at hlk
  rw [Pinned.aiurProfile_bounds hbs] at hlk
  have hlt := lookupRowsBudget_lt sys (Pinned.aiurSizeBounds key)
  exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) hlt

/-! ## Section 1: Concrete (`BatchLogDegLE 23`) Single-Outer Quantitative Bounds

Covers shipped 1-hop `compiled-trace-v1` (`~63.5b`), 1-hop `lean-tiling2-v1` (`~63.5b`),
and 8-hop `lean-tiling2-v1` (`~62.5b`), composing `Machine.minimum_cover` /
`UniformChain.step_of_minimum_cover` with `single_outer_ixvm_qrom` and
`single_outer_ixvm_qrom_eight`. -/

section ConcreteBounds

/-- Public claim rows of a shipped 1-hop `compiled-trace-v1` outer verifier binding
the child verification key digest and child claim rows digest. -/
def compiledTraceRows (child : Statement G) (ds : G.D) : Rows :=
  [(1 : Fp) :: (recursionEntryIndex : Fp) ::
    (List.ofFn (keyDigest (child.vk ds)) ++ List.ofFn (rowsDigest (child.rows ds)))]

/-- Shipped 1-hop `compiled-trace-v1` outer circuit data (`OuterLink` + concrete
`Ep1V6OuterRecShape`, `BatchLogDegLE 23`). -/
structure CompiledTraceHop (c : Circuit G) where
  key : Wire.Key
  pinned : Pinned.pinnedBuild key = some c.sys
  shape : Ep1V6OuterRecShape c.sys c.B
  slots : 59 ≤ G.slots
  link : OuterLink recursionSource recursionEntry key c.sys c.T recursionEntryIndex
    (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))
  retained : retainedOkB retainedNamesRec link.cert = true
  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true

/-- Concrete `64.0b` (`BatchLogDegLE 23`) single-verifier failure bound for a shipped
`compiled-trace-v1` (`Ep1V6OuterRecShape`) outer circuit. -/
theorem Circuit.outerRec_bound (c : Circuit G) (A : Machine G Q)
    (shape : Ep1V6OuterRecShape c.sys c.B) (slots : 59 ≤ G.slots) (fit : c.Fits Q) :
    A.prob (c.fail true) ≤ c.loss Q := by
  classical
  let := A.finite
  refine le_trans ?_ (ep1OuterRec_fixedKeygenFieldBase_stdQro64_shared G.seed c.sys c.T c.B
    shape c.trace c.step c.chunk c.row G.keygen G.init c.proj c.aux c.cost c.root
    G.hfields slots G.hwidth A.unitary A.unit fit c.queries A.output)
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
    prob_mono_bounds (fun _ h => h)) (by positivity)

/-- Concrete `64.0b` (`BatchLogDegLE 23`) leaf soundness for `IxVm2p23_4096ShShape`. -/
theorem leaf_sound_concrete (V : Type*) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {key : Wire.Key}
    {idx rowCap budget : ℕ} {args : Digest16 → List (SourceValue Fp)}
    (c : Circuit G) (L : ProgramLink source entry key c.sys c.T idx args (fun d => List.ofFn d))
    (prog : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert)
    (unit : L.result = .tuple []) (fixed : c.sys.FixedOk)
    (plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true)
    (shape : IxVm2p23_4096ShShape c.sys c.B)
    (slots : c.sys.fri.numQueries + 1 ≤ G.slots)
    (commit : c.sys.fri.commitPowBits ≤ G.width)
    (fit : c.Fits budget) (d : Digest16) :
    Sound (leaf c key idx rowCap d) (IxVMCompiledConclusion V d) budget (c.loss budget) := by
  classical
  intro B
  let := B.finite
  have query : c.sys.fri.queryPowBits ≤ G.width := by
    rw [shape.hqueryPow]
    exact le_trans (by decide) G.hwidth
  have bound : B.prob (c.fail false) ≤ c.loss budget := by
    refine le_trans ?_ (ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared
      G.seed c.sys c.T c.B shape c.trace c.step c.chunk c.row G.keygen G.init c.proj
      c.aux c.cost c.root G.hfields slots commit query G.hwidth B.unitary B.unit fit
      c.queries B.output)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
      prob_mono_bounds (fun _ h => h)) (by positivity)
  refine le_trans ?_ bound
  unfold Machine.prob
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => ?_) (by positivity)
  refine prob_mono_bounds ?_
  rintro a ⟨⟨⟨acc, deg⟩, eq⟩, bad⟩
  refine ⟨acc.1, acc.2.1, deg.1, fun hf => bad
    (compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap V L prog unit fixed plain
      c.trace acc ?_ eq hf)⟩
  have hlk := acc.2.1.rows.lookupRows
  change Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) c.sys
    (B.output (G.keygen.run H) a).batch.preamble ≤ c.B.lookupRows at hlk
  have hitem := shape.hrowItem
  dsimp only [rowItemBound, BatchBounds.toBounds] at hitem
  omega

/-- Exact sub-one threshold for 1-hop concrete (`BatchLogDegLE 23`) single-outer QROM
soundness: at total query ceiling `n ≤ 2^63.5` (`n^2 ≤ 2^127`), the two 64-bit verifier
terms sum to at most `7/8`, leaving `1/8` for `δ + (1 - 1/m) * ε`. -/
theorem one_hop_concrete_sub_one
    (queries : n ^ 2 ≤ 2 ^ 127) (hm : 0 < m)
    (err : δ + (1 - 1 / (m : ℝ)) * ε < 1 / 8) :
    (7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 127) + (δ + (1 - 1 / (m : ℝ)) * ε) < 1 := by
  have _ := hm
  have hq : (n : ℝ) ^ 2 / 2 ^ 127 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast queries
  linarith

/-- **Shipped 1-hop `compiled-trace-v1` single-outer QROM bound (concrete `BatchLogDegLE 23`,
`~63.5b` query ceiling):** composes `Ep1V6OuterRecShape` + `IxVm2p23_4096ShShape` with
`Machine.minimum_cover` (`δ + ambiguityFactor * ε`) at zero extra extractor queries. -/
theorem single_outer_compiledTrace_qrom_concrete (V : Type*) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {keyL : Wire.Key}
    {idx rowCap : ℕ} {args : Digest16 → List (SourceValue Fp)}
    (cL : Circuit G) (L : ProgramLink source entry keyL cL.sys cL.T idx args (fun d => List.ofFn d))
    (prog : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert)
    (unit : L.result = .tuple []) (fixed : cL.sys.FixedOk)
    (plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk cL.sys = true)
    (shapeL : IxVm2p23_4096ShShape cL.sys cL.B)
    (slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots)
    (commitL : cL.sys.fri.commitPowBits ≤ G.width)
    (cO : Circuit G) (hop : CompiledTraceHop cO)
    (cap : n ≤ 2 ^ 64) (costL : cL.total Q ≤ n) (costO : cO.total Q ≤ n)
    (d : Digest16)
    (blocked : ∀ A : Machine G Q,
      A.prob (NoChild (wrap cO hop.key (compiledTraceRows (leaf cL keyL idx rowCap d)))
        (leaf cL keyL idx rowCap d)) ≤ δ)
    (ambiguous : ∀ A : Machine G Q,
      A.prob (Ambiguous (wrap cO hop.key (compiledTraceRows (leaf cL keyL idx rowCap d)))
        (leaf cL keyL idx rowCap d)) ≤ ε)
    (A : Machine G Q) :
    let child := leaf cL keyL idx rowCap d
    let parent := wrap cO hop.key (compiledTraceRows child)
    A.prob (fun H p => parent.accepted H p ∧ ¬ IxVMCompiledConclusion V d) ≤
      (7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 127) +
        (δ + ambiguityFactor parent child * ε) := by
  intro child parent
  have know : ChildKnowledge parent child Q Q (δ + ambiguityFactor parent child * ε) :=
    ChildKnowledge.of_minimum_cover blocked ambiguous
  have hleaf : Sound child (IxVMCompiledConclusion V d) Q (cL.loss Q) :=
    leaf_sound_concrete V cL L prog unit fixed plain shapeL slotsL commitL (costL.trans cap) d
  have hstep : A.prob (fun H p => parent.accepted H p ∧ ¬ IxVMCompiledConclusion V d) ≤
      cO.loss Q + ((δ + ambiguityFactor parent child * ε) + cL.loss Q) := by
    refine le_trans ?_ (add_le_add (cO.outerRec_bound A hop.shape hop.slots (costO.trans cap))
      (know.transfer hleaf A))
    apply Machine.split
    rintro H p ⟨⟨⟨acc, deg⟩, eq⟩, bad⟩
    by_cases hf : cO.field p
    · have mirror := outerMirrorLenientHolds_of_qrom_ep1_fieldBase hop.link hop.retained
        (Cryptix.CertiFRI.Stark.System.admissible_sound hop.shape.hadm).1 hop.plain cO.trace acc hf
      exact .inr ⟨⟨⟨acc, deg⟩, eq⟩,
        mirror (keyDigest (child.vk (G.keygen.run H))) (rowsDigest (child.rows (G.keygen.run H))) eq,
        bad⟩
    · exact .inl ⟨acc.1, acc.2.1, deg.1, hf⟩
  refine hstep.trans ?_
  have hO := cO.loss_le costO
  have hL := cL.loss_le costL
  have hcomb : (7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 128) +
      ((δ + ambiguityFactor parent child * ε) + (7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 128)) =
      (7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 127) + (δ + ambiguityFactor parent child * ε) := by ring
  linarith

/-- Strict `< 1` corollary for shipped 1-hop `compiled-trace-v1` (concrete `BatchLogDegLE 23`)
when `n^2 ≤ 2^127` (`~63.5b`) and `δ + ambiguityFactor * ε < 1/8`. -/
theorem single_outer_compiledTrace_qrom_concrete_sub_one (V : Type*) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {keyL : Wire.Key}
    {idx rowCap : ℕ} {args : Digest16 → List (SourceValue Fp)}
    (cL : Circuit G) (L : ProgramLink source entry keyL cL.sys cL.T idx args (fun d => List.ofFn d))
    (prog : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert)
    (unit : L.result = .tuple []) (fixed : cL.sys.FixedOk)
    (plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk cL.sys = true)
    (shapeL : IxVm2p23_4096ShShape cL.sys cL.B)
    (slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots)
    (commitL : cL.sys.fri.commitPowBits ≤ G.width)
    (cO : Circuit G) (hop : CompiledTraceHop cO)
    (queries : n ^ 2 ≤ 2 ^ 127) (costL : cL.total Q ≤ n) (costO : cO.total Q ≤ n)
    (d : Digest16)
    (blocked : ∀ A : Machine G Q,
      A.prob (NoChild (wrap cO hop.key (compiledTraceRows (leaf cL keyL idx rowCap d)))
        (leaf cL keyL idx rowCap d)) ≤ δ)
    (ambiguous : ∀ A : Machine G Q,
      A.prob (Ambiguous (wrap cO hop.key (compiledTraceRows (leaf cL keyL idx rowCap d)))
        (leaf cL keyL idx rowCap d)) ≤ ε)
    (err : δ + ambiguityFactor
      (wrap cO hop.key (compiledTraceRows (leaf cL keyL idx rowCap d)))
      (leaf cL keyL idx rowCap d) * ε < 1 / 8)
    (A : Machine G Q) :
    let child := leaf cL keyL idx rowCap d
    let parent := wrap cO hop.key (compiledTraceRows child)
    A.prob (fun H p => parent.accepted H p ∧ ¬ IxVMCompiledConclusion V d) < 1 := by
  intro child parent
  have cap : n ≤ 2 ^ 64 := by
    by_contra hlt
    push Not at hlt
    have hsq : (2 ^ 64) ^ 2 < n ^ 2 := by nlinarith
    have : 2 ^ 127 < (2 ^ 64) ^ 2 := by norm_num
    omega
  refine lt_of_le_of_lt (single_outer_compiledTrace_qrom_concrete V cL L prog unit fixed plain
    shapeL slotsL commitL cO hop cap costL costO d blocked ambiguous A) ?_
  exact one_hop_concrete_sub_one queries (menuSize_spec parent child).1 err

/-- **1-hop `lean-tiling2-v1` single-outer QROM bound (concrete `BatchLogDegLE 23`,
`~63.5b` query ceiling):** directly composes `single_outer_ixvm_qrom` with
`UniformChain.step_of_minimum_cover` at `k = 1`. -/
theorem single_outer_tiling2_one_hop_qrom_concrete (V : Type*) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {keyL : Wire.Key}
    {idx rowCap : ℕ} {args : Digest16 → List (SourceValue Fp)}
    (cL : Circuit G) (L : ProgramLink source entry keyL cL.sys cL.T idx args (fun d => List.ofFn d))
    (prog : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert)
    (unit : L.result = .tuple []) (fixed : cL.sys.FixedOk)
    (plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk cL.sys = true)
    (shapeL : IxVm2p23_4096ShShape cL.sys cL.B)
    (slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots)
    (commitL : cL.sys.fri.commitPowBits ≤ G.width)
    (cO : Circuit G) (hop : Hop cO) (rows : G.D → Rows)
    (d : Digest16)
    (edge : ∀ ds, Edge hop.link.base ((leaf cL keyL idx rowCap d).vk ds)
      ((leaf cL keyL idx rowCap d).rows ds) (rows ds))
    (cap : n ≤ 2 ^ 64) (costL : cL.total Q ≤ n) (costO : cO.total Q ≤ n)
    (blocked : ∀ A : Machine G Q,
      A.prob (NoChild (wrap cO hop.key rows) (leaf cL keyL idx rowCap d)) ≤ δ)
    (ambiguous : ∀ A : Machine G Q,
      A.prob (Ambiguous (wrap cO hop.key rows) (leaf cL keyL idx rowCap d)) ≤ ε)
    (A : Machine G Q) :
    let child := leaf cL keyL idx rowCap d
    let parent := wrap cO hop.key rows
    A.prob (fun H p => parent.accepted H p ∧ ¬ IxVMCompiledConclusion V d) ≤
      (7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 127) +
        (δ + ambiguityFactor parent child * ε) := by
  intro child parent
  have uch : UniformChain n (δ + ambiguityFactor parent child * ε) child Q parent Q 1 :=
    UniformChain.step_of_minimum_cover .nil hop rows edge costO blocked ambiguous le_rfl
  obtain ⟨errCh, ch, herrCh⟩ := uch.bound cap
  refine (single_outer_ixvm_qrom V cL L prog unit fixed plain shapeL slotsL commitL
    (costL.trans cap) d ch A).trans ?_
  have hL := cL.loss_le costL
  refine le_trans (add_le_add herrCh hL) ?_
  push_cast
  exact le_of_eq (by ring)

/-- Exact sub-one threshold for 8-hop concrete (`BatchLogDegLE 23`) single-outer QROM
soundness with `Machine.minimum_cover`: at `n ≤ 2^62.5` (`n^2 ≤ 2^125`), nine 64-bit
verifier terms sum to `9 * (7/8) * (n^2 / 2^128) = (63/64) * (n^2 / 2^125) ≤ 63/64`,
leaving `1/64` for the 8 hops (`< 1/512` per hop). -/
theorem eight_hop_concrete_cover_sub_one
    (queries : n ^ 2 ≤ 2 ^ 125) (hm : 0 < m)
    (err : δ + (1 - 1 / (m : ℝ)) * ε < 1 / 512) :
    (63 / 64 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 125) + 8 * (δ + (1 - 1 / (m : ℝ)) * ε) < 1 := by
  have _ := hm
  exact eight_hop_sub_one queries err

/-- **8-hop `lean-tiling2-v1` concrete (`BatchLogDegLE 23`, `~62.5b`) single-outer QROM
soundness with explicit `Machine.minimum_cover` step loss and strict `< 1` guarantee:**
composes `single_outer_ixvm_qrom_eight` directly with `eight_hop_sub_one`. -/
theorem single_outer_ixvm_qrom_eight_concrete_sub_one (V : Type*) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {key : Wire.Key}
    {idx rowCap budget : ℕ} {args : Digest16 → List (SourceValue Fp)}
    (c : Circuit G) (L : ProgramLink source entry key c.sys c.T idx args (fun d => List.ofFn d))
    (prog : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert)
    (unit : L.result = .tuple []) (fixed : c.sys.FixedOk)
    (plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true)
    (shape : IxVm2p23_4096ShShape c.sys c.B)
    (slots : c.sys.fri.numQueries + 1 ≤ G.slots)
    (commit : c.sys.fri.commitPowBits ≤ G.width)
    (queries : n ^ 2 ≤ 2 ^ 125) (cost : c.total budget ≤ n)
    (err : κ < 1 / 512) (d : Digest16) {last : Statement G}
    (chain : UniformChain n κ (leaf c key idx rowCap d) budget last Q 8)
    (A : Machine G Q) :
    A.prob (fun H p => last.accepted H p ∧ ¬ IxVMCompiledConclusion V d) < 1 := by
  have cap : n ≤ 2 ^ 64 := by
    by_contra hlt
    push Not at hlt
    have hsq : (2 ^ 64) ^ 2 < n ^ 2 := by nlinarith
    have : 2 ^ 125 < (2 ^ 64) ^ 2 := by norm_num
    omega
  exact lt_of_le_of_lt
    (single_outer_ixvm_qrom_eight V c L prog unit fixed plain shape slots commit cap cost d chain A)
    (eight_hop_sub_one queries err)

/-- Recomputed heterogeneous `k`-hop concrete (`BatchLogDegLE 23`) chain tracking
per-hop `Machine.minimum_cover` errors `δ_i + ambiguityFactor_i * ε_i` explicitly
without collapsing them to a uniform per-hop worst case `κ`. -/
inductive CoverChain (n : ℕ) (start : Statement G) :
    Statement G → ℕ → ℕ → ℝ → Prop
  | nil {q : ℕ} : CoverChain n start start q 0 0
  | step {child : Statement G} {c : Circuit G} {q k : ℕ} {tot δ ε : ℝ}
      (prev : CoverChain n start child q k tot)
      (hop : Hop c) (rows : G.D → Rows)
      (edge : ∀ ds, Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds))
      (cost : c.total q ≤ n)
      (blocked : ∀ A : Machine G q, A.prob (NoChild (wrap c hop.key rows) child) ≤ δ)
      (ambiguous : ∀ A : Machine G q, A.prob (Ambiguous (wrap c hop.key rows) child) ≤ ε) :
      CoverChain n start (wrap c hop.key rows) q (k + 1)
        (tot + (δ + ambiguityFactor (wrap c hop.key rows) child * ε))

theorem CoverChain.to_chain {start last : Statement G} {q k : ℕ} {tot : ℝ}
    (chain : CoverChain n start last q k tot) (cap : n ≤ 2 ^ 64) :
    ∃ err, Chain start q last q k err ∧
      err ≤ (k : ℝ) * ((7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 128)) + tot := by
  induction chain with
  | nil => exact ⟨0, .nil, by simp⟩
  | @step child c q k tot δ ε _ hop rows edge cost blocked ambiguous ih =>
    obtain ⟨err, ch, herr⟩ := ih
    refine ⟨_, .step ch hop rows edge (cost.trans cap)
      (ChildKnowledge.of_minimum_cover blocked ambiguous), ?_⟩
    have hl := c.loss_le cost
    push_cast
    linarith

/-- **8-hop `lean-tiling2-v1` concrete (`BatchLogDegLE 23`, `~62.5b`) single-outer QROM
soundness with exact per-hop heterogeneous `Machine.minimum_cover` sum `tot`:**
shows the exact 9-verifier union bound `(63/64) * (n^2 / 2^125) + tot`. -/
theorem single_outer_ixvm_qrom_eight_cover (V : Type*) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {key : Wire.Key}
    {idx rowCap : ℕ} {args : Digest16 → List (SourceValue Fp)}
    (c : Circuit G) (L : ProgramLink source entry key c.sys c.T idx args (fun d => List.ofFn d))
    (prog : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert)
    (unit : L.result = .tuple []) (fixed : c.sys.FixedOk)
    (plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true)
    (shape : IxVm2p23_4096ShShape c.sys c.B)
    (slots : c.sys.fri.numQueries + 1 ≤ G.slots)
    (commit : c.sys.fri.commitPowBits ≤ G.width)
    (cap : n ≤ 2 ^ 64) (cost : c.total Q ≤ n)
    (d : Digest16) {last : Statement G} {tot : ℝ}
    (chain : CoverChain n (leaf c key idx rowCap d) last Q 8 tot)
    (A : Machine G Q) :
    A.prob (fun H p => last.accepted H p ∧ ¬ IxVMCompiledConclusion V d) ≤
      (63 / 64 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 125) + tot := by
  obtain ⟨err, ch, herr⟩ := chain.to_chain cap
  refine (single_outer_ixvm_qrom V c L prog unit fixed plain shape slots commit
    (cost.trans cap) d ch A).trans ?_
  have hL := c.loss_le cost
  refine le_trans (add_le_add herr hL) ?_
  push_cast
  exact le_of_eq (by ring)

end ConcreteBounds

/-! ## Section 2: Full-Cap (No `BatchLogDegLE 23`) Single-Outer Quantitative Bounds

Lifts the single-outer recursive QROM framework to unconditional full-cap verification
(ZERO `BatchLogDegLE 23`), matching the `~61.0b` 1-hop `compiled-trace-v1` and `~60.0b`
8-hop `lean-tiling2-v1` post-quantum levels (`ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared`
and `innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared`). -/

section FullCapBounds

/-- Full-cap (`61.5b` single-verifier) query budget fit condition: `(c.total q)^2 ≤ 2^123`. -/
def Circuit.FitsFullCap (c : Circuit G) (q : ℕ) : Prop :=
  (c.total q) ^ 2 ≤ 2 ^ 123

/-- Full-cap (`61.5b` single-verifier) QROM soundness loss: `(7/8) * ((c.total q)^2 / 2^123)`. -/
def Circuit.lossFullCap (c : Circuit G) (q : ℕ) : ℝ :=
  (7 / 8 : ℝ) * (((c.total q : ℝ) ^ 2) / (2 : ℝ) ^ 123)

theorem Circuit.lossFullCap_le (c : Circuit G) {q : ℕ} (h : c.total q ≤ n) :
    c.lossFullCap q ≤ (7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 123) := by
  have hc : (c.total q : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  unfold Circuit.lossFullCap
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc _) (by positivity))
    (by positivity)

/-- Full-cap verifier failure event (NO `BatchLogDegLE 23` restriction). -/
def Circuit.failFullCap (c : Circuit G) (outer : Bool) (H : G.H) (p : Attempt) : Prop :=
  let d := c.proj (G.keygen.run H)
  batchPinnedPrunedSpongeAccepts G.seed starkModel (c.sys.withFixedCommit d) outer
    (sharedSpongeOracle G.steps G.chunks G.rows H) p = true ∧
  BatchCoveredPinned (c.sys.withFixedCommit d) c.B.toBounds p ∧
  ¬ c.field p

/-- Full-cap `IxVM` leaf statement (NO `BatchLogDegLE 23` restriction). -/
def leafFullCap (c : Circuit G) (key : Wire.Key) (entry rowCap : ℕ) (d : Digest16) : Statement G where
  vk ds := Cryptix.CertiFRI.Stark.KeyChecks.keyWith key (c.proj ds)
  accept H p := QromAcceptedBatchSharedWithCap G.steps G.chunks G.rows rowCap G.seed key
    c.sys c.B H (c.proj (G.keygen.run H)) p ∧ Pinned.pinnedBuild key = some c.sys
  rows _ := [claimFp entry d]

/-- Full-cap EP1 outer statement (NO `BatchLogDegLE 23` restriction). -/
def wrapFullCap (c : Circuit G) (key : Wire.Key) (rows : G.D → Rows) : Statement G where
  vk ds := Cryptix.CertiFRI.Stark.KeyChecks.keyWith key (c.proj ds)
  accept H p := QromAcceptedEp1OuterBatchShared G.steps G.chunks G.rows G.seed
    c.sys c.B H (c.proj (G.keygen.run H)) p ∧ Pinned.pinnedBuild key = some c.sys
  rows := rows

/-- Full-cap `61.5b` EP1 `compact400KBBalanced` outer verifier bound (NO `BatchLogDegLE 23`). -/
theorem Circuit.outer_bound_fullCap (c : Circuit G) (A : Machine G Q)
    (hfri : c.sys.fri = FriParams.compact400KBBalanced)
    (hadm : c.sys.admissible = true)
    (hpinOk : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 c.B c.sys = true)
    (hmainOk : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk c.sys = true)
    (slots : 59 ≤ G.slots) (fit : c.FitsFullCap Q) :
    A.prob (c.failFullCap true) ≤ c.lossFullCap Q := by
  classical
  let := A.finite
  have hQ : (Q + c.nv + 2 * fixedRootQueries starkModel c.sys c.T + c.aux) ^ 2 ≤ 2 ^ 123 := fit
  have hmain := ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared G.seed c.sys c.T c.B
    hadm hmainOk c.trace c.step c.chunk c.row G.keygen G.init c.proj c.aux c.cost c.root
    G.hfields G.hwidth A.unitary A.unit hQ c.queries A.output hfri hpinOk slots
  refine (le_trans ?_ hmain).trans_eq (by unfold Circuit.lossFullCap Circuit.total; push_cast; rfl)
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
    prob_mono_bounds (fun _ h => h)) (by positivity)

/-- Full-cap `61.5b` leaf soundness for any inner `v6` key passing `Pinned.keyOk`
(NO `BatchLogDegLE 23`). -/
theorem leaf_sound_fullCap (V : Type*) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {key : Wire.Key}
    {idx rowCap budget : ℕ} {args : Digest16 → List (SourceValue Fp)}
    (c : Circuit G) (L : ProgramLink source entry key c.sys c.T idx args (fun d => List.ofFn d))
    (prog : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert)
    (unit : L.result = .tuple []) (fixed : c.sys.FixedOk)
    (plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true)
    (hkey : Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some c.sys)
    (hbs : Pinned.pinnedBuild key = some c.sys)
    (hB : c.B = (Pinned.aiurProfile key).bounds)
    (slots : c.sys.fri.numQueries + 1 ≤ G.slots)
    (fit : c.FitsFullCap budget) (d : Digest16) :
    Sound (leafFullCap c key idx rowCap d) (IxVMCompiledConclusion V d) budget
      (c.lossFullCap budget) := by
  classical
  intro B
  let := B.finite
  have hstep : pinnedSpongeMaxSteps (Pinned.aiurProfile key).bounds.toBounds 32 ≤ G.steps := by
    rw [← hB]; exact c.step
  have hchunk : pinnedSpongeChunkMax c.sys (Pinned.aiurProfile key).bounds.toBounds 3 32 ≤
      G.chunks := by
    rw [← hB]; exact c.chunk
  have hNv : (Pinned.aiurProfile key).bounds.toBounds.shards *
      shardQueriesPinnedSponge c.sys (Pinned.aiurProfile key).bounds.toBounds 32 ≤ c.nv := by
    rw [← hB]; exact c.queries
  have hQ : (budget + c.nv + 2 * fixedRootQueries starkModel c.sys c.T + c.aux) ^ 2 ≤ 2 ^ 123 :=
    fit
  have bound : B.prob (c.failFullCap false) ≤ c.lossFullCap budget := by
    have hmain := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared G.seed key c.sys c.T
      hkey hsys c.trace hstep hchunk c.row G.keygen G.init c.proj c.aux c.cost c.root
      G.hfields slots G.hwidth B.unitary B.unit hQ hNv B.output
    refine (le_trans ?_ hmain).trans_eq
      (by unfold Circuit.lossFullCap Circuit.total; push_cast; rfl)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
      prob_mono_bounds ?_) (by positivity)
    rintro a ⟨hacc, hcov, hnf⟩
    unfold Circuit.field at hnf
    rw [hB] at hcov hnf
    exact ⟨hacc, hcov, hnf⟩
  refine le_trans ?_ bound
  unfold Machine.prob
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => ?_) (by positivity)
  refine prob_mono_bounds ?_
  rintro a ⟨⟨⟨acc, _⟩, eq⟩, bad⟩
  refine ⟨acc.1, acc.2.1, fun hf => bad
    (compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap V L prog unit fixed plain
      c.trace acc ?_ eq hf)⟩
  have hcov : BatchCoveredPinned (c.sys.withFixedCommit (c.proj (G.keygen.run H)))
      (Pinned.aiurProfile key).bounds.toBounds (B.output (G.keygen.run H) a) := by
    rw [← hB]; exact acc.2.1
  exact lookupRows_lt_of_aiurProfile_rec hbs hcov

/-- Shipped 1-hop `compiled-trace-v1` full-cap outer circuit data (`compact400KBBalanced`,
NO `BatchLogDegLE 23`). -/
structure FullCapCompiledTraceHop (c : Circuit G) where
  key : Wire.Key
  pinned : Pinned.pinnedBuild key = some c.sys
  fri : c.sys.fri = FriParams.compact400KBBalanced
  adm : c.sys.admissible = true
  pinOk : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 c.B c.sys = true
  mainOk : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk c.sys = true
  slots : 59 ≤ G.slots
  link : OuterLink recursionSource recursionEntry key c.sys c.T recursionEntryIndex
    (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))
  retained : retainedOkB retainedNamesRec link.cert = true
  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true

/-- Exact sub-one threshold for 1-hop full-cap single-outer QROM soundness: at
`n ≤ 2^61` (`~61.0b`), two full-cap `61.5b` verifier terms sum to at most `7/8`,
leaving `1/8` for `δ + (1 - 1/m) * ε`. -/
theorem one_hop_fullCap_sub_one
    (queries : n ≤ 2 ^ 61) (hm : 0 < m)
    (err : δ + (1 - 1 / (m : ℝ)) * ε < 1 / 8) :
    (7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 122) + (δ + (1 - 1 / (m : ℝ)) * ε) < 1 := by
  have _ := hm
  have hsq : n ^ 2 ≤ 2 ^ 122 := by
    calc n ^ 2 ≤ (2 ^ 61) ^ 2 := Nat.pow_le_pow_left queries 2
      _ = 2 ^ 122 := by norm_num
  have hq : (n : ℝ) ^ 2 / 2 ^ 122 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hsq
  linarith

/-- **Shipped 1-hop `compiled-trace-v1` single-outer QROM bound (full-cap, `~61.0b`
query ceiling, ZERO `BatchLogDegLE 23`):** composes `compact400KBBalanced` +
`Pinned.keyOk` leaf with `Machine.minimum_cover` (`δ + ambiguityFactor * ε`). -/
theorem single_outer_compiledTrace_qrom_fullCap (V : Type*) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {keyL : Wire.Key}
    {idx rowCap : ℕ} {args : Digest16 → List (SourceValue Fp)}
    (cL : Circuit G) (L : ProgramLink source entry keyL cL.sys cL.T idx args (fun d => List.ofFn d))
    (prog : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert)
    (unit : L.result = .tuple []) (fixed : cL.sys.FixedOk)
    (plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk cL.sys = true)
    (hkeyL : Pinned.keyOk keyL = true)
    (hsysL : keyL.toPinnedSystem = some cL.sys)
    (hbsL : Pinned.pinnedBuild keyL = some cL.sys)
    (hBL : cL.B = (Pinned.aiurProfile keyL).bounds)
    (slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots)
    (cO : Circuit G) (hop : FullCapCompiledTraceHop cO)
    (cap : n ^ 2 ≤ 2 ^ 123) (costL : cL.total Q ≤ n) (costO : cO.total Q ≤ n)
    (d : Digest16)
    (blocked : ∀ A : Machine G Q,
      A.prob (NoChild (wrapFullCap cO hop.key (compiledTraceRows (leafFullCap cL keyL idx rowCap d)))
        (leafFullCap cL keyL idx rowCap d)) ≤ δ)
    (ambiguous : ∀ A : Machine G Q,
      A.prob (Ambiguous (wrapFullCap cO hop.key (compiledTraceRows (leafFullCap cL keyL idx rowCap d)))
        (leafFullCap cL keyL idx rowCap d)) ≤ ε)
    (A : Machine G Q) :
    let child := leafFullCap cL keyL idx rowCap d
    let parent := wrapFullCap cO hop.key (compiledTraceRows child)
    A.prob (fun H p => parent.accepted H p ∧ ¬ IxVMCompiledConclusion V d) ≤
      (7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 122) +
        (δ + ambiguityFactor parent child * ε) := by
  intro child parent
  have fitL : cL.FitsFullCap Q := (Nat.pow_le_pow_left costL 2).trans cap
  have fitO : cO.FitsFullCap Q := (Nat.pow_le_pow_left costO 2).trans cap
  have know : ChildKnowledge parent child Q Q (δ + ambiguityFactor parent child * ε) :=
    ChildKnowledge.of_minimum_cover blocked ambiguous
  have hleaf : Sound child (IxVMCompiledConclusion V d) Q (cL.lossFullCap Q) :=
    leaf_sound_fullCap V cL L prog unit fixed plain hkeyL hsysL hbsL hBL slotsL fitL d
  have hstep : A.prob (fun H p => parent.accepted H p ∧ ¬ IxVMCompiledConclusion V d) ≤
      cO.lossFullCap Q + ((δ + ambiguityFactor parent child * ε) + cL.lossFullCap Q) := by
    refine le_trans ?_ (add_le_add
      (cO.outer_bound_fullCap A hop.fri hop.adm hop.pinOk hop.mainOk hop.slots fitO)
      (know.transfer hleaf A))
    apply Machine.split
    rintro H p ⟨⟨⟨acc, _⟩, eq⟩, bad⟩
    by_cases hf : cO.field p
    · have mirror := outerMirrorLenientHolds_of_qrom_ep1_fieldBase hop.link hop.retained
        (Cryptix.CertiFRI.Stark.System.admissible_sound hop.adm).1 hop.plain cO.trace acc hf
      exact .inr ⟨⟨⟨acc, hop.pinned⟩, eq⟩,
        mirror (keyDigest (child.vk (G.keygen.run H))) (rowsDigest (child.rows (G.keygen.run H))) eq,
        bad⟩
    · exact .inl ⟨acc.1, acc.2.1, hf⟩
  refine hstep.trans ?_
  have hO := cO.lossFullCap_le costO
  have hL := cL.lossFullCap_le costL
  have hcomb : (7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 123) +
      ((δ + ambiguityFactor parent child * ε) + (7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 123)) =
      (7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 122) + (δ + ambiguityFactor parent child * ε) := by ring
  linarith

/-- Strict `< 1` corollary for shipped 1-hop `compiled-trace-v1` (full-cap, `~61.0b`,
ZERO `BatchLogDegLE 23`) when `n ≤ 2^61` and `δ + ambiguityFactor * ε < 1/8`. -/
theorem single_outer_compiledTrace_qrom_fullCap_sub_one (V : Type*) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {keyL : Wire.Key}
    {idx rowCap : ℕ} {args : Digest16 → List (SourceValue Fp)}
    (cL : Circuit G) (L : ProgramLink source entry keyL cL.sys cL.T idx args (fun d => List.ofFn d))
    (prog : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert)
    (unit : L.result = .tuple []) (fixed : cL.sys.FixedOk)
    (plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk cL.sys = true)
    (hkeyL : Pinned.keyOk keyL = true)
    (hsysL : keyL.toPinnedSystem = some cL.sys)
    (hbsL : Pinned.pinnedBuild keyL = some cL.sys)
    (hBL : cL.B = (Pinned.aiurProfile keyL).bounds)
    (slotsL : cL.sys.fri.numQueries + 1 ≤ G.slots)
    (cO : Circuit G) (hop : FullCapCompiledTraceHop cO)
    (queries : n ≤ 2 ^ 61) (costL : cL.total Q ≤ n) (costO : cO.total Q ≤ n)
    (d : Digest16)
    (blocked : ∀ A : Machine G Q,
      A.prob (NoChild (wrapFullCap cO hop.key (compiledTraceRows (leafFullCap cL keyL idx rowCap d)))
        (leafFullCap cL keyL idx rowCap d)) ≤ δ)
    (ambiguous : ∀ A : Machine G Q,
      A.prob (Ambiguous (wrapFullCap cO hop.key (compiledTraceRows (leafFullCap cL keyL idx rowCap d)))
        (leafFullCap cL keyL idx rowCap d)) ≤ ε)
    (err : δ + ambiguityFactor
      (wrapFullCap cO hop.key (compiledTraceRows (leafFullCap cL keyL idx rowCap d)))
      (leafFullCap cL keyL idx rowCap d) * ε < 1 / 8)
    (A : Machine G Q) :
    let child := leafFullCap cL keyL idx rowCap d
    let parent := wrapFullCap cO hop.key (compiledTraceRows child)
    A.prob (fun H p => parent.accepted H p ∧ ¬ IxVMCompiledConclusion V d) < 1 := by
  intro child parent
  have cap : n ^ 2 ≤ 2 ^ 123 := by
    calc n ^ 2 ≤ (2 ^ 61) ^ 2 := Nat.pow_le_pow_left queries 2
      _ ≤ 2 ^ 123 := by norm_num
  refine lt_of_le_of_lt (single_outer_compiledTrace_qrom_fullCap V cL L prog unit fixed plain
    hkeyL hsysL hbsL hBL slotsL cO hop cap costL costO d blocked ambiguous A) ?_
  exact one_hop_fullCap_sub_one queries (menuSize_spec parent child).1 err

/-- Full-cap `lean-tiling2-v1` outer hop data (`compact400KBBalanced`, NO `BatchLogDegLE 23`). -/
structure FullCapHop (c : Circuit G) where
  key : Wire.Key
  pinned : Pinned.pinnedBuild key = some c.sys
  fri : c.sys.fri = FriParams.compact400KBBalanced
  adm : c.sys.admissible = true
  pinOk : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 c.B c.sys = true
  mainOk : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk c.sys = true
  slots : 59 ≤ G.slots
  link : OuterTiling2SingleLink c.sys c.T
  prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram
  matchesPrep : Refine.Outer.NarrowRec.Matches prep
  source : link.base.source = prep.environment.source
  sel : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
    prep.environment.assembly.instances
  find : prep.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some sel
  name : sel.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry
  retained : tiling2RetainedOkB retainedNamesRec link.base = true
  plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true

/-- Full-cap (`61.5b` per verifier) recursive chain (NO `BatchLogDegLE 23`). -/
inductive FullCapChain (start : Statement G) (budget : ℕ) :
    Statement G → ℕ → ℕ → ℝ → Prop
  | nil : FullCapChain start budget start budget 0 0
  | step {child : Statement G} {c : Circuit G} {q q' k : ℕ} {ε δ : ℝ}
      (prev : FullCapChain start budget child q' k ε)
      (hop : FullCapHop c) (rows : G.D → Rows)
      (edge : ∀ ds, Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds))
      (fit : c.FitsFullCap q)
      (know : ChildKnowledge (wrapFullCap c hop.key rows) child q q' δ) :
      FullCapChain start budget (wrapFullCap c hop.key rows) q (k + 1)
        (c.lossFullCap q + (δ + ε))

theorem FullCapChain.sound {start last : Statement G} {budget k : ℕ} {ε b : ℝ} {valid : Prop}
    (chain : FullCapChain start budget last Q k ε) (h : Sound start valid budget b) :
    Sound last valid Q (ε + b) := by
  induction chain with
  | nil => simpa using h
  | @step child c q q' k ε δ _ hop rows edge fit know ih =>
    intro A
    rw [add_assoc, add_assoc]
    refine le_trans ?_ (add_le_add
      (c.outer_bound_fullCap A hop.fri hop.adm hop.pinOk hop.mainOk hop.slots fit)
      (know.transfer ih A))
    apply Machine.split
    rintro H p ⟨⟨⟨acc, _⟩, eq⟩, bad⟩
    by_cases hf : c.field p
    · have mirror := outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase
        hop.link hop.prep hop.matchesPrep hop.source hop.find hop.name hop.retained
        (Cryptix.CertiFRI.Stark.System.admissible_sound hop.adm).1 hop.plain c.trace acc hf
      obtain ⟨R, hn, ha, hr⟩ := edge (G.keygen.run H)
      exact .inr ⟨⟨⟨acc, hop.pinned⟩, eq⟩, mirror _ _ R hn ha (eq.trans hr), bad⟩
    · exact .inl ⟨acc.1, acc.2.1, hf⟩

/-- Uniform-ceiling full-cap recursive chain (`c.total q ≤ n` and extraction loss `≤ κ` per hop). -/
inductive FullCapUniformChain (n : ℕ) (κ : ℝ) (start : Statement G) (budget : ℕ) :
    Statement G → ℕ → ℕ → Prop
  | nil : FullCapUniformChain n κ start budget start budget 0
  | step {child : Statement G} {c : Circuit G} {q extra k : ℕ} {err : ℝ}
      (prev : FullCapUniformChain n κ start budget child (q + extra) k)
      (hop : FullCapHop c) (rows : G.D → Rows)
      (edge : ∀ ds, Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds))
      (cost : c.total q ≤ n)
      (know : ChildKnowledge (wrapFullCap c hop.key rows) child q (q + extra) err)
      (loss : err ≤ κ) :
      FullCapUniformChain n κ start budget (wrapFullCap c hop.key rows) q (k + 1)

/-- Extend a full-cap `lean-tiling2-v1` chain using `Machine.minimum_cover` at zero extra
extractor queries (`extra = 0`). -/
theorem FullCapUniformChain.step_of_minimum_cover {n budget k : ℕ} {κ δ ε : ℝ}
    {start child : Statement G} {c : Circuit G}
    (prev : FullCapUniformChain n κ start budget child q k)
    (hop : FullCapHop c) (rows : G.D → Rows)
    (edge : ∀ ds, Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds))
    (cost : c.total q ≤ n)
    (blocked : ∀ A : Machine G q, A.prob (NoChild (wrapFullCap c hop.key rows) child) ≤ δ)
    (ambiguous : ∀ A : Machine G q, A.prob (Ambiguous (wrapFullCap c hop.key rows) child) ≤ ε)
    (loss : δ + ambiguityFactor (wrapFullCap c hop.key rows) child * ε ≤ κ) :
    FullCapUniformChain n κ start budget (wrapFullCap c hop.key rows) q (k + 1) :=
  .step (extra := 0) prev hop rows edge cost
    (ChildKnowledge.of_minimum_cover blocked ambiguous) loss

theorem FullCapUniformChain.bound {start last : Statement G} {budget k : ℕ}
    (chain : FullCapUniformChain n κ start budget last Q k) (cap : n ^ 2 ≤ 2 ^ 123) :
    ∃ err, FullCapChain start budget last Q k err ∧
      err ≤ (k : ℝ) * ((7 / 8 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 123) + κ) := by
  induction chain with
  | nil => exact ⟨0, .nil, by simp⟩
  | @step child c q extra k err _ hop rows edge cost know loss ih =>
    obtain ⟨prevErr, prev, hprev⟩ := ih
    refine ⟨_, .step prev hop rows edge ((Nat.pow_le_pow_left cost 2).trans cap) know, ?_⟩
    refine le_trans (add_le_add (c.lossFullCap_le cost) (add_le_add loss hprev)) ?_
    push_cast
    exact le_of_eq (by ring)

/-- Arbitrary `(k + 1)`-hop full-cap single-outer QROM soundness for `lean-tiling2-v1`. -/
theorem single_outer_ixvm_qrom_fullCap (V : Type*) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {key : Wire.Key}
    {idx rowCap budget k : ℕ} {err : ℝ} {args : Digest16 → List (SourceValue Fp)}
    (c : Circuit G) (L : ProgramLink source entry key c.sys c.T idx args (fun d => List.ofFn d))
    (prog : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert)
    (unit : L.result = .tuple []) (fixed : c.sys.FixedOk)
    (plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true)
    (hkey : Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some c.sys)
    (hbs : Pinned.pinnedBuild key = some c.sys)
    (hB : c.B = (Pinned.aiurProfile key).bounds)
    (slots : c.sys.fri.numQueries + 1 ≤ G.slots)
    (fit : c.FitsFullCap budget) (d : Digest16) {last : Statement G}
    (chain : FullCapChain (leafFullCap c key idx rowCap d) budget last Q (k + 1) err)
    (A : Machine G Q) :
    A.prob (fun H p => last.accepted H p ∧ ¬ IxVMCompiledConclusion V d) ≤
      err + c.lossFullCap budget :=
  chain.sound (leaf_sound_fullCap V c L prog unit fixed plain hkey hsys hbs hB slots fit d) A

/-- **8-hop `lean-tiling2-v1` full-cap single-outer QROM bound (`~60.0b` level, ZERO
`BatchLogDegLE 23`):** nine full-cap `61.5b` verifier terms sum exactly to
`9 * (7/8) * (n^2 / 2^123) = (63/64) * (n^2 / 2^120)`, plus `8 * κ` for the eight
recursive hops (each constructible via `FullCapUniformChain.step_of_minimum_cover`). -/
theorem single_outer_ixvm_qrom_eight_fullCap (V : Type*) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {key : Wire.Key}
    {idx rowCap budget : ℕ} {args : Digest16 → List (SourceValue Fp)}
    (c : Circuit G) (L : ProgramLink source entry key c.sys c.T idx args (fun d => List.ofFn d))
    (prog : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert)
    (unit : L.result = .tuple []) (fixed : c.sys.FixedOk)
    (plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true)
    (hkey : Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some c.sys)
    (hbs : Pinned.pinnedBuild key = some c.sys)
    (hB : c.B = (Pinned.aiurProfile key).bounds)
    (slots : c.sys.fri.numQueries + 1 ≤ G.slots)
    (cap : n ^ 2 ≤ 2 ^ 123) (cost : c.total budget ≤ n)
    (d : Digest16) {last : Statement G}
    (chain : FullCapUniformChain n κ (leafFullCap c key idx rowCap d) budget last Q 8)
    (A : Machine G Q) :
    A.prob (fun H p => last.accepted H p ∧ ¬ IxVMCompiledConclusion V d) ≤
      (63 / 64 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 120) + 8 * κ := by
  obtain ⟨err, ch, herr⟩ := chain.bound cap
  refine (single_outer_ixvm_qrom_fullCap V c L prog unit fixed plain hkey hsys hbs hB slots
    ((Nat.pow_le_pow_left cost 2).trans cap) d ch A).trans ?_
  refine le_trans (add_le_add herr (c.lossFullCap_le cost)) ?_
  push_cast
  exact le_of_eq (by ring)

/-- Exact sub-one threshold for 8-hop full-cap (`~60.0b`) single-outer QROM soundness:
at `n ≤ 2^60` (`n^2 ≤ 2^120`), the nine full-cap verifier terms sum to at most `63/64`,
leaving `1/64` across all 8 hops (`κ < 1/512` per hop). -/
theorem eight_hop_fullCap_sub_one
    (queries : n ≤ 2 ^ 60) (hm : 0 < m)
    (err : δ + (1 - 1 / (m : ℝ)) * ε < 1 / 512) :
    (63 / 64 : ℝ) * ((n : ℝ) ^ 2 / 2 ^ 120) + 8 * (δ + (1 - 1 / (m : ℝ)) * ε) < 1 := by
  have _ := hm
  have hsq : n ^ 2 ≤ 2 ^ 120 := by
    calc n ^ 2 ≤ (2 ^ 60) ^ 2 := Nat.pow_le_pow_left queries 2
      _ = 2 ^ 120 := by norm_num
  have hq : (n : ℝ) ^ 2 / 2 ^ 120 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hsq
  linarith

/-- Strict `< 1` corollary for 8-hop full-cap `lean-tiling2-v1` at `n ≤ 2^60` (`60.0b`)
and per-hop extraction error `κ < 1/512`. -/
theorem single_outer_ixvm_qrom_eight_fullCap_sub_one (V : Type*) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {key : Wire.Key}
    {idx rowCap budget : ℕ} {args : Digest16 → List (SourceValue Fp)}
    (c : Circuit G) (L : ProgramLink source entry key c.sys c.T idx args (fun d => List.ofFn d))
    (prog : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert)
    (unit : L.result = .tuple []) (fixed : c.sys.FixedOk)
    (plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true)
    (hkey : Pinned.keyOk key = true)
    (hsys : key.toPinnedSystem = some c.sys)
    (hbs : Pinned.pinnedBuild key = some c.sys)
    (hB : c.B = (Pinned.aiurProfile key).bounds)
    (slots : c.sys.fri.numQueries + 1 ≤ G.slots)
    (queries : n ≤ 2 ^ 60) (cost : c.total budget ≤ n)
    (err : κ < 1 / 512) (d : Digest16) {last : Statement G}
    (chain : FullCapUniformChain n κ (leafFullCap c key idx rowCap d) budget last Q 8)
    (A : Machine G Q) :
    A.prob (fun H p => last.accepted H p ∧ ¬ IxVMCompiledConclusion V d) < 1 := by
  have cap : n ^ 2 ≤ 2 ^ 123 := by
    calc n ^ 2 ≤ (2 ^ 60) ^ 2 := Nat.pow_le_pow_left queries 2
      _ ≤ 2 ^ 123 := by norm_num
  refine lt_of_le_of_lt
    (single_outer_ixvm_qrom_eight_fullCap V c L prog unit fixed plain hkey hsys hbs hB slots
      cap cost d chain A) ?_
  have hsq : n ^ 2 ≤ 2 ^ 120 := by
    calc n ^ 2 ≤ (2 ^ 60) ^ 2 := Nat.pow_le_pow_left queries 2
      _ = 2 ^ 120 := by norm_num
  have hq : (n : ℝ) ^ 2 / 2 ^ 120 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hsq
  linarith

end FullCapBounds

/-! ## Section 3: Exact `m = 1` vs `m ≥ 2` Dichotomy for Measured-Output Decoders -/

section MenuDichotomy

variable {parent child : Statement G}

/-- `ambiguityFactor parent child = 0` holds iff `menuSize parent child = 1`. -/
theorem ambiguityFactor_eq_zero_iff (parent child : Statement G) :
    ambiguityFactor parent child = 0 ↔ menuSize parent child = 1 := by
  have hpos : (0 : ℝ) < (menuSize parent child : ℝ) := by
    exact_mod_cast (menuSize_spec parent child).1
  unfold ambiguityFactor
  constructor
  · intro h
    have h1 : (1 : ℝ) / (menuSize parent child : ℝ) = 1 := by linarith
    have hm : (menuSize parent child : ℝ) = 1 := by
      have := (div_eq_one_iff_eq hpos.ne').mp h1
      exact this.symm
    exact_mod_cast hm
  · intro h
    rw [h]
    norm_num

/-- Every measured-output decoder always incurs at least the `NoChild` error. -/
theorem noChild_le_decodeMiss (A : Machine G q) (parent child : Statement G)
    (read : G.D → Attempt → Attempt) :
    A.prob (NoChild parent child) ≤ A.prob (DecodeMiss parent child read) := by
  classical
  let := A.finite
  unfold Machine.prob
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
    prob_mono_bounds fun a h => ?_) (by positivity)
  exact ⟨h.1, fun acc => h.2 ⟨_, acc⟩⟩

/-- When `menuSize = 1` (a unique common feasible child exists for every public
observation), the `Conflict` probability vanishes identically. -/
theorem conflict_eq_zero_of_menuSize_one (A : Machine G q)
    (h1 : menuSize parent child = 1) :
    A.prob (Conflict parent child) = 0 := by
  classical
  let := A.finite
  have hfeas : ∀ d p, FeasibleChoice parent child d p := (menuSize_one_iff parent child).mp h1
  have hfalse : Conflict parent child = fun _ _ => False := by
    funext H p
    exact propext ⟨fun h => h.2.2 (hfeas _ _), False.elim⟩
  rw [hfalse]
  unfold Machine.prob
  simp only [measProb, sqNorm, proj, ite_false, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero, mul_zero]

/-- **Case `m = 1` (zero conflict loss):** when `menuSize parent child = 1`, there exists
a measured-output decoder whose failure probability equals `A.prob (NoChild parent child)`
with exact equality (zero ambiguity overhead). -/
theorem decodeMiss_eq_noChild_of_menuSize_one (A : Machine G q)
    (h1 : menuSize parent child = 1) :
    ∃ read, A.prob (DecodeMiss parent child read) = A.prob (NoChild parent child) := by
  obtain ⟨read, hle⟩ := A.minimum_cover parent child
  have h0 : ambiguityFactor parent child = 0 := (ambiguityFactor_eq_zero_iff parent child).mpr h1
  rw [h0, zero_mul, add_zero] at hle
  exact ⟨read, le_antisymm hle (noChild_le_decodeMiss A parent child read)⟩

/-- When `menuSize parent child = 1`, zero-extra-query `ChildKnowledge` is equivalent to
the universal `NoChild` bound. -/
theorem childKnowledge_iff_noChild_of_menuSize_one (h1 : menuSize parent child = 1) :
    ChildKnowledge parent child q q δ ↔ ∀ A : Machine G q, A.prob (NoChild parent child) ≤ δ :=
  ChildKnowledge.iff_of_feasible_choice ((menuSize_one_iff parent child).mp h1)

/-- **`m ≥ 2` characterization:** the minimal menu size is at least `2` iff some public
observation `(d, p)` fails `FeasibleChoice`. -/
theorem two_le_menuSize_iff (parent child : Statement G) :
    2 ≤ menuSize parent child ↔ ∃ d p, ¬ FeasibleChoice parent child d p := by
  have hpos := (menuSize_spec parent child).1
  constructor
  · intro h2
    by_contra h
    push Not at h
    have h1 := (menuSize_one_iff parent child).mpr h
    omega
  · rintro ⟨d, p, hbad⟩
    by_contra hlt
    have h1 : menuSize parent child = 1 := by omega
    exact hbad ((menuSize_one_iff parent child).mp h1 d p)

/-- Monotonicity of `ambiguityFactor`: if `m ≤ menuSize parent child` with `0 < m`,
then `1 - 1 / m ≤ ambiguityFactor parent child`. -/
theorem ambiguityFactor_ge_of_le_menuSize (hpos : 0 < m)
    (hm : m ≤ menuSize parent child) :
    (1 - 1 / (m : ℝ)) ≤ ambiguityFactor parent child := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hpos
  have hle : (m : ℝ) ≤ (menuSize parent child : ℝ) := by exact_mod_cast hm
  unfold ambiguityFactor
  exact sub_le_sub_left (one_div_le_one_div_of_le hmR hle) 1

/-- Whenever `menuSize ≥ 2`, the guaranteed ambiguity factor is at least `1/2`. -/
theorem half_le_ambiguityFactor_of_two_le (h2 : 2 ≤ menuSize parent child) :
    (1 / 2 : ℝ) ≤ ambiguityFactor parent child := by
  have h := ambiguityFactor_ge_of_le_menuSize (m := 2) (by decide) h2
  norm_num at h
  exact h

/-- **General irreducible `(1 - 1/m) * ε` lower bound for measured-output decoders:**
whenever a decoder `read` recovers at most a `1 / m` fraction of `Conflict`, its
decoding miss probability is at least `A.prob (NoChild) + (1 - 1 / m) * A.prob (Conflict)`. -/
theorem decodeMiss_ge_of_recovered_le (A : Machine G q) (parent child : Statement G)
    (read : G.D → Attempt → Attempt)
    (hrec : A.prob (Recovered parent child read) ≤
      (1 / (m : ℝ)) * A.prob (Conflict parent child)) :
    A.prob (NoChild parent child) +
      (1 - 1 / (m : ℝ)) * A.prob (Conflict parent child) ≤
      A.prob (DecodeMiss parent child read) := by
  have hlower : A.prob (NoChild parent child) + A.prob (Conflict parent child) ≤
      A.prob (DecodeMiss parent child read) + A.prob (Recovered parent child read) := by
    classical
    let := A.finite
    have hdisj : ∀ H p, NoChild parent child H p → Conflict parent child H p → False :=
      fun _ _ x y => x.2 y.2.1
    have hsum : A.prob (fun H p => NoChild parent child H p ∨ Conflict parent child H p) =
        A.prob (NoChild parent child) + A.prob (Conflict parent child) := by
      unfold Machine.prob
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun H _ => ?_
      unfold measProb sqNorm
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold proj
      split_ifs <;> simp_all
    rw [← hsum]
    refine A.split _ _ _ ?_
    rintro H p (h | h)
    · exact .inl ⟨h.1, fun hp => h.2 ⟨_, hp⟩⟩
    · by_cases ok : child.accepted H (read (G.keygen.run H) p)
      · exact .inr ⟨h, ok⟩
      · exact .inl ⟨h.1, ok⟩
  linarith

end MenuDichotomy

/-! ## Section 4: Explicit Non-Vacuous Counterexamples in `CompiledIxVMRecursiveQrom`

Constructs concrete, non-vacuous instances inside the `CompiledIxVMRecursiveQrom` model
proving that:
1. A classical BLAKE3 mirror (`RecursionEntryMirrorLenient`) does NOT discharge
   `ChildKnowledge` for ANY query budget `q'` or error `δ < 1` (`NoChild = 1`).
2. Even when `NoChild = 0` everywhere, for every `m ≥ 2` dividing `2^32`, there is an
   explicit `m`-bucket model with `Conflict = 1`, `menuSize = m`, where EVERY zero-query
   measured-output decoder has error `≥ 1 - 1/m` (attaining `Machine.minimum_cover`
   tightly), YET a 1-query extractor satisfies `ChildKnowledge parent child 0 1 0`. -/

section Counterexamples

/-- Minimal typed shared-QRO domain (`D = Unit`, classical keygen makes `0` queries). -/
def toyDomain : Domain where
  steps := 0
  chunks := 0
  rows := 0
  fields := 32
  slots := 32
  width := 32
  seed := default
  D := Unit
  init := ()
  keygen := .pure ()
  hfields := le_rfl
  hwidth := le_rfl

/-- Canonical binary Merkle node query residing in `toyDomain.X`. -/
def toyQuery : toyDomain.X :=
  ⟨.other (.node default default), trivial⟩

private theorem goldilocks_toZMod_ofNat (x : Fp) :
    Goldilocks.toZMod (Goldilocks.ofNat x.val) = x := by
  unfold Goldilocks.ofNat
  rw [Goldilocks.toZMod_ofUInt64]
  have hlt : x.val % Goldilocks.order < 2 ^ 64 := by
    have h1 := Nat.mod_lt x.val (by unfold Goldilocks.order; decide : 0 < Goldilocks.order)
    have h2 : Goldilocks.order < 2 ^ 64 := by unfold Goldilocks.order; decide
    omega
  have hto : (x.val % Goldilocks.order).toUInt64.toNat = x.val % Goldilocks.order := by
    show (x.val % Goldilocks.order) % 2 ^ 64 = x.val % Goldilocks.order
    exact Nat.mod_eq_of_lt hlt
  rw [hto, ZMod.natCast_mod]
  exact ZMod.natCast_zmod_val x

/-- Construct a `BatchPreamble` whose `batchClaimsFp` equals any specified `rows : Rows`. -/
def preambleOfRows (rows : Rows) : BatchPreamble Goldilocks Digest :=
  { headers := #[{
      active := #[]
      stage1Commit := default
      logDegrees := #[]
      claims := (rows.map fun r => (r.map fun x => Goldilocks.ofNat x.val).toArray).toArray }]
    messages := #[] }

private theorem map_toZMod_ofNat (r : List Fp) :
    (r.map fun x => Goldilocks.ofNat x.val).map Goldilocks.toZMod = r := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    exact congrArg₂ List.cons (goldilocks_toZMod_ofNat x) ih

theorem batchClaimsFp_preambleOfRows (rows : Rows) :
    batchClaimsFp (preambleOfRows rows) = rows := by
  unfold batchClaimsFp preambleOfRows
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.map_map]
  conv_rhs => rw [← List.map_id rows]
  refine List.map_congr_left fun r _ => ?_
  exact map_toZMod_ofNat r

/-- Construct an attempt carrying claims `rows` and an injective natural tag `tag`. -/
def mkTaggedAttempt (rows : Rows) (tag : ℕ) : Attempt :=
  { batch := { preamble := preambleOfRows rows, proofs := #[] }
    pinned := Array.replicate tag #[] }

theorem batchClaimsFp_mkTaggedAttempt (rows : Rows) (tag : ℕ) :
    batchClaimsFp (mkTaggedAttempt rows tag).batch.preamble = rows :=
  batchClaimsFp_preambleOfRows rows

theorem mkTaggedAttempt_injective (rows : Rows) :
    Function.Injective (mkTaggedAttempt rows) := by
  intro i j hij
  have hs := congrArg (fun a : Attempt => a.pinned.size) hij
  simpa [mkTaggedAttempt] using hs

/-- Zero-query quantum machine outputting a fixed attempt `p₀` with probability `1`. -/
def constMachine (G : Domain) (x₀ : G.X) (p₀ : Attempt) : Machine G 0 where
  W := Unit
  U := fun _ _ ψ => ψ
  unitary := fun _ _ => {
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
    preserve_sqNorm := fun _ => rfl }
  ψ := open Classical in fun a => if a = (x₀, (pinnedY0, ())) then (1 : ℂ) else 0
  unit := by
    classical
    unfold IsUnitState sqNorm
    rw [Finset.sum_eq_single (x₀, (pinnedY0, ()))]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  output := fun _ _ => p₀

/-- Exact probability formula for `constMachine`: uniform fraction of oracles `H` satisfying
`P H p₀`. -/
theorem constMachine_prob (G : Domain) (x₀ : G.X) (p₀ : Attempt) (P : G.H → Attempt → Prop)
    [DecidablePred fun H => P H p₀] :
    (constMachine G x₀ p₀).prob P =
      ((Finset.univ.filter fun H : G.H => P H p₀).card : ℝ) / (Fintype.card G.H : ℝ) := by
  classical
  let := (constMachine G x₀ p₀).finite
  unfold Machine.prob
  have hmeas : ∀ H : G.H,
      measProb (fun a => P H ((constMachine G x₀ p₀).output (G.keygen.run H) a))
        (runWithOracle H ((constMachine G x₀ p₀).U (G.keygen.run H))
          (permOracleV pinnedOpY) (constMachine G x₀ p₀).ψ 0) =
      if P H p₀ then (1 : ℝ) else 0 := by
    intro H
    dsimp only [runWithOracle, constMachine]
    unfold measProb sqNorm proj
    rw [Finset.sum_eq_single (x₀, (pinnedY0, ()))]
    · by_cases hP : P H p₀
      · simp [hP]
      · simp [hP]
    · intro b _ hb
      by_cases hP : P H p₀ <;> simp [hP, hb]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  simp_rw [hmeas]
  rw [Finset.sum_boole, one_div, inv_mul_eq_div]

/-- Exact rotation bijection on `toyDomain.H` adding `k : UInt32` to the first digest word
at `toyQuery`. -/
private def rotH (k : UInt32) : Equiv.Perm toyDomain.H where
  toFun H x :=
    if x = toyQuery then ({ (H x).1 with w0 := (H x).1.w0 + k }, (H x).2) else H x
  invFun H x :=
    if x = toyQuery then ({ (H x).1 with w0 := (H x).1.w0 - k }, (H x).2) else H x
  left_inv H := by
    funext x
    by_cases hx : x = toyQuery
    · subst hx
      apply Prod.ext
      · cases h : (H toyQuery).1
        simp [h, add_sub_cancel_right]
      · simp
    · simp [hx]
  right_inv H := by
    funext x
    by_cases hx : x = toyQuery
    · subst hx
      apply Prod.ext
      · cases h : (H toyQuery).1
        simp [h, sub_add_cancel]
      · simp
    · simp [hx]

private def bucketOf (m : ℕ) (H : toyDomain.H) : ℕ :=
  (H toyQuery).1.w0.toNat % m

private theorem card_bucket_eq_zero {m : ℕ} (hdvd : m ∣ 2 ^ 32)
    (i : Fin m) :
    (Finset.univ.filter fun H : toyDomain.H => bucketOf m H = i.val).card =
      (Finset.univ.filter fun H : toyDomain.H => bucketOf m H = 0).card := by
  classical
  have hmle : m ≤ 2 ^ 32 := Nat.le_of_dvd (by decide) hdvd
  have hilt : i.val < 2 ^ 32 := lt_of_lt_of_le i.isLt hmle
  refine Finset.card_bij (fun H _ => (rotH (UInt32.ofNat i.val)).symm H) ?_ ?_ ?_
  · intro H hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
    unfold bucketOf at hH ⊢
    dsimp only [rotH, Equiv.coe_fn_symm_mk]
    rw [ite_eq_left rfl]
    have hsub : ((H toyQuery).1.w0 - UInt32.ofNat i.val).toNat =
        ((H toyQuery).1.w0.toNat + (2 ^ 32 - i.val)) % 2 ^ 32 := by
      rw [UInt32.toNat_sub]
      have hiNat : (UInt32.ofNat i.val).toNat = i.val := by
        simpa [UInt32.toNat_ofNat] using Nat.mod_eq_of_lt hilt
      rw [hiNat]
      omega
    rw [hsub, Nat.mod_mod_of_dvd _ hdvd]
    have hd : (H toyQuery).1.w0.toNat % m = i.val := hH
    obtain ⟨q, hq⟩ := hdvd
    have hmod : ((H toyQuery).1.w0.toNat + (2 ^ 32 - i.val)) % m =
        ((H toyQuery).1.w0.toNat % m + (2 ^ 32 - i.val) % m) % m := Nat.add_mod _ _ _
    rw [hmod, hd]
    have h2 : (i.val + (2 ^ 32 - i.val)) = m * q := by omega
    calc (i.val + (2 ^ 32 - i.val) % m) % m
        = (i.val % m + (2 ^ 32 - i.val) % m) % m := by rw [Nat.mod_eq_of_lt i.isLt]
      _ = (i.val + (2 ^ 32 - i.val)) % m := (Nat.add_mod _ _ _).symm
      _ = (m * q) % m := by rw [h2]
      _ = 0 := Nat.mul_mod_right m q
  · intro H₁ _ H₂ _ heq
    exact (rotH (UInt32.ofNat i.val)).symm.injective heq
  · intro H hH
    refine ⟨rotH (UInt32.ofNat i.val) H, ?_, (rotH (UInt32.ofNat i.val)).symm_apply_apply H⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
    unfold bucketOf at hH ⊢
    dsimp only [rotH, Equiv.coe_fn_mk]
    rw [ite_eq_left rfl]
    have hadd : ((H toyQuery).1.w0 + UInt32.ofNat i.val).toNat =
        ((H toyQuery).1.w0.toNat + i.val) % 2 ^ 32 := by
      rw [UInt32.toNat_add]
      have hiNat : (UInt32.ofNat i.val).toNat = i.val := by
        simpa [UInt32.toNat_ofNat] using Nat.mod_eq_of_lt hilt
      rw [hiNat]
    rw [hadd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hH, zero_add,
      Nat.mod_mod_of_dvd _ (dvd_refl m), Nat.mod_eq_of_lt i.isLt]

private theorem bucket_frac_eq {m : ℕ} (hpos : 0 < m) (hdvd : m ∣ 2 ^ 32)
    (i : Fin m) :
    ((Finset.univ.filter fun H : toyDomain.H => bucketOf m H = i.val).card : ℝ) /
      (Fintype.card toyDomain.H : ℝ) = 1 / (m : ℝ) := by
  classical
  have hpart : ∑ j : Fin m, (Finset.univ.filter fun H : toyDomain.H => bucketOf m H = j.val).card =
      Fintype.card toyDomain.H := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext H
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨⟨bucketOf m H, Nat.mod_lt _ hpos⟩, rfl⟩
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro H h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (Fin.ext (h₁.symm.trans h₂))
  have hsame : ∑ j : Fin m, (Finset.univ.filter fun H : toyDomain.H => bucketOf m H = j.val).card =
      m * (Finset.univ.filter fun H : toyDomain.H => bucketOf m H = 0).card := by
    trans ∑ _j : Fin m, (Finset.univ.filter fun H : toyDomain.H => bucketOf m H = 0).card
    · exact Finset.sum_congr rfl fun j _ => card_bucket_eq_zero hdvd j
    · simp
  have hcard : m * (Finset.univ.filter fun H : toyDomain.H => bucketOf m H = i.val).card =
      Fintype.card toyDomain.H := by
    rw [card_bucket_eq_zero hdvd i, ← hsame, hpart]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hHR : (Fintype.card toyDomain.H : ℝ) ≠ 0 := by positivity
  have hcardR : (m : ℝ) *
      ((Finset.univ.filter fun H : toyDomain.H => bucketOf m H = i.val).card : ℝ) =
      (Fintype.card toyDomain.H : ℝ) := by exact_mod_cast hcard
  rw [div_eq_div_iff hHR hmR]
  linarith

private theorem exists_oracle_in_bucket {m : ℕ} (hpos : 0 < m) (hdvd : m ∣ 2 ^ 32)
    (i : Fin m) :
    ∃ H : toyDomain.H, bucketOf m H = i.val := by
  classical
  have hfrac := bucket_frac_eq hpos hdvd i
  have hpos_card : 0 < (Finset.univ.filter fun H : toyDomain.H => bucketOf m H = i.val).card := by
    by_contra h0
    have hz : (Finset.univ.filter fun H : toyDomain.H => bucketOf m H = i.val).card = 0 := by
      omega
    rw [hz] at hfrac
    simp only [Nat.cast_zero, zero_div] at hfrac
    have hgt : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    linarith
  obtain ⟨H, hH⟩ := Finset.card_pos.mp hpos_card
  exact ⟨H, (Finset.mem_filter.mp hH).2⟩

private theorem sqNorm_embed_eq {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]
    [DecidableEq X] [DecidableEq Y] (x₀ : X) (y₀ : Y) (ψ : QState W) :
    sqNorm (fun s : X × (Y × W) => if s.1 = x₀ ∧ s.2.1 = y₀ then ψ s.2.2 else 0) =
      sqNorm ψ := by
  unfold sqNorm
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₀]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y₀]
    · simp
    · intro y _ hy
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [hy]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro x _ hx
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun w _ => ?_
    simp [hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem measProb_embed_eq {X Y W : Type} [Fintype X] [Fintype Y]
    {fW₁ fW₂ : Fintype W}
    (x₀ : X) (y₀ : Y)
    {dHit : ∀ s : X × (Y × W), Decidable (s.1 = x₀ ∧ s.2.1 = y₀)}
    (P : W → Prop) {dP : DecidablePred P}
    {dP' : DecidablePred fun s : X × (Y × W) => P s.2.2}
    (ψ : QState W) :
    @measProb (X × (Y × W)) (@instFintypeProd X (Y × W) _ (@instFintypeProd Y W _ fW₁))
      (fun s => P s.2.2) dP'
      (fun s => @ite ℂ (s.1 = x₀ ∧ s.2.1 = y₀) (dHit s) (ψ s.2.2) 0) =
    @measProb W fW₂ P dP ψ := by
  obtain rfl := Subsingleton.elim fW₁ fW₂
  unfold measProb sqNorm proj
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₀]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y₀]
    · refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only
      have h1 : @ite ℂ (x₀ = x₀ ∧ y₀ = y₀) (dHit (x₀, (y₀, w))) (ψ w) 0 = ψ w :=
        ite_eq_left ⟨rfl, rfl⟩
      rw [h1]
      by_cases hP : P w <;> simp [hP]
    · intro y _ hy
      refine Finset.sum_eq_zero fun w _ => ?_
      dsimp only
      have h0 : @ite ℂ (x₀ = x₀ ∧ y = y₀) (dHit (x₀, (y, w))) (ψ w) 0 = 0 :=
        ite_eq_right (fun h => hy h.2)
      rw [h0]
      by_cases hP : P w <;> simp [hP]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro x _ hx
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun w _ => ?_
    dsimp only
    have h0 : @ite ℂ (x = x₀ ∧ y = y₀) (dHit (x, (y, w))) (ψ w) 0 = 0 :=
      ite_eq_right (fun h => hx h.1)
    rw [h0]
    by_cases hP : P w <;> simp [hP]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem measProb_eq_zero_of_support {S : Type} [Fintype S]
    {P : S → Prop} {dP : DecidablePred P} {ψ : QState S}
    (h : ∀ s, P s → ψ s = 0) :
    @measProb S _ P dP ψ = 0 := by
  unfold measProb sqNorm proj
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hP : P s
  · simp [hP, h s hP]
  · simp [hP]

/-- **Counterexample 1 (Classical BLAKE3 mirror does NOT discharge `ChildKnowledge`):**
for ANY `(vk₀, rows₀)` satisfying the classical hardcoded-BLAKE3 mirror predicate
`RecursionEntryMirrorLenient (keyDigest vk₀) (rowsDigest rows₀)`, there exist
`parent child : Statement toyDomain` and a 0-query machine `A₀` such that:
1. `A₀.prob (NoChild parent child) = 1` (despite `RecursionEntryMirrorLenient` holding), and
2. `¬ ChildKnowledge parent child 0 q' δ` for EVERY query budget `q' : ℕ` and EVERY `δ < 1`.

This formally isolates why no classical logged-BLAKE3 / explicit-chain theorem can by
itself discharge `ChildKnowledge` without linking concrete BLAKE3 verification to
QRO-relative child acceptance `child.accepted H`. -/
theorem classical_blake3_mirror_not_sufficient_for_childKnowledge
    (vk₀ : Wire.Key) (rows₀ : Rows)
    (hMir : RecursionEntryMirrorLenient (keyDigest vk₀) (rowsDigest rows₀)) :
    ∃ (parent child : Statement toyDomain) (A₀ : Machine toyDomain 0),
      A₀.prob (NoChild parent child) = 1 ∧
      ∀ (q' : ℕ) (δ : ℝ), δ < 1 → ¬ ChildKnowledge parent child 0 q' δ := by
  let p₀ : Attempt := mkTaggedAttempt [] 0
  let parent : Statement toyDomain := {
    vk := fun _ => vk₀
    accept := fun _ _ => True
    rows := fun _ => [] }
  let child : Statement toyDomain := {
    vk := fun _ => vk₀
    accept := fun _ _ => False
    rows := fun _ => rows₀ }
  let A₀ : Machine toyDomain 0 := constMachine toyDomain toyQuery p₀
  have hno : A₀.prob (NoChild parent child) = 1 := by
    classical
    rw [constMachine_prob]
    have hall : (Finset.univ.filter fun H : toyDomain.H => NoChild parent child H p₀) =
        Finset.univ := by
      ext H
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨⟨⟨trivial, batchClaimsFp_mkTaggedAttempt [] 0⟩, hMir⟩, ?_⟩
      rintro ⟨r, hr⟩
      exact hr.1
    rw [hall, Finset.card_univ]
    have hpos : (Fintype.card toyDomain.H : ℝ) ≠ 0 := by positivity
    exact div_self hpos
  refine ⟨parent, child, A₀, hno, fun q' δ hδ hknow => ?_⟩
  have hle := hknow.noChild_le A₀
  linarith

/-- **Counterexample 2 (Tight `(1 - 1/m)` barrier & strict `q' = 0` vs `q' = 1` separation):**
for EVERY `m ≥ 2` with `m ∣ 2^32` and EVERY `(vk₀, rows₀)` satisfying
`RecursionEntryMirrorLenient (keyDigest vk₀) (rowsDigest rows₀)`, there exist
`parent child : Statement toyDomain` and a 0-query machine `A₀` such that:
1. `A₀.prob (NoChild parent child) = 0` (every shared oracle admits an accepted child),
2. `A₀.prob (Conflict parent child) = 1`,
3. `menuSize parent child = m` and `ambiguityFactor parent child = 1 - 1 / m`,
4. **Irreducible zero-query lower bound:** EVERY measured-output decoder `read` incurs
   `A₀.prob (DecodeMiss parent child read) ≥ 1 - 1 / m`,
5. **Tight upper bound:** some measured-output decoder attains exact equality `= 1 - 1 / m`,
6. **Strict 1-query separation:** `ChildKnowledge parent child 0 1 0` HOLDS with error `0`. -/
theorem conflict_m_bucket_tight_barrier
    (m : ℕ) (hm2 : 2 ≤ m) (hdvd : m ∣ 2 ^ 32)
    (vk₀ : Wire.Key) (rows₀ : Rows)
    (hMir : RecursionEntryMirrorLenient (keyDigest vk₀) (rowsDigest rows₀)) :
    ∃ (parent child : Statement toyDomain) (A₀ : Machine toyDomain 0),
      A₀.prob (NoChild parent child) = 0 ∧
      A₀.prob (Conflict parent child) = 1 ∧
      menuSize parent child = m ∧
      ambiguityFactor parent child = 1 - 1 / (m : ℝ) ∧
      (∀ read : toyDomain.D → Attempt → Attempt,
        1 - 1 / (m : ℝ) ≤ A₀.prob (DecodeMiss parent child read)) ∧
      (∃ read : toyDomain.D → Attempt → Attempt,
        A₀.prob (DecodeMiss parent child read) = 1 - 1 / (m : ℝ)) ∧
      ChildKnowledge parent child 0 1 0 := by
  classical
  have hmpos : 0 < m := by omega
  let p₀ : Attempt := mkTaggedAttempt [] 0
  let parent : Statement toyDomain := {
    vk := fun _ => vk₀
    accept := fun _ _ => True
    rows := fun _ => [] }
  let child : Statement toyDomain := {
    vk := fun _ => vk₀
    accept := fun H r => r = mkTaggedAttempt rows₀ (bucketOf m H)
    rows := fun _ => rows₀ }
  let A₀ : Machine toyDomain 0 := constMachine toyDomain toyQuery p₀
  have hchild_iff : ∀ H r, child.accepted H r ↔ r = mkTaggedAttempt rows₀ (bucketOf m H) := by
    intro H r
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [h]
    exact batchClaimsFp_mkTaggedAttempt rows₀ (bucketOf m H)
  have hex : ∀ H : toyDomain.H, ∃ r, child.accepted H r := fun H =>
    ⟨mkTaggedAttempt rows₀ (bucketOf m H), (hchild_iff H _).mpr rfl⟩
  have hneeds : ∀ H : toyDomain.H, NeedsChild parent child H p₀ := fun H =>
    ⟨⟨trivial, batchClaimsFp_mkTaggedAttempt [] 0⟩, hMir⟩
  -- 1. NoChild = 0
  have hno : A₀.prob (NoChild parent child) = 0 := by
    rw [constMachine_prob]
    have hempty : (Finset.univ.filter fun H : toyDomain.H => NoChild parent child H p₀) = ∅ := by
      ext H
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => h.2 (hex H)
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
  -- 2. No FeasibleChoice at ((), p₀), hence Conflict = 1
  have hnot_feas : ¬ FeasibleChoice parent child () p₀ := by
    rintro ⟨r, hr⟩
    obtain ⟨H₀, hH₀⟩ := exists_oracle_in_bucket hmpos hdvd ⟨0, hmpos⟩
    obtain ⟨H₁, hH₁⟩ := exists_oracle_in_bucket hmpos hdvd ⟨1, by omega⟩
    have h0 := (hchild_iff H₀ r).mp (hr H₀ rfl (hneeds H₀) (hex H₀))
    have h1 := (hchild_iff H₁ r).mp (hr H₁ rfl (hneeds H₁) (hex H₁))
    have heq := mkTaggedAttempt_injective rows₀ (h0.symm.trans h1)
    dsimp only at hH₀ hH₁
    rw [hH₀, hH₁] at heq
    omega
  have hconf : A₀.prob (Conflict parent child) = 1 := by
    rw [constMachine_prob]
    have hall : (Finset.univ.filter fun H : toyDomain.H => Conflict parent child H p₀) =
        Finset.univ := by
      ext H
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨hneeds H, hex H, hnot_feas⟩
    rw [hall, Finset.card_univ]
    have hpos : (Fintype.card toyDomain.H : ℝ) ≠ 0 := by positivity
    exact div_self hpos
  -- 3. Exact menuSize = m
  have hcov_m : Covers parent child m := by
    refine ⟨hmpos, fun i _ _ => mkTaggedAttempt rows₀ i.val, ?_⟩
    intro H _ _
    exact ⟨⟨bucketOf m H, Nat.mod_lt _ hmpos⟩, (hchild_iff H _).mpr rfl⟩
  have hmenu_le : menuSize parent child ≤ m := menuSize_le hcov_m
  have hmenu_ge : m ≤ menuSize parent child := by
    by_contra hlt
    push Not at hlt
    obtain ⟨_, menu, cover⟩ := menuSize_spec parent child
    -- Each bucket i : Fin m produces an index f(i) : Fin (menuSize parent child)
    have hmap : ∀ i : Fin m, ∃ j : Fin (menuSize parent child),
        menu j () p₀ = mkTaggedAttempt rows₀ i.val := by
      intro i
      obtain ⟨H, hH⟩ := exists_oracle_in_bucket hmpos hdvd i
      obtain ⟨j, hj⟩ := cover H p₀ ⟨hneeds H, hex H, hnot_feas⟩
      have hkg : toyDomain.keygen.run H = () := rfl
      rw [hkg] at hj
      exact ⟨j, by simpa [hH] using (hchild_iff H _).mp hj⟩
    choose f hf using hmap
    have hinj : Function.Injective f := by
      intro i₁ i₂ heq
      have h1 := hf i₁
      have h2 := hf i₂
      rw [heq] at h1
      exact Fin.ext (mkTaggedAttempt_injective rows₀ (h1.symm.trans h2))
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega
  have hmenu : menuSize parent child = m := le_antisymm hmenu_le hmenu_ge
  have hamb : ambiguityFactor parent child = 1 - 1 / (m : ℝ) := by
    unfold ambiguityFactor
    rw [hmenu]
  -- 4. Irreducible lower bound for every measured-output decoder
  have hlower : ∀ read : toyDomain.D → Attempt → Attempt,
      1 - 1 / (m : ℝ) ≤ A₀.prob (DecodeMiss parent child read) := by
    intro read
    have hrec_le : A₀.prob (Recovered parent child read) ≤ 1 / (m : ℝ) := by
      rw [constMachine_prob]
      by_cases hexI : ∃ i : Fin m, read () p₀ = mkTaggedAttempt rows₀ i.val
      · obtain ⟨i, hi⟩ := hexI
        have hsub : (Finset.univ.filter fun H : toyDomain.H =>
            Recovered parent child read H p₀) ⊆
            (Finset.univ.filter fun H : toyDomain.H => bucketOf m H = i.val) := by
          intro H hH
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
          have hr := (hchild_iff H _).mp hH.2
          have hkg : toyDomain.keygen.run H = () := rfl
          rw [hkg, hi] at hr
          exact (mkTaggedAttempt_injective rows₀ hr).symm
        calc ((Finset.univ.filter fun H : toyDomain.H =>
                Recovered parent child read H p₀).card : ℝ) / (Fintype.card toyDomain.H : ℝ)
            ≤ ((Finset.univ.filter fun H : toyDomain.H =>
                bucketOf m H = i.val).card : ℝ) / (Fintype.card toyDomain.H : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
          _ = 1 / (m : ℝ) := bucket_frac_eq hmpos hdvd i
      · have hempty : (Finset.univ.filter fun H : toyDomain.H =>
            Recovered parent child read H p₀) = ∅ := by
          ext H
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hH
          have hr := (hchild_iff H _).mp hH.2
          exact hexI ⟨⟨bucketOf m H, Nat.mod_lt _ hmpos⟩, hr⟩
        rw [hempty]
        simp only [Finset.card_empty, Nat.cast_zero, zero_div]
        positivity
    have hrec' : A₀.prob (Recovered parent child read) ≤
        (1 / (m : ℝ)) * A₀.prob (Conflict parent child) := by
      rw [hconf, mul_one]
      exact hrec_le
    have h := decodeMiss_ge_of_recovered_le A₀ parent child read hrec'
    rw [hno, hconf, zero_add, mul_one] at h
    exact h
  -- 5. Tight upper bound attained by constant guess `mkTaggedAttempt rows₀ 0`
  have htight : ∃ read : toyDomain.D → Attempt → Attempt,
      A₀.prob (DecodeMiss parent child read) = 1 - 1 / (m : ℝ) := by
    obtain ⟨read, hle⟩ := A₀.minimum_cover parent child
    rw [hno, hconf, hamb, zero_add, mul_one] at hle
    exact ⟨read, le_antisymm hle (hlower read)⟩
  -- 6. Strict 1-query separation: `ChildKnowledge parent child 0 1 0` holds!
  have hknow1 : ChildKnowledge parent child 0 1 0 := by
    intro A
    let := A.finite
    let B : Machine toyDomain 1 := {
      W := toyDomain.Space A.W
      U := fun _ _ ψ => ψ
      unitary := fun _ _ => {
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl
        preserve_sqNorm := fun _ => rfl }
      ψ := fun s => if s.1 = toyQuery ∧ s.2.1 = pinnedY0 then A.ψ s.2.2 else 0
      unit := by
        unfold IsUnitState
        rw [sqNorm_embed_eq toyQuery pinnedY0 A.ψ]
        exact A.unit
      output := fun _ s => mkTaggedAttempt rows₀ (s.2.1.1.w0.toNat % m) }
    let out : toyDomain.D → toyDomain.Space B.W → Attempt := fun d s => A.output d s.2.2
    have hrun : ∀ (H : toyDomain.H),
        runWithOracle H (B.U (toyDomain.keygen.run H)) (permOracleV pinnedOpY) B.ψ 1 =
        fun s => if s.1 = toyQuery ∧ s.2.1 = H toyQuery then A.ψ s.2.2 else 0 := by
      intro H
      funext ⟨x, y, w⟩
      dsimp only [runWithOracle, permOracleV, B]
      by_cases hx : x = toyQuery
      · subst hx
        have hsymm : (pinnedOpY (H toyQuery)).symm y = pinnedY0 ↔ y = H toyQuery := by
          rw [Equiv.symm_apply_eq, concreteOpY_y0]
        by_cases hy : y = H toyQuery
        · subst hy
          have h1 : (pinnedOpY (H toyQuery)).symm (H toyQuery) = pinnedY0 := hsymm.mpr rfl
          simp only [h1, and_self, ↓reduceIte]
        · have h0 : (pinnedOpY (H toyQuery)).symm y ≠ pinnedY0 := mt hsymm.mp hy
          simp only [hy, h0, and_false, ↓reduceIte]
      · simp only [hx, false_and, ↓reduceIte]
    refine ⟨B, out, ?_, ?_⟩
    · intro P
      unfold Machine.prob Machine.joint
      refine congrArg₂ (· * ·)
        (congrArg (1 / ·) (congrArg Nat.cast (congrArg (@Fintype.card _) (Subsingleton.elim _ _))))
        (Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun H _ => ?_)
      rw [hrun H]
      dsimp only [runWithOracle]
      exact (measProb_embed_eq toyQuery (H toyQuery)
        (fun w => P H (A.output (toyDomain.keygen.run H) w)) A.ψ).symm
    · unfold Machine.joint
      refine le_of_eq ?_
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun H _ => ?_)
      rw [hrun H]
      refine measProb_eq_zero_of_support fun s hs => ?_
      by_cases hhit : s.1 = toyQuery ∧ s.2.1 = H toyQuery
      · exfalso
        apply hs.2.2
        rw [hchild_iff]
        dsimp only [B, bucketOf]
        rw [hhit.2]
      · simp only [hhit, ↓reduceIte]
  exact ⟨parent, child, A₀, hno, hconf, hmenu, hamb, hlower, htight, hknow1⟩

/-- Concrete `m = 2` specialization: even with `NoChild = 0`, every zero-query
measured-output decoder incurs error `≥ 1/2`, while 1-query `ChildKnowledge` holds
with error `0`. -/
theorem conflict_two_bucket_half_barrier
    (vk₀ : Wire.Key) (rows₀ : Rows)
    (hMir : RecursionEntryMirrorLenient (keyDigest vk₀) (rowsDigest rows₀)) :
    ∃ (parent child : Statement toyDomain) (A₀ : Machine toyDomain 0),
      A₀.prob (NoChild parent child) = 0 ∧
      A₀.prob (Conflict parent child) = 1 ∧
      menuSize parent child = 2 ∧
      ambiguityFactor parent child = 1 / 2 ∧
      (∀ read : toyDomain.D → Attempt → Attempt,
        (1 / 2 : ℝ) ≤ A₀.prob (DecodeMiss parent child read)) ∧
      (∃ read : toyDomain.D → Attempt → Attempt,
        A₀.prob (DecodeMiss parent child read) = 1 / 2) ∧
      ChildKnowledge parent child 0 1 0 := by
  have hdvd : (2 : ℕ) ∣ 2 ^ 32 := ⟨2 ^ 31, by norm_num⟩
  have h := conflict_m_bucket_tight_barrier 2 le_rfl hdvd vk₀ rows₀ hMir
  norm_num at h
  exact h

end Counterexamples

/-! ## Section 5: Mechanical Axiom Audit Fences -/

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit.outerRec_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Circuit.outerRec_bound

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf_sound_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leaf_sound_concrete

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.one_hop_concrete_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_hop_concrete_sub_one

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_outer_compiledTrace_qrom_concrete

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_outer_compiledTrace_qrom_concrete_sub_one

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_tiling2_one_hop_qrom_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_outer_tiling2_one_hop_qrom_concrete

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_concrete_cover_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eight_hop_concrete_cover_sub_one

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_concrete_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_outer_ixvm_qrom_eight_concrete_sub_one

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.CoverChain.to_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CoverChain.to_chain

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_outer_ixvm_qrom_eight_cover

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit.lossFullCap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Circuit.lossFullCap_le

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit.outer_bound_fullCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Circuit.outer_bound_fullCap

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.leaf_sound_fullCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leaf_sound_fullCap

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.one_hop_fullCap_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_hop_fullCap_sub_one

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_outer_compiledTrace_qrom_fullCap

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_outer_compiledTrace_qrom_fullCap_sub_one

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapChain.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FullCapChain.sound

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapUniformChain.step_of_minimum_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FullCapUniformChain.step_of_minimum_cover

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.FullCapUniformChain.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FullCapUniformChain.bound

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_fullCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_outer_ixvm_qrom_fullCap

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_outer_ixvm_qrom_eight_fullCap

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_fullCap_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eight_hop_fullCap_sub_one

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_outer_ixvm_qrom_eight_fullCap_sub_one

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ambiguityFactor_eq_zero_iff

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.noChild_le_decodeMiss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms noChild_le_decodeMiss

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_eq_zero_of_menuSize_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conflict_eq_zero_of_menuSize_one

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_eq_noChild_of_menuSize_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeMiss_eq_noChild_of_menuSize_one

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.childKnowledge_iff_noChild_of_menuSize_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms childKnowledge_iff_noChild_of_menuSize_one

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.two_le_menuSize_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_le_menuSize_iff

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_ge_of_le_menuSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ambiguityFactor_ge_of_le_menuSize

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.half_le_ambiguityFactor_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms half_le_ambiguityFactor_of_two_le

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_ge_of_recovered_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decodeMiss_ge_of_recovered_le

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.batchClaimsFp_preambleOfRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batchClaimsFp_preambleOfRows

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.batchClaimsFp_mkTaggedAttempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batchClaimsFp_mkTaggedAttempt

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.mkTaggedAttempt_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mkTaggedAttempt_injective

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.constMachine_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constMachine_prob

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.classical_blake3_mirror_not_sufficient_for_childKnowledge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms classical_blake3_mirror_not_sufficient_for_childKnowledge

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_m_bucket_tight_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conflict_m_bucket_tight_barrier

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conflict_two_bucket_half_barrier

end
end Refine.EndToEnd.CompiledIxVMRecursiveQrom
