import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFullQrom

/-!
# Single-output composition in the typed shared QRO (IX-8)

Each machine outputs one proof. The only extraction hypothesis concerns an adjacent
pair of verifiers. It pays for knowledge of a matching accepted attempt under the
same oracle, including any discrepancy between the concrete in-circuit hash and
the typed oracle. It makes no assertion about the validity of the child's statement.
-/
set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMRecursiveQrom

open Aiur Aiur.Generic
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Pruned Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark (System BatchBounds)
open Ix.Cert.MultiStark Ix.Cert.MultiStarkRefinement
open Ix.Cert.ProgramBridge Ix.Cert.IxVMBridge Ix.Cert.Security
open IxCCAiur.IxVM.CompiledChain
open Refine.EndToEnd.CompiledIxVMQrom Refine.EndToEnd.CompiledIxVMOuterQrom
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.Outer

noncomputable section

abbrev Attempt := PAttemptPruned Goldilocks GoldilocksExt3 Digest
abbrev Rows := List (List Fp)

structure Domain where
  steps : ℕ
  chunks : ℕ
  rows : ℕ
  fields : ℕ
  slots : ℕ
  width : ℕ
  seed : Digest
  D : Type
  init : D
  keygen : OracleComp (fun _ : SharedSpongeQuery steps chunks rows =>
    PinnedSpongeAns fields slots width) D
  hfields : 32 ≤ fields
  hwidth : 32 ≤ width

abbrev Domain.X (G : Domain) := SharedSpongeQuery G.steps G.chunks G.rows
abbrev Domain.Y (G : Domain) := PinnedSpongeAns G.fields G.slots G.width
abbrev Domain.H (G : Domain) := G.X → G.Y
abbrev Domain.Space (G : Domain) (W : Type) := G.X × (G.Y × W)

structure Machine (G : Domain) (Q : ℕ) where
  W : Type
  [finite : Fintype W]
  U : G.D → ℕ → QState (G.Space W) → QState (G.Space W)
  unitary : ∀ d i, IsUnitary (U d i)
  ψ : QState (G.Space W)
  unit : IsUnitState ψ
  output : G.D → G.Space W → Attempt

variable {G : Domain} {Q : ℕ}

def Machine.prob (A : Machine G Q) (P : G.H → Attempt → Prop) : ℝ := by
  classical
  letI := A.finite
  exact (1 / (Fintype.card G.H : ℝ)) * ∑ H : G.H,
    measProb (fun a => P H (A.output (G.keygen.run H) a))
      (runWithOracle H (A.U (G.keygen.run H)) (permOracleV pinnedOpY) A.ψ Q)

theorem Machine.split (A : Machine G Q) (P R S : G.H → Attempt → Prop)
    (h : ∀ H a, P H a → R H a ∨ S H a) :
    A.prob P ≤ A.prob R + A.prob S := by
  classical
  let := A.finite
  unfold prob
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
    measProb_le_add_of_imp (fun _ => h H _) _) (by positivity)

structure Circuit (G : Domain) where
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  B : BatchBounds
  proj : G.D → Digest
  aux : ℕ
  nv : ℕ
  trace : fixedTraceOk sys T = true
  step : pinnedSpongeMaxSteps B.toBounds 32 ≤ G.steps
  chunk : pinnedSpongeChunkMax sys B.toBounds 3 32 ≤ G.chunks
  row : pinnedSpongeRowMax sys 3 3 ≤ G.rows
  cost : G.keygen.QueryBound (fixedRootQueries starkModel sys T + aux)
  root : ∀ H : G.H, proj (G.keygen.run H) =
    sharedFixedRootH G.seed sys T G.steps G.chunks G.rows H
  queries : B.toBounds.shards * shardQueriesPinnedSponge sys B.toBounds 32 ≤ nv

def Circuit.Fits (c : Circuit G) (q : ℕ) : Prop :=
  q + c.nv + 2 * fixedRootQueries starkModel c.sys c.T + c.aux ≤ 2 ^ 64

def Circuit.loss (c : Circuit G) (q : ℕ) : ℝ :=
  (7 / 8 : ℝ) * (((q + c.nv + 2 * fixedRootQueries starkModel c.sys c.T + c.aux : ℝ) / 2 ^ 64) ^ 2)

def Circuit.field (c : Circuit G) (p : Attempt) : Prop :=
  BatchStatementHoldsFieldBase starkModel c.sys c.T c.B p.batch.preamble

def Circuit.fail (c : Circuit G) (outer : Bool) (H : G.H) (p : Attempt) : Prop :=
  let d := c.proj (G.keygen.run H)
  batchPinnedPrunedSpongeAccepts G.seed starkModel (c.sys.withFixedCommit d) outer
    (sharedSpongeOracle G.steps G.chunks G.rows H) p = true ∧
  BatchCoveredPinned (c.sys.withFixedCommit d) c.B.toBounds p ∧
  BatchLogDegLE 23 p ∧ ¬ c.field p

private theorem prob_mono {S : Type} [Fintype S] {P R : S → Prop}
    {dp : DecidablePred P} {dr : DecidablePred R} {ψ : QState S}
    (h : ∀ a, P a → R a) : measProb P ψ ≤ measProb R ψ := measProb_mono h ψ

theorem Circuit.outer_bound (c : Circuit G) (A : Machine G Q)
    (shape : Ep1V6Tiling2SingleShape c.sys c.B) (slots : 59 ≤ G.slots) (fit : c.Fits Q) :
    A.prob (c.fail true) ≤ c.loss Q := by
  classical
  let := A.finite
  refine le_trans ?_ (ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared G.seed c.sys c.T c.B
    shape c.trace c.step c.chunk c.row G.keygen G.init c.proj c.aux c.cost c.root
    G.hfields slots G.hwidth A.unitary A.unit fit c.queries A.output)

  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
    prob_mono (fun _ h => h)) (by positivity)

/-- Each predecessor must carry precisely the rows whose byte encoding the
outer entry hashes. The VK hash binds the *child* key. -/
def keyDigest (vk : Wire.Key) := packDigest8V05 (AddressV05.blake3Pure (Wire.encodeKey vk))

def rowsDigest (rows : Rows) := packDigest8V05 (AddressV05.blake3Pure (Wire.encodeClaims
  (rows.map fun row => (row.map fun x => Goldilocks.ofNat x.val).toArray).toArray))

def Edge (base : Tiling2ExportBase) (vk : Wire.Key) (child parent : Rows) : Prop :=
  let a := keyDigest vk
  let b := rowsDigest child
  ∃ R : Tiling2RootSpec base,
    R.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry ∧
    R.args = [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] ∧
    parent = requestClaimRows base.S base.idOf R.root

/-- Public rows and serialized keys can depend on the shared classical
key generation output. In particular the parent binds the fixed commitment
used in the child acceptance experiment. -/
structure Statement (G : Domain) where
  vk : G.D → Wire.Key
  accept : G.H → Attempt → Prop
  rows : G.D → Rows

def leaf (c : Circuit G) (key : Wire.Key) (entry rowCap : ℕ) (d : Digest16) : Statement G where
  vk ds := Cryptix.CertiFRI.Stark.KeyChecks.keyWith key (c.proj ds)
  accept H p := QromAcceptedBatchSharedWithCap G.steps G.chunks G.rows rowCap G.seed key
    c.sys c.B H (c.proj (G.keygen.run H)) p ∧ BatchLogDegLE 23 p ∧
      Pinned.pinnedBuild key = some c.sys
  rows _ := [claimFp entry d]

def wrap (c : Circuit G) (key : Wire.Key) (rows : G.D → Rows) : Statement G where
  vk ds := Cryptix.CertiFRI.Stark.KeyChecks.keyWith key (c.proj ds)
  accept H p := QromAcceptedEp1OuterBatchShared G.steps G.chunks G.rows G.seed
    c.sys c.B H (c.proj (G.keygen.run H)) p ∧ BatchLogDegLE 23 p ∧
      Pinned.pinnedBuild key = some c.sys
  rows := rows

def Statement.accepted (s : Statement G) (H : G.H) (p : Attempt) : Prop :=
  s.accept H p ∧ batchClaimsFp p.batch.preamble = s.rows (G.keygen.run H)

def Sound (s : Statement G) (valid : Prop) (q : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Machine G q, A.prob (fun H p => s.accepted H p ∧ ¬ valid) ≤ ε

/-- The joint machine measures a single register. The first projection has
the original marginal. The second one is the extracted child's output.
The marginal includes the oracle and is required for every event. -/
def Machine.joint (B : Machine G Q) (out : G.D → G.Space B.W → Attempt)
    (P : G.H → Attempt → Attempt → Prop) : ℝ := by
  classical
  letI := B.finite
  exact (1 / (Fintype.card G.H : ℝ)) * ∑ H : G.H,
    measProb (fun a => P H (out (G.keygen.run H) a) (B.output (G.keygen.run H) a))
      (runWithOracle H (B.U (G.keygen.run H)) (permOracleV pinnedOpY) B.ψ Q)

/-- Local quantum knowledge assumption. Even for a true mirror, obtaining
a QRO-verifying child is a cryptographic assumption. The error must include
hash substitution and binding losses. No child soundness is assumed. -/
def ChildKnowledge (parent child : Statement G)
    (q q' : ℕ) (δ : ℝ) : Prop :=
  ∀ A : Machine G q, ∃ (B : Machine G q') (out : G.D → G.Space B.W → Attempt),
    (∀ P, A.prob P = B.joint out (fun H p _ => P H p)) ∧
    B.joint out (fun H p r => parent.accepted H p ∧
      RecursionEntryMirrorLenient (keyDigest (child.vk (G.keygen.run H)))
        (rowsDigest (child.rows (G.keygen.run H))) ∧
      ¬ child.accepted H r) ≤ δ

private theorem prob_union {S : Type} [Fintype S] {P R T : S → Prop}
    {dp : DecidablePred P} {dr : DecidablePred R} {dt : DecidablePred T} {ψ : QState S}
    (h : ∀ a, P a → R a ∨ T a) :
    measProb P ψ ≤ measProb R ψ + measProb T ψ := measProb_le_add_of_imp h ψ

theorem ChildKnowledge.transfer {parent child : Statement G}
    {q' : ℕ} {δ ε : ℝ} {valid : Prop}
    (know : ChildKnowledge parent child Q q' δ)
    (sound : Sound child valid q' ε) (A : Machine G Q) :
    A.prob (fun H p => parent.accepted H p ∧
      RecursionEntryMirrorLenient (keyDigest (child.vk (G.keygen.run H)))
        (rowsDigest (child.rows (G.keygen.run H))) ∧ ¬ valid) ≤ δ + ε := by
  classical
  obtain ⟨B, out, marginal, miss⟩ := know A
  let := B.finite
  rw [marginal]
  refine le_trans ?_ (add_le_add miss (sound B))
  unfold Machine.joint Machine.prob
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
    prob_union (fun a h => ?_)) (by positivity)
  by_cases hc : child.accepted H (B.output (G.keygen.run H) a)
  · exact .inr ⟨hc, h.2.2⟩
  · exact .inl ⟨h.1, h.2.1, hc⟩

structure Hop (c : Circuit G) where
  key : Wire.Key
  pinned : Pinned.pinnedBuild key = some c.sys
  shape : Ep1V6Tiling2SingleShape c.sys c.B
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

/-- A chain indexes the public targets and the query counts at both ends.
Each extension adds one verifier term and its own extraction error. -/
inductive Chain (start : Statement G) (budget : ℕ) :
    Statement G → ℕ → ℕ → ℝ → Prop
  | nil : Chain start budget start budget 0 0
  | step {child : Statement G} {c : Circuit G} {q q' k : ℕ} {ε δ : ℝ}
      (prev : Chain start budget child q' k ε)
      (hop : Hop c) (rows : G.D → Rows)
      (edge : ∀ ds, Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds))
      (fit : c.Fits q)
      (know : ChildKnowledge (wrap c hop.key rows) child q q' δ) :
      Chain start budget (wrap c hop.key rows) q (k+1) (c.loss q + (δ + ε))

theorem Chain.sound {start last : Statement G} {budget k : ℕ} {ε b : ℝ} {valid : Prop}
    (chain : Chain start budget last Q k ε) (h : Sound start valid budget b) :
    Sound last valid Q (ε + b) := by
  induction chain with
  | nil => simpa using h
  | @step child c q q' k ε δ _ hop rows edge fit know ih =>
    intro A
    rw [add_assoc, add_assoc]
    refine le_trans ?_ (add_le_add (c.outer_bound A hop.shape hop.slots fit)
      (know.transfer ih A))
    apply Machine.split
    rintro H p ⟨⟨⟨acc, deg⟩, eq⟩, bad⟩
    by_cases hf : c.field p
    · have mirror := outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase
        hop.link hop.prep hop.matchesPrep hop.source hop.find hop.name hop.retained
        (Cryptix.CertiFRI.Stark.System.admissible_sound hop.shape.hadm).1 hop.plain c.trace acc hf
      obtain ⟨R, hn, ha, hr⟩ := edge (G.keygen.run H)
      exact .inr ⟨⟨⟨acc, deg⟩, eq⟩, mirror _ _ R hn ha (eq.trans hr), bad⟩
    · exact .inl ⟨acc.1, acc.2.1, deg.1, hf⟩

/-- Only the terminal machine's proof is measured in the bad event. The digest
and claim chain are public inputs fixed before sampling the shared oracle.
The leaf budget includes all queries made during extraction. -/
theorem single_outer_ixvm_qrom (V : Type*) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {key : Wire.Key}
    {idx rowCap budget k : ℕ} {ε : ℝ} {args : Digest16 → List (SourceValue Fp)}
    (c : Circuit G) (L : ProgramLink source entry key c.sys c.T idx args (fun d => List.ofFn d))
    (prog : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry args L.cert)
    (unit : L.result = .tuple []) (fixed : c.sys.FixedOk)
    (plain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk c.sys = true)
    (shape : IxVm2p23_4096ShShape c.sys c.B)
    (slots : c.sys.fri.numQueries + 1 ≤ G.slots)
    (commit : c.sys.fri.commitPowBits ≤ G.width)
    (fit : c.Fits budget)
    (d : Digest16) {last : Statement G}
    (chain : Chain (leaf c key idx rowCap d) budget last Q (k+1) ε)
    (A : Machine G Q) :
    A.prob (fun H p => last.accepted H p ∧ ¬ IxVMCompiledConclusion V d) ≤
      ε + c.loss budget := by
  classical
  refine chain.sound (b := c.loss budget) (valid := IxVMCompiledConclusion V d) ?_ A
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
      prob_mono (fun _ h => h)) (by positivity)
  refine le_trans ?_ bound
  unfold Machine.prob
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => ?_) (by positivity)
  refine prob_mono ?_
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

/-- info: 'Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_outer_ixvm_qrom

end

end Refine.EndToEnd.CompiledIxVMRecursiveQrom
