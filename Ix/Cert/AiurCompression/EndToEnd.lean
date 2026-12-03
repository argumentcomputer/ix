import Ix.Cert.AiurCompression.StageBridge
import Ix.Cert.Compression.Bls12381.CurveMsm
import Ix.Cert.Compression.Bls12381.RecursiveKzg

/-! # End-to-End L3 BN254 Aiur Compression Soundness (Deferred-Output Model), Statement Uniqueness & Negative Controls

Proves the non-vacuous conditional composition theorem `aiur_compression_l3_bn254_sound`
for the **deferred-output** 4-stage L3 BN254 Aiur compression model, parameterized over free
source-program implicits (`wrapSrc`, `glSrc`, `narrowSrc`, `finalSrc`) and the execution-indexed
TCB gap bundle `Bn254AiurCompressionTcbGaps`:

```text
  Outer deferred-output `ix-aiur-scs-v1` PLONK model (`OuterRelation`: SCS + external 2-pair
                                                      BN254 `AiurScsPairingCheck` via `pairingHolds`)
    → Stage 4: `CompressFinalNarrow::verify_accumulator_v1` (`PlonkSharedTerminalWitness`)
    → Stage 3: `CompressNarrowFixed::step_v1` (`NarrowCompactStageWitness`)
    → Stage 2: `CompressGL::verify_root` (`Bn254GroupedWideStageWitness`)
    → Stage 1 (in `twoLayerWrap` mode): `CompressWrap::verify_root` (`GoldilocksWideStageWitness`)
    → Stage 0: `ix_aggr` root (`RootAggrCertified` tied directly to `rootClaimsBytes`)
```

**Superseded.** The extraction bridges of `Bn254AiurCompressionTcbGaps` state that every accepted
stage proof has a witness, which is false for any computationally sound but not perfectly
knowledge-sound argument; `aiur_compression_l3_bn254_sound` therefore describes the toy models of
`Consistency` only. The chain's soundness statement is
`IxCCAiur.Compression.RunChain.l3_run_chain_sound_bn254`.

**Terminal Status & Scope Honesty (post-`32a819797` / C-1):**
- `OuterRelation` and Stage 4 here model the **deferred-output**
  `CompressFinalNarrow::verify_accumulator_v1` external-pairing contract (18 output wires carrying
  two `affine-u80-v1` BN254 `G1` points, with the two-pair pairing equation supplied via
  `AiurScsOuterAccepted.pairingHolds`).
- Since `32a819797` (C-1), the shipped native Rust PLONK terminal
  (`crates/proof-compression/src/aiur_backend/stages/terminal.rs`) **refuses** deferred-output
  circuits (`check_bn254_native_outputs` rejects `scs.outputs != 0`, and `validate_terminal_entry`
  rejects `CompressFinalNarrow::verify_accumulator_v1` and `CompressFinal::verify_accumulator_v1`),
  defaulting instead to the self-contained `outputs == 0` entry `CompressFinal::verify_v1`
  (in-circuit `BN254Pairing::check_chunks`); neither `l3_verifier.rs` nor `IxL3PlonkVerifier.sol`
  performs an external pairing check on SCS outputs.
- In addition, `wrapSrc`, `glSrc`, `narrowSrc`, and `finalSrc` are free implicits of
  `aiur_compression_l3_bn254_sound` (not tied to `MultiStark`'s runtime key-embedding generators
  inside the theorem), and `sem`, `batchClaim`, and `claimsBindStmt` are caller-supplied
  parameters.

Key architectural properties proved for this model:
1. **Execution-indexed & non-vacuous:** every stage contract and extraction bridge in
   `Bn254AiurCompressionTcbGaps` is indexed by actual `EvalFn` executions and decodes Stage 4's
   18-word `affine-u80-v1` output and Stage 3's 4-word `KzgAccumulator::pack` output directly
   from each execution's returned `SourceValue`. Accumulator handoff (`prevAcc = acc₁`) is
   **proved** via `represents_field_tuple`, not assumed globally. Constructive satisfiability
   (inhabiting every hypothesis on a non-trivial pairing and compiled toy stage witnesses while
   proving `Bn254AiurEscape` false for every run) is proved in `Ix.Cert.AiurCompression.Consistency`.
2. **Real `StatementPolicy` support:** uniformly handles both the deployed two-layer
   `--aiur-stages` statement chain (`StatementPolicy.twoLayerWrap wp`, matching
   `WrapPolicy::statement_for`) and the single-layer fixed-wrapper policy
   (`StatementPolicy.singleLayerDirect`), proving root key pin binding from the public statement
   up to explicit BLAKE3 collisions.
3. **Exempt-SCC depth certificates:** all four stage witnesses use
   `Aiur.Optimized.Physical.Prepared.DepthCertified`.
4. **Constructive negative controls:** deterministic rejection of wrong root key pins, tampered
   statement words/limbs, non-canonical `affine-u80-v1` outputs, unpinned/tampered manifests,
   policy/stage/header tampering, dropped anchor checks under exact AST pins, and BLS12-381
   3-torsion injection (standalone arithmetic control).

Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
-/

namespace Ix.Cert.AiurCompression

open Aiur Aiur.Tiling Aiur.Plonk
open Ix.Cert.Compression.Foreign
open Ix.Cert.Compression.OuterRelation
open Ix.Cert.Compression.Bls12381.Field
open Ix.Cert.Compression.Bls12381.CurveMsm
open Ix.Cert.MultiStark
open Ix.Cert.Aggr

/-! ## 1. Helper: Vector Equality from Byte-List Equality -/

private theorem vector32_eq_of_list_eq {v₁ v₂ : Vector UInt8 32} (h : v₁.toList = v₂.toList) :
    v₁ = v₂ :=
  Vector.ext fun i hi => by
    have := congrArg (fun l => l[i]?) h
    simpa [Vector.getElem?_toList, hi] using this

/-! ## 2. Run-Indexed Cryptographic Escape Predicate -/

/-- The collision a Stage 2 (`CompressGL`) execution with inner key/claims bytes
`(innerKeyBytes, innerClaimsBytes)` would need to escape the statement binding under
`stmtPolicy`: its `"ix/compress-wrap/v1\0"` statement preimage collides with the preimage of the
statement the chain expects, or its claims bytes collide with the expected claims bytes. -/
def glStatementCollision (stmtPolicy : StatementPolicy) (rootKeyPin : Vector UInt8 32)
    (rootClaimsBytes innerKeyBytes innerClaimsBytes : List UInt8) : Prop :=
  match stmtPolicy with
  | .twoLayerWrap wp =>
    Blake3Collision
      (compressWrapPreimage (Blake3.Pure.digest innerKeyBytes).toList
        (Blake3.Pure.digest innerClaimsBytes).toList)
      (compressWrapPreimage wp.wrapKeyDigest.toList
        (Blake3.Pure.digest (wp.claimsBytes (rootStatementWords rootKeyPin rootClaimsBytes))).toList) ∨
    Blake3Collision innerClaimsBytes (wp.claimsBytes (rootStatementWords rootKeyPin rootClaimsBytes))
  | .singleLayerDirect =>
    Blake3Collision
      (compressWrapPreimage (Blake3.Pure.digest innerKeyBytes).toList
        (Blake3.Pure.digest innerClaimsBytes).toList)
      (compressWrapPreimage rootKeyPin.toList (Blake3.Pure.digest rootClaimsBytes).toList) ∨
    Blake3Collision innerClaimsBytes rootClaimsBytes

/-- The collision a Stage 1 (`CompressWrap`) execution with root key/claims bytes
`(rootKeyBytes', rootClaimsBytes')` would need to escape the root statement binding: its
statement preimage collides with the root statement preimage, or its claims bytes collide with
`rootClaimsBytes`. -/
def rootStatementCollision (rootKeyPin : Vector UInt8 32)
    (rootClaimsBytes rootKeyBytes' rootClaimsBytes' : List UInt8) : Prop :=
  Blake3Collision
    (compressWrapPreimage (Blake3.Pure.digest rootKeyBytes').toList
      (Blake3.Pure.digest rootClaimsBytes').toList)
    (compressWrapPreimage rootKeyPin.toList (Blake3.Pure.digest rootClaimsBytes).toList) ∨
  Blake3Collision rootClaimsBytes' rootClaimsBytes

section Run

variable {sha256 : List UInt8 → List UInt8} {manifest : StageManifest}
  {stmtPolicy : StatementPolicy} {rootClaimsBytes : List UInt8}
  {finalCfg : _root_.MultiStark.Final.Configuration} {finalHeaders : List NarrowClaimHeader}
  {bp : BilinearPairing} {vk : AiurScsVerifyingKey bp sha256}
  {packedCodec : Bn254PackedAccCodec bp} {stmtLow stmtHigh : Nat}
  {wrapSrc : Generic.Source _root_.MultiStark.F} {wrapEntries : List String}
  {glSrc : Generic.Source BN254Fr} {glEntries : List String}
  {narrowSrc : Generic.Source BN254Fr} {narrowEntries : List String}
  {finalSrc : Generic.Source BN254Fr} {finalEntries : List String}
  {sem : _root_.Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address K
    Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) →
    (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  {claimsBindStmt : List UInt8 →
    _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry → Prop}
  {ε : ℝ}

/-- A Stage 4 (`CompressFinalNarrow`) execution on `(stmtLow, stmtHigh)` whose returned value is
the tuple of outer output wires `outWords`, together with the values `gaps.FinalExecRel` assigns
to it. -/
structure Bn254FinalRun
    (gaps : Bn254AiurCompressionTcbGaps sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt ε)
    (outWords : List BN254Fr) where
  value : Aiur.SourceValue BN254Fr
  heap : Aiur.Heap BN254Fr
  policy : PackedPolicy
  w₂ : BN254Fr
  prevAcc : bp.G1 × bp.G1
  cur₂ : bp.G1 × bp.G1
  prevAccWords : List BN254Fr
  eval : Generic.SourceSemantics.EvalFn finalSrc.world compressFinalNarrowEntry
    (compressFinalArgs BN254Fr stmtLow stmtHigh) [] value heap
  rel : gaps.FinalExecRel stmtLow stmtHigh value heap policy w₂ prevAcc cur₂ prevAccWords
  value_eq : value = .tuple (outWords.map Aiur.Value.field)

/-- A Stage 3 (`CompressNarrowFixed`) execution on `(policyDigest, 1, glStmtWords)` whose
returned value is the tuple `accWords` (the packed accumulator Stage 4 consumed), together with
the values `gaps.NarrowExecRel` assigns to it. -/
structure Bn254NarrowRun
    (gaps : Bn254AiurCompressionTcbGaps sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt ε)
    (accWords : List BN254Fr) where
  value : Aiur.SourceValue BN254Fr
  heap : Aiur.Heap BN254Fr
  policy : PackedPolicy
  w₁ : BN254Fr
  cur₁ : bp.G1 × bp.G1
  eval : Generic.SourceSemantics.EvalFn narrowSrc.world compressNarrowFixedEntry
    (compressNarrowArgs BN254Fr finalCfg.policyDigest 1
      (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)) [] value heap
  rel : gaps.NarrowExecRel finalCfg.policyDigest
    (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)
    value heap policy w₁ cur₁
  value_eq : value = .tuple (accWords.map Aiur.Value.field)

/-- A Stage 2 (`CompressGL`) execution on `glStmtWords`, together with the inner key/claims
bytes `gaps.GlExecRel` assigns to it. -/
structure Bn254GlRun
    (gaps : Bn254AiurCompressionTcbGaps sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt ε) where
  value : Aiur.SourceValue BN254Fr
  heap : Aiur.Heap BN254Fr
  innerKeyBytes : List UInt8
  innerClaimsBytes : List UInt8
  eval : Generic.SourceSemantics.EvalFn glSrc.world MultiStark.CompressGL.entry
    (compressGLArgs BN254Fr (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes))
    [] value heap
  rel : gaps.GlExecRel (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)
    value heap innerKeyBytes innerClaimsBytes

/-- A Stage 1 (`CompressWrap`) execution on the root statement words, together with the root
key/claims bytes `gaps.WrapExecRel` assigns to it. -/
structure Bn254WrapRun
    (gaps : Bn254AiurCompressionTcbGaps sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt ε) where
  value : Aiur.SourceValue _root_.MultiStark.F
  heap : Aiur.Heap _root_.MultiStark.F
  keyBytes : List UInt8
  claimsBytes : List UInt8
  eval : Generic.SourceSemantics.EvalFn wrapSrc.world compressWrapEntry
    (compressWrapArgs (rootStatementWords manifest.rootKeyPin rootClaimsBytes)) [] value heap
  rel : gaps.WrapExecRel (rootStatementWords manifest.rootKeyPin rootClaimsBytes)
    value heap keyBytes claimsBytes

/-- **One run of the L3 BN254 chain behind an accepted outer witness `acc`:** the stage
executions extracted from `acc`, each present once the checks it depends on have passed:
- `final`: the Stage 4 execution whose output is `acc`'s output wires (when the proven SCS and
  pairing files are the pinned ones);
- `narrow`: the Stage 3 execution whose output is the accumulator Stage 4 consumed (when `cur₂`
  passes the pairing check);
- `gl`: a Stage 2 execution (when `cur₁` passes the pairing check);
- `wrap`: in two-layer mode, a Stage 1 execution (when Stage 2's inner key and claims are the
  wrap policy's).
`Bn254AiurRun.nonempty` shows every accepted `acc` has a run. -/
structure Bn254AiurRun
    (acc : AiurScsOuterAccepted vk stmtLow stmtHigh)
    (gaps : Bn254AiurCompressionTcbGaps sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt ε) where
  final : acc.provenScsBytes = vk.scsBytes → acc.provenPairingBytes = vk.pairingBytes →
    Bn254FinalRun gaps (vk.expectedSpec.outputWires.map acc.wireAssignment)
  narrow : ∀ hScs hPair,
    bn254DeferredVal bp vk.expectedSpec.anchors (final hScs hPair).cur₂ = 1 →
    Bn254NarrowRun gaps (final hScs hPair).prevAccWords
  gl : ∀ hScs hPair hCur₂,
    bn254DeferredVal bp vk.expectedSpec.anchors (narrow hScs hPair hCur₂).cur₁ = 1 →
    Bn254GlRun gaps
  wrap : ∀ wp : WrapPolicySpec, stmtPolicy = .twoLayerWrap wp → ∀ hScs hPair hCur₂ hCur₁,
    Blake3.Pure.digest (gl hScs hPair hCur₂ hCur₁).innerKeyBytes = wp.wrapKeyDigest →
    (gl hScs hPair hCur₂ hCur₁).innerClaimsBytes =
      wp.claimsBytes (rootStatementWords manifest.rootKeyPin rootClaimsBytes) →
    Bn254WrapRun gaps

/-- Every accepted outer witness has a run: the extraction bridges and semantic contracts of
`gaps` produce each stage execution once the checks it depends on have passed. -/
theorem Bn254AiurRun.nonempty
    (acc : AiurScsOuterAccepted vk stmtLow stmtHigh)
    (gaps : Bn254AiurCompressionTcbGaps sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt ε) :
    Nonempty (Bn254AiurRun acc gaps) := by
  have hCfgValid := validateFinalNarrowConfig_ok_spec gaps.finalCfg_validated
  have hPolCanon : CanonicalU32Digest8 finalCfg.policyDigest :=
    ⟨hCfgValid.policyDigest_len, hCfgValid.policyDigest_u32⟩
  have hGlCanon : CanonicalU32Digest8
      (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes) :=
    canonicalU32Digest8_terminalStatementWords stmtPolicy manifest.rootKeyPin rootClaimsBytes
  have hRootCanon : CanonicalU32Digest8 (rootStatementWords manifest.rootKeyPin rootClaimsBytes) :=
    canonicalU32Digest8_rootStatementWords manifest.rootKeyPin rootClaimsBytes
  have hUnpack : unpackLimbsToU32Words stmtLow stmtHigh =
      stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes := by
    have hLow : stmtLow = (stmtPolicy.terminalLimbs manifest.rootKeyPin rootClaimsBytes).1 :=
      congrArg Prod.fst gaps.public_statement_eq
    have hHigh : stmtHigh = (stmtPolicy.terminalLimbs manifest.rootKeyPin rootClaimsBytes).2 :=
      congrArg Prod.snd gaps.public_statement_eq
    rw [hLow, hHigh, stmtPolicy.unpack_terminalLimbs]
  have hFinal : acc.provenScsBytes = vk.scsBytes → acc.provenPairingBytes = vk.pairingBytes →
      Nonempty (Bn254FinalRun gaps (vk.expectedSpec.outputWires.map acc.wireAssignment)) := by
    intro hScs hPair
    obtain ⟨w₄, hRes₄⟩ :=
      gaps.outerToFinalScs acc.wireAssignment acc.commitOracle (acc.scsSat hScs hPair)
    obtain ⟨_, value₄, heap₄, hEval₄, hRep₄⟩ := w₄.eval_sound
    rw [hRes₄] at hRep₄
    obtain ⟨finalPolicy, w₂, prevAcc, cur₂, prevAccWords, hRel₄⟩ :=
      gaps.finalSemantic stmtLow stmtHigh value₄ heap₄ acc.stmtLow_lt acc.stmtHigh_lt hEval₄
    exact ⟨⟨value₄, heap₄, finalPolicy, w₂, prevAcc, cur₂, prevAccWords, hEval₄, hRel₄,
      DepthBridge.represents_field_tuple hRep₄⟩⟩
  have hNarrow : ∀ f : Bn254FinalRun gaps (vk.expectedSpec.outputWires.map acc.wireAssignment),
      bn254DeferredVal bp vk.expectedSpec.anchors f.cur₂ = 1 →
      Nonempty (Bn254NarrowRun gaps f.prevAccWords) := by
    intro f hCur
    obtain ⟨w₃, hRes₃⟩ := gaps.narrowKzgToTiling stmtLow stmtHigh f.value f.heap f.policy f.w₂
      f.prevAcc f.cur₂ f.prevAccWords acc.stmtLow_lt acc.stmtHigh_lt f.eval f.rel hCur
    obtain ⟨_, value₃, heap₃, hEval₃, hRep₃⟩ := w₃.eval_sound
    rw [hUnpack] at hEval₃
    rw [hRes₃] at hRep₃
    obtain ⟨narrowPolicy, w₁, cur₁, hRel₃⟩ :=
      gaps.narrowSemantic finalCfg.policyDigest _ value₃ heap₃ hPolCanon hGlCanon hEval₃
    exact ⟨⟨value₃, heap₃, narrowPolicy, w₁, cur₁, hEval₃, hRel₃,
      DepthBridge.represents_field_tuple hRep₃⟩⟩
  have hGl : ∀ {accWords : List BN254Fr} (n : Bn254NarrowRun gaps accWords),
      bn254DeferredVal bp vk.expectedSpec.anchors n.cur₁ = 1 → Nonempty (Bn254GlRun gaps) := by
    intro _ n hCur
    obtain ⟨w₂Stage⟩ :=
      gaps.glKzgToGroupedWide _ n.value n.heap n.policy n.w₁ n.cur₁ hGlCanon n.eval n.rel hCur
    obtain ⟨_, value₂, heap₂, hEval₂, _⟩ := w₂Stage.eval_sound
    obtain ⟨innerKeyBytes, innerClaimsBytes, hRel₂⟩ :=
      gaps.glSemantic _ value₂ heap₂ hGlCanon hEval₂
    exact ⟨⟨value₂, heap₂, innerKeyBytes, innerClaimsBytes, hEval₂, hRel₂⟩⟩
  have hWrap : ∀ wp : WrapPolicySpec, stmtPolicy = .twoLayerWrap wp → ∀ g : Bn254GlRun gaps,
      Blake3.Pure.digest g.innerKeyBytes = wp.wrapKeyDigest →
      g.innerClaimsBytes = wp.claimsBytes (rootStatementWords manifest.rootKeyPin rootClaimsBytes) →
      Nonempty (Bn254WrapRun gaps) := by
    intro wp hwp g hKey hClaims
    subst hwp
    obtain ⟨_, hGlAcc⟩ := gaps.glExecRel_spec _ g.value g.heap g.innerKeyBytes g.innerClaimsBytes
      hGlCanon g.eval g.rel
    rw [hClaims] at hGlAcc
    obtain ⟨w₁Stage⟩ := gaps.wrapFriToWideGoldilocks g.innerKeyBytes _ hRootCanon hKey hGlAcc
    obtain ⟨_, value₁, heap₁, hEval₁, _⟩ := w₁Stage.eval_sound
    obtain ⟨rootKeyBytes', rootClaimsBytes', hRel₁⟩ :=
      gaps.wrapSemantic _ value₁ heap₁ hRootCanon hEval₁
    exact ⟨⟨value₁, heap₁, rootKeyBytes', rootClaimsBytes', hEval₁, hRel₁⟩⟩
  exact ⟨{ final := fun hScs hPair => Classical.choice (hFinal hScs hPair)
           narrow := fun _ _ hCur => Classical.choice (hNarrow _ hCur)
           gl := fun _ _ _ hCur => Classical.choice (hGl _ hCur)
           wrap := fun wp hwp _ _ _ _ hKey hClaims => Classical.choice (hWrap wp hwp _ hKey hClaims) }⟩

/-- **Run-indexed cryptographic escape predicate** for the L3 BN254 Aiur compression chain:
every disjunct is a collision or a challenge hit on values of the run `run`:
1. SHA-256 collision between the proven SCS file bytes and the pinned SCS bytes;
2. SHA-256 collision between the proven pairing configuration bytes and the pinned bytes;
3. BLAKE3 collision between the run's Stage 4 `"IXAUKG01"` policy and `manifest.policy`;
4. BLAKE3 collision between the run's Stage 3 `"IXAUKG01"` policy and `manifest.policy`;
5. the run's Stage 2 inner key/claims bytes collide with the expected statement
   (`glStatementCollision`);
6. in two-layer mode, the run's Stage 1 root key/claims bytes collide with the root statement
   (`rootStatementCollision`);
7. the run's Stage 4 fold challenge `w₂` satisfied the folded pairing check while landing in an
   algebraic bad set of size `≤ 1` out of `bn254FrModulus`. -/
def Bn254AiurEscape
    {acc : AiurScsOuterAccepted vk stmtLow stmtHigh}
    {gaps : Bn254AiurCompressionTcbGaps sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt ε}
    (run : Bn254AiurRun acc gaps) : Prop :=
  Sha256Collision sha256 acc.provenScsBytes vk.scsBytes ∨
  Sha256Collision sha256 acc.provenPairingBytes vk.pairingBytes ∨
  (∃ hScs hPair, Blake3Collision (run.final hScs hPair).policy.encode manifest.policy.encode) ∨
  (∃ hScs hPair hCur₂,
    Blake3Collision (run.narrow hScs hPair hCur₂).policy.encode manifest.policy.encode) ∨
  (∃ hScs hPair hCur₂ hCur₁,
    glStatementCollision stmtPolicy manifest.rootKeyPin rootClaimsBytes
      (run.gl hScs hPair hCur₂ hCur₁).innerKeyBytes
      (run.gl hScs hPair hCur₂ hCur₁).innerClaimsBytes) ∨
  (∃ wp hwp hScs hPair hCur₂ hCur₁ hKey hClaims,
    rootStatementCollision manifest.rootKeyPin rootClaimsBytes
      (run.wrap wp hwp hScs hPair hCur₂ hCur₁ hKey hClaims).keyBytes
      (run.wrap wp hwp hScs hPair hCur₂ hCur₁ hKey hClaims).claimsBytes) ∨
  (∃ hScs hPair,
    bn254DeferredVal bp vk.expectedSpec.anchors
      (bn254FoldStep bp (run.final hScs hPair).w₂ (run.final hScs hPair).prevAcc
        (run.final hScs hPair).cur₂) = 1 ∧
    (Finset.univ.filter fun w' : BN254Fr =>
      bn254DeferredVal bp vk.expectedSpec.anchors
        (bn254FoldStep bp w' (run.final hScs hPair).prevAcc (run.final hScs hPair).cur₂) = 1).card
      ≤ 1)

end Run


/-- **Escape Predicate Is Provably False on Honest Non-Colliding Runs (`bn254AiurEscape_false_on_honest`):**
Proves that `Bn254AiurEscape run` holds for no run `run` whenever the outer SCS/pairing files
match the pinned bytes, executed stage policies equal `manifest.policy`, executed inner
keys/claims agree with the
public statement, and Stage 4's deferred operands pass honestly (or fail the folded check). -/
theorem bn254AiurEscape_false_on_honest
    {sha256 : List UInt8 → List UInt8}
    {manifest : StageManifest}
    {stmtPolicy : StatementPolicy}
    {rootClaimsBytes : List UInt8}
    {finalCfg : _root_.MultiStark.Final.Configuration}
    {finalHeaders : List NarrowClaimHeader}
    {bp : BilinearPairing}
    {vk : AiurScsVerifyingKey bp sha256}
    {packedCodec : Bn254PackedAccCodec bp}
    {stmtLow stmtHigh : Nat}
    {wrapSrc : Generic.Source _root_.MultiStark.F} {wrapEntries : List String}
    {glSrc : Generic.Source BN254Fr} {glEntries : List String}
    {narrowSrc : Generic.Source BN254Fr} {narrowEntries : List String}
    {finalSrc : Generic.Source BN254Fr} {finalEntries : List String}
    {sem : _root_.Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {claimsBindStmt : List UInt8 →
      _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {ε : ℝ}
    (acc : AiurScsOuterAccepted vk stmtLow stmtHigh)
    (gaps : Bn254AiurCompressionTcbGaps sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt ε)
    (hScs : acc.provenScsBytes = vk.scsBytes)
    (hPair : acc.provenPairingBytes = vk.pairingBytes)
    (hFinalHonest : ∀ value₄ heap₄ finalPolicy w₂ prevAcc cur₂ prevAccWords,
      Generic.SourceSemantics.EvalFn finalSrc.world compressFinalNarrowEntry
        (compressFinalArgs BN254Fr stmtLow stmtHigh) [] value₄ heap₄ →
      gaps.FinalExecRel stmtLow stmtHigh value₄ heap₄ finalPolicy w₂ prevAcc cur₂ prevAccWords →
      finalPolicy = manifest.policy ∧
      ((bn254DeferredVal bp vk.expectedSpec.anchors prevAcc = 1 ∧
        bn254DeferredVal bp vk.expectedSpec.anchors cur₂ = 1) ∨
       bn254DeferredVal bp vk.expectedSpec.anchors (bn254FoldStep bp w₂ prevAcc cur₂) ≠ 1))
    (hNarrowHonest : ∀ value₃ heap₃ narrowPolicy w₁ cur₁,
      Generic.SourceSemantics.EvalFn narrowSrc.world compressNarrowFixedEntry
        (compressNarrowArgs BN254Fr finalCfg.policyDigest 1
          (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)) [] value₃ heap₃ →
      gaps.NarrowExecRel finalCfg.policyDigest
        (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)
        value₃ heap₃ narrowPolicy w₁ cur₁ →
      narrowPolicy = manifest.policy)
    (hStmtHonest :
      match stmtPolicy with
      | .twoLayerWrap wp =>
        (∀ value₂ heap₂ innerKeyBytes innerClaimsBytes,
          Generic.SourceSemantics.EvalFn glSrc.world MultiStark.CompressGL.entry
            (compressGLArgs BN254Fr
              (wp.glStatementWords (rootStatementWords manifest.rootKeyPin rootClaimsBytes))) []
            value₂ heap₂ →
          gaps.GlExecRel
            (wp.glStatementWords (rootStatementWords manifest.rootKeyPin rootClaimsBytes))
            value₂ heap₂ innerKeyBytes innerClaimsBytes →
          Blake3.Pure.digest innerKeyBytes = wp.wrapKeyDigest ∧
          innerClaimsBytes = wp.claimsBytes (rootStatementWords manifest.rootKeyPin rootClaimsBytes)) ∧
        (∀ value₁ heap₁ rootKeyBytes' rootClaimsBytes',
          Generic.SourceSemantics.EvalFn wrapSrc.world compressWrapEntry
            (compressWrapArgs (rootStatementWords manifest.rootKeyPin rootClaimsBytes)) []
            value₁ heap₁ →
          gaps.WrapExecRel (rootStatementWords manifest.rootKeyPin rootClaimsBytes)
            value₁ heap₁ rootKeyBytes' rootClaimsBytes' →
          Blake3.Pure.digest rootKeyBytes' = manifest.rootKeyPin ∧
          rootClaimsBytes' = rootClaimsBytes)
      | .singleLayerDirect =>
        ∀ value₂ heap₂ innerKeyBytes innerClaimsBytes,
          Generic.SourceSemantics.EvalFn glSrc.world MultiStark.CompressGL.entry
            (compressGLArgs BN254Fr (rootStatementWords manifest.rootKeyPin rootClaimsBytes)) []
            value₂ heap₂ →
          gaps.GlExecRel (rootStatementWords manifest.rootKeyPin rootClaimsBytes)
            value₂ heap₂ innerKeyBytes innerClaimsBytes →
          Blake3.Pure.digest innerKeyBytes = manifest.rootKeyPin ∧
          innerClaimsBytes = rootClaimsBytes) :
    ∀ run : Bn254AiurRun acc gaps, ¬ Bn254AiurEscape run := by
  intro run
  rintro (hColScs | hColPair | ⟨hS, hP, hColPol4⟩ | ⟨hS, hP, hC2, hColPol3⟩ |
    ⟨hS, hP, hC2, hC1, hStmtCol⟩ | ⟨wp, hwp, hS, hP, hC2, hC1, hK, hCl, hRootCol⟩ |
    ⟨hS, hP, hFoldEq, hCard⟩)
  · exact hColScs.1 hScs
  · exact hColPair.1 hPair
  · exact hColPol4.1 (congrArg PackedPolicy.encode
      (hFinalHonest _ _ _ _ _ _ _ (run.final hS hP).eval (run.final hS hP).rel).1)
  · exact hColPol3.1 (congrArg PackedPolicy.encode
      (hNarrowHonest _ _ _ _ _ (run.narrow hS hP hC2).eval (run.narrow hS hP hC2).rel))
  · have hEv2 := (run.gl hS hP hC2 hC1).eval
    have hRel2 := (run.gl hS hP hC2 hC1).rel
    revert hStmtCol hEv2 hRel2
    generalize (run.gl hS hP hC2 hC1).innerKeyBytes = ik
    generalize (run.gl hS hP hC2 hC1).innerClaimsBytes = ic
    generalize (run.gl hS hP hC2 hC1).value = v2
    generalize (run.gl hS hP hC2 hC1).heap = h2
    intro hStmtCol hEv2 hRel2
    cases stmtPolicy with
    | twoLayerWrap wp =>
      rcases hStmtCol with hColPre | hColCl
      · obtain ⟨hk, hc⟩ := hStmtHonest.1 _ _ _ _ hEv2 hRel2
        exact hColPre.1 (by rw [hk, hc])
      · exact hColCl.1 (hStmtHonest.1 _ _ _ _ hEv2 hRel2).2
    | singleLayerDirect =>
      rcases hStmtCol with hColPre | hColCl
      · obtain ⟨hk, hc⟩ := hStmtHonest _ _ _ _ hEv2 hRel2
        exact hColPre.1 (by rw [hk, hc])
      · exact hColCl.1 (hStmtHonest _ _ _ _ hEv2 hRel2).2
  · have hEv1 := (run.wrap wp hwp hS hP hC2 hC1 hK hCl).eval
    have hRel1 := (run.wrap wp hwp hS hP hC2 hC1 hK hCl).rel
    revert hRootCol hEv1 hRel1
    generalize (run.wrap wp hwp hS hP hC2 hC1 hK hCl).keyBytes = rk
    generalize (run.wrap wp hwp hS hP hC2 hC1 hK hCl).claimsBytes = rc
    generalize (run.wrap wp hwp hS hP hC2 hC1 hK hCl).value = v1
    generalize (run.wrap wp hwp hS hP hC2 hC1 hK hCl).heap = h1
    intro hRootCol hEv1 hRel1
    subst hwp
    rcases hRootCol with hColPre | hColCl
    · obtain ⟨hk, hc⟩ := hStmtHonest.2 _ _ _ _ hEv1 hRel1
      exact hColPre.1 (by rw [hk, hc])
    · exact hColCl.1 (hStmtHonest.2 _ _ _ _ hEv1 hRel1).2
  · have hHon := (hFinalHonest _ _ _ _ _ _ _ (run.final hS hP).eval (run.final hS hP).rel).2
    revert hFoldEq hCard hHon
    generalize (run.final hS hP).w₂ = w2
    generalize (run.final hS hP).prevAcc = prevAcc
    generalize (run.final hS hP).cur₂ = cur2
    intro hFoldEq hCard hHon
    rcases hHon with ⟨hPrev, hCur2⟩ | hNe
    · have hmem : ∀ w' : BN254Fr, w' ∈ Finset.univ.filter fun w' : BN254Fr =>
          bn254DeferredVal bp vk.expectedSpec.anchors (bn254FoldStep bp w' prevAcc cur2) = 1 := by
        intro w'
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [bn254DeferredVal_foldStep, hPrev, hCur2, one_pow, mul_one]⟩
      exact zero_ne_one (Finset.card_le_one.mp hCard 0 (hmem 0) 1 (hmem 1))
    · exact hNe hFoldEq

/-! ## 3. Headline End-to-End Composition Theorem (`aiur_compression_l3_bn254_sound`) -/

/-- **Conditional End-to-End Soundness of the Deferred-Output L3 BN254 Aiur Compression Model
(`aiur_compression_l3_bn254_sound`):**

Given an accepted deferred-output `ix-aiur-scs-v1` outer witness `acc` on `(stmtLow, stmtHigh)`
(whose `pairingHolds` field models an external two-pair BN254 pairing check on Stage 4's 18
`affine-u80-v1` outputs; note that shipped `stages/terminal.rs` currently refuses `scs.outputs != 0`
and defaults to self-contained `CompressFinal::verify_v1`) and the execution-indexed bridge bundle
`gaps` (over free source-program implicits `wrapSrc`, `glSrc`, `narrowSrc`, `finalSrc` and
`stmtPolicy : StatementPolicy`, supporting both the deployed two-layer `WrapPolicy::statement_for` /
`IxL3PlonkVerifier.sol` statement chain and a single-layer direct fixed-wrapper chain):

For every run `run` of the chain behind `acc` (`Bn254AiurRun`, which exists by
`Bn254AiurRun.nonempty`), EITHER an escape event occurred on that run's values
(`Bn254AiurEscape run`: a SHA-256 collision between the proven and pinned SCS/pairing files, a
BLAKE3 collision between the run's policy/statement/claims bytes and the pinned or expected
ones, or the run's Stage 4 folding challenge `w₂` in a bad set of cardinality `≤ 1` out of
`bn254FrModulus`), OR:
1. Export-time narrow configuration `finalCfg` / `finalHeaders` is valid (`FinalNarrowConfigValid`)
   and all stage pairing anchors match `manifest.outerPairingAnchors`;
2. Stage 4 (`CompressFinalNarrow`) executed on `(stmtLow, stmtHigh)` with `finalPolicy = manifest.policy`,
   its decoded 18-word `affine-u80-v1` output matched `bn254FoldStep bp w₂ prevAcc cur₂`, and BOTH
   `cur₂` and `prevAcc` individually pass the BN254 pairing check (`= 1`);
3. Stage 3 (`CompressNarrowFixed`) executed on `(policyDigest, 1, glStmtWords)` with
   `narrowPolicy = manifest.policy`, its decoded 4-word packed accumulator **equals `prevAcc`**
   (`prevAcc = bn254FoldStep bp w₁ (0, 0) cur₁`, proved via `represents_field_tuple`), and `cur₁`
   passes the BN254 pairing check (`= 1`);
4. Stage 2 (`CompressGL`) executed on `glStmtWords` (and in `twoLayerWrap` mode, Stage 1
   `CompressWrap` also executed on `rootStatementWords manifest.rootKeyPin rootClaimsBytes`); and
5. Stage 0 (`ix_aggr`) is certified (`RootAggrCertified`) for `rootClaimsBytes` under
   `manifest.rootKeyPin`, tying `rootStmt` directly to `rootClaimsBytes` via `claimsBindStmt`.

**Superseded; not a soundness statement for the deployed system.** The bundle
`Bn254AiurCompressionTcbGaps` contains fields (`outerToFinalScs`, `narrowKzgToTiling`,
`glKzgToGroupedWide`, `wrapFriToWideGoldilocks`, `rootFriToAggr`) stating that every accepted
proof of a stage has a witness. Those hypotheses are false for any computationally sound but not
perfectly knowledge-sound argument, which every deployed stage argument is: such an argument has
accepted proofs of false statements, found only by infeasible computation
(`IxCCAiur.Compression.ChainAudit.perfectExtraction_false_of_computationally_sound`). The theorem
is kept as a statement about the toy models of `Ix.Cert.AiurCompression.Consistency` only. The
soundness statement of the chain is `IxCCAiur.Compression.RunChain.l3_run_chain_sound_bn254`. -/
theorem aiur_compression_l3_bn254_sound
    {sha256 : List UInt8 → List UInt8}
    {manifest : StageManifest}
    {stmtPolicy : StatementPolicy}
    {rootClaimsBytes : List UInt8}
    {finalCfg : _root_.MultiStark.Final.Configuration}
    {finalHeaders : List NarrowClaimHeader}
    {bp : BilinearPairing}
    {vk : AiurScsVerifyingKey bp sha256}
    {packedCodec : Bn254PackedAccCodec bp}
    {stmtLow stmtHigh : Nat}
    {wrapSrc : Generic.Source _root_.MultiStark.F} {wrapEntries : List String}
    {glSrc : Generic.Source BN254Fr} {glEntries : List String}
    {narrowSrc : Generic.Source BN254Fr} {narrowEntries : List String}
    {finalSrc : Generic.Source BN254Fr} {finalEntries : List String}
    {sem : _root_.Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {claimsBindStmt : List UInt8 →
      _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {ε : ℝ}
    (acc : AiurScsOuterAccepted vk stmtLow stmtHigh)
    (gaps : Bn254AiurCompressionTcbGaps sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt ε)
    (run : Bn254AiurRun acc gaps) :
    Bn254AiurEscape run ∨
      (FinalNarrowConfigValid finalCfg finalHeaders ∧
       manifest.glKeyAnchors = manifest.outerPairingAnchors ∧
       manifest.narrowKeyAnchors = manifest.outerPairingAnchors ∧
       manifest.finalAnchors = manifest.outerPairingAnchors ∧
       ∃ value₄ heap₄ finalPolicy w₂ prevAcc cur₂ prevAccWords,
         Generic.SourceSemantics.EvalFn finalSrc.world compressFinalNarrowEntry
           (compressFinalArgs BN254Fr stmtLow stmtHigh) [] value₄ heap₄ ∧
         gaps.FinalExecRel stmtLow stmtHigh value₄ heap₄ finalPolicy w₂ prevAcc cur₂ prevAccWords ∧
         finalPolicy = manifest.policy ∧
         bn254DeferredVal bp vk.expectedSpec.anchors cur₂ = 1 ∧
         bn254DeferredVal bp vk.expectedSpec.anchors prevAcc = 1 ∧
         ∃ value₃ heap₃ narrowPolicy w₁ cur₁,
           Generic.SourceSemantics.EvalFn narrowSrc.world compressNarrowFixedEntry
             (compressNarrowArgs BN254Fr finalCfg.policyDigest 1
               (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)) []
             value₃ heap₃ ∧
           gaps.NarrowExecRel finalCfg.policyDigest
             (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)
             value₃ heap₃ narrowPolicy w₁ cur₁ ∧
           narrowPolicy = manifest.policy ∧
           prevAcc = bn254FoldStep bp w₁ (0, 0) cur₁ ∧
           bn254DeferredVal bp vk.expectedSpec.anchors cur₁ = 1 ∧
           (∃ value₂ heap₂,
             Generic.SourceSemantics.EvalFn glSrc.world MultiStark.CompressGL.entry
               (compressGLArgs BN254Fr
                 (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)) []
               value₂ heap₂) ∧
           (match stmtPolicy with
            | .twoLayerWrap _ =>
              ∃ value₁ heap₁,
                Generic.SourceSemantics.EvalFn wrapSrc.world compressWrapEntry
                  (compressWrapArgs (rootStatementWords manifest.rootKeyPin rootClaimsBytes)) []
                  value₁ heap₁
            | .singleLayerDirect => True) ∧
           ∃ (rootKeyBytes : List UInt8)
             (rootStmt : _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
               Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
             (t : AcceptedAggrTree sem batchClaim rootStmt)
             (nodeProbs : List ℝ),
             RootAggrCertified manifest.rootKeyPin rootKeyBytes rootClaimsBytes claimsBindStmt
               rootStmt t nodeProbs ε) := by
  -- Step 1: Outer `ix-aiur-scs-v1` soundness
  rcases aiur_scs_outer_sound acc with hColScs | hColPair | ⟨_, _, _, d0, d1, hDecOuter, hPairOuter⟩
  · exact Or.inl (Or.inl hColScs)
  · exact Or.inl (Or.inr (Or.inl hColPair))
  by_cases hScs : acc.provenScsBytes = vk.scsBytes
  swap
  · exact Or.inl (Or.inl ⟨hScs, acc.provenScs_pin.trans vk.scs_pin_ok.symm⟩)
  by_cases hPair : acc.provenPairingBytes = vk.pairingBytes
  swap
  · exact Or.inl (Or.inr (Or.inl ⟨hPair, acc.provenPairing_pin.trans vk.pairing_pin_ok.symm⟩))
  -- Step 2: the run's Stage 4 (`CompressFinalNarrow`) execution & 18-word output decoding
  have hCfgValid := validateFinalNarrowConfig_ok_spec gaps.finalCfg_validated
  have hChain := manifestPinned_chain_integrity gaps.manifest_pinned
  rcases hf : run.final hScs hPair with
    ⟨value₄, heap₄, finalPolicy, w₂, prevAcc, cur₂, prevAccWords, hEval₄, hRel₄, hVal₄⟩
  have hDecVal₄ : decodeFinalSourceValue vk.expectedSpec.affineCodec value₄ = some (d0, d1) := by
    rw [hVal₄, decodeFinalSourceValue_fieldTuple, hDecOuter]
  -- Step 3: Stage 4 semantic contract, policy digest check, and deferred fold soundness
  obtain ⟨hPolWf₄, hPolDig₄, _, _, hDecPrev, hDecFold₄⟩ :=
    gaps.finalExecRel_spec stmtLow stmtHigh value₄ heap₄ finalPolicy w₂ prevAcc cur₂ prevAccWords
      acc.stmtLow_lt acc.stmtHigh_lt hEval₄ hRel₄
  have hPolWordsEq₄ : packBytes32ToU32Words finalPolicy.digest.toList =
      packBytes32ToU32Words manifest.policy.digest.toList := by
    rw [← hPolDig₄, gaps.finalCfg_matches_manifest.1, gaps.manifest_pinned.final_binds_policy]
  have hPolDigEq₄ : finalPolicy.digest = manifest.policy.digest :=
    vector32_eq_of_list_eq (packBytes32ToU32Words_injective (by simp) (by simp) hPolWordsEq₄)
  rcases packedPolicy_digest_binds_or_collision hPolWf₄ gaps.manifest_pinned.policy_wf hPolDigEq₄ with
    hColPol₄ | hPolEq₄
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hScs, hPair, by rw [hf]; exact hColPol₄⟩)))
  have hPairEq : (d0, d1) = bn254FoldStep bp w₂ prevAcc cur₂ :=
    Option.some.inj (hDecVal₄.symm.trans hDecFold₄)
  have hFoldOne : bn254DeferredVal bp vk.expectedSpec.anchors (bn254FoldStep bp w₂ prevAcc cur₂) = 1 :=
    hPairEq ▸ hPairOuter
  rcases bn254_foldStep_sound bp vk.expectedSpec.anchors w₂ prevAcc cur₂ hFoldOne with
    ⟨hCur2One, hPrevOne⟩ | hBadW2
  · -- Step 4: the run's Stage 3 (`CompressNarrowFixed`) execution & 4-word output decoding
    set glStmtWords := stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes
    have hPolCanon : CanonicalU32Digest8 finalCfg.policyDigest :=
      ⟨hCfgValid.policyDigest_len, hCfgValid.policyDigest_u32⟩
    have hGlCanon : CanonicalU32Digest8 glStmtWords :=
      canonicalU32Digest8_terminalStatementWords stmtPolicy manifest.rootKeyPin rootClaimsBytes
    have hCur2' : bn254DeferredVal bp vk.expectedSpec.anchors (run.final hScs hPair).cur₂ = 1 := by
      rw [hf]; exact hCur2One
    rcases hn : run.narrow hScs hPair hCur2' with
      ⟨value₃, heap₃, narrowPolicy, w₁, cur₁, hEval₃, hRel₃, hVal₃⟩
    simp only [hf] at hVal₃
    have hDecVal₃ : decodeNarrowSourceValue packedCodec value₃ = some prevAcc := by
      rw [hVal₃, decodeNarrowSourceValue_fieldTuple, hDecPrev]
    -- Step 5: Stage 3 semantic contract, policy check, PROVED `prevAcc = acc₁`, and `cur₁` check
    obtain ⟨hPolWf₃, hPolDig₃, _, _, hDecFold₃⟩ :=
      gaps.narrowExecRel_spec finalCfg.policyDigest glStmtWords value₃ heap₃ narrowPolicy w₁ cur₁
        hPolCanon hGlCanon hEval₃ hRel₃
    have hPolWordsEq₃ : packBytes32ToU32Words narrowPolicy.digest.toList =
        packBytes32ToU32Words manifest.policy.digest.toList := by
      rw [← hPolDig₃, gaps.finalCfg_matches_manifest.1, gaps.manifest_pinned.final_binds_policy]
    have hPolDigEq₃ : narrowPolicy.digest = manifest.policy.digest :=
      vector32_eq_of_list_eq (packBytes32ToU32Words_injective (by simp) (by simp) hPolWordsEq₃)
    rcases packedPolicy_digest_binds_or_collision hPolWf₃ gaps.manifest_pinned.policy_wf hPolDigEq₃ with
      hColPol₃ | hPolEq₃
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hScs, hPair, hCur2', by rw [hn]; exact hColPol₃⟩))))
    have hPrevEqAcc1 : prevAcc = bn254FoldStep bp w₁ (0, 0) cur₁ :=
      Option.some.inj (hDecVal₃.symm.trans hDecFold₃)
    have hCur1One : bn254DeferredVal bp vk.expectedSpec.anchors cur₁ = 1 := by
      have h1 := hPrevOne
      rw [hPrevEqAcc1, bn254DeferredVal_foldStep, bn254DeferredVal_zero, one_pow, mul_one] at h1
      exact h1
    -- Step 6: the run's Stage 2 (`CompressGL`) execution
    have hCur1' : bn254DeferredVal bp vk.expectedSpec.anchors
        (run.narrow hScs hPair hCur2').cur₁ = 1 := by
      rw [hn]; exact hCur1One
    rcases hg : run.gl hScs hPair hCur2' hCur1' with
      ⟨value₂, heap₂, innerKeyBytes, innerClaimsBytes, hEval₂, hRel₂⟩
    obtain ⟨hGlStmtEq, hGlAcc⟩ :=
      gaps.glExecRel_spec glStmtWords value₂ heap₂ innerKeyBytes innerClaimsBytes
        hGlCanon hEval₂ hRel₂
    -- Step 7: Branch cleanly on `stmtPolicy` (two-layer `WrapPolicy` vs single-layer direct)
    have hFinish :
        ∀ (hStage1 : match stmtPolicy with
            | .twoLayerWrap _ =>
              ∃ value₁ heap₁,
                Generic.SourceSemantics.EvalFn wrapSrc.world compressWrapEntry
                  (compressWrapArgs (rootStatementWords manifest.rootKeyPin rootClaimsBytes)) []
                  value₁ heap₁
            | .singleLayerDirect => True)
          (rootKeyBytes : List UInt8),
          Blake3.Pure.digest rootKeyBytes = manifest.rootKeyPin →
          gaps.RootFriAccepted rootKeyBytes rootClaimsBytes →
          ∃ (rootKeyBytes' : List UInt8)
            (rootStmt : _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
              Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
            (t : AcceptedAggrTree sem batchClaim rootStmt)
            (nodeProbs : List ℝ),
            RootAggrCertified manifest.rootKeyPin rootKeyBytes' rootClaimsBytes claimsBindStmt
              rootStmt t nodeProbs ε := by
      intro _ rootKeyBytes hRkPin hRkAcc
      obtain ⟨rootStmt, t, nodeProbs, hBind, hLenP, hBoundP⟩ :=
        gaps.rootFriToAggr rootKeyBytes hRkPin hRkAcc
      obtain ⟨hDeriv, hChildOk⟩ := acceptedAggrTree_refines_derivation19 t
      have hErr : nodeProbs.sum ≤ (t.verificationCount : ℝ) * ε := by
        rw [← hLenP]
        exact tree_rom_error_bound nodeProbs hBoundP
      exact ⟨rootKeyBytes, rootStmt, t, nodeProbs,
        ⟨hRkPin, hBind, hErr, _root_.Aggr.aggrDerivation19_invariant hDeriv, hChildOk⟩⟩
    cases stmtPolicy with
    | singleLayerDirect =>
      simp only [glStmtWords, StatementPolicy.terminalStatementWords,
        StatementPolicy.glStatementWords, rootStatementWords] at hGlStmtEq
      have hDigList :
          (compressWrapStatementDigest (Blake3.Pure.digest innerKeyBytes).toList
            (Blake3.Pure.digest innerClaimsBytes).toList).toList =
          (rootStatementDigest manifest.rootKeyPin rootClaimsBytes).toList :=
        packBytes32ToU32Words_injective (by simp) (by simp) hGlStmtEq.symm
      have hDig := vector32_eq_of_list_eq hDigList
      rcases compressWrap_statement_binds_root_or_collision (by simp) (by simp) hDig with
        hColPre | ⟨hKeyList, hClDigList⟩
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hScs, hPair, hCur2', hCur1', by rw [hg]; exact Or.inl hColPre⟩)))))
      · have hRkPin : Blake3.Pure.digest innerKeyBytes = manifest.rootKeyPin :=
          vector32_eq_of_list_eq hKeyList
        have hClDig : Blake3.Pure.digest innerClaimsBytes = Blake3.Pure.digest rootClaimsBytes :=
          vector32_eq_of_list_eq hClDigList
        by_cases hClEq : innerClaimsBytes = rootClaimsBytes
        · rw [hClEq] at hGlAcc
          exact Or.inr ⟨hCfgValid, hChain.1, hChain.2.1, hChain.2.2.1,
            value₄, heap₄, finalPolicy, w₂, prevAcc, cur₂, prevAccWords,
            hEval₄, hRel₄, hPolEq₄, hCur2One, hPrevOne,
            value₃, heap₃, narrowPolicy, w₁, cur₁,
            hEval₃, hRel₃, hPolEq₃, hPrevEqAcc1, hCur1One,
            ⟨value₂, heap₂, hEval₂⟩, trivial,
            hFinish trivial innerKeyBytes hRkPin hGlAcc⟩
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hScs, hPair, hCur2', hCur1', by rw [hg]; exact Or.inr ⟨hClEq, hClDig⟩⟩)))))
    | twoLayerWrap wp =>
      set rootWords := rootStatementWords manifest.rootKeyPin rootClaimsBytes
      simp only [glStmtWords, StatementPolicy.terminalStatementWords,
        StatementPolicy.glStatementWords, WrapPolicySpec.glStatementWords] at hGlStmtEq
      have hOuterDigList :
          (compressWrapStatementDigest (Blake3.Pure.digest innerKeyBytes).toList
            (Blake3.Pure.digest innerClaimsBytes).toList).toList =
          (wp.glStatementDigest rootWords).toList :=
        packBytes32ToU32Words_injective (by simp) (by simp) hGlStmtEq.symm
      have hOuterDig := vector32_eq_of_list_eq hOuterDigList
      rcases compressWrap_statement_binds_root_or_collision (by simp) (by simp) hOuterDig with
        hColOuterPre | ⟨hWkList, hWcDigList⟩
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hScs, hPair, hCur2', hCur1', by rw [hg]; exact Or.inl hColOuterPre⟩)))))
      · have hWkPin : Blake3.Pure.digest innerKeyBytes = wp.wrapKeyDigest :=
          vector32_eq_of_list_eq hWkList
        have hWcDig : Blake3.Pure.digest innerClaimsBytes =
            Blake3.Pure.digest (wp.claimsBytes rootWords) :=
          vector32_eq_of_list_eq hWcDigList
        by_cases hWcEq : innerClaimsBytes = wp.claimsBytes rootWords
        · rw [hWcEq] at hGlAcc
          have hKey' : Blake3.Pure.digest (run.gl hScs hPair hCur2' hCur1').innerKeyBytes =
              wp.wrapKeyDigest := by
            rw [hg]; exact hWkPin
          have hClaims' : (run.gl hScs hPair hCur2' hCur1').innerClaimsBytes =
              wp.claimsBytes rootWords := by
            rw [hg]; exact hWcEq
          rcases hw : run.wrap wp rfl hScs hPair hCur2' hCur1' hKey' hClaims' with
            ⟨value₁, heap₁, rootKeyBytes', rootClaimsBytes', hEval₁, hRel₁⟩
          have hRootCanon : CanonicalU32Digest8 rootWords :=
            canonicalU32Digest8_rootStatementWords manifest.rootKeyPin rootClaimsBytes
          obtain ⟨hWrapStmtEq, hRootAcc⟩ :=
            gaps.wrapExecRel_spec rootWords value₁ heap₁ rootKeyBytes' rootClaimsBytes'
              hRootCanon hEval₁ hRel₁
          simp only [rootWords, rootStatementWords] at hWrapStmtEq
          have hInnerDigList :
              (compressWrapStatementDigest (Blake3.Pure.digest rootKeyBytes').toList
                (Blake3.Pure.digest rootClaimsBytes').toList).toList =
              (rootStatementDigest manifest.rootKeyPin rootClaimsBytes).toList :=
            packBytes32ToU32Words_injective (by simp) (by simp) hWrapStmtEq.symm
          have hInnerDig := vector32_eq_of_list_eq hInnerDigList
          rcases compressWrap_statement_binds_root_or_collision (by simp) (by simp) hInnerDig with
            hColInnerPre | ⟨hRkList, hRcDigList⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨wp, rfl, hScs, hPair, hCur2', hCur1', hKey', hClaims',
                by rw [hw]; exact Or.inl hColInnerPre⟩))))))
          · have hRkPin : Blake3.Pure.digest rootKeyBytes' = manifest.rootKeyPin :=
              vector32_eq_of_list_eq hRkList
            have hRcDig : Blake3.Pure.digest rootClaimsBytes' = Blake3.Pure.digest rootClaimsBytes :=
              vector32_eq_of_list_eq hRcDigList
            by_cases hRcEq : rootClaimsBytes' = rootClaimsBytes
            · rw [hRcEq] at hRootAcc
              exact Or.inr ⟨hCfgValid, hChain.1, hChain.2.1, hChain.2.2.1,
                value₄, heap₄, finalPolicy, w₂, prevAcc, cur₂, prevAccWords,
                hEval₄, hRel₄, hPolEq₄, hCur2One, hPrevOne,
                value₃, heap₃, narrowPolicy, w₁, cur₁,
                hEval₃, hRel₃, hPolEq₃, hPrevEqAcc1, hCur1One,
                ⟨value₂, heap₂, hEval₂⟩, ⟨value₁, heap₁, hEval₁⟩,
                hFinish ⟨value₁, heap₁, hEval₁⟩ rootKeyBytes' hRkPin hRootAcc⟩
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨wp, rfl, hScs, hPair, hCur2', hCur1', hKey', hClaims',
                  by rw [hw]; exact Or.inr ⟨hRcEq, hRcDig⟩⟩))))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hScs, hPair, hCur2', hCur1', by rw [hg]; exact Or.inr ⟨hWcEq, hWcDig⟩⟩)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hScs, hPair, by rw [hf]; exact hBadW2⟩))))))

/-! ## 4. Cross-Pipeline Statement-Binding Uniqueness (`StatementPolicy`) -/

/-- **Statement-Chain Uniqueness (`aiur_compression_statement_binding_unique`):**
For both the deployed two-layer `--aiur-stages` policy (`StatementPolicy.twoLayerWrap wp`) and
the single-layer fixed-wrapper policy (`StatementPolicy.singleLayerDirect`), any two
`AiurStageStatementChain`s of the same policy kind whose outer public statement limbs agree in
`BN254Fr` (or `BLS12381Fr`) MUST certify the exact same `(pol, rootKeyPin, rootKeyBytes,
rootClaimsBytes)` up to an explicit concrete BLAKE3 collision (`StatementChainCollision c₁ c₂`). -/
theorem aiur_compression_statement_binding_unique {pol₁ pol₂ : StatementPolicy}
    {pin₁ pin₂ : Vector UInt8 32}
    (c₁ : AiurStageStatementChain pol₁ pin₁) (c₂ : AiurStageStatementChain pol₂ pin₂)
    (hSameKind : (pol₁ = .singleLayerDirect ↔ pol₂ = .singleLayerDirect))
    (hAgree : ((c₁.terminalLow : BN254Fr) = (c₂.terminalLow : BN254Fr) ∧
               (c₁.terminalHigh : BN254Fr) = (c₂.terminalHigh : BN254Fr)) ∨
              ((c₁.terminalLow : BLS12381Fr) = (c₂.terminalLow : BLS12381Fr) ∧
               (c₁.terminalHigh : BLS12381Fr) = (c₂.terminalHigh : BLS12381Fr))) :
    StatementChainCollision c₁ c₂ ∨
      (pol₁ = pol₂ ∧ pin₁ = pin₂ ∧
       c₁.rootKeyBytes = c₂.rootKeyBytes ∧ c₁.rootClaimsBytes = c₂.rootClaimsBytes) := by
  rcases hAgree with ⟨hl, hh⟩ | ⟨hl, hh⟩
  · exact statementChain_unique_bn254_or_collision c₁ c₂ hSameKind hl hh
  · exact statementChain_unique_bls12381_or_collision c₁ c₂ hSameKind hl hh

/-! ## 5. Constructive Negative Controls -/

/-- **Negative Control 1 (Wrong Root Key Pin Rejected Under Any `StatementPolicy`):**
Substituting a rogue root key whose BLAKE3 digest differs from `trustedPin` cannot inhabit
`AiurStageStatementChain pol trustedPin` and produces a strictly distinct
`"ix/compress-wrap/v1\0"` preimage. -/
theorem negControl_wrong_root_key_pin (pol : StatementPolicy) (trustedPin : Vector UInt8 32)
    (rogueKeyBytes claimsBytes : List UInt8)
    (hMismatch : Blake3.Pure.digest rogueKeyBytes ≠ trustedPin) :
    (∀ c : AiurStageStatementChain pol trustedPin, c.rootKeyBytes ≠ rogueKeyBytes) ∧
    compressWrapPreimage (Blake3.Pure.digest rogueKeyBytes).toList (Blake3.Pure.digest claimsBytes).toList ≠
      compressWrapPreimage trustedPin.toList (Blake3.Pure.digest claimsBytes).toList := by
  refine ⟨fun c heq => hMismatch (heq ▸ c.rootKey_pinned), fun hpre => hMismatch ?_⟩
  have ⟨hk, _⟩ := compressWrapPreimage_injective (by simp) (by simp) hpre
  exact vector32_eq_of_list_eq hk

/-- **Negative Control 2 (Tampered Statement Words / Limbs Rejected in `BN254Fr` & `BLS12381Fr`):**
1. Perturbing the low public limb by `+ 1` (`stages/terminal.rs:266`) strictly diverges in both
   `BN254Fr` and `BLS12381Fr`.
2. Replacing any canonical 8-word statement `ws₁` by a distinct canonical 8-word statement `ws₂ ≠ ws₁`
   strictly changes the terminal `(low, high)` public inputs in both `BN254Fr` and `BLS12381Fr`. -/
theorem negControl_tampered_statement_words
    (low : Nat) {ws₁ ws₂ : List Nat}
    (hl₁ : ws₁.length = 8) (hu₁ : ∀ w ∈ ws₁, w < 2 ^ 32)
    (hl₂ : ws₂.length = 8) (hu₂ : ∀ w ∈ ws₂, w < 2 ^ 32)
    (hne : ws₁ ≠ ws₂) :
    ((low : BN254Fr) + 1 ≠ (low : BN254Fr)) ∧
    ((low : BLS12381Fr) + 1 ≠ (low : BLS12381Fr)) ∧
    ¬ (((packU32WordsToLimbs ws₁).1 : BN254Fr) = ((packU32WordsToLimbs ws₂).1 : BN254Fr) ∧
       ((packU32WordsToLimbs ws₁).2 : BN254Fr) = ((packU32WordsToLimbs ws₂).2 : BN254Fr)) ∧
    ¬ (((packU32WordsToLimbs ws₁).1 : BLS12381Fr) = ((packU32WordsToLimbs ws₂).1 : BLS12381Fr) ∧
       ((packU32WordsToLimbs ws₁).2 : BLS12381Fr) = ((packU32WordsToLimbs ws₂).2 : BLS12381Fr)) := by
  have hb₁ := packU32WordsToLimbs_lt hl₁ hu₁
  have hb₂ := packU32WordsToLimbs_lt hl₂ hu₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp at h
  · intro h; simp at h
  · rintro ⟨hL, hH⟩
    have ⟨e1, e2⟩ := limbs_embed_bn254_injective hb₁.1 hb₁.2 hb₂.1 hb₂.2 hL hH
    exact hne (packU32WordsToLimbs_injective hl₁ hu₁ hl₂ hu₂ (Prod.ext e1 e2))
  · rintro ⟨hL, hH⟩
    have ⟨e1, e2⟩ := limbs_embed_bls12381_injective hb₁.1 hb₁.2 hb₂.1 hb₂.2 hL hH
    exact hne (packU32WordsToLimbs_injective hl₁ hu₁ hl₂ hu₂ (Prod.ext e1 e2))

/-- **Negative Control 3 (Unpinned Manifest, Wrong Format, or Tampered Manifest Rejected):** -/
theorem negControl_unpinned_manifest (sha256 : List UInt8 → List UInt8) (m : StageManifest)
    (bytes : List UInt8) :
    ¬ ProductPin.Pinned sha256 { bytes := bytes, blake3Pin := none, sha256Pin := none } ∧
    (m.glKey.blake3Pin = none → m.glKey.sha256Pin = none → ¬ ManifestPinned sha256 m) ∧
    (m.format ≠ stagesManifestFormat → ¬ ManifestPinned sha256 m) ∧
    (Blake3.Pure.digest m.manifestBytes ≠ m.manifestCallerPin → ¬ ManifestPinned sha256 m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rcases h.1 with hb | hs
    · simp at hb
    · simp at hs
  · intro hb hs hm
    rcases hm.glKey_ok.1 with h1 | h2
    · rw [hb] at h1; simp at h1
    · rw [hs] at h2; simp at h2
  · intro hfmt hm; exact hfmt hm.format_ok
  · intro hpin hm; exact hpin hm.caller_pin_ok

/-- **Negative Control 4 (Policy Key/Anchor Substitution & Terminal Stage/Header Tampering Rejected):** -/
theorem negControl_policy_key_and_stage_tampering
    (sha256 : List UInt8 → List UInt8) (m : StageManifest)
    {p₁ p₂ : PackedPolicy} (hp₁ : p₁.WellFormed) (hp₂ : p₂.WellFormed)
    (cfg : _root_.MultiStark.Final.Configuration) (headers : List NarrowClaimHeader) :
    (p₁.glKeyDigest ≠ p₂.glKeyDigest → p₁.encode ≠ p₂.encode) ∧
    (p₁.anchors ≠ p₂.anchors → p₁.encode ≠ p₂.encode) ∧
    ((Blake3.Pure.digest m.glKey.bytes).toList ≠ m.policy.glKeyDigest → ¬ ManifestPinned sha256 m) ∧
    (cfg.minStage < 2 → validateFinalNarrowConfig cfg headers ≠ .ok ()) ∧
    ((headers.map (·.values)).sum ≠ 21 → validateFinalNarrowConfig cfg headers ≠ .ok ()) := by
  refine ⟨?_, ?_, ?_, validateFinalNarrowConfig_rejects_stage_one cfg headers,
    validateFinalNarrowConfig_rejects_wrong_header_width cfg headers⟩
  · intro hne henc
    exact hne (congrArg PackedPolicy.glKeyDigest (PackedPolicy.encode_injective hp₁ hp₂ henc))
  · intro hne henc
    exact hne (congrArg PackedPolicy.anchors (PackedPolicy.encode_injective hp₁ hp₂ henc))
  · intro hne hm
    exact hne hm.policy_binds_glKey.symm

/-- **Negative Control 5 (Standalone BLS12-381 3-Torsion Rejection):**
Retains the standalone algebraic control rejecting the canonical BLS12-381 3-torsion point `(0, 2)`
under prime-order `G1` subgroup enforcement. -/
theorem negControl_bls12381_torsion_rejected (P : bls12381G1.Point) (z τ : BLS12381Fr) :
    ¬ InPrimeSubgroup bls12381TorsionPoint ∧
    ¬ Ix.Cert.Compression.Bls12381.RecursiveKzg.Bls12381KzgPairingCheck bls12381TorsionPoint P z τ :=
  ⟨bls12381_torsionPoint_not_inPrimeSubgroup,
   (Ix.Cert.Compression.Bls12381.RecursiveKzg.bls12381_kzg_pairingCheck_rejects_torsion P z τ).1⟩

/-- **Negative Control 6 (Curve-Parameterized Policy Substitution & BLS12-381 Header Tampering):**
1. Altering `glKeyDigest` or `anchors` in a well-formed `PackedPolicy` (for either BN254 208 B
   or BLS12-381 272 B) strictly changes its `IXAUKG01` encoding.
2. `validateFinalNarrowConfigBLS` rejects anchor width `≠ 192` (e.g. BN254's 128 B) and
   BLS12-381 header width `≠ 23` (e.g. BN254's 21 words). -/
theorem negControl_policy_curve_and_bls_header_tampering
    {curve : OuterPairingCurve} {p₁ p₂ : PackedPolicy}
    (hp₁ : p₁.WellFormedFor curve) (hp₂ : p₂.WellFormedFor curve)
    (cfg : _root_.MultiStark.Final.Configuration) (headers : List NarrowClaimHeader) :
    (p₁.glKeyDigest ≠ p₂.glKeyDigest → p₁.encode ≠ p₂.encode) ∧
    (p₁.anchors ≠ p₂.anchors → p₁.encode ≠ p₂.encode) ∧
    (cfg.anchors.length ≠ 192 → validateFinalNarrowConfigBLS cfg headers ≠ .ok ()) ∧
    ((headers.map (·.values)).sum ≠ 23 → validateFinalNarrowConfigBLS cfg headers ≠ .ok ()) :=
  ⟨fun hne henc =>
    hne (congrArg PackedPolicy.glKeyDigest (PackedPolicy.encode_injective_for hp₁ hp₂ henc)),
   fun hne henc =>
    hne (congrArg PackedPolicy.anchors (PackedPolicy.encode_injective_for hp₁ hp₂ henc)),
   (validateFinalNarrowConfigBLS_rejects_wrong_widths cfg headers).1,
   (validateFinalNarrowConfigBLS_rejects_wrong_widths cfg headers).2⟩

/-- **Negative Control 7 (Authenticated Root Claim Bytes Strictly Bind `rootStmt`):**
1. Replacing `rootClaimsBytes` with bytes that do not bind `rootStmt` under `claimsBindStmt`
   cannot satisfy `RootAggrCertified`.
2. Whenever `claimsBindStmt` is functional in its statement argument, any two
   `RootAggrCertified` witnesses sharing `rootClaimsBytes` certify the exact same `rootStmt`. -/
theorem negControl_root_claims_bytes_bind_stmt
    (rootKeyPin : Vector UInt8 32) (rootKeyBytes rootClaimsBytes : List UInt8)
    {sem : _root_.Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (claimsBindStmt : List UInt8 →
      _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry → Prop)
    {rootStmt₁ rootStmt₂ : _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption
      Address K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry}
    (t₁ : AcceptedAggrTree sem batchClaim rootStmt₁)
    (t₂ : AcceptedAggrTree sem batchClaim rootStmt₂)
    (nodeProbs₁ nodeProbs₂ : List ℝ) (ε₁ ε₂ : ℝ) :
    (¬ claimsBindStmt rootClaimsBytes rootStmt₁ →
      ¬ RootAggrCertified rootKeyPin rootKeyBytes rootClaimsBytes claimsBindStmt
          rootStmt₁ t₁ nodeProbs₁ ε₁) ∧
    ((∀ bs s₁ s₂, claimsBindStmt bs s₁ → claimsBindStmt bs s₂ → s₁ = s₂) →
      RootAggrCertified rootKeyPin rootKeyBytes rootClaimsBytes claimsBindStmt
        rootStmt₁ t₁ nodeProbs₁ ε₁ →
      RootAggrCertified rootKeyPin rootKeyBytes rootClaimsBytes claimsBindStmt
        rootStmt₂ t₂ nodeProbs₂ ε₂ →
      rootStmt₁ = rootStmt₂) :=
  ⟨fun hnot hcert => hnot hcert.claims_bind_stmt,
   fun hfun h₁ h₂ => hfun rootClaimsBytes rootStmt₁ rootStmt₂ h₁.claims_bind_stmt h₂.claims_bind_stmt⟩

end Ix.Cert.AiurCompression
