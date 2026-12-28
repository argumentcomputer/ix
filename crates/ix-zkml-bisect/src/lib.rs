//! `ix-zkml-bisect`: Ix 0.7 ("Gauss") Track E Tiers 1 & 3 Engine.
//!
//! Provides:
//! - Unified `IxInferenceReceipt` wire codec (`428 B` compact receipt, 100% byte-identical
//!   with `Ix/Zkml/Receipt.lean`) with strict domain separation across `FullZk`, `IxBisect`,
//!   and `IxSlpAudit` tiers (zero clipped-gap `DiFR` tolerance loopholes);
//! - `B2M16`-topology `layerMerkleRoot` tree builder and fail-closed inclusion verifier;
//! - `Ix-Bisect` interactive `⌈log2 L⌉`-round Challenger + Defender dispute engine with
//!   single-layer `IxCCAiurZkml` ZK fraud-proof hook (hiding private weights);
//! - `Ix-SLP` ("Seal, Then Sample", `arXiv:2609.27367`) commit-before-challenge sampler
//!   and decoupled async proxy/middleware.

pub mod b2m16;
pub mod bisect;
pub mod layer_merkle;
pub mod receipt;
pub mod slp;
pub mod trace;
pub mod zk_hook;

/// Canonical cross-language KAT fixture builder mirroring `Ix.Zkml.Tests`.
pub mod kat {
  use crate::b2m16::{Digest64, IxVersion, digest64_from_words, to_hex};
  use crate::layer_merkle::{layer_merkle_root, open_layer};
  use crate::receipt::{IxInferenceReceipt, Nonce32, VerificationTier, nonce32_from_words};
  use crate::slp::derive_slp_sample_indices;

  pub fn kat_model_commit_id() -> Digest64 {
    digest64_from_words([
      0x0102030405060708,
      0x1112131415161718,
      0x2122232425262728,
      0x3132333435363738,
      0x4142434445464748,
      0x5152535455565758,
      0x6162636465666768,
      0x7172737475767778,
    ])
  }

  pub fn kat_config_hash() -> Digest64 {
    digest64_from_words([
      0x8182838485868788,
      0x9192939495969798,
      0xa1a2a3a4a5a6a7a8,
      0xb1b2b3b4b5b6b7b8,
      0xc1c2c3c4c5c6c7c8,
      0xd1d2d3d4d5d6d7d8,
      0xe1e2e3e4e5e6e7e8,
      0xf1f2f3f4f5f6f7f8,
    ])
  }

  pub fn kat_input_hash() -> Digest64 {
    digest64_from_words([
      0xdeadbeefcafebabe,
      0x0123456789abcdef,
      0xfedcba9876543210,
      0x0f1e2d3c4b5a6978,
      0x8796a5b4c3d2e1f0,
      0x13579bdf2468ace0,
      0x0eca8642fdb97531,
      0x55aa55aa55aa55aa,
    ])
  }

  pub fn kat_output_hash() -> Digest64 {
    digest64_from_words([
      0xaa55aa55aa55aa55,
      0x1020304050607080,
      0x0807060504030201,
      0x9988776655443322,
      0x2233445566778899,
      0x1122334455667788,
      0x8877665544332211,
      0x00ff00ff00ff00ff,
    ])
  }

  pub fn kat_nonce() -> Nonce32 {
    nonce32_from_words([
      0x0123456789abcdef,
      0xfedcba9876543210,
      0x0011223344556677,
      0x8899aabbccddeeff,
    ])
  }

  pub fn kat_auditor_seed() -> Digest64 {
    digest64_from_words([
      0x7766554433221100,
      0xffeeddccbbaa9988,
      0xabcdef0123456789,
      0x9876543210fedcba,
      0x3141592653589793,
      0x2718281828459045,
      0x1618033988749894,
      0x1414213562373095,
    ])
  }

  pub fn kat_provider_key() -> [u8; 32] {
    let mut k = [0u8; 32];
    for (i, b) in k.iter_mut().enumerate() {
      *b = u8::try_from(i).expect("0..32 fits u8");
    }
    k
  }

  pub fn kat_synthetic_boundaries(num_layers: usize) -> Vec<Digest64> {
    (0..=num_layers)
      .map(|i| {
        let u = i as u64;
        digest64_from_words([
          u,
          u + 0x100,
          u + 0x200,
          u + 0x300,
          u + 0x400,
          u + 0x500,
          u + 0x600,
          u + 0x700,
        ])
      })
      .collect()
  }

  pub fn kat_receipt(tier: VerificationTier) -> IxInferenceReceipt {
    let bounds = kat_synthetic_boundaries(32);
    let lmr = layer_merkle_root(&bounds);
    let mut r = IxInferenceReceipt {
      version: IxVersion::CURRENT,
      tier,
      model_commit_id: kat_model_commit_id(),
      config_hash: kat_config_hash(),
      input_hash: kat_input_hash(),
      output_hash: kat_output_hash(),
      num_layers: 32,
      layer_merkle_root: lmr,
      nonce: kat_nonce(),
      sig: vec![0u8; 64],
    };
    r.sign_with_mac(&kat_provider_key()).expect("sign KAT");
    r
  }

  /// Format cross-language KAT vectors in the exact `KEY=VALUE` format emitted by
  /// `Ix.Zkml.Tests.dumpKats`.
  pub fn format_kat_dump() -> String {
    let mut lines = Vec::new();
    let bounds = kat_synthetic_boundaries(32);
    let lmr = layer_merkle_root(&bounds);
    lines.push(format!("LAYER_MERKLE_ROOT_32={}", to_hex(&lmr)));
    let op = open_layer(&bounds, 17).expect("open layer 17");
    lines.push(format!("OPEN_17_SIBLINGS_COUNT={}", op.siblings.len()));
    for (idx, sib) in op.siblings.iter().enumerate() {
      lines.push(format!("OPEN_17_SIB_{idx}={}", to_hex(sib)));
    }
    for (label, tier) in [
      ("FULLZK", VerificationTier::FullZk),
      ("BISECT", VerificationTier::IxBisect),
      ("SLP", VerificationTier::IxSlpAudit),
    ] {
      let r = kat_receipt(tier);
      let wire = r.encode().expect("encode KAT");
      lines.push(format!("RECEIPT_{label}_LEN={}", wire.len()));
      lines.push(format!(
        "RECEIPT_{label}_SIGNING_DIGEST={}",
        to_hex(&r.signing_digest())
      ));
      lines.push(format!("RECEIPT_{label}_WIRE_HEX={}", to_hex(&wire)));
    }
    let slp_r = kat_receipt(VerificationTier::IxSlpAudit);
    let idxs = derive_slp_sample_indices(&slp_r, &kat_auditor_seed(), 8);
    let idx_str = idxs
      .iter()
      .map(ToString::to_string)
      .collect::<Vec<_>>()
      .join(",");
    lines.push(format!("SLP_INDICES_8={idx_str}"));
    lines.push("IX_ZKML_TESTS_OK".to_string());
    lines.join("\n")
  }
}

#[cfg(test)]
mod tests {
  use std::sync::Arc;

  use crate::b2m16::{IxVersion, VersionError, b2m16_root};
  use crate::bisect::{
    AdversarialChallenger, BadOpeningDefender, DisputeRejectReason, DisputeVerdict,
    HonestChallenger, TraceDefender, run_interactive_dispute,
  };
  use crate::kat;
  use crate::layer_merkle::{
    LayerMerkleError, layer_merkle_root, log2_ceil, open_layer, verify_layer_opening,
  };
  use crate::receipt::{
    COMPACT_RECEIPT_WIRE_SIZE, IxInferenceReceipt, ReceiptError, VerificationTier, VerifierContext,
    admit_receipt,
  };
  use crate::slp::{
    SlpAsyncMiddleware, SlpAuditError, SlpAuditVerdict, build_slp_audit_bundle,
    derive_slp_sample_indices, miss_probability_independent, miss_probability_without_replacement,
    verify_slp_audit_bundle,
  };
  use crate::trace::DeterministicModel;
  use crate::zk_hook::{CERTIWHIR_ZK_HEADER, ReferenceSingleLayerZkHook, SingleLayerProof};

  #[test]
  fn compact_receipt_roundtrip_and_fail_closed_mutations() {
    let key = kat::kat_provider_key();
    for tier in VerificationTier::ALL {
      let r = kat::kat_receipt(tier);
      let wire = r.encode().expect("encode valid receipt");
      assert_eq!(wire.len(), COMPACT_RECEIPT_WIRE_SIZE);
      assert_eq!(wire.len(), 428);
      assert!(wire.len() < 595, "must stay compact < 595 B");

      let decoded = IxInferenceReceipt::decode(&wire).expect("decode valid receipt");
      assert_eq!(decoded, r);
      decoded.verify_mac(&key).expect("MAC must verify");

      // Every truncated prefix 0..wire.len() MUST fail closed.
      for cut in 0..wire.len() {
        assert!(
          IxInferenceReceipt::decode(&wire[..cut]).is_err(),
          "accepted truncated receipt at len={cut}"
        );
      }

      // Appending trailing byte MUST fail closed with TrailingBytes.
      let mut trailing = wire.clone();
      trailing.push(0x00);
      assert_eq!(
        IxInferenceReceipt::decode(&trailing),
        Err(ReceiptError::TrailingBytes {
          expected: wire.len(),
          actual: wire.len() + 1,
        })
      );

      // Flipping ANY single bit across the entire 428-byte wire MUST either fail decode
      // OR fail MAC verification!
      for pos in 0..wire.len() {
        let mut mutated = wire.clone();
        mutated[pos] ^= 0x01;
        match IxInferenceReceipt::decode(&mutated) {
          Err(_) => {}
          Ok(dec) => {
            assert_eq!(
              dec.verify_mac(&key),
              Err(ReceiptError::InvalidMac),
              "1-bit flip at offset {pos} bypassed both decode and MAC!"
            );
          }
        }
      }
    }
  }

  #[test]
  fn fail_closed_version_tier_flags_and_downgrade_rejection() {
    let key = kat::kat_provider_key();
    let slp_r = kat::kat_receipt(VerificationTier::IxSlpAudit);
    let slp_wire = slp_r.encode().expect("encode slp");

    // 1. Wrong outer tag rejected.
    let mut bad_tag = slp_wire.clone();
    bad_tag[0] = 0xE9;
    assert_eq!(
      IxInferenceReceipt::decode(&bad_tag),
      Err(ReceiptError::WrongTag([0xE9, 0x06]))
    );

    // 2. Dev version 0xFF.* and wrong epochs rejected.
    let mut dev_ver = slp_wire.clone();
    dev_ver[2] = 0xFF;
    assert_eq!(
      IxInferenceReceipt::decode(&dev_ver),
      Err(ReceiptError::Version(VersionError::DevVersionRejected(IxVersion {
        major: 0xFF,
        minor: 0x06,
      })))
    );
    let mut wrong_minor = slp_wire.clone();
    wrong_minor[3] = 0x05;
    assert!(matches!(
      IxInferenceReceipt::decode(&wrong_minor),
      Err(ReceiptError::Version(VersionError::VersionMismatch { .. }))
    ));

    // 3. Unknown tier codes rejected.
    for bad_tier in [0x00u8, 0x04, 0x7F, 0xFF] {
      let mut m = slp_wire.clone();
      m[4] = bad_tier;
      assert_eq!(
        IxInferenceReceipt::decode(&m),
        Err(ReceiptError::UnknownTier(bad_tier))
      );
    }

    // 4. Clipped-gap DiFR relaxation (bit0=0) or any reserved flag bit (bits 1..7) rejected!
    let mut relaxed = slp_wire.clone();
    relaxed[5] = 0x00;
    assert_eq!(
      IxInferenceReceipt::decode(&relaxed),
      Err(ReceiptError::MissingExactDeterminismFlag)
    );
    for bit in 1..8u8 {
      let mut res = slp_wire.clone();
      res[5] = 0x01 | (1u8 << bit);
      assert_eq!(
        IxInferenceReceipt::decode(&res),
        Err(ReceiptError::ReservedFlagsSet(0x01 | (1u8 << bit)))
      );
    }

    // 5. Zero layers rejected.
    let mut zero_l = slp_wire.clone();
    zero_l[262..266].copy_from_slice(&0u32.to_le_bytes());
    assert_eq!(
      IxInferenceReceipt::decode(&zero_l),
      Err(ReceiptError::ZeroLayersRejected)
    );

    // 6. Tier-downgrade attack: valid IxSlpAudit receipt presented to FullZkOnly verifier MUST FAIL!
    assert_eq!(
      admit_receipt(VerifierContext::FullZkOnly, &slp_r),
      Err(ReceiptError::TierNotAllowedForContext {
        actual: VerificationTier::IxSlpAudit,
        ctx: VerifierContext::FullZkOnly,
      })
    );
    // And IxBisect receipt presented to FullZkOnly MUST FAIL!
    let bis_r = kat::kat_receipt(VerificationTier::IxBisect);
    assert_eq!(
      admit_receipt(VerifierContext::FullZkOnly, &bis_r),
      Err(ReceiptError::TierNotAllowedForContext {
        actual: VerificationTier::IxBisect,
        ctx: VerifierContext::FullZkOnly,
      })
    );
    // Only FullZk receipt is admitted in FullZkOnly!
    let fzk_r = kat::kat_receipt(VerificationTier::FullZk);
    assert_eq!(admit_receipt(VerifierContext::FullZkOnly, &fzk_r), Ok(()));

    // 7. Rewriting byte 4 from IxSlpAudit (0x03) -> FullZk (0x01) MUST fail MAC due to both
    //    payload mismatch and RFC 7693 personal domain separation!
    let mut rewritten = slp_wire;
    rewritten[4] = VerificationTier::FullZk.code();
    let decoded_rewritten = IxInferenceReceipt::decode(&rewritten).expect("structural decode");
    assert_eq!(decoded_rewritten.tier, VerificationTier::FullZk);
    assert_eq!(
      decoded_rewritten.verify_mac(&key),
      Err(ReceiptError::InvalidMac)
    );
  }

  #[test]
  fn layer_merkle_open_verify_and_tamper_reject() {
    for num_layers in [1usize, 2, 3, 5, 16, 32, 64, 80] {
      let bounds = kat::kat_synthetic_boundaries(num_layers);
      let root = layer_merkle_root(&bounds);
      let max_depth = log2_ceil(bounds.len());
      for (i, leaf) in bounds.iter().enumerate() {
        let op = open_layer(&bounds, i).expect("open valid leaf");
        assert!(op.siblings.len() <= max_depth);
        verify_layer_opening(&root, bounds.len(), leaf, &op).expect("verify honest opening");

        // Flip 1 bit in leaf -> reject.
        let mut bad_leaf = *leaf;
        bad_leaf[0] ^= 0x80;
        assert!(matches!(
          verify_layer_opening(&root, bounds.len(), &bad_leaf, &op),
          Err(LayerMerkleError::RootMismatch { .. })
        ));

        // Flip 1 bit in sibling -> reject.
        if !op.siblings.is_empty() {
          let mut bad_op = op.clone();
          bad_op.siblings[0][63] ^= 0x01;
          assert!(matches!(
            verify_layer_opening(&root, bounds.len(), leaf, &bad_op),
            Err(LayerMerkleError::RootMismatch { .. })
          ));
        }

        // Truncated or extra sibling -> MalformedPath.
        let mut extra_op = op.clone();
        extra_op.siblings.push([0u8; 64]);
        assert_eq!(
          verify_layer_opening(&root, bounds.len(), leaf, &extra_op),
          Err(LayerMerkleError::MalformedPath)
        );
      }
    }
  }

  #[test]
  fn bisect_32_layers_every_single_bit_flip_caught_in_exact_5_rounds() {
    let model = Arc::new(DeterministicModel::new_deterministic(32, 16, 0xCAFE_BABE));
    let zk = ReferenceSingleLayerZkHook::new(Arc::clone(&model), [0x42; 32]);
    let prompt = b"Ix-Bisect 32-layer deterministic verification prompt";
    let input_act = model.embed_input(prompt);
    let honest_trace = model.execute_honest_trace(&input_act);
    let challenger = HonestChallenger {
      reference_trace: &honest_trace,
    };
    let key = kat::kat_provider_key();

    // Test EVERY layer 0..32: single-bit flip at layer ell MUST be caught in EXACTLY 5 rounds
    // and isolate exact layer ell!
    for corrupt_layer in 0..32usize {
      let bad_trace = model.execute_with_bit_flips(&input_act, &[(corrupt_layer, 0, 0)]);
      assert_eq!(bad_trace.input_hash(), honest_trace.input_hash());
      assert_ne!(
        bad_trace.output_hash(),
        honest_trace.output_hash(),
        "1-bit flip at layer {corrupt_layer} must change output"
      );

      let mut bad_receipt = IxInferenceReceipt {
        version: IxVersion::CURRENT,
        tier: VerificationTier::IxBisect,
        model_commit_id: model.model_commit_id,
        config_hash: model.config_hash,
        input_hash: bad_trace.input_hash(),
        output_hash: bad_trace.output_hash(),
        num_layers: 32,
        layer_merkle_root: bad_trace.layer_merkle_root,
        nonce: kat::kat_nonce(),
        sig: Vec::new(),
      };
      bad_receipt.sign_with_mac(&key).expect("sign");

      // Dishonest defender attempts to submit a forged F9 05 proof fallback for the corrupted layer.
      let defender = TraceDefender {
        trace: &bad_trace,
        prover: &zk,
        forged_proof_fallback: Some(SingleLayerProof {
          header: CERTIWHIR_ZK_HEADER,
          statement_digest: [0x11; 64],
          payload: vec![0x99; 64],
        }),
      };

      let transcript = run_interactive_dispute(
        &bad_receipt,
        honest_trace.output_hash(),
        &defender,
        &challenger,
        &zk,
      );

      assert_eq!(
        transcript.rounds.len(),
        5,
        "32-layer dispute MUST finish in exact 5 rounds (layer {corrupt_layer})"
      );
      assert_eq!(
        transcript.verdict,
        DisputeVerdict::ChallengerWins {
          isolated_layer: Some(corrupt_layer),
          rounds: 5,
          reason: DisputeRejectReason::SingleLayerZkProofRejected {
            layer_idx: corrupt_layer,
          },
        }
      );
    }
  }

  #[test]
  fn bisect_honest_provider_beats_dishonest_challenger_in_5_rounds() {
    let model = Arc::new(DeterministicModel::new_deterministic(32, 16, 0x1234_5678));
    let zk = ReferenceSingleLayerZkHook::new(Arc::clone(&model), [0x77; 32]);
    let input_act = model.embed_input(b"honest provider defense test");
    let honest_trace = model.execute_honest_trace(&input_act);
    let key = kat::kat_provider_key();

    let mut honest_receipt = IxInferenceReceipt {
      version: IxVersion::CURRENT,
      tier: VerificationTier::IxBisect,
      model_commit_id: model.model_commit_id,
      config_hash: model.config_hash,
      input_hash: honest_trace.input_hash(),
      output_hash: honest_trace.output_hash(),
      num_layers: 32,
      layer_merkle_root: honest_trace.layer_merkle_root,
      nonce: kat::kat_nonce(),
      sig: Vec::new(),
    };
    honest_receipt.sign_with_mac(&key).expect("sign");

    let defender = TraceDefender {
      trace: &honest_trace,
      prover: &zk,
      forged_proof_fallback: None,
    };

    // Test multiple arbitrary adversarial challenger strategies (all-left, all-right, alternating).
    let mut fake_output = honest_trace.output_hash();
    fake_output[0] ^= 0xFF;
    for mask in [0u64, u64::MAX, 0xAAAA_AAAA_AAAA_AAAA, 0x5555_5555_5555_5555] {
      let challenger = AdversarialChallenger {
        prefer_left_mask: mask,
      };
      let transcript =
        run_interactive_dispute(&honest_receipt, fake_output, &defender, &challenger, &zk);
      assert_eq!(transcript.rounds.len(), 5);
      match transcript.verdict {
        DisputeVerdict::DefenderWins { rounds, .. } => assert_eq!(rounds, 5),
        other => panic!("honest defender lost to adversarial challenger mask={mask:#x}: {other:?}"),
      }
    }
  }

  #[test]
  fn bisect_80_layers_catches_single_bit_flip_within_7_rounds_and_bad_merkle_forfeits() {
    let model = Arc::new(DeterministicModel::new_deterministic(80, 12, 0x8080_8080));
    let zk = ReferenceSingleLayerZkHook::new(Arc::clone(&model), [0x33; 32]);
    let input_act = model.embed_input(b"Llama-3-70B 80-layer bisection test");
    let honest_trace = model.execute_honest_trace(&input_act);
    let bad_trace = model.execute_with_bit_flips(&input_act, &[(53, 1, 3)]);

    let mut receipt = IxInferenceReceipt {
      version: IxVersion::CURRENT,
      tier: VerificationTier::IxBisect,
      model_commit_id: model.model_commit_id,
      config_hash: model.config_hash,
      input_hash: bad_trace.input_hash(),
      output_hash: bad_trace.output_hash(),
      num_layers: 80,
      layer_merkle_root: bad_trace.layer_merkle_root,
      nonce: kat::kat_nonce(),
      sig: vec![0u8; 64],
    };
    receipt.sign_with_mac(&kat::kat_provider_key()).expect("sign");

    let defender = TraceDefender {
      trace: &bad_trace,
      prover: &zk,
      forged_proof_fallback: None,
    };
    let challenger = HonestChallenger {
      reference_trace: &honest_trace,
    };
    let res = run_interactive_dispute(&receipt, honest_trace.output_hash(), &defender, &challenger, &zk);
    assert!(res.rounds.len() <= 7, "80 layers must take <= 7 rounds");
    assert_eq!(
      res.verdict,
      DisputeVerdict::ChallengerWins {
        isolated_layer: Some(53),
        rounds: res.rounds.len(),
        reason: DisputeRejectReason::MissingSingleLayerProof { layer_idx: 53 },
      }
    );

    // Bad Merkle opening at first midpoint (mid = 40) causes immediate forfeit at round 0!
    let bad_op_defender = BadOpeningDefender {
      inner: TraceDefender {
        trace: &bad_trace,
        prover: &zk,
        forged_proof_fallback: None,
      },
      corrupt_mid_round: 40,
    };
    let forfeit =
      run_interactive_dispute(&receipt, honest_trace.output_hash(), &bad_op_defender, &challenger, &zk);
    assert_eq!(forfeit.rounds.len(), 0);
    assert!(matches!(
      forfeit.verdict,
      DisputeVerdict::ChallengerWins {
        isolated_layer: None,
        rounds: 0,
        reason: DisputeRejectReason::InvalidMidpointOpening { round: 0, mid: 40, .. }
      }
    ));
  }

  #[test]
  fn slp_async_middleware_honest_pass_and_tampered_caught() {
    let model = Arc::new(DeterministicModel::new_deterministic(32, 16, 0x5190_5190));
    let zk = Arc::new(ReferenceSingleLayerZkHook::new(Arc::clone(&model), [0x99; 32]));
    let provider_key = kat::kat_provider_key();
    let auditor_seed = kat::kat_auditor_seed();

    // Check probability bounds match Lean theorem (`(16/32)^10 = 1/1024 < 0.001`).
    let p_indep = miss_probability_independent(32, 16, 10);
    let p_wor = miss_probability_without_replacement(32, 16, 10);
    assert!((p_indep - (1.0 / 1024.0)).abs() < 1e-12);
    assert!(p_wor <= p_indep);

    // Spawn decoupled async middleware with k = 12 sampled layers per request.
    let mut mw = SlpAsyncMiddleware::spawn(
      Arc::clone(&model),
      provider_key,
      auditor_seed,
      12,
      16,
      Arc::clone(&zk),
      Arc::clone(&zk),
    );

    // Request 1 & 2: Honest serving -> immediate 428 B receipt, async audit PASSES!
    let r1 = mw
      .serve_request(b"honest request 1", [0x01; 32], &[])
      .expect("serve 1");
    let r2 = mw
      .serve_request(b"honest request 2", [0x02; 32], &[])
      .expect("serve 2");
    assert_eq!(r1.receipt_wire.len(), 428);
    assert_eq!(r2.receipt_wire.len(), 428);

    // Verify receipt from hot path decodes, passes MAC, and is REJECTED by FullZkOnly!
    let dec1 = IxInferenceReceipt::decode(&r1.receipt_wire).expect("decode r1");
    dec1.verify_mac(&provider_key).expect("mac r1");
    assert!(admit_receipt(VerifierContext::FullZkOnly, &dec1).is_err());

    // Request 3: Systemic downgrade corrupting all even layers (16/32) -> async audit CATCHES!
    let even_flips: Vec<(usize, usize, u8)> = (0..32).step_by(2).map(|l| (l, 0, 0)).collect();
    let r3 = mw
      .serve_request(b"downgraded request 3", [0x03; 32], &even_flips)
      .expect("serve 3");
    assert_eq!(r3.receipt_wire.len(), 428);

    let records = mw.shutdown_and_drain();
    assert_eq!(records.len(), 3);
    assert_eq!(
      records[0].result,
      Ok(SlpAuditVerdict::VerifiedProbabilisticAudit {
        sampled_draws: 12,
        total_layers: 32,
      })
    );
    assert_eq!(
      records[1].result,
      Ok(SlpAuditVerdict::VerifiedProbabilisticAudit {
        sampled_draws: 12,
        total_layers: 32,
      })
    );
    assert!(
      matches!(records[2].result, Err(SlpAuditError::SampleZkProofFailed { .. })),
      "expected async SLP auditor to catch systemic downgrade, got {:?}",
      records[2].result
    );

    // Direct non-SLP tier rejected by verify_slp_audit_bundle.
    let honest_trace = model.execute_honest_trace(&model.embed_input(b"bundle check"));
    let mut wrong_tier_receipt = IxInferenceReceipt {
      version: IxVersion::CURRENT,
      tier: VerificationTier::FullZk,
      model_commit_id: model.model_commit_id,
      config_hash: model.config_hash,
      input_hash: honest_trace.input_hash(),
      output_hash: honest_trace.output_hash(),
      num_layers: 32,
      layer_merkle_root: honest_trace.layer_merkle_root,
      nonce: [0x09; 32],
      sig: Vec::new(),
    };
    wrong_tier_receipt.sign_with_mac(&provider_key).expect("sign");
    let bad_bundle =
      build_slp_audit_bundle(wrong_tier_receipt, &honest_trace, auditor_seed, 4, zk.as_ref())
        .expect("build");
    assert!(matches!(
      verify_slp_audit_bundle(zk.as_ref(), &bad_bundle),
      Err(SlpAuditError::ReceiptError(ReceiptError::TierNotAllowedForContext { .. }))
    ));

    // Verify deterministic SLP indices stay strictly in bounds.
    let idxs = derive_slp_sample_indices(&dec1, &auditor_seed, 16);
    assert_eq!(idxs.len(), 16);
    assert!(idxs.iter().all(|&i| i < 32));
  }

  #[test]
  fn b2m16_matches_multi_chunk_boundaries() {
    // Sanity check across 0, 1, 16384, 16385, 40000 byte activation tensors.
    let mut prev = b2m16_root(&[]);
    for size in [1usize, 16_384, 16_385, 40_000] {
      let data: Vec<u8> = (0..size)
        .map(|i| u8::try_from((i * 37 + 11) & 0xFF).expect("masked byte"))
        .collect();
      let h = b2m16_root(&data);
      assert_ne!(h, prev);
      prev = h;
    }
  }

  /// Pinned cross-language KATs generated directly by Pure Lean 4 (`Ix.Zkml.Tests.dumpKats`).
  /// Guarantees 100% bit-exact parity across `Ix/Zkml/{LayerMerkle,Receipt,SlpPolicy}.lean`
  /// and `crates/ix-zkml-bisect`.
  #[test]
  fn cross_language_lean_kat_byte_exact() {
    let expected = [
      "LAYER_MERKLE_ROOT_32=119cd5a2b0acf7fadcfaebf65b3938057f7c270e4d855595923469c286b8c719a8d63492c6b7d4b63db9cb47ff22b60094cfbb804a4fa354c48919c417307035",
      "OPEN_17_SIBLINGS_COUNT=6",
      "OPEN_17_SIB_0=0ebb5e09d419db1a3abd6838f32fe0889a142404b7d0239d6248ed8a10051a04f7077026eb676919be153e0c7a1c0c2543a50738b903c0867e3945b35af1f8b2",
      "OPEN_17_SIB_1=52105448f4b015b9d3c9d89ad6fc31f31ea01ebad9dec7c3bc88f0c291e660e704b89a898ee882cc0965e763b3890723ca318c3b9f56fc1b9bbab41c44ad990a",
      "OPEN_17_SIB_2=9b0b8c7910fd92d5e435996262afdedfff805b19fc39d16f8a2d69a698cd97b3dfc791bc52f07edbf766ea6c19e41da05320ea0a038ad28ab5efcc44bf07105f",
      "OPEN_17_SIB_3=f5074bbf43e1255572a0a2f688e0b0ebd3aa67ef17fda6f180427e5890ce07e1bad2fbd67129e2bb7ed2aac6fcb363d9679728a38e3196ff49ba82720104165f",
      "OPEN_17_SIB_4=6137e20adaf4163653a14b2836cc3d60624b75517b8ef5c03bbb993b8cb8a6b339017622488c407e894e321fa445cdcf855da047c927df5732133b2552d8d4b9",
      "OPEN_17_SIB_5=dbc35271a74da09c2615aa287e96266178ce6aafa725af0e723fdf151130313a51b80e14908e04b22a4b773aac72ae77c2beffb3dac080e706edec03050332bd",
      "RECEIPT_FULLZK_LEN=428",
      "RECEIPT_FULLZK_SIGNING_DIGEST=4729d2ca53ca7cc583cf6bdffd8e347e37f2b3b9963990ef5cee3a762fc1757ff2bee2f002707f7bca613f6b332610dcc2c8d1b8a51c834454a1bfb82a58678e",
      "RECEIPT_FULLZK_WIRE_HEX=ea06000601010807060504030201181716151413121128272625242322213837363534333231484746454443424158575655545352516867666564636261787776757473727188878685848382819897969594939291a8a7a6a5a4a3a2a1b8b7b6b5b4b3b2b1c8c7c6c5c4c3c2c1d8d7d6d5d4d3d2d1e8e7e6e5e4e3e2e1f8f7f6f5f4f3f2f1bebafecaefbeaddeefcdab89674523011032547698badcfe78695a4b3c2d1e0ff0e1d2c3b4a59687e0ac6824df9b57133175b9fd4286ca0eaa55aa55aa55aa5555aa55aa55aa55aa807060504030201001020304050607082233445566778899998877665544332288776655443322111122334455667788ff00ff00ff00ff0020000000119cd5a2b0acf7fadcfaebf65b3938057f7c270e4d855595923469c286b8c719a8d63492c6b7d4b63db9cb47ff22b60094cfbb804a4fa354c48919c417307035efcdab89674523011032547698badcfe7766554433221100ffeeddccbbaa9988400074f8ac84c7c3a6468bcc55cd1290a5fae0c42ac8613a33e56bdaefa8a97e75c15aad797b93b036f9e051aa880507862c2b5cae5761e2a1a8055901d3b443e0a8",
      "RECEIPT_BISECT_LEN=428",
      "RECEIPT_BISECT_SIGNING_DIGEST=77748f6f3dfd5bb472b9aeb1804b3fd0c10cb89d248bbe10cf9d4fbcc7ebcac1093fe9e7fe47ed276b27104b7561e3486ac417119473c784e70be1211160bdfb",
      "RECEIPT_BISECT_WIRE_HEX=ea06000602010807060504030201181716151413121128272625242322213837363534333231484746454443424158575655545352516867666564636261787776757473727188878685848382819897969594939291a8a7a6a5a4a3a2a1b8b7b6b5b4b3b2b1c8c7c6c5c4c3c2c1d8d7d6d5d4d3d2d1e8e7e6e5e4e3e2e1f8f7f6f5f4f3f2f1bebafecaefbeaddeefcdab89674523011032547698badcfe78695a4b3c2d1e0ff0e1d2c3b4a59687e0ac6824df9b57133175b9fd4286ca0eaa55aa55aa55aa5555aa55aa55aa55aa807060504030201001020304050607082233445566778899998877665544332288776655443322111122334455667788ff00ff00ff00ff0020000000119cd5a2b0acf7fadcfaebf65b3938057f7c270e4d855595923469c286b8c719a8d63492c6b7d4b63db9cb47ff22b60094cfbb804a4fa354c48919c417307035efcdab89674523011032547698badcfe7766554433221100ffeeddccbbaa99884000075c69d30f26ea64b08a50a59a7f07515a1c49d16d8eb64bec562fd4f42b3d78ba1dce9a891e2d89122867306554ca5981d71e846c4435e524e1b7f1db71ea6d",
      "RECEIPT_SLP_LEN=428",
      "RECEIPT_SLP_SIGNING_DIGEST=b425e1e07ab483e68585420e39269c3e7f6490bcb46c7a4ae523a274bbcbb122029b154abb4c5e523611837c94668687a7b03b4ee5c380931591df7af685f129",
      "RECEIPT_SLP_WIRE_HEX=ea06000603010807060504030201181716151413121128272625242322213837363534333231484746454443424158575655545352516867666564636261787776757473727188878685848382819897969594939291a8a7a6a5a4a3a2a1b8b7b6b5b4b3b2b1c8c7c6c5c4c3c2c1d8d7d6d5d4d3d2d1e8e7e6e5e4e3e2e1f8f7f6f5f4f3f2f1bebafecaefbeaddeefcdab89674523011032547698badcfe78695a4b3c2d1e0ff0e1d2c3b4a59687e0ac6824df9b57133175b9fd4286ca0eaa55aa55aa55aa5555aa55aa55aa55aa807060504030201001020304050607082233445566778899998877665544332288776655443322111122334455667788ff00ff00ff00ff0020000000119cd5a2b0acf7fadcfaebf65b3938057f7c270e4d855595923469c286b8c719a8d63492c6b7d4b63db9cb47ff22b60094cfbb804a4fa354c48919c417307035efcdab89674523011032547698badcfe7766554433221100ffeeddccbbaa998840002a84155c75dc9bb6c87c7127448ed89b12e8f6558dc38aad94d1276d0f9384c5bea94dc14ae3f8690af14fb83cf89f845f49f9a4559a280130577c5574f64e96",
      "SLP_INDICES_8=15,21,3,10,13,30,3,18",
      "IX_ZKML_TESTS_OK",
    ]
    .join("\n");
    assert_eq!(kat::format_kat_dump(), expected);
  }
}
