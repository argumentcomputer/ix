import Ix.Cert.MultiStarkSource.ByteStream
import Ix.Cert.MultiStarkSource.Goldilocks
import Ix.Cert.MultiStarkSource.Blake3
import Ix.Cert.MultiStarkSource.Blake3KeyedLoop
import Ix.Cert.MultiStarkSource.Mmcs
import Ix.Cert.MultiStarkSource.FriFold
import Ix.Cert.MultiStarkSource.Sample
import Ix.Cert.MultiStarkSource.Rows
import Ix.Cert.MultiStarkSource.SampleField
import Ix.Cert.MultiStarkSource.LeafHash

set_option autoImplicit false

/-! # Audit of the aggregator's precompile contracts

For each headline contract of `Ix.Cert.MultiStarkSource`, the axioms it depends on (at most
`propext`, `Classical.choice`, `Quot.sound`) and its exact statement. A change to a contract's
statement or a new axiom in its proof fails the corresponding `#guard_msgs`. -/

/-- info: 'MultiStarkSource.Aggregate.Leaf.read_u8_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Leaf.read_u8_at_spec

/-- info: @MultiStarkSource.Aggregate.Leaf.read_u8_at_spec : ∀ {i : MultiStark.F} {r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u8_at" [Aiur.Value.field i] h
      r h' →
    ∃ b, r = Aiur.Value.tuple [MultiStarkSource.Aggregate.Leaf.byteV b, Aiur.Value.field (i + 1)] ∧ h' = h
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Leaf.read_u8_at_spec

/-- info: 'MultiStarkSource.Aggregate.Leaf.read_u64_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Leaf.read_u64_at_spec

/-- info: @MultiStarkSource.Aggregate.Leaf.read_u64_at_spec : ∀ {i : MultiStark.F} {r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "ProofDeserialize::read_u64_at" [Aiur.Value.field i]
      h r h' →
    ∃ b0 b1 b2 b3 b4 b5 b6 b7,
      r =
          Aiur.Value.tuple
            [Aiur.Value.tuple
                [MultiStarkSource.Aggregate.Leaf.byteV b0, MultiStarkSource.Aggregate.Leaf.byteV b1,
                  MultiStarkSource.Aggregate.Leaf.byteV b2, MultiStarkSource.Aggregate.Leaf.byteV b3,
                  MultiStarkSource.Aggregate.Leaf.byteV b4, MultiStarkSource.Aggregate.Leaf.byteV b5,
                  MultiStarkSource.Aggregate.Leaf.byteV b6, MultiStarkSource.Aggregate.Leaf.byteV b7],
              Aiur.Value.field (i + 8)] ∧
        h' = h
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Leaf.read_u64_at_spec

/-- info: 'MultiStarkSource.Aggregate.Leaf.read_byte_stream_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Leaf.read_byte_stream_spec

/-- info: MultiStarkSource.Aggregate.Leaf.read_byte_stream_spec : ∀ (n : ℕ) {ch idx r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  n < 4294967296 →
    Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [ch, idx, Aiur.Value.field ↑n] h r h' →
      h.Extends h' ∧ ∃ bytes, bytes.length = n ∧ MultiStarkSource.Aggregate.Leaf.Stream h' bytes r
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Leaf.read_byte_stream_spec

/-- info: 'MultiStarkSource.Aggregate.Field.gl_add_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Field.gl_add_spec

/-- info: @MultiStarkSource.Aggregate.Field.gl_add_spec : ∀ {a b : MultiStark.F} {r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Goldilocks::gl_add"
      [Aiur.Value.field a, Aiur.Value.field b] h r h' →
    r = Aiur.Value.field (a + b) ∧ h' = h
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Field.gl_add_spec

/-- info: 'MultiStarkSource.Aggregate.Field.gl_sub_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Field.gl_sub_spec

/-- info: @MultiStarkSource.Aggregate.Field.gl_sub_spec : ∀ {a b : MultiStark.F} {r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Goldilocks::gl_sub"
      [Aiur.Value.field a, Aiur.Value.field b] h r h' →
    r = Aiur.Value.field (a - b) ∧ h' = h
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Field.gl_sub_spec

/-- info: 'MultiStarkSource.Aggregate.Field.gl_mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Field.gl_mul_spec

/-- info: @MultiStarkSource.Aggregate.Field.gl_mul_spec : ∀ {a b : MultiStark.F} {r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Goldilocks::gl_mul"
      [Aiur.Value.field a, Aiur.Value.field b] h r h' →
    r = Aiur.Value.field (a * b) ∧ h' = h
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Field.gl_mul_spec

/-- info: 'MultiStarkSource.Aggregate.Field.gl_inverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Field.gl_inverse_spec

/-- info: @MultiStarkSource.Aggregate.Field.gl_inverse_spec : ∀ {x : MultiStark.F} {r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Goldilocks::gl_inverse" [Aiur.Value.field x] h r
      h' →
    r = Aiur.Value.field x⁻¹ ∧ h' = h
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Field.gl_inverse_spec

/-- info: 'MultiStarkSource.Aggregate.Field.gl_inv_nonzero_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Field.gl_inv_nonzero_spec

/-- info: @MultiStarkSource.Aggregate.Field.gl_inv_nonzero_spec : ∀ {x : MultiStark.F} {r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Goldilocks::gl_inv_nonzero" [Aiur.Value.field x] h r
      h' →
    x ≠ 0 ∧ r = Aiur.Value.field x⁻¹ ∧ h' = h
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Field.gl_inv_nonzero_spec

/-- info: 'MultiStarkSource.Aggregate.Field.eg_add_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Field.eg_add_spec

/-- info: @MultiStarkSource.Aggregate.Field.eg_add_spec : ∀ {a b : Ix.Cert.MultiStark.K} {r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Goldilocks::eg_add"
      [MultiStarkSource.Aggregate.Field.egV a, MultiStarkSource.Aggregate.Field.egV b] h r h' →
    r = MultiStarkSource.Aggregate.Field.egV (a + b) ∧ h' = h
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Field.eg_add_spec

/-- info: 'MultiStarkSource.Aggregate.Field.eg_sub_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Field.eg_sub_spec

/-- info: @MultiStarkSource.Aggregate.Field.eg_sub_spec : ∀ {a b : Ix.Cert.MultiStark.K} {r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Goldilocks::eg_sub"
      [MultiStarkSource.Aggregate.Field.egV a, MultiStarkSource.Aggregate.Field.egV b] h r h' →
    r = MultiStarkSource.Aggregate.Field.egV (a - b) ∧ h' = h
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Field.eg_sub_spec

/-- info: 'MultiStarkSource.Aggregate.Field.eg_mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Field.eg_mul_spec

/-- info: @MultiStarkSource.Aggregate.Field.eg_mul_spec : ∀ {a b : Ix.Cert.MultiStark.K} {r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Goldilocks::eg_mul"
      [MultiStarkSource.Aggregate.Field.egV a, MultiStarkSource.Aggregate.Field.egV b] h r h' →
    r = MultiStarkSource.Aggregate.Field.egV (a * b) ∧ h' = h
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Field.eg_mul_spec

/-- info: 'MultiStarkSource.Aggregate.Field.eg_inverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Field.eg_inverse_spec

/-- info: @MultiStarkSource.Aggregate.Field.eg_inverse_spec : ∀ {a : Ix.Cert.MultiStark.K} {r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Goldilocks::eg_inverse"
      [MultiStarkSource.Aggregate.Field.egV a] h r h' →
    r = MultiStarkSource.Aggregate.Field.egV a⁻¹ ∧ h' = h
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Field.eg_inverse_spec

/-- info: 'MultiStarkSource.Aggregate.Hash.hash_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Hash.hash_spec

/-- info: @MultiStarkSource.Aggregate.Hash.hash_spec : ∀ {bytes : List UInt8} {inp r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Blake3::hash" [inp] h r h' →
    MultiStarkSource.Aggregate.Leaf.Stream h bytes inp →
      h.Extends h' ∧ r = IxVM.Refinement.Ingress.vecV (Aiur.Library.Blake3.hashModel bytes)
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Hash.hash_spec

/-- info: 'MultiStarkSource.Aggregate.Hash.hash_digest_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Hash.hash_digest_spec

/-- info: @MultiStarkSource.Aggregate.Hash.hash_digest_spec : ∀ {bytes : List UInt8} {inp r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Blake3::hash" [inp] h r h' →
    MultiStarkSource.Aggregate.Leaf.Stream h bytes inp →
      Blake3.Pure.NativeInput bytes →
        h.Extends h' ∧
          r = IxVM.Refinement.Ingress.vecV (Aiur.Library.Blake3.hashModel bytes) ∧
            Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Hash.hash_digest_spec

/-- info: 'MultiStarkSource.Aggregate.Keyed.compress_layer_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Keyed.compress_layer_spec

/-- info: MultiStarkSource.Aggregate.Keyed.compress_layer_spec : ∀ (key : Blake3.Pure.CV) (st : List Blake3.Pure.CV)
  {kp p r : Aiur.SourceValue MultiStark.F} {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "StarkHash::b3_dk_compress_layer" [kp, p] h r h' →
    Aiur.loadValue h kp = Except.ok (IxVM.Refinement.Ingress.vecV key) →
      IxVM.Refinement.Ingress.Stack h st p →
        h.Extends h' ∧ r = IxVM.Refinement.Ingress.vecV (MultiStarkSource.Keyed.clM key st)
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Keyed.compress_layer_spec

/-- info: 'MultiStarkSource.Aggregate.Keyed.hash_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Keyed.hash_spec

/-- info: @MultiStarkSource.Aggregate.Keyed.hash_spec : ∀ {key : Blake3.Pure.CV} {bytes : List UInt8}
  {kp inp r : Aiur.SourceValue MultiStark.F} {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "StarkHash::b3_dk_hash" [kp, inp] h r h' →
    Aiur.loadValue h kp = Except.ok (IxVM.Refinement.Ingress.vecV key) →
      MultiStarkSource.Aggregate.Leaf.Stream h bytes inp →
        Blake3.Pure.NativeInput bytes →
          h.Extends h' ∧ r = IxVM.Refinement.Ingress.vecV (Ix.Cert.MultiStark.digestCVWith key 64 bytes)
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Keyed.hash_spec

/-- info: 'MultiStarkSource.Aggregate.Keyed.hash_domain_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Keyed.hash_domain_spec

/-- info: MultiStarkSource.Aggregate.Keyed.hash_domain_spec : ∀ (d : Cryptix.CertiFRI.P3.Blake3Domain),
  d.domainFlags = 64 →
    ∀ {bytes : ByteArray} {kp inp r : Aiur.SourceValue MultiStark.F} {h h' : Aiur.Heap MultiStark.F},
      Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "StarkHash::b3_dk_hash" [kp, inp] h r h' →
        Aiur.loadValue h kp = Except.ok (IxVM.Refinement.Ingress.vecV (Ix.Cert.MultiStark.digestToCV d.keyWords)) →
          MultiStarkSource.Aggregate.Leaf.Stream h bytes.data.toList inp →
            bytes.size < 2 ^ 64 →
              h.Extends h' ∧
                ∃ cv,
                  r = IxVM.Refinement.Ingress.vecV cv ∧
                    (d.hash bytes).toBytes = { data := (Blake3.Pure.cvBytes cv).toArray }
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Keyed.hash_domain_spec

/-- info: 'MultiStarkSource.Aggregate.Keyed.hash_transcriptBatch_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Keyed.hash_transcriptBatch_spec

/-- info: @MultiStarkSource.Aggregate.Keyed.hash_transcriptBatch_spec : ∀ {bytes : ByteArray}
  {kp inp r : Aiur.SourceValue MultiStark.F} {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "StarkHash::b3_dk_hash" [kp, inp] h r h' →
    Aiur.loadValue h kp =
        Except.ok
          (IxVM.Refinement.Ingress.vecV
            (Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.Blake3Domain.transcriptBatch.keyWords)) →
      MultiStarkSource.Aggregate.Leaf.Stream h bytes.data.toList inp →
        bytes.size < 2 ^ 64 →
          h.Extends h' ∧
            ∃ cv,
              r = IxVM.Refinement.Ingress.vecV cv ∧
                (Cryptix.CertiFRI.P3.Blake3Domain.transcriptBatch.hash bytes).toBytes =
                  { data := (Blake3.Pure.cvBytes cv).toArray }
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Keyed.hash_transcriptBatch_spec

/-- info: 'MultiStarkSource.Keyed.hashModelK_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Keyed.hashModelK_spec

/-- info: MultiStarkSource.Keyed.hashModelK_spec : ∀ (key : Blake3.Pure.CV) (input : List UInt8),
  Blake3.Pure.NativeInput input →
    MultiStarkSource.Keyed.hashModelK key input = Ix.Cert.MultiStark.digestCVWith key 64 input
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Keyed.hashModelK_spec

/-- info: 'MultiStarkSource.Aggregate.Mmcs.mmcs_compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Mmcs.mmcs_compress_spec

/-- info: @MultiStarkSource.Aggregate.Mmcs.mmcs_compress_spec : ∀ {a b : Cryptix.CertiFRI.P3.Digest}
  {ap bp r : Aiur.SourceValue MultiStark.F} {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Mmcs::mmcs_compress" [ap, bp] h r h' →
    Aiur.loadValue h ap = Except.ok (MultiStarkSource.Aggregate.Mmcs.digV (Ix.Cert.MultiStark.digestToCV a)) →
      Aiur.loadValue h bp = Except.ok (MultiStarkSource.Aggregate.Mmcs.digV (Ix.Cert.MultiStark.digestToCV b)) →
        h' =
            h ++
              [MultiStarkSource.Aggregate.Mmcs.digV
                  (Ix.Cert.MultiStark.digestToCV (Cryptix.CertiFRI.P3.Blake3Domain.merkleCompress.hashPair a b))] ∧
          r =
            Aiur.Value.ptr
              (Aiur.Value.type
                (MultiStarkSource.Aggregate.Mmcs.digV
                  (Ix.Cert.MultiStark.digestToCV (Cryptix.CertiFRI.P3.Blake3Domain.merkleCompress.hashPair a b))))
              (List.length h)
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Mmcs.mmcs_compress_spec

/-- info: 'MultiStarkSource.Aggregate.FriFold.fri_fold2_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.FriFold.fri_fold2_spec

/-- info: @MultiStarkSource.Aggregate.FriFold.fri_fold2_spec : ∀ {bits : List MultiStark.F} {k : ℕ},
  k + 1 ≤ 32 →
    ∀ {β e₀ e₁ : Ix.Cert.MultiStark.K} {ip r : Aiur.SourceValue MultiStark.F} {h h' : Aiur.Heap MultiStark.F},
      Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Pcs::fri_fold2"
          [ip, Aiur.Value.field ↑k, MultiStarkSource.Aggregate.Field.egV β, MultiStarkSource.Aggregate.Field.egV e₀,
            MultiStarkSource.Aggregate.Field.egV e₁]
          h r h' →
        MultiStarkSource.Aggregate.FriFold.FList h bits ip →
          MultiStarkSource.Aggregate.FriFold.expBits (MultiStarkSource.Aggregate.FriFold.tg (k + 1)) bits.reverse ≠ 0 ∧
            h.Extends h' ∧
              r =
                MultiStarkSource.Aggregate.Field.egV
                  (Cryptix.CertiFRI.Compiled.foldRow β
                    (Cryptix.CertiFRI.P3.Fp3Model.embedHom
                      (MultiStarkSource.Aggregate.FriFold.expBits (MultiStarkSource.Aggregate.FriFold.tg (k + 1))
                        bits.reverse))
                    e₀ e₁)
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.FriFold.fri_fold2_spec

/-- info: 'MultiStarkSource.Aggregate.Sample.ch_sample8_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Sample.ch_sample8_spec

/-- info: @MultiStarkSource.Aggregate.Sample.ch_sample8_spec : ∀ {inp out : List UInt8} (e : Bool)
  {ip op r : Aiur.SourceValue MultiStark.F} {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Transcript::ch_sample8" [ip, op] h r h' →
    MultiStarkSource.Aggregate.Leaf.Stream h inp ip →
      MultiStarkSource.Aggregate.Leaf.Stream h out op →
        inp.length < 2 ^ 64 →
          h.Extends h' ∧
            ∃ i' o',
              r =
                  Aiur.Value.tuple
                    [Aiur.Value.tuple
                        (List.map IxVM.Refinement.Ingress.bv
                          (MultiStarkSource.Sample.sampleByteN
                              (Cryptix.CertiFRI.P3.blake3Transcript Cryptix.CertiFRI.P3.DomainSep.v6Batch) 8
                              { input := { data := inp.toArray }, output := out, exhausted := e }).1),
                      i', o'] ∧
                MultiStarkSource.Aggregate.Leaf.Stream h'
                    (MultiStarkSource.Sample.sampleByteN (Cryptix.CertiFRI.P3.blake3Transcript Cryptix.CertiFRI.P3.DomainSep.v6Batch) 8
                              { input := { data := inp.toArray }, output := out, exhausted := e }).2.input.data.toList
                    i' ∧
                  MultiStarkSource.Aggregate.Leaf.Stream h'
                    (MultiStarkSource.Sample.sampleByteN (Cryptix.CertiFRI.P3.blake3Transcript Cryptix.CertiFRI.P3.DomainSep.v6Batch) 8
                          { input := { data := inp.toArray }, output := out, exhausted := e }).2.output
                    o'
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Sample.ch_sample8_spec

/-- info: 'MultiStarkSource.Sample.sampleWord_toNat' depends on axioms: [propext, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Sample.sampleWord_toNat

/-- info: MultiStarkSource.Sample.sampleWord_toNat : ∀ (hash : ByteArray → ByteArray) (s : Cryptix.CertiFRI.P3.ChallengerState),
  (Cryptix.CertiFRI.P3.ChallengerState.sampleWord hash s).1.toNat =
    MultiStarkSource.Sample.leNat (MultiStarkSource.Sample.sampleByteN hash 8 s).1
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Sample.sampleWord_toNat

/-- info: 'MultiStarkSource.Sample.sampleBaseWith_reject' depends on axioms: [propext, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Sample.sampleBaseWith_reject

/-- info: MultiStarkSource.Sample.sampleBaseWith_reject : ∀ (hash : ByteArray → ByteArray) (fuel : ℕ)
  (s : Cryptix.CertiFRI.P3.ChallengerState),
  s.exhausted = false →
    Cryptix.CertiFRI.P3.Goldilocks.order ≤ MultiStarkSource.Sample.leNat (MultiStarkSource.Sample.sampleByteN hash 8 s).1 →
      Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith hash (fuel + 1) s =
        Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith hash fuel (MultiStarkSource.Sample.sampleByteN hash 8 s).2
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Sample.sampleBaseWith_reject

/-- info: 'MultiStarkSource.Sample.sampleBaseWith_accept' depends on axioms: [propext, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Sample.sampleBaseWith_accept

/-- info: MultiStarkSource.Sample.sampleBaseWith_accept : ∀ (hash : ByteArray → ByteArray) (fuel : ℕ)
  (s : Cryptix.CertiFRI.P3.ChallengerState),
  s.exhausted = false →
    MultiStarkSource.Sample.leNat (MultiStarkSource.Sample.sampleByteN hash 8 s).1 < Cryptix.CertiFRI.P3.Goldilocks.order →
      ∃ a,
        a.toNat = MultiStarkSource.Sample.leNat (MultiStarkSource.Sample.sampleByteN hash 8 s).1 ∧
          Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith hash (fuel + 1) s =
            some (a, (MultiStarkSource.Sample.sampleByteN hash 8 s).2)
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Sample.sampleBaseWith_accept

/-- info: 'MultiStarkSource.Aggregate.Rows.gl_lt_p_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Rows.gl_lt_p_spec

/-- info: @MultiStarkSource.Aggregate.Rows.gl_lt_p_spec : ∀ {w : UInt64} {r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Goldilocks::gl_lt_p"
      [IxVM.Refinement.Ingress.u64v w] h r h' →
    r = Aiur.Value.field (Ix.Cert.MultiStarkRefinement.glLtPModel fun i => IxVM.Refinement.Ingress.u64b w ↑i) ∧ h' = h
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Rows.gl_lt_p_spec

/-- info: 'MultiStarkSource.Aggregate.Rows.b3_rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Rows.b3_rows_spec

/-- info: @MultiStarkSource.Aggregate.Rows.b3_rows_spec : ∀ {rs : List (List UInt64)} {rp r : Aiur.SourceValue MultiStark.F}
  {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "StarkHash::b3_rows" [rp] h r h' →
    MultiStarkSource.Aggregate.Rows.RowList h rs rp →
      (∀ q ∈ rs, q ≠ []) →
        (MultiStarkSource.Keyed.flatBytes rs.flatten).length < 2 ^ 64 →
          h.Extends h' ∧
            (∀ x ∈ rs.flatten, x.toNat < Cryptix.CertiFRI.P3.Goldilocks.order) ∧
              ∃ cv,
                r = IxVM.Refinement.Ingress.vecV cv ∧
                  (Cryptix.CertiFRI.P3.Blake3Domain.merkleLeaf.hash
                        { data := (MultiStarkSource.Keyed.flatBytes rs.flatten).toArray }).toBytes =
                    { data := (Blake3.Pure.cvBytes cv).toArray }
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Rows.b3_rows_spec

/-- info: 'MultiStarkSource.Aggregate.Rows.b3_rows_goldilocks_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Rows.b3_rows_goldilocks_spec

/-- info: @MultiStarkSource.Aggregate.Rows.b3_rows_goldilocks_spec : ∀ {gs : List (List Cryptix.CertiFRI.P3.Goldilocks)}
  {rp r : Aiur.SourceValue MultiStark.F} {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "StarkHash::b3_rows" [rp] h r h' →
    MultiStarkSource.Aggregate.Rows.RowList h (List.map (fun x => List.map (fun x => x.val) x) gs) rp →
      (∀ q ∈ gs, q ≠ []) →
        8 * gs.flatten.length < 2 ^ 64 →
          h.Extends h' ∧
            ∃ cv,
              r = IxVM.Refinement.Ingress.vecV cv ∧
                (Cryptix.CertiFRI.P3.Blake3Domain.merkleLeaf.hash (Cryptix.CertiFRI.P3.Hashers.rowBytes gs.flatten.toArray)).toBytes =
                  { data := (Blake3.Pure.cvBytes cv).toArray }
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Rows.b3_rows_goldilocks_spec

/-- info: 'MultiStarkSource.Aggregate.Rows.b3_rows_rowBytes_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Rows.b3_rows_rowBytes_spec

/-- info: @MultiStarkSource.Aggregate.Rows.b3_rows_rowBytes_spec : ∀ {rs : List (List UInt64)}
  {rp r : Aiur.SourceValue MultiStark.F} {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "StarkHash::b3_rows" [rp] h r h' →
    MultiStarkSource.Aggregate.Rows.RowList h rs rp →
      (∀ q ∈ rs, q ≠ []) →
        (MultiStarkSource.Keyed.flatBytes rs.flatten).length < 2 ^ 64 →
          h.Extends h' ∧
            ∃ gs,
              List.map (fun x => List.map (fun x => x.val) x) gs = rs ∧
                ∃ cv,
                  r = IxVM.Refinement.Ingress.vecV cv ∧
                    (Cryptix.CertiFRI.P3.Blake3Domain.merkleLeaf.hash
                          (Cryptix.CertiFRI.P3.Hashers.rowBytes gs.flatten.toArray)).toBytes =
                      { data := (Blake3.Pure.cvBytes cv).toArray }
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Rows.b3_rows_rowBytes_spec


/-- info: 'MultiStarkSource.Aggregate.Sample.ch_sample_field_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Sample.ch_sample_field_spec

/-- info: @MultiStarkSource.Aggregate.Sample.ch_sample_field_spec : ∀ {inp out : List UInt8}
  {ip op r : Aiur.SourceValue MultiStark.F} {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_field" [ip, op] h r h' →
    MultiStarkSource.Aggregate.Leaf.Stream h inp ip →
      MultiStarkSource.Aggregate.Leaf.Stream h out op →
        inp.length < 2 ^ 64 →
          h.Extends h' ∧
            ∃ k a s' i' o',
              (∀ (fuel : ℕ),
                  Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith
                      (Cryptix.CertiFRI.P3.blake3Transcript Cryptix.CertiFRI.P3.DomainSep.v6Batch) fuel
                      { input := { data := inp.toArray }, output := out } =
                    if k < fuel then some (a, s') else none) ∧
                r = Aiur.Value.tuple [IxVM.Refinement.Ingress.u64v a.val, i', o'] ∧
                  MultiStarkSource.Aggregate.Leaf.Stream h' s'.input.data.toList i' ∧
                    MultiStarkSource.Aggregate.Leaf.Stream h' s'.output o'
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Sample.ch_sample_field_spec

/-- info: 'MultiStarkSource.Aggregate.Sample.ch_sample_ext_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.Sample.ch_sample_ext_spec

/-- info: @MultiStarkSource.Aggregate.Sample.ch_sample_ext_spec : ∀ {inp out : List UInt8}
  {ip op r : Aiur.SourceValue MultiStark.F} {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Transcript::ch_sample_ext" [ip, op] h r h' →
    MultiStarkSource.Aggregate.Leaf.Stream h inp ip →
      MultiStarkSource.Aggregate.Leaf.Stream h out op →
        inp.length < 2 ^ 64 →
          h.Extends h' ∧
            ∃ k0 k1 k2 a s' i' o',
              (Cryptix.CertiFRI.P3.ChallengerState.sampleExt3? (Cryptix.CertiFRI.P3.blake3Transcript Cryptix.CertiFRI.P3.DomainSep.v6Batch)
                    { input := { data := inp.toArray }, output := out } =
                  if
                      k0 < Cryptix.CertiFRI.P3.ChallengerState.rejectionFuel ∧
                        k1 < Cryptix.CertiFRI.P3.ChallengerState.rejectionFuel ∧
                          k2 < Cryptix.CertiFRI.P3.ChallengerState.rejectionFuel then
                    some (a, s')
                  else none) ∧
                r =
                    Aiur.Value.tuple
                      [IxVM.Refinement.Ingress.u64v a.c0.val, IxVM.Refinement.Ingress.u64v a.c1.val,
                        IxVM.Refinement.Ingress.u64v a.c2.val, i', o'] ∧
                  MultiStarkSource.Aggregate.Leaf.Stream h' s'.input.data.toList i' ∧
                    MultiStarkSource.Aggregate.Leaf.Stream h' s'.output o'
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.Sample.ch_sample_ext_spec

/-- info: 'MultiStarkSource.Aggregate.LeafHash.select_rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.LeafHash.select_rows_spec

/-- info: @MultiStarkSource.Aggregate.LeafHash.select_rows_spec : ∀ {t : MultiStark.F} {rs : List (List UInt64)}
  {ls : List MultiStark.F} {rp lp r : Aiur.SourceValue MultiStark.F} {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Pcs::select_rows" [rp, lp, Aiur.Value.field t] h r
      h' →
    MultiStarkSource.Aggregate.Rows.RowList h rs rp →
      MultiStarkSource.Aggregate.FriFold.FList h ls lp →
        h.Extends h' ∧
          MultiStarkSource.Aggregate.Rows.RowList h' (MultiStarkSource.Aggregate.LeafHash.selectRows t rs ls) r
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.LeafHash.select_rows_spec

/-- info: 'MultiStarkSource.Aggregate.LeafHash.leaf_hash_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
 -/
#guard_msgs (whitespace := lax) in
#print axioms MultiStarkSource.Aggregate.LeafHash.leaf_hash_at_spec

/-- info: @MultiStarkSource.Aggregate.LeafHash.leaf_hash_at_spec : ∀ {t : MultiStark.F} {rs : List (List UInt64)}
  {ls : List MultiStark.F} {rp lp r : Aiur.SourceValue MultiStark.F} {h h' : Aiur.Heap MultiStark.F},
  Aiur.Generic.SourceSemantics.EvalFn MultiStarkSource.Aggregate.W "Pcs::leaf_hash_at" [rp, lp, Aiur.Value.field t] h r
      h' →
    MultiStarkSource.Aggregate.Rows.RowList h rs rp →
      MultiStarkSource.Aggregate.FriFold.FList h ls lp →
        8 * rs.flatten.length < 2 ^ 64 →
          h.Extends h' ∧
            ∃ gs,
              List.map (fun x => List.map (fun x => x.val) x) gs =
                  MultiStarkSource.Aggregate.LeafHash.selectRows t rs ls ∧
                Aiur.loadValue h' r =
                  Except.ok
                    (MultiStarkSource.Aggregate.Mmcs.digV
                      (Ix.Cert.MultiStark.digestToCV
                        (Cryptix.CertiFRI.P3.Blake3Domain.merkleLeaf.hash (Cryptix.CertiFRI.P3.Hashers.rowBytes gs.flatten.toArray))))
 -/
#guard_msgs (whitespace := lax) in
#check @MultiStarkSource.Aggregate.LeafHash.leaf_hash_at_spec

