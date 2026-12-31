import IxCCAiur.Compression.Oracle.RefG.NarrowRefinesG
import IxCCAiur.Compression.Oracle.Wb.OuterHopWeakG
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCompressWrapRefines

/-! # Oracle-Parametric Refinement of `MultiStark.StarkShrinkNarrow.compressWrapProgram` (`RefineG.NarrowCW`)

Lifts `Refine.Outer.StarkShrinkNarrowCompressWrapRefines` from concrete `ObsFn NarrowCW.W` to
`Oracle.ObsFnGBridge.ObsFnV6 NarrowCW.W G` against an arbitrary byte oracle
`G : CompressWrapPureG.ByteOracleFn`, tracking oracle query logs explicitly throughout:

1. **`cw_to_narrow_obsG` & `cw_to_aggr_obsG`**: lifts `NarrowCW.W → NarrowRec.W` (via
   `RefineG.AggrSlice.obsFnG_transfer cw_to_narrow_agree`) and onward to
   `MultiStarkSource.Aggregate.W` (via `RefineG.Narrow.narrow_to_aggr_obsG`), preserving both
   oracle trace `log` and (for `cw_to_narrow_obsG`) call trace `cs` verbatim.
2. **`statement_bytes_narrow_refinesG`**: drops `CompressWrap::statement_bytes` to `ObsFn` with
   `log = []` via `obsFnG_v6_toObsFn_of_closedSafe` and reuses
   `Refine.Outer.statement_bytes_narrow_refines`.
3. **`verify_root_compressWrap_narrow_obsG` & `verify_root_compressWrap_narrow_refinesGF`**:
   arbitrary-`fuel`, arbitrary-`G` refinement of `CompressWrap::verify_root`, delegating inner
   verification to `RefineG.Narrow.verify_multi_stark_proof_narrow_refinesGF_heap` with zero
   extra collision gap and tracking `verifyMultiStarkProofPureGWithLog` /
   `verifyRootBytesGWithLog` log inclusion whenever `fuel ≤ 64`.
4. **Strict fuel-64, lenient, `CallsLogged`, and prepared-program corollaries**
   (`verify_root_compressWrap_narrow_strict64G`,
   `verify_root_compressWrap_narrow_callsLoggedG`,
   `verify_root_compressWrap_narrow_prepared_strict64G`,
   `verify_root_compressWrap_narrow_lenientG`).

Strict proof hygiene: ONLY `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/
`native_decide`/`bv_decide`, zero warnings. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefineG.NarrowCW

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure CompressWrapPureG CallsLogBase
open Oracle.ObsFnGBridge Refine.LenientG
open MultiStark (F)
open Ix.Cert.IxVMBridge (Digest8)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStarkRefinement (packDigest8V05 packDigest8V05_inj addressV05_blake3Pure_size)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open Refine.Outer
open Refine.Outer.NarrowCW (W)
open RefineG.Narrow (narrow_to_aggr_obsG narrow_to_aggr_obsG_subset)

open private Refine.Outer.verify_root_cw_noControl
  Refine.Outer.reserved_eq_zero_of_tuple
  Refine.Outer.fieldArgsBoundedOn_mono
  Refine.Outer.blake3HashBytes_eq_of_packDigest8_eq
  Refine.Outer.cw_pack_digest_spec
  Refine.Outer.isNotCW_rbs
  Refine.Outer.isNotCW_b3Hash
  Refine.Outer.isNotCW_packDigest
  Refine.Outer.isNotCW_verifyMs
  Refine.Outer.isNarrow_rbs
  Refine.Outer.isNarrow_packDigest
  Refine.Outer.cwDigest8OfWords_of_digestWV_eq
  from IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCompressWrapRefines

open Ix.Cert.ProgramBridge (retainedNamesRec)
open WireBridge (ofBytes byteListLen_ofBytes digest8OfWords packDigest8_blake3Pure_eq digestWordsEqNat_self)
open Refine.StarkHash (cvV)
open Refine.Outer (verify_root_cw_noControl reserved_eq_zero_of_tuple fieldArgsBoundedOn_mono
  blake3HashBytes_eq_of_packDigest8_eq cw_pack_digest_spec isNotCW_rbs isNotCW_b3Hash
  isNotCW_packDigest isNotCW_verifyMs isNarrow_rbs isNarrow_packDigest
  cwDigest8OfWords_of_digestWV_eq fieldArgsBounded_of_retainedRec)

/-! ## Section 1: World Transfer `NarrowCW.W → NarrowRec.W` & Oracle-Free Drop -/

/-- Lift any `ObsFnV6` derivation of a non-`CompressWrap` callee (`IsNotCompressWrap`) from
`NarrowCW.W` into `NarrowRec.W`, preserving both `calls` and `log` identically. -/
theorem cw_to_narrow_obsG {G : ByteOracleFn} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log) (hnc : IsNotCompressWrap name) :
    ObsFnV6 Refine.Outer.NarrowRec.W G name args h r h' cs log :=
  RefineG.AggrSlice.obsFnG_transfer cw_to_narrow_agree ob hnc

/-- Lift any shared non-`CompressWrap` `ObsFnV6` derivation from `NarrowCW.W` directly into
`MultiStarkSource.Aggregate.W` (preserving `log` verbatim, with subset call trace). -/
theorem cw_to_aggr_obsG {G : ByteOracleFn} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log)
    (hnc : IsNotCompressWrap name) (hsh : IsNarrowShared name) :
    ∃ cs', ObsFnV6 MultiStarkSource.Aggregate.W G name args h r h' cs' log ∧ cs' ⊆ cs := by
  have obN := cw_to_narrow_obsG ob hnc
  exact ⟨_, narrow_to_aggr_obsG obN hsh, narrow_to_aggr_obsG_subset obN hsh⟩

private def cwUnsafeNames : List String :=
  [ "Pcs::compress_ordered", "Pcs::leaf_hash_at", "Pcs::inject_maybe", "Pcs::sample_ext_n",
    "Pcs::pcs_check_witness", "Pcs::pcs_betas", "Pcs::sample_query_indices",
    "Pcs::verify_commit_multi", "Pcs::pcs_fri_verify",
    "Aggregation::aggr_verify_child", "Aggregation::aggr_child_check_env_digest",
    "Aggregation::aggr_wrap", "Aggregation::aggr_pair", "Aggregation::aggr_pair_structural",
    "Aggregation::aggr_discharge_binding", "Aggregation::aggr_cross_binding",
    "Aggregation::aggr_catalog_join", "Aggregation::aggr_verify_range",
    "Aggregation::aggr_child_range", "Aggregation::aggr_range_leaf",
    "Aggregation::aggr_range_join", "Aggregation::aggr_range_root",
    "Aggregation::aggr_verify_bridge_cert", "Aggregation::aggr_dynamic_link",
    "Aggregation::aggr_discharge_eval",
    "Mmcs::mmcs_compress", "Mmcs::frontier_leaves", "Mmcs::frontier_level",
    "Mmcs::frontier_fold", "Mmcs::mmcs_verify_multi",
    "StarkVerifier::verify_shard", "StarkVerifier::verify_shards",
    "StarkVerifier::batch_challenges", "StarkVerifier::verify_batch",
    "StarkVerifier::verify_batch_at",
    "Transcript::ch_sample8", "Transcript::ch_sample_field", "Transcript::ch_sample_ext",
    "Transcript::ch_sample_bits", "Transcript::batch_fiat_shamir",
    "Transcript::pinned_fiat_shamir", "Transcript::shard_fiat_shamir",
    "MultiStark::ix_aggr", "MultiStark::verify_multi_stark_proof",
    "CompressWrap::verify_root" ]

private def cwUnsafeKeys : List Nat := cwUnsafeNames.map nameKey

private def isCwSafeName (s : String) : Bool :=
  !v6IsOracle s && isPlainName s && !cwUnsafeKeys.contains (nameKey s)

private def checkClosedSafeCw (prog : Generic.Program F) : Bool :=
  prog.functions.all fun f =>
    cwUnsafeKeys.contains (nameKey f.name) ||
      (!v6IsOracle f.name && isPlainName f.name &&
        (exprDirectCallees f.body).all isCwSafeName)

private theorem cw_closedSafe :
    ClosedSafe Refine.Outer.NarrowCW.program (fun s => isCwSafeName s = true) := by
  have h : checkClosedSafeCw Refine.Outer.NarrowCW.program = true := by decide +kernel
  unfold checkClosedSafeCw at h
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro name hs
  have hs' : v6IsOracle name = false ∧ isPlainName name = true ∧
      cwUnsafeKeys.contains (nameKey name) = false := by
    simpa [isCwSafeName, Bool.and_eq_true, Bool.not_eq_true', and_assoc] using hs
  refine ⟨hs'.1, head_ne_dollar_of_isPlainName hs'.2.1, fun f hf c hc => ?_⟩
  have hfmem : f ∈ Refine.Outer.NarrowCW.program.functions := List.mem_of_find?_eq_some hf
  have hfname : f.name = name :=
    beq_iff_eq.mp (List.find?_some (p := fun g : Aiur.Generic.Function F => g.name == name) hf)
  rcases h f hfmem with hbad | ⟨⟨-, -⟩, hdeps⟩
  · rw [hfname, hs'.2.2] at hbad
    cases hbad
  · exact hdeps c hc

private theorem cw_drop_plain_log {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r h' cs log)
    (hsafe : isCwSafeName name = true := by decide +kernel) :
    ObsFn W name args h r h' cs ∧ log = [] :=
  obsFnG_v6_toObsFn_of_closedSafe_plain (s := Refine.Outer.NarrowCW.source) cw_closedSafe hsafe ob

/-! ## Section 2: Oracle-Free `CompressWrap::statement_bytes` Refinement -/

/-- Lift `CompressWrap::statement_bytes` under `ObsFnV6 NarrowCW.W G`: drops to `ObsFn` with
`log = []` via `obsFnG_v6_toObsFn_of_closedSafe` and reuses `statement_bytes_narrow_refines`. -/
theorem statement_bytes_narrow_refinesG {G : ByteOracleFn} {kd cd : Digest32}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "CompressWrap::statement_bytes" [cvV kd, cvV cd] h r h' cs log) :
    Heap.Extends h h' ∧ Refine.RepBytes h' (statementPreimage kd cd) r ∧ log = [] := by
  obtain ⟨ob', hlog⟩ := cw_drop_plain_log ob
  obtain ⟨ext, rep⟩ := statement_bytes_narrow_refines ob'
  exact ⟨ext, rep, hlog⟩

/-! ## Section 3: Straight-Line Inversion & Refinement of `CompressWrap::verify_root` -/

private theorem cwObsArgsG_cons_lit {G : ByteOracleFn} {locals : Environment F Nat} {x : F}
    {es : List (Generic.Expr F)} {vs : List (SourceValue F)} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (a : ObsArgsG W v6IsOracle (V6OracleRel G) [] locals (.literal x :: es) h vs h' cs log) :
    ∃ vs', vs = .field x :: vs' ∧
      ObsArgsG W v6IsOracle (V6OracleRel G) [] locals es h vs' h' cs log := by
  obtain ⟨_, vs', _, _, _, _, _, rfl, d, a', hc, hl⟩ := a.cons_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := d.literal_inv
  subst hc hl
  exact ⟨vs', rfl, a'⟩

private theorem cwObsArgsG_cons_var {G : ByteOracleFn} {locals : Environment F Nat}
    {n : String} {v : SourceValue F}
    {es : List (Generic.Expr F)} {vs : List (SourceValue F)} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (a : ObsArgsG W v6IsOracle (V6OracleRel G) [] locals (.var n :: es) h vs h' cs log)
    (hlk : locals.find? (·.1 == n) = some (n, v)) :
    ∃ vs', vs = v :: vs' ∧
      ObsArgsG W v6IsOracle (V6OracleRel G) [] locals es h vs' h' cs log := by
  obtain ⟨_, vs', _, _, _, _, _, rfl, d, a', hc, hl⟩ := a.cons_inv
  obtain ⟨l, rfl, rfl, rfl⟩ := d.var_inv
  rw [hlk] at l
  injection l with hp
  injection hp with _ hv
  subst hv hc hl
  exact ⟨vs', rfl, a'⟩

private theorem cwG_let_hint_pair_inv {G : ByteOracleFn} {locals : Environment F Nat}
    {n1 n2 ch : String} {k0 k1 : F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (d : ObsExprG W v6IsOracle (V6OracleRel G) [] locals
      (.letValue (.tuple [.bind n1, .bind n2])
        (.hint (.tuple [.field, .field]) (.tuple [.literal k0, .literal k1]) ch)
        rest) h r h' cs log) :
    ∃ (x1 x2 : F),
      ObsExprG W v6IsOracle (V6OracleRel G) []
        ((n1, .field x1) :: (n2, .field x2) :: locals) rest h r h' cs log := by
  obtain ⟨_, _, _, _, _, _, _, dh, mt, drest, hc, hl⟩ := d.letValue_inv
  obtain ⟨_, _, dk, ht, rfl⟩ := dh.hint_inv
  obtain ⟨_, ak, rfl⟩ := dk.tuple_inv
  obtain ⟨_, rfl, ak1⟩ := cwObsArgsG_cons_lit ak
  obtain ⟨_, rfl, ak2⟩ := cwObsArgsG_cons_lit ak1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ak2.nil_inv
  obtain ⟨x1, x2, hcv⟩ := Refine.Outer.hint_pair_fields (w := Refine.Outer.NarrowCW.source)
    (by simpa [Generic.Ty.subst, Generic.Ty.toCore] using ht)
  rw [hcv] at mt
  obtain ⟨vs, hv, hlen, ml⟩ := matchPattern_tuple_inv mt
  rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml
  subst ml hc hl
  exact ⟨x1, x2, drest⟩

private theorem cwG_let_read_byte_stream_inv {G : ByteOracleFn} {locals : Environment F Nat}
    {outName idxName lenName : String} {tag xidx xlen : F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (d : ObsExprG W v6IsOracle (V6OracleRel G) [] locals
      (.letValue (.bind outName)
        (.call "StarkIO::read_byte_stream" (some []) [.literal tag, .var idxName, .var lenName])
        rest) h r h' cs log)
    (hIdx : locals.find? (·.1 == idxName) = some (idxName, .field xidx))
    (hLen : locals.find? (·.1 == lenName) = some (lenName, .field xlen)) :
    ∃ (bytes : SourceValue F) (m : Heap F) (cs1 cs2 : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field tag, .field xidx, .field xlen] h bytes m cs1 ∧
      ObsExprG W v6IsOracle (V6OracleRel G) [] ((outName, bytes) :: locals) rest m r h' cs2 log ∧
      cs1 ⊆ cs ∧ cs2 ⊆ cs := by
  obtain ⟨bytes, m, _, _, cs2, _, _, dc, mt, drest, hc, hl⟩ := d.letValue_inv
  obtain ⟨_, _, _, cs1, _, _, ac, ev, hca, hla⟩ := dc.call_inv
  obtain ⟨_, rfl, aa1⟩ := cwObsArgsG_cons_lit ac
  obtain ⟨_, rfl, aa2⟩ := cwObsArgsG_cons_var aa1 hIdx
  obtain ⟨_, rfl, aa3⟩ := cwObsArgsG_cons_var aa2 hLen
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aa3.nil_inv
  rw [instanceName_plain_some] at ev
  have hmt := matchPattern_bind_inv mt
  subst hmt
  obtain ⟨evO, rfl⟩ := cw_drop_plain_log ev
  subst hla hl
  have evN := cw_to_narrow_obs evO isNotCW_rbs
  exact ⟨bytes, m, _, cs2, narrow_to_aggr_obs evN isNarrow_rbs, drest,
    fun c hc' => by simp [hc, hca, narrow_to_aggr_obs_subset _ _ hc'],
    fun c hc' => by simp [hc, hc']⟩

private theorem cwG_let_blake3_hash_inv {G : ByteOracleFn} {locals : Environment F Nat}
    {outName bytesName : String} {bytesV : SourceValue F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (d : ObsExprG W v6IsOracle (V6OracleRel G) [] locals
      (.letValue (.bind outName) (.call "Blake3::hash" (some []) [.var bytesName]) rest)
      h r h' cs log)
    (hBytes : locals.find? (·.1 == bytesName) = some (bytesName, bytesV)) :
    ∃ (dh : SourceValue F) (m : Heap F) (cs1 cs2 : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [bytesV] h dh m cs1 ∧
      ObsExprG W v6IsOracle (V6OracleRel G) [] ((outName, dh) :: locals) rest m r h' cs2 log ∧
      cs2 ⊆ cs := by
  obtain ⟨dh, m, _, _, cs2, _, _, dc, mt, drest, hc, hl⟩ := d.letValue_inv
  obtain ⟨_, _, _, cs1, _, _, ac, ev, _, hla⟩ := dc.call_inv
  obtain ⟨_, rfl, aa1⟩ := cwObsArgsG_cons_var ac hBytes
  obtain ⟨rfl, rfl, rfl, rfl⟩ := aa1.nil_inv
  rw [instanceName_plain_some] at ev
  have hmt := matchPattern_bind_inv mt
  subst hmt
  obtain ⟨evO, rfl⟩ := cw_drop_plain_log ev
  subst hla hl
  exact ⟨dh, m, _, cs2, narrow_blake3_hash_to_aggr (cw_to_narrow_obs evO isNotCW_b3Hash),
    drest, fun c hc' => by simp [hc, hc']⟩

set_option maxHeartbeats 2000000 in
/-- **Straight-line inversion of `CompressWrap::verify_root` under `ObsFnV6 NarrowCW.W G`**:
every wrapper step (`read_byte_stream`, `Blake3::hash`, `statement_bytes`, `pack_digest`) is
oracle-free (`log = []`), so the entire oracle log `log` comes verbatim from the inner
`MultiStark::verify_multi_stark_proof` execution in `NarrowRec.W`. -/
theorem verify_root_compressWrap_narrow_obsG {G : ByteOracleFn}
    {resV stmtV r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G MultiStark.StarkShrinkNarrow.compressWrapEntry
      [resV, stmtV] h r h' cs log) :
    r = .tuple [] ∧
    resV = .tuple (List.replicate 8 (.field 0)) ∧
    ∃ (sidx slen cidx clen : F)
      (sbytes cbytes kdV cdV stBytes stHash kdPack cdPack : SourceValue F)
      (m1 m2 m3 m4 m5 m6 m7 m8 m9 : Heap F)
      (cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 csMs : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field 1, .field sidx, .field slen] h sbytes m1 cs1 ∧
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field 2, .field cidx, .field clen] m1 cbytes m2 cs2 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [sbytes] m2 kdV m3 cs3 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [cbytes] m3 cdV m4 cs4 ∧
      ObsFn W "CompressWrap::statement_bytes" [kdV, cdV] m4 stBytes m5 cs5 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [stBytes] m5 stHash m6 cs6 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [stHash] m6 stmtV m7 cs7 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [kdV] m7 kdPack m8 cs8 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [cdV] m8 cdPack m9 cs9 ∧
      ObsFnV6 Refine.Outer.NarrowRec.W G MultiStark.StarkShrinkNarrow.recursionEntry
        [kdPack, cdPack] m9 (.tuple []) h' csMs log ∧
      cs1 ⊆ cs ∧ cs2 ⊆ cs ∧ csMs ⊆ cs := by
  have body := ob.function_inv (s := Refine.Outer.NarrowCW.source)
    NarrowCW.CompressWrap.verify_root.lookup verify_root_cw_noControl rfl
  simp only [NarrowCW.CompressWrap.verify_root, List.map, List.zip] at body
  -- 1. assert_eq!(reserved, [0; 8])
  obtain ⟨_, m0, _, _, c1, _, _, d1b, mt1, d2, hc1, hl1⟩ := body.letValue_inv
  obtain ⟨_, a1b, ap1⟩ := d1b.builtin_inv
  obtain ⟨_, rfl, a1b1⟩ := cwObsArgsG_cons_var a1b rfl
  obtain ⟨vZero, _, m0b, _, _, _, _, rfl, dZero, a1b2, _, hl1b⟩ := a1b1.cons_inv
  obtain ⟨_, dLit0, rfl⟩ := dZero.repeat_inv
  obtain ⟨rfl, hm0b, rfl, rfl⟩ := dLit0.literal_inv
  obtain ⟨rfl, hm0, rfl, rfl⟩ := a1b2.nil_inv
  obtain ⟨hresEq, rfl⟩ := Builtin.assertEq_inv ap1
  rw [hm0b] at hm0; rw [hm0] at d2
  subst hl1b hl1
  have hmt1 := matchPattern_wildcard_inv mt1; subst hmt1
  -- 2–5. Read system_bytes (ch 1) and claims_bytes (ch 2)
  obtain ⟨sidx, slen, d3⟩ := cwG_let_hint_pair_inv d2
  obtain ⟨sbytes, m1, cs1, c3, evRbs1, d4, hsub1, hsub3⟩ := cwG_let_read_byte_stream_inv d3 rfl rfl
  obtain ⟨cidx, clen, d5⟩ := cwG_let_hint_pair_inv d4
  obtain ⟨cbytes, m2, cs2, c5, evRbs2, d6, hsub2, hsub5⟩ := cwG_let_read_byte_stream_inv d5 rfl rfl
  -- 6–7. key_digest, claims_digest
  obtain ⟨kdV, m3, cs3, c6, evH1, d7, hsub6⟩ := cwG_let_blake3_hash_inv d6 rfl
  obtain ⟨cdV, m4, cs4, c7, evH2, d8, hsub7⟩ := cwG_let_blake3_hash_inv d7 rfl
  -- 8. bytes = CompressWrap::statement_bytes(key_digest, claims_digest)
  obtain ⟨stBytes, m5, _, _, c8, _, _, d8c, mt8, d9, hc8, hl8⟩ := d8.letValue_inv
  obtain ⟨_, _, _, cs5, _, _, a8c, evStmt, _, hl8a⟩ := d8c.call_inv
  obtain ⟨_, rfl, a8c1⟩ := cwObsArgsG_cons_var a8c rfl
  obtain ⟨_, rfl, a8c2⟩ := cwObsArgsG_cons_var a8c1 rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := a8c2.nil_inv
  rw [instanceName_plain_some] at evStmt
  obtain ⟨evStmtO, rfl⟩ := cw_drop_plain_log evStmt
  subst hl8a hl8
  have hmt8 := matchPattern_bind_inv mt8; subst hmt8
  -- 9. assert_eq!(Blake3::pack_digest(Blake3::hash(bytes)), statement_digest)
  obtain ⟨_, m7, _, _, c9, _, _, d9b, mt9, d10, hc9, hl9⟩ := d9.letValue_inv
  obtain ⟨_, a9b, ap9⟩ := d9b.builtin_inv
  obtain ⟨_, _, _, _, _, _, _, rfl, d9p, a9b1, _, hl9a⟩ := a9b.cons_inv
  obtain ⟨_, m6, _, cs7, _, _, a9p, evPst, _, hl9p⟩ := d9p.call_inv
  obtain ⟨stHash, _, _, _, _, _, _, rfl, d9h, a9p1, _, hl9h⟩ := a9p.cons_inv
  obtain ⟨_, _, _, cs6, _, _, a9h, evHst, _, hl9ha⟩ := d9h.call_inv
  obtain ⟨_, rfl, a9h1⟩ := cwObsArgsG_cons_var a9h rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := a9h1.nil_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := a9p1.nil_inv
  obtain ⟨_, rfl, a9b2⟩ := cwObsArgsG_cons_var a9b1 rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := a9b2.nil_inv
  obtain ⟨hstmtEq, rfl⟩ := Builtin.assertEq_inv ap9
  subst hstmtEq
  rw [instanceName_plain_some] at evHst evPst
  obtain ⟨evHstO, rfl⟩ := cw_drop_plain_log evHst
  obtain ⟨evPstO, rfl⟩ := cw_drop_plain_log evPst
  subst hl9ha hl9h hl9p hl9a hl9
  have hmt9 := matchPattern_wildcard_inv mt9; subst hmt9
  -- 10. MultiStark::verify_multi_stark_proof(pack_digest(key_digest), pack_digest(claims_digest))
  obtain ⟨_, m10, _, _, c10, _, _, d10c, mt10, d11, hc10, hl10⟩ := d10.letValue_inv
  obtain ⟨_, _, _, csMs, lgMs, _, a10c, evMs, hca10, hl10c⟩ := d10c.call_inv
  obtain ⟨kdPack, m8, _, _, _, _, _, rfl, d10p1, a10c1, _, hl10p1⟩ := a10c.cons_inv
  obtain ⟨_, _, _, cs8, _, _, a10p1, evPk1, _, hl10p1c⟩ := d10p1.call_inv
  obtain ⟨_, rfl, a10p1nil⟩ := cwObsArgsG_cons_var a10p1 rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := a10p1nil.nil_inv
  obtain ⟨cdPack, m9, _, _, _, _, _, rfl, d10p2, a10c2, _, hl10p2⟩ := a10c1.cons_inv
  obtain ⟨_, _, _, cs9, _, _, a10p2, evPk2, _, hl10p2c⟩ := d10p2.call_inv
  obtain ⟨_, rfl, a10p2nil⟩ := cwObsArgsG_cons_var a10p2 rfl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := a10p2nil.nil_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := a10c2.nil_inv
  rw [instanceName_plain_some] at evPk1 evPk2 evMs
  obtain ⟨evPk1O, rfl⟩ := cw_drop_plain_log evPk1
  obtain ⟨evPk2O, rfl⟩ := cw_drop_plain_log evPk2
  have hmt10 := matchPattern_wildcard_inv mt10; subst hmt10
  -- 11. final `()`
  obtain ⟨_, a11, rfl⟩ := d11.tuple_inv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := a11.nil_inv
  subst hl10p1c hl10p2c hl10p1 hl10p2 hl10c hl10
  simp only [List.append_nil] at evMs ⊢
  have evMsRec := cw_to_narrow_obsG evMs isNotCW_verifyMs
  have hMsRet := (RefineG.Narrow.verify_multi_stark_proof_narrow_obsG evMsRec).1
  subst hMsRet
  have hsubC1 : c1 ⊆ cs := fun c hc => by simp [hc1, hc]
  have hsubC5 : c5 ⊆ cs := List.Subset.trans hsub5 (List.Subset.trans hsub3 hsubC1)
  have hsubC7 : c7 ⊆ cs := List.Subset.trans hsub7 (List.Subset.trans hsub6 hsubC5)
  have hsubC8 : c8 ⊆ cs := List.Subset.trans (fun c hc => by simp [hc8, hc]) hsubC7
  have hsubC9 : c9 ⊆ cs := List.Subset.trans (fun c hc => by simp [hc9, hc]) hsubC8
  refine ⟨trivial, hresEq, sidx, slen, cidx, clen, sbytes, cbytes, kdV, cdV, stBytes, stHash,
    kdPack, cdPack, _, _, _, _, _, _, _, _, _,
    cs1, cs2, cs3, cs4, cs5, _, _, _, _, csMs,
    evRbs1, evRbs2, evH1, evH2, evStmtO,
    narrow_blake3_hash_to_aggr (cw_to_narrow_obs evHstO isNotCW_b3Hash),
    narrow_to_aggr_obs (cw_to_narrow_obs evPstO isNotCW_packDigest) isNarrow_packDigest,
    narrow_to_aggr_obs (cw_to_narrow_obs evPk1O isNotCW_packDigest) isNarrow_packDigest,
    narrow_to_aggr_obs (cw_to_narrow_obs evPk2O isNotCW_packDigest) isNarrow_packDigest, evMsRec,
    List.Subset.trans hsub1 hsubC1,
    List.Subset.trans hsub2 (List.Subset.trans hsub3 hsubC1), ?_⟩
  exact fun c hc => hsubC9 (by simp [hc10, hca10, hc])

private theorem verifyRootBytesGWithLog_snd_eq_core {G : ByteOracleFn}
    {kb cb pb : ByteList} :
    (verifyRootBytesGWithLog G 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb).2 =
    (verifyBatchBytesCoreGWithLog G 1 kb cb pb).2 := by
  unfold verifyRootBytesGWithLog verifyRootBytesWithFloorGWithLog verifyBatchBytesCoreGWithLog
  dsimp only
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private theorem verifyRootBytesG_and_log_of_core {G : ByteOracleFn}
    {reserved stmtDig : Digest8} {kb cb pb : ByteArray}
    (hr : ∀ i : Fin 8, reserved i = 0)
    (hkb : kb.size < 2 ^ 64) (hcb : cb.size < 2 ^ 64)
    (hstmt : digest8OfWords
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)) = stmtDig)
    (hcore : verifyBatchBytesCoreG G 1
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1) :
    verifyRootBytesG G
      (reserved 0).val (reserved 1).val (reserved 2).val (reserved 3).val
      (reserved 4).val (reserved 5).val (reserved 6).val (reserved 7).val
      (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
      (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
    (verifyRootBytesGWithLog G
      (reserved 0).val (reserved 1).val (reserved 2).val (reserved 3).val
      (reserved 4).val (reserved 5).val (reserved 6).val (reserved 7).val
      (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
      (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2 =
    (verifyBatchBytesCoreGWithLog G 1
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2 := by
  have hkbL : byteListLen (ofBytes kb.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes, Array.length_toList]; simp only [ByteArray.size] at hkb; omega
  have hcbL : byteListLen (ofBytes cb.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes, Array.length_toList]; simp only [ByteArray.size] at hcb; omega
  have hlt := (CompressWrapSpec.computeStatementDigest_eq_pure
    (Refine.Transcript.validBytes_ofBytes kb.data.toList)
    (Refine.Transcript.validBytes_ofBytes cb.data.toList) hkbL hcbL).2
  have hword : ∀ (stmtW : Digest32Words) (i : Fin 8) (w : Nat),
      digest8OfWords stmtW = stmtDig → w < 2 ^ 32 →
      digest8OfWords stmtW i = (w : F) → (stmtDig i).val = w := by
    intro stmtW i w hst hw hi
    rw [← hst, hi]
    have hm : w < MultiStark.modulus := lt_trans hw (by decide)
    exact ZMod.val_natCast_of_lt hm
  have hdig : ∀ (stmtW : Digest32Words),
      digest8OfWords stmtW = stmtDig →
      (∀ w ∈ CompressWrapSpec.digest32WordsToList stmtW, w < 2 ^ 32) →
      (stmtDig 0).val = stmtW.w0 ∧ (stmtDig 1).val = stmtW.w1 ∧
      (stmtDig 2).val = stmtW.w2 ∧ (stmtDig 3).val = stmtW.w3 ∧
      (stmtDig 4).val = stmtW.w4 ∧ (stmtDig 5).val = stmtW.w5 ∧
      (stmtDig 6).val = stmtW.w6 ∧ (stmtDig 7).val = stmtW.w7 := by
    intro stmtW hst hlt'
    refine ⟨hword stmtW 0 stmtW.w0 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 1 stmtW.w1 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 2 stmtW.w2 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 3 stmtW.w3 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 4 stmtW.w4 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 5 stmtW.w5 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 6 stmtW.w6 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 7 stmtW.w7 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl⟩
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := hdig _ hstmt hlt
  have hrval : ∀ i : Fin 8, (reserved i).val = 0 := fun i => by rw [hr i]; rfl
  rw [hrval 0, hrval 1, hrval 2, hrval 3, hrval 4, hrval 5, hrval 6, hrval 7,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  exact ⟨WireBridgeG.OuterHopWeak.verifyRootBytesG_of_core G hcore,
    verifyRootBytesGWithLog_snd_eq_core⟩

/-- **Core oracle-parametric refinement of `CompressWrap::verify_root` in `NarrowCW.W`** at
arbitrary oracle `G : ByteOracleFn` and sampler fuel `fuel`: checks `reserved = 0^8`, refines
`"ix/compress-wrap/v1\0"` statement hashing, delegates to
`RefineG.Narrow.verify_multi_stark_proof_narrow_refinesGF_heap`, and (for `fuel ≤ 64`) yields
`verifyRootBytesG G = 1` together with full oracle trace inclusion in `log`. -/
theorem verify_root_compressWrap_narrow_refinesGF {G : ByteOracleFn} {fuel : Nat}
    {reserved stmtDig : Digest8} {value : SourceValue Fp} {heap : Heap Fp}
    {calls : List (Call Fp)} {log : List V6Entry}
    (ob : ObsFnV6 W G MultiStark.StarkShrinkNarrow.compressWrapEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
      [] value heap calls log)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (hsamp : RefineG.Transcript.SampleBoundG G fuel calls) :
    (∀ i : Fin 8, reserved i = 0) ∧
    ∃ (kb cb : ByteArray) (sd cd : Digest32Words),
      kb.size ≤ 8 * Refine.callBound + 7 ∧ cb.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      digest8OfWords (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)) =
        stmtDig ∧
      (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyMultiStarkProofPureGF G fuel sd cd
            (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          (fuel ≤ 64 →
            verifyMultiStarkProofPureG G sd cd
              (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
            verifyRootBytesG G
              (reserved 0).val (reserved 1).val (reserved 2).val (reserved 3).val
              (reserved 4).val (reserved 5).val (reserved 6).val (reserved 7).val
              (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
              (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
              (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
            (∀ e ∈ (verifyMultiStarkProofPureGWithLog G sd cd
              (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2,
              e ∈ log) ∧
            (∀ e ∈ (verifyRootBytesGWithLog G
              (reserved 0).val (reserved 1).val (reserved 2).val (reserved 3).val
              (reserved 4).val (reserved 5).val (reserved 6).val (reserved 7).val
              (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
              (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
              (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2,
              e ∈ log))) := by
  obtain ⟨_, hresT, _, _, _, _, sbytes, cbytes, kdV, cdV, stBytes, stHash, kdPack, cdPack,
    m1, m2, m3, m4, m5, m6, m7, m8, m9,
    cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9, csMs,
    evRbs1, evRbs2, evH1, evH2, evStmt, evHst, evPst, evPk1, evPk2, evMs,
    hsub1, hsub2, hsubMs⟩ := verify_root_compressWrap_narrow_obsG ob
  have hres0 : ∀ i : Fin 8, reserved i = 0 := reserved_eq_zero_of_tuple hresT
  have hfb : Refine.FieldArgsBounded calls Refine.callBound := fieldArgsBounded_of_retainedRec hb
  obtain ⟨e1, kl, hklLen, hstK⟩ := read_byte_stream_bounded evRbs1 (hfb.mono hsub1)
  obtain ⟨e2, cl, hclLen, hstC⟩ := read_byte_stream_bounded evRbs2 (hfb.mono hsub2)
  have hkl64 : kl.length < 2 ^ 64 := lt_of_le_of_lt hklLen (by decide)
  have hcl64 : cl.length < 2 ^ 64 := lt_of_le_of_lt hclLen (by decide)
  obtain ⟨e3, rfl⟩ := MultiStarkSource.Aggregate.Hash.hash_spec evH1.erase (stream_mono e2 hstK)
  obtain ⟨e4, rfl⟩ := MultiStarkSource.Aggregate.Hash.hash_spec evH2.erase (stream_mono e3 hstC)
  let kdW : Digest32 := blake3HashBytes (ofBytes kl)
  let cdW : Digest32 := blake3HashBytes (ofBytes cl)
  have hcvK : Aiur.Library.Blake3.hashModel kl = CompressWrapSpec.digest32ToCV kdW :=
    (Refine.Aggregation.digest32ToCV_blake3HashBytes kl hkl64).symm
  have hcvC : Aiur.Library.Blake3.hashModel cl = CompressWrapSpec.digest32ToCV cdW :=
    (Refine.Aggregation.digest32ToCV_blake3HashBytes cl hcl64).symm
  rw [hcvK] at evStmt evPk1
  rw [hcvC] at evStmt evPk2
  obtain ⟨-, hRepStmt⟩ := statement_bytes_narrow_refines evStmt
  obtain ⟨stL, hstEq, hstStream⟩ := hRepStmt
  have hstLen : stL.length = 84 := by
    have h1 : byteListLen (ofBytes stL) = byteListLen (statementPreimage kdW cdW) :=
      congrArg byteListLen hstEq.symm
    rw [byteListLen_ofBytes, CompressWrapSpec.statementPreimage_length] at h1
    exact h1
  have hst64 : stL.length < 2 ^ 64 := by omega
  obtain ⟨-, hstmtWV⟩ := Refine.Aggregation.pack_hash_spec hstStream hst64 evHst.erase evPst.erase
  have hstmtW : digest8OfWords (packDigest (blake3HashBytes (statementPreimage kdW cdW))) = stmtDig := by
    rw [hstEq]
    exact cwDigest8OfWords_of_digestWV_eq hstmtWV
  obtain ⟨-, rfl⟩ := cw_pack_digest_spec evPk1
  obtain ⟨-, rfl⟩ := cw_pack_digest_spec evPk2
  let kbW : ByteArray := ⟨kl.toArray⟩
  let cbW : ByteArray := ⟨cl.toArray⟩
  have hkbW64 : kbW.size < 2 ^ 64 := by simpa [kbW, ByteArray.size] using hkl64
  have hcbW64 : cbW.size < 2 ^ 64 := by simpa [cbW, ByteArray.size] using hcl64
  let aW : Digest8 := digest8OfWords (packDigest kdW)
  let bW : Digest8 := digest8OfWords (packDigest cdW)
  have hpaW : Refine.Aggregation.digestWV (packDigest kdW) = IxVM.Refinement.digest8Value aW := by
    simp only [IxVM.Refinement.digest8Value, aW, digest8OfWords, CompressWrapSpec.digest32WordsToList,
      Refine.Aggregation.digestWV, Refine.natV, List.ofFn_succ, List.ofFn_zero]
    rfl
  have hpbW : Refine.Aggregation.digestWV (packDigest cdW) = IxVM.Refinement.digest8Value bW := by
    simp only [IxVM.Refinement.digest8Value, bW, digest8OfWords, CompressWrapSpec.digest32WordsToList,
      Refine.Aggregation.digestWV, Refine.natV, List.ofFn_succ, List.ofFn_zero]
    rfl
  rw [hpaW, hpbW] at evMs
  obtain ⟨kb, cb, sd, cd, hkbSize, hcbSize, hsdEq, hkbDig, hsdA, hcdEq, hcbDig, hcdB,
    hSysOk, hClLaxOk, hClLaxRest, hacc⟩ :=
    RefineG.Narrow.verify_multi_stark_proof_narrow_refinesGF_heap evMs
      (fieldArgsBoundedOn_mono hsubMs hb) (hsamp.mono fun c hc => hsubMs hc)
  have hkb64 : kb.size < 2 ^ 64 := lt_of_le_of_lt hkbSize (by decide)
  have hcb64 : cb.size < 2 ^ 64 := lt_of_le_of_lt hcbSize (by decide)
  have hkbWDig : packDigest8V05 (AddressV05.blake3Pure kbW) = aW := by
    rw [packDigest8_blake3Pure_eq kbW hkbW64]
  have hcbWDig : packDigest8V05 (AddressV05.blake3Pure cbW) = bW := by
    rw [packDigest8_blake3Pure_eq cbW hcbW64]
  have hkdEq : blake3HashBytes (ofBytes kb.data.toList) = kdW := by
    have := blake3HashBytes_eq_of_packDigest8_eq hkb64 hkbW64 (hkbDig.trans hkbWDig.symm)
    simpa [kbW, kdW] using this
  have hcdEq' : blake3HashBytes (ofBytes cb.data.toList) = cdW := by
    have := blake3HashBytes_eq_of_packDigest8_eq hcb64 hcbW64 (hcbDig.trans hcbWDig.symm)
    simpa [cbW, cdW] using this
  have hstmtInner :
      digest8OfWords (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)) =
        stmtDig := by
    unfold computeStatementDigest
    rw [hkdEq, hcdEq']
    exact hstmtW
  refine ⟨hres0, kb, cb, sd, cd, hkbSize, hcbSize, hsdEq, hcdEq, hstmtInner,
    hSysOk, hClLaxOk, hClLaxRest, fun hcb35 => ?_⟩
  obtain ⟨pb, hpureF, hle64⟩ := hacc hcb35
  refine ⟨pb, hpureF, fun h64 => ?_⟩
  obtain ⟨hpureG, hlogMs⟩ := hle64 h64
  have hcoreG : verifyBatchBytesCoreG G 1
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 := by
    unfold verifyMultiStarkProofPureG verifyMultiStarkProofWithFloorG at hpureG
    split at hpureG; · simp at hpureG
    split at hpureG; · simp at hpureG
    exact hpureG
  obtain ⟨hrootG, hrootLogEq⟩ := verifyRootBytesG_and_log_of_core hres0 hkb64 hcb64 hstmtInner hcoreG
  have hcoreLogEq :
      (verifyMultiStarkProofPureGWithLog G sd cd
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2 =
      (verifyBatchBytesCoreGWithLog G 1
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2 := by
    unfold verifyMultiStarkProofPureGWithLog verifyMultiStarkProofWithFloorGWithLog
    simp [hsdEq, hcdEq, digestWordsEqNat_self]
  refine ⟨hpureG, hrootG, hlogMs, fun e he => ?_⟩
  rw [hrootLogEq, ← hcoreLogEq] at he
  exact hlogMs e he

/-- **Strict fuel-64 refinement of `CompressWrap::verify_root` in `NarrowCW.W`** hitting
`CompressWrapPureG.verifyRootBytesG G = 1` and `CallsLogged` against `oracleTraceToLog log`. -/
theorem verify_root_compressWrap_narrow_strict64G {G : ByteOracleFn}
    {reserved stmtDig : Digest8} {value : SourceValue Fp} {heap : Heap Fp}
    {calls : List (Call Fp)} {log : List V6Entry}
    (ob : ObsFnV6 W G MultiStark.StarkShrinkNarrow.compressWrapEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
      [] value heap calls log)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (h64 : RefineG.Transcript.SampleBoundG G 64 calls) :
    (∀ i : Fin 8, reserved i = 0) ∧
    ∃ (kb cb : ByteArray) (sd cd : Digest32Words),
      kb.size ≤ 8 * Refine.callBound + 7 ∧ cb.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      digest8OfWords (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)) =
        stmtDig ∧
      (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyRootBytesG G
            (reserved 0).val (reserved 1).val (reserved 2).val (reserved 3).val
            (reserved 4).val (reserved 5).val (reserved 6).val (reserved 7).val
            (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
            (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
            (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog (verifyRootBytesGWithLog G
              (reserved 0).val (reserved 1).val (reserved 2).val (reserved 3).val
              (reserved 4).val (reserved 5).val (reserved 6).val (reserved 7).val
              (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
              (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
              (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2)
            (oracleTraceToLog log)) := by
  obtain ⟨hres, kb, cb, sd, cd, hkb, hcb, hsd, hcd, hstmt, hsys, hcl, hcr, hacc⟩ :=
    verify_root_compressWrap_narrow_refinesGF ob hb h64
  refine ⟨hres, kb, cb, sd, cd, hkb, hcb, hsd, hcd, hstmt, hsys, hcl, hcr, fun h35 => ?_⟩
  obtain ⟨pb, -, hle⟩ := hacc h35
  obtain ⟨-, hroot, -, hlog⟩ := hle (le_refl 64)
  exact ⟨pb, hroot, obsFnG_v6_callsLogged_of_subset ob hlog⟩

/-- **Prepared-world strict fuel-64 refinement of `CompressWrap::verify_root`** via
`NarrowCW.Matches`. -/
theorem verify_root_compressWrap_narrow_prepared_strict64G {G : ByteOracleFn}
    {prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram}
    (hm : NarrowCW.Matches prepared) {reserved stmtDig : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)} {log : List V6Entry}
    (ob : ObsFnV6 prepared.environment.source.world G
      MultiStark.StarkShrinkNarrow.compressWrapEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
      [] value heap calls log)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (h64 : RefineG.Transcript.SampleBoundG G 64 calls) :
    (∀ i : Fin 8, reserved i = 0) ∧
    ∃ (kb cb : ByteArray) (sd cd : Digest32Words),
      kb.size ≤ 8 * Refine.callBound + 7 ∧ cb.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      digest8OfWords (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)) =
        stmtDig ∧
      (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyRootBytesG G
            (reserved 0).val (reserved 1).val (reserved 2).val (reserved 3).val
            (reserved 4).val (reserved 5).val (reserved 6).val (reserved 7).val
            (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
            (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
            (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          Ix.Cert.Aggr.Recursion.CallsLogged
            (oracleTraceToLog (verifyRootBytesGWithLog G
              (reserved 0).val (reserved 1).val (reserved 2).val (reserved 3).val
              (reserved 4).val (reserved 5).val (reserved 6).val (reserved 7).val
              (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
              (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
              (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2)
            (oracleTraceToLog log)) :=
  verify_root_compressWrap_narrow_strict64G (hm.world_eq ▸ ob) hb h64

/-! ## Axiom Audits -/
/-- info: 'RefineG.NarrowCW.cw_to_narrow_obsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefineG.NarrowCW.cw_to_narrow_obsG

/-- info: 'RefineG.NarrowCW.statement_bytes_narrow_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefineG.NarrowCW.statement_bytes_narrow_refinesG

/-- info: 'RefineG.NarrowCW.verify_root_compressWrap_narrow_refinesGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefineG.NarrowCW.verify_root_compressWrap_narrow_refinesGF

/-- info: 'RefineG.NarrowCW.verify_root_compressWrap_narrow_strict64G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RefineG.NarrowCW.verify_root_compressWrap_narrow_strict64G

end RefineG.NarrowCW
