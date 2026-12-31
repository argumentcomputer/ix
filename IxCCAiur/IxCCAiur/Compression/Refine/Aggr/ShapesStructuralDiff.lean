import IxCCAiur.Compression.Refine.Aggr.ShapesAxioms
import IxCCAiur.Compression.Refine.Outer.Transfer
import IxCCAiur.Compression.Refine.StarkVerifier.OodU8
import IxCCAiur.Compression.Refine.Range.Assembly64
import IxCCAiur.Compression.AggregateSpec
import Ix.Cert.MultiStarkSource.Obs.MAggrHint2

/-! # 64-byte `B2M16` structural assumption discharge and pair-shape refinement (`Refine.Aggregation`)

This module extends the 64-byte `B2M16` aggregation-shape refinement stack
(`ShapesSets`–`ShapesAxioms`) to the structural Merkle-path discharge helpers and the two pair
shapes (`Aggregation::aggr_pair`, shapes `2–5`, and `Aggregation::aggr_pair_structural`,
shapes `6–9`), against 64-byte pure mirrors and `_root_.Aggr` semantic relations:

* **Unconditional bounded-call loaders** (`load_preimage_bounded`, `load_canonical_tree_bounded`,
  `load_optional_tree_bounded`, `assert_axioms_merge_bounded`): replace `ReadByteStreamLeaf`'s
  `l.length ≤ callBound` assumption with `Refine.Outer.read_byte_stream_bounded`
  (`l.length ≤ 8 * callBound + 7` directly from `FieldArgsBounded cs callBound`, matching
  `Refine.Aggr.FixedPair.preimage`).
* **Structural Merkle-path discharge** (`fold_path_refines`, `discharge_choice_refines`,
  `discharge_choice_sound`, `assert_structural_difference_refines`,
  `assert_structural_difference_refines'`, `assert_structural_difference_sound`): refines
  `Aggregation::aggr_fold_path`, `Aggregation::aggr_discharge_choice`, and
  `Aggregation::aggr_assert_structural_difference` to `aggrFoldPath64`,
  `aggrVerifyDischargeChoice64`, and `aggrAssertStructuralDifference64`. Only right-only
  candidates (`source = 2`) may be discharged, and only by a 64-byte `B2M16` Merkle path reaching
  `leftRoot` (with final step side `1` and sibling `rightRoot`).
* **List-level set corollaries** (`assert_same_list_eq`, `assert_union_sound`,
  `assert_disjoint_sound`, `assert_disjoint_union_sound`, `assert_difference_sound`): expose
  direct `List Addr64` membership facts on `RepAL64` from `ShapesSets`, `ShapesUnion`, and
  `ShapesDiff`.
* **Pair-shape witnesses, tail refinements, and full refinements** (`FlatPairWitness`,
  `StructuralPairWitness`, `flat_pair_tail_refines`, `structural_pair_tail_refines`,
  `aggr_pair_refines`, `aggr_pair_structural_refines`, `aggr_pair_refines_verify`,
  `aggr_pair_structural_refines_verify`): connect both the post-prefix tail calls (reusable from
  prepared fixed-key worlds via `obs_of_sharedCalls`) and full `ObsFn W` executions of
  `Aggregation::aggr_pair` and `Aggregation::aggr_pair_structural` to the 64-byte `B2M16` mirror.
* **Semantic join relations and collision-free digest equality** (`axiomsMerge_sound`,
  `FlatPairWitness.Valid.digestJoinRel`, `FlatPairWitness.Valid.addrJoinRel`,
  `StructuralPairWitness.Valid.digestDischarge`,
  `StructuralPairWitness.Valid.addrStructuralJoinRel`, and 65/129-byte Merkle preimage injectivity
  lemmas under finite-table `B2M16` collision-freeness `Collision64`): deliver
  `_root_.Aggr.JoinRel`, `_root_.Aggr.StructuralJoinRel`, and `_root_.Aggr.AxiomMergeRel`
  directly from the circuit's left-to-right tree-order discharge checks. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open AggregateSpec (PreimagesIn preimagesIn_refl preimagesIn_trans)
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Aggregate.Leaf (Stream byteV)
open MultiStarkSource.Aggregate.Sample (stream_mono stream_nil_inv)
open WireBridge (ofBytes)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 RepOptAddr64 RepCtx64 CheckEnvCtx64 ParseCheckEnvOut64
  AllowedParams64 zeroAddr64 readAddr64 parseCheckEnv64 assertSameContextBase64
  b2m16Addr b2m16BytesToAddr b2m16Prefix32 b2m16Prefix32Bytes b2m16KeyDigest b2m16StmtDigest
  b2m16Addr_eq_b2m16Pure b2m16BytesToAddr_ofBytes b2m16KeyDigest_ofBytes
  b2m16Prefix32Bytes_of_bytesToAddr_eq addr64_toList_inj
  pack_hash_b2m16_spec address64_eq_refines)
open Refine.Range (Collision64 eq_of_noCollision64)

/-! ## Section 1: Context, byte-comparison, and 64-byte structural discharge mirror -/

/-- Extract the optional axioms-tree pointer representation from a represented `CheckEnvCtx64` tuple. -/
theorem repCtx64_axioms {h : Heap F} {c : CheckEnvCtx64} {sv bv av vv : SourceValue F}
    (hc : RepCtx64 h c (.tuple [sv, bv, av, vv])) : RepOptAddr64 h c.axioms av := by
  obtain ⟨s, b, o, heq, -, -, ho, -⟩ := hc
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq
  obtain ⟨-, -, rfl, -⟩ := heq
  exact ho

/-- `UInt8::less_than(a, k) = 1` for a byte `a` and literal `k < 256` implies `a.toNat < k`. -/
private theorem u8_lt_of_one {a : UInt8} {k : Nat} (hk : k < 256) {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "UInt8::less_than" [byteV a, .field (k : F)] h (.field 1) h' cs) :
    h' = h ∧ a.toNat < k := by
  obtain ⟨rfl, x, y, hx, hy, hax, hky, hres⟩ := Refine.StarkVerifier.less_than_spec ob
  have hp : (256 : Nat) ≤ p := by decide
  have hxa : a.toNat = x :=
    byte_of_to_field hx rfl (by simpa using hax)
  have hyk : k = y :=
    natCast_inj (lt_of_lt_of_le hk hp) (lt_of_lt_of_le hy hp) (Value.field.inj hky)
  subst hxa hyk
  refine ⟨rfl, ?_⟩
  by_contra hge
  simp only [hge, ↓reduceIte, Nat.cast_zero, Value.field.injEq] at hres
  exact one_ne_zero hres

/-- `UInt8::less_than(0, a) = 1` for a byte `a` implies `0 < a.toNat`. -/
private theorem u8_zero_lt_of_one {a : UInt8} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "UInt8::less_than" [.field 0, byteV a] h (.field 1) h' cs) :
    h' = h ∧ 0 < a.toNat := by
  obtain ⟨rfl, x, y, hx, hy, h0x, hay, hres⟩ := Refine.StarkVerifier.less_than_spec ob
  have hp : (256 : Nat) ≤ p := by decide
  have hx0 : 0 = x :=
    natCast_inj (lt_of_lt_of_le (by decide) hp) (lt_of_lt_of_le hx hp)
      (by simpa using Value.field.inj h0x)
  have hya : a.toNat = y :=
    byte_of_to_field hy rfl (by simpa using hay)
  subst hx0 hya
  refine ⟨rfl, ?_⟩
  by_contra hge
  simp only [hge, ↓reduceIte, Nat.cast_zero, Value.field.injEq] at hres
  exact one_ne_zero hres

/-- Subtracting `1` from `natV n` for `1 ≤ n` yields `natV (n - 1)`. -/
private theorem natV_sub_one_eq {n : Nat} (hn : 1 ≤ n) :
    evalBinOp BinOp.sub (natV n) (.field 1) = .ok (natV (n - 1)) := by
  cases n with
  | zero => omega
  | succ k => simp [evalBinOp, natV, Nat.cast_succ]

/-- Result of parsing a 64-byte `B2M16` address from a `ByteList`. -/
structure ParseAddr64 where
  ok : Nat
  val : Addr64
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- One channel-6 discharge-choice entry keyed by a 64-byte candidate address. -/
structure PathEntry64 where
  candidate : Addr64
  bytes : ByteList
  deriving BEq, DecidableEq, Repr

/-- Finite association list of channel-6 discharge-choice byte streams for 64-byte candidates. -/
abbrev PathTable64 := List PathEntry64

/-- Look up the discharge-choice bytes for `cand` in a `PathTable64`. -/
def pathTableLookup64 : PathTable64 → Addr64 → ByteList
  | [], _ => .nil
  | e :: rest, cand => if e.candidate = cand then e.bytes else pathTableLookup64 rest cand

/-- Pure 64-byte mirror of `Aggregation::aggr_fold_path`. -/
def aggrFoldPath64 (hash : Addr64) : Nat → ByteList → ParseAddr64
  | 0, s => ⟨1, hash, s⟩
  | rem + 1, s =>
    let rside := readU8 s
    if rside.ok == 0 || rside.val ≥ 2 then ⟨0, zeroAddr64, .nil⟩
    else
      match readAddr64 rside.rest with
      | none => ⟨0, zeroAddr64, .nil⟩
      | some (sib, rest) =>
        let parent := if rside.val == 0 then aggrNodeHash64 sib hash else aggrNodeHash64 hash sib
        aggrFoldPath64 parent rem rest

/-- Pure 64-byte mirror of `Aggregation::aggr_discharge_choice`. -/
def aggrVerifyDischargeChoice64 (candidate : Addr64) (source : Nat)
    (leftRoot rightRoot : Addr64) (choiceBytes : ByteList) : ParseNat :=
  let rc := readU8 choiceBytes
  if rc.ok == 0 || rc.val ≥ 2 then ⟨0, 0, .nil⟩
  else if rc.val == 0 then
    match rc.rest with
    | .nil => ⟨1, 0, .nil⟩
    | .cons _ _ => ⟨0, 0, .nil⟩
  else
    let rcnt := readU8 rc.rest
    if rcnt.ok == 0 || rcnt.val == 0 || rcnt.val ≥ 65 then ⟨0, 0, .nil⟩
    else
      let rf := aggrFoldPath64 (aggrLeafHash64 candidate) (rcnt.val - 1) rcnt.rest
      if rf.ok == 0 then ⟨0, 0, .nil⟩
      else
        let rls := readU8 rf.rest
        if rls.ok == 0 then ⟨0, 0, .nil⟩
        else
          match readAddr64 rls.rest with
          | none => ⟨0, 0, .nil⟩
          | some (lsib, stop) =>
            match stop with
            | .cons _ _ => ⟨0, 0, .nil⟩
            | .nil =>
              if source == 2 && rls.val == 1 && lsib == rightRoot && rf.val == leftRoot then
                ⟨1, 1, .nil⟩
              else ⟨0, 0, .nil⟩

/-- Pure 64-byte fuel mirror of `Aggregation::aggr_assert_structural_difference`. -/
def aggrAssertStructuralDifference64Fuel : Nat → List Addr64 → List Addr64 →
    Addr64 → Addr64 → List Addr64 → PathTable64 → Nat
  | 0, _, _, _, _, _, _ => 0
  | fuel + 1, left, right, leftRoot, rightRoot, output, paths =>
    match aggrNextAssumption64 left right with
    | .done =>
      match output with
      | [] => 1
      | _ :: _ => 0
    | .more cand src lr rr =>
      let dc := aggrVerifyDischargeChoice64 cand src leftRoot rightRoot
        (pathTableLookup64 paths cand)
      if dc.ok == 0 then 0
      else if dc.val == 1 then
        aggrAssertStructuralDifference64Fuel fuel lr rr leftRoot rightRoot output paths
      else
        match output with
        | [] => 0
        | actual :: outRest =>
          if cand == actual then
            aggrAssertStructuralDifference64Fuel fuel lr rr leftRoot rightRoot outRest paths
          else 0

/-- Pure 64-byte `aggrAssertStructuralDifference64` with sufficient structural fuel. -/
def aggrAssertStructuralDifference64 (left right : List Addr64)
    (leftRoot rightRoot : Addr64) (output : List Addr64) (paths : PathTable64) : Nat :=
  aggrAssertStructuralDifference64Fuel (left.length + right.length + 1)
    left right leftRoot rightRoot output paths

/-! ### 64-byte Merkle inclusion paths and finite 65/129-byte preimage tables -/

/-- Unscoped 64-byte `B2M16` Merkle inclusion path witness from `h` to `root`. -/
inductive AggrMerklePathTo64 (root : Addr64) : Addr64 → Prop where
  | refl : AggrMerklePathTo64 root root
  | stepLeft {h sib : Addr64} :
      AggrMerklePathTo64 root (aggrNodeHash64 sib h) →
      AggrMerklePathTo64 root h
  | stepRight {h sib : Addr64} :
      AggrMerklePathTo64 root (aggrNodeHash64 h sib) →
      AggrMerklePathTo64 root h

/-- 64-byte `B2M16` Merkle inclusion path witness whose 129-byte node preimages all lie in `tbl`. -/
inductive AggrMerklePathToOn64 (tbl : List ByteArray) (root : Addr64) : Addr64 → Prop where
  | refl : AggrMerklePathToOn64 tbl root root
  | stepLeft {h sib : Addr64} :
      aggrNodePreimage64 sib h ∈ tbl →
      AggrMerklePathToOn64 tbl root (aggrNodeHash64 sib h) →
      AggrMerklePathToOn64 tbl root h
  | stepRight {h sib : Addr64} :
      aggrNodePreimage64 h sib ∈ tbl →
      AggrMerklePathToOn64 tbl root (aggrNodeHash64 h sib) →
      AggrMerklePathToOn64 tbl root h

/-- All 65-byte leaf preimages hashed during `aggrLeafHashes64`. -/
def aggrLeafHashesPreimages64 : List Addr64 → List ByteArray
  | [] => []
  | a :: rest => aggrLeafPreimage64 a :: aggrLeafHashesPreimages64 rest

/-- All 129-byte internal-node preimages hashed during one `aggrPairHashes64` pass. -/
def aggrPairHashesPreimages64 : List Addr64 → List ByteArray
  | [] => []
  | [l] => [aggrNodePreimage64 l zeroAddr64]
  | l :: r :: tail => aggrNodePreimage64 l r :: aggrPairHashesPreimages64 tail

/-- All 129-byte internal-node preimages hashed during `aggrReduceHashes64Fuel`. -/
def aggrReduceHashesPreimages64 : Nat → List Addr64 → List ByteArray
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, [_] => []
  | fuel + 1, a :: b :: tail =>
      aggrPairHashesPreimages64 (a :: b :: tail) ++
        aggrReduceHashesPreimages64 fuel (aggrPairHashes64 (a :: b :: tail))

/-- Complete finite list of 65- and 129-byte Merkle preimages hashed by `aggrCanonicalRoot64`. -/
def aggrCanonicalTreePreimages64 (leaves : List Addr64) : List ByteArray :=
  aggrLeafHashesPreimages64 leaves ++
    aggrReduceHashesPreimages64 (leaves.length + 1) (aggrLeafHashes64 leaves)

/-- Finite list of 129-byte node preimages hashed by `aggrFoldPath64 hash remaining s`. -/
def aggrFoldPathPreimages64 (hash : Addr64) : Nat → ByteList → List ByteArray
  | 0, _ => []
  | rem + 1, s =>
    let rside := readU8 s
    if rside.ok == 0 || rside.val ≥ 2 then []
    else
      match readAddr64 rside.rest with
      | none => []
      | some (sib, rest) =>
        if rside.val == 0 then
          aggrNodePreimage64 sib hash ::
            aggrFoldPathPreimages64 (aggrNodeHash64 sib hash) rem rest
        else
          aggrNodePreimage64 hash sib ::
            aggrFoldPathPreimages64 (aggrNodeHash64 hash sib) rem rest

/-- Finite list of 65-byte leaf and 129-byte node preimages hashed by `aggrVerifyDischargeChoice64`. -/
def aggrDischargeChoicePreimages64 (candidate : Addr64) (choiceBytes : ByteList) :
    List ByteArray :=
  let rc := readU8 choiceBytes
  if rc.ok == 0 || rc.val ≥ 2 then []
  else if rc.val == 0 then []
  else
    let rcnt := readU8 rc.rest
    if rcnt.ok == 0 || rcnt.val == 0 || rcnt.val ≥ 65 then []
    else
      aggrLeafPreimage64 candidate ::
        aggrFoldPathPreimages64 (aggrLeafHash64 candidate) (rcnt.val - 1) rcnt.rest

/-- Finite list of all discharge-path preimages across every entry in a `PathTable64`. -/
def aggrPathTablePreimages64 : PathTable64 → List ByteArray
  | [] => []
  | entry :: rest =>
      aggrDischargeChoicePreimages64 entry.candidate entry.bytes ++ aggrPathTablePreimages64 rest

/-! ### Pure soundness of 64-byte structural discharge -/

private theorem aggrFoldPath64_ok_01 : ∀ (n : Nat) (h : Addr64) (bs : ByteList),
    (aggrFoldPath64 h n bs).ok = 0 ∨ (aggrFoldPath64 h n bs).ok = 1
  | 0, _, _ => .inr rfl
  | n + 1, h, bs => by
    unfold aggrFoldPath64
    dsimp only
    by_cases hside : ((readU8 bs).ok == 0 || decide ((readU8 bs).val ≥ 2)) = true
    · simp [hside]
    · simp only [hside]
      cases hrad : readAddr64 (readU8 bs).rest with
      | none => simp
      | some p => exact aggrFoldPath64_ok_01 n _ p.2

private theorem aggrVerifyDischargeChoice64_ok_01 (cand : Addr64) (src : Nat)
    (leftRoot rightRoot : Addr64) (bs : ByteList) :
    (aggrVerifyDischargeChoice64 cand src leftRoot rightRoot bs).ok = 0 ∨
    (aggrVerifyDischargeChoice64 cand src leftRoot rightRoot bs).ok = 1 := by
  unfold aggrVerifyDischargeChoice64
  dsimp only
  by_cases h1 : ((readU8 bs).ok == 0 || decide ((readU8 bs).val ≥ 2)) = true
  · simp [h1]
  · simp only [h1]
    by_cases h2 : ((readU8 bs).val == 0) = true
    · simp only [h2, ↓reduceIte]
      cases (readU8 bs).rest <;> simp
    · simp only [h2]
      by_cases h3 : ((readU8 (readU8 bs).rest).ok == 0 ||
          (readU8 (readU8 bs).rest).val == 0 ||
          decide ((readU8 (readU8 bs).rest).val ≥ 65)) = true
      · simp [h3]
      · simp only [h3]
        set rf := aggrFoldPath64 (aggrLeafHash64 cand)
          ((readU8 (readU8 bs).rest).val - 1) (readU8 (readU8 bs).rest).rest
        by_cases h4 : (rf.ok == 0) = true
        · simp [h4]
        · simp only [h4]
          by_cases h5 : ((readU8 rf.rest).ok == 0) = true
          · simp [h5]
          · simp only [h5]
            cases readAddr64 (readU8 rf.rest).rest with
            | none => simp
            | some p =>
              rcases p with ⟨lsib, stop⟩
              cases stop with
              | cons _ _ => simp
              | nil => dsimp only; split_ifs <;> simp

theorem aggrFoldPath64_sound :
    ∀ (rem : Nat) (h : Addr64) (s : ByteList),
      (aggrFoldPath64 h rem s).ok = 1 →
      AggrMerklePathTo64 (aggrFoldPath64 h rem s).val h
  | 0, _, _, _ => .refl
  | rem + 1, h, s, hok => by
    unfold aggrFoldPath64 at hok ⊢
    dsimp only at hok ⊢
    by_cases hside : ((readU8 s).ok == 0 || decide ((readU8 s).val ≥ 2)) = true
    · simp [hside] at hok
    · simp only [hside] at hok ⊢
      cases hrad : readAddr64 (readU8 s).rest with
      | none => simp [hrad] at hok
      | some p =>
        rcases p with ⟨sib, rest⟩
        simp only [hrad] at hok ⊢
        have ih := aggrFoldPath64_sound rem _ rest hok
        by_cases h0 : ((readU8 s).val == 0) = true
        · simp only [h0, ↓reduceIte] at ih ⊢
          exact .stepLeft ih
        · simp only [h0] at ih ⊢
          exact .stepRight ih

theorem aggrFoldPath64_soundOn {tbl : List ByteArray} :
    ∀ (rem : Nat) (h : Addr64) (s : ByteList),
      (aggrFoldPath64 h rem s).ok = 1 →
      PreimagesIn (aggrFoldPathPreimages64 h rem s) tbl →
      AggrMerklePathToOn64 tbl (aggrFoldPath64 h rem s).val h
  | 0, _, _, _, _ => .refl
  | rem + 1, h, s, hok, hsub => by
    unfold aggrFoldPath64 at hok ⊢
    unfold aggrFoldPathPreimages64 at hsub
    dsimp only at hok hsub ⊢
    by_cases hside : ((readU8 s).ok == 0 || decide ((readU8 s).val ≥ 2)) = true
    · simp [hside] at hok
    · simp only [hside] at hok hsub ⊢
      cases hrad : readAddr64 (readU8 s).rest with
      | none => simp [hrad] at hok
      | some p =>
        rcases p with ⟨sib, rest⟩
        simp only [hrad] at hok hsub ⊢
        by_cases h0 : ((readU8 s).val == 0) = true
        · simp only [h0, ↓reduceIte] at hok hsub ⊢
          have hmem : aggrNodePreimage64 sib h ∈ tbl := hsub _ List.mem_cons_self
          have hrest : PreimagesIn (aggrFoldPathPreimages64 (aggrNodeHash64 sib h) rem rest) tbl :=
            fun x hx => hsub x (List.mem_cons_of_mem _ hx)
          exact .stepLeft hmem (aggrFoldPath64_soundOn rem _ rest hok hrest)
        · simp only [h0] at hok hsub ⊢
          have hmem : aggrNodePreimage64 h sib ∈ tbl := hsub _ List.mem_cons_self
          have hrest : PreimagesIn (aggrFoldPathPreimages64 (aggrNodeHash64 h sib) rem rest) tbl :=
            fun x hx => hsub x (List.mem_cons_of_mem _ hx)
          exact .stepRight hmem (aggrFoldPath64_soundOn rem _ rest hok hrest)

/-- Soundness of `aggrVerifyDischargeChoice64`: left-only (`source = 0`) and shared (`source = 1`)
assumptions can NEVER be discharged; any discharge (`val = 1`) proves `source = 2` and a valid
`AggrMerklePathTo64` into `leftRoot`. -/
theorem aggrVerifyDischargeChoice64_sound (cand : Addr64) (source : Nat)
    (leftRoot rightRoot : Addr64) (choiceBytes : ByteList)
    (hok : (aggrVerifyDischargeChoice64 cand source leftRoot rightRoot choiceBytes).ok = 1) :
    let r := aggrVerifyDischargeChoice64 cand source leftRoot rightRoot choiceBytes
    r.val = 0 ∨ (r.val = 1 ∧ source = 2 ∧ AggrMerklePathTo64 leftRoot (aggrLeafHash64 cand)) := by
  unfold aggrVerifyDischargeChoice64 at hok ⊢
  dsimp only at hok ⊢
  by_cases hrc : ((readU8 choiceBytes).ok == 0 || decide ((readU8 choiceBytes).val ≥ 2)) = true
  · simp [hrc] at hok
  · simp only [hrc] at hok ⊢
    by_cases hc0 : ((readU8 choiceBytes).val == 0) = true
    · simp only [hc0, ↓reduceIte] at hok ⊢
      cases hr : (readU8 choiceBytes).rest with
      | cons _ _ => simp [hr] at hok
      | nil => exact .inl (by simp)
    · simp only [hc0] at hok ⊢
      by_cases hcnt : ((readU8 (readU8 choiceBytes).rest).ok == 0 ||
          (readU8 (readU8 choiceBytes).rest).val == 0 ||
          decide ((readU8 (readU8 choiceBytes).rest).val ≥ 65)) = true
      · simp [hcnt] at hok
      · simp only [hcnt] at hok ⊢
        set rf := aggrFoldPath64 (aggrLeafHash64 cand)
          ((readU8 (readU8 choiceBytes).rest).val - 1) (readU8 (readU8 choiceBytes).rest).rest
        by_cases hrf0 : (rf.ok == 0) = true
        · simp [hrf0] at hok
        · simp only [hrf0] at hok ⊢
          have hrf1 : rf.ok = 1 :=
            (aggrFoldPath64_ok_01 _ _ _).resolve_left (by simpa [beq_iff_eq] using hrf0)
          have hpath := aggrFoldPath64_sound _ _ _ hrf1
          by_cases hls0 : ((readU8 rf.rest).ok == 0) = true
          · simp [hls0] at hok
          · simp only [hls0] at hok ⊢
            cases hrad : readAddr64 (readU8 rf.rest).rest with
            | none => simp [hrad] at hok
            | some p =>
              rcases p with ⟨lsib, stop⟩
              simp only [hrad] at hok ⊢
              cases stop with
              | cons _ _ => cases hok
              | nil =>
                dsimp only at hok ⊢
                by_cases hchk : (source == 2 && (readU8 rf.rest).val == 1 &&
                    lsib == rightRoot && rf.val == leftRoot) = true
                · simp only [hchk, ↓reduceIte]
                  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                  rw [hchk.2] at hpath
                  exact .inr ⟨rfl, hchk.1.1.1, hpath⟩
                · simp [hchk] at hok

/-- Table-scoped soundness of `aggrVerifyDischargeChoice64`. -/
theorem aggrVerifyDischargeChoice64_soundOn {tbl : List ByteArray}
    (cand : Addr64) (source : Nat) (leftRoot rightRoot : Addr64) (choiceBytes : ByteList)
    (hok : (aggrVerifyDischargeChoice64 cand source leftRoot rightRoot choiceBytes).ok = 1)
    (hsub : PreimagesIn (aggrDischargeChoicePreimages64 cand choiceBytes) tbl) :
    let r := aggrVerifyDischargeChoice64 cand source leftRoot rightRoot choiceBytes
    r.val = 0 ∨
      (r.val = 1 ∧ aggrLeafPreimage64 cand ∈ tbl ∧ source = 2 ∧
        AggrMerklePathToOn64 tbl leftRoot (aggrLeafHash64 cand)) := by
  unfold aggrVerifyDischargeChoice64 at hok ⊢
  unfold aggrDischargeChoicePreimages64 at hsub
  dsimp only at hok hsub ⊢
  by_cases hrc : ((readU8 choiceBytes).ok == 0 || decide ((readU8 choiceBytes).val ≥ 2)) = true
  · simp [hrc] at hok
  · simp only [hrc] at hok hsub ⊢
    by_cases hc0 : ((readU8 choiceBytes).val == 0) = true
    · simp only [hc0, ↓reduceIte] at hok ⊢
      cases hr : (readU8 choiceBytes).rest with
      | cons _ _ => simp [hr] at hok
      | nil => exact .inl (by simp)
    · simp only [hc0] at hok hsub ⊢
      by_cases hcnt : ((readU8 (readU8 choiceBytes).rest).ok == 0 ||
          (readU8 (readU8 choiceBytes).rest).val == 0 ||
          decide ((readU8 (readU8 choiceBytes).rest).val ≥ 65)) = true
      · simp [hcnt] at hok
      · simp only [hcnt] at hok hsub ⊢
        have hleaf : aggrLeafPreimage64 cand ∈ tbl := hsub _ List.mem_cons_self
        have hfoldSub : PreimagesIn (aggrFoldPathPreimages64 (aggrLeafHash64 cand)
            ((readU8 (readU8 choiceBytes).rest).val - 1)
            (readU8 (readU8 choiceBytes).rest).rest) tbl :=
          fun x hx => hsub x (List.mem_cons_of_mem _ hx)
        set rf := aggrFoldPath64 (aggrLeafHash64 cand)
          ((readU8 (readU8 choiceBytes).rest).val - 1) (readU8 (readU8 choiceBytes).rest).rest
        by_cases hrf0 : (rf.ok == 0) = true
        · simp [hrf0] at hok
        · simp only [hrf0] at hok ⊢
          have hrf1 : rf.ok = 1 :=
            (aggrFoldPath64_ok_01 _ _ _).resolve_left (by simpa [beq_iff_eq] using hrf0)
          have hpath := aggrFoldPath64_soundOn _ _ _ hrf1 hfoldSub
          by_cases hls0 : ((readU8 rf.rest).ok == 0) = true
          · simp [hls0] at hok
          · simp only [hls0] at hok ⊢
            cases hrad : readAddr64 (readU8 rf.rest).rest with
            | none => simp [hrad] at hok
            | some p =>
              rcases p with ⟨lsib, stop⟩
              simp only [hrad] at hok ⊢
              cases stop with
              | cons _ _ => cases hok
              | nil =>
                dsimp only at hok ⊢
                by_cases hchk : (source == 2 && (readU8 rf.rest).val == 1 &&
                    lsib == rightRoot && rf.val == leftRoot) = true
                · simp only [hchk, ↓reduceIte]
                  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                  rw [hchk.2] at hpath
                  exact .inr ⟨rfl, hleaf, hchk.1.1.1, hpath⟩
                · simp [hchk] at hok

theorem pathTableLookup64_preimages_sub (paths : PathTable64) (cand : Addr64) :
    PreimagesIn (aggrDischargeChoicePreimages64 cand (pathTableLookup64 paths cand))
      (aggrPathTablePreimages64 paths) := by
  induction paths with
  | nil =>
    intro x hx
    simp [pathTableLookup64, aggrDischargeChoicePreimages64, readU8] at hx
  | cons entry rest ih =>
    unfold pathTableLookup64 aggrPathTablePreimages64
    by_cases heq : entry.candidate = cand
    · simp only [heq, ↓reduceIte]
      exact fun x hx => List.mem_append_left _ hx
    · simp only [heq, ↓reduceIte]
      exact fun x hx => List.mem_append_right _ (ih x hx)

/-- Prepending a fresh key absent from both `left` and `right` preserves acceptance of
`aggrAssertStructuralDifference64Fuel`. -/
private theorem aggrAssertStructuralDifference64Fuel_cons_fresh :
    ∀ (fuel : Nat) {left right : List Addr64} {lRoot rRoot : Addr64}
      {output : List Addr64} {paths : PathTable64} {k : Addr64} {bs : ByteList},
      k ∉ left → k ∉ right →
      aggrAssertStructuralDifference64Fuel fuel left right lRoot rRoot output paths = 1 →
      aggrAssertStructuralDifference64Fuel fuel left right lRoot rRoot output
        (⟨k, bs⟩ :: paths) = 1
  | 0, _, _, _, _, _, _, _, _, _, _, hok => by
    simp [aggrAssertStructuralDifference64Fuel] at hok
  | fuel + 1, left, right, lRoot, rRoot, output, paths, k, bs, hkL, hkR, hok => by
    unfold aggrAssertStructuralDifference64Fuel at hok ⊢
    cases hna : aggrNextAssumption64 left right with
    | done => simpa [hna] using hok
    | more cand src lr rr =>
      simp only [hna] at hok ⊢
      obtain ⟨hcmem, hlrSub, hrrSub⟩ := aggrNextAssumption64_sub hna
      have hne : k ≠ cand := by
        rintro rfl
        exact hcmem.elim hkL hkR
      have hlookup : pathTableLookup64 (⟨k, bs⟩ :: paths) cand = pathTableLookup64 paths cand := by
        simp [pathTableLookup64, hne]
      have hkLR : k ∉ lr := fun h => hkL (hlrSub k h)
      have hkRR : k ∉ rr := fun h => hkR (hrrSub k h)
      rw [hlookup]
      by_cases hdc0 : (aggrVerifyDischargeChoice64 cand src lRoot rRoot
          (pathTableLookup64 paths cand)).ok = 0
      · simp [hdc0] at hok
      · have hdc0f : ((aggrVerifyDischargeChoice64 cand src lRoot rRoot
            (pathTableLookup64 paths cand)).ok == 0) = false := beq_false_of_ne hdc0
        simp only [hdc0f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        by_cases hdc1 : (aggrVerifyDischargeChoice64 cand src lRoot rRoot
            (pathTableLookup64 paths cand)).val = 1
        · simp only [hdc1, beq_self_eq_true, ↓reduceIte] at hok ⊢
          exact aggrAssertStructuralDifference64Fuel_cons_fresh fuel hkLR hkRR hok
        · have hdc1f : ((aggrVerifyDischargeChoice64 cand src lRoot rRoot
              (pathTableLookup64 paths cand)).val == 1) = false := beq_false_of_ne hdc1
          simp only [hdc1f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          cases output with
          | nil => exact hok
          | cons actual outRest =>
            dsimp only at hok ⊢
            by_cases heq : cand = actual
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at hok ⊢
              exact aggrAssertStructuralDifference64Fuel_cons_fresh fuel hkLR hkRR hok
            · simp [beq_false_of_ne heq] at hok

private theorem aggrAssertStructuralDifference64Fuel_out_sub :
    ∀ (fuel : Nat) {left right : List Addr64} {lRoot rRoot : Addr64}
      {output : List Addr64} {paths : PathTable64},
      aggrAssertStructuralDifference64Fuel fuel left right lRoot rRoot output paths = 1 →
      ∀ x ∈ output, x ∈ left ∨ x ∈ right
  | 0, _, _, _, _, _, _, hok => by simp [aggrAssertStructuralDifference64Fuel] at hok
  | fuel + 1, left, right, lRoot, rRoot, output, paths, hok => by
    unfold aggrAssertStructuralDifference64Fuel at hok
    cases hna : aggrNextAssumption64 left right with
    | done =>
      simp only [hna] at hok
      cases output with
      | nil => intro _ hx; cases hx
      | cons _ _ => cases hok
    | more cand src lr rr =>
      simp only [hna] at hok
      obtain ⟨hcmem, hlrSub, hrrSub⟩ := aggrNextAssumption64_sub hna
      have hstep : ∀ x, x ∈ lr ∨ x ∈ rr → x ∈ left ∨ x ∈ right :=
        fun x h => h.elim (fun hl => .inl (hlrSub x hl)) (fun hr => .inr (hrrSub x hr))
      by_cases hdc0 : (aggrVerifyDischargeChoice64 cand src lRoot rRoot
          (pathTableLookup64 paths cand)).ok = 0
      · simp [hdc0] at hok
      · have hdc0f : ((aggrVerifyDischargeChoice64 cand src lRoot rRoot
            (pathTableLookup64 paths cand)).ok == 0) = false := beq_false_of_ne hdc0
        simp only [hdc0f, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hdc1 : (aggrVerifyDischargeChoice64 cand src lRoot rRoot
            (pathTableLookup64 paths cand)).val = 1
        · simp only [hdc1, beq_self_eq_true, ↓reduceIte] at hok
          exact fun x hx => hstep x (aggrAssertStructuralDifference64Fuel_out_sub fuel hok x hx)
        · have hdc1f : ((aggrVerifyDischargeChoice64 cand src lRoot rRoot
              (pathTableLookup64 paths cand)).val == 1) = false := beq_false_of_ne hdc1
          simp only [hdc1f, Bool.false_eq_true, ↓reduceIte] at hok
          cases output with
          | nil => cases hok
          | cons actual outRest =>
            dsimp only at hok
            by_cases heq : cand = actual
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at hok
              subst heq
              intro x hx
              rcases List.mem_cons.mp hx with rfl | htl
              · exact hcmem
              · exact hstep x (aggrAssertStructuralDifference64Fuel_out_sub fuel hok x htl)
            · simp [beq_false_of_ne heq] at hok

/-- `aggrAssertStructuralDifference64Fuel` preserves strict ascending order on its output list
whenever its two input lists are strictly sorted. -/
private theorem aggrAssertStructuralDifference64Fuel_strictSorted :
    ∀ (fuel : Nat) {left right : List Addr64} {lRoot rRoot : Addr64}
      {output : List Addr64} {paths : PathTable64},
      StrictSorted64 left → StrictSorted64 right →
      aggrAssertStructuralDifference64Fuel fuel left right lRoot rRoot output paths = 1 →
      StrictSorted64 output
  | 0, _, _, _, _, _, _, _, _, hok => by simp [aggrAssertStructuralDifference64Fuel] at hok
  | fuel + 1, left, right, lRoot, rRoot, output, paths, hsL, hsR, hok => by
    unfold aggrAssertStructuralDifference64Fuel at hok
    have hnext := aggrNextAssumption64_spec hsL hsR
    cases hna : aggrNextAssumption64 left right with
    | done =>
      simp only [hna] at hok
      cases output with
      | nil => trivial
      | cons _ _ => cases hok
    | more cand src lr rr =>
      simp only [hna] at hok hnext
      obtain ⟨hslr, hsrr, -, -, -, -⟩ := hnext
      obtain ⟨hltL, hltR⟩ := aggrNextAssumption64_lt_rest hsL hsR hna
      by_cases hdc0 : (aggrVerifyDischargeChoice64 cand src lRoot rRoot
          (pathTableLookup64 paths cand)).ok = 0
      · simp [hdc0] at hok
      · have hdc0f : ((aggrVerifyDischargeChoice64 cand src lRoot rRoot
            (pathTableLookup64 paths cand)).ok == 0) = false := beq_false_of_ne hdc0
        simp only [hdc0f, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hdc1 : (aggrVerifyDischargeChoice64 cand src lRoot rRoot
            (pathTableLookup64 paths cand)).val = 1
        · simp only [hdc1, beq_self_eq_true, ↓reduceIte] at hok
          exact aggrAssertStructuralDifference64Fuel_strictSorted fuel hslr hsrr hok
        · have hdc1f : ((aggrVerifyDischargeChoice64 cand src lRoot rRoot
              (pathTableLookup64 paths cand)).val == 1) = false := beq_false_of_ne hdc1
          simp only [hdc1f, Bool.false_eq_true, ↓reduceIte] at hok
          cases output with
          | nil => cases hok
          | cons actual outRest =>
            dsimp only at hok
            by_cases heq : cand = actual
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at hok
              subst heq
              have hsub := aggrAssertStructuralDifference64Fuel_out_sub fuel hok
              exact ⟨fun b hb => (hsub b hb).elim (hltL b) (hltR b),
                aggrAssertStructuralDifference64Fuel_strictSorted fuel hslr hsrr hok⟩
            · simp [beq_false_of_ne heq] at hok

/-- `aggrAssertStructuralDifference64` preserves strict ascending order on its output list. -/
theorem aggrAssertStructuralDifference64_strictSorted {left right : List Addr64}
    {lRoot rRoot : Addr64} {output : List Addr64} {paths : PathTable64}
    (hsL : StrictSorted64 left) (hsR : StrictSorted64 right)
    (hok : aggrAssertStructuralDifference64 left right lRoot rRoot output paths = 1) :
    StrictSorted64 output :=
  aggrAssertStructuralDifference64Fuel_strictSorted _ hsL hsR hok

/-- Soundness of `aggrAssertStructuralDifference64Fuel`: left assumptions are preserved, every
dropped right assumption carries a 64-byte Merkle path to `leftRoot`, and `output ⊆ left ∪ right`. -/
theorem aggrAssertStructuralDifference64Fuel_sound :
    ∀ (fuel : Nat) (left right : List Addr64) (leftRoot rightRoot : Addr64)
      (output : List Addr64) (paths : PathTable64),
      StrictSorted64 left → StrictSorted64 right →
      aggrAssertStructuralDifference64Fuel fuel left right leftRoot rightRoot output paths = 1 →
      (∀ x ∈ left, x ∈ output) ∧
      (∀ x ∈ right, x ∉ output → AggrMerklePathTo64 leftRoot (aggrLeafHash64 x)) ∧
      (∀ x ∈ output, x ∈ left ∨ x ∈ right)
  | 0, _, _, _, _, _, _, _, _, hok => by simp [aggrAssertStructuralDifference64Fuel] at hok
  | fuel + 1, left, right, leftRoot, rightRoot, output, paths, hsL, hsR, hok => by
    unfold aggrAssertStructuralDifference64Fuel at hok
    have hnext := aggrNextAssumption64_spec hsL hsR
    cases hna : aggrNextAssumption64 left right with
    | done =>
      simp only [hna] at hok hnext
      obtain ⟨rfl, rfl⟩ := hnext
      cases output with
      | nil => exact ⟨(fun _ h => by cases h), (fun _ h _ => by cases h), (fun _ h => by cases h)⟩
      | cons _ _ => cases hok
    | more cand src lr rr =>
      simp only [hna] at hok hnext
      obtain ⟨hslr, hsrr, hsrc, hs0, hs1, hs2⟩ := hnext
      obtain ⟨hcmem, hlrSub, hrrSub⟩ := aggrNextAssumption64_sub hna
      by_cases hdc0 : (aggrVerifyDischargeChoice64 cand src leftRoot rightRoot
          (pathTableLookup64 paths cand)).ok = 0
      · simp [hdc0] at hok
      · have hdc1 := (aggrVerifyDischargeChoice64_ok_01 _ _ _ _ _).resolve_left hdc0
        have hdcSpec := aggrVerifyDischargeChoice64_sound cand src leftRoot rightRoot
          (pathTableLookup64 paths cand) hdc1
        have hdc0f : ((aggrVerifyDischargeChoice64 cand src leftRoot rightRoot
            (pathTableLookup64 paths cand)).ok == 0) = false := beq_false_of_ne hdc0
        simp only [hdc0f, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hval1 : (aggrVerifyDischargeChoice64 cand src leftRoot rightRoot
            (pathTableLookup64 paths cand)).val = 1
        · simp only [hval1, beq_self_eq_true, ↓reduceIte] at hok
          obtain ⟨hLPres, hDR, hSub⟩ := aggrAssertStructuralDifference64Fuel_sound fuel lr rr
            leftRoot rightRoot output paths hslr hsrr hok
          rcases hdcSpec with hv0 | ⟨-, rfl, hpathL⟩
          · rw [hv0] at hval1; cases hval1
          · obtain ⟨-, -, rfl, hMiff⟩ := hs2 rfl
            refine ⟨hLPres, fun x hxR hxOut => ?_, fun x hxOut => (hSub x hxOut).imp id (hrrSub x)⟩
            rcases (hMiff x).mp hxR with rfl | hxrr
            · exact hpathL
            · exact hDR x hxrr hxOut
        · have hv1f : ((aggrVerifyDischargeChoice64 cand src leftRoot rightRoot
              (pathTableLookup64 paths cand)).val == 1) = false := beq_false_of_ne hval1
          simp only [hv1f, Bool.false_eq_true, ↓reduceIte] at hok
          cases output with
          | nil => cases hok
          | cons actual outRest =>
            dsimp only at hok
            by_cases heq : cand = actual
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at hok
              subst heq
              obtain ⟨hLPres, hDR, hSub⟩ := aggrAssertStructuralDifference64Fuel_sound fuel lr rr
                leftRoot rightRoot outRest paths hslr hsrr hok
              rcases hsrc with rfl | rfl | rfl
              · obtain ⟨-, -, hLiff, rfl⟩ := hs0 rfl
                refine ⟨fun x hxL => ?_,
                  fun x hxR hxOut => hDR x hxR fun hm => hxOut (List.mem_cons_of_mem _ hm),
                  fun x hxOut => ?_⟩
                · rcases (hLiff x).mp hxL with rfl | hxlr
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (hLPres x hxlr)
                · rcases List.mem_cons.mp hxOut with rfl | htl
                  · exact hcmem
                  · exact (hSub x htl).imp (hlrSub x) id
              · obtain ⟨-, -, hLiff, hMiff⟩ := hs1 rfl
                refine ⟨fun x hxL => ?_, fun x hxR hxOut => ?_, fun x hxOut => ?_⟩
                · rcases (hLiff x).mp hxL with rfl | hxlr
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (hLPres x hxlr)
                · rcases (hMiff x).mp hxR with rfl | hxrr
                  · exact absurd List.mem_cons_self hxOut
                  · exact hDR x hxrr fun hm => hxOut (List.mem_cons_of_mem _ hm)
                · rcases List.mem_cons.mp hxOut with rfl | htl
                  · exact hcmem
                  · exact (hSub x htl).imp (hlrSub x) (hrrSub x)
              · obtain ⟨-, -, rfl, hMiff⟩ := hs2 rfl
                refine ⟨fun x hxL => List.mem_cons_of_mem _ (hLPres x hxL),
                  fun x hxR hxOut => ?_, fun x hxOut => ?_⟩
                · rcases (hMiff x).mp hxR with rfl | hxrr
                  · exact absurd List.mem_cons_self hxOut
                  · exact hDR x hxrr fun hm => hxOut (List.mem_cons_of_mem _ hm)
                · rcases List.mem_cons.mp hxOut with rfl | htl
                  · exact hcmem
                  · exact (hSub x htl).imp id (hrrSub x)
            · simp [beq_false_of_ne heq] at hok

theorem aggrAssertStructuralDifference64_sound {left right : List Addr64}
    {leftRoot rightRoot : Addr64} {output : List Addr64} {paths : PathTable64}
    (hsL : StrictSorted64 left) (hsR : StrictSorted64 right)
    (hok : aggrAssertStructuralDifference64 left right leftRoot rightRoot output paths = 1) :
    (∀ x ∈ left, x ∈ output) ∧
    (∀ x ∈ right, x ∉ output → AggrMerklePathTo64 leftRoot (aggrLeafHash64 x)) ∧
    (∀ x ∈ output, x ∈ left ∨ x ∈ right) :=
  aggrAssertStructuralDifference64Fuel_sound _ left right leftRoot rightRoot output paths
    hsL hsR hok

/-- Table-scoped soundness of `aggrAssertStructuralDifference64Fuel`. -/
theorem aggrAssertStructuralDifference64Fuel_soundOn {tbl : List ByteArray} :
    ∀ (fuel : Nat) (left right : List Addr64) (leftRoot rightRoot : Addr64)
      (output : List Addr64) (paths : PathTable64),
      StrictSorted64 left → StrictSorted64 right →
      PreimagesIn (aggrPathTablePreimages64 paths) tbl →
      aggrAssertStructuralDifference64Fuel fuel left right leftRoot rightRoot output paths = 1 →
      (∀ x ∈ left, x ∈ output) ∧
      (∀ x ∈ right, x ∉ output →
        aggrLeafPreimage64 x ∈ tbl ∧ AggrMerklePathToOn64 tbl leftRoot (aggrLeafHash64 x)) ∧
      (∀ x ∈ output, x ∈ left ∨ x ∈ right)
  | 0, _, _, _, _, _, _, _, _, _, hok => by simp [aggrAssertStructuralDifference64Fuel] at hok
  | fuel + 1, left, right, leftRoot, rightRoot, output, paths, hsL, hsR, hsubP, hok => by
    unfold aggrAssertStructuralDifference64Fuel at hok
    have hnext := aggrNextAssumption64_spec hsL hsR
    cases hna : aggrNextAssumption64 left right with
    | done =>
      simp only [hna] at hok hnext
      obtain ⟨rfl, rfl⟩ := hnext
      cases output with
      | nil => exact ⟨(fun _ h => by cases h), (fun _ h _ => by cases h), (fun _ h => by cases h)⟩
      | cons _ _ => cases hok
    | more cand src lr rr =>
      simp only [hna] at hok hnext
      obtain ⟨hslr, hsrr, hsrc, hs0, hs1, hs2⟩ := hnext
      obtain ⟨hcmem, hlrSub, hrrSub⟩ := aggrNextAssumption64_sub hna
      by_cases hdc0 : (aggrVerifyDischargeChoice64 cand src leftRoot rightRoot
          (pathTableLookup64 paths cand)).ok = 0
      · simp [hdc0] at hok
      · have hdc1 := (aggrVerifyDischargeChoice64_ok_01 _ _ _ _ _).resolve_left hdc0
        have hdcSpec := aggrVerifyDischargeChoice64_soundOn cand src leftRoot rightRoot
          (pathTableLookup64 paths cand) hdc1
          (preimagesIn_trans (pathTableLookup64_preimages_sub paths cand) hsubP)
        have hdc0f : ((aggrVerifyDischargeChoice64 cand src leftRoot rightRoot
            (pathTableLookup64 paths cand)).ok == 0) = false := beq_false_of_ne hdc0
        simp only [hdc0f, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hval1 : (aggrVerifyDischargeChoice64 cand src leftRoot rightRoot
            (pathTableLookup64 paths cand)).val = 1
        · simp only [hval1, beq_self_eq_true, ↓reduceIte] at hok
          obtain ⟨hLPres, hDR, hSub⟩ := aggrAssertStructuralDifference64Fuel_soundOn fuel lr rr
            leftRoot rightRoot output paths hslr hsrr hsubP hok
          rcases hdcSpec with hv0 | ⟨-, hleaf, rfl, hpathL⟩
          · rw [hv0] at hval1; cases hval1
          · obtain ⟨-, -, rfl, hMiff⟩ := hs2 rfl
            refine ⟨hLPres, fun x hxR hxOut => ?_, fun x hxOut => (hSub x hxOut).imp id (hrrSub x)⟩
            rcases (hMiff x).mp hxR with rfl | hxrr
            · exact ⟨hleaf, hpathL⟩
            · exact hDR x hxrr hxOut
        · have hv1f : ((aggrVerifyDischargeChoice64 cand src leftRoot rightRoot
              (pathTableLookup64 paths cand)).val == 1) = false := beq_false_of_ne hval1
          simp only [hv1f, Bool.false_eq_true, ↓reduceIte] at hok
          cases output with
          | nil => cases hok
          | cons actual outRest =>
            dsimp only at hok
            by_cases heq : cand = actual
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at hok
              subst heq
              obtain ⟨hLPres, hDR, hSub⟩ := aggrAssertStructuralDifference64Fuel_soundOn fuel lr rr
                leftRoot rightRoot outRest paths hslr hsrr hsubP hok
              rcases hsrc with rfl | rfl | rfl
              · obtain ⟨-, -, hLiff, rfl⟩ := hs0 rfl
                refine ⟨fun x hxL => ?_,
                  fun x hxR hxOut => hDR x hxR fun hm => hxOut (List.mem_cons_of_mem _ hm),
                  fun x hxOut => ?_⟩
                · rcases (hLiff x).mp hxL with rfl | hxlr
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (hLPres x hxlr)
                · rcases List.mem_cons.mp hxOut with rfl | htl
                  · exact hcmem
                  · exact (hSub x htl).imp (hlrSub x) id
              · obtain ⟨-, -, hLiff, hMiff⟩ := hs1 rfl
                refine ⟨fun x hxL => ?_, fun x hxR hxOut => ?_, fun x hxOut => ?_⟩
                · rcases (hLiff x).mp hxL with rfl | hxlr
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (hLPres x hxlr)
                · rcases (hMiff x).mp hxR with rfl | hxrr
                  · exact absurd List.mem_cons_self hxOut
                  · exact hDR x hxrr fun hm => hxOut (List.mem_cons_of_mem _ hm)
                · rcases List.mem_cons.mp hxOut with rfl | htl
                  · exact hcmem
                  · exact (hSub x htl).imp (hlrSub x) (hrrSub x)
              · obtain ⟨-, -, rfl, hMiff⟩ := hs2 rfl
                refine ⟨fun x hxL => List.mem_cons_of_mem _ (hLPres x hxL),
                  fun x hxR hxOut => ?_, fun x hxOut => ?_⟩
                · rcases (hMiff x).mp hxR with rfl | hxrr
                  · exact absurd List.mem_cons_self hxOut
                  · exact hDR x hxrr fun hm => hxOut (List.mem_cons_of_mem _ hm)
                · rcases List.mem_cons.mp hxOut with rfl | htl
                  · exact hcmem
                  · exact (hSub x htl).imp id (hrrSub x)
            · simp [beq_false_of_ne heq] at hok

theorem aggrAssertStructuralDifference64_soundOn {tbl : List ByteArray}
    {left right : List Addr64} {leftRoot rightRoot : Addr64}
    {output : List Addr64} {paths : PathTable64}
    (hsL : StrictSorted64 left) (hsR : StrictSorted64 right)
    (hsubP : PreimagesIn (aggrPathTablePreimages64 paths) tbl)
    (hok : aggrAssertStructuralDifference64 left right leftRoot rightRoot output paths = 1) :
    (∀ x ∈ left, x ∈ output) ∧
    (∀ x ∈ right, x ∉ output →
      aggrLeafPreimage64 x ∈ tbl ∧ AggrMerklePathToOn64 tbl leftRoot (aggrLeafHash64 x)) ∧
    (∀ x ∈ output, x ∈ left ∨ x ∈ right) :=
  aggrAssertStructuralDifference64Fuel_soundOn _ left right leftRoot rightRoot output paths
    hsL hsR hsubP hok

local macro "fab_sub " h:ident ", " hb:ident : tactic =>
  `(tactic| (exact FieldArgsBounded.mono (fun _ hx => by
    rw [$h:ident]
    repeat first
      | exact hx
      | apply List.mem_cons_of_mem
      | exact List.mem_append_left _ hx
      | apply List.mem_append_right) $hb))

/-! ## Section 2: Unconditional bounded-call loaders (`FieldArgsBounded cs callBound`) -/

/-- **`Aggregation::aggr_load_preimage`** under `FieldArgsBounded cs callBound` (no
`ReadByteStreamLeaf` hypothesis): returns a byte stream of length `≤ 8 * callBound + 7` whose
packed 64-byte `B2M16` digest equals `dg`. -/
theorem load_preimage_bounded {dg r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_load_preimage" [dg] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ 8 * callBound + 7 ∧ Stream h' l r ∧
      dg = digestWV (b2m16KeyDigest l) := by
  obtain ⟨k, idx, len, v, m1, cs1, vp, m2, cs2, vh, m3, cs3, -, -, ev1, evh, evp, hvp, rfl, rfl,
    hcs⟩ := «Aggregation::aggr_load_preimage».obs ob
  obtain ⟨e1, l, hll, hs⟩ := Refine.Outer.read_byte_stream_bounded ev1 (by fab_sub hcs, hb)
  obtain ⟨e2, hpk⟩ := pack_hash_b2m16_spec (lt_of_le_of_lt hll (by decide)) hs evh evp
  exact ⟨e1.trans e2, l, hll, stream_mono e2 hs, hvp.symm.trans hpk⟩

/-- **`Aggregation::aggr_load_canonical_tree(root)`** under `FieldArgsBounded cs callBound`:
reads bytes accepted by `aggrCheckCanonicalTree64 d` and returns a `RepAL64` of its leaves. -/
theorem load_canonical_tree_bounded {d : Addr64} {x r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAddr64 h d x)
    (ob : ObsFn W "Aggregation::aggr_load_canonical_tree" [x] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (tb : List UInt8) (L : List Addr64),
      aggrCheckCanonicalTree64 d (ofBytes tb) = ⟨1, L, .nil⟩ ∧ RepAL64 h' L r := by
  obtain ⟨v0, k, v1, m1, cs1, idx, len, vs, m2, cs2, m3, cs3, tag, body, vt, m4, cs4, m5, cs5,
    leaves, stop, ve, m6, cs6, vss, m7, cs7, vroot, m8, cs8, veq, m9, cs9, ld, atf, -, -, ev, rb,
    tf, e226, pt, lstop, ie, e0, ss, cr, ae, e1, rfl, rfl, hcs⟩ :=
    «Aggregation::aggr_load_canonical_tree».obs ob
  have eA := atf.heap_extends
  obtain ⟨e2, l, -, hs⟩ := Refine.Outer.read_byte_stream_bounded ev (by fab_sub hcs, hb)
  obtain ⟨rfl, -, b, l1, r1, rfl, hv, hl1⟩ := read_byte_refines hs rb
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨rfl, rfl, -⟩ := to_field_refines tf
  have hb226 : b.toNat = 226 := byte_of_to_field (by decide) rfl (by rw [e226]; simp)
  obtain ⟨e5, L, l', lv, rest, hpar, hv, hL, hrest, -⟩ :=
    parse_tree_body_refines (l1.length + 1) l1 (by omega) hl1 pt
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain rfl := stream_nil_inv hrest lstop
  obtain ⟨hve, rfl⟩ := is_empty_addr hL ie
  have hne : L ≠ [] := by
    intro hL0; subst hL0; rw [e0] at hve; simp at hve
  obtain ⟨hsort, rfl⟩ := assert_strict_sorted_refines L hL ss
  obtain ⟨e8, hroot⟩ := canonical_root_refines hne hL cr
  obtain ⟨hreq, rfl⟩ := address64_eq_refines hroot (hx.mono (eA.trans (e2.trans (e5.trans e8)))) ae
  have heq : aggrCanonicalRoot64 L = d := by
    by_contra hne'
    rw [hreq] at e1
    simp [hne'] at e1
  refine ⟨eA.trans (e2.trans (e5.trans e8)), b :: l1, L, ?_, repAL64_mono e8 hL⟩
  obtain ⟨g, G, rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold aggrCheckCanonicalTree64
  rw [readU8_ofBytes_cons]
  simp [hb226, byteListLen_ofBytes, hpar, hsort, heq, WireBridge.ofBytes]

/-- **`Aggregation::aggr_load_optional_tree(o)`** under `FieldArgsBounded cs callBound`:
returns `[]` for `None` and a validated canonical 64-byte tree for `Some root`. -/
theorem load_optional_tree_bounded {o : Option Addr64} {x r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepOptAddr64 h o x)
    (ob : ObsFn W "Aggregation::aggr_load_optional_tree" [x] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (tb : List UInt8) (L : List Addr64),
      aggrCheckOptionalTree64 o (ofBytes tb) = ⟨1, L, .nil⟩ ∧ RepAL64 h' L r := by
  rcases «Aggregation::aggr_load_optional_tree».obs ob with
    ⟨ex, rfl, rfl, -⟩ | ⟨a, cs1, -, ex, lt, hcs⟩
  · subst ex
    obtain rfl := repOptAddr64_none_eq hx
    exact ⟨Heap.Extends.snoc _ _, [], [], rfl, repAL64_store_nil h⟩
  · subst ex
    obtain ⟨d, rfl, hd⟩ := repOptAddr64_some_eq hx
    exact load_canonical_tree_bounded hd lt (by fab_sub hcs, hb)

/-- **`Aggregation::aggr_assert_axioms_merge(l, m, o)`** under `FieldArgsBounded cs callBound`:
`aggrAssertAxiomsMerge64 l m o` accepts on the tree bytes read (empty when the fast path fires). -/
theorem assert_axioms_merge_bounded {l m o : Option Addr64} {x y z r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepOptAddr64 h l x)
    (hy : RepOptAddr64 h m y) (hz : RepOptAddr64 h o z)
    (ob : ObsFn W "Aggregation::aggr_assert_axioms_merge" [x, y, z] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ tl tm to_ : List UInt8,
      aggrAssertAxiomsMerge64 l m o (ofBytes tl) (ofBytes tm) (ofBytes to_) = 1 := by
  rcases «Aggregation::aggr_assert_axioms_merge».obs ob with
    ⟨v, m1, cs1, ex, ev, hv, rfl, rfl, -⟩ |
    ⟨la, v, m1, cs1, -, ex, ey, ev, hv, rfl, rfl, -⟩ |
    ⟨la, ra, m1, cs1, v, m2, cs2, -, ex, -, ey, eq1, ev, hv, rfl, rfl, -⟩ |
    ⟨la, ra, v, m1, cs1, oa, v1, m2, cs2, v2, m3, cs3, v3, m4, cs4, cs5, -, ex, -, ey, eq1, hne, ez,
      t1, t2, t3, un, hcs⟩
  · subst ex hv
    obtain rfl := repOptAddr64_none_eq hx
    obtain ⟨hr, rfl⟩ := opt_address_eq_refines hy hz ev
    have hmo : m = o := by by_contra hne'; simp [hne'] at hr
    exact ⟨Heap.Extends.refl _, [], [], [], by simp [aggrAssertAxiomsMerge64, optAddr64Eq, hmo]⟩
  · subst ex ey hv
    obtain ⟨d, rfl, hd⟩ := repOptAddr64_some_eq hx
    obtain rfl := repOptAddr64_none_eq hy
    obtain ⟨hr, rfl⟩ := opt_address_eq_refines (o := some d) ⟨la, by rw [optNames_eq], hd⟩ hz ev
    have hdo : some d = o := by by_contra hne'; simp [hne'] at hr
    exact ⟨Heap.Extends.refl _, [], [], [], by simp [aggrAssertAxiomsMerge64, optAddr64Eq, hdo]⟩
  · subst ex ey hv
    obtain ⟨d, rfl, hd⟩ := repOptAddr64_some_eq hx
    obtain ⟨e, rfl, he⟩ := repOptAddr64_some_eq hy
    obtain ⟨hr, rfl⟩ := address64_eq_refines hd he eq1
    have hde : d = e := by by_contra hne'; simp [hne'] at hr
    obtain ⟨hr2, rfl⟩ := opt_address_eq_refines (o := some d) ⟨la, by rw [optNames_eq], hd⟩ hz ev
    have hdo : some d = o := by by_contra hne'; simp [hne'] at hr2
    subst hde
    exact ⟨Heap.Extends.refl _, [], [], [], by simp [aggrAssertAxiomsMerge64, optAddr64Eq, hdo]⟩
  · subst ex ey ez
    obtain ⟨d, rfl, hd⟩ := repOptAddr64_some_eq hx
    obtain ⟨e, rfl, he⟩ := repOptAddr64_some_eq hy
    obtain ⟨f, rfl, hf⟩ := repOptAddr64_some_eq hz
    obtain ⟨hr, rfl⟩ := address64_eq_refines hd he eq1
    have hde : d ≠ e := fun heq => hne (by subst heq; simp [hr])
    obtain ⟨e1, tl, L, hcl, hL⟩ := load_canonical_tree_bounded hd t1 (by fab_sub hcs, hb)
    obtain ⟨e2, tm, M, hcm, hM⟩ := load_canonical_tree_bounded (he.mono e1) t2 (by fab_sub hcs, hb)
    obtain ⟨e3, to_, O, hco, hO⟩ :=
      load_canonical_tree_bounded (hf.mono (e1.trans e2)) t3 (by fab_sub hcs, hb)
    obtain ⟨hu, rfl⟩ :=
      assert_union_refines' (repAL64_mono (e2.trans e3) hL) (repAL64_mono e3 hM) hO un
    refine ⟨e1.trans (e2.trans e3), tl, tm, to_, ?_⟩
    simp [aggrAssertAxiomsMerge64, hde, hcl, hcm, hco, hu]

/-! ## Section 3: Structural Merkle-path discharge refinement -/

/-- **`Aggregation::aggr_fold_path(hash, remaining, stream)`** on a canonical step count `rem`,
a represented 64-byte hash `d`, and a byte stream `l` is `aggrFoldPath64 d rem (ofBytes l)`, in
an extension of the heap. -/
theorem fold_path_refines : ∀ (rem : Nat) {d : Addr64} {l : List UInt8}
    {dv sv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon rem → RepAddr64 h d dv → Stream h l sv →
    ObsFn W "Aggregation::aggr_fold_path" [dv, natV rem, sv] h r h' cs →
    Heap.Extends h h' ∧ ∃ (d' : Addr64) (l' : List UInt8) (rv sv' : SourceValue F),
      aggrFoldPath64 d rem (ofBytes l) = ⟨1, d', ofBytes l'⟩ ∧ r = .tuple [rv, sv'] ∧
      RepAddr64 h' d' rv ∧ Stream h' l' sv'
  | 0, d, l, dv, sv, r, h, h', cs, _, hd, hs, ob => by
    cases «Aggregation::aggr_fold_path».obs ob with
    | n0 _ hr hh _ =>
      subst hr hh
      exact ⟨Heap.Extends.refl _, d, l, dv, sv, rfl, rfl, hd, hs⟩
    | other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ _ _ _ =>
      exact absurd (by simp [natV]) hne
  | rem + 1, d, l, dv, sv, r, h, h', cs, hrem, hd, hs, ob => by
    cases «Aggregation::aggr_fold_path».obs ob with
    | n0 hz _ _ _ =>
      have h0 : rem + 1 = 0 :=
        natCast_inj hrem (show (0 : Nat) < p by decide) (by simpa [natV] using hz)
      cases h0
    | other m1 cs1 xside xs1 vlt m2 cs2 m3 cs3 xsib xs2 vpar m4 cs4 cs5 vrem
        _ rb hlt hvlt ra hseg hsub rec _ =>
      obtain ⟨rfl, -, side, l1, r1, rfl, hv1, hs1⟩ := read_byte_refines hs rb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv1
      obtain ⟨rfl, rfl⟩ := hv1
      subst hvlt
      obtain ⟨rfl, hsideLt⟩ := u8_lt_of_one (k := 2) (by decide) hlt
      obtain ⟨e3, aSib, l2, sib', s2', hrd, hv3, hSib, hs2, -⟩ := read_address_refines hs1 ra
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv3
      obtain ⟨rfl, rfl⟩ := hv3
      have hsub' := natV_sub_one_eq (n := rem + 1) (by omega)
      rw [hsub'] at hsub
      injection hsub with hvrem
      subst hvrem
      cases hseg with
      | n0 m4' cs4a cs4b tf nh _ =>
        obtain ⟨htf, rfl, -⟩ := to_field_refines tf
        have hs0 : side.toNat = 0 := byte_of_to_field (by decide) rfl htf.symm
        obtain ⟨e4, hPar⟩ := node_hash_refines hSib (hd.mono e3) nh
        obtain ⟨e5, d', l', rv, sv', hfp, hr, hd', hs'⟩ :=
          fold_path_refines rem (Nat.lt_of_succ_lt hrem) hPar (stream_mono e4 hs2)
            (by simpa using rec)
        refine ⟨e3.trans (e4.trans e5), d', l', rv, sv', ?_, hr, hd', hs'⟩
        simp [aggrFoldPath64, readU8_ofBytes_cons, hs0, hrd, hfp]
      | other vtf m4' cs4a cs4b tf hne0 nh _ =>
        obtain ⟨rfl, rfl, -⟩ := to_field_refines tf
        have hsne0 : side.toNat ≠ 0 := fun h0 => hne0 (by simp [byteV, h0])
        have hnotge : ¬ (2 ≤ side.toNat) := by omega
        obtain ⟨e4, hPar⟩ := node_hash_refines (hd.mono e3) hSib nh
        obtain ⟨e5, d', l', rv, sv', hfp, hr, hd', hs'⟩ :=
          fold_path_refines rem (Nat.lt_of_succ_lt hrem) hPar (stream_mono e4 hs2)
            (by simpa using rec)
        refine ⟨e3.trans (e4.trans e5), d', l', rv, sv', ?_, hr, hd', hs'⟩
        simp [aggrFoldPath64, readU8_ofBytes_cons, hnotge, hsne0, hrd, hfp]

/-- **`Aggregation::aggr_discharge_choice(candidate, source, left_root, right_root)`** under
`FieldArgsBounded cs callBound`: reads choice bytes `cb` from channel 6 accepted by
`aggrVerifyDischargeChoice64 cand src leftRoot rightRoot (ofBytes cb)`, returning `0` (carry) or
`1` (discharge). -/
theorem discharge_choice_refines {cand leftRoot rightRoot : Addr64} {src : Nat}
    {cv lv rv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hsrc : Canon src) (hc : RepAddr64 h cand cv)
    (hl : RepAddr64 h leftRoot lv) (hr : RepAddr64 h rightRoot rv)
    (ob : ObsFn W "Aggregation::aggr_discharge_choice" [cv, natV src, lv, rv] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (cb : List UInt8) (v : Nat),
      (v = 0 ∨ v = 1) ∧ r = natV v ∧
      aggrVerifyDischargeChoice64 cand src leftRoot rightRoot (ofBytes cb) = ⟨1, v, .nil⟩ := by
  cases «Aggregation::aggr_discharge_choice».obs ob with
  | n0 k vatf m1 cs1 vcand xidx xlen vstr m2 cs2 m3 cs3 xch xrest vlt m4 cs4 m5 cs5
      _ atf _ _ rbs rb hlt hvlt tf lnil hret hh hcs =>
    have e1 := atf.heap_extends
    obtain ⟨e2, l, -, hs⟩ := Refine.Outer.read_byte_stream_bounded rbs (by fab_sub hcs, hb)
    obtain ⟨rfl, -, ch, l1, r1, rfl, hv1, hs1⟩ := read_byte_refines hs rb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv1
    obtain ⟨rfl, rfl⟩ := hv1
    subst hvlt hret hh
    obtain ⟨rfl, hchLt⟩ := u8_lt_of_one (k := 2) (by decide) hlt
    obtain ⟨htf, rfl, -⟩ := to_field_refines tf
    have hch0 : ch.toNat = 0 := byte_of_to_field (by decide) rfl htf.symm
    obtain rfl := stream_nil_inv hs1 lnil
    refine ⟨e1.trans e2, [ch], 0, .inl rfl, rfl, ?_⟩
    have h0 : ofBytes ([] : List UInt8) = .nil := rfl
    unfold aggrVerifyDischargeChoice64
    rw [readU8_ofBytes_cons]
    simp [hch0, h0]
  | other k vatf m1 cs1 vcand xidx xlen vstr m2 cs2 m3 cs3 xch xrest vlt m4 cs4 vtf m5 cs5
      m6 cs6 xcnt xpath vlt0 m7 cs7 vlt65 m8 cs8 m9 cs9 vlh vrem m10 cs10 xcntf m11 cs11
      xact xlast m12 cs12 xlside xs1 m13 cs13 xlsib xstop vlstf m14 cs14 veqr m15 cs15
      veql m16 cs16
      _ atf _ _ rbs rb hlt hvlt tf hne0 rb2 hlt0 hvlt0 hlt65 hvlt65 lh tfc hsub fp
      rb3 ra lstop hsrc2 tfls hvls eqr hveqr eql hveql hret hh hcs =>
    have e1 := atf.heap_extends
    obtain ⟨e2, l, -, hs⟩ := Refine.Outer.read_byte_stream_bounded rbs (by fab_sub hcs, hb)
    obtain ⟨rfl, -, ch, l1, r1, rfl, hv1, hs1⟩ := read_byte_refines hs rb
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv1
    obtain ⟨rfl, rfl⟩ := hv1
    subst hvlt
    obtain ⟨rfl, hchLt⟩ := u8_lt_of_one (k := 2) (by decide) hlt
    obtain ⟨rfl, rfl, -⟩ := to_field_refines tf
    have hchNe0 : ch.toNat ≠ 0 := fun h0 => hne0 (by simp [byteV, h0])
    have hch1 : ch.toNat = 1 := by omega
    obtain ⟨rfl, -, cnt, l2, r2, rfl, hv2, hs2⟩ := read_byte_refines hs1 rb2
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv2
    obtain ⟨rfl, rfl⟩ := hv2
    subst hvlt0 hvlt65
    obtain ⟨rfl, hcntPos⟩ := u8_zero_lt_of_one hlt0
    obtain ⟨rfl, hcntLt⟩ := u8_lt_of_one (k := 65) (by decide) hlt65
    have e12 := e1.trans e2
    obtain ⟨eLh, hLh⟩ := leaf_hash_refines (hc.mono e12) lh
    obtain ⟨rfl, rfl, -⟩ := to_field_refines tfc
    have hcntSub : evalBinOp BinOp.sub (byteV cnt) (.field 1) = .ok (natV (cnt.toNat - 1)) := by
      simpa [byteV, natV] using natV_sub_one_eq hcntPos
    rw [hcntSub] at hsub
    injection hsub with hvrem
    subst hvrem
    have hremCanon : Canon (cnt.toNat - 1) := lt_of_lt_of_le (by omega) (by decide : 65 ≤ p)
    obtain ⟨eFp, dAct, l3, act', last', hfp, hvfp, hAct, hs3⟩ :=
      fold_path_refines (cnt.toNat - 1) hremCanon hLh (stream_mono eLh hs2) fp
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvfp
    obtain ⟨rfl, rfl⟩ := hvfp
    obtain ⟨rfl, -, lside, l4, r4, rfl, hv3, hs4⟩ := read_byte_refines hs3 rb3
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv3
    obtain ⟨rfl, rfl⟩ := hv3
    obtain ⟨eRa, aLsib, l5, lsib', stop', hrd, hv4, hLsib, hs5, -⟩ :=
      read_address_refines hs4 ra
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv4
    obtain ⟨rfl, rfl⟩ := hv4
    obtain rfl := stream_nil_inv hs5 lstop
    have hsrcEq : src = 2 :=
      natCast_inj hsrc (show (2 : Nat) < p by decide) (by simpa [natV] using hsrc2)
    subst hvls
    obtain ⟨htfls, rfl, -⟩ := to_field_refines tfls
    have hls1 : lside.toNat = 1 := byte_of_to_field (by decide) rfl htfls.symm
    have eAll := e12.trans (eLh.trans (eFp.trans eRa))
    obtain ⟨hrEq, rfl⟩ := address64_eq_refines hLsib (hr.mono eAll) eqr
    have heqr : aLsib = rightRoot := by
      by_contra hne'
      rw [hrEq] at hveqr
      simp [hne'] at hveqr
    obtain ⟨hlEq, rfl⟩ := address64_eq_refines (hAct.mono eRa) (hl.mono eAll) eql
    have heql : dAct = leftRoot := by
      by_contra hne'
      rw [hlEq] at hveql
      simp [hne'] at hveql
    subst hret hh
    have hcntNe0 : cnt.toNat ≠ 0 := by omega
    have hcntNotGe : ¬ (65 ≤ cnt.toNat) := by omega
    refine ⟨eAll, ch :: cnt :: l2, 1, .inr rfl, rfl, ?_⟩
    have h0 : ofBytes ([] : List UInt8) = .nil := rfl
    unfold aggrVerifyDischargeChoice64
    simp [readU8_ofBytes_cons, hch1, hcntNe0, hcntNotGe, hfp, hrd, h0, hsrcEq, hls1, heqr, heql]

/-- Semantic soundness of **`Aggregation::aggr_discharge_choice`**: it returns either `0` (carry)
or `1` (discharge), and a discharge guarantees `src = 2` (right-only; never left-only `0` or
shared `1`) together with a 64-byte Merkle path from `aggrLeafHash64 cand` to `leftRoot` whose
leaf and internal-node preimages lie in `aggrDischargeChoicePreimages64 cand (ofBytes cb)`. -/
theorem discharge_choice_sound {cand leftRoot rightRoot : Addr64} {src : Nat}
    {cv lv rv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hsrc : Canon src) (hc : RepAddr64 h cand cv)
    (hl : RepAddr64 h leftRoot lv) (hr : RepAddr64 h rightRoot rv)
    (ob : ObsFn W "Aggregation::aggr_discharge_choice" [cv, natV src, lv, rv] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧
      (r = .field 0 ∨
        (r = .field 1 ∧ src = 2 ∧ AggrMerklePathTo64 leftRoot (aggrLeafHash64 cand) ∧
          ∃ cb : List UInt8,
            aggrLeafPreimage64 cand ∈ aggrDischargeChoicePreimages64 cand (ofBytes cb) ∧
            AggrMerklePathToOn64 (aggrDischargeChoicePreimages64 cand (ofBytes cb))
              leftRoot (aggrLeafHash64 cand))) := by
  obtain ⟨ext, cb, v, hv, hrV, hdc⟩ := discharge_choice_refines hsrc hc hl hr ob hb
  refine ⟨ext, ?_⟩
  rcases hv with rfl | rfl
  · exact .inl (by simpa [natV] using hrV)
  · have hok : (aggrVerifyDischargeChoice64 cand src leftRoot rightRoot (ofBytes cb)).ok = 1 := by
      simp [hdc]
    have hs := aggrVerifyDischargeChoice64_sound cand src leftRoot rightRoot (ofBytes cb) hok
    have hsOn := aggrVerifyDischargeChoice64_soundOn cand src leftRoot rightRoot (ofBytes cb) hok
      (preimagesIn_refl _)
    simp only [hdc] at hs hsOn
    rcases hs with h0 | ⟨-, hsrc2, hp⟩
    · cases h0
    rcases hsOn with h0 | ⟨-, hleaf, -, hpOn⟩
    · cases h0
    exact .inr ⟨by simpa [natV] using hrV, hsrc2, hp, cb, hleaf, hpOn⟩

/-- **`Aggregation::aggr_assert_structural_difference`** on represented strictly sorted 64-byte
assumption lists refines `aggrAssertStructuralDifference64Fuel` at every fuel above
`L.length + M.length`, for an explicit witness `paths : PathTable64` built from the channel-6
choices read on the run. -/
theorem assert_structural_difference_refines : ∀ (n : Nat) (L M O : List Addr64)
    {leftRoot rightRoot : Addr64} {x y lr rr o r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    L.length + M.length < n → RepAL64 h L x → RepAL64 h M y →
    RepAddr64 h leftRoot lr → RepAddr64 h rightRoot rr → RepAL64 h O o →
    StrictSorted64 L → StrictSorted64 M →
    ObsFn W "Aggregation::aggr_assert_structural_difference" [x, y, lr, rr, o] h r h' cs →
    FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ ∃ paths : PathTable64,
      aggrAssertStructuralDifference64Fuel n L M leftRoot rightRoot O paths = 1
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, _, _, _, _, _, _, _, _, _ => by omega
  | n + 1, L, M, O, leftRoot, rightRoot, x, y, lr, rr, o, r, h, h', cs,
      hn, hx, hy, hl, hr, ho, hsL, hsR, ob, hb => by
    cases «Aggregation::aggr_assert_structural_difference».obs ob with
    | Done m cs1 nx ld _ hh _ =>
      subst hh
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      obtain rfl := repAL64_nil ho ld
      refine ⟨Heap.Extends.refl _, [], ?_⟩
      generalize hgN : aggrNextAssumption64 L M = N at hN
      cases N with
      | done => simp [aggrAssertStructuralDifference64Fuel, hgN]
      | more c s lr' rr' =>
        obtain ⟨_, _, _, he, -⟩ := hN
        simp [nextEnum] at he
    | More_n1 m1 cs1 cand src lrV rrV m2 cs2 cs3 nx dc rec hcs =>
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      generalize hgN : aggrNextAssumption64 L M = N at hN
      cases N with
      | done => simp [RepNext64, nextEnum] at hN
      | more c s lr' rr' =>
        obtain ⟨cv, lv', rv', he, hc, hlr, hrr⟩ := hN
        simp only [nextEnum, Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        have hsCanon : Canon s := lt_of_le_of_lt (next64_src_le L M hgN) (by decide)
        obtain ⟨eDc, cb, v, hv01, hfv, hdc⟩ :=
          discharge_choice_refines hsCanon hc hl hr dc (by fab_sub hcs, hb)
        have hv1 : v = 1 := eq_one_of_natV hv01 hfv.symm
        subst hv1
        have hnext := aggrNextAssumption64_spec hsL hsR
        rw [hgN] at hnext
        obtain ⟨hslr, hsrr, -, -, -, -⟩ := hnext
        have hlen := next64_len L M hgN
        obtain ⟨eRec, paths, hrec⟩ := assert_structural_difference_refines n lr' rr' O
          (by omega) (repAL64_mono eDc hlr) (repAL64_mono eDc hrr)
          (hl.mono eDc) (hr.mono eDc) (repAL64_mono eDc ho)
          hslr hsrr rec (by fab_sub hcs, hb)
        obtain ⟨hltL, hltR⟩ := aggrNextAssumption64_lt_rest hsL hsR hgN
        have hfresh := aggrAssertStructuralDifference64Fuel_cons_fresh n (k := c) (bs := ofBytes cb)
          (fun hm => Nat.lt_irrefl _ (hltL c hm)) (fun hm => Nat.lt_irrefl _ (hltR c hm)) hrec
        refine ⟨eDc.trans eRec, ⟨c, ofBytes cb⟩ :: paths, ?_⟩
        unfold aggrAssertStructuralDifference64Fuel
        simp [hgN, pathTableLookup64, hdc, hfresh]
    | More_other m1 cs1 cand src lrV rrV vdc m2 cs2 act orest veq m3 cs3 cs4
        nx dc hne1 ld aeq hveq rec hcs =>
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      generalize hgN : aggrNextAssumption64 L M = N at hN
      cases N with
      | done => simp [RepNext64, nextEnum] at hN
      | more c s lr' rr' =>
        obtain ⟨cv, lv', rv', he, hc, hlr, hrr⟩ := hN
        simp only [nextEnum, Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        have hsCanon : Canon s := lt_of_le_of_lt (next64_src_le L M hgN) (by decide)
        obtain ⟨eDc, cb, v, hv01, rfl, hdc⟩ :=
          discharge_choice_refines hsCanon hc hl hr dc (by fab_sub hcs, hb)
        have hv0 : v = 0 := hv01.resolve_right fun h1 => hne1 (by simp [natV, h1])
        subst hv0
        obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons (repAL64_mono eDc ho) ld
        obtain ⟨hrEq, rfl⟩ := address64_eq_refines (hc.mono eDc) hg aeq
        have hcg : c = g := by
          by_contra hne'
          rw [hrEq] at hveq
          simp [hne'] at hveq
        have hnext := aggrNextAssumption64_spec hsL hsR
        rw [hgN] at hnext
        obtain ⟨hslr, hsrr, -, -, -, -⟩ := hnext
        have hlen := next64_len L M hgN
        obtain ⟨eRec, paths, hrec⟩ := assert_structural_difference_refines n lr' rr' G
          (by omega) (repAL64_mono eDc hlr) (repAL64_mono eDc hrr)
          (hl.mono eDc) (hr.mono eDc) hG
          hslr hsrr rec (by fab_sub hcs, hb)
        obtain ⟨hltL, hltR⟩ := aggrNextAssumption64_lt_rest hsL hsR hgN
        have hfresh := aggrAssertStructuralDifference64Fuel_cons_fresh n (k := c) (bs := ofBytes cb)
          (fun hm => Nat.lt_irrefl _ (hltL c hm)) (fun hm => Nat.lt_irrefl _ (hltR c hm)) hrec
        subst hcg
        refine ⟨eDc.trans eRec, ⟨c, ofBytes cb⟩ :: paths, ?_⟩
        unfold aggrAssertStructuralDifference64Fuel
        simp [hgN, pathTableLookup64, hdc, hfresh]

/-- **`Aggregation::aggr_assert_structural_difference` refines
`aggrAssertStructuralDifference64`.** -/
theorem assert_structural_difference_refines' {L M O : List Addr64}
    {leftRoot rightRoot : Addr64} {x y lr rr o r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hx : RepAL64 h L x) (hy : RepAL64 h M y)
    (hl : RepAddr64 h leftRoot lr) (hr : RepAddr64 h rightRoot rr) (ho : RepAL64 h O o)
    (hsL : StrictSorted64 L) (hsR : StrictSorted64 M)
    (ob : ObsFn W "Aggregation::aggr_assert_structural_difference" [x, y, lr, rr, o] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ paths : PathTable64,
      aggrAssertStructuralDifference64 L M leftRoot rightRoot O paths = 1 :=
  assert_structural_difference_refines _ L M O (by omega) hx hy hl hr ho hsL hsR ob hb

/-- Direct list-level soundness of **`Aggregation::aggr_assert_structural_difference`**:
left assumptions are preserved (`L ⊆ O`), every dropped right assumption has a table-scoped
64-byte Merkle path from `aggrLeafHash64 a` to `leftRoot` (and an unscoped `AggrMerklePathTo64`),
every output assumption comes from `L` or `M`, and `O` is strictly sorted. -/
theorem assert_structural_difference_sound {L M O : List Addr64}
    {leftRoot rightRoot : Addr64} {x y lr rr o r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hx : RepAL64 h L x) (hy : RepAL64 h M y)
    (hl : RepAddr64 h leftRoot lr) (hr : RepAddr64 h rightRoot rr) (ho : RepAL64 h O o)
    (hsL : StrictSorted64 L) (hsR : StrictSorted64 M)
    (ob : ObsFn W "Aggregation::aggr_assert_structural_difference" [x, y, lr, rr, o] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ paths : PathTable64,
      aggrAssertStructuralDifference64 L M leftRoot rightRoot O paths = 1 ∧
      StrictSorted64 O ∧
      (∀ a ∈ L, a ∈ O) ∧
      (∀ a ∈ M, a ∉ O →
        AggrMerklePathTo64 leftRoot (aggrLeafHash64 a) ∧
        aggrLeafPreimage64 a ∈ aggrPathTablePreimages64 paths ∧
        AggrMerklePathToOn64 (aggrPathTablePreimages64 paths) leftRoot (aggrLeafHash64 a)) ∧
      (∀ a ∈ O, a ∈ L ∨ a ∈ M) := by
  obtain ⟨ext, paths, hok⟩ := assert_structural_difference_refines' hx hy hl hr ho hsL hsR ob hb
  have hsO := aggrAssertStructuralDifference64_strictSorted hsL hsR hok
  obtain ⟨hLp, hDr, hSub⟩ := aggrAssertStructuralDifference64_sound hsL hsR hok
  obtain ⟨-, hDrOn, -⟩ :=
    aggrAssertStructuralDifference64_soundOn hsL hsR (preimagesIn_refl _) hok
  refine ⟨ext, paths, hok, hsO, hLp, fun a ha hna => ?_, hSub⟩
  obtain ⟨hleaf, hpOn⟩ := hDrOn a ha hna
  exact ⟨hDr a ha hna, hleaf, hpOn⟩

/-! ### List-level corollaries for the flat set helpers (`ShapesSets`, `ShapesUnion`, `ShapesDiff`) -/

/-- `Aggregation::aggr_assert_same_list` forces `L = M` with no allocation. -/
theorem assert_same_list_eq {L M : List Addr64} {x y r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAL64 h L x) (hy : RepAL64 h M y)
    (ob : ObsFn W "Aggregation::aggr_assert_same_list" [x, y] h r h' cs) :
    L = M ∧ h' = h :=
  assert_same_list_refines L hx hy ob

/-- `Aggregation::aggr_assert_union` ensures `O` contains exactly the elements of `L` and `M`. -/
theorem assert_union_sound {L M O : List Addr64} {x y z r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAL64 h L x) (hy : RepAL64 h M y) (hz : RepAL64 h O z)
    (ob : ObsFn W "Aggregation::aggr_assert_union" [x, y, z] h r h' cs) :
    (∀ a, a ∈ O ↔ a ∈ L ∨ a ∈ M) ∧ h' = h := by
  obtain ⟨hu, hh⟩ := assert_union_refines' hx hy hz ob
  exact ⟨aggrAssertUnion64_sound hu, hh⟩

/-- `Aggregation::aggr_assert_disjoint` ensures strictly sorted `L` and `M` are disjoint. -/
theorem assert_disjoint_sound {L M : List Addr64} {x y r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAL64 h L x) (hy : RepAL64 h M y)
    (hsL : StrictSorted64 L) (hsM : StrictSorted64 M)
    (ob : ObsFn W "Aggregation::aggr_assert_disjoint" [x, y] h r h' cs) :
    (∀ a ∈ L, a ∉ M) ∧ h' = h := by
  obtain ⟨hd, hh⟩ := assert_disjoint_refines' hx hy ob
  exact ⟨aggrAssertDisjoint64_sound hsL hsM hd, hh⟩

/-- `Aggregation::aggr_assert_disjoint_union` ensures strictly sorted `L` and `M` are disjoint and
`O` is their union. -/
theorem assert_disjoint_union_sound {L M O : List Addr64} {x y z r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAL64 h L x) (hy : RepAL64 h M y) (hz : RepAL64 h O z)
    (hsL : StrictSorted64 L) (hsM : StrictSorted64 M)
    (ob : ObsFn W "Aggregation::aggr_assert_disjoint_union" [x, y, z] h r h' cs) :
    (∀ a ∈ L, a ∉ M) ∧ (∀ a, a ∈ O ↔ a ∈ L ∨ a ∈ M) ∧ h' = h := by
  obtain ⟨hdu, hh⟩ := assert_disjoint_union_refines' hx hy hz ob
  obtain ⟨hd, hu⟩ := aggrAssertDisjointUnion64_sound hsL hsM hdu
  exact ⟨hd, hu, hh⟩

/-- `Aggregation::aggr_assert_difference` ensures unidirectional discharge: `L ⊆ O`,
`M \ O ⊆ S`, and `O ⊆ L ∪ M`, with no allocation. -/
theorem assert_difference_sound {L M S O : List Addr64} {x y z o r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAL64 h L x) (hy : RepAL64 h M y)
    (hz : RepAL64 h S z) (ho : RepAL64 h O o)
    (hsL : StrictSorted64 L) (hsM : StrictSorted64 M) (hsS : StrictSorted64 S)
    (ob : ObsFn W "Aggregation::aggr_assert_difference" [x, y, z, o] h r h' cs) :
    (∀ a ∈ L, a ∈ O) ∧ (∀ a ∈ M, a ∉ O → a ∈ S) ∧ (∀ a ∈ O, a ∈ L ∨ a ∈ M) ∧ h' = h := by
  obtain ⟨hd, hh⟩ := assert_difference_refines' hx hy hz ho ob
  obtain ⟨hLp, hRd, hSub⟩ := aggrAssertDifference64_sound hsL hsM hsS hd
  exact ⟨hLp, hRd, hSub, hh⟩

/-! ## Section 4: Pair witnesses, tail refinements, and full pair refinements -/

/-- Tree-byte and 64-byte leaf-list witness recovered from an execution of `Aggregation::aggr_pair`. -/
structure FlatPairWitness where
  leftAxBytes : List UInt8
  rightAxBytes : List UInt8
  outAxBytes : List UInt8
  leftSubjBytes : List UInt8
  rightSubjBytes : List UInt8
  leftAsmBytes : List UInt8
  rightAsmBytes : List UInt8
  outSubjBytes : List UInt8
  outAsmBytes : List UInt8
  leftSubjects : List Addr64
  rightSubjects : List Addr64
  leftAssumptions : List Addr64
  rightAssumptions : List Addr64
  outSubjects : List Addr64
  outAssumptions : List Addr64
  deriving BEq, DecidableEq, Repr

/-- Tree-byte, 64-byte leaf-list, and discharge-path witness recovered from an execution of
`Aggregation::aggr_pair_structural`. -/
structure StructuralPairWitness where
  leftAxBytes : List UInt8
  rightAxBytes : List UInt8
  outAxBytes : List UInt8
  leftAsmBytes : List UInt8
  rightAsmBytes : List UInt8
  outAsmBytes : List UInt8
  leftAssumptions : List Addr64
  rightAssumptions : List Addr64
  outAssumptions : List Addr64
  paths : PathTable64
  deriving BEq, DecidableEq, Repr

/-- All pure 64-byte mirror checks verified by `Aggregation::aggr_pair` on parsed claims
`pL`, `pR`, `pO`. -/
structure FlatPairWitness.Valid (pL pR pO : ParseCheckEnvOut64) (w : FlatPairWitness) : Prop where
  sameBaseLR : assertSameContextBase64 pL.ctx pR.ctx = 1
  sameBaseLO : assertSameContextBase64 pL.ctx pO.ctx = 1
  axiomsMerge : aggrAssertAxiomsMerge64 pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
    (ofBytes w.leftAxBytes) (ofBytes w.rightAxBytes) (ofBytes w.outAxBytes) = 1
  leftSubj : aggrCheckCanonicalTree64 pL.root (ofBytes w.leftSubjBytes) =
    ⟨1, w.leftSubjects, .nil⟩
  rightSubj : aggrCheckCanonicalTree64 pR.root (ofBytes w.rightSubjBytes) =
    ⟨1, w.rightSubjects, .nil⟩
  leftAsm : aggrCheckOptionalTree64 pL.assumptions (ofBytes w.leftAsmBytes) =
    ⟨1, w.leftAssumptions, .nil⟩
  rightAsm : aggrCheckOptionalTree64 pR.assumptions (ofBytes w.rightAsmBytes) =
    ⟨1, w.rightAssumptions, .nil⟩
  outSubj : aggrCheckCanonicalTree64 pO.root (ofBytes w.outSubjBytes) =
    ⟨1, w.outSubjects, .nil⟩
  outAsm : aggrCheckOptionalTree64 pO.assumptions (ofBytes w.outAsmBytes) =
    ⟨1, w.outAssumptions, .nil⟩
  disjointL : aggrAssertDisjoint64 w.leftSubjects w.leftAssumptions = 1
  disjointR : aggrAssertDisjoint64 w.rightSubjects w.rightAssumptions = 1
  disjointUnion : aggrAssertDisjointUnion64 w.leftSubjects w.rightSubjects w.outSubjects = 1
  diff : aggrAssertDifference64 w.leftAssumptions w.rightAssumptions
    w.leftSubjects w.outAssumptions = 1

/-- All pure 64-byte mirror checks verified by `Aggregation::aggr_pair_structural` on parsed
claims `pL`, `pR`, `pO`. -/
structure StructuralPairWitness.Valid (pL pR pO : ParseCheckEnvOut64)
    (w : StructuralPairWitness) : Prop where
  sameBaseLR : assertSameContextBase64 pL.ctx pR.ctx = 1
  sameBaseLO : assertSameContextBase64 pL.ctx pO.ctx = 1
  axiomsMerge : aggrAssertAxiomsMerge64 pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
    (ofBytes w.leftAxBytes) (ofBytes w.rightAxBytes) (ofBytes w.outAxBytes) = 1
  rootsNe : pL.root ≠ pR.root
  outRootEq : pO.root = aggrNodeHash64 pL.root pR.root
  leftAsm : aggrCheckOptionalTree64 pL.assumptions (ofBytes w.leftAsmBytes) =
    ⟨1, w.leftAssumptions, .nil⟩
  rightAsm : aggrCheckOptionalTree64 pR.assumptions (ofBytes w.rightAsmBytes) =
    ⟨1, w.rightAssumptions, .nil⟩
  outAsm : aggrCheckOptionalTree64 pO.assumptions (ofBytes w.outAsmBytes) =
    ⟨1, w.outAssumptions, .nil⟩
  diff : aggrAssertStructuralDifference64 w.leftAssumptions w.rightAssumptions
    pL.root pR.root w.outAssumptions w.paths = 1

/-- Finite list of 65- and 129-byte Merkle preimages hashed while checking a `FlatPairWitness`. -/
def FlatPairWitness.preimages (w : FlatPairWitness) : List ByteArray :=
  aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.leftAxBytes)) ++
  aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.rightAxBytes)) ++
  aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.outAxBytes)) ++
  aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.leftSubjBytes)) ++
  aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.rightSubjBytes)) ++
  aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.leftAsmBytes)) ++
  aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.rightAsmBytes)) ++
  aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.outSubjBytes)) ++
  aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.outAsmBytes))

/-- Finite list of 65- and 129-byte Merkle preimages hashed while checking a
`StructuralPairWitness` for child subject roots `pL.root` and `pR.root`. -/
def StructuralPairWitness.preimages (pL pR : ParseCheckEnvOut64) (w : StructuralPairWitness) :
    List ByteArray :=
  aggrNodePreimage64 pL.root pR.root ::
  (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.leftAxBytes)) ++
   aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.rightAxBytes)) ++
   aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.outAxBytes)) ++
   aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.leftAsmBytes)) ++
   aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.rightAsmBytes)) ++
   aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.outAsmBytes)) ++
   aggrPathTablePreimages64 w.paths)

/-- **Post-prefix tail of `Aggregation::aggr_pair`**: given represented 64-byte axioms, roots,
and assumptions for `pL`, `pR`, `pO` and the 11 `ObsFn W` calls from `aggr_assert_axioms_merge`
through `aggr_assert_difference`, produces a valid `FlatPairWitness`. Reusable from prepared
fixed-key worlds once the calls are moved to `W` via `obs_of_sharedCalls`. -/
theorem flat_pair_tail_refines {pL pR pO : ParseCheckEnvOut64}
    {axL axR axO rL rR rO asmL asmR asmO : SourceValue F}
    {h m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 h' : Heap F}
    {v1 vLS vRS vLA vRA vOS vOA v8 v9 v10 v11 : SourceValue F}
    {cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 : List (Call F)}
    (hsLR : assertSameContextBase64 pL.ctx pR.ctx = 1)
    (hsLO : assertSameContextBase64 pL.ctx pO.ctx = 1)
    (haxL : RepOptAddr64 h pL.ctx.axioms axL) (haxR : RepOptAddr64 h pR.ctx.axioms axR)
    (haxO : RepOptAddr64 h pO.ctx.axioms axO)
    (hrL : RepAddr64 h pL.root rL) (hrR : RepAddr64 h pR.root rR) (hrO : RepAddr64 h pO.root rO)
    (hasmL : RepOptAddr64 h pL.assumptions asmL) (hasmR : RepOptAddr64 h pR.assumptions asmR)
    (hasmO : RepOptAddr64 h pO.assumptions asmO)
    (oAx : ObsFn W "Aggregation::aggr_assert_axioms_merge" [axL, axR, axO] h v1 m1 cs1)
    (bAx : FieldArgsBounded cs1 callBound)
    (oLS : ObsFn W "Aggregation::aggr_load_canonical_tree" [rL] m1 vLS m2 cs2)
    (bLS : FieldArgsBounded cs2 callBound)
    (oRS : ObsFn W "Aggregation::aggr_load_canonical_tree" [rR] m2 vRS m3 cs3)
    (bRS : FieldArgsBounded cs3 callBound)
    (oLA : ObsFn W "Aggregation::aggr_load_optional_tree" [asmL] m3 vLA m4 cs4)
    (bLA : FieldArgsBounded cs4 callBound)
    (oRA : ObsFn W "Aggregation::aggr_load_optional_tree" [asmR] m4 vRA m5 cs5)
    (bRA : FieldArgsBounded cs5 callBound)
    (oOS : ObsFn W "Aggregation::aggr_load_canonical_tree" [rO] m5 vOS m6 cs6)
    (bOS : FieldArgsBounded cs6 callBound)
    (oOA : ObsFn W "Aggregation::aggr_load_optional_tree" [asmO] m6 vOA m7 cs7)
    (bOA : FieldArgsBounded cs7 callBound)
    (oDL : ObsFn W "Aggregation::aggr_assert_disjoint" [vLS, vLA] m7 v8 m8 cs8)
    (oDR : ObsFn W "Aggregation::aggr_assert_disjoint" [vRS, vRA] m8 v9 m9 cs9)
    (oDU : ObsFn W "Aggregation::aggr_assert_disjoint_union" [vLS, vRS, vOS] m9 v10 m10 cs10)
    (oDf : ObsFn W "Aggregation::aggr_assert_difference" [vLA, vRA, vLS, vOA] m10 v11 h' cs11) :
    Heap.Extends h h' ∧ ∃ w : FlatPairWitness, w.Valid pL pR pO := by
  obtain ⟨e1, tLAx, tRAx, tOAx, hAx⟩ := assert_axioms_merge_bounded haxL haxR haxO oAx bAx
  obtain ⟨e2, tLS, SL, hLS, rLS'⟩ := load_canonical_tree_bounded (hrL.mono e1) oLS bLS
  have e12 := e1.trans e2
  obtain ⟨e3, tRS, SR, hRS, rRS'⟩ := load_canonical_tree_bounded (hrR.mono e12) oRS bRS
  have e13 := e12.trans e3
  obtain ⟨e4, tLA, AL, hLA, rLA'⟩ := load_optional_tree_bounded (hasmL.mono e13) oLA bLA
  have e14 := e13.trans e4
  obtain ⟨e5, tRA, AR, hRA, rRA'⟩ := load_optional_tree_bounded (hasmR.mono e14) oRA bRA
  have e15 := e14.trans e5
  obtain ⟨e6, tOS, SO, hOS, rOS'⟩ := load_canonical_tree_bounded (hrO.mono e15) oOS bOS
  have e16 := e15.trans e6
  obtain ⟨e7, tOA, AO, hOA, rOA'⟩ := load_optional_tree_bounded (hasmO.mono e16) oOA bOA
  have rLS7 := repAL64_mono (e3.trans (e4.trans (e5.trans (e6.trans e7)))) rLS'
  have rRS7 := repAL64_mono (e4.trans (e5.trans (e6.trans e7))) rRS'
  have rLA7 := repAL64_mono (e5.trans (e6.trans e7)) rLA'
  have rRA7 := repAL64_mono (e6.trans e7) rRA'
  have rOS7 := repAL64_mono e7 rOS'
  obtain ⟨hDL, rfl⟩ := assert_disjoint_refines' rLS7 rLA7 oDL
  obtain ⟨hDR, rfl⟩ := assert_disjoint_refines' rRS7 rRA7 oDR
  obtain ⟨hDU, rfl⟩ := assert_disjoint_union_refines' rLS7 rRS7 rOS7 oDU
  obtain ⟨hDf, rfl⟩ := assert_difference_refines' rLA7 rRA7 rLS7 rOA' oDf
  exact ⟨e16.trans e7,
    ⟨tLAx, tRAx, tOAx, tLS, tRS, tLA, tRA, tOS, tOA, SL, SR, AL, AR, SO, AO⟩,
    ⟨hsLR, hsLO, hAx, hLS, hRS, hLA, hRA, hOS, hOA, hDL, hDR, hDU, hDf⟩⟩

/-- **Post-prefix tail of `Aggregation::aggr_pair_structural`**: given represented 64-byte axioms,
roots, and assumptions for `pL`, `pR`, `pO` and the 8 `ObsFn W` calls from
`aggr_assert_axioms_merge` through `aggr_assert_structural_difference`, produces a valid
`StructuralPairWitness`. Reusable from prepared fixed-key worlds once the calls are moved to `W`
via `obs_of_sharedCalls`. -/
theorem structural_pair_tail_refines {pL pR pO : ParseCheckEnvOut64}
    {axL axR axO rL rR rO asmL asmR asmO : SourceValue F}
    {h m1 m2 m3 m4 m5 m6 m7 h' : Heap F}
    {v1 veqLR vNode veqO vLA vRA vOA v8 : SourceValue F}
    {cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 : List (Call F)}
    (hsLR : assertSameContextBase64 pL.ctx pR.ctx = 1)
    (hsLO : assertSameContextBase64 pL.ctx pO.ctx = 1)
    (haxL : RepOptAddr64 h pL.ctx.axioms axL) (haxR : RepOptAddr64 h pR.ctx.axioms axR)
    (haxO : RepOptAddr64 h pO.ctx.axioms axO)
    (hrL : RepAddr64 h pL.root rL) (hrR : RepAddr64 h pR.root rR) (hrO : RepAddr64 h pO.root rO)
    (hasmL : RepOptAddr64 h pL.assumptions asmL) (hasmR : RepOptAddr64 h pR.assumptions asmR)
    (hasmO : RepOptAddr64 h pO.assumptions asmO)
    (oAx : ObsFn W "Aggregation::aggr_assert_axioms_merge" [axL, axR, axO] h v1 m1 cs1)
    (bAx : FieldArgsBounded cs1 callBound)
    (oEqLR : ObsFn W "B2M16::address64_eq" [rL, rR] m1 veqLR m2 cs2) (hEqLR : veqLR = .field 0)
    (oNode : ObsFn W "Aggregation::aggr_node_hash" [rL, rR] m2 vNode m3 cs3)
    (oEqO : ObsFn W "B2M16::address64_eq" [rO, vNode] m3 veqO m4 cs4) (hEqO : veqO = .field 1)
    (oLA : ObsFn W "Aggregation::aggr_load_optional_tree" [asmL] m4 vLA m5 cs5)
    (bLA : FieldArgsBounded cs5 callBound)
    (oRA : ObsFn W "Aggregation::aggr_load_optional_tree" [asmR] m5 vRA m6 cs6)
    (bRA : FieldArgsBounded cs6 callBound)
    (oOA : ObsFn W "Aggregation::aggr_load_optional_tree" [asmO] m6 vOA m7 cs7)
    (bOA : FieldArgsBounded cs7 callBound)
    (oSD : ObsFn W "Aggregation::aggr_assert_structural_difference"
      [vLA, vRA, rL, rR, vOA] m7 v8 h' cs8)
    (bSD : FieldArgsBounded cs8 callBound) :
    Heap.Extends h h' ∧ ∃ w : StructuralPairWitness, w.Valid pL pR pO := by
  obtain ⟨e1, tLAx, tRAx, tOAx, hAx⟩ := assert_axioms_merge_bounded haxL haxR haxO oAx bAx
  obtain ⟨hrEqLR, rfl⟩ := address64_eq_refines (hrL.mono e1) (hrR.mono e1) oEqLR
  have hNe : pL.root ≠ pR.root := by
    intro heq
    rw [hrEqLR] at hEqLR
    simp [heq] at hEqLR
  obtain ⟨e3, hNode⟩ := node_hash_refines (hrL.mono e1) (hrR.mono e1) oNode
  have e13 := e1.trans e3
  obtain ⟨hrEqO, rfl⟩ := address64_eq_refines (hrO.mono e13) hNode oEqO
  have hOutEq : pO.root = aggrNodeHash64 pL.root pR.root := by
    by_contra hne'
    rw [hrEqO] at hEqO
    simp [hne'] at hEqO
  obtain ⟨e5, tLA, AL, hLA, rLA'⟩ := load_optional_tree_bounded (hasmL.mono e13) oLA bLA
  have e15 := e13.trans e5
  obtain ⟨e6, tRA, AR, hRA, rRA'⟩ := load_optional_tree_bounded (hasmR.mono e15) oRA bRA
  have e16 := e15.trans e6
  obtain ⟨e7, tOA, AO, hOA, rOA'⟩ := load_optional_tree_bounded (hasmO.mono e16) oOA bOA
  have e17 := e16.trans e7
  have hLAok : (aggrCheckOptionalTree64 pL.assumptions (ofBytes tLA)).ok = 1 := by simp [hLA]
  have hRAok : (aggrCheckOptionalTree64 pR.assumptions (ofBytes tRA)).ok = 1 := by simp [hRA]
  have hsAL : StrictSorted64 AL := by
    simpa [hLA] using (aggrCheckOptionalTree64_sound hLAok).1
  have hsAR : StrictSorted64 AR := by
    simpa [hRA] using (aggrCheckOptionalTree64_sound hRAok).1
  obtain ⟨e8, paths, hSD⟩ := assert_structural_difference_refines'
    (repAL64_mono (e6.trans e7) rLA') (repAL64_mono e7 rRA')
    (hrL.mono e17) (hrR.mono e17) rOA' hsAL hsAR oSD bSD
  exact ⟨e17.trans e8,
    ⟨tLAx, tRAx, tOAx, tLA, tRA, tOA, AL, AR, AO, paths⟩,
    ⟨hsLR, hsLO, hAx, hNe, hOutEq, hLA, hRA, hOA, hSD⟩⟩

private theorem tuple3_eq {a1 a2 a3 b1 b2 b3 : SourceValue F}
    (h : Value.tuple [a1, a2, a3] = Value.tuple [b1, b2, b3]) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  simpa using h

/-- **Shapes 2–5 (`Aggregation::aggr_pair`)**: extracts the two child-check observations, the three
claim preimages `lB`, `rB`, `oB` (each bound to its packed 64-byte `B2M16` digest and accepted by
`parseCheckEnv64`), and a valid `FlatPairWitness`. -/
theorem aggr_pair_refines {lk rk dv da vi ai ad od r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (lB rB oB : List UInt8) (mL mR : Heap F) (csL csR : List (Call F)),
      ObsFn W "Aggregation::aggr_child_check_env_digest"
        [lk, .field 0, dv, da, vi, ai, ad] h (digestWV (b2m16KeyDigest lB)) mL csL ∧
      ObsFn W "Aggregation::aggr_child_check_env_digest"
        [rk, .field 1, dv, da, vi, ai, ad] mL (digestWV (b2m16KeyDigest rB)) mR csR ∧
      csL ⊆ cs ∧ csR ⊆ cs ∧
      lB.length ≤ 8 * callBound + 7 ∧ rB.length ≤ 8 * callBound + 7 ∧
      oB.length ≤ 8 * callBound + 7 ∧
      od = digestWV (b2m16KeyDigest oB) ∧
      (parseCheckEnv64 (ofBytes lB)).ok = 1 ∧
      (parseCheckEnv64 (ofBytes rB)).ok = 1 ∧
      (parseCheckEnv64 (ofBytes oB)).ok = 1 ∧
      ∃ w : FlatPairWitness, w.Valid
        (parseCheckEnv64 (ofBytes lB))
        (parseCheckEnv64 (ofBytes rB))
        (parseCheckEnv64 (ofBytes oB)) := by
  have eAll := ob.heap_extends
  cases «Aggregation::aggr_pair».obs ob with
  | run vL mL csL vR mR csR mPL csPL sL mLL csLL rL asmL mPR csPR sR mLR csLR rR asmR
      _ oidx olen sO mRO csRO dO mH csH pvO mP csP mPO csPO rO asmO _ mCR csCR _ mCO csCO
      _ _ axL _ _ _ axR _ _ _ axO _ _ mAx csAx vLS mLS csLS vRS mRS csRS vLA mLA csLA
      vRA mRA csRA vOS mOS csOS vOA mOA csOA _ mDL csDL _ mDR csDR _ mDU csDU _ mDf csDf
      dispL dispR loadL parseL loadR parseR _ _ readO hashO packO outEq parseO cmpR cmpO
      oAx oLS oRS oLA oRA oOS oOA oDL oDR oDU oDf _ hh hcs =>
    obtain ⟨-, lB, lenL, stL, hdL⟩ := load_preimage_bounded loadL (by fab_sub hcs, hb)
    obtain ⟨ePL, okL, _, _, _, eqL, ctxL, hrL, hasmL⟩ := parse_check_env_refines stL parseL
    obtain ⟨ecL, erL, eaL⟩ := tuple3_eq eqL.symm
    rw [ecL] at ctxL; rw [erL] at hrL; rw [eaL] at hasmL
    obtain ⟨eLR, rB, lenR, stR, hdR⟩ := load_preimage_bounded loadR (by fab_sub hcs, hb)
    obtain ⟨ePR, okR, _, _, _, eqR, ctxR, hrR, hasmR⟩ := parse_check_env_refines stR parseR
    obtain ⟨ecR, erR, eaR⟩ := tuple3_eq eqR.symm
    rw [ecR] at ctxR; rw [erR] at hrR; rw [eaR] at hasmR
    obtain ⟨eRO, oB, lenO, stO⟩ := Refine.Outer.read_byte_stream_bounded readO (by fab_sub hcs, hb)
    obtain ⟨eHP, hdO⟩ := pack_hash_b2m16_spec (lt_of_le_of_lt lenO (by decide)) stO hashO packO
    obtain ⟨ePO, okO, _, _, _, eqO, ctxO, hrO, hasmO⟩ :=
      parse_check_env_refines (stream_mono eHP stO) parseO
    obtain ⟨ecO, erO, eaO⟩ := tuple3_eq eqO.symm
    rw [ecO] at ctxO; rw [erO] at hrO; rw [eaO] at hasmO
    have eLtoO := (eLR.trans ePR).trans (eRO.trans (eHP.trans ePO))
    have eRtoO := eRO.trans (eHP.trans ePO)
    obtain ⟨hsLR, rfl⟩ :=
      assert_same_context_base_refines (ctxL.mono eLtoO) (ctxR.mono eRtoO) cmpR
    obtain ⟨hsLO, rfl⟩ := assert_same_context_base_refines (ctxL.mono eLtoO) ctxO cmpO
    obtain ⟨-, w, hw⟩ := flat_pair_tail_refines hsLR hsLO
      (repCtx64_axioms (ctxL.mono eLtoO)) (repCtx64_axioms (ctxR.mono eRtoO)) (repCtx64_axioms ctxO)
      (hrL.mono eLtoO) (hrR.mono eRtoO) hrO (hasmL.mono eLtoO) (hasmR.mono eRtoO) hasmO
      oAx (by fab_sub hcs, hb) oLS (by fab_sub hcs, hb) oRS (by fab_sub hcs, hb)
      oLA (by fab_sub hcs, hb) oRA (by fab_sub hcs, hb) oOS (by fab_sub hcs, hb)
      oOA (by fab_sub hcs, hb) oDL oDR oDU oDf
    rw [hdL] at dispL
    rw [hdR] at dispR
    refine ⟨eAll, lB, rB, oB, mL, mR, csL, csR, dispL, dispR, ?_, ?_, lenL, lenR, lenO,
      outEq.symm.trans hdO, okL, okR, okO, w, hw⟩
    · intro x hx; rw [hcs]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    · intro x hx; rw [hcs]
      exact List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))

/-- **Shapes 6–9 (`Aggregation::aggr_pair_structural`)**: extracts the two child-check
observations, the three claim preimages `lB`, `rB`, `oB`, and a valid `StructuralPairWitness`. -/
theorem aggr_pair_structural_refines {lk rk dv da vi ai ad od r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_pair_structural" [lk, rk, dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (lB rB oB : List UInt8) (mL mR : Heap F) (csL csR : List (Call F)),
      ObsFn W "Aggregation::aggr_child_check_env_digest"
        [lk, .field 0, dv, da, vi, ai, ad] h (digestWV (b2m16KeyDigest lB)) mL csL ∧
      ObsFn W "Aggregation::aggr_child_check_env_digest"
        [rk, .field 1, dv, da, vi, ai, ad] mL (digestWV (b2m16KeyDigest rB)) mR csR ∧
      csL ⊆ cs ∧ csR ⊆ cs ∧
      lB.length ≤ 8 * callBound + 7 ∧ rB.length ≤ 8 * callBound + 7 ∧
      oB.length ≤ 8 * callBound + 7 ∧
      od = digestWV (b2m16KeyDigest oB) ∧
      (parseCheckEnv64 (ofBytes lB)).ok = 1 ∧
      (parseCheckEnv64 (ofBytes rB)).ok = 1 ∧
      (parseCheckEnv64 (ofBytes oB)).ok = 1 ∧
      ∃ w : StructuralPairWitness, w.Valid
        (parseCheckEnv64 (ofBytes lB))
        (parseCheckEnv64 (ofBytes rB))
        (parseCheckEnv64 (ofBytes oB)) := by
  have eAll := ob.heap_extends
  cases «Aggregation::aggr_pair_structural».obs ob with
  | run vL mL csL vR mR csR mPL csPL sL mLL csLL rL asmL mPR csPR sR mLR csLR rR asmR
      _ oidx olen sO mRO csRO dO mH csH pvO mP csP mPO csPO rO asmO _ mCR csCR _ mCO csCO
      _ _ axL _ _ _ axR _ _ _ axO _ _ mAx csAx veqLR mEqLR csEqLR vNode mNode csNode
      veqO mEqO csEqO vLA mLA csLA vRA mRA csRA vOA mOA csOA _ mSD csSD
      dispL dispR loadL parseL loadR parseR _ _ readO hashO packO outEq parseO cmpR cmpO
      oAx oEqLR hEqLR oNode oEqO hEqO oLA oRA oOA oSD _ hh hcs =>
    obtain ⟨-, lB, lenL, stL, hdL⟩ := load_preimage_bounded loadL (by fab_sub hcs, hb)
    obtain ⟨ePL, okL, _, _, _, eqL, ctxL, hrL, hasmL⟩ := parse_check_env_refines stL parseL
    obtain ⟨ecL, erL, eaL⟩ := tuple3_eq eqL.symm
    rw [ecL] at ctxL; rw [erL] at hrL; rw [eaL] at hasmL
    obtain ⟨eLR, rB, lenR, stR, hdR⟩ := load_preimage_bounded loadR (by fab_sub hcs, hb)
    obtain ⟨ePR, okR, _, _, _, eqR, ctxR, hrR, hasmR⟩ := parse_check_env_refines stR parseR
    obtain ⟨ecR, erR, eaR⟩ := tuple3_eq eqR.symm
    rw [ecR] at ctxR; rw [erR] at hrR; rw [eaR] at hasmR
    obtain ⟨eRO, oB, lenO, stO⟩ := Refine.Outer.read_byte_stream_bounded readO (by fab_sub hcs, hb)
    obtain ⟨eHP, hdO⟩ := pack_hash_b2m16_spec (lt_of_le_of_lt lenO (by decide)) stO hashO packO
    obtain ⟨ePO, okO, _, _, _, eqO, ctxO, hrO, hasmO⟩ :=
      parse_check_env_refines (stream_mono eHP stO) parseO
    obtain ⟨ecO, erO, eaO⟩ := tuple3_eq eqO.symm
    rw [ecO] at ctxO; rw [erO] at hrO; rw [eaO] at hasmO
    have eLtoO := (eLR.trans ePR).trans (eRO.trans (eHP.trans ePO))
    have eRtoO := eRO.trans (eHP.trans ePO)
    obtain ⟨hsLR, rfl⟩ :=
      assert_same_context_base_refines (ctxL.mono eLtoO) (ctxR.mono eRtoO) cmpR
    obtain ⟨hsLO, rfl⟩ := assert_same_context_base_refines (ctxL.mono eLtoO) ctxO cmpO
    obtain ⟨-, w, hw⟩ := structural_pair_tail_refines hsLR hsLO
      (repCtx64_axioms (ctxL.mono eLtoO)) (repCtx64_axioms (ctxR.mono eRtoO)) (repCtx64_axioms ctxO)
      (hrL.mono eLtoO) (hrR.mono eRtoO) hrO (hasmL.mono eLtoO) (hasmR.mono eRtoO) hasmO
      oAx (by fab_sub hcs, hb) oEqLR hEqLR oNode oEqO hEqO
      oLA (by fab_sub hcs, hb) oRA (by fab_sub hcs, hb) oOA (by fab_sub hcs, hb)
      oSD (by fab_sub hcs, hb)
    rw [hdL] at dispL
    rw [hdR] at dispR
    refine ⟨eAll, lB, rB, oB, mL, mR, csL, csR, dispL, dispR, ?_, ?_, lenL, lenR, lenO,
      outEq.symm.trans hdO, okL, okR, okO, w, hw⟩
    · intro x hx; rw [hcs]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    · intro x hx; rw [hcs]
      exact List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))

/-- Deployed arguments to `Aggregation::aggr_child_check_env_digest` for 64-byte `B2M16`
address pointers `dv`, `da` and `AllowedParams64`. -/
def childArgs64 (kind key : Nat) (dv da : SourceValue F) (ap : AllowedParams64)
    (allowed : Digest32Words) : List (SourceValue F) :=
  [natV kind, natV key, dv, da, natV ap.verifyIdx, natV ap.aggrIdx, digestWV allowed]

/-- 64-byte child-check leaf: every derivation of `Aggregation::aggr_child_check_env_digest` at
slot `(kind, key)` returns the canonical packed 64-byte `B2M16` digest `dChild`. -/
def ChildDigestLeaf64 (kind key : Nat) (dv da : SourceValue F) (ap : AllowedParams64)
    (allowed dChild : Digest32Words) (h : Heap F) : Prop :=
  ∀ {r : SourceValue F} {h1 : Heap F} {cs : List (Call F)},
    ObsFn W "Aggregation::aggr_child_check_env_digest" (childArgs64 kind key dv da ap allowed)
      h r h1 cs →
      r = digestWV dChild ∧ DigestCanon dChild

/-- Pure 64-byte step witness for flat and structural pair verification. -/
structure AggrPairStep64 where
  child0Preimage : ByteList
  child1Preimage : ByteList
  outputBytes : ByteList
  leftAxTreeBytes : ByteList
  rightAxTreeBytes : ByteList
  outAxTreeBytes : ByteList
  leftSubjTreeBytes : ByteList
  rightSubjTreeBytes : ByteList
  leftAsmTreeBytes : ByteList
  rightAsmTreeBytes : ByteList
  outSubjTreeBytes : ByteList
  outAsmTreeBytes : ByteList
  structuralPaths : PathTable64
  deriving BEq, DecidableEq, Repr

/-- Pure 64-byte `B2M16` verifier for flat pairs (`Aggregation::aggr_pair`, shapes `2–5`). -/
def verifyShapePairFlat64 (d0 d1 out : Digest32Words) (step : AggrPairStep64) : Nat :=
  if checkPreimageDigest64 d0 step.child0Preimage == 0 ||
     checkPreimageDigest64 d1 step.child1Preimage == 0 ||
     checkPreimageDigest64 out step.outputBytes == 0 then 0
  else
    let pL := parseCheckEnv64 step.child0Preimage
    let pR := parseCheckEnv64 step.child1Preimage
    let pO := parseCheckEnv64 step.outputBytes
    if pL.ok == 0 || pR.ok == 0 || pO.ok == 0 then 0
    else if assertSameContextBase64 pL.ctx pR.ctx == 0 ||
            assertSameContextBase64 pL.ctx pO.ctx == 0 then 0
    else if aggrAssertAxiomsMerge64 pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
              step.leftAxTreeBytes step.rightAxTreeBytes step.outAxTreeBytes == 0 then 0
    else
      let cLS := aggrCheckCanonicalTree64 pL.root step.leftSubjTreeBytes
      let cRS := aggrCheckCanonicalTree64 pR.root step.rightSubjTreeBytes
      let cLA := aggrCheckOptionalTree64 pL.assumptions step.leftAsmTreeBytes
      let cRA := aggrCheckOptionalTree64 pR.assumptions step.rightAsmTreeBytes
      let cOS := aggrCheckCanonicalTree64 pO.root step.outSubjTreeBytes
      let cOA := aggrCheckOptionalTree64 pO.assumptions step.outAsmTreeBytes
      if cLS.ok == 0 || cRS.ok == 0 || cLA.ok == 0 || cRA.ok == 0 ||
         cOS.ok == 0 || cOA.ok == 0 then 0
      else if aggrAssertDisjoint64 cLS.val cLA.val == 0 ||
              aggrAssertDisjoint64 cRS.val cRA.val == 0 ||
              aggrAssertDisjointUnion64 cLS.val cRS.val cOS.val == 0 ||
              aggrAssertDifference64 cLA.val cRA.val cLS.val cOA.val == 0 then 0
      else 1

/-- Pure 64-byte `B2M16` verifier for structural pairs (`Aggregation::aggr_pair_structural`,
shapes `6–9`). -/
def verifyShapePairStructural64 (d0 d1 out : Digest32Words) (step : AggrPairStep64) : Nat :=
  if checkPreimageDigest64 d0 step.child0Preimage == 0 ||
     checkPreimageDigest64 d1 step.child1Preimage == 0 ||
     checkPreimageDigest64 out step.outputBytes == 0 then 0
  else
    let pL := parseCheckEnv64 step.child0Preimage
    let pR := parseCheckEnv64 step.child1Preimage
    let pO := parseCheckEnv64 step.outputBytes
    if pL.ok == 0 || pR.ok == 0 || pO.ok == 0 then 0
    else if assertSameContextBase64 pL.ctx pR.ctx == 0 ||
            assertSameContextBase64 pL.ctx pO.ctx == 0 then 0
    else if aggrAssertAxiomsMerge64 pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
              step.leftAxTreeBytes step.rightAxTreeBytes step.outAxTreeBytes == 0 then 0
    else if pL.root == pR.root || pO.root != aggrNodeHash64 pL.root pR.root then 0
    else
      let cLA := aggrCheckOptionalTree64 pL.assumptions step.leftAsmTreeBytes
      let cRA := aggrCheckOptionalTree64 pR.assumptions step.rightAsmTreeBytes
      let cOA := aggrCheckOptionalTree64 pO.assumptions step.outAsmTreeBytes
      if cLA.ok == 0 || cRA.ok == 0 || cOA.ok == 0 then 0
      else if aggrAssertStructuralDifference64 cLA.val cRA.val pL.root pR.root
                cOA.val step.structuralPaths == 0 then 0
      else 1

/-- **Shapes 2–5 against `verifyShapePairFlat64`**: constructs an `AggrPairStep64` accepted by
`verifyShapePairFlat64` from the two child-check leaves. -/
theorem aggr_pair_refines_verify {lk rk : Nat} {dv da : SourceValue F} {ap : AllowedParams64}
    {allowed d0 d1 out : Digest32Words} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hout : DigestCanon out)
    (leafL : ChildDigestLeaf64 lk 0 dv da ap allowed d0 h)
    (leafR : ∀ m, Heap.Extends h m → ChildDigestLeaf64 rk 1 dv da ap allowed d1 m)
    (ob : ObsFn W "Aggregation::aggr_pair"
      [natV lk, natV rk, dv, da, natV ap.verifyIdx, natV ap.aggrIdx,
        digestWV allowed, digestWV out] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    ∃ step : AggrPairStep64, verifyShapePairFlat64 d0 d1 out step = 1 := by
  obtain ⟨-, lB, rB, oB, mL, _, _, _, dispL, dispR, -, -, -, -, -, hdO, okL, okR, okO, w, hw⟩ :=
    aggr_pair_refines ob hb
  obtain ⟨heL, hcanL⟩ := leafL (by simpa [childArgs64, natV] using dispL)
  obtain ⟨heR, hcanR⟩ := leafR mL dispL.heap_extends (by simpa [childArgs64, natV] using dispR)
  have hdgL : b2m16KeyDigest lB = d0 :=
    digestWV_inj (digestCanon_packDigest (b2m16Prefix32 lB)) hcanL heL
  have hdgR : b2m16KeyDigest rB = d1 :=
    digestWV_inj (digestCanon_packDigest (b2m16Prefix32 rB)) hcanR heR
  have hdgO : out = b2m16KeyDigest oB :=
    digestWV_inj hout (digestCanon_packDigest (b2m16Prefix32 oB)) hdO
  refine ⟨⟨ofBytes lB, ofBytes rB, ofBytes oB,
      ofBytes w.leftAxBytes, ofBytes w.rightAxBytes, ofBytes w.outAxBytes,
      ofBytes w.leftSubjBytes, ofBytes w.rightSubjBytes,
      ofBytes w.leftAsmBytes, ofBytes w.rightAsmBytes,
      ofBytes w.outSubjBytes, ofBytes w.outAsmBytes, []⟩, ?_⟩
  unfold verifyShapePairFlat64
  dsimp only
  simp only [checkPreimageDigest64, b2m16KeyDigest_ofBytes, hdgL, hdgR, hdgO,
    digest32WordsEq_self, okL, okR, okO, hw.sameBaseLR, hw.sameBaseLO, hw.axiomsMerge,
    hw.leftSubj, hw.rightSubj, hw.leftAsm, hw.rightAsm, hw.outSubj, hw.outAsm,
    hw.disjointL, hw.disjointR, hw.disjointUnion, hw.diff]
  rfl

/-- **Shapes 6–9 against `verifyShapePairStructural64`**: constructs an `AggrPairStep64` accepted
by `verifyShapePairStructural64` from the two child-check leaves. -/
theorem aggr_pair_structural_refines_verify {lk rk : Nat} {dv da : SourceValue F}
    {ap : AllowedParams64} {allowed d0 d1 out : Digest32Words} {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hout : DigestCanon out)
    (leafL : ChildDigestLeaf64 lk 0 dv da ap allowed d0 h)
    (leafR : ∀ m, Heap.Extends h m → ChildDigestLeaf64 rk 1 dv da ap allowed d1 m)
    (ob : ObsFn W "Aggregation::aggr_pair_structural"
      [natV lk, natV rk, dv, da, natV ap.verifyIdx, natV ap.aggrIdx,
        digestWV allowed, digestWV out] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    ∃ step : AggrPairStep64, verifyShapePairStructural64 d0 d1 out step = 1 := by
  obtain ⟨-, lB, rB, oB, mL, _, _, _, dispL, dispR, -, -, -, -, -, hdO, okL, okR, okO, w, hw⟩ :=
    aggr_pair_structural_refines ob hb
  obtain ⟨heL, hcanL⟩ := leafL (by simpa [childArgs64, natV] using dispL)
  obtain ⟨heR, hcanR⟩ := leafR mL dispL.heap_extends (by simpa [childArgs64, natV] using dispR)
  have hdgL : b2m16KeyDigest lB = d0 :=
    digestWV_inj (digestCanon_packDigest (b2m16Prefix32 lB)) hcanL heL
  have hdgR : b2m16KeyDigest rB = d1 :=
    digestWV_inj (digestCanon_packDigest (b2m16Prefix32 rB)) hcanR heR
  have hdgO : out = b2m16KeyDigest oB :=
    digestWV_inj hout (digestCanon_packDigest (b2m16Prefix32 oB)) hdO
  have hNe : ((parseCheckEnv64 (ofBytes lB)).root == (parseCheckEnv64 (ofBytes rB)).root) = false :=
    beq_false_of_ne hw.rootsNe
  have hEq : ((parseCheckEnv64 (ofBytes oB)).root !=
      aggrNodeHash64 (parseCheckEnv64 (ofBytes lB)).root
        (parseCheckEnv64 (ofBytes rB)).root) = false := by
    simp [hw.outRootEq]
  refine ⟨⟨ofBytes lB, ofBytes rB, ofBytes oB,
      ofBytes w.leftAxBytes, ofBytes w.rightAxBytes, ofBytes w.outAxBytes,
      .nil, .nil,
      ofBytes w.leftAsmBytes, ofBytes w.rightAsmBytes,
      .nil, ofBytes w.outAsmBytes, w.paths⟩, ?_⟩
  unfold verifyShapePairStructural64
  dsimp only
  simp only [checkPreimageDigest64, b2m16KeyDigest_ofBytes, hdgL, hdgR, hdgO,
    digest32WordsEq_self, okL, okR, okO, hw.sameBaseLR, hw.sameBaseLO, hw.axiomsMerge,
    hNe, hEq, hw.leftAsm, hw.rightAsm, hw.outAsm, hw.diff]
  rfl

/-! ## Section 5: Semantic join relations and collision-free 64-byte Merkle digest equality -/

/-- Convert a 64-byte `Addr64` to a kernel `_root_.Address`. -/
def addr64ToAddress (a : Addr64) : _root_.Address :=
  ⟨⟨a.toArray⟩⟩

theorem addr64ToAddress_inj {a b : Addr64} (h : addr64ToAddress a = addr64ToAddress b) : a = b := by
  have ha : a.toArray = b.toArray := by
    have := congrArg (fun z : _root_.Address => z.hash.data) h
    exact this
  exact addr64_toList_inj (by simpa [Vector.toList] using congrArg Array.toList ha)

/-- Lift a root-to-address-set map `S` across optional 64-byte roots (`none ↦ ∅`). -/
def optAddr64Set (S : Addr64 → (_root_.Address → Prop)) :
    Option Addr64 → (_root_.Address → Prop)
  | none => fun _ => False
  | some r => S r

private theorem eq_of_optAddr64Eq_one {a b : Option Addr64} (h : optAddr64Eq a b = 1) : a = b := by
  unfold optAddr64Eq at h
  split_ifs at h with he
  exact he

/-- Soundness of `aggrAssertAxiomsMerge64` against any root-to-address-set map `S` satisfying
canonical-tree faithfulness on `tbl`. -/
theorem axiomsMerge_sound {tbl : List ByteArray}
    {S : Addr64 → (_root_.Address → Prop)}
    (hCan : ∀ {r bs}, (aggrCheckCanonicalTree64 r bs).ok = 1 →
      PreimagesIn (aggrCanonicalTreePreimages64 (aggrCheckCanonicalTree64 r bs).val) tbl →
      ∀ x, S r x ↔ ∃ d ∈ (aggrCheckCanonicalTree64 r bs).val, addr64ToAddress d = x)
    {l r o : Option Addr64} {lt rt ot : ByteList}
    (hLt : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 lt)) tbl)
    (hRt : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 rt)) tbl)
    (hOt : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 ot)) tbl)
    (hok : aggrAssertAxiomsMerge64 l r o lt rt ot = 1) :
    _root_.Aggr.AxiomMergeRel (optAddr64Set S l) (optAddr64Set S r) (optAddr64Set S o) := by
  unfold aggrAssertAxiomsMerge64 at hok
  cases l with
  | none =>
    have heq : r = o := eq_of_optAddr64Eq_one hok
    subst heq
    intro x; simp [optAddr64Set]
  | some la =>
    cases r with
    | none =>
      have heq : some la = o := eq_of_optAddr64Eq_one hok
      subst heq
      intro x; simp [optAddr64Set]
    | some ra =>
      dsimp only at hok
      by_cases hlr : la = ra
      · simp only [hlr, ↓reduceIte] at hok
        subst hlr
        have ho : some la = o := eq_of_optAddr64Eq_one hok
        subst ho
        intro x; simp [optAddr64Set]
      · simp only [hlr, ↓reduceIte] at hok
        cases o with
        | none => cases hok
        | some oa =>
          dsimp only at hok
          by_cases htrees : ((aggrCheckCanonicalTree64 la lt).ok == 1 &&
              (aggrCheckCanonicalTree64 ra rt).ok == 1 &&
              (aggrCheckCanonicalTree64 oa ot).ok == 1) = true
          · simp only [htrees, ↓reduceIte] at hok
            simp only [Bool.and_eq_true, beq_iff_eq] at htrees
            obtain ⟨⟨hlt, hrt⟩, hot⟩ := htrees
            have hun := aggrAssertUnion64_sound hok
            have hcL := hCan hlt (by rw [aggrCheckCanonicalTree64_val_eq_leaves hlt]; exact hLt)
            have hcR := hCan hrt (by rw [aggrCheckCanonicalTree64_val_eq_leaves hrt]; exact hRt)
            have hcO := hCan hot (by rw [aggrCheckCanonicalTree64_val_eq_leaves hot]; exact hOt)
            intro x
            simp only [optAddr64Set, hcL, hcR, hcO]
            constructor
            · rintro ⟨d, hd, rfl⟩
              exact (hun d).mp hd |>.elim (fun h => .inl ⟨d, h, rfl⟩) (fun h => .inr ⟨d, h, rfl⟩)
            · rintro (⟨d, h, rfl⟩ | ⟨d, h, rfl⟩)
              · exact ⟨d, (hun d).mpr (.inl h), rfl⟩
              · exact ⟨d, (hun d).mpr (.inr h), rfl⟩
          · simp [htrees] at hok

/-- Optional-tree root-to-leaf-list binding predicate. -/
def OptTreeBound (o : Option Addr64) (L : List Addr64) : Prop :=
  StrictSorted64 L ∧ (o = none → L = []) ∧
  (∀ r, o = some r → L ≠ [] ∧ aggrCanonicalRoot64 L = r)

/-- A valid optional 64-byte tree check yields `OptTreeBound`. -/
theorem optTreeBound_of_check {o : Option Addr64} {bs : ByteList} {L : List Addr64}
    (hok : aggrCheckOptionalTree64 o bs = ⟨1, L, .nil⟩) : OptTreeBound o L := by
  have h1 : (aggrCheckOptionalTree64 o bs).ok = 1 := by simp [hok]
  obtain ⟨hs, hn, hsm⟩ := aggrCheckOptionalTree64_sound h1
  rw [hok] at hs hn hsm
  exact ⟨hs, hn, hsm⟩

/-- Canonical-tree root-to-leaf-list binding predicate. -/
def CanTreeBound (r : Addr64) (L : List Addr64) : Prop :=
  L ≠ [] ∧ StrictSorted64 L ∧ aggrCanonicalRoot64 L = r

/-- A valid canonical 64-byte tree check yields `CanTreeBound`. -/
theorem canTreeBound_of_check {r : Addr64} {bs : ByteList} {L : List Addr64}
    (hok : aggrCheckCanonicalTree64 r bs = ⟨1, L, .nil⟩) : CanTreeBound r L := by
  have h1 : (aggrCheckCanonicalTree64 r bs).ok = 1 := by simp [hok]
  obtain ⟨hne, hs, hrt⟩ := aggrCheckCanonicalTree64_sound h1
  rw [hok] at hne hs hrt
  exact ⟨hne, hs, hrt⟩

/-- Pure `Addr64`-list `Aggr.JoinRel`, sortedness, root binding, and disjointness from a
valid `FlatPairWitness` (zero collision assumptions). -/
theorem FlatPairWitness.Valid.digestJoinRel {pL pR pO : ParseCheckEnvOut64} {w : FlatPairWitness}
    (hv : w.Valid pL pR pO) :
    CanTreeBound pL.root w.leftSubjects ∧
    CanTreeBound pR.root w.rightSubjects ∧
    CanTreeBound pO.root w.outSubjects ∧
    OptTreeBound pL.assumptions w.leftAssumptions ∧
    OptTreeBound pR.assumptions w.rightAssumptions ∧
    OptTreeBound pO.assumptions w.outAssumptions ∧
    (∀ x ∈ w.leftSubjects, x ∉ w.leftAssumptions) ∧
    (∀ x ∈ w.rightSubjects, x ∉ w.rightAssumptions) ∧
    (∀ x ∈ w.leftSubjects, x ∉ w.rightSubjects) ∧
    _root_.Aggr.JoinRel (· ∈ w.leftSubjects) (· ∈ w.leftAssumptions)
      (· ∈ w.rightSubjects) (· ∈ w.rightAssumptions)
      (· ∈ w.outSubjects) (· ∈ w.outAssumptions) := by
  have bLS := canTreeBound_of_check hv.leftSubj
  have bRS := canTreeBound_of_check hv.rightSubj
  have bOS := canTreeBound_of_check hv.outSubj
  have bLA := optTreeBound_of_check hv.leftAsm
  have bRA := optTreeBound_of_check hv.rightAsm
  have bOA := optTreeBound_of_check hv.outAsm
  have hdL := aggrAssertDisjoint64_sound bLS.2.1 bLA.1 hv.disjointL
  have hdR := aggrAssertDisjoint64_sound bRS.2.1 bRA.1 hv.disjointR
  obtain ⟨hdS, huS⟩ := aggrAssertDisjointUnion64_sound bLS.2.1 bRS.2.1 hv.disjointUnion
  obtain ⟨hLp, hRd, hSub⟩ := aggrAssertDifference64_sound bLA.1 bRA.1 bLS.2.1 hv.diff
  exact ⟨bLS, bRS, bOS, bLA, bRA, bOA, hdL, hdR, hdS,
    { subjects_iff := huS
      left_preserved := hLp
      discharge_right := hRd
      assumptions_sub := hSub }⟩

/-- Address-level `_root_.Aggr.JoinRel` and `_root_.Aggr.AxiomMergeRel` from a valid
`FlatPairWitness` whose 65/129-byte preimages lie in `tbl`. -/
theorem FlatPairWitness.Valid.addrJoinRel {tbl : List ByteArray}
    {S : Addr64 → (_root_.Address → Prop)}
    (hCan : ∀ {r bs}, (aggrCheckCanonicalTree64 r bs).ok = 1 →
      PreimagesIn (aggrCanonicalTreePreimages64 (aggrCheckCanonicalTree64 r bs).val) tbl →
      ∀ x, S r x ↔ ∃ d ∈ (aggrCheckCanonicalTree64 r bs).val, addr64ToAddress d = x)
    {pL pR pO : ParseCheckEnvOut64} {w : FlatPairWitness}
    (hv : w.Valid pL pR pO) (hsub : PreimagesIn w.preimages tbl) :
    _root_.Aggr.JoinRel (S pL.root) (optAddr64Set S pL.assumptions)
      (S pR.root) (optAddr64Set S pR.assumptions)
      (S pO.root) (optAddr64Set S pO.assumptions) ∧
    _root_.Aggr.AxiomMergeRel (optAddr64Set S pL.ctx.axioms)
      (optAddr64Set S pR.ctx.axioms) (optAddr64Set S pO.ctx.axioms) := by
  have pLAx : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.leftAxBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pRAx : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.rightAxBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pOAx : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.outAxBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pLS : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.leftSubjBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pRS : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.rightSubjBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pLA : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.leftAsmBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pRA : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.rightAsmBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pOS : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.outSubjBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have pOA : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.outAsmBytes))) tbl :=
    fun x hx => hsub x (by simp [FlatPairWitness.preimages, hx])
  have hOpt : ∀ {o : Option Addr64} {bs : ByteList} {L : List Addr64},
      aggrCheckOptionalTree64 o bs = ⟨1, L, .nil⟩ →
      PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 bs)) tbl →
      ∀ x, optAddr64Set S o x ↔ ∃ d ∈ L, addr64ToAddress d = x := by
    intro o bs L hok hc x
    cases o with
    | none =>
      simp only [aggrCheckOptionalTree64, ParseAddr64List.mk.injEq] at hok
      have hL : L = [] := hok.2.1.symm
      simp [optAddr64Set, hL]
    | some r =>
      dsimp only [aggrCheckOptionalTree64] at hok
      have h1 : (aggrCheckCanonicalTree64 r bs).ok = 1 := by simp [hok]
      have hci := hCan h1 (by rw [aggrCheckCanonicalTree64_val_eq_leaves h1]; exact hc) x
      simpa [optAddr64Set, hok] using hci
  have hCanL : ∀ {r bs L}, aggrCheckCanonicalTree64 r bs = ⟨1, L, .nil⟩ →
      PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 bs)) tbl →
      ∀ x, S r x ↔ ∃ d ∈ L, addr64ToAddress d = x := by
    intro r bs L hok hc x
    have h1 : (aggrCheckCanonicalTree64 r bs).ok = 1 := by simp [hok]
    simpa [hok] using hCan h1 (by rw [aggrCheckCanonicalTree64_val_eq_leaves h1]; exact hc) x
  have hLSi := hCanL hv.leftSubj pLS
  have hRSi := hCanL hv.rightSubj pRS
  have hOSi := hCanL hv.outSubj pOS
  have hLAi := hOpt hv.leftAsm pLA
  have hRAi := hOpt hv.rightAsm pRA
  have hOAi := hOpt hv.outAsm pOA
  have hJ := hv.digestJoinRel.2.2.2.2.2.2.2.2.2
  refine ⟨?_, axiomsMerge_sound hCan pLAx pRAx pOAx hv.axiomsMerge⟩
  exact
    { subjects_iff := fun x => by
        rw [hOSi, hLSi, hRSi]
        constructor
        · rintro ⟨d, hd, rfl⟩
          exact (hJ.subjects_iff d).mp hd |>.elim (fun h => .inl ⟨d, h, rfl⟩)
            (fun h => .inr ⟨d, h, rfl⟩)
        · rintro (⟨d, h, rfl⟩ | ⟨d, h, rfl⟩)
          · exact ⟨d, (hJ.subjects_iff d).mpr (.inl h), rfl⟩
          · exact ⟨d, (hJ.subjects_iff d).mpr (.inr h), rfl⟩
      left_preserved := fun x hx => by
        rcases (hLAi x).mp hx with ⟨d, hd, rfl⟩
        exact (hOAi _).mpr ⟨d, hJ.left_preserved d hd, rfl⟩
      discharge_right := fun x hx hna => by
        rcases (hRAi x).mp hx with ⟨d, hd, rfl⟩
        exact (hLSi _).mpr ⟨d, hJ.discharge_right d hd fun hm => hna ((hOAi _).mpr ⟨d, hm, rfl⟩), rfl⟩
      assumptions_sub := fun x hx => by
        rcases (hOAi x).mp hx with ⟨d, hd, rfl⟩
        exact (hJ.assumptions_sub d hd).elim (fun h => .inl ((hLAi _).mpr ⟨d, h, rfl⟩))
          (fun h => .inr ((hRAi _).mpr ⟨d, h, rfl⟩)) }

/-- Pure `Addr64`-list discharge, sortedness, and optional-root binding from a valid
`StructuralPairWitness` (zero collision assumptions). -/
theorem StructuralPairWitness.Valid.digestDischarge {pL pR pO : ParseCheckEnvOut64}
    {w : StructuralPairWitness} (hv : w.Valid pL pR pO) :
    OptTreeBound pL.assumptions w.leftAssumptions ∧
    OptTreeBound pR.assumptions w.rightAssumptions ∧
    OptTreeBound pO.assumptions w.outAssumptions ∧
    pL.root ≠ pR.root ∧
    pO.root = aggrNodeHash64 pL.root pR.root ∧
    (∀ x ∈ w.leftAssumptions, x ∈ w.outAssumptions) ∧
    (∀ x ∈ w.rightAssumptions, x ∉ w.outAssumptions →
      AggrMerklePathTo64 pL.root (aggrLeafHash64 x) ∧
      aggrLeafPreimage64 x ∈ aggrPathTablePreimages64 w.paths ∧
      AggrMerklePathToOn64 (aggrPathTablePreimages64 w.paths) pL.root (aggrLeafHash64 x)) ∧
    (∀ x ∈ w.outAssumptions, x ∈ w.leftAssumptions ∨ x ∈ w.rightAssumptions) := by
  have bLA := optTreeBound_of_check hv.leftAsm
  have bRA := optTreeBound_of_check hv.rightAsm
  have bOA := optTreeBound_of_check hv.outAsm
  obtain ⟨hLp, hDr, hSub⟩ := aggrAssertStructuralDifference64_sound bLA.1 bRA.1 hv.diff
  obtain ⟨-, hDrOn, -⟩ :=
    aggrAssertStructuralDifference64_soundOn bLA.1 bRA.1 (preimagesIn_refl _) hv.diff
  refine ⟨bLA, bRA, bOA, hv.rootsNe, hv.outRootEq, hLp, fun x hx hna => ?_, hSub⟩
  obtain ⟨hleaf, hpOn⟩ := hDrOn x hx hna
  exact ⟨hDr x hx hna, hleaf, hpOn⟩

/-- Address-level `_root_.Aggr.StructuralJoinRel` (hence `_root_.Aggr.JoinRel`) and
`_root_.Aggr.AxiomMergeRel` from a valid `StructuralPairWitness` whose 65/129-byte preimages lie
in `tbl`. -/
theorem StructuralPairWitness.Valid.addrStructuralJoinRel {tbl : List ByteArray}
    {S : Addr64 → (_root_.Address → Prop)}
    (hCan : ∀ {r bs}, (aggrCheckCanonicalTree64 r bs).ok = 1 →
      PreimagesIn (aggrCanonicalTreePreimages64 (aggrCheckCanonicalTree64 r bs).val) tbl →
      ∀ x, S r x ↔ ∃ d ∈ (aggrCheckCanonicalTree64 r bs).val, addr64ToAddress d = x)
    (hNode : ∀ {l r x}, aggrNodePreimage64 l r ∈ tbl → (S (aggrNodeHash64 l r) x ↔ S l x ∨ S r x))
    (hPath : ∀ {r d}, aggrLeafPreimage64 d ∈ tbl →
      AggrMerklePathToOn64 tbl r (aggrLeafHash64 d) → S r (addr64ToAddress d))
    {pL pR pO : ParseCheckEnvOut64} {w : StructuralPairWitness}
    (hv : w.Valid pL pR pO) (hsub : PreimagesIn (w.preimages pL pR) tbl) :
    _root_.Aggr.StructuralJoinRel (S pL.root) (optAddr64Set S pL.assumptions)
      (S pR.root) (optAddr64Set S pR.assumptions)
      (S pO.root) (optAddr64Set S pO.assumptions) ∧
    _root_.Aggr.AxiomMergeRel (optAddr64Set S pL.ctx.axioms)
      (optAddr64Set S pR.ctx.axioms) (optAddr64Set S pO.ctx.axioms) := by
  have pNode : aggrNodePreimage64 pL.root pR.root ∈ tbl :=
    hsub _ (by simp [StructuralPairWitness.preimages])
  have pLAx : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.leftAxBytes))) tbl :=
    fun x hx => hsub x (by simp [StructuralPairWitness.preimages, hx])
  have pRAx : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.rightAxBytes))) tbl :=
    fun x hx => hsub x (by simp [StructuralPairWitness.preimages, hx])
  have pOAx : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.outAxBytes))) tbl :=
    fun x hx => hsub x (by simp [StructuralPairWitness.preimages, hx])
  have pLA : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.leftAsmBytes))) tbl :=
    fun x hx => hsub x (by simp [StructuralPairWitness.preimages, hx])
  have pRA : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.rightAsmBytes))) tbl :=
    fun x hx => hsub x (by simp [StructuralPairWitness.preimages, hx])
  have pOA : PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes w.outAsmBytes))) tbl :=
    fun x hx => hsub x (by simp [StructuralPairWitness.preimages, hx])
  have pPaths : PreimagesIn (aggrPathTablePreimages64 w.paths) tbl :=
    fun x hx => hsub x (by simp [StructuralPairWitness.preimages, hx])
  have hOpt : ∀ {o : Option Addr64} {bs : ByteList} {L : List Addr64},
      aggrCheckOptionalTree64 o bs = ⟨1, L, .nil⟩ →
      PreimagesIn (aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 bs)) tbl →
      ∀ x, optAddr64Set S o x ↔ ∃ d ∈ L, addr64ToAddress d = x := by
    intro o bs L hok hc x
    cases o with
    | none =>
      simp only [aggrCheckOptionalTree64, ParseAddr64List.mk.injEq] at hok
      have hL : L = [] := hok.2.1.symm
      simp [optAddr64Set, hL]
    | some r =>
      dsimp only [aggrCheckOptionalTree64] at hok
      have h1 : (aggrCheckCanonicalTree64 r bs).ok = 1 := by simp [hok]
      simpa [optAddr64Set, hok] using
        hCan h1 (by rw [aggrCheckCanonicalTree64_val_eq_leaves h1]; exact hc) x
  have hLAi := hOpt hv.leftAsm pLA
  have hRAi := hOpt hv.rightAsm pRA
  have hOAi := hOpt hv.outAsm pOA
  have bLA := optTreeBound_of_check hv.leftAsm
  have bRA := optTreeBound_of_check hv.rightAsm
  obtain ⟨hLp, hDr, hSub⟩ :=
    aggrAssertStructuralDifference64_soundOn bLA.1 bRA.1 pPaths hv.diff
  refine ⟨?_, axiomsMerge_sound hCan pLAx pRAx pOAx hv.axiomsMerge⟩
  exact
    { subjects_iff := fun x => by rw [hv.outRootEq]; exact hNode pNode
      left_preserved := fun x hx => by
        rcases (hLAi x).mp hx with ⟨d, hd, rfl⟩
        exact (hOAi _).mpr ⟨d, hLp d hd, rfl⟩
      discharge_right := fun x hx hna => by
        rcases (hRAi x).mp hx with ⟨d, hd, rfl⟩
        have hna' : d ∉ w.outAssumptions := fun hm =>
          hna ((hOAi _).mpr ⟨d, hm, rfl⟩)
        obtain ⟨hleaf, hp⟩ := hDr d hd hna'
        exact hPath hleaf hp
      assumptions_sub := fun x hx => by
        rcases (hOAi x).mp hx with ⟨d, hd, rfl⟩
        rcases hSub d hd with hL | hR
        · exact .inl ((hLAi _).mpr ⟨d, hL, rfl⟩)
        · exact .inr ((hRAi _).mpr ⟨d, hR, rfl⟩) }

/-! ### 65/129-byte `ByteList` Merkle preimages and collision-free `B2M16` digest equality -/

/-- 65-byte `ByteList` preimage `0x00 ‖ d` hashed by `aggrLeafHash64 d`. -/
def aggrLeafPreimageBL64 (d : Addr64) : ByteList :=
  ofBytes (aggrLeafBytes64 d)

/-- 129-byte `ByteList` preimage `0x01 ‖ l ‖ r` hashed by `aggrNodeHash64 l r`. -/
def aggrNodePreimageBL64 (l r : Addr64) : ByteList :=
  ofBytes (aggrNodeBytes64 l r)

private theorem ofBytes_inj : ∀ {xs ys : List UInt8}, ofBytes xs = ofBytes ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [WireBridge.ofBytes, ByteList.cons.injEq] at h
    exact congrArg₂ List.cons (UInt8.toNat_inj.mp h.1) (ofBytes_inj h.2)

/-- `aggrLeafPreimage64 d` round-trips back to `aggrLeafPreimageBL64 d` via `ofBytes`. -/
theorem aggrLeafPreimage64_ofBytes (d : Addr64) :
    ofBytes (aggrLeafPreimage64 d).data.toList = aggrLeafPreimageBL64 d := rfl

/-- `aggrNodePreimage64 l r` round-trips back to `aggrNodePreimageBL64 l r` via `ofBytes`. -/
theorem aggrNodePreimage64_ofBytes (l r : Addr64) :
    ofBytes (aggrNodePreimage64 l r).data.toList = aggrNodePreimageBL64 l r := rfl

/-- Without a `B2M16` 32-byte prefix collision in `xs`, `aggrLeafHash64` is injective on addresses
whose 65-byte leaf preimages lie in `xs`. -/
theorem aggrLeafHash64_inj_of_noCollision {xs : List ByteList}
    (nc : ∀ a ∈ xs, ∀ b ∈ xs, b2m16Prefix32Bytes a = b2m16Prefix32Bytes b → a = b)
    {d₁ d₂ : Addr64} (h₁ : aggrLeafPreimageBL64 d₁ ∈ xs) (h₂ : aggrLeafPreimageBL64 d₂ ∈ xs)
    (heq : aggrLeafHash64 d₁ = aggrLeafHash64 d₂) : d₁ = d₂ := by
  have hpref : b2m16Prefix32Bytes (aggrLeafPreimageBL64 d₁) =
      b2m16Prefix32Bytes (aggrLeafPreimageBL64 d₂) := by
    apply b2m16Prefix32Bytes_of_bytesToAddr_eq
    simpa [aggrLeafPreimageBL64, b2m16BytesToAddr_ofBytes, aggrLeafHash64] using heq
  have hbl := nc _ h₁ _ h₂ hpref
  have hbytes := ofBytes_inj hbl
  simp only [aggrLeafBytes64, List.cons.injEq, true_and] at hbytes
  exact addr64_toList_inj hbytes

/-- Without a `B2M16` 32-byte prefix collision in `xs`, `aggrNodeHash64` is injective on pairs
whose 129-byte node preimages lie in `xs`. -/
theorem aggrNodeHash64_inj_of_noCollision {xs : List ByteList}
    (nc : ∀ a ∈ xs, ∀ b ∈ xs, b2m16Prefix32Bytes a = b2m16Prefix32Bytes b → a = b)
    {l₁ r₁ l₂ r₂ : Addr64}
    (h₁ : aggrNodePreimageBL64 l₁ r₁ ∈ xs) (h₂ : aggrNodePreimageBL64 l₂ r₂ ∈ xs)
    (heq : aggrNodeHash64 l₁ r₁ = aggrNodeHash64 l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  have hpref : b2m16Prefix32Bytes (aggrNodePreimageBL64 l₁ r₁) =
      b2m16Prefix32Bytes (aggrNodePreimageBL64 l₂ r₂) := by
    apply b2m16Prefix32Bytes_of_bytesToAddr_eq
    simpa [aggrNodePreimageBL64, b2m16BytesToAddr_ofBytes, aggrNodeHash64] using heq
  have hbl := nc _ h₁ _ h₂ hpref
  have hbytes := ofBytes_inj hbl
  simp only [aggrNodeBytes64, List.cons.injEq, true_and] at hbytes
  have hlen : l₁.toList.length = l₂.toList.length := by simp
  obtain ⟨hl, hr⟩ := List.append_inj hbytes hlen
  exact ⟨addr64_toList_inj hl, addr64_toList_inj hr⟩

/-- Without a `B2M16` 32-byte prefix collision in `xs`, domain separation (`0x00` vs `0x01`)
ensures no leaf hash equals a node hash. -/
theorem aggrLeafHash64_ne_nodeHash64_of_noCollision {xs : List ByteList}
    (nc : ∀ a ∈ xs, ∀ b ∈ xs, b2m16Prefix32Bytes a = b2m16Prefix32Bytes b → a = b)
    {d l r : Addr64} (h₁ : aggrLeafPreimageBL64 d ∈ xs) (h₂ : aggrNodePreimageBL64 l r ∈ xs) :
    aggrLeafHash64 d ≠ aggrNodeHash64 l r := by
  intro heq
  have hpref : b2m16Prefix32Bytes (aggrLeafPreimageBL64 d) =
      b2m16Prefix32Bytes (aggrNodePreimageBL64 l r) := by
    apply b2m16Prefix32Bytes_of_bytesToAddr_eq
    simpa [aggrLeafPreimageBL64, aggrNodePreimageBL64, b2m16BytesToAddr_ofBytes,
      aggrLeafHash64, aggrNodeHash64] using heq
  have hbl := nc _ h₁ _ h₂ hpref
  have hbytes := ofBytes_inj hbl
  simp [aggrLeafBytes64, aggrNodeBytes64] at hbytes

private theorem pairHashesPreimages64_size : ∀ xs : List Addr64,
    ∀ ba ∈ aggrPairHashesPreimages64 xs, ba.size = 65 ∨ ba.size = 129
  | [], _, h => by cases h
  | [l], ba, h => by
    simp only [aggrPairHashesPreimages64, List.mem_singleton] at h
    exact .inr (h ▸ aggrNodePreimage64_size l zeroAddr64)
  | l :: r :: tail, ba, h => by
    simp only [aggrPairHashesPreimages64, List.mem_cons] at h
    rcases h with rfl | htl
    · exact .inr (aggrNodePreimage64_size l r)
    · exact pairHashesPreimages64_size tail ba htl

private theorem reduceHashesPreimages64_size : ∀ (n : Nat) (xs : List Addr64)
    (ba : ByteArray), ba ∈ aggrReduceHashesPreimages64 n xs → ba.size = 65 ∨ ba.size = 129
  | 0, _, _, h => by cases h
  | _ + 1, [], _, h => by cases h
  | _ + 1, [_], _, h => by cases h
  | n + 1, a :: b :: tail, ba, h => by
    simp only [aggrReduceHashesPreimages64, List.mem_append] at h
    rcases h with h1 | h2
    · exact pairHashesPreimages64_size _ ba h1
    · exact reduceHashesPreimages64_size n _ ba h2

private theorem leafHashesPreimages64_size : ∀ xs : List Addr64,
    ∀ ba ∈ aggrLeafHashesPreimages64 xs, ba.size = 65 ∨ ba.size = 129
  | [], _, h => by cases h
  | d :: rest, ba, h => by
    simp only [aggrLeafHashesPreimages64, List.mem_cons] at h
    rcases h with rfl | htl
    · exact .inl (aggrLeafPreimage64_size d)
    · exact leafHashesPreimages64_size rest ba htl

private theorem canonicalTreePreimages64_size (xs : List Addr64) {ba : ByteArray}
    (h : ba ∈ aggrCanonicalTreePreimages64 xs) : ba.size = 65 ∨ ba.size = 129 := by
  simp only [aggrCanonicalTreePreimages64, List.mem_append] at h
  exact h.elim (leafHashesPreimages64_size xs ba) (reduceHashesPreimages64_size _ _ ba)

private theorem foldPathPreimages64_size : ∀ (rem : Nat) (h : Addr64) (s : ByteList)
    (ba : ByteArray), ba ∈ aggrFoldPathPreimages64 h rem s → ba.size = 65 ∨ ba.size = 129
  | 0, _, _, _, hm => by cases hm
  | rem + 1, h, s, ba, hm => by
    unfold aggrFoldPathPreimages64 at hm
    dsimp only at hm
    by_cases hside : ((readU8 s).ok == 0 || decide ((readU8 s).val ≥ 2)) = true
    · simp [hside] at hm
    · simp only [hside] at hm
      cases hrad : readAddr64 (readU8 s).rest with
      | none => simp [hrad] at hm
      | some p =>
        rcases p with ⟨sib, rest⟩
        simp only [hrad] at hm
        by_cases h0 : ((readU8 s).val == 0) = true
        · simp only [h0, ↓reduceIte] at hm
          rcases List.mem_cons.mp hm with rfl | htl
          · exact .inr (aggrNodePreimage64_size sib h)
          · exact foldPathPreimages64_size rem _ rest ba htl
        · simp only [h0] at hm
          rcases List.mem_cons.mp hm with rfl | htl
          · exact .inr (aggrNodePreimage64_size h sib)
          · exact foldPathPreimages64_size rem _ rest ba htl

private theorem pathTablePreimages64_size : ∀ (paths : PathTable64) (ba : ByteArray),
    ba ∈ aggrPathTablePreimages64 paths → ba.size = 65 ∨ ba.size = 129
  | [], _, h => by cases h
  | entry :: rest, ba, h => by
    simp only [aggrPathTablePreimages64, List.mem_append] at h
    rcases h with h1 | h2
    · unfold aggrDischargeChoicePreimages64 at h1
      dsimp only at h1
      split_ifs at h1
      · cases h1
      · cases h1
      · cases h1
      · rcases List.mem_cons.mp h1 with rfl | htl
        · exact .inl (aggrLeafPreimage64_size _)
        · exact foldPathPreimages64_size _ _ _ ba htl
    · exact pathTablePreimages64_size rest ba h2

/-- Every entry of `FlatPairWitness.preimages` is a 65-byte leaf or 129-byte node preimage. -/
theorem FlatPairWitness.preimages_size (w : FlatPairWitness) {ba : ByteArray}
    (h : ba ∈ w.preimages) : ba.size = 65 ∨ ba.size = 129 := by
  simp only [FlatPairWitness.preimages, List.mem_append] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact canonicalTreePreimages64_size _ h

/-- Every entry of `StructuralPairWitness.preimages` is a 65-byte leaf or 129-byte node preimage. -/
theorem StructuralPairWitness.preimages_size (pL pR : ParseCheckEnvOut64)
    (w : StructuralPairWitness) {ba : ByteArray} (h : ba ∈ w.preimages pL pR) :
    ba.size = 65 ∨ ba.size = 129 := by
  simp only [StructuralPairWitness.preimages, List.mem_cons, List.mem_append] at h
  rcases h with rfl | ((((((h | h) | h) | h) | h) | h) | h)
  · exact .inr (aggrNodePreimage64_size _ _)
  · exact canonicalTreePreimages64_size _ h
  · exact canonicalTreePreimages64_size _ h
  · exact canonicalTreePreimages64_size _ h
  · exact canonicalTreePreimages64_size _ h
  · exact canonicalTreePreimages64_size _ h
  · exact canonicalTreePreimages64_size _ h
  · exact pathTablePreimages64_size _ ba h

/-- Absence of a `B2M16` 32-byte prefix collision on `tbl.map (fun ba => ofBytes ba.data.toList)`
implies absence of an `Address.b2m16Pure` (equivalently `Address.blake3Pure`) collision on `tbl`
unconditionally for all byte arrays. Connects `Refine.Range.Collision64`-style `ByteList`
tracking directly to `ByteArray` preimage tables. -/
theorem no_address_collision_of_byteList {tbl : List ByteArray}
    (nc : ∀ a ∈ tbl.map (fun ba => ofBytes ba.data.toList),
      ∀ b ∈ tbl.map (fun ba => ofBytes ba.data.toList),
      b2m16Prefix32Bytes a = b2m16Prefix32Bytes b → a = b)
    {a b : ByteArray} (ha : a ∈ tbl) (hb : b ∈ tbl)
    (heq : _root_.Address.b2m16Pure a = _root_.Address.b2m16Pure b) : a = b := by
  have hlistEq : (b2m16Addr a.data.toList).toList = (b2m16Addr b.data.toList).toList := by
    rw [b2m16Addr_eq_b2m16Pure, b2m16Addr_eq_b2m16Pure, heq]
  have haddr : b2m16Addr a.data.toList = b2m16Addr b.data.toList :=
    addr64_toList_inj hlistEq
  have hpref : b2m16Prefix32Bytes (ofBytes a.data.toList) =
      b2m16Prefix32Bytes (ofBytes b.data.toList) := by
    apply b2m16Prefix32Bytes_of_bytesToAddr_eq
    simpa [b2m16BytesToAddr_ofBytes] using haddr
  have hof := nc _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) hpref
  have hlist : a.data.toList = b.data.toList := ofBytes_inj hof
  cases a with | mk ad =>
  cases b with | mk bd =>
  cases ad; cases bd
  subst hlist; rfl

/-- Direct corollary of `no_address_collision_of_byteList` from `¬ Refine.Range.Collision64`. -/
theorem no_address_collision_of_noCollision64 {tbl : List ByteArray} {hashed : List ByteList}
    (hsub : tbl.map (fun ba => ofBytes ba.data.toList) ⊆ hashed)
    (nc : ¬ Collision64 hashed)
    {a b : ByteArray} (ha : a ∈ tbl) (hb : b ∈ tbl)
    (heq : _root_.Address.b2m16Pure a = _root_.Address.b2m16Pure b) : a = b :=
  no_address_collision_of_byteList
    (fun _ hx _ hy hh => eq_of_noCollision64 nc (hsub hx) (hsub hy) hh)
    ha hb heq

/-- info: 'Refine.Aggregation.load_preimage_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms load_preimage_bounded

/-- info: 'Refine.Aggregation.load_canonical_tree_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms load_canonical_tree_bounded

/-- info: 'Refine.Aggregation.assert_axioms_merge_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assert_axioms_merge_bounded

/-- info: 'Refine.Aggregation.fold_path_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fold_path_refines

/-- info: 'Refine.Aggregation.discharge_choice_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms discharge_choice_sound

/-- info: 'Refine.Aggregation.assert_structural_difference_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assert_structural_difference_sound

/-- info: 'Refine.Aggregation.aggr_pair_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggr_pair_refines

/-- info: 'Refine.Aggregation.aggr_pair_structural_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggr_pair_structural_refines

/-- info: 'Refine.Aggregation.aggr_pair_refines_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggr_pair_refines_verify

/-- info: 'Refine.Aggregation.aggr_pair_structural_refines_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggr_pair_structural_refines_verify

/-- info: 'Refine.Aggregation.FlatPairWitness.Valid.addrJoinRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatPairWitness.Valid.addrJoinRel

/-- info: 'Refine.Aggregation.StructuralPairWitness.Valid.addrStructuralJoinRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StructuralPairWitness.Valid.addrStructuralJoinRel

/-- info: 'Refine.Aggregation.no_address_collision_of_noCollision64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_address_collision_of_noCollision64

end Refine.Aggregation
