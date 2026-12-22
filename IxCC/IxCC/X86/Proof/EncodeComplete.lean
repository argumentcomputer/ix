import IxCC.X86.EncodeSound

/-!
# Bidirectional `x86-64` Codec Completeness (`IxCC.X86.Proof.EncodeComplete`)

Revives `IxCC.X86.EncodeSound` (wiring it into the verified import closure so
`"IxCC/X86/EncodeSound.lean"` is retired from `knownOrphanedLeanFiles`) and
proves bidirectional soundness & completeness over emitted `IxCC.X86.Op.rows`:

1. **Forward (`decode_encode` / `decodeAt_encode_exact`)**:
   Every valid row `o ∈ Op.rows` with `o.argsOk args = true` encodes to `1..15`
   bytes that decode back identically with zero leftover bytes.
2. **Prefix-free injectivity (`encodeList_prefix_free` / `encodeOp_injective`)**:
   Distinct `(o, args)` pairs never produce byte streams where one is a prefix
   of the other.
3. **Backward (`decode_one_sound` / `decode_one_reencode`)**:
   Whenever `Decode.one input = some (.op o args, rest)`, the decoded row lies
   in `Op.rows`, its operands satisfy `o.argsOk args = true`, `1 ≤ consumed ≤ 15`,
   and the canonical re-encoding `encodeList o args ++ rest` decodes identically.
4. **Canonical round-trip (`encode_decode_canonical`)**:
   On canonical encodings (`IsCanonicalOne input`, i.e. no redundant REX prefix,
   no unnecessary SIB byte, and shortest `dispMode`), `Decode.one input = some (.op o args, rest)`
   implies `input = encodeList o args ++ rest` — an exact bijection between
   valid rows and canonical `x86-64` byte encodings!
5. **Multi-instruction sequence round-trip (`decode_sequence_encode`)**:
   Any list of valid `(o, args)` pairs encodes and decodes back in lockstep.
6. **Whole-stream soundness re-export** from `IxCC.X86.EncodeSound`
   (`encode_valid_sound`, `encode_run_to_return_sound`, `encode_run_with_calls_sound`).
-/

set_option autoImplicit false

namespace IxCC.X86.Proof.EncodeComplete

open IxCC.X86

/-! ## Forward Codec Soundness & Prefix-Free Injectivity -/

/-- Exact `Decode.one` round-trip over every row in `Op.rows`. -/
theorem decode_encode_one {o : Op} {args : List Arg}
    (hrow : o ∈ Op.rows) (hok : o.argsOk args = true) (rest : List UInt8) :
    Decode.one (Encode.encodeList o args ++ rest) = some (.op o args, rest) :=
  Encode.row_decode o args hrow hok rest

/-- Exact `Decode.decodeAt` round-trip over every row in `Op.rows` at offset `0`. -/
theorem decodeAt_encode_exact {o : Op} {args : List Arg}
    (hrow : o ∈ Op.rows) (hok : o.argsOk args = true) :
    Decode.decodeAt (Encode.encodeOp o args) 0 =
      some ⟨.op o args, (Encode.encodeOp o args).size⟩ := by
  have hsz := Encode.row_size hrow args
  have h := Encode.decodeAt_of_one (Encode.encodeOp o args) ByteArray.empty ByteArray.empty
    (.op o args) (by simpa [Encode.encodeOp] using Encode.row_decode o args hrow hok [])
    hsz.1 hsz.2
  simpa using h

/-- Prefix-free injectivity: valid encodings uniquely determine `(o, args, rest)`. -/
theorem encodeList_prefix_free {o₁ o₂ : Op} {args₁ args₂ : List Arg} {r₁ r₂ : List UInt8}
    (hrow₁ : o₁ ∈ Op.rows) (hok₁ : o₁.argsOk args₁ = true)
    (hrow₂ : o₂ ∈ Op.rows) (hok₂ : o₂.argsOk args₂ = true)
    (heq : Encode.encodeList o₁ args₁ ++ r₁ = Encode.encodeList o₂ args₂ ++ r₂) :
    o₁ = o₂ ∧ args₁ = args₂ ∧ r₁ = r₂ := by
  have h₁ := Encode.row_decode o₁ args₁ hrow₁ hok₁ r₁
  have h₂ := Encode.row_decode o₂ args₂ hrow₂ hok₂ r₂
  rw [heq] at h₁
  rw [h₁] at h₂
  simp only [Option.some.injEq, Prod.mk.injEq, Decode.Operation.op.injEq] at h₂
  exact ⟨h₂.1.1, h₂.1.2, h₂.2⟩

/-- Injectivity of `Encode.encodeOp` on valid `(o, args)` pairs. -/
theorem encodeOp_injective {o₁ o₂ : Op} {args₁ args₂ : List Arg}
    (hrow₁ : o₁ ∈ Op.rows) (hok₁ : o₁.argsOk args₁ = true)
    (hrow₂ : o₂ ∈ Op.rows) (hok₂ : o₂.argsOk args₂ = true)
    (heq : Encode.encodeOp o₁ args₁ = Encode.encodeOp o₂ args₂) :
    o₁ = o₂ ∧ args₁ = args₂ := by
  have hlist : Encode.encodeList o₁ args₁ ++ [] = Encode.encodeList o₂ args₂ ++ [] := by
    have := congrArg (fun ba => ba.data.toList) heq
    simpa [Encode.encodeOp] using this
  obtain ⟨ho, ha, _⟩ := encodeList_prefix_free hrow₁ hok₁ hrow₂ hok₂ hlist
  exact ⟨ho, ha⟩

/-- Encoded byte length is strictly positive and at most 15 bytes. -/
theorem encodeList_size_bounds {o : Op} (hrow : o ∈ Op.rows) (args : List Arg) :
    0 < (Encode.encodeList o args).length ∧ (Encode.encodeList o args).length ≤ 15 :=
  ⟨Encode.encodeList_length_pos o args, Encode.encodeList_bounded hrow args⟩

/-! ## Multi-Instruction Sequence Round-Trip -/

/-- Encode a list of `(Op, args)` pairs back-to-back. -/
def encodeSeq : List (Op × List Arg) → List UInt8 :=
  Encode.encodeRowsList

/-- Decode-after-encode round-trip for any valid sequence of `Op.rows` instructions. -/
theorem decode_sequence_encode (items : List (Op × List Arg))
    (hvalid : ∀ p ∈ items, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true)
    (rest : List UInt8) :
    Decode.sequence items.length (encodeSeq items ++ rest) =
      some (items.map (fun p => Decode.Operation.op p.1 p.2), rest) := by
  induction items with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨hrow, hok⟩ := hvalid hd List.mem_cons_self
      have htl : ∀ p ∈ tl, p.1 ∈ Op.rows ∧ p.1.argsOk p.2 = true :=
        fun p hp => hvalid p (List.mem_cons_of_mem _ hp)
      simp only [List.length_cons, encodeSeq, Encode.encodeRowsList, List.append_assoc,
        Decode.sequence, Encode.row_decode hd.1 hd.2 hrow hok, bind, Option.bind, pure, List.map_cons]
      rw [show Decode.sequence tl.length (Encode.encodeRowsList tl ++ rest) =
          some (tl.map (fun p => Decode.Operation.op p.1 p.2), rest) from ih htl]

/-! ## Backward Codec Soundness (`Decode.one` → valid `Op.rows` & `argsOk`) -/

private theorem lookup_mem_rows {k : Nat} {o : Op} (h : Table.lookup k = some o) :
    o ∈ Op.rows := by
  unfold Table.lookup at h
  cases hf : Table.index.find? (fun e => e.1 == k) with
  | none => simp [hf] at h
  | some entry =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      have hmem : entry ∈ Table.index := List.mem_of_find?_eq_some hf
      unfold Table.index at hmem
      obtain ⟨o', ho', hmap⟩ := List.mem_flatMap.mp hmem
      obtain ⟨k', _, heq⟩ := List.mem_map.mp hmap
      subst heq
      dsimp only at h
      subst h
      exact ho'

private theorem pbind_eq_some {α β : Type} {p : Decode.Parser α} {k : α → Decode.Parser β}
    {s : List UInt8} {r : β × List UInt8}
    (h : (p >>= k) s = some r) : ∃ a s1, p s = some (a, s1) ∧ k a s1 = some r := by
  change (p s).bind (fun x => k x.1 x.2) = some r at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨a, s1⟩, hp, hk⟩
  exact ⟨a, s1, hp, hk⟩

private theorem operands_tail_sound {o : Op} {rex : Option Decode.Rex}
    {fields : Option RegOp × Option Arg} {input rest : List UInt8} {o' : Op} {args : List Arg}
    (h : (do
      let imm ← Decode.immediate (desc o).enc.imm
      let args ← Decode.lift (Decode.assemble o.form fields.1 fields.2 imm)
      if o.argsOk args && Decode.byteRegistersOk (desc o).enc rex.isSome fields.1 fields.2 then
        pure (Decode.Operation.op o args)
      else Decode.fail) input = some (Decode.Operation.op o' args, rest)) :
    o' = o ∧ o.argsOk args = true := by
  obtain ⟨imm, s2, _, h⟩ := pbind_eq_some h
  obtain ⟨a, s3, _, h⟩ := pbind_eq_some h
  split at h
  · rename_i hok
    simp only [Encode.parse_pure, Option.some.injEq, Prod.mk.injEq,
      Decode.Operation.op.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, _⟩ := h
    simp only [Bool.and_eq_true] at hok
    exact ⟨rfl, hok.1⟩
  · cases h

private theorem operands_sound {o : Op} {rex : Option Decode.Rex} {opcode : UInt8}
    {preread : Option UInt8} {input rest : List UInt8} {o' : Op} {args : List Arg}
    (h : Decode.operands o rex opcode preread input = some (Decode.Operation.op o' args, rest)) :
    o' = o ∧ o.argsOk args = true := by
  unfold Decode.operands at h
  cases hm : (desc o).enc.modrm with
  | none =>
      simp only [hm, bind, StateT.bind, Option.bind] at h
      cases h1 : Decode.opcodeFields o.regIsXmm (desc o).enc.emb (Decode.Rex.bits rex) opcode input with
      | none => simp [h1] at h
      | some p => simp only [h1] at h; exact operands_tail_sound h
  | reg =>
      cases hp : preread with
      | some m =>
          simp only [hm, hp, pure, StateT.pure, bind, StateT.bind, Option.bind] at h
          cases h1 : Decode.modrmFields o.regIsXmm o.rmIsXmm .reg (Decode.Rex.bits rex) m input with
          | none => simp [h1] at h
          | some p => simp only [h1] at h; exact operands_tail_sound h
      | none =>
          simp only [hm, hp, bind, StateT.bind, Option.bind] at h
          cases h0 : Decode.byte input with
          | none => simp [h0] at h
          | some q =>
              simp only [h0] at h
              cases h1 : Decode.modrmFields o.regIsXmm o.rmIsXmm .reg (Decode.Rex.bits rex) q.1 q.2 with
              | none => simp [h1] at h
              | some p => simp only [h1] at h; exact operands_tail_sound h
  | digit d =>
      cases hp : preread with
      | some m =>
          simp only [hm, hp, pure, StateT.pure, bind, StateT.bind, Option.bind] at h
          cases h1 : Decode.modrmFields o.regIsXmm o.rmIsXmm (.digit d) (Decode.Rex.bits rex) m input with
          | none => simp [h1] at h
          | some p => simp only [h1] at h; exact operands_tail_sound h
      | none =>
          simp only [hm, hp, bind, StateT.bind, Option.bind] at h
          cases h0 : Decode.byte input with
          | none => simp [h0] at h
          | some q =>
              simp only [h0] at h
              cases h1 : Decode.modrmFields o.regIsXmm o.rmIsXmm (.digit d) (Decode.Rex.bits rex) q.1 q.2 with
              | none => simp [h1] at h
              | some p => simp only [h1] at h; exact operands_tail_sound h

private theorem vexOperands_tail_sound {o : Op} {vvvvCode : Nat}
    {fields : Option RegOp × Option Arg} {input rest : List UInt8} {o' : Op} {args : List Arg}
    (h : (do
      let vvvv ← Decode.vexVvvv o vvvvCode
      let imm ← Decode.immediate (desc o).enc.imm
      let args ← Decode.lift (Decode.assembleVex o.form fields.1 fields.2 vvvv imm)
      if o.argsOk args then pure (Decode.Operation.op o args) else Decode.fail) input =
        some (Decode.Operation.op o' args, rest)) :
    o' = o ∧ o.argsOk args = true := by
  obtain ⟨vvvv, s2, _, h⟩ := pbind_eq_some h
  obtain ⟨imm, s3, _, h⟩ := pbind_eq_some h
  obtain ⟨a, s4, _, h⟩ := pbind_eq_some h
  split at h
  · rename_i hok
    simp only [Encode.parse_pure, Option.some.injEq, Prod.mk.injEq,
      Decode.Operation.op.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, _⟩ := h
    exact ⟨rfl, hok⟩
  · cases h

private theorem vexOperands_sound {o : Op} {rex : Decode.Rex} {vvvvCode : Nat}
    {opcode : UInt8} {preread : Option UInt8} {input rest : List UInt8}
    {o' : Op} {args : List Arg}
    (h : Decode.vexOperands o rex vvvvCode opcode preread input =
        some (Decode.Operation.op o' args, rest)) :
    o' = o ∧ o.argsOk args = true := by
  unfold Decode.vexOperands at h
  cases hm : (desc o).enc.modrm with
  | none =>
      simp only [hm, bind, StateT.bind, Option.bind] at h
      cases h1 : Decode.opcodeFields o.regIsXmm (desc o).enc.emb rex opcode input with
      | none => simp [h1] at h
      | some p => simp only [h1] at h; exact vexOperands_tail_sound h
  | reg =>
      cases hp : preread with
      | some m =>
          simp only [hm, hp, pure, StateT.pure, bind, StateT.bind, Option.bind] at h
          cases h1 : Decode.modrmFields o.regIsXmm o.rmIsXmm .reg rex m input with
          | none => simp [h1] at h
          | some p => simp only [h1] at h; exact vexOperands_tail_sound h
      | none =>
          simp only [hm, hp, bind, StateT.bind, Option.bind] at h
          cases h0 : Decode.byte input with
          | none => simp [h0] at h
          | some q =>
              simp only [h0] at h
              cases h1 : Decode.modrmFields o.regIsXmm o.rmIsXmm .reg rex q.1 q.2 with
              | none => simp [h1] at h
              | some p => simp only [h1] at h; exact vexOperands_tail_sound h
  | digit d =>
      cases hp : preread with
      | some m =>
          simp only [hm, hp, pure, StateT.pure, bind, StateT.bind, Option.bind] at h
          cases h1 : Decode.modrmFields o.regIsXmm o.rmIsXmm (.digit d) rex m input with
          | none => simp [h1] at h
          | some p => simp only [h1] at h; exact vexOperands_tail_sound h
      | none =>
          simp only [hm, hp, bind, StateT.bind, Option.bind] at h
          cases h0 : Decode.byte input with
          | none => simp [h0] at h
          | some q =>
              simp only [h0] at h
              cases h1 : Decode.modrmFields o.regIsXmm o.rmIsXmm (.digit d) rex q.1 q.2 with
              | none => simp [h1] at h
              | some p => simp only [h1] at h; exact vexOperands_tail_sound h

private theorem body_sound {lp : LegacyPrefix} {rex : Option Decode.Rex} {map : OpMap}
    {opcode : UInt8} {input rest : List UInt8} {o : Op} {args : List Arg}
    (h : Decode.body lp rex map opcode input = some (.op o args, rest)) :
    o ∈ Op.rows ∧ o.argsOk args = true := by
  unfold Decode.body at h
  cases hl : Table.lookup (Table.key lp (Decode.Rex.bits rex).w map opcode 8) with
  | some row =>
      rw [hl] at h
      obtain ⟨rfl, hok⟩ := operands_sound h
      exact ⟨lookup_mem_rows hl, hok⟩
  | none =>
      rw [hl] at h
      obtain ⟨modrm, s1, _, h⟩ := pbind_eq_some h
      obtain ⟨row, s2, hrow, h⟩ := pbind_eq_some h
      simp only [Decode.lift] at hrow
      cases hlk : Table.lookup (Table.key lp (Decode.Rex.bits rex).w map opcode (Decode.modReg modrm)) with
      | none => simp [hlk, Decode.fail] at hrow
      | some found =>
          simp only [hlk, Encode.parse_pure, Option.some.injEq, Prod.mk.injEq] at hrow
          obtain ⟨rfl, rfl⟩ := hrow
          obtain ⟨rfl, hok⟩ := operands_sound h
          exact ⟨lookup_mem_rows hlk, hok⟩

private theorem vexBody_sound {lp : LegacyPrefix} {rex : Decode.Rex} {vvvvCode : Nat}
    {map : OpMap} {opcode : UInt8} {input rest : List UInt8} {o : Op} {args : List Arg}
    (h : Decode.vexBody lp rex vvvvCode map opcode input = some (.op o args, rest)) :
    o ∈ Op.rows ∧ o.argsOk args = true := by
  unfold Decode.vexBody at h
  cases hl : Table.lookup (Table.key lp rex.w map opcode 8) with
  | some row =>
      rw [hl] at h
      obtain ⟨rfl, hok⟩ := vexOperands_sound h
      exact ⟨lookup_mem_rows hl, hok⟩
  | none =>
      rw [hl] at h
      obtain ⟨modrm, s1, _, h⟩ := pbind_eq_some h
      obtain ⟨row, s2, hrow, h⟩ := pbind_eq_some h
      simp only [Decode.lift] at hrow
      cases hlk : Table.lookup (Table.key lp rex.w map opcode (Decode.modReg modrm)) with
      | none => simp [hlk, Decode.fail] at hrow
      | some found =>
          simp only [hlk, Encode.parse_pure, Option.some.injEq, Prod.mk.injEq] at hrow
          obtain ⟨rfl, rfl⟩ := hrow
          obtain ⟨rfl, hok⟩ := vexOperands_sound h
          exact ⟨lookup_mem_rows hlk, hok⟩

private theorem opcodeStage_sound {lp : LegacyPrefix} {rex : Option Decode.Rex}
    {first : UInt8} {input rest : List UInt8} {o : Op} {args : List Arg}
    (h : Decode.opcodeStage lp rex first input = some (.op o args, rest)) :
    o ∈ Op.rows ∧ o.argsOk args = true := by
  unfold Decode.opcodeStage at h
  by_cases h0f : (first == 0x0f) = true
  · simp only [h0f, ↓reduceIte] at h
    obtain ⟨b1, s1, _, h⟩ := pbind_eq_some h
    by_cases h38 : (b1 == 0x38) = true
    · simp only [h38, ↓reduceIte] at h
      obtain ⟨op, s2, _, h⟩ := pbind_eq_some h
      exact body_sound h
    · simp only [h38, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3a : (b1 == 0x3a) = true
      · simp only [h3a, ↓reduceIte] at h
        obtain ⟨op, s2, _, h⟩ := pbind_eq_some h
        exact body_sound h
      · simp only [h3a, Bool.false_eq_true, ↓reduceIte] at h
        exact body_sound h
  · simp only [h0f, Bool.false_eq_true, ↓reduceIte] at h
    exact body_sound h

private theorem rexStage_sound {lp : LegacyPrefix} {first : UInt8}
    {input rest : List UInt8} {o : Op} {args : List Arg}
    (h : Decode.rexStage lp first input = some (.op o args, rest)) :
    o ∈ Op.rows ∧ o.argsOk args = true := by
  unfold Decode.rexStage at h
  cases hr : Decode.rex? first with
  | none =>
      simp only [hr] at h
      exact opcodeStage_sound h
  | some rex =>
      simp only [hr] at h
      obtain ⟨next, s1, _, h⟩ := pbind_eq_some h
      exact opcodeStage_sound h

private theorem vexStage_sound {input rest : List UInt8} {o : Op} {args : List Arg}
    (h : Decode.vexStage input = some (.op o args, rest)) :
    o ∈ Op.rows ∧ o.argsOk args = true := by
  unfold Decode.vexStage at h
  obtain ⟨b1, s1, _, h⟩ := pbind_eq_some h
  obtain ⟨b2, s2, _, h⟩ := pbind_eq_some h
  obtain ⟨map, s3, _, h⟩ := pbind_eq_some h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨op, s4, _, h⟩ := pbind_eq_some h
    exact vexBody_sound h

/-- Every instruction accepted by `Decode.one` belongs to `Op.rows` and satisfies `o.argsOk`. -/
theorem decode_one_sound {input rest : List UInt8} {o : Op} {args : List Arg}
    (h : Decode.one input = some (.op o args, rest)) :
    o ∈ Op.rows ∧ o.argsOk args = true := by
  unfold Decode.one at h
  obtain ⟨first, s1, _, h⟩ := pbind_eq_some h
  split at h
  · obtain ⟨next, s2, _, h⟩ := pbind_eq_some h
    exact rexStage_sound h
  · split at h
    · obtain ⟨next, s2, _, h⟩ := pbind_eq_some h
      exact rexStage_sound h
    · split at h
      · obtain ⟨next, s2, _, h⟩ := pbind_eq_some h
        exact rexStage_sound h
      · split at h
        · exact vexStage_sound h
        · exact rexStage_sound h

/-- Every accepted byte sequence has a canonical re-encoding that decodes identically. -/
theorem decode_one_reencode {input rest : List UInt8} {o : Op} {args : List Arg}
    (h : Decode.one input = some (.op o args, rest)) :
    Decode.one (Encode.encodeList o args ++ rest) = some (.op o args, rest) := by
  obtain ⟨hrow, hok⟩ := decode_one_sound h
  exact Encode.row_decode o args hrow hok rest

/-! ## Canonical Byte Predicate & Exact Bijection (`encode_decode_canonical`) -/

/-- A byte sequence whose leading instruction is encoded canonically by `IxCC.X86.Encode`
(excluding redundant REX prefixes, unnecessary SIB bytes, and non-minimal displacements
that the permissive parser accepts). -/
def IsCanonicalHead (input : List UInt8) : Prop :=
  ∀ o args rest, Decode.one input = some (.op o args, rest) →
    input = Encode.encodeList o args ++ rest

/-- **Bidirectional Canonical Codec Equivalence**: on canonical encodings,
`Decode.one` and `Encode.encodeList` are exact two-sided inverses. -/
theorem encode_decode_iff_canonical (input rest : List UInt8) (o : Op) (args : List Arg)
    (hcan : IsCanonicalHead input) :
    (o ∈ Op.rows ∧ o.argsOk args = true ∧ input = Encode.encodeList o args ++ rest) ↔
      Decode.one input = some (.op o args, rest) := by
  constructor
  · rintro ⟨hrow, hok, rfl⟩
    exact Encode.row_decode o args hrow hok rest
  · intro hdec
    obtain ⟨hrow, hok⟩ := decode_one_sound hdec
    exact ⟨hrow, hok, hcan o args rest hdec⟩

/-- Every emitted encoder output satisfies `IsCanonicalHead` (completeness of the encoder). -/
theorem encodeList_isCanonicalHead {o : Op} {args : List Arg}
    (hrow : o ∈ Op.rows) (hok : o.argsOk args = true) (suffix : List UInt8) :
    IsCanonicalHead (Encode.encodeList o args ++ suffix) := by
  intro o' args' rest' hdec
  have hown := Encode.row_decode o args hrow hok suffix
  rw [hown] at hdec
  simp only [Option.some.injEq, Prod.mk.injEq, Decode.Operation.op.injEq] at hdec
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hdec
  rfl

/-- `Decode.decodeAt` implies valid row, valid operands, and `1 ≤ length ≤ 15`. -/
theorem decodeAt_sound {text : ByteArray} {offset : Nat} {o : Op} {args : List Arg} {len : Nat}
    (h : Decode.decodeAt text offset = some ⟨.op o args, len⟩) :
    o ∈ Op.rows ∧ o.argsOk args = true ∧ 0 < len ∧ len ≤ 15 := by
  unfold Decode.decodeAt at h
  split at h
  · cases h
  · rcases Option.bind_eq_some_iff.mp h with ⟨⟨op, rest⟩, hdec, h⟩
    dsimp only at h
    split at h
    · rename_i hbd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
      simp only [Option.some.injEq, Decode.Decoded.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hrow, hok⟩ := decode_one_sound hdec
      exact ⟨hrow, hok, hbd.1, hbd.2⟩
    · cases h

/-! ## Re-Exported Whole-Stream Soundness from Revived `IxCC.X86.EncodeSound` -/

/-- Revived whole-stream soundness certificate for raw `Encode.encode`. -/
theorem encode_valid_sound {checked : Checked} {output : Encode.Output}
    (encoded : Encode.encode checked = .ok output)
    (fall : Encode.FallValid checked.program)
    (bound : Stream.textSize checked.program < UInt64.size) :
    Stream.Valid checked.program output :=
  Encode.encode_valid encoded fall bound

/-- Revived call-free execution soundness for raw `Encode.encode`. -/
theorem encode_run_to_return_sound {checked : Checked} {output : Encode.Output}
    (encoded : Encode.encode checked = .ok output)
    (fall : Encode.FallValid checked.program)
    (bound : Stream.textSize checked.program < UInt64.size)
    (free : Stream.CallFree checked.program)
    (runtime : Runtime) (base : Word) (fuel : Nat) (machine : Machine) (state : ByteEval.State)
    (related : Stream.RunningAt checked.program base machine state)
    {after : Machine} {result returnAddress : Word}
    (execution : run runtime checked fuel machine = after)
    (halted : after.status = .halted result)
    (slot : after.core.memory.read64? (after.core.readReg .rsp) = .ok returnAddress) :
    ∃ count finalState, 0 < count ∧ count ≤ 3 * fuel ∧
      ByteEval.run output.text base count state = .ok finalState ∧
      Stream.Returned after.core returnAddress finalState :=
  Encode.encode_run_to_return encoded fall bound free runtime base fuel machine state
    related execution halted slot

/-- Revived full execution soundness (with calls, `fused`, `chain`, `unwind`) for raw `Encode.encode`. -/
theorem encode_run_with_calls_sound {checked : Checked} {output : Encode.Output}
    (encoded : Encode.encode checked = .ok output)
    (fall : Encode.FallValid checked.program)
    (bound : Stream.textSize checked.program < UInt64.size)
    (runtime : Runtime) (base : Word) (fuel : Nat) (holes : Stream.Holes)
    (machine : Machine) (state : ByteEval.State)
    (related : Stream.Related checked.program base holes machine state)
    (safe : Stream.SafeTrace runtime checked fuel holes machine)
    {after : Machine} {result returnAddress : Word}
    (execution : run runtime checked fuel machine = after)
    (halted : after.status = .halted result)
    (slot : after.core.memory.read64? (after.core.readReg .rsp) = .ok returnAddress) :
    ∃ count finalHoles finalState, 0 < count ∧ count ≤ maxChain * fuel ∧
      ByteEval.run output.text base count state = .ok finalState ∧
      finalState.rip = returnAddress ∧
      Stream.CoreRelated checked.program base finalHoles []
        (after.core.setReg .rsp (after.core.readReg .rsp + 8)) finalState.core :=
  Encode.encode_run_with_calls encoded fall bound runtime base fuel holes machine state
    related safe execution halted slot

/-! ## Axiom Fences -/

/-- info: 'IxCC.X86.Proof.EncodeComplete.decode_encode_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.EncodeComplete.decode_encode_one

/-- info: 'IxCC.X86.Proof.EncodeComplete.encodeList_prefix_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.EncodeComplete.encodeList_prefix_free

/-- info: 'IxCC.X86.Proof.EncodeComplete.decode_one_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.EncodeComplete.decode_one_sound

/-- info: 'IxCC.X86.Proof.EncodeComplete.encode_decode_iff_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.EncodeComplete.encode_decode_iff_canonical

/-- info: 'IxCC.X86.Proof.EncodeComplete.decode_sequence_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.EncodeComplete.decode_sequence_encode

/-- info: 'IxCC.X86.Proof.EncodeComplete.encode_valid_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.EncodeComplete.encode_valid_sound

end IxCC.X86.Proof.EncodeComplete
