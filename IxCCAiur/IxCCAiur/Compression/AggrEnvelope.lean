import IxCCAiur.Compression.VerifierEntries

/-!
# Single-stream private witness for a full aggregation step

Version 1 carries the shape and two selectors, 25 length-prefixed byte streams,
then a counted table of structural path choices. Lengths are little-endian UInt64
with the high three bytes zero. Path addresses are ordered by their 32 wire bytes.
-/

open scoped Ix.Circuit
open StarkWire AggregatePure

namespace AggrEnvelope

inductive Payload where
  | bad
  | ok (bytes rest : ByteList)

/-- The decoded length-prefixed sections. A dedicated list type rather than `List ByteList`:
shape inference gives `List` one element shape across the whole closure, so a `List ByteList`
would carry its byte strings as untyped objects. -/
inductive ByteLists where
  | nil
  | cons (head : ByteList) (tail : ByteLists)

def ByteLists.ofList : List ByteList → ByteLists
  | [] => .nil
  | head :: tail => .cons head (ofList tail)

inductive Fields where
  | bad
  | ok (values : ByteLists) (rest : ByteList)

inductive Paths where
  | bad
  | ok (values : PathTable) (rest : ByteList)

/-- Reading a 40-bit length never constructs an out-of-range field intermediate. The zero high
bytes are compared rather than matched as literal patterns, which would make shape inference
read `ByteList`'s byte as a `Nat` constructor and leave byte lists untyped. -/
@[circuit_noinline]
def readLength : ByteList → ParseNat
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 rest))))))) =>
    if b0 < 256 && b1 < 256 && b2 < 256 && b3 < 256 && b4 < 256 &&
        b5 == 0 && b6 == 0 && b7 == 0 then
      { ok := 1, val := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 + 4294967296 * b4, rest }
    else { ok := 0, val := 0, rest := .nil }
  | _ => { ok := 0, val := 0, rest := .nil }

@[circuit_noinline]
def takePayload : Nat → ByteList → Payload
  | 0, input => .ok .nil input
  | _ + 1, .nil => .bad
  | n + 1, .cons b input =>
    if b < 256 then
      match takePayload n input with
      | .ok bytes rest => .ok (.cons b bytes) rest
      | .bad => .bad
    else .bad
termination_by structural n => n

@[circuit_noinline]
def readPayload (input : ByteList) : Payload :=
  let len := readLength input
  if len.ok == 1 then takePayload len.val len.rest else .bad

@[circuit_noinline]
def readFields : Nat → ByteList → Fields
  | 0, input => .ok .nil input
  | n + 1, input =>
    match readPayload input with
    | .bad => .bad
    | .ok head next =>
      match readFields n next with
      | .bad => .bad
      | .ok fields rest => .ok (.cons head fields) rest
termination_by structural n => n

@[circuit_noinline]
def readPaths : Nat → OptAddr → ByteList → Paths
  | 0, _, input => .ok .nil input
  | n + 1, previous, input =>
    let candidate := readDigest input
    if candidate.ok != 1 then .bad
    else
      let ordered := match previous with
        | .none => true
        | .some a => aggrAddressOrder a candidate.val == 0
      if !ordered then .bad
      else
        match readPayload candidate.rest with
        | .bad | .ok .nil _ => .bad
        | .ok (.cons b bs) next =>
          match readPaths n (.some candidate.val) next with
          | .bad => .bad
          | .ok paths rest => .ok (.cons ⟨candidate.val, .cons b bs⟩ paths) rest
termination_by structural n => n

/-- A decoded witness, or none. Its own inductive rather than `Option AggrStepWitness`, for the
same reason as `ByteLists`: an `Option` would carry the witness as an untyped object. -/
inductive Decoded where
  | none
  | some (w : AggrStepWitness)

def Decoded.toOption : Decoded → Option AggrStepWitness
  | .none => .none
  | .some w => .some w

/-- Decoded sections are read by index rather than by one 25-deep pattern: the compiled matcher
of such a pattern takes its alternative as a closure, and shape inference leaves closure
arguments (here the path table and the header bytes) untyped. -/
@[circuit_noinline]
def ByteLists.length : ByteLists → Nat
  | .nil => 0
  | .cons _ tail => tail.length + 1

@[circuit_noinline]
def ByteLists.get : ByteLists → Nat → ByteList
  | .nil, _ => .nil
  | .cons head _, 0 => head
  | .cons _ tail, n + 1 => tail.get n

private def assemble (shape aux0 aux1 : Nat) (paths : PathTable) (fields : ByteLists) : Decoded :=
  if fields.length != 25 then .none
  else
    let w : AggrStepWitness :=
      { allowedBytes := fields.get 0, shape, auxKind0 := aux0, auxKind1 := aux1
        child0 := ⟨fields.get 1, fields.get 2, fields.get 3⟩
        child1 := ⟨fields.get 4, fields.get 5, fields.get 6⟩
        outputBytes := fields.get 7, child0Preimage := fields.get 8, child1Preimage := fields.get 9
        extraPreimage0 := fields.get 10, extraPreimage1 := fields.get 11
        extraPreimage2 := fields.get 12
        leftSubjTreeBytes := fields.get 13, rightSubjTreeBytes := fields.get 14
        outSubjTreeBytes := fields.get 15
        leftAsmTreeBytes := fields.get 16, rightAsmTreeBytes := fields.get 17
        outAsmTreeBytes := fields.get 18
        leftAxTreeBytes := fields.get 19, rightAxTreeBytes := fields.get 20
        outAxTreeBytes := fields.get 21
        structuralPaths := paths, rangeVkBytes := fields.get 22, rangePreambleBytes := fields.get 23
        rangeShardProofsBytes := fields.get 24 }
    .some w

@[circuit_noinline]
private def decodeBody : ByteList → Decoded
  | .cons version (.cons shape (.cons aux0 (.cons aux1 rest))) =>
    if version != 1 || shape ≥ 19 || aux0 ≥ 256 || aux1 ≥ 256 then .none
    else
      match readFields 25 rest with
      | .bad => .none
      | .ok fields pathData =>
        let count := readLength pathData
        if count.ok != 1 then .none
        else
          match readPaths count.val .none count.rest with
          | .ok paths .nil => assemble shape aux0 aux1 paths fields
          | _ => .none
  | _ => .none

/-- The private stream and each length prefix fit in 40 bits. -/
@[circuit_noinline]
def decodeChecked (input : ByteList) : Decoded :=
  if VerifierEntries.streamFits input VerifierEntries.streamLimit then decodeBody input else .none

def decode (input : ByteList) : Option AggrStepWitness :=
  (decodeChecked input).toOption

/-- The private field order of the v1 record, independent of the selected aggregation shape. -/
def fieldsOf (w : AggrStepWitness) : List ByteList :=
  [w.allowedBytes, w.child0.vkBytes, w.child0.claimsBytes, w.child0.proofBytes,
   w.child1.vkBytes, w.child1.claimsBytes, w.child1.proofBytes, w.outputBytes,
   w.child0Preimage, w.child1Preimage, w.extraPreimage0, w.extraPreimage1, w.extraPreimage2,
   w.leftSubjTreeBytes, w.rightSubjTreeBytes, w.outSubjTreeBytes,
   w.leftAsmTreeBytes, w.rightAsmTreeBytes, w.outAsmTreeBytes,
   w.leftAxTreeBytes, w.rightAxTreeBytes, w.outAxTreeBytes,
   w.rangeVkBytes, w.rangePreambleBytes, w.rangeShardProofsBytes]

theorem decode_of_sections (w : AggrStepWitness) (input paths : ByteList)
    (cap : VerifierEntries.streamFits (.cons 1 (.cons w.shape (.cons w.auxKind0 (.cons w.auxKind1 input))))
      VerifierEntries.streamLimit = true)
    (shape : w.shape < 19) (aux0 : w.auxKind0 < 256) (aux1 : w.auxKind1 < 256)
    (fields : readFields 25 input = .ok (ByteLists.ofList (fieldsOf w)) paths) (count : (readLength paths).ok = 1)
    (choices : readPaths (readLength paths).val .none (readLength paths).rest = .ok w.structuralPaths .nil) :
    decode (.cons 1 (.cons w.shape (.cons w.auxKind0 (.cons w.auxKind1 input)))) = some w := by
  simp [decode, decodeChecked, Decoded.toOption, cap, decodeBody, Nat.not_le_of_gt shape, Nat.not_le_of_gt aux0, Nat.not_le_of_gt aux1,
    fields, count, choices, fieldsOf, ByteLists.ofList, assemble, ByteLists.length, ByteLists.get]

/-! ### Field bounds established by decoding

Every decoded section is a `takePayload` result of a length read from five bytes, so it is
canonical and shorter than `2^40`, so `VerifierEntries.aggrStreamsFit` holds for every decoded
witness and `verify` need not walk the child streams again. -/

theorem readLength_val_lt (input : ByteList) (ok : (readLength input).ok = 1) :
    (readLength input).val < 2 ^ 40 := by
  unfold readLength at ok ⊢
  split at ok
  · split at ok
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      simp [h]
      omega
    · simp_all
  · simp_all

theorem takePayload_fits (n : Nat) (input bytes rest : ByteList)
    (parsed : takePayload n input = .ok bytes rest) :
    byteListLen bytes = n ∧ VerifierEntries.canonicalBytes bytes := by
  induction n generalizing input bytes rest with
  | zero =>
    simp [takePayload] at parsed
    obtain ⟨rfl, rfl⟩ := parsed
    exact ⟨rfl, trivial⟩
  | succ n ih =>
    cases input with
    | nil => simp [takePayload] at parsed
    | cons b input =>
      by_cases hb : b < 256
      · cases ht : takePayload n input with
        | bad => simp [takePayload, hb, ht] at parsed
        | ok chunk remainder =>
          simp [takePayload, hb, ht] at parsed
          obtain ⟨rfl, rfl⟩ := parsed
          obtain ⟨len, canonical⟩ := ih _ _ _ ht
          exact ⟨by simp [byteListLen, Nat.one_add, len], ⟨hb, canonical⟩⟩
      · simp [takePayload, hb] at parsed

theorem readPayload_fits (input bytes rest : ByteList) (parsed : readPayload input = .ok bytes rest) :
    VerifierEntries.streamFits bytes VerifierEntries.streamLimit = true := by
  unfold readPayload at parsed
  by_cases ok : (readLength input).ok = 1
  · simp only [ok, beq_self_eq_true, ite_true] at parsed
    obtain ⟨len, canonical⟩ := takePayload_fits _ _ _ _ parsed
    exact VerifierEntries.streamFits_of_len_lt (len ▸ readLength_val_lt input ok) canonical
  · simp [ok] at parsed

theorem readFields_fits (k : Nat) (input : ByteList) (fields : ByteLists) (rest : ByteList)
    (parsed : readFields k input = .ok fields rest) (i : Nat) :
    VerifierEntries.streamFits (fields.get i) VerifierEntries.streamLimit = true := by
  induction k generalizing input fields rest i with
  | zero =>
    simp [readFields] at parsed
    obtain ⟨rfl, rfl⟩ := parsed
    rfl
  | succ k ih =>
    unfold readFields at parsed
    split at parsed
    · simp at parsed
    · rename_i head next hp
      split at parsed
      · simp at parsed
      · rename_i tail rest' hf
        simp only [Fields.ok.injEq] at parsed
        obtain ⟨rfl, rfl⟩ := parsed
        cases i with
        | zero => exact readPayload_fits _ _ _ hp
        | succ i => exact ih _ _ _ hf i

theorem decodeChecked_fits (input : ByteList) (w : AggrStepWitness)
    (decoded : decodeChecked input = .some w) : VerifierEntries.aggrStreamsFit w = true := by
  unfold decodeChecked at decoded
  split at decoded
  · unfold decodeBody at decoded
    split at decoded
    · split at decoded
      · simp at decoded
      · split at decoded
        · simp at decoded
        · rename_i fields pathData hf
          dsimp only at decoded
          split at decoded
          · simp at decoded
          · split at decoded
            · unfold assemble at decoded
              split at decoded
              · simp at decoded
              · simp only [Decoded.some.injEq] at decoded
                subst decoded
                have g := readFields_fits _ _ _ _ hf
                simp [VerifierEntries.aggrStreamsFit, VerifierEntries.childStreamsFit,
                  VerifierEntries.streamsFit, g]
            · simp at decoded
    · simp at decoded
  · simp at decoded

@[circuit_noinline]
def verify (allowedDigest outClaimDigest : Digest32Words) (input : ByteList) : Nat :=
  match decodeChecked input with
  | .none => 0
  | .some w => verifyAggregateStep allowedDigest outClaimDigest w

theorem verify_accepts (a c : Digest32Words) (input : ByteList) :
    verify a c input = 1 ↔ ∃ w, decode input = some w ∧ VerifierEntries.aggrStreamsFit w = true ∧
      verifyAggregateStep a c w = 1 := by
  cases h : decodeChecked input with
  | none => simp [verify, decode, h, Decoded.toOption]
  | some w => simp [verify, decode, h, Decoded.toOption, decodeChecked_fits input w h]

theorem verify_eq_verifyAggregation (a c : Digest32Words) (input : ByteList) :
    verify a c input = match decodeChecked input with
      | .none => 0
      | .some w => VerifierEntries.verifyAggregation a c w := by
  cases h : decodeChecked input with
  | none => simp [verify, h]
  | some w =>
    simp [verify, h, VerifierEntries.verifyAggregation, decodeChecked_fits input w h]

/-! ### Sixteen-bytes-per-step implementations of the framing walks

`VerifierEntries.streamFits`, `takePayload` and `StarkWire.byteListLen` take one step per byte,
so once compiled each costs one row per byte of the multi-megabyte envelope. The `*16` forms below
take sixteen bytes per step and fall back to a copy of the original for a short tail; each has an
equation theorem `f = f16` for use as an `equationOverrides` entry. The fallbacks are separate
copies so that overriding `f` with `f16` does not make `f16` call itself through the override;
each copy differs from its original in the body, because constants are content-addressed and an
identical copy would be the same constant as the original.
The prefix is matched one constructor at a time: a single nested pattern with a
catch-all alternative compiles to a matcher that takes the alternative as a closure, whose
arguments shape inference leaves untyped. -/

@[circuit_noinline]
def streamFitsTail : ByteList → Nat → Bool
  | .nil, _ => true
  | .cons _ _, 0 => false
  | .cons b rest, n + 1 => streamFitsTail rest n && decide (b < 256)
termination_by structural xs => xs

theorem streamFitsTail_eq (xs : ByteList) (n : Nat) :
    streamFitsTail xs n = VerifierEntries.streamFits xs n := by
  induction xs generalizing n with
  | nil => rfl
  | cons b rest ih =>
    cases n <;> simp [streamFitsTail, VerifierEntries.streamFits, ih, Bool.and_comm]




@[circuit_noinline]
def byteListLenTail : ByteList → Nat
  | .nil => 0
  | .cons _ rest => byteListLenTail rest + 1
termination_by structural xs => xs

theorem byteListLenTail_eq (xs : ByteList) : byteListLenTail xs = byteListLen xs := by
  induction xs with
  | nil => rfl
  | cons b rest ih => simp [byteListLenTail, byteListLen, ih]; omega



@[circuit_noinline]
def takePayloadTail : Nat → ByteList → Payload
  | 0, input => .ok .nil input
  | _ + 1, .nil => .bad
  | n + 1, .cons b input =>
    if 256 ≤ b then .bad
    else
      match takePayloadTail n input with
      | .ok bytes rest => .ok (.cons b bytes) rest
      | .bad => .bad
termination_by structural n => n

theorem takePayloadTail_eq (n : Nat) (xs : ByteList) : takePayloadTail n xs = takePayload n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      by_cases hb : b < 256
      · have hb' : ¬ 256 ≤ b := by omega
        simp only [takePayloadTail, takePayload, ih, hb, hb', ite_true, ite_false]
      · have hb' : 256 ≤ b := by omega
        simp [takePayloadTail, takePayload, hb, hb']


private theorem takePayload_succ_cons (n b : Nat) (rest : ByteList) :
    takePayload (n + 1) (.cons b rest) =
      if b < 256 then
        match takePayload n rest with
        | .ok bytes r => .ok (.cons b bytes) r
        | .bad => .bad
      else .bad := by
  by_cases hb : b < 256
  · simp only [takePayload, hb, ite_true]
  · simp [takePayload, hb]

@[circuit_noinline]
def streamFits16 (xs : ByteList) (n : Nat) : Bool :=
  match xs with
  | .nil => true
  | .cons b0 r1 =>
    match r1 with
    | .nil => streamFitsTail xs n
    | .cons b1 r2 =>
      match r2 with
      | .nil => streamFitsTail xs n
      | .cons b2 r3 =>
        match r3 with
        | .nil => streamFitsTail xs n
        | .cons b3 r4 =>
          match r4 with
          | .nil => streamFitsTail xs n
          | .cons b4 r5 =>
            match r5 with
            | .nil => streamFitsTail xs n
            | .cons b5 r6 =>
              match r6 with
              | .nil => streamFitsTail xs n
              | .cons b6 r7 =>
                match r7 with
                | .nil => streamFitsTail xs n
                | .cons b7 r8 =>
                  match r8 with
                  | .nil => streamFitsTail xs n
                  | .cons b8 r9 =>
                    match r9 with
                    | .nil => streamFitsTail xs n
                    | .cons b9 r10 =>
                      match r10 with
                      | .nil => streamFitsTail xs n
                      | .cons b10 r11 =>
                        match r11 with
                        | .nil => streamFitsTail xs n
                        | .cons b11 r12 =>
                          match r12 with
                          | .nil => streamFitsTail xs n
                          | .cons b12 r13 =>
                            match r13 with
                            | .nil => streamFitsTail xs n
                            | .cons b13 r14 =>
                              match r14 with
                              | .nil => streamFitsTail xs n
                              | .cons b14 r15 =>
                                match r15 with
                                | .nil => streamFitsTail xs n
                                | .cons b15 rest =>
                                  if 16 ≤ n then
                                    (b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 + b4 / 256 + b5 / 256 + b6 / 256
                                      + b7 / 256 + b8 / 256 + b9 / 256 + b10 / 256 + b11 / 256 + b12 / 256 + b13 / 256
                                      + b14 / 256 + b15 / 256 == 0) && streamFits16 rest (n - 16)
                                  else streamFitsTail xs n
termination_by structural xs

private theorem div256_sum16_eq_zero_iff (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Nat) :
    (b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 + b4 / 256 + b5 / 256 + b6 / 256 + b7 / 256 + b8 / 256 + b9 / 256 + b10 / 256 + b11 / 256 + b12 / 256 + b13 / 256 + b14 / 256 + b15 / 256 == 0) =
      (decide (b0 < 256) && (decide (b1 < 256) && (decide (b2 < 256) && (decide (b3 < 256) && (decide (b4 < 256) && (decide (b5 < 256) && (decide (b6 < 256) && (decide (b7 < 256) && (decide (b8 < 256) && (decide (b9 < 256) && (decide (b10 < 256) && (decide (b11 < 256) && (decide (b12 < 256) && (decide (b13 < 256) && (decide (b14 < 256) && decide (b15 < 256)))))))))))))))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem streamFits_eq_16 (xs : ByteList) (n : Nat) :
    VerifierEntries.streamFits xs n = streamFits16 xs n := by
  fun_induction streamFits16 xs n with
  | case1 => rfl
  | case17 n b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 rest h ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
    rw [Nat.add_sub_cancel] at ih
    simp only [VerifierEntries.streamFits, ih, div256_sum16_eq_zero_iff, Bool.and_assoc,
      Nat.add_sub_cancel]
  | _ => rw [streamFitsTail_eq]

private theorem byteListLen_cons (b : Nat) (rest : ByteList) :
    byteListLen (.cons b rest) = byteListLen rest + 1 := by
  simp [byteListLen]; omega

@[circuit_noinline]
def byteListLen16 (xs : ByteList) : Nat :=
  match xs with
  | .nil => 0
  | .cons _ r1 =>
    match r1 with
    | .nil => byteListLenTail xs
    | .cons _ r2 =>
      match r2 with
      | .nil => byteListLenTail xs
      | .cons _ r3 =>
        match r3 with
        | .nil => byteListLenTail xs
        | .cons _ r4 =>
          match r4 with
          | .nil => byteListLenTail xs
          | .cons _ r5 =>
            match r5 with
            | .nil => byteListLenTail xs
            | .cons _ r6 =>
              match r6 with
              | .nil => byteListLenTail xs
              | .cons _ r7 =>
                match r7 with
                | .nil => byteListLenTail xs
                | .cons _ r8 =>
                  match r8 with
                  | .nil => byteListLenTail xs
                  | .cons _ r9 =>
                    match r9 with
                    | .nil => byteListLenTail xs
                    | .cons _ r10 =>
                      match r10 with
                      | .nil => byteListLenTail xs
                      | .cons _ r11 =>
                        match r11 with
                        | .nil => byteListLenTail xs
                        | .cons _ r12 =>
                          match r12 with
                          | .nil => byteListLenTail xs
                          | .cons _ r13 =>
                            match r13 with
                            | .nil => byteListLenTail xs
                            | .cons _ r14 =>
                              match r14 with
                              | .nil => byteListLenTail xs
                              | .cons _ r15 =>
                                match r15 with
                                | .nil => byteListLenTail xs
                                | .cons _ rest =>
                                  byteListLen16 rest + 16
termination_by structural xs

theorem byteListLen_eq_16 (xs : ByteList) : byteListLen xs = byteListLen16 xs := by
  fun_induction byteListLen16 xs with
  | case1 => rfl
  | case17 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 rest ih =>
    simp only [byteListLen_cons, ih]
  | _ => exact (byteListLenTail_eq _).symm

@[circuit_noinline]
def takePayload16 (n : Nat) (input : ByteList) : Payload :=
  match input with
  | .nil => takePayloadTail n input
  | .cons b0 r1 =>
    match r1 with
    | .nil => takePayloadTail n input
    | .cons b1 r2 =>
      match r2 with
      | .nil => takePayloadTail n input
      | .cons b2 r3 =>
        match r3 with
        | .nil => takePayloadTail n input
        | .cons b3 r4 =>
          match r4 with
          | .nil => takePayloadTail n input
          | .cons b4 r5 =>
            match r5 with
            | .nil => takePayloadTail n input
            | .cons b5 r6 =>
              match r6 with
              | .nil => takePayloadTail n input
              | .cons b6 r7 =>
                match r7 with
                | .nil => takePayloadTail n input
                | .cons b7 r8 =>
                  match r8 with
                  | .nil => takePayloadTail n input
                  | .cons b8 r9 =>
                    match r9 with
                    | .nil => takePayloadTail n input
                    | .cons b9 r10 =>
                      match r10 with
                      | .nil => takePayloadTail n input
                      | .cons b10 r11 =>
                        match r11 with
                        | .nil => takePayloadTail n input
                        | .cons b11 r12 =>
                          match r12 with
                          | .nil => takePayloadTail n input
                          | .cons b12 r13 =>
                            match r13 with
                            | .nil => takePayloadTail n input
                            | .cons b13 r14 =>
                              match r14 with
                              | .nil => takePayloadTail n input
                              | .cons b14 r15 =>
                                match r15 with
                                | .nil => takePayloadTail n input
                                | .cons b15 rest =>
                                  if 16 ≤ n then
                                    if b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 + b4 / 256 + b5 / 256 + b6 / 256
                                      + b7 / 256 + b8 / 256 + b9 / 256 + b10 / 256 + b11 / 256 + b12 / 256 + b13 / 256
                                      + b14 / 256 + b15 / 256 == 0 then
                                      match takePayload16 (n - 16) rest with
                                      | .ok bytes r => .ok (.cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 bytes)))))))))))))))) r
                                      | .bad => .bad
                                    else .bad
                                  else takePayloadTail n input
termination_by structural input

theorem takePayload_eq_16 (n : Nat) (xs : ByteList) : takePayload n xs = takePayload16 n xs := by
  fun_induction takePayload16 n xs
  case case17 n b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 rest h hb bytes r hrec ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
    rw [Nat.add_sub_cancel] at ih hrec
    rw [div256_sum16_eq_zero_iff] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hb
    simp only [takePayload_succ_cons, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ite_true, ih, hrec]
  case case18 n b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 rest h hb hrec ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
    rw [Nat.add_sub_cancel] at ih hrec
    rw [div256_sum16_eq_zero_iff] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hb
    simp only [takePayload_succ_cons, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ite_true, ih, hrec]
  case case19 n b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 rest h hb =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
    rw [div256_sum16_eq_zero_iff] at hb
    by_cases h0 : b0 < 256
    · by_cases h1 : b1 < 256
      · by_cases h2 : b2 < 256
        · by_cases h3 : b3 < 256
          · by_cases h4 : b4 < 256
            · by_cases h5 : b5 < 256
              · by_cases h6 : b6 < 256
                · by_cases h7 : b7 < 256
                  · by_cases h8 : b8 < 256
                    · by_cases h9 : b9 < 256
                      · by_cases h10 : b10 < 256
                        · by_cases h11 : b11 < 256
                          · by_cases h12 : b12 < 256
                            · by_cases h13 : b13 < 256
                              · by_cases h14 : b14 < 256
                                · simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] at hb
                                  have h15 : ¬ b15 < 256 := by omega
                                  simp [takePayload_succ_cons, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
                                · simp [takePayload_succ_cons, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
                              · simp [takePayload_succ_cons, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
                            · simp [takePayload_succ_cons, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
                          · simp [takePayload_succ_cons, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
                        · simp [takePayload_succ_cons, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
                      · simp [takePayload_succ_cons, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
                    · simp [takePayload_succ_cons, h0, h1, h2, h3, h4, h5, h6, h7, h8]
                  · simp [takePayload_succ_cons, h0, h1, h2, h3, h4, h5, h6, h7]
                · simp [takePayload_succ_cons, h0, h1, h2, h3, h4, h5, h6]
              · simp [takePayload_succ_cons, h0, h1, h2, h3, h4, h5]
            · simp [takePayload_succ_cons, h0, h1, h2, h3, h4]
          · simp [takePayload_succ_cons, h0, h1, h2, h3]
        · simp [takePayload_succ_cons, h0, h1, h2]
      · simp [takePayload_succ_cons, h0, h1]
    · simp [takePayload_succ_cons, h0]
  all_goals rw [takePayloadTail_eq]

/-! ### Bucketed structural-path lookup

`AggregatePure.pathTableLookup` scans the path table from its head for every candidate, so the
structural discharge check costs rows quadratic in the number of paths. `PathTrie` buckets the
table by the low sixteen bits of a candidate's first two bytes (`pathKey`), one binary level per
bit, keeping each bucket in table order. A bucket holds every entry that can match a candidate
of that key, so scanning the bucket returns the same first match as scanning the table. -/

inductive PathTrie where
  | leaf (bucket : PathTable)
  | node (l r : PathTrie)

def pathKey (c : DigestBytes) : Nat := c.d0.b0 + 256 * c.d0.b1

/-- The bucket of `key` below `depth` levels. A leaf above the bottom stands for the same bucket
at every key beneath it. -/
@[circuit_noinline]
def PathTrie.get (t : PathTrie) (depth key : Nat) : PathTable :=
  match t with
  | .leaf bucket => bucket
  | .node l r =>
    match depth with
    | 0 => .nil
    | d + 1 =>
      match Nat.beq (key % 2) 0 with
      | true => PathTrie.get l d (key / 2)
      | false => PathTrie.get r d (key / 2)

/-- Prepend `e` to the bucket of `key`. -/
@[circuit_noinline]
def PathTrie.ins (e : PathEntry) (t : PathTrie) (depth key : Nat) : PathTrie :=
  match depth with
  | 0 =>
    match t with
    | .leaf bucket => .leaf (.cons e bucket)
    | .node _ _ => .leaf (.cons e .nil)
  | d + 1 =>
    match t with
    | .leaf bucket =>
      match Nat.beq (key % 2) 0 with
      | true => .node (PathTrie.ins e (.leaf bucket) d (key / 2)) (.leaf bucket)
      | false => .node (.leaf bucket) (PathTrie.ins e (.leaf bucket) d (key / 2))
    | .node l r =>
      match Nat.beq (key % 2) 0 with
      | true => .node (PathTrie.ins e l d (key / 2)) r
      | false => .node l (PathTrie.ins e r d (key / 2))

@[circuit_noinline]
def PathTrie.ofTable : PathTable → PathTrie
  | .nil => .leaf .nil
  | .cons e rest => PathTrie.ins e (PathTrie.ofTable rest) 16 (pathKey e.candidate)

/-- `pathTableLookup` with its test negated, so that it compiles as its own function. -/
@[circuit_noinline]
def pathBucketScan (tbl : PathTable) (cand : DigestBytes) : ByteList :=
  match tbl with
  | .nil => .nil
  | .cons entry rest =>
    if digestBytesEq entry.candidate cand != 1 then pathBucketScan rest cand
    else entry.bytes
termination_by structural tbl

theorem pathBucketScan_eq (tbl : PathTable) (cand : DigestBytes) :
    pathBucketScan tbl cand = pathTableLookup tbl cand := by
  induction tbl with
  | nil => rfl
  | cons entry rest ih =>
    by_cases h : digestBytesEq entry.candidate cand = 1
    · simp [pathBucketScan, pathTableLookup, h]
    · simp [pathBucketScan, pathTableLookup, h, ih]

/-- Whether two keys reach the same bucket below `depth` levels. -/
def sameBucket : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | d + 1, k, k' => Nat.beq (k % 2) (k' % 2) && sameBucket d (k / 2) (k' / 2)

theorem sameBucket_refl (d k : Nat) : sameBucket d k k = true := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [sameBucket, ih]

private theorem mod2_cases (k : Nat) : k % 2 = 0 ∨ k % 2 = 1 := by omega

theorem PathTrie.get_ins (e : PathEntry) (t : PathTrie) (d k k' : Nat) :
    (PathTrie.ins e t d k).get d k' =
      if sameBucket d k k' then .cons e (t.get d k') else t.get d k' := by
  induction d generalizing t k k' with
  | zero => cases t <;> rfl
  | succ d ih =>
    rcases mod2_cases k with hk | hk <;> rcases mod2_cases k' with hk' | hk' <;>
      cases t <;> simp [PathTrie.ins, PathTrie.get, sameBucket, hk, hk', ih]

/-- The table entries that share `key`'s bucket, in table order. -/
def bucketOf (key : Nat) : PathTable → PathTable
  | .nil => .nil
  | .cons e rest =>
    if sameBucket 16 (pathKey e.candidate) key then .cons e (bucketOf key rest) else bucketOf key rest

theorem PathTrie.get_ofTable (tbl : PathTable) (key : Nat) :
    (PathTrie.ofTable tbl).get 16 key = bucketOf key tbl := by
  induction tbl with
  | nil => rfl
  | cons e rest ih =>
    show (PathTrie.ins e (PathTrie.ofTable rest) 16 (pathKey e.candidate)).get 16 key = _
    rw [PathTrie.get_ins, ih]
    rfl

theorem pathKey_of_digestBytesEq {a c : DigestBytes} (h : digestBytesEq a c = 1) :
    pathKey a = pathKey c := by
  unfold digestBytesEq at h
  split at h
  · rename_i hh
    have h0 : u64BytesEq a.d0 c.d0 = 1 := by simp_all
    unfold u64BytesEq at h0
    split at h0
    · rename_i hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      simp only [pathKey, hb.1.1.1.1.1.1.1, hb.1.1.1.1.1.1.2]
    · simp at h0
  · simp at h

theorem lookup_bucketOf (tbl : PathTable) (cand : DigestBytes) :
    pathTableLookup (bucketOf (pathKey cand) tbl) cand = pathTableLookup tbl cand := by
  induction tbl with
  | nil => rfl
  | cons e rest ih =>
    by_cases hs : sameBucket 16 (pathKey e.candidate) (pathKey cand) = true
    · by_cases h : digestBytesEq e.candidate cand = 1
      · simp [bucketOf, hs, pathTableLookup, h]
      · simp [bucketOf, hs, pathTableLookup, h, ih]
    · have h : digestBytesEq e.candidate cand ≠ 1 := fun h =>
        hs (pathKey_of_digestBytesEq h ▸ sameBucket_refl 16 _)
      simp [bucketOf, hs, pathTableLookup, h, ih]

theorem pathTableLookup_eq_trie (tbl : PathTable) (cand : DigestBytes) :
    pathTableLookup tbl cand =
      pathBucketScan ((PathTrie.ofTable tbl).get 16 (pathKey cand)) cand := by
  rw [pathBucketScan_eq, PathTrie.get_ofTable, lookup_bucketOf]

/-! ### Block-bounded framing walks

A walk over a whole slot nests one frame per step, and a `16`-byte step holds a few hundred
registers, so the deepest walk set the executor's register stack. These walks go through a stream
in blocks of `65536` bytes: inside a block a `16`-byte step nests at most `4096` deep, and the
blocks recurse on the rest of the stream with one small frame each. -/

inductive Skip where
  | short (count : Nat)
  | full (rest : ByteList)

inductive FitSkip where
  | bad
  | short (count : Nat)
  | full (rest : ByteList)

inductive Built where
  | bad
  | ok (bytes : ByteList)

/-- Skip `k` elements: the rest, or the length if the list is shorter. -/
@[circuit_noinline]
def skipN : Nat → ByteList → Skip
  | 0, xs => .full xs
  | _ + 1, .nil => .short 0
  | k + 1, .cons _ xs =>
    match skipN k xs with
    | .short c => .short (c + 1)
    | .full r => .full r

/-- `skipN` that rejects an element `≥ 256` among those it skips. -/
@[circuit_noinline]
def fitSkipN : Nat → ByteList → FitSkip
  | 0, xs => .full xs
  | _ + 1, .nil => .short 0
  | k + 1, .cons b xs =>
    if b < 256 then
      match fitSkipN k xs with
      | .bad => .bad
      | .short c => .short (c + 1)
      | .full r => .full r
    else .bad

/-- The first `k` elements, each `< 256`, consed onto `tail`. -/
@[circuit_noinline]
def takeOnto : Nat → ByteList → ByteList → Built
  | 0, _, tail => .ok tail
  | _ + 1, .nil, _ => .bad
  | k + 1, .cons b xs, tail =>
    if b < 256 then
      match takeOnto k xs tail with
      | .ok bs => .ok (.cons b bs)
      | .bad => .bad
    else .bad

@[circuit_noinline]
def skip16 (m : Nat) (xs : ByteList) : Skip :=
  match m with
  | 0 => .full xs
  | m' + 1 =>
    match xs with
    | .nil => skipN (16 * (m' + 1)) xs
    | .cons _ r1 =>
      match r1 with
      | .nil => skipN (16 * (m' + 1)) xs
      | .cons _ r2 =>
        match r2 with
        | .nil => skipN (16 * (m' + 1)) xs
        | .cons _ r3 =>
          match r3 with
          | .nil => skipN (16 * (m' + 1)) xs
          | .cons _ r4 =>
            match r4 with
            | .nil => skipN (16 * (m' + 1)) xs
            | .cons _ r5 =>
              match r5 with
              | .nil => skipN (16 * (m' + 1)) xs
              | .cons _ r6 =>
                match r6 with
                | .nil => skipN (16 * (m' + 1)) xs
                | .cons _ r7 =>
                  match r7 with
                  | .nil => skipN (16 * (m' + 1)) xs
                  | .cons _ r8 =>
                    match r8 with
                    | .nil => skipN (16 * (m' + 1)) xs
                    | .cons _ r9 =>
                      match r9 with
                      | .nil => skipN (16 * (m' + 1)) xs
                      | .cons _ r10 =>
                        match r10 with
                        | .nil => skipN (16 * (m' + 1)) xs
                        | .cons _ r11 =>
                          match r11 with
                          | .nil => skipN (16 * (m' + 1)) xs
                          | .cons _ r12 =>
                            match r12 with
                            | .nil => skipN (16 * (m' + 1)) xs
                            | .cons _ r13 =>
                              match r13 with
                              | .nil => skipN (16 * (m' + 1)) xs
                              | .cons _ r14 =>
                                match r14 with
                                | .nil => skipN (16 * (m' + 1)) xs
                                | .cons _ r15 =>
                                  match r15 with
                                  | .nil => skipN (16 * (m' + 1)) xs
                                  | .cons _ rest =>
                                    match skip16 m' rest with
                                    | .short c => .short (c + 16)
                                    | .full r => .full r
termination_by structural m

@[circuit_noinline]
def fitSkip16 (m : Nat) (xs : ByteList) : FitSkip :=
  match m with
  | 0 => .full xs
  | m' + 1 =>
    match xs with
    | .nil => fitSkipN (16 * (m' + 1)) xs
    | .cons b0 r1 =>
      match r1 with
      | .nil => fitSkipN (16 * (m' + 1)) xs
      | .cons b1 r2 =>
        match r2 with
        | .nil => fitSkipN (16 * (m' + 1)) xs
        | .cons b2 r3 =>
          match r3 with
          | .nil => fitSkipN (16 * (m' + 1)) xs
          | .cons b3 r4 =>
            match r4 with
            | .nil => fitSkipN (16 * (m' + 1)) xs
            | .cons b4 r5 =>
              match r5 with
              | .nil => fitSkipN (16 * (m' + 1)) xs
              | .cons b5 r6 =>
                match r6 with
                | .nil => fitSkipN (16 * (m' + 1)) xs
                | .cons b6 r7 =>
                  match r7 with
                  | .nil => fitSkipN (16 * (m' + 1)) xs
                  | .cons b7 r8 =>
                    match r8 with
                    | .nil => fitSkipN (16 * (m' + 1)) xs
                    | .cons b8 r9 =>
                      match r9 with
                      | .nil => fitSkipN (16 * (m' + 1)) xs
                      | .cons b9 r10 =>
                        match r10 with
                        | .nil => fitSkipN (16 * (m' + 1)) xs
                        | .cons b10 r11 =>
                          match r11 with
                          | .nil => fitSkipN (16 * (m' + 1)) xs
                          | .cons b11 r12 =>
                            match r12 with
                            | .nil => fitSkipN (16 * (m' + 1)) xs
                            | .cons b12 r13 =>
                              match r13 with
                              | .nil => fitSkipN (16 * (m' + 1)) xs
                              | .cons b13 r14 =>
                                match r14 with
                                | .nil => fitSkipN (16 * (m' + 1)) xs
                                | .cons b14 r15 =>
                                  match r15 with
                                  | .nil => fitSkipN (16 * (m' + 1)) xs
                                  | .cons b15 rest =>
                                    if b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 + b4 / 256 + b5 / 256 + b6 / 256
                                        + b7 / 256 + b8 / 256 + b9 / 256 + b10 / 256 + b11 / 256 + b12 / 256 + b13 / 256
                                        + b14 / 256 + b15 / 256 == 0 then
                                      match fitSkip16 m' rest with
                                      | .bad => .bad
                                      | .short c => .short (c + 16)
                                      | .full r => .full r
                                    else .bad
termination_by structural m

@[circuit_noinline]
def takeOnto16 (m : Nat) (xs tail : ByteList) : Built :=
  match m with
  | 0 => .ok tail
  | m' + 1 =>
    match xs with
    | .nil => takeOnto (16 * (m' + 1)) xs tail
    | .cons b0 r1 =>
      match r1 with
      | .nil => takeOnto (16 * (m' + 1)) xs tail
      | .cons b1 r2 =>
        match r2 with
        | .nil => takeOnto (16 * (m' + 1)) xs tail
        | .cons b2 r3 =>
          match r3 with
          | .nil => takeOnto (16 * (m' + 1)) xs tail
          | .cons b3 r4 =>
            match r4 with
            | .nil => takeOnto (16 * (m' + 1)) xs tail
            | .cons b4 r5 =>
              match r5 with
              | .nil => takeOnto (16 * (m' + 1)) xs tail
              | .cons b5 r6 =>
                match r6 with
                | .nil => takeOnto (16 * (m' + 1)) xs tail
                | .cons b6 r7 =>
                  match r7 with
                  | .nil => takeOnto (16 * (m' + 1)) xs tail
                  | .cons b7 r8 =>
                    match r8 with
                    | .nil => takeOnto (16 * (m' + 1)) xs tail
                    | .cons b8 r9 =>
                      match r9 with
                      | .nil => takeOnto (16 * (m' + 1)) xs tail
                      | .cons b9 r10 =>
                        match r10 with
                        | .nil => takeOnto (16 * (m' + 1)) xs tail
                        | .cons b10 r11 =>
                          match r11 with
                          | .nil => takeOnto (16 * (m' + 1)) xs tail
                          | .cons b11 r12 =>
                            match r12 with
                            | .nil => takeOnto (16 * (m' + 1)) xs tail
                            | .cons b12 r13 =>
                              match r13 with
                              | .nil => takeOnto (16 * (m' + 1)) xs tail
                              | .cons b13 r14 =>
                                match r14 with
                                | .nil => takeOnto (16 * (m' + 1)) xs tail
                                | .cons b14 r15 =>
                                  match r15 with
                                  | .nil => takeOnto (16 * (m' + 1)) xs tail
                                  | .cons b15 rest =>
                                    if b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 + b4 / 256 + b5 / 256 + b6 / 256
                                        + b7 / 256 + b8 / 256 + b9 / 256 + b10 / 256 + b11 / 256 + b12 / 256 + b13 / 256
                                        + b14 / 256 + b15 / 256 == 0 then
                                      match takeOnto16 m' rest tail with
                                      | .ok bs => .ok (.cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 bs))))))))))))))))
                                      | .bad => .bad
                                    else .bad
termination_by structural m

private theorem mul16_succ (m : Nat) : 16 * (m + 1) = 16 * m + 16 := by omega

theorem skip16_eq : ∀ (m : Nat) (xs : ByteList), skip16 m xs = skipN (16 * m) xs
  | 0, _ => rfl
  | m + 1, xs => by
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [skip16, skip16_eq m rest, mul16_succ, skipN]
      cases skipN (16 * m) rest <;> rfl

theorem fitSkip16_eq : ∀ (m : Nat) (xs : ByteList), fitSkip16 m xs = fitSkipN (16 * m) xs
  | 0, _ => rfl
  | m + 1, xs => by
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [fitSkip16, fitSkip16_eq m rest, mul16_succ]
      by_cases hall : b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧ b4 < 256 ∧ b5 < 256 ∧ b6 < 256 ∧ b7 < 256 ∧ b8 < 256 ∧ b9 < 256 ∧ b10 < 256 ∧ b11 < 256 ∧ b12 < 256 ∧ b13 < 256 ∧ b14 < 256 ∧ b15 < 256
      · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hall
        have hs : (b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 + b4 / 256 + b5 / 256 + b6 / 256 + b7 / 256 + b8 / 256 + b9 / 256 + b10 / 256 + b11 / 256 + b12 / 256 + b13 / 256 + b14 / 256 + b15 / 256 == 0) = true := by simp only [beq_iff_eq]; omega
        simp only [hs, ite_true, fitSkipN, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
        cases fitSkipN (16 * m) rest <;> rfl
      · have hs : (b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 + b4 / 256 + b5 / 256 + b6 / 256 + b7 / 256 + b8 / 256 + b9 / 256 + b10 / 256 + b11 / 256 + b12 / 256 + b13 / 256 + b14 / 256 + b15 / 256 == 0) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        have hr : fitSkipN (16 * m + 16) (.cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 rest)))))))))))))))) = .bad := by
          by_cases h0 : b0 < 256
          · by_cases h1 : b1 < 256
            · by_cases h2 : b2 < 256
              · by_cases h3 : b3 < 256
                · by_cases h4 : b4 < 256
                  · by_cases h5 : b5 < 256
                    · by_cases h6 : b6 < 256
                      · by_cases h7 : b7 < 256
                        · by_cases h8 : b8 < 256
                          · by_cases h9 : b9 < 256
                            · by_cases h10 : b10 < 256
                              · by_cases h11 : b11 < 256
                                · by_cases h12 : b12 < 256
                                  · by_cases h13 : b13 < 256
                                    · by_cases h14 : b14 < 256
                                      · by_cases h15 : b15 < 256
                                        · exact absurd ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ hall
                                        · simp [fitSkipN, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
                                      · simp [fitSkipN, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
                                    · simp [fitSkipN, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
                                  · simp [fitSkipN, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
                                · simp [fitSkipN, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
                              · simp [fitSkipN, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
                            · simp [fitSkipN, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
                          · simp [fitSkipN, h0, h1, h2, h3, h4, h5, h6, h7, h8]
                        · simp [fitSkipN, h0, h1, h2, h3, h4, h5, h6, h7]
                      · simp [fitSkipN, h0, h1, h2, h3, h4, h5, h6]
                    · simp [fitSkipN, h0, h1, h2, h3, h4, h5]
                  · simp [fitSkipN, h0, h1, h2, h3, h4]
                · simp [fitSkipN, h0, h1, h2, h3]
              · simp [fitSkipN, h0, h1, h2]
            · simp [fitSkipN, h0, h1]
          · simp [fitSkipN, h0]
        rw [hr]
        simp only [hs, Bool.false_eq_true, ite_false]

theorem takeOnto16_eq : ∀ (m : Nat) (xs tail : ByteList),
    takeOnto16 m xs tail = takeOnto (16 * m) xs tail
  | 0, _, _ => rfl
  | m + 1, xs, tail => by
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [takeOnto16, takeOnto16_eq m rest, mul16_succ]
      by_cases hall : b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧ b4 < 256 ∧ b5 < 256 ∧ b6 < 256 ∧ b7 < 256 ∧ b8 < 256 ∧ b9 < 256 ∧ b10 < 256 ∧ b11 < 256 ∧ b12 < 256 ∧ b13 < 256 ∧ b14 < 256 ∧ b15 < 256
      · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hall
        have hs : (b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 + b4 / 256 + b5 / 256 + b6 / 256 + b7 / 256 + b8 / 256 + b9 / 256 + b10 / 256 + b11 / 256 + b12 / 256 + b13 / 256 + b14 / 256 + b15 / 256 == 0) = true := by simp only [beq_iff_eq]; omega
        simp only [hs, ite_true, takeOnto, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
        cases takeOnto (16 * m) rest tail <;> rfl
      · have hs : (b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 + b4 / 256 + b5 / 256 + b6 / 256 + b7 / 256 + b8 / 256 + b9 / 256 + b10 / 256 + b11 / 256 + b12 / 256 + b13 / 256 + b14 / 256 + b15 / 256 == 0) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        have hr : takeOnto (16 * m + 16) (.cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15 rest)))))))))))))))) tail = .bad := by
          by_cases h0 : b0 < 256
          · by_cases h1 : b1 < 256
            · by_cases h2 : b2 < 256
              · by_cases h3 : b3 < 256
                · by_cases h4 : b4 < 256
                  · by_cases h5 : b5 < 256
                    · by_cases h6 : b6 < 256
                      · by_cases h7 : b7 < 256
                        · by_cases h8 : b8 < 256
                          · by_cases h9 : b9 < 256
                            · by_cases h10 : b10 < 256
                              · by_cases h11 : b11 < 256
                                · by_cases h12 : b12 < 256
                                  · by_cases h13 : b13 < 256
                                    · by_cases h14 : b14 < 256
                                      · by_cases h15 : b15 < 256
                                        · exact absurd ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ hall
                                        · simp [takeOnto, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
                                      · simp [takeOnto, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
                                    · simp [takeOnto, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
                                  · simp [takeOnto, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
                                · simp [takeOnto, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
                              · simp [takeOnto, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
                            · simp [takeOnto, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
                          · simp [takeOnto, h0, h1, h2, h3, h4, h5, h6, h7, h8]
                        · simp [takeOnto, h0, h1, h2, h3, h4, h5, h6, h7]
                      · simp [takeOnto, h0, h1, h2, h3, h4, h5, h6]
                    · simp [takeOnto, h0, h1, h2, h3, h4, h5]
                  · simp [takeOnto, h0, h1, h2, h3, h4]
                · simp [takeOnto, h0, h1, h2, h3]
              · simp [takeOnto, h0, h1, h2]
            · simp [takeOnto, h0, h1]
          · simp [takeOnto, h0]
        rw [hr]
        simp only [hs, Bool.false_eq_true, ite_false]

theorem skipN_short : ∀ (k : Nat) (xs : ByteList) (c : Nat), skipN k xs = .short c →
    byteListLen xs = c
  | 0, _, _, h => by simp [skipN] at h
  | _ + 1, .nil, _, h => by simp [skipN] at h; simp [byteListLen, h]
  | k + 1, .cons _ xs, c, h => by
    simp only [skipN] at h
    split at h
    · rename_i c' hc
      simp at h
      simp [byteListLen, skipN_short k xs c' hc]; omega
    · simp at h

theorem skipN_full : ∀ (k : Nat) (xs r : ByteList), skipN k xs = .full r →
    byteListLen xs = byteListLen r + k
  | 0, _, _, h => by simp [skipN] at h; simp [h]
  | _ + 1, .nil, _, h => by simp [skipN] at h
  | k + 1, .cons _ xs, r, h => by
    simp only [skipN] at h
    split at h
    · simp at h
    · rename_i r' hr
      simp at h
      subst h
      simp [byteListLen, skipN_full k xs r' hr]; omega

theorem fitSkipN_bad : ∀ (k : Nat) (xs : ByteList) (n : Nat), fitSkipN k xs = .bad →
    VerifierEntries.streamFits xs n = false
  | 0, _, _, h => by simp [fitSkipN] at h
  | _ + 1, .nil, _, h => by simp [fitSkipN] at h
  | k + 1, .cons b xs, n, h => by
    cases n with
    | zero => rfl
    | succ n =>
      simp only [fitSkipN] at h
      simp only [VerifierEntries.streamFits]
      by_cases hb : b < 256
      · simp only [hb, ite_true] at h
        split at h
        · rename_i hk
          simp [fitSkipN_bad k xs n hk]
        · simp at h
        · simp at h
      · simp [hb]

theorem fitSkipN_short : ∀ (k : Nat) (xs : ByteList) (c n : Nat), fitSkipN k xs = .short c →
    VerifierEntries.streamFits xs n = decide (c ≤ n)
  | 0, _, _, _, h => by simp [fitSkipN] at h
  | _ + 1, .nil, c, n, h => by simp [fitSkipN] at h; subst h; simp [VerifierEntries.streamFits]
  | k + 1, .cons b xs, c, n, h => by
    simp only [fitSkipN] at h
    by_cases hb : b < 256
    · simp only [hb, ite_true] at h
      split at h
      · simp at h
      · rename_i c' hc
        simp at h
        subst h
        cases n with
        | zero => simp [VerifierEntries.streamFits]
        | succ n => simp [VerifierEntries.streamFits, hb, fitSkipN_short k xs c' n hc]
      · simp at h
    · simp [hb] at h

theorem fitSkipN_full : ∀ (k : Nat) (xs r : ByteList) (n : Nat), fitSkipN k xs = .full r →
    VerifierEntries.streamFits xs n = (decide (k ≤ n) && VerifierEntries.streamFits r (n - k))
  | 0, _, _, n, h => by simp [fitSkipN] at h; subst h; simp
  | _ + 1, .nil, _, _, h => by simp [fitSkipN] at h
  | k + 1, .cons b xs, r, n, h => by
    simp only [fitSkipN] at h
    by_cases hb : b < 256
    · simp only [hb, ite_true] at h
      split at h
      · simp at h
      · simp at h
      · rename_i r' hr
        simp at h
        subst h
        cases n with
        | zero => simp [VerifierEntries.streamFits]
        | succ n =>
          simp only [VerifierEntries.streamFits, hb, decide_true, Bool.true_and,
            fitSkipN_full k xs r' n hr]
          simp only [Nat.add_sub_add_right]
          congr 1
          simp
    · simp [hb] at h

theorem takePayload_split : ∀ (k m : Nat) (xs : ByteList),
    takePayload (k + m) xs =
      match skipN k xs with
      | .short _ => .bad
      | .full r =>
        match takePayload m r with
        | .bad => .bad
        | .ok later rest =>
          match takeOnto k xs later with
          | .bad => .bad
          | .ok bytes => .ok bytes rest
  | 0, m, xs => by
    simp only [Nat.zero_add, skipN, takeOnto]
    cases takePayload m xs <;> rfl
  | k + 1, m, .nil => by
    rw [show k + 1 + m = (k + m) + 1 by omega]
    simp [takePayload, skipN]
  | k + 1, m, .cons b ys => by
    rw [show k + 1 + m = (k + m) + 1 by omega]
    simp only [takePayload, skipN, takeOnto, takePayload_split k m ys]
    cases hs : skipN k ys with
    | short c => by_cases hb : b < 256 <;> simp [hb]
    | full r =>
      cases hp : takePayload m r with
      | bad => by_cases hb : b < 256 <;> simp [hb, hp]
      | ok later rest =>
        cases ht : takeOnto k ys later with
        | bad => by_cases hb : b < 256 <;> simp [hb, hp, ht]
        | ok bytes => by_cases hb : b < 256 <;> simp [hb, hp, ht]

@[circuit_noinline]
def byteListLenBlk (fuel : Nat) (xs : ByteList) : Nat :=
  match fuel with
  | 0 => byteListLenTail xs
  | f + 1 =>
    match skip16 4096 xs with
    | .short c => c
    | .full r => byteListLenBlk f r + 65536

@[circuit_noinline]
def streamFitsBlk (fuel : Nat) (xs : ByteList) (n : Nat) : Bool :=
  match fuel with
  | 0 => streamFitsTail xs n
  | f + 1 =>
    match fitSkip16 4096 xs with
    | .bad => false
    | .short c => decide (c ≤ n)
    | .full r => decide (65536 ≤ n) && streamFitsBlk f r (n - 65536)

@[circuit_noinline]
def takePayloadBlk (fuel n : Nat) (xs : ByteList) : Payload :=
  match fuel with
  | 0 => takePayloadTail n xs
  | f + 1 =>
    if n < 65536 then takePayload16 n xs
    else
      match skip16 4096 xs with
      | .short _ => .bad
      | .full r =>
        match takePayloadBlk f (n - 65536) r with
        | .bad => .bad
        | .ok later rest =>
          match takeOnto16 4096 xs later with
          | .bad => .bad
          | .ok bytes => .ok bytes rest

theorem byteListLenBlk_eq : ∀ (fuel : Nat) (xs : ByteList), byteListLenBlk fuel xs = byteListLen xs
  | 0, _ => byteListLenTail_eq _
  | f + 1, xs => by
    simp only [byteListLenBlk, skip16_eq]
    cases h : skipN (16 * 4096) xs with
    | short c => exact (skipN_short _ _ _ h).symm
    | full r => dsimp only; rw [byteListLenBlk_eq f r, skipN_full _ _ _ h]

theorem streamFitsBlk_eq : ∀ (fuel : Nat) (xs : ByteList) (n : Nat),
    streamFitsBlk fuel xs n = VerifierEntries.streamFits xs n
  | 0, _, _ => streamFitsTail_eq _ _
  | f + 1, xs, n => by
    simp only [streamFitsBlk, fitSkip16_eq]
    cases h : fitSkipN (16 * 4096) xs with
    | bad => exact (fitSkipN_bad _ _ _ h).symm
    | short c => exact (fitSkipN_short _ _ _ _ h).symm
    | full r => dsimp only; rw [streamFitsBlk_eq f r, fitSkipN_full _ _ _ _ h]

theorem takePayloadBlk_eq : ∀ (fuel n : Nat) (xs : ByteList),
    takePayloadBlk fuel n xs = takePayload n xs
  | 0, _, _ => takePayloadTail_eq _ _
  | f + 1, n, xs => by
    simp only [takePayloadBlk]
    split
    · exact (takePayload_eq_16 n xs).symm
    · rename_i hn
      obtain ⟨m, rfl⟩ : ∃ m, n = 65536 + m := ⟨n - 65536, by omega⟩
      rw [takePayload_split 65536 m xs, Nat.add_sub_cancel_left, skip16_eq]
      cases skipN (16 * 4096) xs with
      | short _ => rfl
      | full r =>
        dsimp only
        rw [takePayloadBlk_eq f m r]
        cases takePayload m r with
        | bad => rfl
        | ok later rest => dsimp only; rw [takeOnto16_eq]

theorem byteListLen_eq_blk (xs : ByteList) : byteListLen xs = byteListLenBlk 16777216 xs :=
  (byteListLenBlk_eq _ _).symm

theorem streamFits_eq_blk (xs : ByteList) (n : Nat) :
    VerifierEntries.streamFits xs n = streamFitsBlk 16777216 xs n :=
  (streamFitsBlk_eq _ _ _).symm

theorem takePayload_eq_blk (n : Nat) (xs : ByteList) : takePayload n xs = takePayloadBlk 16777216 n xs :=
  (takePayloadBlk_eq _ _ _).symm

end AggrEnvelope
