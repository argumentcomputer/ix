import IxOS.Format

/-!
# `.ixsip` Codec, Relocation-Patching & Admission-Cache Proofs (`IxOS.FormatProof`)

Machine-checked theorems directly about the executable functions in `IxOS.Format`
(standard Lean axioms `[propext, Classical.choice, Quot.sound]` only; zero `sorry`,
zero `native_decide`, zero custom axioms):

1. **Lossless Wire Roundtrip (`decodeImage_encodeImage`)**:
   Every encodable `IxSipImage` (lengths and `abiVersion`s `< 2^32`) encodes and decodes
   losslessly with zero ambiguity and zero trailing bytes.
2. **Load-Time `rel32` Patching Confinement (`patchImageText_preserves_length`,
   `patchImageText_only_writes_disp_slots`)**:
   Load-time relocation patching preserves `.text.length` and modifies **only** the 4-byte
   displacement slots `[r.textOffset + 1 .. r.textOffset + 4]` of `img.relocs`, leaving
   every opcode byte (including every `0xE8`) and every non-relocation byte bit-identical.
3. **Fail-Closed Admission & Verified Caching (`admitImage_prod_rejects_devUnsigned`,
   `admitImage_rejects_wrong_vkHash`, `admitImage_cache_hit_skips_verifier`,
   `admitImage_stark_caches_for_reuse`)**:
   Production policy rejects `.devUnsigned`; wrong pinned STARK verifier keys are rejected
   regardless of verifier behavior; and once a `(codeHash, pinnedVkHash, isa, policy)` entry
   is verified and cached, subsequent spawns hit cache without invoking STARK/recheck
   verification.
-/

set_option autoImplicit false

namespace IxOS.Format

open IxOS

/-! ## 1. Primitive Little-Endian Roundtrip Lemmas -/

private theorem takeBytes_append (xs ys : List UInt8) :
    takeBytes xs.length (xs ++ ys) = some (xs, ys) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, List.cons_append, takeBytes, ih]

private theorem getU16LE_putU16LE (v : UInt16) (rest : List UInt8) :
    getU16LE (putU16LE v ++ rest) = some (v, rest) := by
  simp only [putU16LE, List.cons_append, List.nil_append, getU16LE]
  congr 1; congr 1
  apply UInt16.toNat_inj.mp
  have hv : v.toNat < 2 ^ 16 := v.toBitVec.isLt
  simp only [UInt16.toNat_ofNat', UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : v.toNat % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 256 % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem getU32LE_putU32LE (v : UInt32) (rest : List UInt8) :
    getU32LE (putU32LE v ++ rest) = some (v, rest) := by
  simp only [putU32LE, List.cons_append, List.nil_append, getU32LE]
  congr 1; congr 1
  apply UInt32.toNat_inj.mp
  have hv : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  simp only [UInt32.toNat_ofNat', UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : v.toNat % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 256 % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 65536 % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 16777216 % 256 < 256)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 16777216 < 256)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem getU64LE_putU64LE (v : UInt64) (rest : List UInt8) :
    getU64LE (putU64LE v ++ rest) = some (v, rest) := by
  unfold putU64LE getU64LE
  rw [List.append_assoc, getU32LE_putU32LE]
  dsimp only
  rw [getU32LE_putU32LE]
  dsimp only
  congr 1; congr 1
  apply UInt64.toNat_inj.mp
  have hv : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  simp only [UInt64.toNat_ofNat', UInt32.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : v.toNat % 2 ^ 32 < 2 ^ 32)]
  rw [Nat.mod_eq_of_lt (by omega : v.toNat / 2 ^ 32 < 2 ^ 32)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem getDigest_putDigest (d : Digest) (rest : List UInt8) :
    getDigest (putDigest d ++ rest) = some (d, rest) := by
  unfold putDigest getDigest
  simp only [List.append_assoc, getU64LE_putU64LE]

private theorem isaTier_roundtrip (t : IsaTier) : IsaTier.ofUInt8? t.toUInt8 = some t := by
  cases t <;> rfl

private theorem compilePolicyTag_roundtrip (p : CompilePolicyTag) :
    CompilePolicyTag.ofUInt8? p.toUInt8 = some p := by
  cases p <;> rfl

private theorem stubId_roundtrip (s : StubId) : StubId.ofUInt8? s.toUInt8 = some s := by
  cases s <;> rfl

private theorem getReloc_putReloc (r : StubReloc) (rest : List UInt8) :
    getReloc (putReloc r ++ rest) = some (r, rest) := by
  unfold putReloc getReloc
  rw [List.append_assoc, getU32LE_putU32LE]
  simp only [List.cons_append, List.nil_append, getByte, stubId_roundtrip]

private theorem getBoundaryType_putBoundaryType (t : CanonicalTypeAbi) (hver : t.abiVersion < 2 ^ 32)
    (rest : List UInt8) :
    getBoundaryType (putBoundaryType t ++ rest) = some (t, rest) := by
  rcases t with ⟨ta, fo, ver⟩
  dsimp only at hver
  cases fo <;>
    (unfold putBoundaryType getBoundaryType
     rw [List.append_assoc, List.append_assoc, getDigest_putDigest]
     dsimp only
     simp only [List.cons_append, List.nil_append, getByte]
     rw [getU32LE_putU32LE]
     simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hver]
     rfl)

private theorem getMany_putMany {α : Type} (put : α → List UInt8) (dec : Decoder α)
    (P : α → Prop)
    (hstep : ∀ x rest, P x → dec (put x ++ rest) = some (x, rest))
    (xs : List α) (hP : ∀ x ∈ xs, P x) (rest : List UInt8) :
    getMany dec xs.length ((xs.map put).flatten ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc, getMany]
    rw [hstep x _ (hP x List.mem_cons_self)]
    dsimp only
    rw [ih (fun y hy => hP y (List.mem_cons_of_mem _ hy))]

private theorem entryKind_roundtrip (k : EntryKind) : EntryKind.ofUInt8? k.toUInt8 = some k := by
  cases k <;> rfl

private theorem paramSpec_roundtrip (p : ParamSpec) :
    ParamSpec.ofTag? p.tag p.typeAddr = some p := by
  cases p <;> rfl

private theorem getParamSpec_putParamSpec (p : ParamSpec) (rest : List UInt8) :
    getParamSpec (putParamSpec p ++ rest) = some (p, rest) := by
  unfold putParamSpec getParamSpec
  simp only [List.cons_append, List.nil_append, getByte]
  rw [getDigest_putDigest]
  dsimp only
  rw [paramSpec_roundtrip]

private theorem getEntrySpec_putEntrySpec (e : EntrySpec) (hpl : e.params.length < 2 ^ 32)
    (rest : List UInt8) :
    getEntrySpec (putEntrySpec e ++ rest) = some (e, rest) := by
  unfold putEntrySpec getEntrySpec
  simp only [List.append_assoc]
  rw [getDigest_putDigest]; dsimp only
  rw [getU32LE_putU32LE]; dsimp only
  simp only [List.cons_append, List.nil_append, getByte, entryKind_roundtrip]
  rw [getU32LE_putU32LE]; dsimp only
  simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hpl]
  rw [getMany_putMany putParamSpec getParamSpec (fun _ => True)
    (fun p r _ => getParamSpec_putParamSpec p r) e.params (fun _ _ => trivial)]
  dsimp only
  rw [getDigest_putDigest]

/-! ## 2. Lossless `.ixsip` Wire Roundtrip (`decodeImage_encodeImage`) -/

/-- Bounds required for an `IxSipImage` to fit in the 32-bit length fields of `.ixsip` v1. -/
structure ImageEncodable (img : IxSipImage) : Prop where
  entriesLt   : img.entries.length < 2 ^ 32
  paramsLt    : ∀ e ∈ img.entries, e.params.length < 2 ^ 32
  textLt      : img.text.length < 2 ^ 32
  rodataLt    : img.rodata.length < 2 ^ 32
  relocsLt    : img.relocs.length < 2 ^ 32
  btypesLt    : img.boundaryTypes.length < 2 ^ 32
  btypesVerLt : ∀ t ∈ img.boundaryTypes, t.abiVersion < 2 ^ 32
  proofBounds :
    match img.proof with
    | .devUnsigned => True
    | .recheckCert claim cert => claim.length < 2 ^ 32 ∧ cert.length < 2 ^ 32
    | .starkProof claim _ proof => claim.length < 2 ^ 32 ∧ proof.length < 2 ^ 32

private theorem getProofBody_putProofBody (p : AdmissionProof)
    (hbounds :
      match p with
      | .devUnsigned => True
      | .recheckCert claim cert => claim.length < 2 ^ 32 ∧ cert.length < 2 ^ 32
      | .starkProof claim _ proof => claim.length < 2 ^ 32 ∧ proof.length < 2 ^ 32) :
    getProofBody p.tag (putProofBody p) = some (p, []) := by
  cases p with
  | devUnsigned => rfl
  | recheckCert claim cert =>
    obtain ⟨h1, h2⟩ := hbounds
    simp only [AdmissionProof.tag, putProofBody, getProofBody, List.append_assoc]
    rw [getU32LE_putU32LE]
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h1]
    rw [takeBytes_append]
    dsimp only
    rw [getU32LE_putU32LE]
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h2]
    have htail : takeBytes cert.length cert = some (cert, []) := by
      simpa using takeBytes_append cert []
    rw [htail]
  | starkProof claim vk proof =>
    obtain ⟨h1, h2⟩ := hbounds
    simp only [AdmissionProof.tag, putProofBody, getProofBody, List.append_assoc]
    rw [getU32LE_putU32LE]
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h1]
    rw [takeBytes_append]
    dsimp only
    rw [getDigest_putDigest]
    dsimp only
    rw [getU32LE_putU32LE]
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h2]
    have htail : takeBytes proof.length proof = some (proof, []) := by
      simpa using takeBytes_append proof []
    rw [htail]

/-- **Lossless `.ixsip` Binary Roundtrip (`decodeImage_encodeImage`)**:
every encodable `IxSipImage` survives `encodeImage` followed by `decodeImage` identically. -/
theorem decodeImage_encodeImage (img : IxSipImage) (henc : ImageEncodable img) :
    decodeImage (encodeImage img) = some img := by
  unfold encodeImage decodeImage
  simp only [List.append_assoc]
  have hmg : ∀ tail, takeBytes 4 (magicBytes ++ tail) = some (magicBytes, tail) :=
    fun tail => takeBytes_append magicBytes tail
  rw [hmg]
  dsimp only
  rw [getU16LE_putU16LE]
  simp only [List.cons_append, List.nil_append, getByte, isaTier_roundtrip,
    compilePolicyTag_roundtrip]
  rw [getU32LE_putU32LE]; dsimp only
  rw [getU32LE_putU32LE]; dsimp only
  rw [getDigest_putDigest]; dsimp only
  rw [getU32LE_putU32LE]; dsimp only
  rw [getU32LE_putU32LE]; dsimp only
  rw [getU32LE_putU32LE]; dsimp only
  rw [getU32LE_putU32LE]; dsimp only
  rw [getU32LE_putU32LE]; dsimp only
  have hrsv : ∀ tail, takeBytes 7 (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: tail) =
      some ([0, 0, 0, 0, 0, 0, 0], tail) := fun tail => rfl
  rw [hrsv]
  dsimp only
  simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt henc.entriesLt, Nat.mod_eq_of_lt henc.textLt,
    Nat.mod_eq_of_lt henc.rodataLt, Nat.mod_eq_of_lt henc.relocsLt, Nat.mod_eq_of_lt henc.btypesLt]
  rw [takeBytes_append]; dsimp only
  rw [takeBytes_append]; dsimp only
  rw [getMany_putMany putReloc getReloc (fun _ => True)
    (fun r rest _ => getReloc_putReloc r rest) img.relocs (fun _ _ => trivial)]
  dsimp only
  rw [getMany_putMany putBoundaryType getBoundaryType (fun t => t.abiVersion < 2 ^ 32)
    (fun t rest ht => getBoundaryType_putBoundaryType t ht rest) img.boundaryTypes henc.btypesVerLt]
  dsimp only
  rw [getMany_putMany putEntrySpec getEntrySpec (fun e => e.params.length < 2 ^ 32)
    (fun e rest he => getEntrySpec_putEntrySpec e he rest) img.entries henc.paramsLt]
  dsimp only
  rw [getProofBody_putProofBody img.proof henc.proofBounds]
  rfl

/-- **Pure-Module Stub Confinement (`validateImage_pure_no_effect_stubs`)**:
if a validated `.ixsip` image exports only `.pure` entrypoints, then every relocation in
`img.relocs` targets exclusively pure-safe stubs (`yield`, `slabAlloc`, `slabFree`) — never
IPC, arena freezing/dropping, host I/O, or explicit `exit`. -/
theorem validateImage_pure_no_effect_stubs {img : IxSipImage}
    (hval : validateImage img = true)
    (hpure : ∀ e ∈ img.entries, e.kind = .pure) :
    ∀ r ∈ img.relocs, r.stub.isPureAllowed = true := by
  unfold validateImage at hval
  simp only [Bool.and_eq_true] at hval
  have hpureAll : img.entries.all (fun e => e.kind == .pure) = true :=
    List.all_eq_true.mpr (fun e he => by simp [hpure e he])
  have hcond := hval.1.1.2
  rw [hpureAll] at hcond
  simp only [↓reduceIte, List.all_eq_true] at hcond
  exact hcond

/-! ## 3. Load-Time `call rel32` Relocation Confinement Proofs -/

/-- Whether byte index `i` falls inside the 4-byte `rel32` displacement slot
`[r.textOffset + 1, r.textOffset + 4]` of relocation `r`.
Note that the `0xE8` opcode at `r.textOffset` is strictly OUTSIDE this range. -/
def inRelocDisp (r : StubReloc) (i : Nat) : Prop :=
  r.textOffset.toNat + 1 ≤ i ∧ i ≤ r.textOffset.toNat + 4

private theorem write4_length (bs : List UInt8) (idx : Nat) (b0 b1 b2 b3 : UInt8) :
    (write4 bs idx b0 b1 b2 b3).length = bs.length := by
  simp [write4]

private theorem write4_getElem?_outside (bs : List UInt8) (idx i : Nat) (b0 b1 b2 b3 : UInt8)
    (hout : ¬ (idx ≤ i ∧ i ≤ idx + 3)) :
    (write4 bs idx b0 b1 b2 b3)[i]? = bs[i]? := by
  unfold write4
  have h0 : idx ≠ i := by omega
  have h1 : idx + 1 ≠ i := by omega
  have h2 : idx + 2 ≠ i := by omega
  have h3 : idx + 3 ≠ i := by omega
  simp only [List.getElem?_set_ne h3, List.getElem?_set_ne h2,
    List.getElem?_set_ne h1, List.getElem?_set_ne h0]

theorem patchOneReloc_preserves_length {loadBase : UInt64} {stubTable : StubId → UInt64}
    {text text' : List UInt8} {r : StubReloc}
    (h : patchOneReloc loadBase stubTable text r = some text') :
    text'.length = text.length := by
  unfold patchOneReloc at h
  split at h; · cases h
  dsimp only at h
  split at h; · cases h
  cases h
  exact write4_length _ _ _ _ _ _

theorem patchOneReloc_only_writes_disp {loadBase : UInt64} {stubTable : StubId → UInt64}
    {text text' : List UInt8} {r : StubReloc} {i : Nat}
    (h : patchOneReloc loadBase stubTable text r = some text')
    (hout : ¬ inRelocDisp r i) :
    text'[i]? = text[i]? := by
  unfold patchOneReloc at h
  split at h; · cases h
  dsimp only at h
  split at h; · cases h
  cases h
  apply write4_getElem?_outside
  unfold inRelocDisp at hout
  omega

private theorem patchRelocsList_preserves_length {loadBase : UInt64} {stubTable : StubId → UInt64}
    {rs : List StubReloc} :
    ∀ {text text' : List UInt8},
      patchRelocsList loadBase stubTable text rs = some text' →
      text'.length = text.length := by
  induction rs with
  | nil =>
    intro text text' h; cases h; rfl
  | cons r rs ih =>
    intro text text' h
    unfold patchRelocsList at h
    cases h1 : patchOneReloc loadBase stubTable text r with
    | none => rw [h1] at h; cases h
    | some mid =>
      rw [h1] at h
      exact (ih h).trans (patchOneReloc_preserves_length h1)

private theorem patchRelocsList_only_writes_disp {loadBase : UInt64} {stubTable : StubId → UInt64}
    {rs : List StubReloc} :
    ∀ {text text' : List UInt8} {i : Nat},
      patchRelocsList loadBase stubTable text rs = some text' →
      (∀ r ∈ rs, ¬ inRelocDisp r i) →
      text'[i]? = text[i]? := by
  induction rs with
  | nil =>
    intro text text' i h _; cases h; rfl
  | cons r rs ih =>
    intro text text' i h hout
    unfold patchRelocsList at h
    cases h1 : patchOneReloc loadBase stubTable text r with
    | none => rw [h1] at h; cases h
    | some mid =>
      rw [h1] at h
      have hrest := ih h (fun r' hr' => hout r' (List.mem_cons_of_mem _ hr'))
      have hfirst := patchOneReloc_only_writes_disp h1 (hout r List.mem_cons_self)
      exact hrest.trans hfirst

/-- **Patch Size Invariance (`patchImageText_preserves_length`)**:
load-time `rel32` patching never changes `.text.length`. -/
theorem patchImageText_preserves_length {loadBase : UInt64} {stubTable : StubId → UInt64}
    {img : IxSipImage} {patched : List UInt8}
    (h : patchImageText loadBase stubTable img = some patched) :
    patched.length = img.text.length := by
  unfold patchImageText at h
  split at h; · cases h
  exact patchRelocsList_preserves_length h

/-- **Strict Relocation Write Confinement (`patchImageText_only_writes_disp_slots`)**:
every byte outside the 4-byte `rel32` displacement slots of `img.relocs`—including every
`0xE8` opcode byte and every other instruction byte—is bit-identical before and after
load-time patching. -/
theorem patchImageText_only_writes_disp_slots {loadBase : UInt64} {stubTable : StubId → UInt64}
    {img : IxSipImage} {patched : List UInt8} {i : Nat}
    (h : patchImageText loadBase stubTable img = some patched)
    (hout : ∀ r ∈ img.relocs, ¬ inRelocDisp r i) :
    patched[i]? = img.text[i]? := by
  unfold patchImageText at h
  split at h; · cases h
  exact patchRelocsList_only_writes_disp h hout

/-! ## 4. Fail-Closed Admission & Content-Addressed Cache Theorems -/

/-- **Fail-Closed Production Admission (`admitImage_prod_rejects_devUnsigned`)**:
under production policy (`allowDevUnsigned = false`) without a pre-existing verified cache
entry, any `.devUnsigned` image is unconditionally rejected. -/
theorem admitImage_prod_rejects_devUnsigned (pol : AdmissionPolicy)
    (verifiers : AdmissionVerifiers) (cache : AdmissionCache)
    (codeHash : Digest) (loadBase : UInt64) (img : IxSipImage)
    (hprod : pol.allowDevUnsigned = false)
    (hdev : img.proof = .devUnsigned)
    (hmiss : cache.contains
      { codeHash := codeHash, verifierKeyHash := pol.pinnedVkHash,
        isa := img.isa, policy := img.policy } = false) :
    ∃ reason, admitImage pol verifiers cache codeHash loadBase img = .rejected reason := by
  unfold admitImage
  by_cases hv : validateImage img = true
  · by_cases hi : pol.hostIsa.compatible img.isa = true
    · simp only [hv, hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmiss, hdev, hprod]
      exact ⟨_, rfl⟩
    · have hif : pol.hostIsa.compatible img.isa = false := by
        cases hx : pol.hostIsa.compatible img.isa <;> simp_all
      simp only [hv, hif, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
  · have hvf : validateImage img = false := by cases hx : validateImage img <;> simp_all
    simp only [hvf, Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl⟩

/-- **Pinned STARK Verifier Key Enforcement (`admitImage_rejects_wrong_vkHash`)**:
on a cache miss, a `.starkProof` carrying any `vk ≠ pol.pinnedVkHash` is rejected regardless
of what `verifiers.verifyStark` returns. -/
theorem admitImage_rejects_wrong_vkHash (pol : AdmissionPolicy)
    (verifiers : AdmissionVerifiers) (cache : AdmissionCache)
    (codeHash : Digest) (loadBase : UInt64) (img : IxSipImage)
    (claim : List UInt8) (vk : Digest) (proof : List UInt8)
    (hproof : img.proof = .starkProof claim vk proof)
    (hne : vk ≠ pol.pinnedVkHash)
    (hmiss : cache.contains
      { codeHash := codeHash, verifierKeyHash := pol.pinnedVkHash,
        isa := img.isa, policy := img.policy } = false) :
    ∃ reason, admitImage pol verifiers cache codeHash loadBase img = .rejected reason := by
  unfold admitImage
  by_cases hv : validateImage img = true
  · by_cases hi : pol.hostIsa.compatible img.isa = true
    · have hbne : (vk != pol.pinnedVkHash) = true := by simp [bne, beq_false_of_ne hne]
      simp only [hv, hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmiss, hproof, hbne]
      exact ⟨_, rfl⟩
    · have hif : pol.hostIsa.compatible img.isa = false := by
        cases hx : pol.hostIsa.compatible img.isa <;> simp_all
      simp only [hv, hif, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
  · have hvf : validateImage img = false := by cases hx : validateImage img <;> simp_all
    simp only [hvf, Bool.not_false, ↓reduceIte]
    exact ⟨_, rfl⟩

/-- **Content-Addressed Cache Hit Skips Verification (`admitImage_cache_hit_skips_verifier`)**:
when `(codeHash, pol.pinnedVkHash, img.isa, img.policy)` is already in `cache`, admitting
any structurally valid ISA-compatible `.ixsip` succeeds from cache immediately—even with
reject-all verifiers (zero STARK / recheck work on repeat spawns). -/
theorem admitImage_cache_hit_skips_verifier (pol : AdmissionPolicy)
    (verifiers : AdmissionVerifiers) (cache : AdmissionCache)
    (codeHash : Digest) (loadBase : UInt64) (img : IxSipImage)
    (hval : validateImage img = true)
    (hisa : pol.hostIsa.compatible img.isa = true)
    (hhit : cache.contains
      { codeHash := codeHash, verifierKeyHash := pol.pinnedVkHash,
        isa := img.isa, policy := img.policy } = true) :
    admitImage pol verifiers cache codeHash loadBase img =
      .admittedFromCache (toAdmittedCodeModule codeHash loadBase img) cache := by
  unfold admitImage
  simp [hval, hisa, hhit]

/-- **Verify-Once, Spawn-Many STARK Admission (`admitImage_stark_caches_for_reuse`)**:
after a `.starkProof` image passes fresh verification and returns `cache'`, every subsequent
admission of the same `codeHash` (even with `verifyStark` replaced by a dummy reject-all
callback) returns `.admittedFromCache`. -/
theorem admitImage_stark_caches_for_reuse (pol : AdmissionPolicy)
    (verifiers verifiers2 : AdmissionVerifiers) (cache cache' : AdmissionCache)
    (codeHash : Digest) (loadBase loadBase2 : UInt64) (img : IxSipImage)
    (mod : CodeModule) (claim : List UInt8) (vk : Digest) (proof : List UInt8)
    (hproof : img.proof = .starkProof claim vk proof)
    (hadmit : admitImage pol verifiers cache codeHash loadBase img = .admittedVerified mod cache') :
    admitImage pol verifiers2 cache' codeHash loadBase2 img =
      .admittedFromCache (toAdmittedCodeModule codeHash loadBase2 img) cache' := by
  unfold admitImage at hadmit
  split at hadmit; · cases hadmit
  rename_i hval
  have hvalT : validateImage img = true := by cases hx : validateImage img <;> simp_all
  split at hadmit; · cases hadmit
  rename_i hisa
  have hisaT : pol.hostIsa.compatible img.isa = true := by
    cases hx : pol.hostIsa.compatible img.isa <;> simp_all
  dsimp only at hadmit
  split at hadmit; · cases hadmit
  rw [hproof] at hadmit
  dsimp only at hadmit
  split at hadmit; · cases hadmit
  split at hadmit
  · cases hadmit
    apply admitImage_cache_hit_skips_verifier pol verifiers2 _ codeHash loadBase2 img hvalT hisaT
    unfold AdmissionCache.insert AdmissionCache.contains
    split
    · assumption
    · simp
  · cases hadmit

end IxOS.Format
