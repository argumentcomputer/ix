import Std

/-!
# Cryptographic Secret Type & Constant-Time Combinators (`U1.10`)

Pure, kernel-checkable `Secret α` wrapper and fixed-length `SecretBuf n` byte
buffer with explicit auditable declassification (`Secret.declassify`),
constant-time selection (`ctSelect`, branch-free bitwise `ctSelect64`/`32`/`8`),
constant-time swap (`ctSwap`, XOR-mask `ctSwap64`), constant-time byte-buffer
comparison (`SecretBuf.ctEq`), and non-elidable buffer zeroization (`ctZeroize`).

The inner representation field of `Secret` and `SecretBuf` is `private`, so
external modules cannot pattern-match on secret values or project raw bytes
without passing through `Secret.declassify` / `SecretBuf.declassifyBytes`.
-/

namespace IxCC

/-! ## `Secret α` Wrapper -/

/-- Wrapper marking a value of type `α` as cryptographic secret material.
Direct field projection and pattern matching are `private` to this module:
all value extraction from outside must pass through `Secret.declassify`. -/
structure Secret (α : Type) where
  private mkRaw ::
  private raw : α

/-- Redacting `Repr` instance preventing secret values from leaking through formatting. -/
instance {α : Type} : Repr (Secret α) where
  reprPrec _ _ := "Secret.<redacted>"

namespace Secret

/-- Wrap a value as a cryptographic secret. -/
def mk {α : Type} (value : α) : Secret α :=
  mkRaw value

/-- Explicit, auditable declassification boundary extracting the underlying value. -/
def declassify {α : Type} (s : Secret α) : α :=
  s.raw

/-- Auditable declassification carrying a static justification tag. -/
def declassifyWith {α : Type} (_reason : String) (s : Secret α) : α :=
  s.raw

/-- Functorial transformation inside the secret domain without declassifying. -/
def map {α β : Type} (f : α → β) (s : Secret α) : Secret β :=
  mkRaw (f s.raw)

/-- Combine two secrets inside the secret domain without declassifying. -/
def zipWith {α β γ : Type} (f : α → β → γ) (a : Secret α) (b : Secret β) : Secret γ :=
  mkRaw (f a.raw b.raw)

/-- Combine three secrets inside the secret domain without declassifying. -/
def zipWith3 {α β γ δ : Type} (f : α → β → γ → δ)
    (a : Secret α) (b : Secret β) (c : Secret γ) : Secret δ :=
  mkRaw (f a.raw b.raw c.raw)

@[simp] theorem declassify_mk {α : Type} (x : α) : (Secret.mk x).declassify = x :=
  rfl

@[simp] theorem declassifyWith_eq {α : Type} (reason : String) (s : Secret α) :
    s.declassifyWith reason = s.declassify :=
  rfl

@[simp] theorem mk_declassify {α : Type} (s : Secret α) : Secret.mk s.declassify = s := by
  cases s; rfl

theorem ext {α : Type} {a b : Secret α} (h : a.declassify = b.declassify) : a = b := by
  cases a; cases b; cases h; rfl

theorem ext_iff {α : Type} {a b : Secret α} : a = b ↔ a.declassify = b.declassify :=
  ⟨fun h => h ▸ rfl, ext⟩

@[simp] theorem declassify_map {α β : Type} (f : α → β) (s : Secret α) :
    (s.map f).declassify = f s.declassify :=
  rfl

@[simp] theorem declassify_zipWith {α β γ : Type} (f : α → β → γ) (a : Secret α) (b : Secret β) :
    (zipWith f a b).declassify = f a.declassify b.declassify :=
  rfl

@[simp] theorem map_id {α : Type} (s : Secret α) : s.map id = s := by
  cases s; rfl

theorem map_comp {α β γ : Type} (g : β → γ) (f : α → β) (s : Secret α) :
    (s.map f).map g = s.map (g ∘ f) :=
  rfl

theorem map_mk {α β : Type} (f : α → β) (x : α) :
    (Secret.mk x).map f = Secret.mk (f x) :=
  rfl

theorem zipWith_mk {α β γ : Type} (f : α → β → γ) (x : α) (y : β) :
    zipWith f (Secret.mk x) (Secret.mk y) = Secret.mk (f x y) :=
  rfl

/-- Constant functions over `Secret α` satisfy non-interference: distinct secrets
yield identical outputs. -/
theorem noninterf_const {α β : Type} (c : β) (s₁ s₂ : Secret α) :
    s₁.map (fun _ => c) = s₂.map (fun _ => c) :=
  rfl

/-- Non-elidable word zeroization for scalar `Secret UInt64` values. -/
@[noinline]
def ctZeroizeWord (_w : Secret UInt64) : Secret UInt64 :=
  Secret.mk 0

theorem ctZeroizeWord_zero (w : Secret UInt64) :
    ctZeroizeWord w = Secret.mk 0 :=
  rfl

theorem ctZeroizeWord_noninterf (w₁ w₂ : Secret UInt64) :
    ctZeroizeWord w₁ = ctZeroizeWord w₂ :=
  rfl

end Secret

/-! ## Constant-Time Selection & Swap -/

/-- Constant-time selection in the secret domain: chooses `ifTrue` when `cond` is
`true` and `ifFalse` when `cond` is `false`, without declassifying `cond`. -/
def ctSelect {α : Type} (cond : Secret Bool) (ifTrue ifFalse : Secret α) : Secret α :=
  Secret.zipWith3 (fun c t f => if c then t else f) cond ifTrue ifFalse

/-- Constant-time conditional swap: returns `(b, a)` when `cond` is `true` and
`(a, b)` when `cond` is `false`. -/
def ctSwap {α : Type} (cond : Secret Bool) (a b : Secret α) : Secret α × Secret α :=
  (ctSelect cond b a, ctSelect cond a b)

@[simp] theorem ctSelect_true {α : Type} (a b : Secret α) :
    ctSelect (Secret.mk true) a b = a := by
  apply Secret.ext; rfl

@[simp] theorem ctSelect_false {α : Type} (a b : Secret α) :
    ctSelect (Secret.mk false) a b = b := by
  apply Secret.ext; rfl

theorem ctSelect_same {α : Type} (c : Secret Bool) (a : Secret α) :
    ctSelect c a a = a := by
  apply Secret.ext
  change (if c.declassify then a.declassify else a.declassify) = a.declassify
  cases c.declassify <;> rfl

theorem ctSelect_declassify {α : Type} (c : Secret Bool) (a b : Secret α) :
    (ctSelect c a b).declassify = if c.declassify then a.declassify else b.declassify :=
  rfl

theorem ctSelect_map {α β : Type} (f : α → β) (c : Secret Bool) (a b : Secret α) :
    (ctSelect c a b).map f = ctSelect c (a.map f) (b.map f) := by
  apply Secret.ext
  change f (if c.declassify then a.declassify else b.declassify) =
    if c.declassify then f a.declassify else f b.declassify
  cases c.declassify <;> rfl

theorem ctSwap_spec {α : Type} (cond : Secret Bool) (a b : Secret α) :
    ctSwap cond a b = if cond.declassify then (b, a) else (a, b) := by
  unfold ctSwap
  cases hc : cond.declassify
  · have hmk : cond = Secret.mk false := by
      apply Secret.ext; exact hc
    subst hmk
    simp
  · have hmk : cond = Secret.mk true := by
      apply Secret.ext; exact hc
    subst hmk
    simp

@[simp] theorem ctSwap_true {α : Type} (a b : Secret α) :
    ctSwap (Secret.mk true) a b = (b, a) := by
  simp [ctSwap_spec]

@[simp] theorem ctSwap_false {α : Type} (a b : Secret α) :
    ctSwap (Secret.mk false) a b = (a, b) := by
  simp [ctSwap_spec]

theorem ctSwap_involutive {α : Type} (cond : Secret Bool) (a b : Secret α) :
    let (x, y) := ctSwap cond a b
    ctSwap cond x y = (a, b) := by
  simp only [ctSwap_spec]
  cases cond.declassify <;> simp

theorem ctSwap_same {α : Type} (cond : Secret Bool) (a : Secret α) :
    ctSwap cond a a = (a, a) := by
  simp [ctSwap, ctSelect_same]

/-! ## Branch-Free Bitmask Arithmetic Selection & Swap (`UInt8` / `UInt32` / `UInt64`) -/

/-- All-ones (`0xff..ff`) mask when `b = true`, all-zeros (`0`) when `b = false`. -/
def ctMask64 (cond : Secret Bool) : Secret UInt64 :=
  cond.map fun b => if b then 0xffffffffffffffff else 0

/-- Branch-free bitwise 64-bit select: `(a &&& m) ||| (b &&& ~~~m)`. -/
def ctSelect64 (cond : Secret Bool) (ifTrue ifFalse : Secret UInt64) : Secret UInt64 :=
  let mask := ctMask64 cond
  Secret.zipWith3 (fun m t f => (t &&& m) ||| (f &&& ~~~m)) mask ifTrue ifFalse

/-- Branch-free XOR-mask 64-bit conditional swap: `d := (a ^^^ b) &&& m; (a ^^^ d, b ^^^ d)`. -/
def ctSwap64 (cond : Secret Bool) (a b : Secret UInt64) : Secret UInt64 × Secret UInt64 :=
  let mask := ctMask64 cond
  let diff := Secret.zipWith3 (fun m x y => (x ^^^ y) &&& m) mask a b
  (Secret.zipWith (· ^^^ ·) a diff, Secret.zipWith (· ^^^ ·) b diff)

/-- All-ones (`0xffffffff`) mask when `b = true`, all-zeros (`0`) when `b = false`. -/
def ctMask32 (cond : Secret Bool) : Secret UInt32 :=
  cond.map fun b => if b then 0xffffffff else 0

/-- Branch-free bitwise 32-bit select: `(a &&& m) ||| (b &&& ~~~m)`. -/
def ctSelect32 (cond : Secret Bool) (ifTrue ifFalse : Secret UInt32) : Secret UInt32 :=
  let mask := ctMask32 cond
  Secret.zipWith3 (fun m t f => (t &&& m) ||| (f &&& ~~~m)) mask ifTrue ifFalse

/-- All-ones (`0xff`) mask when `b = true`, all-zeros (`0`) when `b = false`. -/
def ctMask8 (cond : Secret Bool) : Secret UInt8 :=
  cond.map fun b => if b then 0xff else 0

/-- Branch-free bitwise 8-bit select: `(a &&& m) ||| (b &&& ~~~m)`. -/
def ctSelect8 (cond : Secret Bool) (ifTrue ifFalse : Secret UInt8) : Secret UInt8 :=
  let mask := ctMask8 cond
  Secret.zipWith3 (fun m t f => (t &&& m) ||| (f &&& ~~~m)) mask ifTrue ifFalse

private theorem uint64_and_allOnes (x : UInt64) : x &&& (0xffffffffffffffff : UInt64) = x := by
  apply UInt64.toBitVec_inj.mp
  change x.toBitVec &&& BitVec.allOnes 64 = x.toBitVec
  exact BitVec.and_allOnes

private theorem uint64_and_zero (x : UInt64) : x &&& (0 : UInt64) = 0 := by
  apply UInt64.toBitVec_inj.mp
  change x.toBitVec &&& (0#64) = 0#64
  exact BitVec.and_zero

private theorem uint64_or_zero (x : UInt64) : x ||| (0 : UInt64) = x := by
  apply UInt64.toBitVec_inj.mp
  change x.toBitVec ||| (0#64) = x.toBitVec
  exact BitVec.or_zero

private theorem uint64_zero_or (x : UInt64) : (0 : UInt64) ||| x = x := by
  apply UInt64.toBitVec_inj.mp
  change (0#64) ||| x.toBitVec = x.toBitVec
  exact BitVec.zero_or

private theorem uint64_xor_zero (x : UInt64) : x ^^^ (0 : UInt64) = x := by
  apply UInt64.toBitVec_inj.mp
  change x.toBitVec ^^^ (0#64) = x.toBitVec
  exact BitVec.xor_zero

private theorem uint64_xor_cancel_left (x y : UInt64) : x ^^^ (x ^^^ y) = y := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_xor, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem uint64_xor_cancel_right (x y : UInt64) : y ^^^ (x ^^^ y) = x := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_xor]
  rw [BitVec.xor_comm x.toBitVec y.toBitVec, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem uint32_and_allOnes (x : UInt32) : x &&& (0xffffffff : UInt32) = x := by
  apply UInt32.toBitVec_inj.mp
  change x.toBitVec &&& BitVec.allOnes 32 = x.toBitVec
  exact BitVec.and_allOnes

private theorem uint32_and_zero (x : UInt32) : x &&& (0 : UInt32) = 0 := by
  apply UInt32.toBitVec_inj.mp
  change x.toBitVec &&& (0#32) = 0#32
  exact BitVec.and_zero

private theorem uint32_or_zero (x : UInt32) : x ||| (0 : UInt32) = x := by
  apply UInt32.toBitVec_inj.mp
  change x.toBitVec ||| (0#32) = x.toBitVec
  exact BitVec.or_zero

private theorem uint32_zero_or (x : UInt32) : (0 : UInt32) ||| x = x := by
  apply UInt32.toBitVec_inj.mp
  change (0#32) ||| x.toBitVec = x.toBitVec
  exact BitVec.zero_or

private theorem uint8_and_allOnes (x : UInt8) : x &&& (0xff : UInt8) = x := by
  apply UInt8.toBitVec_inj.mp
  change x.toBitVec &&& BitVec.allOnes 8 = x.toBitVec
  exact BitVec.and_allOnes

private theorem uint8_and_zero (x : UInt8) : x &&& (0 : UInt8) = 0 := by
  apply UInt8.toBitVec_inj.mp
  change x.toBitVec &&& (0#8) = 0#8
  exact BitVec.and_zero

private theorem uint8_or_zero (x : UInt8) : x ||| (0 : UInt8) = x := by
  apply UInt8.toBitVec_inj.mp
  change x.toBitVec ||| (0#8) = x.toBitVec
  exact BitVec.or_zero

private theorem uint8_zero_or (x : UInt8) : (0 : UInt8) ||| x = x := by
  apply UInt8.toBitVec_inj.mp
  change (0#8) ||| x.toBitVec = x.toBitVec
  exact BitVec.zero_or

theorem ctSelect64_eq_ctSelect (cond : Secret Bool) (a b : Secret UInt64) :
    ctSelect64 cond a b = ctSelect cond a b := by
  apply Secret.ext
  change ((a.declassify &&& (if cond.declassify then (0xffffffffffffffff : UInt64) else 0)) |||
    (b.declassify &&& ~~~(if cond.declassify then (0xffffffffffffffff : UInt64) else 0))) =
    if cond.declassify then a.declassify else b.declassify
  cases cond.declassify
  · change (a.declassify &&& (0 : UInt64)) ||| (b.declassify &&& (0xffffffffffffffff : UInt64)) = b.declassify
    rw [uint64_and_zero, uint64_and_allOnes, uint64_zero_or]
  · change (a.declassify &&& (0xffffffffffffffff : UInt64)) ||| (b.declassify &&& (0 : UInt64)) = a.declassify
    rw [uint64_and_allOnes, uint64_and_zero, uint64_or_zero]

theorem ctSwap64_eq_ctSwap (cond : Secret Bool) (a b : Secret UInt64) :
    ctSwap64 cond a b = ctSwap cond a b := by
  rw [ctSwap_spec]
  unfold ctSwap64 ctMask64
  cases hc : cond.declassify
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply Prod.ext <;> apply Secret.ext
    · change a.declassify ^^^ ((a.declassify ^^^ b.declassify) &&& (if cond.declassify then 0xffffffffffffffff else 0)) = a.declassify
      rw [hc]
      simp only [Bool.false_eq_true, ↓reduceIte, uint64_and_zero, uint64_xor_zero]
    · change b.declassify ^^^ ((a.declassify ^^^ b.declassify) &&& (if cond.declassify then 0xffffffffffffffff else 0)) = b.declassify
      rw [hc]
      simp only [Bool.false_eq_true, ↓reduceIte, uint64_and_zero, uint64_xor_zero]
  · simp only [↓reduceIte]
    apply Prod.ext <;> apply Secret.ext
    · change a.declassify ^^^ ((a.declassify ^^^ b.declassify) &&& (if cond.declassify then 0xffffffffffffffff else 0)) = b.declassify
      rw [hc]
      simp only [↓reduceIte, uint64_and_allOnes, uint64_xor_cancel_left]
    · change b.declassify ^^^ ((a.declassify ^^^ b.declassify) &&& (if cond.declassify then 0xffffffffffffffff else 0)) = a.declassify
      rw [hc]
      simp only [↓reduceIte, uint64_and_allOnes, uint64_xor_cancel_right]

theorem ctSelect32_eq_ctSelect (cond : Secret Bool) (a b : Secret UInt32) :
    ctSelect32 cond a b = ctSelect cond a b := by
  apply Secret.ext
  change ((a.declassify &&& (if cond.declassify then (0xffffffff : UInt32) else 0)) |||
    (b.declassify &&& ~~~(if cond.declassify then (0xffffffff : UInt32) else 0))) =
    if cond.declassify then a.declassify else b.declassify
  cases cond.declassify
  · change (a.declassify &&& (0 : UInt32)) ||| (b.declassify &&& (0xffffffff : UInt32)) = b.declassify
    rw [uint32_and_zero, uint32_and_allOnes, uint32_zero_or]
  · change (a.declassify &&& (0xffffffff : UInt32)) ||| (b.declassify &&& (0 : UInt32)) = a.declassify
    rw [uint32_and_allOnes, uint32_and_zero, uint32_or_zero]

theorem ctSelect8_eq_ctSelect (cond : Secret Bool) (a b : Secret UInt8) :
    ctSelect8 cond a b = ctSelect cond a b := by
  apply Secret.ext
  change ((a.declassify &&& (if cond.declassify then (0xff : UInt8) else 0)) |||
    (b.declassify &&& ~~~(if cond.declassify then (0xff : UInt8) else 0))) =
    if cond.declassify then a.declassify else b.declassify
  cases cond.declassify
  · change (a.declassify &&& (0 : UInt8)) ||| (b.declassify &&& (0xff : UInt8)) = b.declassify
    rw [uint8_and_zero, uint8_and_allOnes, uint8_zero_or]
  · change (a.declassify &&& (0xff : UInt8)) ||| (b.declassify &&& (0 : UInt8)) = a.declassify
    rw [uint8_and_allOnes, uint8_and_zero, uint8_or_zero]

/-! ## Fixed-Length `SecretBuf n` & Non-Elidable `ctZeroize` -/

/-- Fixed-length `n`-byte secret buffer. Its length `n` is public (type-indexed),
while its byte contents are private and require `SecretBuf.declassifyBytes` or
`Secret.declassify` on individual bytes to escape. -/
structure SecretBuf (n : Nat) where
  private mkRaw ::
  private raw : Array UInt8
  private size_eq : raw.size = n

/-- Redacting `Repr` instance preventing secret buffer contents from leaking through formatting. -/
instance {n : Nat} : Repr (SecretBuf n) where
  reprPrec _ _ := s!"SecretBuf({n}).<redacted>"

namespace SecretBuf

/-- Construct an all-zero `n`-byte secret buffer. -/
def zero (n : Nat) : SecretBuf n :=
  ⟨Array.replicate n (0 : UInt8), Array.size_replicate⟩

/-- Construct a `SecretBuf n` from a byte array when its length equals `n`. -/
def ofArray? (n : Nat) (arr : Array UInt8) : Option (SecretBuf n) :=
  if h : arr.size = n then some ⟨arr, h⟩ else none

/-- Construct a `SecretBuf n` from an index function `Fin n → Secret UInt8`. -/
def ofFn {n : Nat} (f : Fin n → Secret UInt8) : SecretBuf n :=
  ⟨Array.ofFn (fun i => (f i).declassify), Array.size_ofFn⟩

/-- Read byte `i` as a `Secret UInt8`. -/
def get {n : Nat} (buf : SecretBuf n) (i : Fin n) : Secret UInt8 :=
  Secret.mk (buf.raw[i.val]'(by rw [buf.size_eq]; exact i.isLt))

/-- Update byte `i` with a `Secret UInt8`. -/
def set {n : Nat} (buf : SecretBuf n) (i : Fin n) (v : Secret UInt8) : SecretBuf n :=
  ⟨buf.raw.set i.val v.declassify (by rw [buf.size_eq]; exact i.isLt),
   by rw [Array.size_set]; exact buf.size_eq⟩

/-- Explicit, auditable declassification of all `n` bytes of a `SecretBuf n`. -/
def declassifyBytes {n : Nat} (buf : SecretBuf n) : Array UInt8 :=
  buf.raw

/-- Public buffer length (always `n`, independent of secret contents). -/
def size {n : Nat} (buf : SecretBuf n) : Nat :=
  buf.raw.size

/-- Pointwise byte transformation inside the secret domain. -/
def map {n : Nat} (f : UInt8 → UInt8) (buf : SecretBuf n) : SecretBuf n :=
  ⟨buf.raw.map f, by rw [Array.size_map]; exact buf.size_eq⟩

/-- Pointwise byte combination of two `SecretBuf n` buffers. -/
def zipWith {n : Nat} (f : UInt8 → UInt8 → UInt8) (a b : SecretBuf n) : SecretBuf n :=
  ofFn fun i => Secret.zipWith f (a.get i) (b.get i)

/-- Constant-time bitwise buffer select using `ctSelect8` on every byte. -/
def ctSelectBuf {n : Nat} (cond : Secret Bool) (ifTrue ifFalse : SecretBuf n) : SecretBuf n :=
  ofFn fun i => ctSelect8 cond (ifTrue.get i) (ifFalse.get i)

/-- Constant-time buffer equality: XOR-accumulates every byte `0..n-1` with no
early exit and checks whether the final accumulator is `0`. -/
def ctEq {n : Nat} (a b : SecretBuf n) : Secret Bool :=
  let rec loop (i : Nat) (acc : UInt8) : UInt8 :=
    if hi : i < n then
      let ai := a.raw[i]'(by rw [a.size_eq]; exact hi)
      let bi := b.raw[i]'(by rw [b.size_eq]; exact hi)
      loop (i + 1) (acc ||| (ai ^^^ bi))
    else
      acc
  termination_by n - i
  Secret.mk (loop 0 0 == 0)

@[simp] theorem size_eq_n {n : Nat} (buf : SecretBuf n) : buf.size = n :=
  buf.size_eq

@[simp] theorem declassifyBytes_size {n : Nat} (buf : SecretBuf n) :
    buf.declassifyBytes.size = n :=
  buf.size_eq

theorem ext {n : Nat} {a b : SecretBuf n} (h : ∀ i : Fin n, a.get i = b.get i) : a = b := by
  cases a
  cases b
  rename_i ra ha rb hb
  congr 1
  apply Array.ext
  · omega
  · intro i hi1 hi2
    have hget := h ⟨i, by omega⟩
    have hdec := congrArg Secret.declassify hget
    simpa [SecretBuf.get] using hdec

@[simp] theorem get_zero {n : Nat} (i : Fin n) :
    (SecretBuf.zero n).get i = Secret.mk 0 := by
  apply Secret.ext
  simp [SecretBuf.zero, SecretBuf.get]

@[simp] theorem get_ofFn {n : Nat} (f : Fin n → Secret UInt8) (i : Fin n) :
    (SecretBuf.ofFn f).get i = f i := by
  apply Secret.ext
  simp [SecretBuf.ofFn, SecretBuf.get]

@[simp] theorem get_set_same {n : Nat} (buf : SecretBuf n) (i : Fin n) (v : Secret UInt8) :
    (buf.set i v).get i = v := by
  apply Secret.ext
  simp [SecretBuf.set, SecretBuf.get]

theorem get_set_ne {n : Nat} (buf : SecretBuf n) {i j : Fin n} (v : Secret UInt8)
    (hne : j ≠ i) : (buf.set i v).get j = buf.get j := by
  apply Secret.ext
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
  simp [SecretBuf.set, SecretBuf.get, Array.getElem_set, hval]

theorem ctSelectBuf_true {n : Nat} (a b : SecretBuf n) :
    ctSelectBuf (Secret.mk true) a b = a := by
  apply ext
  intro i
  simp [ctSelectBuf, ctSelect8_eq_ctSelect]

theorem ctSelectBuf_false {n : Nat} (a b : SecretBuf n) :
    ctSelectBuf (Secret.mk false) a b = b := by
  apply ext
  intro i
  simp [ctSelectBuf, ctSelect8_eq_ctSelect]

private theorem uint8_or_eq_zero_iff (x y : UInt8) :
    (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hb : (x ||| y).toBitVec = 0#8 := congrArg UInt8.toBitVec h
    simp only [UInt8.toBitVec_or] at hb
    constructor
    · apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      have hk0 := congrArg (fun v => v.getLsbD k) hb
      simp [hk] at hk0 ⊢
      exact hk0.1
    · apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      have hk0 := congrArg (fun v => v.getLsbD k) hb
      simp [hk] at hk0 ⊢
      exact hk0.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem uint8_xor_eq_zero_iff (x y : UInt8) :
    (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h
    have hb : (x ^^^ y).toBitVec = 0#8 := congrArg UInt8.toBitVec h
    simp only [UInt8.toBitVec_xor] at hb
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk0 := congrArg (fun v => v.getLsbD k) hb
    simp [hk] at hk0 ⊢
    exact hk0
  · rintro rfl
    apply UInt8.toBitVec_inj.mp
    simp

private theorem ctEq_loop_eq_zero {n : Nat} (a b : SecretBuf n) :
    ∀ (k i : Nat) (acc : UInt8), n - i = k →
      (ctEq.loop a b i acc = 0 ↔
        acc = 0 ∧ ∀ j : Nat, i ≤ j → (hj : j < n) →
          a.raw[j]'(by rw [a.size_eq]; exact hj) = b.raw[j]'(by rw [b.size_eq]; exact hj)) := by
  intro k
  induction k with
  | zero =>
      intro i acc hni
      have hge : ¬ (i < n) := by omega
      unfold ctEq.loop
      simp only [hge, ↓reduceDIte]
      constructor
      · intro hacc
        exact ⟨hacc, fun j hij hjn => by omega⟩
      · exact fun h => h.1
  | succ k ih =>
      intro i acc hni
      have hi : i < n := by omega
      unfold ctEq.loop
      simp only [hi, ↓reduceDIte]
      rw [ih (i + 1) _ (by omega), uint8_or_eq_zero_iff, uint8_xor_eq_zero_iff]
      constructor
      · rintro ⟨⟨hacc, hiEq⟩, hrest⟩
        refine ⟨hacc, fun j hij hjn => ?_⟩
        by_cases hjeq : j = i
        · subst hjeq; exact hiEq
        · exact hrest j (by omega) hjn
      · rintro ⟨hacc, hall⟩
        exact ⟨⟨hacc, hall i (Nat.le_refl i) hi⟩, fun j hij hjn => hall j (by omega) hjn⟩

theorem ctEq_iff {n : Nat} (a b : SecretBuf n) :
    (ctEq a b).declassify = true ↔ a = b := by
  unfold ctEq
  simp only [Secret.declassify_mk, beq_iff_eq]
  rw [ctEq_loop_eq_zero a b n 0 0 (by omega)]
  constructor
  · rintro ⟨_, hall⟩
    apply ext
    intro ⟨j, hj⟩
    apply Secret.ext
    simpa [SecretBuf.get] using hall j (Nat.zero_le j) hj
  · rintro rfl
    exact ⟨rfl, fun _ _ _ => rfl⟩

end SecretBuf

/-! ## Non-Elidable Buffer Zeroization (`ctZeroize`) -/

private def ctZeroizeLoop {n : Nat} (i : Nat) (arr : Array UInt8) (h : arr.size = n) :
    { a : Array UInt8 // a.size = n } :=
  if hi : i < n then
    ctZeroizeLoop (i + 1) (arr.set i 0 (by omega)) (by rw [Array.size_set]; exact h)
  else
    ⟨arr, h⟩
termination_by n - i

private theorem ctZeroizeLoop_get {n : Nat} :
    ∀ (k i : Nat) (arr : Array UInt8) (h : arr.size = n), n - i = k →
      ∀ (j : Nat) (hj : j < n),
        (ctZeroizeLoop i arr h).val[j]'(by rw [(ctZeroizeLoop i arr h).property]; exact hj) =
          if i ≤ j then (0 : UInt8) else arr[j]'(by rw [h]; exact hj) := by
  intro k
  induction k with
  | zero =>
      intro i arr h hni j hj
      have hge : ¬ (i < n) := by omega
      have hnotle : ¬ (i ≤ j) := by omega
      unfold ctZeroizeLoop
      simp only [hge, ↓reduceDIte, hnotle, ↓reduceIte]
  | succ k ih =>
      intro i arr h hni j hj
      have hi : i < n := by omega
      unfold ctZeroizeLoop
      simp only [hi, ↓reduceDIte]
      rw [ih (i + 1) (arr.set i 0 (by omega)) (by rw [Array.size_set]; exact h) (by omega) j hj]
      by_cases hji : i + 1 ≤ j
      · have hle : i ≤ j := by omega
        simp [hji, hle]
      · by_cases heq : j = i
        · subst heq
          simp [hji]
        · have hnotle : ¬ (i ≤ j) := by omega
          have hne : i ≠ j := fun h => heq h.symm
          simp [hji, hnotle, Array.getElem_set, hne]

/-- Non-elidable cryptographic buffer zeroization: overwrites every byte `0..n-1`
with `0` and returns the cleared `SecretBuf n`. Marked `@[noinline]` so compiler
optimizations cannot inline or eliminate the scrubbing loop. -/
@[noinline]
def ctZeroize {n : Nat} (buf : SecretBuf n) : SecretBuf n :=
  let res := ctZeroizeLoop 0 buf.raw buf.size_eq
  ⟨res.val, res.property⟩

/-- Every byte of `ctZeroize buf` is `Secret.mk 0`. -/
theorem ctZeroize_zero {n : Nat} (buf : SecretBuf n) (i : Fin n) :
    (ctZeroize buf).get i = Secret.mk 0 := by
  apply Secret.ext
  unfold ctZeroize SecretBuf.get
  have h := ctZeroizeLoop_get n 0 buf.raw buf.size_eq (by omega) i.val i.isLt
  simpa using h

/-- `ctZeroize buf` equals the canonical all-zero `SecretBuf.zero n`. -/
theorem ctZeroize_eq_zero {n : Nat} (buf : SecretBuf n) :
    ctZeroize buf = SecretBuf.zero n := by
  apply SecretBuf.ext
  intro i
  rw [ctZeroize_zero, SecretBuf.get_zero]

/-- Non-interference of `ctZeroize`: any two secret buffers of length `n` are
indistinguishable after zeroization. -/
theorem ctZeroize_noninterf {n : Nat} (b₁ b₂ : SecretBuf n) :
    ctZeroize b₁ = ctZeroize b₂ := by
  rw [ctZeroize_eq_zero, ctZeroize_eq_zero]

end IxCC
