import Ix.Cert.RoleClosure
import Ix.IxVM.Refinement.Claim
import Ix.Address.Admission
import IxCK.Ixon.Verify.Canonical
import IxCK.Ixon.Verify.ConstantTables
import IxCK.Kernel.Ixon.RoleTableInj
import IxVM_A_Refinement.Claim.HexDecode
import Mathlib.Data.List.Forall2

/-! # Base evaluators and default table admission for `RoleData`

Provides:
* strict `Nat`-word 64-byte `B2M16` (`BLAKE2b-512` 16 KiB leaf) hashing (`checkHashChunks`,
  `admissionHash_of_checkHashChunks`, `row_hashed_of_checkHashChunks`);
* proof-free structural `wireWF` checker (`validConstantFast`) and fuel-indexed pure Ixon
  serializer (`encConstantFuel`), avoiding kernel unfolding of `WellFounded.fix` or dependent
  proof-carrying summaries (`Ixon.WireCheck.ExprSummary`). -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace IxVM.Refinement.RoleVal

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

def mkAddr (bs : List UInt8) : _root_.Address := ⟨⟨bs.toArray⟩⟩


/-! ## Strict `Nat`-word 64-byte `B2M16` (`BLAKE2b-512`) hashing for single-chunk (`≤ 16,384` B) inputs -/

private inductive D8 where
  | mk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → D8
  deriving DecidableEq

private inductive S16 where
  | mk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
         Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → S16
  deriving DecidableEq

private def letN {α : Type} (x : Nat) (k : Nat → α) : α :=
  Nat.casesOn (motive := fun _ => α) x (k 0) (fun n => k (Nat.succ n))

private theorem letN_eq {α : Type} (x : Nat) (k : Nat → α) : letN x k = k x := by
  cases x <;> rfl

private def bindD8 {α : Type} (d : D8) (k : D8 → α) : α :=
  D8.casesOn (motive := fun _ => α) d fun w0 w1 w2 w3 w4 w5 w6 w7 =>
    k (.mk w0 w1 w2 w3 w4 w5 w6 w7)

private theorem bindD8_eq {α : Type} (d : D8) (k : D8 → α) : bindD8 d k = k d := by
  cases d; rfl

private def bindS16 {α : Type} (s : S16) (k : S16 → α) : α :=
  S16.casesOn (motive := fun _ => α) s fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
    k (.mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15)

private theorem bindS16_eq {α : Type} (s : S16) (k : S16 → α) : bindS16 s k = k s := by
  cases s; rfl

private def D8.ofDigest (d : Cryptix.CertiBlake2b.Digest64) : D8 :=
  .mk d.w0.toNat d.w1.toNat d.w2.toNat d.w3.toNat
      d.w4.toNat d.w5.toNat d.w6.toNat d.w7.toNat

private def S16.ofState (s : Cryptix.CertiBlake2b.State) : S16 :=
  .mk s.v0.toNat s.v1.toNat s.v2.toNat s.v3.toNat
      s.v4.toNat s.v5.toNat s.v6.toNat s.v7.toNat
      s.v8.toNat s.v9.toNat s.v10.toNat s.v11.toNat
      s.v12.toNat s.v13.toNat s.v14.toNat s.v15.toNat

private def S16.ofBlock (m : Cryptix.CertiBlake2b.Block) : S16 :=
  .mk m.m0.toNat m.m1.toNat m.m2.toNat m.m3.toNat
      m.m4.toNat m.m5.toNat m.m6.toNat m.m7.toNat
      m.m8.toNat m.m9.toNat m.m10.toNat m.m11.toNat
      m.m12.toNat m.m13.toNat m.m14.toNat m.m15.toNat

private abbrev mod64 : Nat := 18446744073709551616

private def add2Mod64 (a b : Nat) : Nat := (a + b) % mod64
private def add3Mod64 (a b c : Nat) : Nat := (a + b + c) % mod64
private def rotr64N (w r : Nat) : Nat := (w >>> r) ||| ((w <<< (64 - r)) % mod64)

private theorem add2Mod64_toNat (a b : UInt64) :
    add2Mod64 a.toNat b.toNat = (a + b).toNat := by
  rw [UInt64.toNat_add]; rfl

private theorem add3Mod64_toNat (a b c : UInt64) :
    add3Mod64 a.toNat b.toNat c.toNat = (a + b + c).toNat := by
  rw [UInt64.toNat_add, UInt64.toNat_add]
  unfold add3Mod64 mod64
  change (a.toNat + b.toNat + c.toNat) % 18446744073709551616 =
    ((a.toNat + b.toNat) % 18446744073709551616 + c.toNat) % 18446744073709551616
  rw [Nat.mod_add_mod]

private theorem toNat_xor64_symm (a b : UInt64) : a.toNat ^^^ b.toNat = (a ^^^ b).toNat :=
  (UInt64.toNat_xor a b).symm

private theorem rotr64N_toNat (w : UInt64) (r : Nat)
    (hr1 : (UInt64.ofNat r).toNat % 64 = r)
    (hr2 : (64 - UInt64.ofNat r).toNat % 64 = 64 - r) :
    rotr64N w.toNat r = (Cryptix.CertiBlake2b.rotR64 w (UInt64.ofNat r)).toNat := by
  unfold Cryptix.CertiBlake2b.rotR64 rotr64N mod64
  rw [UInt64.toNat_or, UInt64.toNat_shiftRight, hr1, UInt64.toNat_shiftLeft, hr2]

private theorem rotr64N_32 (w : UInt64) :
    rotr64N w.toNat 32 = (Cryptix.CertiBlake2b.rotR64 w 32).toNat :=
  rotr64N_toNat w 32 (by decide) (by decide)

private theorem rotr64N_24 (w : UInt64) :
    rotr64N w.toNat 24 = (Cryptix.CertiBlake2b.rotR64 w 24).toNat :=
  rotr64N_toNat w 24 (by decide) (by decide)

private theorem rotr64N_16 (w : UInt64) :
    rotr64N w.toNat 16 = (Cryptix.CertiBlake2b.rotR64 w 16).toNat :=
  rotr64N_toNat w 16 (by decide) (by decide)

private theorem rotr64N_63 (w : UInt64) :
    rotr64N w.toNat 63 = (Cryptix.CertiBlake2b.rotR64 w 63).toNat :=
  rotr64N_toNat w 63 (by decide) (by decide)

private def mix64N {α : Type} (a b c d x y : Nat) (k : Nat → Nat → Nat → Nat → α) : α :=
  letN (add3Mod64 a b x) fun a1 =>
  letN (rotr64N (d ^^^ a1) 32) fun d1 =>
  letN (add2Mod64 c d1) fun c1 =>
  letN (rotr64N (b ^^^ c1) 24) fun b1 =>
  letN (add3Mod64 a1 b1 y) fun a2 =>
  letN (rotr64N (d1 ^^^ a2) 16) fun d2 =>
  letN (add2Mod64 c1 d2) fun c2 =>
  letN (rotr64N (b1 ^^^ c2) 63) fun b2 =>
  k a2 b2 c2 d2

private theorem mix64N_spec {α : Type} (a b c d x y : UInt64) (k : Nat → Nat → Nat → Nat → α) :
    mix64N a.toNat b.toNat c.toNat d.toNat x.toNat y.toNat k =
      match Cryptix.CertiBlake2b.mix a b c d x y with
      | (a', b', c', d') => k a'.toNat b'.toNat c'.toNat d'.toNat := by
  unfold mix64N Cryptix.CertiBlake2b.mix
  simp only [letN_eq, add3Mod64_toNat, add2Mod64_toNat, toNat_xor64_symm,
    rotr64N_32, rotr64N_24, rotr64N_16, rotr64N_63]

private def roundColN (s pm : S16) : S16 :=
  S16.casesOn (motive := fun _ => S16) s
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  S16.casesOn (motive := fun _ => S16) pm
    fun m0 m1 m2 m3 m4 m5 m6 m7 _ _ _ _ _ _ _ _ =>
    mix64N v0 v4 v8 v12 m0 m1 fun a0 a4 a8 a12 =>
    mix64N v1 v5 v9 v13 m2 m3 fun a1 a5 a9 a13 =>
    mix64N v2 v6 v10 v14 m4 m5 fun a2 a6 a10 a14 =>
    mix64N v3 v7 v11 v15 m6 m7 fun a3 a7 a11 a15 =>
    .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15

private theorem roundColN_spec (s : Cryptix.CertiBlake2b.State) (pm : Cryptix.CertiBlake2b.Block) :
    roundColN (S16.ofState s) (S16.ofBlock pm) =
      S16.ofState (Cryptix.CertiBlake2b.roundCol s pm) := by
  unfold roundColN S16.ofState S16.ofBlock Cryptix.CertiBlake2b.roundCol
  dsimp only
  rw [mix64N_spec]
  rcases Cryptix.CertiBlake2b.mix s.v0 s.v4 s.v8 s.v12 pm.m0 pm.m1 with ⟨a0, a4, a8, a12⟩
  dsimp only
  rw [mix64N_spec]
  rcases Cryptix.CertiBlake2b.mix s.v1 s.v5 s.v9 s.v13 pm.m2 pm.m3 with ⟨a1, a5, a9, a13⟩
  dsimp only
  rw [mix64N_spec]
  rcases Cryptix.CertiBlake2b.mix s.v2 s.v6 s.v10 s.v14 pm.m4 pm.m5 with ⟨a2, a6, a10, a14⟩
  dsimp only
  rw [mix64N_spec]

private def roundDiagN (s pm : S16) : S16 :=
  S16.casesOn (motive := fun _ => S16) s
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  S16.casesOn (motive := fun _ => S16) pm
    fun _ _ _ _ _ _ _ _ m8 m9 m10 m11 m12 m13 m14 m15 =>
    mix64N v0 v5 v10 v15 m8 m9 fun a0 a5 a10 a15 =>
    mix64N v1 v6 v11 v12 m10 m11 fun a1 a6 a11 a12 =>
    mix64N v2 v7 v8 v13 m12 m13 fun a2 a7 a8 a13 =>
    mix64N v3 v4 v9 v14 m14 m15 fun a3 a4 a9 a14 =>
    .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15

private theorem roundDiagN_spec (s : Cryptix.CertiBlake2b.State) (pm : Cryptix.CertiBlake2b.Block) :
    roundDiagN (S16.ofState s) (S16.ofBlock pm) =
      S16.ofState (Cryptix.CertiBlake2b.roundDiag s pm) := by
  unfold roundDiagN S16.ofState S16.ofBlock Cryptix.CertiBlake2b.roundDiag
  dsimp only
  rw [mix64N_spec]
  rcases Cryptix.CertiBlake2b.mix s.v0 s.v5 s.v10 s.v15 pm.m8 pm.m9 with ⟨a0, a5, a10, a15⟩
  dsimp only
  rw [mix64N_spec]
  rcases Cryptix.CertiBlake2b.mix s.v1 s.v6 s.v11 s.v12 pm.m10 pm.m11 with ⟨a1, a6, a11, a12⟩
  dsimp only
  rw [mix64N_spec]
  rcases Cryptix.CertiBlake2b.mix s.v2 s.v7 s.v8 s.v13 pm.m12 pm.m13 with ⟨a2, a7, a8, a13⟩
  dsimp only
  rw [mix64N_spec]

private def sigmaBlockN (r : Nat) (m : S16) : S16 :=
  S16.casesOn (motive := fun _ => S16) m
    fun m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 =>
    match r % 10 with
    | 0 => .mk m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
    | 1 => .mk m14 m10 m4 m8 m9 m15 m13 m6 m1 m12 m0 m2 m11 m7 m5 m3
    | 2 => .mk m11 m8 m12 m0 m5 m2 m15 m13 m10 m14 m3 m6 m7 m1 m9 m4
    | 3 => .mk m7 m9 m3 m1 m13 m12 m11 m14 m2 m6 m5 m10 m4 m0 m15 m8
    | 4 => .mk m9 m0 m5 m7 m2 m4 m10 m15 m14 m1 m11 m12 m6 m8 m3 m13
    | 5 => .mk m2 m12 m6 m10 m0 m11 m8 m3 m4 m13 m7 m5 m15 m14 m1 m9
    | 6 => .mk m12 m5 m1 m15 m14 m13 m4 m10 m0 m7 m6 m3 m9 m2 m8 m11
    | 7 => .mk m13 m11 m7 m14 m12 m1 m3 m9 m5 m0 m15 m4 m8 m6 m2 m10
    | 8 => .mk m6 m15 m14 m9 m11 m3 m0 m8 m12 m2 m13 m7 m1 m4 m10 m5
    | _ => .mk m10 m2 m8 m4 m7 m6 m1 m5 m15 m11 m9 m14 m3 m12 m13 m0

private theorem sigmaBlockN_eq (r : Nat) (m : Cryptix.CertiBlake2b.Block) :
    sigmaBlockN r (S16.ofBlock m) = S16.ofBlock (Cryptix.CertiBlake2b.sigmaBlock r m) := by
  unfold sigmaBlockN Cryptix.CertiBlake2b.sigmaBlock S16.ofBlock
  dsimp only
  rcases (by omega : r % 10 = 0 ∨ r % 10 = 1 ∨ r % 10 = 2 ∨ r % 10 = 3 ∨ r % 10 = 4 ∨
      r % 10 = 5 ∨ r % 10 = 6 ∨ r % 10 = 7 ∨ r % 10 = 8 ∨ r % 10 = 9) with
    h | h | h | h | h | h | h | h | h | h <;> simp only [h]

private def roundN (r : Nat) (s m : S16) : S16 :=
  bindS16 (sigmaBlockN r m) fun pm =>
  bindS16 (roundColN s pm) fun sc =>
  roundDiagN sc pm

private theorem roundN_spec (r : Nat) (s : Cryptix.CertiBlake2b.State)
    (m : Cryptix.CertiBlake2b.Block) :
    roundN r (S16.ofState s) (S16.ofBlock m) = S16.ofState (Cryptix.CertiBlake2b.round r s m) := by
  unfold roundN Cryptix.CertiBlake2b.round
  simp only [bindS16_eq, sigmaBlockN_eq, roundColN_spec, roundDiagN_spec]

private def rounds12N (s m : S16) : S16 :=
  bindS16 (roundN 0 s m) fun s0 =>
  bindS16 (roundN 1 s0 m) fun s1 =>
  bindS16 (roundN 2 s1 m) fun s2 =>
  bindS16 (roundN 3 s2 m) fun s3 =>
  bindS16 (roundN 4 s3 m) fun s4 =>
  bindS16 (roundN 5 s4 m) fun s5 =>
  bindS16 (roundN 6 s5 m) fun s6 =>
  bindS16 (roundN 7 s6 m) fun s7 =>
  bindS16 (roundN 8 s7 m) fun s8 =>
  bindS16 (roundN 9 s8 m) fun s9 =>
  bindS16 (roundN 10 s9 m) fun s10 =>
  roundN 11 s10 m

private theorem rounds12N_spec (s : Cryptix.CertiBlake2b.State) (m : Cryptix.CertiBlake2b.Block) :
    rounds12N (S16.ofState s) (S16.ofBlock m) =
      S16.ofState (Cryptix.CertiBlake2b.rounds12 s m) := by
  unfold rounds12N Cryptix.CertiBlake2b.rounds12
  simp only [bindS16_eq, roundN_spec]
  rfl

private def iv0N : Nat := 0x6a09e667f3bcc908
private def iv1N : Nat := 0xbb67ae8584caa73b
private def iv2N : Nat := 0x3c6ef372fe94f82b
private def iv3N : Nat := 0xa54ff53a5f1d36f1
private def iv4N : Nat := 0x510e527fade682d1
private def iv5N : Nat := 0x9b05688c2b3e6c1f
private def iv6N : Nat := 0x1f83d9abfb41bd6b
private def iv7N : Nat := 0x5be0cd19137e2179
private def iv6LastN : Nat := 0xe07c265404be4294

private theorem hiv0N : iv0N = Cryptix.CertiBlake2b.iv.w0.toNat := by decide
private theorem hiv1N : iv1N = Cryptix.CertiBlake2b.iv.w1.toNat := by decide
private theorem hiv2N : iv2N = Cryptix.CertiBlake2b.iv.w2.toNat := by decide
private theorem hiv3N : iv3N = Cryptix.CertiBlake2b.iv.w3.toNat := by decide
private theorem hiv4N : iv4N = Cryptix.CertiBlake2b.iv.w4.toNat := by decide
private theorem hiv5N : iv5N = Cryptix.CertiBlake2b.iv.w5.toNat := by decide
private theorem hiv7N : iv7N = Cryptix.CertiBlake2b.iv.w7.toNat := by decide
private theorem hiv6NotLast :
    iv6N = Cryptix.CertiBlake2b.iv.w6.toNat ^^^ (0 : UInt64).toNat := by decide
private theorem hiv6Last :
    iv6LastN = Cryptix.CertiBlake2b.iv.w6.toNat ^^^ (0xffffffffffffffff : UInt64).toNat := by decide

private def initCompressStateN (h : D8) (tLo tHi : Nat) (isLast : Bool) : S16 :=
  D8.casesOn (motive := fun _ => S16) h fun w0 w1 w2 w3 w4 w5 w6 w7 =>
    letN (iv4N ^^^ tLo) fun v12 =>
    letN (iv5N ^^^ tHi) fun v13 =>
    .mk w0 w1 w2 w3 w4 w5 w6 w7 iv0N iv1N iv2N iv3N v12 v13 (if isLast then iv6LastN else iv6N) iv7N

private theorem initCompressStateN_spec (h : Cryptix.CertiBlake2b.Digest64)
    (tLo tHi : UInt64) (isLast : Bool) :
    initCompressStateN (D8.ofDigest h) tLo.toNat tHi.toNat isLast =
      S16.ofState (Cryptix.CertiBlake2b.initCompressState h tLo tHi isLast) := by
  unfold initCompressStateN D8.ofDigest S16.ofState Cryptix.CertiBlake2b.initCompressState
  simp only [letN_eq, UInt64.toNat_xor, hiv0N, hiv1N, hiv2N, hiv3N, hiv4N, hiv5N, hiv7N]
  cases isLast <;> simp only [↓reduceIte, Bool.false_eq_true, hiv6Last, hiv6NotLast]

private def finalizeCompressN (h : D8) (v : S16) : D8 :=
  D8.casesOn (motive := fun _ => D8) h fun w0 w1 w2 w3 w4 w5 w6 w7 =>
  S16.casesOn (motive := fun _ => D8) v
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
    letN (w0 ^^^ v0 ^^^ v8) fun r0 =>
    letN (w1 ^^^ v1 ^^^ v9) fun r1 =>
    letN (w2 ^^^ v2 ^^^ v10) fun r2 =>
    letN (w3 ^^^ v3 ^^^ v11) fun r3 =>
    letN (w4 ^^^ v4 ^^^ v12) fun r4 =>
    letN (w5 ^^^ v5 ^^^ v13) fun r5 =>
    letN (w6 ^^^ v6 ^^^ v14) fun r6 =>
    letN (w7 ^^^ v7 ^^^ v15) fun r7 =>
    .mk r0 r1 r2 r3 r4 r5 r6 r7

private theorem finalizeCompressN_spec (h : Cryptix.CertiBlake2b.Digest64)
    (v : Cryptix.CertiBlake2b.State) :
    finalizeCompressN (D8.ofDigest h) (S16.ofState v) =
      D8.ofDigest (Cryptix.CertiBlake2b.finalizeCompress h v) := by
  unfold finalizeCompressN D8.ofDigest S16.ofState Cryptix.CertiBlake2b.finalizeCompress
  simp only [letN_eq, UInt64.toNat_xor]

private def compressN (h : D8) (m : S16) (tLo tHi : Nat) (isLast : Bool) : D8 :=
  bindS16 (initCompressStateN h tLo tHi isLast) fun st0 =>
  bindS16 (rounds12N st0 m) fun st1 =>
  finalizeCompressN h st1

private theorem compressN_spec (h : Cryptix.CertiBlake2b.Digest64)
    (m : Cryptix.CertiBlake2b.Block) (tLo tHi : UInt64) (isLast : Bool) :
    compressN (D8.ofDigest h) (S16.ofBlock m) tLo.toNat tHi.toNat isLast =
      D8.ofDigest (Cryptix.CertiBlake2b.compress h m tLo tHi isLast) := by
  unfold compressN Cryptix.CertiBlake2b.compress
  rw [initCompressStateN_spec, bindS16_eq, rounds12N_spec, bindS16_eq, finalizeCompressN_spec]

private theorem u8_shl_toNat (b : UInt8) (s : Nat) (hs : s ≤ 56) :
    (b.toUInt64 <<< UInt64.ofNat s).toNat = b.toNat <<< s := by
  rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
  have hsm : (UInt64.ofNat s).toNat % 64 = s := by
    rw [UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsm, Nat.shiftLeft_eq]
  have hb := b.toNat_lt
  have hpow : 2 ^ s ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) hs
  have hlt : b.toNat * 2 ^ s < 2 ^ 64 := by
    have h1 : b.toNat * 2 ^ s ≤ 255 * 2 ^ 56 := Nat.mul_le_mul (by omega) hpow
    omega
  exact Nat.mod_eq_of_lt hlt

private theorem word64_toNat_eq (bytes : ByteArray) (off : Nat) :
    (Cryptix.CertiBlake2b.word64 bytes off).toNat =
      (Cryptix.CertiBlake2b.byteOrZero bytes off).toNat
        ||| ((Cryptix.CertiBlake2b.byteOrZero bytes (off + 1)).toNat <<< 8)
        ||| ((Cryptix.CertiBlake2b.byteOrZero bytes (off + 2)).toNat <<< 16)
        ||| ((Cryptix.CertiBlake2b.byteOrZero bytes (off + 3)).toNat <<< 24)
        ||| ((Cryptix.CertiBlake2b.byteOrZero bytes (off + 4)).toNat <<< 32)
        ||| ((Cryptix.CertiBlake2b.byteOrZero bytes (off + 5)).toNat <<< 40)
        ||| ((Cryptix.CertiBlake2b.byteOrZero bytes (off + 6)).toNat <<< 48)
        ||| ((Cryptix.CertiBlake2b.byteOrZero bytes (off + 7)).toNat <<< 56) := by
  have hs8 : ∀ b : UInt8, (b.toUInt64 <<< 8).toNat = b.toNat <<< 8 := fun b => u8_shl_toNat b 8 (by omega)
  have hs16 : ∀ b : UInt8, (b.toUInt64 <<< 16).toNat = b.toNat <<< 16 := fun b => u8_shl_toNat b 16 (by omega)
  have hs24 : ∀ b : UInt8, (b.toUInt64 <<< 24).toNat = b.toNat <<< 24 := fun b => u8_shl_toNat b 24 (by omega)
  have hs32 : ∀ b : UInt8, (b.toUInt64 <<< 32).toNat = b.toNat <<< 32 := fun b => u8_shl_toNat b 32 (by omega)
  have hs40 : ∀ b : UInt8, (b.toUInt64 <<< 40).toNat = b.toNat <<< 40 := fun b => u8_shl_toNat b 40 (by omega)
  have hs48 : ∀ b : UInt8, (b.toUInt64 <<< 48).toNat = b.toNat <<< 48 := fun b => u8_shl_toNat b 48 (by omega)
  have hs56 : ∀ b : UInt8, (b.toUInt64 <<< 56).toNat = b.toNat <<< 56 := fun b => u8_shl_toNat b 56 (by omega)
  unfold Cryptix.CertiBlake2b.word64
  simp only [UInt64.toNat_or, UInt8.toNat_toUInt64, hs8, hs16, hs24, hs32, hs40, hs48, hs56]

private theorem byteOrZero_of_list (bs : List UInt8) (i : Nat) :
    Cryptix.CertiBlake2b.byteOrZero ⟨bs.toArray⟩ i = bs[i]?.getD 0 := by
  unfold Cryptix.CertiBlake2b.byteOrZero
  by_cases h : i < bs.length
  · have hsz : i < (ByteArray.mk bs.toArray).size := by simpa [ByteArray.size] using h
    simp only [hsz, ↓reduceDIte, List.getElem?_eq_getElem h, Option.getD_some]
    rfl
  · have hsz : ¬ i < (ByteArray.mk bs.toArray).size := by simpa [ByteArray.size] using h
    simp only [hsz, ↓reduceDIte, List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]

private def takeByte (bs : List UInt8) : Nat × List UInt8 :=
  match bs with
  | [] => (0, [])
  | b :: rest => (b.toNat, rest)

private theorem takeByte_drop (bs : List UInt8) (off : Nat) :
    takeByte (bs.drop off) = ((bs[off]?.getD 0).toNat, bs.drop (off + 1)) := by
  cases hd : bs.drop off with
  | nil =>
    have hge : bs.length ≤ off := by
      have hlen := congrArg List.length hd
      simp only [List.length_drop, List.length_nil] at hlen
      omega
    rw [List.getElem?_eq_none hge, List.drop_eq_nil_of_le (by omega)]
    rfl
  | cons b rest =>
    have hlt : off < bs.length := by
      have hlen := congrArg List.length hd
      simp only [List.length_drop, List.length_cons] at hlen
      omega
    have hb : bs[off]?.getD 0 = b := by
      have h0 := congrArg (fun l => l[0]?) hd
      simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
      rw [h0]; rfl
    have hr : bs.drop (off + 1) = rest := by
      have h1 := congrArg (List.drop 1) hd
      simpa only [List.drop_drop, List.drop_succ_cons, List.drop_zero] using h1
    rw [hb, hr]; rfl

private def takeWord64N {α : Type} (bs : List UInt8) (k : Nat → List UInt8 → α) : α :=
  let (b0, r0) := takeByte bs
  let (b1, r1) := takeByte r0
  let (b2, r2) := takeByte r1
  let (b3, r3) := takeByte r2
  let (b4, r4) := takeByte r3
  let (b5, r5) := takeByte r4
  let (b6, r6) := takeByte r5
  let (b7, r7) := takeByte r6
  letN (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
        (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)) fun w =>
    k w r7

private theorem takeWord64N_drop {α : Type} (bs : List UInt8) (off : Nat)
    (k : Nat → List UInt8 → α) :
    takeWord64N (bs.drop off) k =
      k (Cryptix.CertiBlake2b.word64 ⟨bs.toArray⟩ off).toNat (bs.drop (off + 8)) := by
  unfold takeWord64N
  simp only [takeByte_drop, Nat.add_assoc, letN_eq, word64_toNat_eq, byteOrZero_of_list]

private def takeBlock128N {α : Type} (bs : List UInt8) (k : S16 → List UInt8 → α) : α :=
  takeWord64N bs fun m0 r0 =>
  takeWord64N r0 fun m1 r1 =>
  takeWord64N r1 fun m2 r2 =>
  takeWord64N r2 fun m3 r3 =>
  takeWord64N r3 fun m4 r4 =>
  takeWord64N r4 fun m5 r5 =>
  takeWord64N r5 fun m6 r6 =>
  takeWord64N r6 fun m7 r7 =>
  takeWord64N r7 fun m8 r8 =>
  takeWord64N r8 fun m9 r9 =>
  takeWord64N r9 fun m10 r10 =>
  takeWord64N r10 fun m11 r11 =>
  takeWord64N r11 fun m12 r12 =>
  takeWord64N r12 fun m13 r13 =>
  takeWord64N r13 fun m14 r14 =>
  takeWord64N r14 fun m15 r15 =>
  k (.mk m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15) r15

private theorem takeBlock128N_drop {α : Type} (bs : List UInt8) (off : Nat)
    (k : S16 → List UInt8 → α) :
    takeBlock128N (bs.drop off) k =
      k (S16.ofBlock (Cryptix.CertiBlake2b.bytesBlock ⟨bs.toArray⟩ off)) (bs.drop (off + 128)) := by
  unfold takeBlock128N S16.ofBlock Cryptix.CertiBlake2b.bytesBlock
  simp only [takeWord64N_drop, Nat.add_assoc]

private def chainBlocksN (h : D8) (tLo : Nat) (bs : List UInt8) : Nat → D8 × Nat × List UInt8
  | 0 => (h, tLo, bs)
  | n + 1 =>
    takeBlock128N bs fun blk rest =>
      letN (tLo + 128) fun tLo' =>
      bindD8 (compressN h blk tLo' 0 false) fun h' =>
        chainBlocksN h' tLo' rest n

private theorem addCounter_no_carry {tLo delta : Nat} (h : tLo + delta < mod64) :
    Cryptix.CertiBlake2b.addCounter tLo.toUInt64 0 delta.toUInt64 =
      ((tLo + delta).toUInt64, 0) := by
  unfold Cryptix.CertiBlake2b.addCounter
  have ht : tLo.toUInt64.toNat = tLo := by
    change (UInt64.ofNat tLo).toNat = tLo
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by unfold mod64 at h; omega)
  have hd : delta.toUInt64.toNat = delta := by
    change (UInt64.ofNat delta).toNat = delta
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by unfold mod64 at h; omega)
  have hsum : tLo.toUInt64 + delta.toUInt64 = (tLo + delta).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, ht, hd]
    change (tLo + delta) % mod64 = (UInt64.ofNat (tLo + delta)).toNat
    rw [UInt64.toNat_ofNat']
  have hnotlt : ¬ ((tLo + delta).toUInt64 < tLo.toUInt64) := by
    rw [UInt64.lt_iff_toNat_lt, ht]
    change ¬ ((UInt64.ofNat (tLo + delta)).toNat < tLo)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold mod64 at h; omega)]
    omega
  dsimp only
  simp only [hsum, hnotlt, ↓reduceIte]

private theorem chainBlocksN_spec (bs : List UInt8) :
    ∀ (n : Nat) (h : Cryptix.CertiBlake2b.Digest64) (tLo startIdx : Nat),
      tLo + 128 * n < mod64 →
      let rN := chainBlocksN (D8.ofDigest h) tLo (bs.drop (128 * startIdx)) n
      let rC := Cryptix.CertiBlake2b.chainBlocks h
        (fun i => Cryptix.CertiBlake2b.bytesBlock ⟨bs.toArray⟩ (128 * i))
        tLo.toUInt64 0 startIdx n
      rN.1 = D8.ofDigest rC.1 ∧ rN.2.1 = tLo + 128 * n ∧
      rC.2.1 = (tLo + 128 * n).toUInt64 ∧ rC.2.2 = 0 ∧
      rN.2.2 = bs.drop (128 * (startIdx + n))
  | 0, h, tLo, startIdx, _ => by
    simp [chainBlocksN, Cryptix.CertiBlake2b.chainBlocks]
  | n + 1, h, tLo, startIdx, hlt => by
    have hlt1 : tLo + 128 < mod64 := by unfold mod64 at hlt ⊢; omega
    have hto : (tLo + 128).toUInt64.toNat = tLo + 128 := by
      change (UInt64.ofNat (tLo + 128)).toNat = tLo + 128
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hlt1
    have hadd : Cryptix.CertiBlake2b.addCounter tLo.toUInt64 0 128 = ((tLo + 128).toUInt64, 0) :=
      addCounter_no_carry (delta := 128) hlt1
    have hstep :
        compressN (D8.ofDigest h)
            (S16.ofBlock (Cryptix.CertiBlake2b.bytesBlock ⟨bs.toArray⟩ (128 * startIdx)))
            (tLo + 128) 0 false =
          D8.ofDigest (Cryptix.CertiBlake2b.compress h
            (Cryptix.CertiBlake2b.bytesBlock ⟨bs.toArray⟩ (128 * startIdx))
            (tLo + 128).toUInt64 0 false) := by
      have hc := compressN_spec h
        (Cryptix.CertiBlake2b.bytesBlock ⟨bs.toArray⟩ (128 * startIdx))
        (tLo + 128).toUInt64 0 false
      rw [hto] at hc
      exact hc
    have hmul : 128 * startIdx + 128 = 128 * (startIdx + 1) := by omega
    have hmul2 : tLo + 128 + 128 * n = tLo + 128 * (n + 1) := by omega
    have hmul3 : startIdx + 1 + n = startIdx + (n + 1) := by omega
    have hrN :
        chainBlocksN (D8.ofDigest h) tLo (bs.drop (128 * startIdx)) (n + 1) =
          chainBlocksN
            (D8.ofDigest (Cryptix.CertiBlake2b.compress h
              (Cryptix.CertiBlake2b.bytesBlock ⟨bs.toArray⟩ (128 * startIdx))
              (tLo + 128).toUInt64 0 false))
            (tLo + 128) (bs.drop (128 * (startIdx + 1))) n := by
      conv_lhs => unfold chainBlocksN
      simp only [takeBlock128N_drop, letN_eq, hstep, bindD8_eq, hmul]
    have hrC :
        Cryptix.CertiBlake2b.chainBlocks h
            (fun i => Cryptix.CertiBlake2b.bytesBlock ⟨bs.toArray⟩ (128 * i))
            tLo.toUInt64 0 startIdx (n + 1) =
          Cryptix.CertiBlake2b.chainBlocks
            (Cryptix.CertiBlake2b.compress h
              (Cryptix.CertiBlake2b.bytesBlock ⟨bs.toArray⟩ (128 * startIdx))
              (tLo + 128).toUInt64 0 false)
            (fun i => Cryptix.CertiBlake2b.bytesBlock ⟨bs.toArray⟩ (128 * i))
            (tLo + 128).toUInt64 0 (startIdx + 1) n := by
      conv_lhs => unfold Cryptix.CertiBlake2b.chainBlocks
      simp only [hadd]
    have ih := chainBlocksN_spec bs n
      (Cryptix.CertiBlake2b.compress h
        (Cryptix.CertiBlake2b.bytesBlock ⟨bs.toArray⟩ (128 * startIdx))
        (tLo + 128).toUInt64 0 false)
      (tLo + 128) (startIdx + 1) (by omega)
    dsimp only at ih ⊢
    rw [hrN, hrC]
    rw [hmul2, hmul3] at ih
    exact ih

private def hashWithInitN (h : D8) (bs : List UInt8) : D8 :=
  let len := bs.length
  if len = 0 then
    compressN h (.mk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) 0 0 true
  else
    let numFull := (len - 1) / 128
    let finalLen := len - 128 * numFull
    let (hPre, tLoPre, rest) := chainBlocksN h 0 bs numFull
    takeBlock128N rest fun blk _ =>
      letN (tLoPre + finalLen) fun tLoF =>
        compressN hPre blk tLoF 0 true

private theorem hashWithInitN_spec (h : Cryptix.CertiBlake2b.Digest64) (bs : List UInt8)
    (hlen : bs.length < mod64) :
    hashWithInitN (D8.ofDigest h) bs =
      D8.ofDigest (Cryptix.CertiBlake2b.hashWithInit h ⟨bs.toArray⟩) := by
  unfold hashWithInitN Cryptix.CertiBlake2b.hashWithInit Cryptix.CertiBlake2b.hashBlocksFrom
  have hsz : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
  rw [hsz]
  by_cases h0 : bs.length = 0
  · simp only [h0, ↓reduceIte]
    exact compressN_spec h Cryptix.CertiBlake2b.Block.zero 0 0 true
  · simp only [h0, ↓reduceIte]
    generalize hnf : (bs.length - 1) / 128 = numFull
    generalize hfl : bs.length - 128 * numFull = finalLen
    have hmul : 128 * numFull ≤ bs.length := by
      have h1 : 128 * ((bs.length - 1) / 128) ≤ bs.length - 1 := Nat.mul_div_le (bs.length - 1) 128
      omega
    have hchain := chainBlocksN_spec bs numFull h 0 0 (by unfold mod64 at hlen ⊢; omega)
    have hz64 : (0 : Nat).toUInt64 = 0 := rfl
    simp only [Nat.mul_zero, List.drop_zero, Nat.zero_add, hz64] at hchain
    cases hN : chainBlocksN (D8.ofDigest h) 0 bs numFull with
    | mk hPreN pN =>
      rcases pN with ⟨tLoPreN, restN⟩
      cases hC : Cryptix.CertiBlake2b.chainBlocks h
          (fun i => Cryptix.CertiBlake2b.bytesBlock ⟨bs.toArray⟩ (128 * i)) 0 0 0 numFull with
      | mk hPreC pC =>
        rcases pC with ⟨tLoPreC, tHiPreC⟩
        rw [hN, hC] at hchain
        dsimp only at hchain ⊢
        rcases hchain with ⟨hh, htloN, htloC, hthiC, hrest⟩
        subst hh htloN htloC hthiC hrest
        have htot : 128 * numFull + finalLen = bs.length := by omega
        have hadd := addCounter_no_carry (tLo := 128 * numFull) (delta := finalLen) (by unfold mod64 at hlen ⊢; omega)
        rw [takeBlock128N_drop, letN_eq, hadd]
        dsimp only
        have hto : (128 * numFull + finalLen).toUInt64.toNat = 128 * numFull + finalLen := by
          change (UInt64.ofNat (128 * numFull + finalLen)).toNat = 128 * numFull + finalLen
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by unfold mod64 at hlen; omega)
        have hc := compressN_spec hPreC
          (Cryptix.CertiBlake2b.bytesBlock ⟨bs.toArray⟩ (128 * numFull))
          (128 * numFull + finalLen).toUInt64 0 true
        rw [hto] at hc
        exact hc

private def leafW0N : Nat := 0x6a09e667f2bdc948
private def leafW6N : Nat := 0x73acb499996ec502
private def leafW7N : Nat := 0x5be0fc6f3c18401c

private theorem hleafW0N :
    leafW0N =
      (Cryptix.CertiBlake2b.iv.w0 ^^^
        ((0x01010000 : UInt64) ||| ((0 : UInt8).toUInt64 <<< 8) ||| (64 : UInt8).toUInt64)).toNat := by
  decide

private theorem hleafW6N :
    leafW6N =
      (Cryptix.CertiBlake2b.iv.w6 ^^^
        Cryptix.CertiBlake2b.word64 Cryptix.CertiBlake2b.DomainTag.ixB2mLeaf.personal 0).toNat := by
  decide

private theorem hleafW7N :
    leafW7N =
      (Cryptix.CertiBlake2b.iv.w7 ^^^
        Cryptix.CertiBlake2b.word64 Cryptix.CertiBlake2b.DomainTag.ixB2mLeaf.personal 8).toNat := by
  decide

private def leafP5N (len : Nat) : Nat :=
  (len % 256) ||| (((len >>> 8) % 256) <<< 8) ||| (1 <<< 32)

private def leafInitD8 (len : Nat) : D8 :=
  letN (iv5N ^^^ leafP5N len) fun w5 =>
    .mk leafW0N iv1N iv2N iv3N iv4N w5 leafW6N leafW7N

private theorem leafSalt_eq (len : UInt32) :
    Cryptix.B2M16.leafSalt 0 len true =
      ⟨#[0, 0, 0, 0, 0, 0, 0, 0,
         len.toUInt8, (len >>> 8).toUInt8, (len >>> 16).toUInt8, (len >>> 24).toUInt8,
         1, 0, 0, 0]⟩ := by
  have hz0 : (0 : UInt64).toUInt8 = 0 := by decide
  have hz8 : ((0 : UInt64) >>> 8).toUInt8 = 0 := by decide
  have hz16 : ((0 : UInt64) >>> 16).toUInt8 = 0 := by decide
  have hz24 : ((0 : UInt64) >>> 24).toUInt8 = 0 := by decide
  have hz32 : ((0 : UInt64) >>> 32).toUInt8 = 0 := by decide
  have hz40 : ((0 : UInt64) >>> 40).toUInt8 = 0 := by decide
  have hz48 : ((0 : UInt64) >>> 48).toUInt8 = 0 := by decide
  have hz56 : ((0 : UInt64) >>> 56).toUInt8 = 0 := by decide
  have h1 : (1 : UInt32).toUInt8 = 1 := by decide
  have h2 : ((1 : UInt32) >>> 8).toUInt8 = 0 := by decide
  have h3 : ((1 : UInt32) >>> 16).toUInt8 = 0 := by decide
  have h4 : ((1 : UInt32) >>> 24).toUInt8 = 0 := by decide
  have hemp16 : (ByteArray.emptyWithCapacity 16).data.toList = [] := rfl
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [Cryptix.B2M16.leafSalt, Cryptix.CertiBlake2b.pushWord64, Cryptix.CertiBlake2b.pushWord32,
    ByteArray.push, hemp16, hz0, hz8, hz16, hz24, hz32, hz40, hz48, hz56, h1, h2, h3, h4]

private theorem leafSalt_word64_0 (len : UInt32) :
    (Cryptix.CertiBlake2b.word64 (Cryptix.B2M16.leafSalt 0 len true) 0).toNat = 0 := by
  rw [word64_toNat_eq, leafSalt_eq]
  have hsz : ∀ k < 16, k < (ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0,
      len.toUInt8, (len >>> 8).toUInt8, (len >>> 16).toUInt8, (len >>> 24).toUInt8,
      1, 0, 0, 0]).size := fun k hk => hk
  simp only [Cryptix.CertiBlake2b.byteOrZero,
    hsz 0 (by decide), hsz (0 + 1) (by decide),
    hsz (0 + 2) (by decide), hsz (0 + 3) (by decide),
    hsz (0 + 4) (by decide), hsz (0 + 5) (by decide),
    hsz (0 + 6) (by decide), hsz (0 + 7) (by decide), ↓reduceDIte]
  change (0 : UInt8).toNat
      ||| ((0 : UInt8).toNat <<< 8)
      ||| ((0 : UInt8).toNat <<< 16)
      ||| ((0 : UInt8).toNat <<< 24)
      ||| ((0 : UInt8).toNat <<< 32)
      ||| ((0 : UInt8).toNat <<< 40)
      ||| ((0 : UInt8).toNat <<< 48)
      ||| ((0 : UInt8).toNat <<< 56) = 0
  decide

private theorem leafSalt_word64_8 (n : Nat) (hn : n ≤ 16384) :
    (Cryptix.CertiBlake2b.word64 (Cryptix.B2M16.leafSalt 0 n.toUInt32 true) 8).toNat =
      leafP5N n := by
  have hto : n.toUInt32.toNat = n := by
    change (UInt32.ofNat n).toNat = n
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hb8 : n.toUInt32.toUInt8.toNat = n % 256 := by
    rw [UInt32.toNat_toUInt8, hto]
  have hb9 : (n.toUInt32 >>> 8).toUInt8.toNat = (n >>> 8) % 256 := by
    rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, hto]
    have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
    rw [h8]
  have hb10 : (n.toUInt32 >>> 16).toUInt8.toNat = 0 := by
    rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, hto]
    have h16 : (16 : UInt32).toNat % 32 = 16 := by decide
    rw [h16, Nat.shiftRight_eq_div_pow]
    omega
  have hb11 : (n.toUInt32 >>> 24).toUInt8.toNat = 0 := by
    rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, hto]
    have h24 : (24 : UInt32).toNat % 32 = 24 := by decide
    rw [h24, Nat.shiftRight_eq_div_pow]
    omega
  rw [word64_toNat_eq, leafSalt_eq]
  have hsz : ∀ k < 16, k < (ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0,
      n.toUInt32.toUInt8, (n.toUInt32 >>> 8).toUInt8,
      (n.toUInt32 >>> 16).toUInt8, (n.toUInt32 >>> 24).toUInt8,
      1, 0, 0, 0]).size := fun k hk => hk
  simp only [Cryptix.CertiBlake2b.byteOrZero,
    hsz 8 (by decide), hsz (8 + 1) (by decide),
    hsz (8 + 2) (by decide), hsz (8 + 3) (by decide),
    hsz (8 + 4) (by decide), hsz (8 + 5) (by decide),
    hsz (8 + 6) (by decide), hsz (8 + 7) (by decide), ↓reduceDIte]
  change n.toUInt32.toUInt8.toNat
      ||| ((n.toUInt32 >>> 8).toUInt8.toNat <<< 8)
      ||| ((n.toUInt32 >>> 16).toUInt8.toNat <<< 16)
      ||| ((n.toUInt32 >>> 24).toUInt8.toNat <<< 24)
      ||| ((1 : UInt8).toNat <<< 32)
      ||| ((0 : UInt8).toNat <<< 40)
      ||| ((0 : UInt8).toNat <<< 48)
      ||| ((0 : UInt8).toNat <<< 56) = leafP5N n
  rw [hb8, hb9, hb10, hb11]
  unfold leafP5N
  change (n % 256) ||| (((n >>> 8) % 256) <<< 8) ||| 0 ||| 0 ||| (1 <<< 32) ||| 0 ||| 0 ||| 0 =
    (n % 256) ||| (((n >>> 8) % 256) <<< 8) ||| (1 <<< 32)
  simp only [Nat.or_zero]

private theorem leafInitD8_eq (n : Nat) (hn : n ≤ 16384) :
    D8.ofDigest (Cryptix.CertiBlake2b.initState512
      (Cryptix.B2M16.leafSalt 0 n.toUInt32 true)
      Cryptix.CertiBlake2b.DomainTag.ixB2mLeaf.personal) = leafInitD8 n := by
  unfold D8.ofDigest Cryptix.CertiBlake2b.initState512 Cryptix.CertiBlake2b.initState leafInitD8
  dsimp only
  rw [letN_eq, ← hleafW0N, ← hiv1N, ← hiv2N, ← hiv3N, ← hleafW6N, ← hleafW7N,
    UInt64.toNat_xor, UInt64.toNat_xor, leafSalt_word64_0, leafSalt_word64_8 n hn,
    ← hiv4N, ← hiv5N, Nat.xor_zero]

private def word64BytesN (w : Nat) : List UInt8 :=
  [UInt8.ofNat (w % 256),
   UInt8.ofNat ((w >>> 8) % 256),
   UInt8.ofNat ((w >>> 16) % 256),
   UInt8.ofNat ((w >>> 24) % 256),
   UInt8.ofNat ((w >>> 32) % 256),
   UInt8.ofNat ((w >>> 40) % 256),
   UInt8.ofNat ((w >>> 48) % 256),
   UInt8.ofNat ((w >>> 56) % 256)]

private def D8.toBytesList (d : D8) : List UInt8 :=
  D8.casesOn (motive := fun _ => List UInt8) d fun w0 w1 w2 w3 w4 w5 w6 w7 =>
    word64BytesN w0 ++ word64BytesN w1 ++ word64BytesN w2 ++ word64BytesN w3 ++
    word64BytesN w4 ++ word64BytesN w5 ++ word64BytesN w6 ++ word64BytesN w7

private theorem pushWord64_data_toList (acc : ByteArray) (w : UInt64) :
    (Cryptix.CertiBlake2b.pushWord64 acc w).data.toList =
      acc.data.toList ++ word64BytesN w.toNat := by
  have hb : ∀ (k : Nat), k < 64 →
      (w >>> UInt64.ofNat k).toUInt8 = UInt8.ofNat ((w.toNat >>> k) % 256) := by
    intro k hk
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt8.toNat_ofNat']
    have hkm : (UInt64.ofNat k).toNat % 64 = k := by
      rw [UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hkm]
    change (w.toNat >>> k) % 256 = (w.toNat >>> k) % 256 % 256
    rw [Nat.mod_mod]
  have hb0 : w.toUInt8 = UInt8.ofNat (w.toNat % 256) := by
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt8.toNat_ofNat']
    change w.toNat % 256 = w.toNat % 256 % 256
    rw [Nat.mod_mod]
  have hb8 : (w >>> 8).toUInt8 = UInt8.ofNat ((w.toNat >>> 8) % 256) := hb 8 (by omega)
  have hb16 : (w >>> 16).toUInt8 = UInt8.ofNat ((w.toNat >>> 16) % 256) := hb 16 (by omega)
  have hb24 : (w >>> 24).toUInt8 = UInt8.ofNat ((w.toNat >>> 24) % 256) := hb 24 (by omega)
  have hb32 : (w >>> 32).toUInt8 = UInt8.ofNat ((w.toNat >>> 32) % 256) := hb 32 (by omega)
  have hb40 : (w >>> 40).toUInt8 = UInt8.ofNat ((w.toNat >>> 40) % 256) := hb 40 (by omega)
  have hb48 : (w >>> 48).toUInt8 = UInt8.ofNat ((w.toNat >>> 48) % 256) := hb 48 (by omega)
  have hb56 : (w >>> 56).toUInt8 = UInt8.ofNat ((w.toNat >>> 56) % 256) := hb 56 (by omega)
  simp only [Cryptix.CertiBlake2b.pushWord64, word64BytesN, ByteArray.push,
    Array.toList_push, List.append_assoc, List.cons_append, List.nil_append,
    hb0, hb8, hb16, hb24, hb32, hb40, hb48, hb56]

private theorem D8.toBytesList_ofDigest (d : Cryptix.CertiBlake2b.Digest64) :
    d.toBytes = ⟨(D8.ofDigest d).toBytesList.toArray⟩ := by
  have hl : d.toBytes.data.toList = (D8.ofDigest d).toBytesList := by
    unfold Cryptix.CertiBlake2b.Digest64.toBytes D8.ofDigest D8.toBytesList
    simp only [List.foldl_cons, List.foldl_nil, pushWord64_data_toList]
    have hemp : (ByteArray.emptyWithCapacity 64).data.toList = [] := rfl
    rw [hemp, List.nil_append]
  cases h : d.toBytes with
  | mk arr =>
    rw [h] at hl
    dsimp only at hl
    rw [← hl, Array.toArray_toList]

private theorem chunkCount_of_le {n : Nat} (h : n ≤ 16384) :
    Cryptix.B2M16.chunkCount n = 1 := by
  unfold Cryptix.B2M16.chunkCount Cryptix.B2M16.chunkSize
  split <;> omega

private theorem chunkLen_zero_of_le {n : Nat} (h : n ≤ 16384) :
    Cryptix.B2M16.chunkLen n 0 = n := by
  unfold Cryptix.B2M16.chunkLen Cryptix.B2M16.chunkSize
  split
  · omega
  · dsimp only
    split
    · omega
    · split <;> omega

private theorem root_of_le_chunkSize (bytes : ByteArray) (h : bytes.size ≤ 16384) :
    Cryptix.B2M16.root bytes = Cryptix.B2M16.hashLeaf bytes 0 true := by
  unfold Cryptix.B2M16.root Cryptix.B2M16.hashAndOutboard
  rw [chunkCount_of_le h]
  unfold Cryptix.B2M16.hashSubtree
  simp only [Nat.le_refl, ↓reduceIte, Nat.zero_mul, Nat.zero_add,
    chunkLen_zero_of_le h, ByteArray.extract_zero_size]
  rfl

private def hashSingleChunkN (bs : List UInt8) : D8 :=
  bindD8 (leafInitD8 bs.length) fun h0 =>
    hashWithInitN h0 bs

def checkHashChunks (chunks : List (List UInt8)) (addrBytes : List UInt8) : Bool :=
  let bs := chunks.flatten
  decide (bs.length ≤ 16384) &&
  ((hashSingleChunkN bs).toBytesList == addrBytes)

theorem admissionHash_of_checkHashChunks {chunks : List (List UInt8)} {addrBytes : List UInt8}
    (h : checkHashChunks chunks addrBytes = true) :
    Address.admissionHash ⟨chunks.flatten.toArray⟩ = mkAddr addrBytes := by
  simp only [checkHashChunks, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hle, hbytes⟩ := h
  change (⟨(Cryptix.B2M16.root ⟨chunks.flatten.toArray⟩).toBytes⟩ : _root_.Address) = mkAddr addrBytes
  rw [root_of_le_chunkSize ⟨chunks.flatten.toArray⟩ (by simpa [ByteArray.size] using hle)]
  unfold Cryptix.B2M16.hashLeaf Cryptix.CertiBlake2b.hashWithSaltPersonal
  rw [D8.toBytesList_ofDigest]
  have hdig : D8.ofDigest
      (Cryptix.CertiBlake2b.hashWithInit
        (Cryptix.CertiBlake2b.initState512
          (Cryptix.B2M16.leafSalt 0 (ByteArray.mk chunks.flatten.toArray).size.toUInt32 true)
          Cryptix.CertiBlake2b.DomainTag.ixB2mLeaf.personal)
        ⟨chunks.flatten.toArray⟩) = hashSingleChunkN chunks.flatten := by
    unfold hashSingleChunkN
    rw [bindD8_eq, ← hashWithInitN_spec _ chunks.flatten (by unfold mod64; omega)]
    have hsz : (ByteArray.mk chunks.flatten.toArray).size = chunks.flatten.length := by
      simp [ByteArray.size]
    rw [hsz, leafInitD8_eq chunks.flatten.length hle]
  rw [hdig, hbytes]
  rfl

/-! ## Proof-free structural `wireWF` checker (`validConstantFast`) -/

private def checkUnivFast : Ixon.Univ → Option Nat
  | .zero => some 0
  | .var _ => some 0
  | .succ inner =>
    match checkUnivFast inner with
    | some cnt => if decide (1 + cnt < UInt64.size) then some (1 + cnt) else none
    | none => none
  | .max l r =>
    match checkUnivFast l, checkUnivFast r with
    | some _, some _ => some 0
    | _, _ => none
  | .imax l r =>
    match checkUnivFast l, checkUnivFast r with
    | some _, some _ => some 0
    | _, _ => none

private theorem checkUnivFast_spec :
    ∀ (u : Ixon.Univ) {cnt : Nat}, checkUnivFast u = some cnt → cnt = u.succCountNat ∧ u.wireWF
  | .zero, _, h => by injection h with hc; subst hc; exact ⟨rfl, trivial⟩
  | .var _, _, h => by injection h with hc; subst hc; exact ⟨rfl, trivial⟩
  | .succ inner, cnt, h => by
    unfold checkUnivFast at h
    cases hi : checkUnivFast inner with
    | none => rw [hi] at h; cases h
    | some ic =>
      rw [hi] at h; dsimp only at h
      by_cases hlt : 1 + ic < UInt64.size
      · rw [decide_eq_true hlt] at h
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        obtain ⟨heq, hwf⟩ := checkUnivFast_spec inner hi
        subst heq
        exact ⟨rfl, hlt, hwf⟩
      · rw [decide_eq_false hlt] at h
        simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  | .max l r, cnt, h => by
    unfold checkUnivFast at h
    cases hl : checkUnivFast l with
    | none => rw [hl] at h; cases h
    | some _ =>
      cases hr : checkUnivFast r with
      | none => rw [hl, hr] at h; cases h
      | some _ =>
        rw [hl, hr] at h
        injection h with hc; subst hc
        exact ⟨rfl, (checkUnivFast_spec l hl).2, (checkUnivFast_spec r hr).2⟩
  | .imax l r, cnt, h => by
    unfold checkUnivFast at h
    cases hl : checkUnivFast l with
    | none => rw [hl] at h; cases h
    | some _ =>
      cases hr : checkUnivFast r with
      | none => rw [hl, hr] at h; cases h
      | some _ =>
        rw [hl, hr] at h
        injection h with hc; subst hc
        exact ⟨rfl, (checkUnivFast_spec l hl).2, (checkUnivFast_spec r hr).2⟩

private inductive ECounts where
  | mk : Nat → Nat → Nat → ECounts

private def checkExprFast : Ixon.Expr → Option ECounts
  | .sort _ | .var _ | .str _ | .nat _ | .share _ => some (.mk 0 0 0)
  | .ref _ idxs | .recur _ idxs =>
    if decide (idxs.size < UInt64.size) then some (.mk 0 0 0) else none
  | .prj _ _ val =>
    match checkExprFast val with
    | some _ => some (.mk 0 0 0)
    | none => none
  | .app f arg =>
    match checkExprFast f, checkExprFast arg with
    | some (.mk apps _ _), some _ =>
      if decide (apps + 1 < UInt64.size) then some (.mk (apps + 1) 0 0) else none
    | _, _ => none
  | .lam ty body =>
    match checkExprFast ty, checkExprFast body with
    | some _, some (.mk _ lams _) =>
      if decide (lams + 1 < UInt64.size) then some (.mk 0 (lams + 1) 0) else none
    | _, _ => none
  | .all ty body =>
    match checkExprFast ty, checkExprFast body with
    | some _, some (.mk _ _ alls) =>
      if decide (alls + 1 < UInt64.size) then some (.mk 0 0 (alls + 1)) else none
    | _, _ => none
  | .letE _ _ ty val body =>
    match checkExprFast ty, checkExprFast val, checkExprFast body with
    | some _, some _, some _ => some (.mk 0 0 0)
    | _, _, _ => none

private theorem checkExprFast_spec :
    ∀ (e : Ixon.Expr) {a l q : Nat},
      checkExprFast e = some (.mk a l q) →
      a = e.appCount ∧ l = e.lamCount ∧ q = e.allCount ∧ e.wireWF
  | .sort _, _, _, _, h => by injection h with hk; injection hk with h1 h2 h3; subst h1 h2 h3; exact ⟨rfl, rfl, rfl, trivial⟩
  | .var _, _, _, _, h => by injection h with hk; injection hk with h1 h2 h3; subst h1 h2 h3; exact ⟨rfl, rfl, rfl, trivial⟩
  | .str _, _, _, _, h => by injection h with hk; injection hk with h1 h2 h3; subst h1 h2 h3; exact ⟨rfl, rfl, rfl, trivial⟩
  | .nat _, _, _, _, h => by injection h with hk; injection hk with h1 h2 h3; subst h1 h2 h3; exact ⟨rfl, rfl, rfl, trivial⟩
  | .share _, _, _, _, h => by injection h with hk; injection hk with h1 h2 h3; subst h1 h2 h3; exact ⟨rfl, rfl, rfl, trivial⟩
  | .ref _ idxs, _, _, _, h => by
    unfold checkExprFast at h
    by_cases hlt : idxs.size < UInt64.size
    · rw [decide_eq_true hlt] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      injection h with h1 h2 h3; subst h1 h2 h3
      exact ⟨rfl, rfl, rfl, hlt⟩
    · rw [decide_eq_false hlt] at h
      simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  | .recur _ idxs, _, _, _, h => by
    unfold checkExprFast at h
    by_cases hlt : idxs.size < UInt64.size
    · rw [decide_eq_true hlt] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      injection h with h1 h2 h3; subst h1 h2 h3
      exact ⟨rfl, rfl, rfl, hlt⟩
    · rw [decide_eq_false hlt] at h
      simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  | .prj _ _ val, _, _, _, h => by
    unfold checkExprFast at h
    cases hv : checkExprFast val with
    | none => rw [hv] at h; cases h
    | some c =>
      cases c; rw [hv] at h; dsimp only at h
      injection h with hk; injection hk with h1 h2 h3; subst h1 h2 h3
      exact ⟨rfl, rfl, rfl, (checkExprFast_spec val hv).2.2.2⟩
  | .app f arg, _, _, _, h => by
    unfold checkExprFast at h
    cases hf : checkExprFast f with
    | none => rw [hf] at h; cases h
    | some cf =>
      rcases cf with ⟨apps, _, _⟩
      cases ha : checkExprFast arg with
      | none => rw [hf, ha] at h; cases h
      | some ca =>
        cases ca; rw [hf, ha] at h; dsimp only at h
        by_cases hlt : apps + 1 < UInt64.size
        · rw [decide_eq_true hlt] at h
          simp only [↓reduceIte, Option.some.injEq] at h
          injection h with h1 h2 h3; subst h1 h2 h3
          obtain ⟨hae, _, _, hwff⟩ := checkExprFast_spec f hf
          subst hae
          exact ⟨rfl, rfl, rfl, hwff, (checkExprFast_spec arg ha).2.2.2, hlt⟩
        · rw [decide_eq_false hlt] at h
          simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  | .lam ty body, _, _, _, h => by
    unfold checkExprFast at h
    cases ht : checkExprFast ty with
    | none => rw [ht] at h; cases h
    | some ct =>
      cases ct
      cases hb : checkExprFast body with
      | none => rw [ht, hb] at h; cases h
      | some cb =>
        rcases cb with ⟨_, lams, _⟩; rw [ht, hb] at h; dsimp only at h
        by_cases hlt : lams + 1 < UInt64.size
        · rw [decide_eq_true hlt] at h
          simp only [↓reduceIte, Option.some.injEq] at h
          injection h with h1 h2 h3; subst h1 h2 h3
          obtain ⟨_, hle, _, hwfb⟩ := checkExprFast_spec body hb
          subst hle
          exact ⟨rfl, rfl, rfl, (checkExprFast_spec ty ht).2.2.2, hwfb, hlt⟩
        · rw [decide_eq_false hlt] at h
          simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  | .all ty body, _, _, _, h => by
    unfold checkExprFast at h
    cases ht : checkExprFast ty with
    | none => rw [ht] at h; cases h
    | some ct =>
      cases ct
      cases hb : checkExprFast body with
      | none => rw [ht, hb] at h; cases h
      | some cb =>
        rcases cb with ⟨_, _, alls⟩; rw [ht, hb] at h; dsimp only at h
        by_cases hlt : alls + 1 < UInt64.size
        · rw [decide_eq_true hlt] at h
          simp only [↓reduceIte, Option.some.injEq] at h
          injection h with h1 h2 h3; subst h1 h2 h3
          obtain ⟨_, _, hqe, hwfb⟩ := checkExprFast_spec body hb
          subst hqe
          exact ⟨rfl, rfl, rfl, (checkExprFast_spec ty ht).2.2.2, hwfb, hlt⟩
        · rw [decide_eq_false hlt] at h
          simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  | .letE _ _ ty val body, _, _, _, h => by
    unfold checkExprFast at h
    cases ht : checkExprFast ty with
    | none => rw [ht] at h; cases h
    | some ct =>
      cases ct
      cases hv : checkExprFast val with
      | none => rw [ht, hv] at h; cases h
      | some cv =>
        cases cv
        cases hb : checkExprFast body with
        | none => rw [ht, hv, hb] at h; cases h
        | some cb =>
          cases cb; rw [ht, hv, hb] at h; dsimp only at h
          injection h with hk; injection hk with h1 h2 h3; subst h1 h2 h3
          exact ⟨rfl, rfl, rfl, (checkExprFast_spec ty ht).2.2.2,
            (checkExprFast_spec val hv).2.2.2, (checkExprFast_spec body hb).2.2.2⟩

private def validUnivFast (u : Ixon.Univ) : Bool := (checkUnivFast u).isSome
private def validExprFast (e : Ixon.Expr) : Bool := (checkExprFast e).isSome

private theorem validUnivFast_ok {u : Ixon.Univ} (h : validUnivFast u = true) : u.wireWF := by
  unfold validUnivFast at h
  cases hc : checkUnivFast u with
  | none => rw [hc] at h; cases h
  | some cnt => exact (checkUnivFast_spec u hc).2

private theorem validExprFast_ok {e : Ixon.Expr} (h : validExprFast e = true) : e.wireWF := by
  unfold validExprFast at h
  cases hc : checkExprFast e with
  | none => rw [hc] at h; cases h
  | some cnts => cases cnts; exact (checkExprFast_spec e hc).2.2.2

private def validArrayFast {α : Type} (values : Array α) (valid : α → Bool) : Bool :=
  decide (values.size < UInt64.size) && values.toList.all valid

private theorem validArrayFast_ok {α : Type} {values : Array α} {valid : α → Bool} {P : α → Prop}
    (hp : ∀ x, valid x = true → P x) (h : validArrayFast values valid = true) :
    values.size < UInt64.size ∧ ∀ x ∈ values, P x := by
  simp only [validArrayFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, fun x hx => hp x (h.2 x (Array.mem_toList_iff.mpr hx))⟩

private def validDefFast (d : Ixon.Definition) : Bool :=
  validExprFast d.typ && validExprFast d.value

private def validRecFast (r : Ixon.Recursor) : Bool :=
  validExprFast r.typ && validArrayFast r.rules (fun rule => validExprFast rule.rhs)

private def validIndFast (i : Ixon.Inductive) : Bool :=
  validExprFast i.typ && validArrayFast i.ctors (fun ctor => validExprFast ctor.typ)

private def validMutFast : Ixon.MutConst → Bool
  | .defn d => validDefFast d
  | .indc i => validIndFast i
  | .recr r => validRecFast r

private def validInfoFast : Ixon.ConstantInfo → Bool
  | .defn d => validDefFast d
  | .recr r => validRecFast r
  | .axio a => validExprFast a.typ
  | .quot q => validExprFast q.typ
  | .cPrj p => p.block.hash.size == 64
  | .rPrj p => p.block.hash.size == 64
  | .iPrj p => p.block.hash.size == 64
  | .dPrj p => p.block.hash.size == 64
  | .muts ms => validArrayFast ms validMutFast

private def validBinderNodeFast : Ixon.BinderNode → Bool
  | .ifAllZero params _ => decide (params.size < UInt64.size)
  | _ => true

private def validBinderBlockFast (b : Ixon.BinderBlock) : Bool :=
  validArrayFast b.nodes validBinderNodeFast

private def validConstantFast (c : Ixon.Constant) : Bool :=
  validInfoFast c.info &&
  validArrayFast c.sharing validExprFast &&
  validArrayFast c.refs (fun a => a.hash.size == 64) &&
  validArrayFast c.univs validUnivFast &&
  validArrayFast c.binders validBinderBlockFast

private theorem validMutFast_ok : ∀ {m : Ixon.MutConst}, validMutFast m = true → m.wireWF
  | .defn d, h => by
    simp only [validMutFast, validDefFast, Bool.and_eq_true] at h
    exact ⟨validExprFast_ok h.1, validExprFast_ok h.2⟩
  | .indc i, h => by
    simp only [validMutFast, validIndFast, Bool.and_eq_true] at h
    obtain ⟨hsz, hct⟩ := validArrayFast_ok (fun c hc => validExprFast_ok hc) h.2
    exact ⟨validExprFast_ok h.1, hsz, hct⟩
  | .recr r, h => by
    simp only [validMutFast, validRecFast, Bool.and_eq_true] at h
    obtain ⟨hsz, hrl⟩ := validArrayFast_ok (fun rl hr => validExprFast_ok hr) h.2
    exact ⟨validExprFast_ok h.1, hsz, hrl⟩

private theorem validInfoFast_ok :
    ∀ {ci : Ixon.ConstantInfo}, validInfoFast ci = true → Ixon.ConstantInfo.wireWF ci
  | .defn d, h => validMutFast_ok (m := .defn d) h
  | .recr r, h => validMutFast_ok (m := .recr r) h
  | .axio a, h => validExprFast_ok h
  | .quot q, h => validExprFast_ok h
  | .cPrj p, h => beq_iff_eq.mp h
  | .rPrj p, h => beq_iff_eq.mp h
  | .iPrj p, h => beq_iff_eq.mp h
  | .dPrj p, h => beq_iff_eq.mp h
  | .muts ms, h => validArrayFast_ok (fun _ hm => validMutFast_ok hm) h

private theorem validConstantFast_ok {c : Ixon.Constant} (h : validConstantFast c = true) :
    Ixon.Constant.wireWF c := by
  simp only [validConstantFast, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hinfo, hsh⟩, hrefs⟩, hunivs⟩, hbind⟩ := h
  obtain ⟨hsh_sz, hsh_wf⟩ := validArrayFast_ok (fun _ he => validExprFast_ok he) hsh
  obtain ⟨hrefs_sz, hrefs_wf⟩ := validArrayFast_ok (fun _ ha => beq_iff_eq.mp ha) hrefs
  obtain ⟨hunivs_sz, hunivs_wf⟩ := validArrayFast_ok (fun _ hu => validUnivFast_ok hu) hunivs
  obtain ⟨hbind_sz, hbind_wf⟩ := validArrayFast_ok (P := Ixon.BinderBlock.wireWF)
    (fun b hb => validArrayFast_ok (P := Ixon.BinderNode.wireWF)
      (fun n hn => by cases n <;> simp_all [validBinderNodeFast, Ixon.BinderNode.wireWF]) hb)
    hbind
  exact ⟨validInfoFast_ok hinfo, hsh_sz, hsh_wf, hrefs_sz, hrefs_wf, hunivs_sz, hunivs_wf,
    hbind_sz, hbind_wf⟩

/-! ## Fuel-indexed pure Ixon serializer (`encConstantFuel`) -/

private def EncodesTo (m : Ixon.PutM Unit) (k out : List UInt8) : Prop :=
  ∀ s : ByteArray, (m.run s).2.data.toList ++ k = s.data.toList ++ out

private theorem EncodesTo.pure {k : List UInt8} : EncodesTo (Pure.pure ()) k k := fun _ => rfl

private theorem EncodesTo.bindUnit {m₁ m₂ : Ixon.PutM Unit} {k mid out : List UInt8}
    (h₁ : EncodesTo m₁ mid out) (h₂ : EncodesTo m₂ k mid) :
    EncodesTo (m₁ >>= fun _ => m₂) k out := by
  intro s
  change (m₂.run (m₁.run s).2).2.data.toList ++ k = s.data.toList ++ out
  rw [h₂, h₁]

private theorem EncodesTo.seqRight {m₁ m₂ : Ixon.PutM Unit} {k mid out : List UInt8}
    (h₁ : EncodesTo m₁ mid out) (h₂ : EncodesTo m₂ k mid) :
    EncodesTo (m₁ *> m₂) k out := by
  rw [seqRight_eq_bind]
  exact EncodesTo.bindUnit h₁ h₂

private theorem EncodesTo.putU8 (x : UInt8) (k : List UInt8) :
    EncodesTo (Ixon.putU8 x) k (x :: k) := by
  intro s
  have hp : ((Ixon.putU8 x).run s).2 = s.push x := rfl
  rw [hp]
  cases s with
  | mk arr =>
    have hd : (ByteArray.mk arr).push x = ByteArray.mk (arr.push x) := rfl
    rw [hd]; dsimp only
    rw [Array.toList_push, List.append_assoc]; rfl

private theorem EncodesTo.putBytes (b : ByteArray) (k : List UInt8) :
    EncodesTo (Ixon.putBytes b) k (b.data.toList ++ k) := by
  intro s
  have hw := Ixon.Verify.Codec.ConstantTables.putBytes_writes b s
  change ((), ((Ixon.putBytes b).run s).2) = ((), s ++ b) at hw
  injection hw with _ h2
  rw [h2, ByteArray.data_append, Array.toList_append, List.append_assoc]

private def encList {α : Type} (enc : α → List UInt8 → List UInt8) :
    List α → List UInt8 → List UInt8
  | [], k => k
  | x :: xs, k => enc x (encList enc xs k)

private theorem encList_spec {α : Type} {putm : α → Ixon.PutM Unit}
    {enc : α → List UInt8 → List UInt8}
    (h : ∀ x k, EncodesTo (putm x) k (enc x k)) :
    ∀ (xs : List α) (k : List UInt8),
      EncodesTo (Ixon.Verify.Codec.ConstantTables.putMany putm xs) k (encList enc xs k)
  | [], _ => EncodesTo.pure
  | x :: xs, k => by
    unfold Ixon.Verify.Codec.ConstantTables.putMany
    rw [List.foldlM_cons]
    exact EncodesTo.bindUnit (h x _) (encList_spec h xs k)

private theorem forArray_encList_spec {α : Type} {putm : α → Ixon.PutM Unit}
    {enc : α → List UInt8 → List UInt8} {arr : Array α} {k : List UInt8}
    (h : ∀ x k, EncodesTo (putm x) k (enc x k)) :
    EncodesTo (do for x in arr do putm x) k (encList enc arr.toList k) := by
  rw [Ixon.Verify.Codec.ConstantTables.arrayPut_eq_putMany]
  exact encList_spec h arr.toList k

private def encManyOpt {α : Type} (enc : α → List UInt8 → Option (List UInt8)) :
    List α → List UInt8 → Option (List UInt8)
  | [], k => some k
  | x :: xs, k =>
    match encManyOpt enc xs k with
    | some mid => enc x mid
    | none => none

private theorem encManyOpt_spec {α : Type} {putm : α → Ixon.PutM Unit}
    {enc : α → List UInt8 → Option (List UInt8)}
    (h : ∀ x k out, enc x k = some out → EncodesTo (putm x) k out) :
    ∀ (xs : List α) {k out : List UInt8},
      encManyOpt enc xs k = some out →
      EncodesTo (Ixon.Verify.Codec.ConstantTables.putMany putm xs) k out
  | [], _, _, hok => by injection hok with hk; subst hk; exact EncodesTo.pure
  | x :: xs, k, out, hok => by
    unfold encManyOpt at hok
    cases hm : encManyOpt enc xs k with
    | none => rw [hm] at hok; cases hok
    | some mid =>
      rw [hm] at hok
      unfold Ixon.Verify.Codec.ConstantTables.putMany
      rw [List.foldlM_cons]
      exact EncodesTo.bindUnit (h x mid out hok) (encManyOpt_spec h xs hm)

private theorem forArray_encManyOpt_spec {α : Type} {putm : α → Ixon.PutM Unit}
    {enc : α → List UInt8 → Option (List UInt8)} {arr : Array α} {k out : List UInt8}
    (h : ∀ x k out, enc x k = some out → EncodesTo (putm x) k out)
    (hok : encManyOpt enc arr.toList k = some out) :
    EncodesTo (do for x in arr do putm x) k out := by
  rw [Ixon.Verify.Codec.ConstantTables.arrayPut_eq_putMany]
  exact encManyOpt_spec h arr.toList hok

private theorem listPut_eq_putMany {α : Type} (putm : α → Ixon.PutM Unit) (xs : List α) :
    (do for x in xs do putm x) = Ixon.Verify.Codec.ConstantTables.putMany putm xs := by
  simp [Ixon.Verify.Codec.ConstantTables.putMany]

private theorem forList_bind_encManyOpt_spec {α : Type} {putm : α → Ixon.PutM Unit}
    {enc : α → List UInt8 → Option (List UInt8)} {xs : List α} {next : Ixon.PutM Unit}
    {k mid out : List UInt8}
    (h : ∀ x k out, enc x k = some out → EncodesTo (putm x) k out)
    (hok : encManyOpt enc xs mid = some out)
    (hnext : EncodesTo next k mid) :
    EncodesTo (do
      for x in xs do putm x
      next) k out := by
  have heq :
      (do
        for x in xs do putm x
        next) =
      (Ixon.Verify.Codec.ConstantTables.putMany putm xs >>= fun _ => next) := by
    simp [Ixon.Verify.Codec.ConstantTables.putMany]
  rw [heq]
  exact EncodesTo.bindUnit (encManyOpt_spec h xs hok) hnext

private theorem forArray_bind_encList_spec {α : Type} {putm : α → Ixon.PutM Unit}
    {enc : α → List UInt8 → List UInt8} {arr : Array α} {next : Ixon.PutM Unit}
    {k mid : List UInt8}
    (h : ∀ x k, EncodesTo (putm x) k (enc x k))
    (hnext : EncodesTo next k mid) :
    EncodesTo (do
      for x in arr do putm x
      next) k (encList enc arr.toList mid) := by
  have heq :
      (do
        for x in arr do putm x
        next) =
      (Ixon.Verify.Codec.ConstantTables.putMany putm arr.toList >>= fun _ => next) := by
    rw [← Array.forIn_toList]
    simp [Ixon.Verify.Codec.ConstantTables.putMany]
  rw [heq]
  exact EncodesTo.bindUnit (encList_spec h arr.toList mid) hnext

private theorem forArray_bind_encManyOpt_spec {α : Type} {putm : α → Ixon.PutM Unit}
    {enc : α → List UInt8 → Option (List UInt8)} {arr : Array α} {next : Ixon.PutM Unit}
    {k mid out : List UInt8}
    (h : ∀ x k out, enc x k = some out → EncodesTo (putm x) k out)
    (hok : encManyOpt enc arr.toList mid = some out)
    (hnext : EncodesTo next k mid) :
    EncodesTo (do
      for x in arr do putm x
      next) k out := by
  have heq :
      (do
        for x in arr do putm x
        next) =
      (Ixon.Verify.Codec.ConstantTables.putMany putm arr.toList >>= fun _ => next) := by
    rw [← Array.forIn_toList]
    simp [Ixon.Verify.Codec.ConstantTables.putMany]
  rw [heq]
  exact EncodesTo.bindUnit (encManyOpt_spec h arr.toList hok) hnext

private def encU64TrimmedLEAux (x : UInt64) : Nat → List UInt8 → List UInt8
  | 0, k => k
  | len + 1, k => x.toUInt8 :: encU64TrimmedLEAux (x >>> 8) len k

private theorem encU64TrimmedLEAux_spec (x : UInt64) :
    ∀ (len : Nat) (k : List UInt8),
      EncodesTo (Ixon.putU64TrimmedLEAux x len) k (encU64TrimmedLEAux x len k)
  | 0, _ => EncodesTo.pure
  | len + 1, k =>
    EncodesTo.bindUnit (EncodesTo.putU8 x.toUInt8 _) (encU64TrimmedLEAux_spec (x >>> 8) len k)

private def tagNEnd1Fast (f : Nat) : Nat := 2 ^ (8 - f - 1)
private def tagNEnd2Fast (f : Nat) : Nat := tagNEnd1Fast f + 2 ^ (8 - f - 2 + 8)
private def tagNEnd3Fast (f : Nat) : Nat := tagNEnd2Fast f + 2 ^ 16
private def tagNEnd4Fast (f : Nat) : Nat := tagNEnd3Fast f + 2 ^ 24
private def tagNEnd5Fast (f : Nat) : Nat := tagNEnd4Fast f + 2 ^ 32
private def tagNHeaderFast (f : Nat) (flag : UInt8) (payload : Nat) : UInt8 :=
  (flag.toNat * 2 ^ (8 - f) + payload).toUInt8

private def encTagN (f : Nat) (flag : UInt8) (value : UInt64) (k : List UInt8) : List UInt8 :=
  let v := value.toNat
  let lead := 2 ^ (8 - f - 1)
  let mbit := 2 ^ (8 - f - 2)
  if v < tagNEnd1Fast f then
    tagNHeaderFast f flag v :: k
  else if v < tagNEnd2Fast f then
    tagNHeaderFast f flag (lead + (v - tagNEnd1Fast f) / 256) ::
      ((v - tagNEnd1Fast f) % 256).toUInt8 :: k
  else if v < tagNEnd3Fast f then
    tagNHeaderFast f flag (lead + mbit) ::
      encU64TrimmedLEAux (v - tagNEnd2Fast f).toUInt64 2 k
  else if v < tagNEnd4Fast f then
    tagNHeaderFast f flag (lead + mbit + 1) ::
      encU64TrimmedLEAux (v - tagNEnd3Fast f).toUInt64 3 k
  else if v < tagNEnd5Fast f then
    tagNHeaderFast f flag (lead + mbit + 2) ::
      encU64TrimmedLEAux (v - tagNEnd4Fast f).toUInt64 4 k
  else
    tagNHeaderFast f flag (lead + mbit + 3) ::
      encU64TrimmedLEAux (v - tagNEnd5Fast f).toUInt64 8 k

private theorem encTagN_spec (f : Nat) (flag : UInt8) (value : UInt64) (k : List UInt8) :
    EncodesTo (Ixon.putTagN f flag value) k (encTagN f flag value k) := by
  simp only [Ixon.putTagN, encTagN,
    Ixon.tagNEnd5, Ixon.tagNEnd4, Ixon.tagNEnd3, Ixon.tagNEnd2, Ixon.tagNEnd1, Ixon.tagNHeader,
    tagNEnd5Fast, tagNEnd4Fast, tagNEnd3Fast, tagNEnd2Fast, tagNEnd1Fast, tagNHeaderFast]
  by_cases h1 : value.toNat < 2 ^ (8 - f - 1)
  · simp only [h1, ↓reduceIte]; exact EncodesTo.putU8 _ _
  · simp only [h1, ↓reduceIte]
    by_cases h2 : value.toNat < 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2 + 8)
    · simp only [h2, ↓reduceIte]; exact EncodesTo.bindUnit (EncodesTo.putU8 _ _) (EncodesTo.putU8 _ _)
    · simp only [h2, ↓reduceIte]
      by_cases h3 : value.toNat < 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2 + 8) + 2 ^ 16
      · simp only [h3, ↓reduceIte]; exact EncodesTo.bindUnit (EncodesTo.putU8 _ _) (encU64TrimmedLEAux_spec _ 2 _)
      · simp only [h3, ↓reduceIte]
        by_cases h4 : value.toNat < 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2 + 8) + 2 ^ 16 + 2 ^ 24
        · simp only [h4, ↓reduceIte]; exact EncodesTo.bindUnit (EncodesTo.putU8 _ _) (encU64TrimmedLEAux_spec _ 3 _)
        · simp only [h4, ↓reduceIte]
          by_cases h5 : value.toNat < 2 ^ (8 - f - 1) + 2 ^ (8 - f - 2 + 8) + 2 ^ 16 + 2 ^ 24 + 2 ^ 32
          · simp only [h5, ↓reduceIte]; exact EncodesTo.bindUnit (EncodesTo.putU8 _ _) (encU64TrimmedLEAux_spec _ 4 _)
          · simp only [h5, ↓reduceIte]; exact EncodesTo.bindUnit (EncodesTo.putU8 _ _) (encU64TrimmedLEAux_spec _ 8 _)

private def encUnivSuccCountNatFast : Ixon.Univ → Nat
  | .succ inner => 1 + encUnivSuccCountNatFast inner
  | _ => 0

private theorem encUnivSuccCountNatFast_eq :
    ∀ (u : Ixon.Univ), encUnivSuccCountNatFast u = u.succCountNat
  | .zero | .var _ | .max _ _ | .imax _ _ => rfl
  | .succ inner => by
    simp only [encUnivSuccCountNatFast, Ixon.Univ.succCountNat, encUnivSuccCountNatFast_eq inner]

private def encUnivSuccBaseFast : Ixon.Univ → Ixon.Univ
  | .succ inner => encUnivSuccBaseFast inner
  | u => u

private theorem encUnivSuccBaseFast_eq :
    ∀ (u : Ixon.Univ), encUnivSuccBaseFast u = u.succBase
  | .zero | .var _ | .max _ _ | .imax _ _ => rfl
  | .succ inner => by
    simp only [encUnivSuccBaseFast, Ixon.Univ.succBase, encUnivSuccBaseFast_eq inner]

private def collectLamBindersFast : Ixon.Expr → List Ixon.Expr × Ixon.Expr
  | .lam ty body =>
    let (binders, base) := collectLamBindersFast body
    (ty :: binders, base)
  | e => ([], e)

private theorem collectLamBindersFast_eq :
    ∀ (e : Ixon.Expr), collectLamBindersFast e = e.collectLamBinders
  | .lam ty body => by
    simp only [collectLamBindersFast, Ixon.Expr.collectLamBinders, collectLamBindersFast_eq body]
  | .sort _ | .var _ | .ref _ _ | .recur _ _ | .prj _ _ _ | .str _ | .nat _
  | .app _ _ | .all _ _ | .letE _ _ _ _ _ | .share _ => rfl

private def collectAllBindersFast : Ixon.Expr → List Ixon.Expr × Ixon.Expr
  | .all ty body =>
    let (binders, base) := collectAllBindersFast body
    (ty :: binders, base)
  | e => ([], e)

private theorem collectAllBindersFast_eq :
    ∀ (e : Ixon.Expr), collectAllBindersFast e = e.collectAllBinders
  | .all ty body => by
    simp only [collectAllBindersFast, Ixon.Expr.collectAllBinders, collectAllBindersFast_eq body]
  | .sort _ | .var _ | .ref _ _ | .recur _ _ | .prj _ _ _ | .str _ | .nat _
  | .app _ _ | .lam _ _ | .letE _ _ _ _ _ | .share _ => rfl

private def collectAppArgsFast : Ixon.Expr → List Ixon.Expr × Ixon.Expr
  | .app f a =>
    let (args, base) := collectAppArgsFast f
    (args ++ [a], base)
  | e => ([], e)

private theorem collectAppArgsFast_eq :
    ∀ (e : Ixon.Expr), collectAppArgsFast e = e.collectAppArgs
  | .app f a => by
    simp only [collectAppArgsFast, Ixon.Expr.collectAppArgs, collectAppArgsFast_eq f]
  | .sort _ | .var _ | .ref _ _ | .recur _ _ | .prj _ _ _ | .str _ | .nat _
  | .lam _ _ | .all _ _ | .letE _ _ _ _ _ | .share _ => rfl

private def encUnivFuel : Nat → Ixon.Univ → List UInt8 → Option (List UInt8)
  | 0, _, _ => none
  | _ + 1, .zero, k => some (encTagN 2 0 0 k)
  | fuel + 1, u@(.succ _), k =>
    match encUnivFuel fuel (encUnivSuccBaseFast u) k with
    | some rest => some (encTagN 2 0 (encUnivSuccCountNatFast u).toUInt64 rest)
    | none => none
  | fuel + 1, .max a b, k =>
    match encUnivFuel fuel b k with
    | some rb =>
      match encUnivFuel fuel a rb with
      | some ra => some (encTagN 2 1 0 ra)
      | none => none
    | none => none
  | fuel + 1, .imax a b, k =>
    match encUnivFuel fuel b k with
    | some rb =>
      match encUnivFuel fuel a rb with
      | some ra => some (encTagN 2 2 0 ra)
      | none => none
    | none => none
  | _ + 1, .var idx, k => some (encTagN 2 3 idx k)

private theorem encUnivFuel_spec :
    ∀ (fuel : Nat) (u : Ixon.Univ) {k out : List UInt8},
      encUnivFuel fuel u k = some out → EncodesTo (Ixon.putUniv u) k out
  | 0, _, _, _, h => nomatch h
  | _ + 1, .zero, k, _, h => by
    injection h with ho; subst ho; rw [Ixon.putUniv]; exact encTagN_spec 2 0 0 k
  | fuel + 1, .succ inner, k, _, h => by
    unfold encUnivFuel at h
    rw [encUnivSuccBaseFast_eq, encUnivSuccCountNatFast_eq] at h
    cases hr : encUnivFuel fuel (Ixon.Univ.succ inner).succBase k with
    | none => rw [hr] at h; cases h
    | some rest =>
      rw [hr] at h; injection h with ho; subst ho
      rw [Ixon.putUniv]
      exact EncodesTo.bindUnit (encTagN_spec 2 0 _ rest) (encUnivFuel_spec fuel _ hr)
  | fuel + 1, .max a b, k, _, h => by
    unfold encUnivFuel at h
    cases hb : encUnivFuel fuel b k with
    | none => rw [hb] at h; cases h
    | some rb =>
      rw [hb] at h; dsimp only at h
      cases ha : encUnivFuel fuel a rb with
      | none => rw [ha] at h; cases h
      | some ra =>
        rw [ha] at h; injection h with ho; subst ho
        rw [Ixon.putUniv]
        exact EncodesTo.bindUnit (encTagN_spec 2 1 0 ra)
          (EncodesTo.bindUnit (encUnivFuel_spec fuel a ha) (encUnivFuel_spec fuel b hb))
  | fuel + 1, .imax a b, k, _, h => by
    unfold encUnivFuel at h
    cases hb : encUnivFuel fuel b k with
    | none => rw [hb] at h; cases h
    | some rb =>
      rw [hb] at h; dsimp only at h
      cases ha : encUnivFuel fuel a rb with
      | none => rw [ha] at h; cases h
      | some ra =>
        rw [ha] at h; injection h with ho; subst ho
        rw [Ixon.putUniv]
        exact EncodesTo.bindUnit (encTagN_spec 2 2 0 ra)
          (EncodesTo.bindUnit (encUnivFuel_spec fuel a ha) (encUnivFuel_spec fuel b hb))
  | _ + 1, .var idx, k, _, h => by
    injection h with ho; subst ho; rw [Ixon.putUniv]; exact encTagN_spec 2 3 idx k

private def encExprFuel : Nat → Ixon.Expr → List UInt8 → Option (List UInt8)
  | 0, _, _ => none
  | _ + 1, .sort idx, k => some (encTagN 4 0x0 idx k)
  | _ + 1, .var idx, k => some (encTagN 4 0x1 idx k)
  | _ + 1, .ref refIdx univIdxs, k =>
    some (encTagN 4 0x2 univIdxs.size.toUInt64
      (encTagN 0 0 refIdx (encList (encTagN 0 0) univIdxs.toList k)))
  | _ + 1, .recur recIdx univIdxs, k =>
    some (encTagN 4 0x3 univIdxs.size.toUInt64
      (encTagN 0 0 recIdx (encList (encTagN 0 0) univIdxs.toList k)))
  | fuel + 1, .prj typeRefIdx fieldIdx val, k =>
    match encExprFuel fuel val k with
    | some rv => some (encTagN 4 0x4 fieldIdx (encTagN 0 0 typeRefIdx rv))
    | none => none
  | _ + 1, .str refIdx, k => some (encTagN 4 0x5 refIdx k)
  | _ + 1, .nat refIdx, k => some (encTagN 4 0x6 refIdx k)
  | fuel + 1, e@(.app _ _), k =>
    let p := collectAppArgsFast e
    match encManyOpt (encExprFuel fuel) p.1 k with
    | some rargs =>
      match encExprFuel fuel p.2 rargs with
      | some rfn => some (encTagN 4 0x7 p.1.length.toUInt64 rfn)
      | none => none
    | none => none
  | fuel + 1, e@(.lam _ _), k =>
    let p := collectLamBindersFast e
    match encExprFuel fuel p.2 k with
    | some rbody =>
      match encManyOpt (encExprFuel fuel) p.1 rbody with
      | some rtys => some (encTagN 4 0x8 p.1.length.toUInt64 rtys)
      | none => none
    | none => none
  | fuel + 1, e@(.all _ _), k =>
    let p := collectAllBindersFast e
    match encExprFuel fuel p.2 k with
    | some rbody =>
      match encManyOpt (encExprFuel fuel) p.1 rbody with
      | some rtys => some (encTagN 4 0x9 p.1.length.toUInt64 rtys)
      | none => none
    | none => none
  | fuel + 1, .letE nonDep mode ty val body, k =>
    match encExprFuel fuel body k with
    | some rb =>
      match encExprFuel fuel val rb with
      | some rv =>
        match encExprFuel fuel ty rv with
        | some rt => some (encTagN 4 0xA (Ixon.LetMode.header nonDep mode) rt)
        | none => none
      | none => none
    | none => none
  | _ + 1, .share idx, k => some (encTagN 4 0xB idx k)

private theorem encExprFuel_spec :
    ∀ (fuel : Nat) (e : Ixon.Expr) {k out : List UInt8},
      encExprFuel fuel e k = some out → EncodesTo (Ixon.putExpr e) k out
  | 0, _, _, _, h => nomatch h
  | _ + 1, .sort idx, k, _, h => by
    injection h with ho; subst ho; rw [Ixon.putExpr]; exact encTagN_spec 4 0x0 idx k
  | _ + 1, .var idx, k, _, h => by
    injection h with ho; subst ho; rw [Ixon.putExpr]; exact encTagN_spec 4 0x1 idx k
  | _ + 1, .ref refIdx univIdxs, k, _, h => by
    injection h with ho; subst ho; rw [Ixon.putExpr]
    exact EncodesTo.bindUnit (encTagN_spec 4 0x2 _ _)
      (EncodesTo.bindUnit (encTagN_spec 0 0 refIdx _)
        (forArray_encList_spec (fun u ku => encTagN_spec 0 0 u ku)))
  | _ + 1, .recur recIdx univIdxs, k, _, h => by
    injection h with ho; subst ho; rw [Ixon.putExpr]
    exact EncodesTo.bindUnit (encTagN_spec 4 0x3 _ _)
      (EncodesTo.bindUnit (encTagN_spec 0 0 recIdx _)
        (forArray_encList_spec (fun u ku => encTagN_spec 0 0 u ku)))
  | fuel + 1, .prj typeRefIdx fieldIdx val, k, _, h => by
    unfold encExprFuel at h
    cases hv : encExprFuel fuel val k with
    | none => rw [hv] at h; cases h
    | some rv =>
      rw [hv] at h; injection h with ho; subst ho
      rw [Ixon.putExpr]
      exact EncodesTo.bindUnit (encTagN_spec 4 0x4 _ _)
        (EncodesTo.bindUnit (encTagN_spec 0 0 typeRefIdx _) (encExprFuel_spec fuel val hv))
  | _ + 1, .str refIdx, k, _, h => by
    injection h with ho; subst ho; rw [Ixon.putExpr]; exact encTagN_spec 4 0x5 refIdx k
  | _ + 1, .nat refIdx, k, _, h => by
    injection h with ho; subst ho; rw [Ixon.putExpr]; exact encTagN_spec 4 0x6 refIdx k
  | fuel + 1, .app f arg, k, _, h => by
    unfold encExprFuel at h; dsimp only at h
    rw [collectAppArgsFast_eq] at h
    cases ha : encManyOpt (encExprFuel fuel) (Ixon.Expr.app f arg).collectAppArgs.1 k with
    | none => rw [ha] at h; cases h
    | some rargs =>
      rw [ha] at h; dsimp only at h
      cases hf : encExprFuel fuel (Ixon.Expr.app f arg).collectAppArgs.2 rargs with
      | none => rw [hf] at h; cases h
      | some rfn =>
        rw [hf] at h; injection h with ho; subst ho
        rw [Ixon.putExpr, listPut_eq_putMany]
        exact EncodesTo.bindUnit (encTagN_spec 4 0x7 _ _)
          (EncodesTo.bindUnit (encExprFuel_spec fuel _ hf)
            (encManyOpt_spec (fun x _ _ hx => encExprFuel_spec fuel x hx) _ ha))
  | fuel + 1, .lam ty body, k, _, h => by
    unfold encExprFuel at h; dsimp only at h
    rw [collectLamBindersFast_eq] at h
    cases hb : encExprFuel fuel (Ixon.Expr.lam ty body).collectLamBinders.2 k with
    | none => rw [hb] at h; cases h
    | some rbody =>
      rw [hb] at h; dsimp only at h
      cases ht : encManyOpt (encExprFuel fuel) (Ixon.Expr.lam ty body).collectLamBinders.1 rbody with
      | none => rw [ht] at h; cases h
      | some rtys =>
        rw [ht] at h; injection h with ho; subst ho
        rw [Ixon.putExpr]
        exact EncodesTo.bindUnit (encTagN_spec 4 0x8 _ _)
          (forList_bind_encManyOpt_spec (fun x _ _ hx => encExprFuel_spec fuel x hx) ht
            (encExprFuel_spec fuel _ hb))
  | fuel + 1, .all ty body, k, _, h => by
    unfold encExprFuel at h; dsimp only at h
    rw [collectAllBindersFast_eq] at h
    cases hb : encExprFuel fuel (Ixon.Expr.all ty body).collectAllBinders.2 k with
    | none => rw [hb] at h; cases h
    | some rbody =>
      rw [hb] at h; dsimp only at h
      cases ht : encManyOpt (encExprFuel fuel) (Ixon.Expr.all ty body).collectAllBinders.1 rbody with
      | none => rw [ht] at h; cases h
      | some rtys =>
        rw [ht] at h; injection h with ho; subst ho
        rw [Ixon.putExpr]
        exact EncodesTo.bindUnit (encTagN_spec 4 0x9 _ _)
          (forList_bind_encManyOpt_spec (fun x _ _ hx => encExprFuel_spec fuel x hx) ht
            (encExprFuel_spec fuel _ hb))
  | fuel + 1, .letE nonDep mode ty val body, k, _, h => by
    unfold encExprFuel at h
    cases hb : encExprFuel fuel body k with
    | none => rw [hb] at h; cases h
    | some rb =>
      rw [hb] at h; dsimp only at h
      cases hv : encExprFuel fuel val rb with
      | none => rw [hv] at h; cases h
      | some rv =>
        rw [hv] at h; dsimp only at h
        cases ht : encExprFuel fuel ty rv with
        | none => rw [ht] at h; cases h
        | some rt =>
          rw [ht] at h; injection h with ho; subst ho
          rw [Ixon.putExpr]
          exact EncodesTo.bindUnit (encTagN_spec 4 0xA _ _)
            (EncodesTo.bindUnit (encExprFuel_spec fuel ty ht)
              (EncodesTo.bindUnit (encExprFuel_spec fuel val hv)
                (encExprFuel_spec fuel body hb)))
  | _ + 1, .share idx, k, _, h => by
    injection h with ho; subst ho; rw [Ixon.putExpr]; exact encTagN_spec 4 0xB idx k

private def encAddress (a : _root_.Address) (k : List UInt8) : List UInt8 :=
  a.hash.data.toList ++ k

private theorem encAddress_spec (a : _root_.Address) (k : List UInt8) :
    EncodesTo (Ixon.Serialize.put a) k (encAddress a k) :=
  EncodesTo.putBytes a.hash k

private def packDefKindSafetyFast (kind : Ix.DefKind) (safety : Ix.DefinitionSafety) : UInt8 :=
  let k : UInt8 := match kind with | .defn => 0 | .opaq => 1 | .thm => 2
  let s : UInt8 := match safety with | .unsaf => 0 | .safe => 1 | .part => 2
  (k <<< 2) ||| s

private def packDefinitionFlagsFast (d : Ixon.Definition) : UInt8 :=
  packDefKindSafetyFast d.kind d.safety ||| (d.asserts.toCode <<< 4)

private theorem packDefinitionFlagsFast_eq (d : Ixon.Definition) :
    packDefinitionFlagsFast d = Ixon.packDefinitionFlags d := by
  rcases d with ⟨kind, safety, asserts, lvls, typ, value⟩
  cases kind <;> cases safety <;>
    simp [packDefinitionFlagsFast, packDefKindSafetyFast, Ixon.packDefinitionFlags, Ixon.packDefKindSafety]

private def defAssertsExtFast (a : Ixon.DefAsserts) : List UInt8 :=
  if a.extCode != 0 then [a.extCode] else []

private theorem defAssertsExtFast_spec (a : Ixon.DefAsserts) (k : List UInt8) :
    EncodesTo (Ixon.putDefAssertsExt a) k (defAssertsExtFast a ++ k) := by
  unfold Ixon.putDefAssertsExt defAssertsExtFast
  split
  · exact EncodesTo.putU8 _ _
  · exact EncodesTo.pure

private def encDefFuel (fuel : Nat) (d : Ixon.Definition) (k : List UInt8) : Option (List UInt8) :=
  match encExprFuel fuel d.value k with
  | some rv =>
    match encExprFuel fuel d.typ rv with
    | some rt => some (packDefinitionFlagsFast d :: (defAssertsExtFast d.asserts ++ encTagN 0 0 d.lvls rt))
    | none => none
  | none => none

private theorem encDefFuel_spec (fuel : Nat) (d : Ixon.Definition) {k out : List UInt8}
    (h : encDefFuel fuel d k = some out) :
    EncodesTo (Ixon.putDefinition d) k out := by
  unfold encDefFuel at h
  cases hv : encExprFuel fuel d.value k with
  | none => rw [hv] at h; cases h
  | some rv =>
    rw [hv] at h; dsimp only at h
    cases ht : encExprFuel fuel d.typ rv with
    | none => rw [ht] at h; cases h
    | some rt =>
      rw [ht] at h; injection h with ho; subst ho
      rw [packDefinitionFlagsFast_eq]
      exact EncodesTo.bindUnit (EncodesTo.putU8 _ _)
        (EncodesTo.bindUnit (defAssertsExtFast_spec d.asserts _)
          (EncodesTo.bindUnit (encTagN_spec 0 0 d.lvls _)
            (EncodesTo.bindUnit (encExprFuel_spec fuel d.typ ht) (encExprFuel_spec fuel d.value hv))))

private def encRecRuleFuel (fuel : Nat) (r : Ixon.RecursorRule) (k : List UInt8) : Option (List UInt8) :=
  match encExprFuel fuel r.rhs k with
  | some rr => some (encTagN 0 0 r.fields rr)
  | none => none

private theorem encRecRuleFuel_spec (fuel : Nat) (r : Ixon.RecursorRule) {k out : List UInt8}
    (h : encRecRuleFuel fuel r k = some out) :
    EncodesTo (Ixon.putRecursorRule r) k out := by
  unfold encRecRuleFuel at h
  cases hr : encExprFuel fuel r.rhs k with
  | none => rw [hr] at h; cases h
  | some rr =>
    rw [hr] at h; injection h with ho; subst ho
    exact EncodesTo.bindUnit (encTagN_spec 0 0 r.fields _) (encExprFuel_spec fuel r.rhs hr)

private def packBools2Fast (b0 b1 : Bool) : UInt8 :=
  (if b0 then (1 : UInt8) else 0) ||| (if b1 then (2 : UInt8) else 0)

private theorem packBools2Fast_eq (b0 b1 : Bool) :
    packBools2Fast b0 b1 = Ixon.packBools [b0, b1] := by
  cases b0 <;> cases b1 <;> decide

private def packBool1Fast (b0 : Bool) : UInt8 :=
  if b0 then 1 else 0

private theorem packBool1Fast_eq (b0 : Bool) :
    packBool1Fast b0 = Ixon.packBools [b0] := by
  cases b0 <;> decide

private def encRecFuel (fuel : Nat) (r : Ixon.Recursor) (k : List UInt8) : Option (List UInt8) :=
  match encManyOpt (encRecRuleFuel fuel) r.rules.toList k with
  | some rrules =>
    match encExprFuel fuel r.typ (encTagN 0 0 r.rules.size.toUInt64 rrules) with
    | some rt =>
      some (packBools2Fast r.k r.isUnsafe ::
        encTagN 0 0 r.lvls (encTagN 0 0 r.params (encTagN 0 0 r.indices
          (encTagN 0 0 r.motives (encTagN 0 0 r.minors rt)))))
    | none => none
  | none => none

private theorem encRecFuel_spec (fuel : Nat) (r : Ixon.Recursor) {k out : List UInt8}
    (h : encRecFuel fuel r k = some out) :
    EncodesTo (Ixon.putRecursor r) k out := by
  unfold encRecFuel at h
  cases hrl : encManyOpt (encRecRuleFuel fuel) r.rules.toList k with
  | none => rw [hrl] at h; cases h
  | some rrules =>
    rw [hrl] at h; dsimp only at h
    cases ht : encExprFuel fuel r.typ (encTagN 0 0 r.rules.size.toUInt64 rrules) with
    | none => rw [ht] at h; cases h
    | some rt =>
      rw [ht] at h; injection h with ho; subst ho
      rw [packBools2Fast_eq]
      exact EncodesTo.bindUnit (EncodesTo.putU8 _ _)
        (EncodesTo.bindUnit (encTagN_spec 0 0 r.lvls _)
          (EncodesTo.bindUnit (encTagN_spec 0 0 r.params _)
            (EncodesTo.bindUnit (encTagN_spec 0 0 r.indices _)
              (EncodesTo.bindUnit (encTagN_spec 0 0 r.motives _)
                (EncodesTo.bindUnit (encTagN_spec 0 0 r.minors _)
                  (EncodesTo.bindUnit (encExprFuel_spec fuel r.typ ht)
                    (EncodesTo.bindUnit (encTagN_spec 0 0 _ _)
                      (forArray_encManyOpt_spec (fun x _ _ hx => encRecRuleFuel_spec fuel x hx) hrl))))))))

private def encAxioFuel (fuel : Nat) (a : Ixon.Axiom) (k : List UInt8) : Option (List UInt8) :=
  match encExprFuel fuel a.typ k with
  | some rt => some ((if a.isUnsafe then 1 else 0) :: encTagN 0 0 a.lvls rt)
  | none => none

private theorem encAxioFuel_spec (fuel : Nat) (a : Ixon.Axiom) {k out : List UInt8}
    (h : encAxioFuel fuel a k = some out) :
    EncodesTo (Ixon.putAxiom a) k out := by
  unfold encAxioFuel at h
  cases ht : encExprFuel fuel a.typ k with
  | none => rw [ht] at h; cases h
  | some rt =>
    rw [ht] at h; injection h with ho; subst ho
    exact EncodesTo.bindUnit (EncodesTo.putU8 _ _)
      (EncodesTo.bindUnit (encTagN_spec 0 0 a.lvls _) (encExprFuel_spec fuel a.typ ht))

private def encQuotFuel (fuel : Nat) (q : Ixon.Quotient) (k : List UInt8) : Option (List UInt8) :=
  match encExprFuel fuel q.typ k with
  | some rt =>
    let kb : UInt8 := match q.kind with | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3
    some (kb :: encTagN 0 0 q.lvls rt)
  | none => none

private theorem encQuotFuel_spec (fuel : Nat) (q : Ixon.Quotient) {k out : List UInt8}
    (h : encQuotFuel fuel q k = some out) :
    EncodesTo (Ixon.putQuotient q) k out := by
  unfold encQuotFuel at h
  cases ht : encExprFuel fuel q.typ k with
  | none => rw [ht] at h; cases h
  | some rt =>
    rw [ht] at h; injection h with ho; subst ho
    exact EncodesTo.bindUnit (EncodesTo.putU8 _ _)
      (EncodesTo.bindUnit (encTagN_spec 0 0 q.lvls _) (encExprFuel_spec fuel q.typ ht))

private def packConstructorFlagsFast (c : Ixon.Constructor) : UInt8 :=
  (if c.isUnsafe then 1 else 0) ||| (if c.fieldModes.isInherited then 0 else 2)

private theorem packConstructorFlagsFast_eq (c : Ixon.Constructor) :
    packConstructorFlagsFast c = Ixon.packConstructorFlags c := by
  simp [packConstructorFlagsFast, Ixon.packConstructorFlags]

private def encCtorFuel (fuel : Nat) (c : Ixon.Constructor) (k : List UInt8) : Option (List UInt8) :=
  match encExprFuel fuel c.typ k with
  | some rt =>
    some (packConstructorFlagsFast c ::
      encTagN 0 0 c.lvls (encTagN 0 0 c.cidx (encTagN 0 0 c.params
        (encTagN 0 0 c.fields
          (encList (fun (m : Ixon.FieldMode) acc => m.toCode :: acc) c.fieldModes.toArray.toList rt)))))
  | none => none

private theorem encCtorFuel_spec (fuel : Nat) (c : Ixon.Constructor) {k out : List UInt8}
    (h : encCtorFuel fuel c k = some out) :
    EncodesTo (Ixon.putConstructor c) k out := by
  unfold encCtorFuel at h
  cases ht : encExprFuel fuel c.typ k with
  | none => rw [ht] at h; cases h
  | some rt =>
    rw [ht] at h; injection h with ho; subst ho
    rw [packConstructorFlagsFast_eq]
    exact EncodesTo.bindUnit (EncodesTo.putU8 _ _)
      (EncodesTo.bindUnit (encTagN_spec 0 0 c.lvls _)
        (EncodesTo.bindUnit (encTagN_spec 0 0 c.cidx _)
          (EncodesTo.bindUnit (encTagN_spec 0 0 c.params _)
            (EncodesTo.bindUnit (encTagN_spec 0 0 c.fields _)
              (forArray_bind_encList_spec (fun m km => EncodesTo.putU8 m.toCode km)
                (encExprFuel_spec fuel c.typ ht))))))

private def encIndFuel (fuel : Nat) (i : Ixon.Inductive) (k : List UInt8) : Option (List UInt8) :=
  match encManyOpt (encCtorFuel fuel) i.ctors.toList k with
  | some rctors =>
    match encExprFuel fuel i.typ (encTagN 0 0 i.ctors.size.toUInt64 rctors) with
    | some rt =>
      some (packBool1Fast i.isUnsafe ::
        encTagN 0 0 i.lvls (encTagN 0 0 i.params (encTagN 0 0 i.indices rt)))
    | none => none
  | none => none

private theorem encIndFuel_spec (fuel : Nat) (i : Ixon.Inductive) {k out : List UInt8}
    (h : encIndFuel fuel i k = some out) :
    EncodesTo (Ixon.putInductive i) k out := by
  unfold encIndFuel at h
  cases hc : encManyOpt (encCtorFuel fuel) i.ctors.toList k with
  | none => rw [hc] at h; cases h
  | some rctors =>
    rw [hc] at h; dsimp only at h
    cases ht : encExprFuel fuel i.typ (encTagN 0 0 i.ctors.size.toUInt64 rctors) with
    | none => rw [ht] at h; cases h
    | some rt =>
      rw [ht] at h; injection h with ho; subst ho
      rw [packBool1Fast_eq]
      exact EncodesTo.bindUnit (EncodesTo.putU8 _ _)
        (EncodesTo.bindUnit (encTagN_spec 0 0 i.lvls _)
          (EncodesTo.bindUnit (encTagN_spec 0 0 i.params _)
            (EncodesTo.bindUnit (encTagN_spec 0 0 i.indices _)
              (EncodesTo.bindUnit (encExprFuel_spec fuel i.typ ht)
                (EncodesTo.bindUnit (encTagN_spec 0 0 _ _)
                  (forArray_encManyOpt_spec (fun x _ _ hx => encCtorFuel_spec fuel x hx) hc))))))

private def encMutFuel (fuel : Nat) : Ixon.MutConst → List UInt8 → Option (List UInt8)
  | .defn d, k => (encDefFuel fuel d k).map (0 :: ·)
  | .indc i, k => (encIndFuel fuel i k).map (1 :: ·)
  | .recr r, k => (encRecFuel fuel r k).map (2 :: ·)

private theorem encMutFuel_spec (fuel : Nat) :
    ∀ (m : Ixon.MutConst) {k out : List UInt8},
      encMutFuel fuel m k = some out → EncodesTo (Ixon.putMutConst m) k out
  | .defn d, k, out, h => by
    change (encDefFuel fuel d k).map (0 :: ·) = some out at h
    cases hd : encDefFuel fuel d k with
    | none => rw [hd] at h; cases h
    | some rd => rw [hd] at h; dsimp only [Option.map] at h; injection h with ho; subst ho; exact EncodesTo.seqRight (EncodesTo.putU8 0 _) (encDefFuel_spec fuel d hd)
  | .indc i, k, out, h => by
    change (encIndFuel fuel i k).map (1 :: ·) = some out at h
    cases hi : encIndFuel fuel i k with
    | none => rw [hi] at h; cases h
    | some ri => rw [hi] at h; dsimp only [Option.map] at h; injection h with ho; subst ho; exact EncodesTo.seqRight (EncodesTo.putU8 1 _) (encIndFuel_spec fuel i hi)
  | .recr r, k, out, h => by
    change (encRecFuel fuel r k).map (2 :: ·) = some out at h
    cases hr : encRecFuel fuel r k with
    | none => rw [hr] at h; cases h
    | some rr => rw [hr] at h; dsimp only [Option.map] at h; injection h with ho; subst ho; exact EncodesTo.seqRight (EncodesTo.putU8 2 _) (encRecFuel_spec fuel r hr)

private def encInfoFuel (fuel : Nat) : Ixon.ConstantInfo → List UInt8 → Option (List UInt8)
  | .defn d, k => (encDefFuel fuel d k).map (encTagN 4 0xD 0)
  | .recr r, k => (encRecFuel fuel r k).map (encTagN 4 0xD 1)
  | .axio a, k => (encAxioFuel fuel a k).map (encTagN 4 0xD 2)
  | .quot q, k => (encQuotFuel fuel q k).map (encTagN 4 0xD 3)
  | .cPrj p, k => some (encTagN 4 0xD 4
      (encTagN 0 0 p.idx (encTagN 0 0 p.cidx (encAddress p.block k))))
  | .rPrj p, k => some (encTagN 4 0xD 5
      (encTagN 0 0 p.idx (encAddress p.block k)))
  | .iPrj p, k => some (encTagN 4 0xD 6
      (encTagN 0 0 p.idx (encAddress p.block k)))
  | .dPrj p, k => some (encTagN 4 0xD 7
      (encTagN 0 0 p.idx (encAddress p.block k)))
  | .muts ms, k =>
    (encManyOpt (encMutFuel fuel) ms.toList k).map
      (encTagN 4 0xC ms.size.toUInt64)

private theorem encInfoFuel_spec (fuel : Nat) :
    ∀ (ci : Ixon.ConstantInfo) {k out : List UInt8},
      encInfoFuel fuel ci k = some out → EncodesTo (Ixon.putConstantInfo ci) k out
  | .defn d, k, out, h => by
    change (encDefFuel fuel d k).map (encTagN 4 0xD 0) = some out at h
    cases hd : encDefFuel fuel d k with
    | none => rw [hd] at h; cases h
    | some rd =>
      rw [hd] at h; dsimp only [Option.map] at h; injection h with ho; subst ho
      rw [Ixon.putConstantInfo]
      simp only [Ixon.Constant.FLAG, Ixon.ConstantInfo.CONST_DEFN]
      exact EncodesTo.seqRight (encTagN_spec 4 _ _ _) (encDefFuel_spec fuel d hd)
  | .recr r, k, out, h => by
    change (encRecFuel fuel r k).map (encTagN 4 0xD 1) = some out at h
    cases hr : encRecFuel fuel r k with
    | none => rw [hr] at h; cases h
    | some rr =>
      rw [hr] at h; dsimp only [Option.map] at h; injection h with ho; subst ho
      rw [Ixon.putConstantInfo]
      simp only [Ixon.Constant.FLAG, Ixon.ConstantInfo.CONST_RECR]
      exact EncodesTo.seqRight (encTagN_spec 4 _ _ _) (encRecFuel_spec fuel r hr)
  | .axio a, k, out, h => by
    change (encAxioFuel fuel a k).map (encTagN 4 0xD 2) = some out at h
    cases ha : encAxioFuel fuel a k with
    | none => rw [ha] at h; cases h
    | some ra =>
      rw [ha] at h; dsimp only [Option.map] at h; injection h with ho; subst ho
      rw [Ixon.putConstantInfo]
      simp only [Ixon.Constant.FLAG, Ixon.ConstantInfo.CONST_AXIO]
      exact EncodesTo.seqRight (encTagN_spec 4 _ _ _) (encAxioFuel_spec fuel a ha)
  | .quot q, k, out, h => by
    change (encQuotFuel fuel q k).map (encTagN 4 0xD 3) = some out at h
    cases hq : encQuotFuel fuel q k with
    | none => rw [hq] at h; cases h
    | some rq =>
      rw [hq] at h; dsimp only [Option.map] at h; injection h with ho; subst ho
      rw [Ixon.putConstantInfo]
      simp only [Ixon.Constant.FLAG, Ixon.ConstantInfo.CONST_QUOT]
      exact EncodesTo.seqRight (encTagN_spec 4 _ _ _) (encQuotFuel_spec fuel q hq)
  | .cPrj p, k, _, h => by
    injection h with ho; subst ho
    rw [Ixon.putConstantInfo]
    simp only [Ixon.Constant.FLAG, Ixon.ConstantInfo.CONST_CPRJ]
    exact EncodesTo.seqRight (encTagN_spec 4 _ _ _)
      (EncodesTo.bindUnit (encTagN_spec 0 0 p.idx _)
        (EncodesTo.bindUnit (encTagN_spec 0 0 p.cidx _) (encAddress_spec p.block k)))
  | .rPrj p, k, _, h => by
    injection h with ho; subst ho
    rw [Ixon.putConstantInfo]
    simp only [Ixon.Constant.FLAG, Ixon.ConstantInfo.CONST_RPRJ]
    exact EncodesTo.seqRight (encTagN_spec 4 _ _ _)
      (EncodesTo.bindUnit (encTagN_spec 0 0 p.idx _) (encAddress_spec p.block k))
  | .iPrj p, k, _, h => by
    injection h with ho; subst ho
    rw [Ixon.putConstantInfo]
    simp only [Ixon.Constant.FLAG, Ixon.ConstantInfo.CONST_IPRJ]
    exact EncodesTo.seqRight (encTagN_spec 4 _ _ _)
      (EncodesTo.bindUnit (encTagN_spec 0 0 p.idx _) (encAddress_spec p.block k))
  | .dPrj p, k, _, h => by
    injection h with ho; subst ho
    rw [Ixon.putConstantInfo]
    simp only [Ixon.Constant.FLAG, Ixon.ConstantInfo.CONST_DPRJ]
    exact EncodesTo.seqRight (encTagN_spec 4 _ _ _)
      (EncodesTo.bindUnit (encTagN_spec 0 0 p.idx _) (encAddress_spec p.block k))
  | .muts ms, k, out, h => by
    change (encManyOpt (encMutFuel fuel) ms.toList k).map
      (encTagN 4 0xC ms.size.toUInt64) = some out at h
    cases hm : encManyOpt (encMutFuel fuel) ms.toList k with
    | none => rw [hm] at h; cases h
    | some rm =>
      rw [hm] at h; dsimp only [Option.map] at h; injection h with ho; subst ho
      rw [Ixon.putConstantInfo]
      simp only [Ixon.Constant.FLAG_MUTS]
      exact EncodesTo.bindUnit (encTagN_spec 4 _ _ _)
        (forArray_encManyOpt_spec (fun x _ _ hx => encMutFuel_spec fuel x hx) hm)

private def binderNodeByteFast (tag : UInt8) (mode : Ixon.AllMode) : UInt8 :=
  tag ||| (mode.toCode <<< 3)

private theorem binderNodeByteFast_eq (tag : UInt8) (mode : Ixon.AllMode) :
    binderNodeByteFast tag mode = Ixon.binderNodeByte tag mode := by
  simp [binderNodeByteFast, Ixon.binderNodeByte]

private def encBinderNode : Ixon.BinderNode → List UInt8 → List UInt8
  | .never m, k => binderNodeByteFast 0 m :: k
  | .zero m, k => binderNodeByteFast 1 m :: k
  | .ifAllZero params m, k =>
    binderNodeByteFast 2 m ::
      encTagN 0 0 params.size.toUInt64 (encList (encTagN 0 0) params.toList k)
  | .share variant, k => 3 :: encTagN 0 0 variant k
  | .undecided m, k => binderNodeByteFast 4 m :: k

private theorem encBinderNode_spec :
    ∀ (n : Ixon.BinderNode) (k : List UInt8), EncodesTo (Ixon.putBinderNode n) k (encBinderNode n k)
  | .never m, k => by
    rw [Ixon.putBinderNode, encBinderNode, binderNodeByteFast_eq]
    exact EncodesTo.putU8 _ k
  | .zero m, k => by
    rw [Ixon.putBinderNode, encBinderNode, binderNodeByteFast_eq]
    exact EncodesTo.putU8 _ k
  | .ifAllZero _ m, _ => by
    rw [Ixon.putBinderNode, encBinderNode, binderNodeByteFast_eq]
    exact EncodesTo.bindUnit (EncodesTo.putU8 _ _)
      (EncodesTo.bindUnit (encTagN_spec 0 0 _ _)
        (forArray_encList_spec (fun p kp => encTagN_spec 0 0 p kp)))
  | .share variant, _ => EncodesTo.bindUnit (EncodesTo.putU8 3 _) (encTagN_spec 0 0 variant _)
  | .undecided m, k => by
    rw [Ixon.putBinderNode, encBinderNode, binderNodeByteFast_eq]
    exact EncodesTo.putU8 _ k

private def encBinderBlock (b : Ixon.BinderBlock) (k : List UInt8) : List UInt8 :=
  (if b.shared then 1 else 0) ::
    encTagN 0 0 b.index
      (encTagN 0 0 b.variant
        (encTagN 0 0 b.nodes.size.toUInt64 (encList encBinderNode b.nodes.toList k)))

private theorem encBinderBlock_spec (b : Ixon.BinderBlock) (k : List UInt8) :
    EncodesTo (Ixon.putBinderBlock b) k (encBinderBlock b k) :=
  EncodesTo.bindUnit (EncodesTo.putU8 _ _)
    (EncodesTo.bindUnit (encTagN_spec 0 0 b.index _)
      (EncodesTo.bindUnit (encTagN_spec 0 0 b.variant _)
        (EncodesTo.bindUnit (encTagN_spec 0 0 _ _)
          (forArray_encList_spec encBinderNode_spec))))

private def encBinders (blocks : Array Ixon.BinderBlock) (k : List UInt8) : List UInt8 :=
  encTagN 0 0 blocks.size.toUInt64 (encList encBinderBlock blocks.toList k)

private theorem encBinders_spec (blocks : Array Ixon.BinderBlock) (k : List UInt8) :
    EncodesTo (Ixon.putBinders blocks) k (encBinders blocks k) :=
  EncodesTo.bindUnit (encTagN_spec 0 0 _ _) (forArray_encList_spec encBinderBlock_spec)

private def encConstantFuel (fuel : Nat) (c : Ixon.Constant) (k : List UInt8) : Option (List UInt8) :=
  let rbind := encBinders c.binders k
  match encManyOpt (encUnivFuel fuel) c.univs.toList rbind with
  | some runivs =>
    let rrefs := encTagN 0 0 c.refs.size.toUInt64
      (encList encAddress c.refs.toList (encTagN 0 0 c.univs.size.toUInt64 runivs))
    match encManyOpt (encExprFuel fuel) c.sharing.toList rrefs with
    | some rsh =>
      encInfoFuel fuel c.info (encTagN 0 0 c.sharing.size.toUInt64 rsh)
    | none => none
  | none => none

private theorem encConstantFuel_spec (fuel : Nat) (c : Ixon.Constant) {k out : List UInt8}
    (h : encConstantFuel fuel c k = some out) :
    EncodesTo (Ixon.putConstant c) k out := by
  unfold encConstantFuel at h
  dsimp only at h
  cases hu : encManyOpt (encUnivFuel fuel) c.univs.toList (encBinders c.binders k) with
  | none => rw [hu] at h; cases h
  | some runivs =>
    rw [hu] at h; dsimp only at h
    cases hs : encManyOpt (encExprFuel fuel) c.sharing.toList
        (encTagN 0 0 c.refs.size.toUInt64
          (encList encAddress c.refs.toList (encTagN 0 0 c.univs.size.toUInt64 runivs))) with
    | none => rw [hs] at h; cases h
    | some rsh =>
      rw [hs] at h; dsimp only at h
      exact EncodesTo.bindUnit (encInfoFuel_spec fuel c.info h)
        (EncodesTo.bindUnit (encTagN_spec 0 0 _ _)
          (forArray_bind_encManyOpt_spec (fun x _ _ hx => encExprFuel_spec fuel x hx) hs
            (EncodesTo.bindUnit (encTagN_spec 0 0 _ _)
              (forArray_bind_encList_spec encAddress_spec
                (EncodesTo.bindUnit (encTagN_spec 0 0 _ _)
                  (forArray_bind_encManyOpt_spec (fun x _ _ hx => encUnivFuel_spec fuel x hx) hu
                    (encBinders_spec c.binders k)))))))

private theorem serConstant_of_encConstantFuel {fuel : Nat} {c : Ixon.Constant} {bs : List UInt8}
    (h : encConstantFuel fuel c [] = some bs) :
    Ixon.serConstant c = ⟨bs.toArray⟩ := by
  have henc := encConstantFuel_spec fuel c h ByteArray.empty
  have hemp : ByteArray.empty.data.toList = [] := rfl
  rw [List.append_nil, hemp, List.nil_append] at henc
  show ((Ixon.putConstant c).run ByteArray.empty).2 = ⟨bs.toArray⟩
  cases hr : ((Ixon.putConstant c).run ByteArray.empty).2 with
  | mk arr =>
    rw [hr] at henc
    dsimp only at henc
    rw [← henc, Array.toArray_toList]

private theorem array_isEmpty_eq_toList_isEmpty {α : Type} (a : Array α) :
    a.isEmpty = a.toList.isEmpty := by
  cases a with
  | mk l => cases l <;> simp [Array.isEmpty, List.isEmpty]

private theorem foldl_nonempty {α : Type} (f : Array Ixon.Expr → α → Array Ixon.Expr)
    (hf : ∀ acc x, (f acc x).toList ≠ []) :
    ∀ (xs : List α) (acc : Array Ixon.Expr),
      acc.toList ≠ [] → (xs.foldl f acc).toList ≠ []
  | [], acc, h => h
  | x :: xs, acc, _ => foldl_nonempty f hf xs (f acc x) (hf acc x)

private theorem isEmpty_eq_foldl_isEmpty {α : Type} (xs : List α)
    (f : Array Ixon.Expr → α → Array Ixon.Expr)
    (hf : ∀ acc x, (f acc x).toList ≠ []) :
    xs.isEmpty = (xs.foldl f #[]).toList.isEmpty := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    rw [List.foldl_cons]
    have hne := foldl_nonempty f hf rest (f #[] x) (hf #[] x)
    cases hfl : (rest.foldl f (f #[] x)).toList with
    | nil => exact absurd hfl hne
    | cons _ _ => rfl

private def binderRootsEmptyFast : Ixon.ConstantInfo → Bool
  | .cPrj _ | .rPrj _ | .iPrj _ | .dPrj _ => true
  | .defn _ | .recr _ | .axio _ | .quot _ => false
  | .muts ms => ms.toList.isEmpty

private theorem binderRootsEmptyFast_eq :
    ∀ (ci : Ixon.ConstantInfo), binderRootsEmptyFast ci = ci.binderRoots.isEmpty
  | .cPrj _ | .rPrj _ | .iPrj _ | .dPrj _ => rfl
  | .defn _ | .axio _ | .quot _ => rfl
  | .recr r => by
    unfold binderRootsEmptyFast Ixon.ConstantInfo.binderRoots
    rw [array_isEmpty_eq_toList_isEmpty]
    simp [Array.toList_append]
  | .muts ms => by
    dsimp only [binderRootsEmptyFast, Ixon.ConstantInfo.binderRoots]
    rw [← Array.foldl_toList, array_isEmpty_eq_toList_isEmpty]
    exact isEmpty_eq_foldl_isEmpty ms.toList _ fun acc m => by
      cases m <;> simp [Array.toList_append]

private def mutMaxLvlsStep (acc : Nat) : Ixon.MutConst → Nat
  | .defn d => max acc d.lvls.toNat
  | .indc i => max acc i.lvls.toNat
  | .recr r => max acc r.lvls.toNat

private def maxLvlsFast : Ixon.ConstantInfo → Nat
  | .defn d => d.lvls.toNat
  | .recr r => r.lvls.toNat
  | .axio a => a.lvls.toNat
  | .quot q => q.lvls.toNat
  | .cPrj _ | .rPrj _ | .iPrj _ | .dPrj _ => 0
  | .muts ms => ms.toList.foldl mutMaxLvlsStep 0

private theorem maxLvlsFast_eq : ∀ (ci : Ixon.ConstantInfo), maxLvlsFast ci = ci.maxLvls
  | .defn _ | .recr _ | .axio _ | .quot _ | .cPrj _ | .rPrj _ | .iPrj _ | .dPrj _ => rfl
  | .muts ms => by
    dsimp only [maxLvlsFast, Ixon.ConstantInfo.maxLvls]
    rw [← Array.foldl_toList]
    congr 1
    funext acc m
    cases m <;> rfl

private def paramsAscendingFast : List UInt64 → Bool
  | a :: b :: rest => decide (a < b) && paramsAscendingFast (b :: rest)
  | _ => true

private theorem paramsAscendingFast_eq :
    ∀ (xs : List UInt64), paramsAscendingFast xs = Ixon.paramsAscending xs
  | [] => by simp [paramsAscendingFast, Ixon.paramsAscending]
  | [_] => by simp [paramsAscendingFast, Ixon.paramsAscending]
  | a :: b :: rest => by
    simp only [paramsAscendingFast, Ixon.paramsAscending, paramsAscendingFast_eq (b :: rest)]

private def binderNodeCanonicalFast (lvls : Nat) : Ixon.BinderNode → Bool
  | .ifAllZero params _ =>
    !params.toList.isEmpty && paramsAscendingFast params.toList &&
      params.toList.all (·.toNat < lvls)
  | _ => true

private theorem binderNodeCanonicalFast_eq (lvls : Nat) :
    ∀ (n : Ixon.BinderNode), binderNodeCanonicalFast lvls n = Ixon.BinderNode.canonical lvls n
  | .never _ | .zero _ | .undecided _ | .share _ => rfl
  | .ifAllZero params _ => by
    dsimp only [binderNodeCanonicalFast, Ixon.BinderNode.canonical]
    rw [array_isEmpty_eq_toList_isEmpty, paramsAscendingFast_eq, ← Array.all_toList]

private def binderBlockKeyLtFast (a b : Ixon.BinderBlock) : Bool :=
  (!a.shared && b.shared) ||
    (a.shared == b.shared &&
      (decide (a.index < b.index) || (a.index == b.index && decide (a.variant < b.variant))))

private theorem binderBlockKeyLtFast_eq (a b : Ixon.BinderBlock) :
    binderBlockKeyLtFast a b = a.keyLt b := by
  simp [binderBlockKeyLtFast, Ixon.BinderBlock.keyLt]

private def blocksAscendingFast : List Ixon.BinderBlock → Bool
  | a :: b :: rest => binderBlockKeyLtFast a b && blocksAscendingFast (b :: rest)
  | _ => true

private theorem blocksAscendingFast_eq :
    ∀ (xs : List Ixon.BinderBlock), blocksAscendingFast xs = Ixon.blocksAscending xs
  | [] => by simp [blocksAscendingFast, Ixon.blocksAscending]
  | [_] => by simp [blocksAscendingFast, Ixon.blocksAscending]
  | a :: b :: rest => by
    simp only [blocksAscendingFast, Ixon.blocksAscending, binderBlockKeyLtFast_eq,
      blocksAscendingFast_eq (b :: rest)]

private theorem maxLevelCount_eq : (4294967296 : Nat) = Ixon.maxLevelCount := by
  simp [Ixon.maxLevelCount]

private def bindersCanonicalFast (c : Ixon.Constant) : Bool :=
  if binderRootsEmptyFast c.info then c.binders.toList.isEmpty
  else
    decide (maxLvlsFast c.info < 4294967296) &&
    blocksAscendingFast c.binders.toList &&
      c.binders.toList.all fun block =>
        (block.shared || block.variant == 0) && !block.nodes.toList.isEmpty &&
          block.nodes.toList.all (binderNodeCanonicalFast (maxLvlsFast c.info))

private theorem bindersCanonicalFast_eq (c : Ixon.Constant) :
    bindersCanonicalFast c = c.bindersCanonical := by
  unfold bindersCanonicalFast Ixon.Constant.bindersCanonical
  rw [binderRootsEmptyFast_eq, array_isEmpty_eq_toList_isEmpty c.binders,
      maxLvlsFast_eq, maxLevelCount_eq, blocksAscendingFast_eq, ← Array.all_toList]
  have hfun :
      (fun (block : Ixon.BinderBlock) =>
        (block.shared || block.variant == 0) && !block.nodes.toList.isEmpty &&
          block.nodes.toList.all (binderNodeCanonicalFast c.info.maxLvls)) =
      (fun (block : Ixon.BinderBlock) =>
        (block.shared || block.variant == 0) && !block.nodes.isEmpty &&
          block.nodes.all (Ixon.BinderNode.canonical c.info.maxLvls)) := by
    funext block
    rw [array_isEmpty_eq_toList_isEmpty block.nodes, ← Array.all_toList]
    have hnd : binderNodeCanonicalFast c.info.maxLvls = Ixon.BinderNode.canonical c.info.maxLvls :=
      funext (binderNodeCanonicalFast_eq c.info.maxLvls)
    rw [hnd]
  rw [hfun]

private def isNotThmFast : Ix.DefKind → Bool
  | .thm => false
  | .defn | .opaq => true

private theorem isNotThmFast_eq : ∀ (k : Ix.DefKind), isNotThmFast k = (k != .thm)
  | .defn => by simp [isNotThmFast, bne, BEq.beq, Ix.instBEqDefKind, Ix.instBEqDefKind.beq, Ix.DefKind.ctorIdx]
  | .opaq => by simp [isNotThmFast, bne, BEq.beq, Ix.instBEqDefKind, Ix.instBEqDefKind.beq, Ix.DefKind.ctorIdx]
  | .thm => by simp [isNotThmFast, bne, BEq.beq, Ix.instBEqDefKind, Ix.instBEqDefKind.beq, Ix.DefKind.ctorIdx]

private def assertsCanonicalFast (d : Ixon.Definition) : Bool :=
  isNotThmFast d.kind || d.asserts == {}

private theorem assertsCanonicalFast_eq (d : Ixon.Definition) :
    assertsCanonicalFast d = d.assertsCanonical := by
  simp [assertsCanonicalFast, Ixon.Definition.assertsCanonical, isNotThmFast_eq]

private def modesCanonicalFast (c : Ixon.Constant) : Bool :=
  match c.info with
  | .defn d => assertsCanonicalFast d
  | .muts ms => ms.toList.all fun
    | .defn d => assertsCanonicalFast d
    | _ => true
  | _ => true

private theorem list_all_congr {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x, p x = q x) : xs.all p = xs.all q := by
  have hfun : p = q := funext h
  rw [hfun]

private theorem modesCanonicalFast_eq : ∀ (c : Ixon.Constant), modesCanonicalFast c = c.modesCanonical
  | ⟨.defn d, _, _, _, _⟩ => assertsCanonicalFast_eq d
  | ⟨.recr _, _, _, _, _⟩
  | ⟨.axio _, _, _, _, _⟩
  | ⟨.quot _, _, _, _, _⟩
  | ⟨.cPrj _, _, _, _, _⟩
  | ⟨.rPrj _, _, _, _, _⟩
  | ⟨.iPrj _, _, _, _, _⟩
  | ⟨.dPrj _, _, _, _, _⟩ => rfl
  | ⟨.muts ms, _, _, _, _⟩ => by
    unfold modesCanonicalFast Ixon.Constant.modesCanonical
    dsimp only
    rw [← Array.all_toList]
    exact list_all_congr fun m => by
      cases m with
      | defn d => exact assertsCanonicalFast_eq d
      | indc _ | recr _ => rfl

private def univNodeCountFast : Ixon.Univ → Nat
  | .zero | .var _ => 1
  | .succ inner => univNodeCountFast inner + 1
  | .max left right | .imax left right => univNodeCountFast left + univNodeCountFast right + 1

private theorem univNodeCountFast_eq : ∀ (u : Ixon.Univ), univNodeCountFast u = u.nodeCount
  | .zero | .var _ => by simp [univNodeCountFast, Ixon.Univ.nodeCount]
  | .succ inner => by simp [univNodeCountFast, Ixon.Univ.nodeCount, univNodeCountFast_eq inner]
  | .max l r => by simp [univNodeCountFast, Ixon.Univ.nodeCount, univNodeCountFast_eq l, univNodeCountFast_eq r]
  | .imax l r => by simp [univNodeCountFast, Ixon.Univ.nodeCount, univNodeCountFast_eq l, univNodeCountFast_eq r]

private def univNodesFast (values : Array Ixon.Univ) : Nat :=
  (values.toList.map univNodeCountFast).sum

private theorem univNodesFast_eq (values : Array Ixon.Univ) :
    univNodesFast values = Ixon.Bounded.univNodes values := by
  simp only [univNodesFast, Ixon.Bounded.univNodes]
  have hfun : univNodeCountFast = Ixon.Univ.nodeCount := funext univNodeCountFast_eq
  rw [hfun]

def checkConstBytesFast (c : Ixon.Constant) (bs : List UInt8) : Bool :=
  validConstantFast c &&
  (encConstantFuel (bs.length + 1) c [] == some bs) &&
  decide (bs.length ≤ Ix.Kernel.Reader.preludeMaxBytes) &&
  decide (univNodesFast c.univs ≤ Ix.Kernel.Reader.preludeMaxUnivNodes) &&
  bindersCanonicalFast c &&
  modesCanonicalFast c

theorem deConstant_of_checkConstBytesFast {c : Ixon.Constant} {bs : List UInt8}
    (h : checkConstBytesFast c bs = true) :
    Ixon.Canonical.deConstant Ix.Kernel.Reader.preludeMaxBytes
      Ix.Kernel.Reader.preludeMaxUnivNodes ⟨bs.toArray⟩ = .ok c := by
  simp only [checkConstBytesFast, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hval, henc⟩, hbytes⟩, huniv⟩, hbind⟩, hmodes⟩ := h
  rw [univNodesFast_eq] at huniv
  rw [bindersCanonicalFast_eq] at hbind
  rw [modesCanonicalFast_eq] at hmodes
  rw [Ixon.Verify.Canonical.deConstant_ok_iff]
  refine ⟨validConstantFast_ok hval, serConstant_of_encConstantFuel henc, ?_, huniv, hbind, hmodes⟩
  simpa [ByteArray.size] using hbytes

/-! ## Pure `defn`-only witness decoder for `Ix.Kernel.Reader.RoleData.evidence` -/

private def deU8 : List UInt8 → Option (UInt8 × List UInt8)
  | b :: bs => some (b, bs)
  | [] => none

private def deBytes : Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, b :: bs => do
    let (xs, rest) ← deBytes n bs
    pure (b :: xs, rest)
  | _ + 1, [] => none

private def deLE : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, bs => some (0, bs)
  | n + 1, b :: bs => do
    let (hi, rest) ← deLE n bs
    pure (b.toNat + 256 * hi, rest)
  | _ + 1, [] => none

private def deTagN (f : Nat) (bs : List UInt8) : Option ((UInt8 × UInt64) × List UInt8) := do
  let (b, bs) ← deU8 bs
  let shift := 8 - f
  let mod := 1 <<< shift
  let flag : UInt8 := UInt8.ofNat (b.toNat / mod)
  let pay : Nat := b.toNat % mod
  let r1 := 1 <<< (shift - 1)
  let r2bits := 1 <<< (shift - 2)
  if pay < r1 then
    pure ((flag, pay.toUInt64), bs)
  else if pay - r1 < r2bits then
    let (lo, bs) ← deU8 bs
    pure ((flag, (r1 + (pay - r1) * 256 + lo.toNat).toUInt64), bs)
  else
    let c := pay - r1 - r2bits
    let r2 := r1 + r2bits * 256
    let r3 := r2 + 65536
    let r4 := r3 + 16777216
    let r5 := r4 + 4294967296
    let (len, base) ← match c with
      | 0 => some (2, r2)
      | 1 => some (3, r3)
      | 2 => some (4, r4)
      | 3 => some (8, r5)
      | _ => none
    let (x, bs) ← deLE len bs
    pure ((flag, (base + x).toUInt64), bs)

private def deMany {α : Type} (rd : List UInt8 → Option (α × List UInt8)) :
    Nat → List UInt8 → Option (List α × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let (x, bs) ← rd bs
    let (xs, bs) ← deMany rd n bs
    pure (x :: xs, bs)

private def deTagN0Val (bs : List UInt8) : Option (UInt64 × List UInt8) := do
  let ((_, v), bs) ← deTagN 0 bs
  pure (v, bs)

private def univAddSuccFast : Nat → Ixon.Univ → Ixon.Univ
  | 0, base => base
  | count + 1, base => .succ (univAddSuccFast count base)

private def deUnivFuel : Nat → List UInt8 → Option (Ixon.Univ × List UInt8)
  | 0, _ => none
  | fuel + 1, bs => do
    let ((fl, val), bs) ← deTagN 2 bs
    match fl with
    | 0 =>
      if val == 0 then pure (.zero, bs)
      else
        let (u, bs) ← deUnivFuel fuel bs
        pure (univAddSuccFast val.toNat u, bs)
    | 1 =>
      let (a, bs) ← deUnivFuel fuel bs
      let (b, bs) ← deUnivFuel fuel bs
      pure (.max a b, bs)
    | 2 =>
      let (a, bs) ← deUnivFuel fuel bs
      let (b, bs) ← deUnivFuel fuel bs
      pure (.imax a b, bs)
    | 3 => pure (.var val, bs)
    | _ => none

private def deExprFuel : Nat → List UInt8 → Option (Ixon.Expr × List UInt8)
  | 0, _ => none
  | fuel + 1, bs => do
    let ((fl, val), bs) ← deTagN 4 bs
    match fl with
    | 0x0 => pure (.sort val, bs)
    | 0x1 => pure (.var val, bs)
    | 0x2 =>
      let (r, bs) ← deTagN0Val bs
      let (us, bs) ← deMany deTagN0Val val.toNat bs
      pure (.ref r us.toArray, bs)
    | 0x3 =>
      let (r, bs) ← deTagN0Val bs
      let (us, bs) ← deMany deTagN0Val val.toNat bs
      pure (.recur r us.toArray, bs)
    | 0x4 =>
      let (t, bs) ← deTagN0Val bs
      let (e, bs) ← deExprFuel fuel bs
      pure (.prj t val e, bs)
    | 0x5 => pure (.str val, bs)
    | 0x6 => pure (.nat val, bs)
    | 0x7 =>
      let (f, bs) ← deExprFuel fuel bs
      let (args, bs) ← deMany (deExprFuel fuel) val.toNat bs
      pure (args.foldl Ixon.Expr.app f, bs)
    | 0x8 =>
      let (tys, bs) ← deMany (deExprFuel fuel) val.toNat bs
      let (body, bs) ← deExprFuel fuel bs
      pure (tys.foldr Ixon.Expr.lam body, bs)
    | 0x9 =>
      let (tys, bs) ← deMany (deExprFuel fuel) val.toNat bs
      let (body, bs) ← deExprFuel fuel bs
      pure (tys.foldr Ixon.Expr.all body, bs)
    | 0xA =>
      let (nonDep, mode) ← Ixon.LetMode.ofHeader? val
      let (ty, bs) ← deExprFuel fuel bs
      let (v, bs) ← deExprFuel fuel bs
      let (b, bs) ← deExprFuel fuel bs
      pure (.letE nonDep mode ty v b, bs)
    | 0xB => pure (.share val, bs)
    | _ => none

private def deBinderNode (bs : List UInt8) : Option (Ixon.BinderNode × List UInt8) := do
  let (b, bs) ← deU8 bs
  if b == 3 then
    let (v, bs) ← deTagN0Val bs
    pure (.share v, bs)
  else
    let m ← Ixon.AllMode.ofCode? (b >>> 3)
    match b &&& 7 with
    | 0 => pure (.never m, bs)
    | 1 => pure (.zero m, bs)
    | 2 =>
      let (cnt, bs) ← deTagN0Val bs
      let (ps, bs) ← deMany deTagN0Val cnt.toNat bs
      pure (.ifAllZero ps.toArray m, bs)
    | 4 => pure (.undecided m, bs)
    | _ => none

private def deBinderBlock (bs : List UInt8) : Option (Ixon.BinderBlock × List UInt8) := do
  let (sh, bs) ← deU8 bs
  let (index, bs) ← deTagN0Val bs
  let (variant, bs) ← deTagN0Val bs
  let (cnt, bs) ← deTagN0Val bs
  let (nodes, bs) ← deMany deBinderNode cnt.toNat bs
  pure (⟨sh != 0, index, variant, nodes.toArray⟩, bs)

private def unpackDefKindSafetyFast (b : UInt8) : Ix.DefKind × Ix.DefinitionSafety :=
  let kind := match b >>> 2 with | 0 => .defn | 1 => .opaq | _ => .thm
  let safety := match b &&& 0x3 with | 0 => .unsaf | 1 => .safe | _ => .part
  (kind, safety)

def listDeDefnConstant (bs : List UInt8) : Option Ixon.Constant := do
  let fuel := bs.length + 1
  let ((fl, val), bs) ← deTagN 4 bs
  guard (fl == 0xD && val == 0)
  let (dfl, bs) ← deU8 bs
  let hi := dfl >>> 4
  let (ext, bs) ← if hi &&& 8 == 8 then deU8 bs else pure (0, bs)
  let asserts ← Ixon.DefAsserts.ofCodes? hi ext
  let (kind, safety) := unpackDefKindSafetyFast (dfl &&& 15)
  let (lvls, bs) ← deTagN0Val bs
  let (typ, bs) ← deExprFuel fuel bs
  let (value, bs) ← deExprFuel fuel bs
  let (nsh, bs) ← deTagN0Val bs
  let (sh, bs) ← deMany (deExprFuel fuel) nsh.toNat bs
  let (nrefs, bs) ← deTagN0Val bs
  let (refs, bs) ← deMany (fun s => do let (ab, s) ← deBytes 64 s; pure (mkAddr ab, s)) nrefs.toNat bs
  let (nunivs, bs) ← deTagN0Val bs
  let (univs, bs) ← deMany (deUnivFuel fuel) nunivs.toNat bs
  let (nbinders, bs) ← deTagN0Val bs
  let (binders, bs) ← deMany deBinderBlock nbinders.toNat bs
  guard bs.isEmpty
  pure ⟨.defn ⟨kind, safety, asserts, lvls, typ, value⟩,
    sh.toArray, refs.toArray, univs.toArray, binders.toArray⟩

/-! ## Row-level helpers -/

theorem mem_of_array_eq {α : Type} {arr : Array α} {xs : List α} {x : α}
    (heq : arr = xs.toArray) (hx : x ∈ arr.toList) : x ∈ xs := by
  rw [heq, List.toList_toArray] at hx
  exact hx

def hexRowOfChunks (addrBytes : List UInt8) (chunks : List (List UInt8)) :
    String × String :=
  (String.ofList (Claim.hexCharsOfBytes addrBytes),
   String.ofList (Claim.hexCharsOfBytes chunks.flatten))

theorem row_hashed_of_checkHashChunks {addrBytes : List UInt8} {chunks : List (List UInt8)}
    (h : checkHashChunks chunks addrBytes = true) :
    (bytesOfHex (hexRowOfChunks addrBytes chunks).2).map Address.admissionHash =
      Ix.Kernel.Reader.addressOfHex (hexRowOfChunks addrBytes chunks).1 := by
  unfold hexRowOfChunks Ix.Kernel.Reader.addressOfHex
  rw [Claim.bytesOfHex_ofList_hexChars, Claim.bytesOfHex_ofList_hexChars]
  simp only [Option.map_some, bind, Option.bind, pure, Option.some.injEq]
  exact admissionHash_of_checkHashChunks h

def checkPreRow (ab : List UInt8) (chunks : List (List UInt8))
    (a : _root_.Address) (c : Ixon.Constant) : Bool :=
  checkHashChunks chunks ab &&
  (a == mkAddr ab) &&
  checkConstBytesFast c chunks.flatten

def checkEvRow (ab : List UInt8) (chunks : List (List UInt8)) : Bool :=
  checkHashChunks chunks ab &&
  match listDeDefnConstant chunks.flatten with
  | some c =>
    match c.info with
    | .defn _ => checkConstBytesFast c chunks.flatten
    | _ => false
  | none => false

theorem preRow_spec {ab : List UInt8} {chunks : List (List UInt8)}
    {a : _root_.Address} {c : Ixon.Constant}
    (h : checkPreRow ab chunks a c = true) :
    (bytesOfHex (hexRowOfChunks ab chunks).2).map Address.admissionHash =
      Ix.Kernel.Reader.addressOfHex (hexRowOfChunks ab chunks).1 ∧
    Ix.Kernel.Reader.addressOfHex (hexRowOfChunks ab chunks).1 = some a ∧
    ∃ b, bytesOfHex (hexRowOfChunks ab chunks).2 = some b ∧
      Ixon.Canonical.deConstant Ix.Kernel.Reader.preludeMaxBytes
        Ix.Kernel.Reader.preludeMaxUnivNodes b = .ok c := by
  simp only [checkPreRow, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hhash, rfl⟩, hconst⟩ := h
  refine ⟨row_hashed_of_checkHashChunks hhash, ?_, ⟨chunks.flatten.toArray⟩, ?_,
    deConstant_of_checkConstBytesFast hconst⟩
  · unfold hexRowOfChunks Ix.Kernel.Reader.addressOfHex
    rw [Claim.bytesOfHex_ofList_hexChars ab]; rfl
  · unfold hexRowOfChunks
    exact Claim.bytesOfHex_ofList_hexChars chunks.flatten

def EvRowSpec (raw : List UInt8 × List (List UInt8)) : Prop :=
  (bytesOfHex (hexRowOfChunks raw.1 raw.2).2).map Address.admissionHash =
    Ix.Kernel.Reader.addressOfHex (hexRowOfChunks raw.1 raw.2).1 ∧
  ∃ c, (∃ d, c.info = .defn d) ∧
    Ix.Kernel.Reader.addressOfHex (hexRowOfChunks raw.1 raw.2).1 = some (mkAddr raw.1) ∧
    ∃ b, bytesOfHex (hexRowOfChunks raw.1 raw.2).2 = some b ∧
      Ixon.Canonical.deConstant Ix.Kernel.Reader.preludeMaxBytes
        Ix.Kernel.Reader.preludeMaxUnivNodes b = .ok c

theorem evRow_spec {ab : List UInt8} {chunks : List (List UInt8)}
    (h : checkEvRow ab chunks = true) :
    EvRowSpec (ab, chunks) := by
  unfold checkEvRow at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hhash, hdec⟩ := h
  refine ⟨row_hashed_of_checkHashChunks hhash, ?_⟩
  cases hd : listDeDefnConstant chunks.flatten with
  | none => rw [hd] at hdec; cases hdec
  | some c =>
    rw [hd] at hdec; dsimp only at hdec
    cases hci : c.info with
    | defn d =>
      rw [hci] at hdec; dsimp only at hdec
      refine ⟨c, ⟨d, hci⟩, ?_, ⟨chunks.flatten.toArray⟩, ?_, deConstant_of_checkConstBytesFast hdec⟩
      · unfold hexRowOfChunks Ix.Kernel.Reader.addressOfHex
        rw [Claim.bytesOfHex_ofList_hexChars ab]; rfl
      · unfold hexRowOfChunks
        exact Claim.bytesOfHex_ofList_hexChars chunks.flatten
    | recr _ | axio _ | quot _ | cPrj _ | rPrj _ | iPrj _ | dPrj _ | muts _ =>
      rw [hci] at hdec; cases hdec

theorem except_mapM_forall₂ {ε α β : Type} {f : α → Except ε β} {R : α → β → Prop}
    (hf : ∀ x y, R x y → f x = Except.ok y) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → xs.mapM f = Except.ok ys
  | _, _, .nil => rfl
  | x :: _, y :: _, .cons hxy htl => by
    rw [List.mapM_cons, hf x y hxy, except_mapM_forall₂ hf htl]
    rfl

theorem except_mapM_rows {ε α β : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β},
      xs.mapM f = Except.ok ys →
      ∀ y ∈ ys, ∃ x ∈ xs, f x = Except.ok y
  | [], _, h, y, hy => by injection h with ho; subst ho; cases hy
  | x :: xs, _, h, y, hy => by
    rw [List.mapM_cons] at h
    cases hfx : f x with
    | error _ => rw [hfx] at h; cases h
    | ok y0 =>
      rw [hfx] at h; dsimp only [bind, Except.bind] at h
      cases htl : xs.mapM f with
      | error _ => rw [htl] at h; cases h
      | ok tail =>
        rw [htl] at h
        injection h with ho; subst ho
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact ⟨x, List.mem_cons_self, hfx⟩
        · obtain ⟨x', hx', hfx'⟩ := except_mapM_rows htl y hmem
          exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩

theorem decodeCommitted_of_forall₂ (what : String) :
    ∀ {rows : List (String × String)} {out : List (_root_.Address × Ixon.Constant)},
      List.Forall₂ (fun row p =>
        Ix.Kernel.Reader.addressOfHex row.1 = some p.1 ∧
        ∃ b, bytesOfHex row.2 = some b ∧
          Ixon.Canonical.deConstant Ix.Kernel.Reader.preludeMaxBytes
            Ix.Kernel.Reader.preludeMaxUnivNodes b = Except.ok p.2) rows out →
      Ix.Kernel.Reader.decodeCommitted what rows.toArray = Except.ok out.toArray := by
  intro rows out hf
  unfold Ix.Kernel.Reader.decodeCommitted
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray]
  rw [except_mapM_forall₂ (fun row p ⟨ha, b, hb, hc⟩ => by
    simp [ha, hb, hc, Except.mapError, bind, Except.bind, pure, Except.pure]) hf]
  rfl

theorem evRows_spec_of_forall {rows : List (List UInt8 × List (List UInt8))}
    (hall : ∀ r ∈ rows, EvRowSpec r) :
    (∀ row ∈ rows.map (fun p => hexRowOfChunks p.1 p.2),
      (bytesOfHex row.2).map Address.admissionHash = Ix.Kernel.Reader.addressOfHex row.1) ∧
    ∃ out : List (_root_.Address × Ixon.Constant),
      List.Forall₂ (fun row p =>
        Ix.Kernel.Reader.addressOfHex row.1 = some p.1 ∧
        ∃ b, bytesOfHex row.2 = some b ∧
          Ixon.Canonical.deConstant Ix.Kernel.Reader.preludeMaxBytes
            Ix.Kernel.Reader.preludeMaxUnivNodes b = Except.ok p.2)
        (rows.map fun p => hexRowOfChunks p.1 p.2) out ∧
      out.map Prod.fst = rows.map (fun p => mkAddr p.1) ∧
      ∀ p ∈ out, ∃ d, p.2.info = .defn d := by
  induction rows with
  | nil =>
    exact And.intro (fun _ hm => nomatch hm)
      (Exists.intro [] (And.intro List.Forall₂.nil (And.intro rfl (fun _ hm => nomatch hm))))
  | cons r rs ih =>
    rcases hall r List.mem_cons_self with ⟨hhash, c, hd, ha, hb⟩
    rcases ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) with
      ⟨hhash_tl, out_tl, hf_tl, hfst_tl, hdefn_tl⟩
    refine And.intro ?_ (Exists.intro ((mkAddr r.1, c) :: out_tl)
      (And.intro (List.Forall₂.cons ⟨ha, hb⟩ hf_tl) (And.intro (by simp [hfst_tl]) ?_)))
    · intro row hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hhash
      · exact hhash_tl row htl
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact hd
      · exact hdefn_tl p htl

end IxVM.Refinement.RoleVal
