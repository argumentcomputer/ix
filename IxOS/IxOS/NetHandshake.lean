import IxOS.Types
import IxOS.Format
import IxOS.NetCrypto
import IxOS.NetBlake3
import IxOS.NetAsymCrypto

/-!
# Verified Noise_IK / Noise_XX Handshake, Ed25519 Peer Pinning, Rekeying & Authenticated Remote Admission (`IxOS.NetHandshake`)

Kernel-pure, universe-0 (`Type 0`, `Init`-only) implementation and machine-checked security
proofs for the IxOS `Noise_25519_ChaChaPoly_BLAKE3` handshake suite, Ed25519 peer identity
binding certificates, Noise §4.2 symmetric key ratcheting (rekeying), and end-to-end
composition with authenticated remote `.ixsip` module admission (`IxOS.NetCrypto.admitRemoteModule`).

Zero `sorry`, zero `partial`, zero `unsafe`, zero `native_decide`, zero FFI; all theorems
depend exclusively on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Covered Protocol Components & Verified Security Guarantees

1. **Noise Symmetric State (`NoiseSymState`, `Noise_25519_ChaChaPoly_BLAKE3`)**:
   - RFC 5869 HKDF-Extract + 2-output Expand (`noiseHkdf2`) over `IxOS.NetBlake3.blake3KeyedHash`
     (`noiseHkdf2_lengths`).
   - Full `NoiseSymState` (`init`, `mixHash`, `mixKey`, `encryptAndHash`, `decryptAndHash`,
     `split`), proving universal synchronized encrypt/decrypt roundtrip
     (`noiseSym_encrypt_decrypt_roundtrip`), universal tag-tamper rejection
     (`noiseSym_decrypt_rejects_tamper`), and universal paired transport channel derivation
     (`noiseSym_split_paired`).
2. **Ed25519 Peer Identity Certificate & Fail-Closed Pinning (`PeerIdentityCert`, `PeerPinPolicy`)**:
   - Binds a peer's 32-byte static X25519 public key to its pinned 32-byte Ed25519 identity
     key via `ed25519Verify ed25519Pub ("IXOS-NOISE-ID-V1" ++ staticX25519Pub) bindingSig`,
     with strict 128-byte wire codec (`PeerIdentityCert.encode` / `decode`).
   - Proves universal fail-closed rejection of unpinned static keys
     (`peerPin_rejects_unpinned_static`), unpinned Ed25519 keys
     (`peerPin_rejects_unpinned_ed25519`), and invalid Ed25519 binding signatures
     (`peerPin_rejects_bad_ed25519_sig`).
3. **Full `Noise_IK` Handshake (`<- s; ... -> e, es, s, ss; <- e, ee, se`)**:
   - Complete 2-message mutual authentication with fail-closed `x25519Checked` ECDH and
     initiator static key pinning (`PeerPinPolicy.checkStaticPin`).
   - Proves both universal symbolic agreement (`noiseIK_bilateral_symbolic`) and concrete
     RFC 7748 end-to-end handshake + transport roundtrip
     (`noiseIK_bilateral_handshake_and_transport`), plus adversarial rejection of MITM
     tampering (`noiseIK_rejects_mitm_tampered_msg1`), unpinned initiators
     (`noiseIK_rejects_unpinned_initiator`), and wrong responder static keys
     (`noiseIK_rejects_wrong_responder_key`).
4. **Full `Noise_XX` Handshake (`-> e; <- e, ee, s, es; -> s, se`)**:
   - Complete 3-message mutual authentication transmitting AEAD-encrypted `PeerIdentityCert`s
     in Msg 2 and Msg 3, cryptographically binding each cert's `staticX25519Pub` to the
     Noise `s` key and enforcing `PeerPinPolicy.checkPeerCert`.
   - Proves universal symbolic agreement (`noiseXX_bilateral_symbolic`), concrete RFC 7748 +
     RFC 8032 bilateral handshake (`noiseXX_bilateral_handshake_with_ed25519_pin`), and
     adversarial rejection of forged Ed25519 binding certificates
     (`noiseXX_rejects_forged_ed25519_cert`).
5. **Noise §4.2 Symmetric Rekeying (`rekeyKey`, `rekeyTx`, `rekeyRx`, `rekeyBoth`, `rekeyChannel`)**:
   - Implements `REKEY(k) = (aeadSeal k (encodeNonce96 (2^64 - 1)) [] (0^32)).take 32`
     (`rekeyKey_length`), fail-closed phase checks (`rekey_rejects_unestablished`), universal
     pairing preservation (`rekeyBoth_preserves_pairing`, `rekeyBoth_roundtrip`), and concrete
     forward-secrecy key separation (`rekeyKey_rejects_old_key_frame`).
6. **End-to-End Authenticated Remote `.ixsip` Admission Capstone (`noiseIK_compose_admitRemoteModule`)**:
   - Composes a full RFC 7748 `Noise_IK` handshake directly with
     `IxOS.NetCrypto.admitRemoteModule` (and `rekeyBoth` in
     `noiseIK_rekey_compose_admitRemoteModule`), proving a valid STARK-proven `.ixsip`
     delivered over a freshly negotiated Noise_IK session is authenticated, hash-pinned,
     verified, admitted with `mod.elfHash = expectedHash`, and cached — together with a
     zero-hypothesis non-vacuity witness (`noiseIK_compose_admitRemoteModule_witness`).
-/

set_option autoImplicit false

namespace IxOS.NetHandshake

open IxOS
open IxOS.NetCrypto
open IxOS.NetBlake3
open IxOS.NetAsymCrypto

/-! ## 1. Protocol Names, HKDF-BLAKE3 & Noise Symmetric State (`NoiseSymState`) -/

/-- Canonical 32-byte ASCII protocol name `"Noise_IK_25519_ChaChaPoly_BLAKE3"`. -/
def noiseIKProtocolName : List UInt8 :=
  [ 0x4e, 0x6f, 0x69, 0x73, 0x65, 0x5f, 0x49, 0x4b
  , 0x5f, 0x32, 0x35, 0x35, 0x31, 0x39, 0x5f, 0x43
  , 0x68, 0x61, 0x43, 0x68, 0x61, 0x50, 0x6f, 0x6c
  , 0x79, 0x5f, 0x42, 0x4c, 0x41, 0x4b, 0x45, 0x33 ]

/-- Canonical 32-byte ASCII protocol name `"Noise_XX_25519_ChaChaPoly_BLAKE3"`. -/
def noiseXXProtocolName : List UInt8 :=
  [ 0x4e, 0x6f, 0x69, 0x73, 0x65, 0x5f, 0x58, 0x58
  , 0x5f, 0x32, 0x35, 0x35, 0x31, 0x39, 0x5f, 0x43
  , 0x68, 0x61, 0x43, 0x68, 0x61, 0x50, 0x6f, 0x6c
  , 0x79, 0x5f, 0x42, 0x4c, 0x41, 0x4b, 0x45, 0x33 ]

/-- RFC 5869 HKDF-Extract + 2-output Expand instantiated with BLAKE3 `KEYED_HASH` MAC
(Noise Protocol Framework §4.3):
`tempKey = BLAKE3-KEYED(ck, ikm)`,
`out1 = BLAKE3-KEYED(tempKey, 0x01)`,
`out2 = BLAKE3-KEYED(tempKey, out1 || 0x02)`.
Produces two domain-separated 32-byte keys `(ck', k)`. -/
def noiseHkdf2 (ck ikm : List UInt8) : List UInt8 × List UInt8 :=
  let tempKey := blake3KeyedHash ck ikm
  let out1 := blake3KeyedHash tempKey [0x01]
  let out2 := blake3KeyedHash tempKey (out1 ++ [0x02])
  (out1, out2)

/-- Both keys derived by `noiseHkdf2` are always exactly 32 bytes. -/
theorem noiseHkdf2_lengths (ck ikm : List UInt8) :
    (noiseHkdf2 ck ikm).1.length = 32 ∧ (noiseHkdf2 ck ikm).2.length = 32 :=
  ⟨rfl, rfl⟩

/-- Noise Protocol Framework §5.2 symmetric handshake state (`Noise_25519_ChaChaPoly_BLAKE3`):
chaining key `ck`, running transcript hash `h`, optional AEAD cipher key `k`, and
monotonic AEAD nonce counter `n`. -/
structure NoiseSymState where
  ck : List UInt8
  h  : List UInt8
  k  : Option (List UInt8)
  n  : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Initialize `NoiseSymState` from `protocolName`:
`h = BLAKE3(protocolName)`, `ck = h`, `k = none`, `n = 0`. -/
def NoiseSymState.init (protocolName : List UInt8) : NoiseSymState :=
  let h := blake3HashList protocolName
  { ck := h, h := h, k := none, n := 0 }

/-- Absorb `data` into the running transcript hash: `h' = BLAKE3(h || data)`. -/
def NoiseSymState.mixHash (st : NoiseSymState) (data : List UInt8) : NoiseSymState :=
  { st with h := blake3HashList (st.h ++ data) }

/-- Absorb Diffie-Hellman output `dhOut` into the chaining key via `noiseHkdf2`,
installing the derived AEAD key `k'` and resetting `n := 0`. -/
def NoiseSymState.mixKey (st : NoiseSymState) (dhOut : List UInt8) : NoiseSymState :=
  let (ck', k') := noiseHkdf2 st.ck dhOut
  { st with ck := ck', k := some k', n := 0 }

/-- Encrypt `pt` (if `k = some key`, via RFC 8439 ChaCha20-Poly1305 with nonce
`encodeNonce96 st.n` and AAD `st.h`, advancing `n` by `1`; otherwise cleartext) and absorb
the wire bytes into the running transcript hash `h`. -/
def NoiseSymState.encryptAndHash (st : NoiseSymState) (pt : List UInt8) :
    NoiseSymState × List UInt8 :=
  match st.k with
  | some key =>
    let ct := aeadSeal key (encodeNonce96 st.n) st.h pt
    let st1 := { st with n := st.n + 1 }
    (st1.mixHash ct, ct)
  | none =>
    (st.mixHash pt, pt)

/-- Fail-closed decryption counterpart to `encryptAndHash`:
if `k = some key`, verifies the Poly1305 tag under `(key, encodeNonce96 st.n, st.h)` before
decrypting, advancing `n` by `1` and absorbing `ct` into `h`; if `k = none`, absorbs `ct`
into `h` and returns `some (st.mixHash ct, ct)`. -/
def NoiseSymState.decryptAndHash (st : NoiseSymState) (ct : List UInt8) :
    Option (NoiseSymState × List UInt8) :=
  match st.k with
  | some key =>
    match aeadOpen key (encodeNonce96 st.n) st.h ct with
    | some pt =>
      let st1 := { st with n := st.n + 1 }
      some (st1.mixHash ct, pt)
    | none => none
  | none =>
    some (st.mixHash ct, ct)

/-- Split the finished handshake chaining key `st.ck` into directional transport traffic
keys `(k1, k2) = noiseHkdf2 st.ck []`, returning an `.established` `SecureChannelState`
with zero initial nonces (`txKey = k1, rxKey = k2` for initiator; swapped for responder). -/
def NoiseSymState.split (st : NoiseSymState) (isInitiator : Bool)
    (maxNonce : Nat := 2 ^ 32) : SecureChannelState :=
  let (k1, k2) := noiseHkdf2 st.ck []
  if isInitiator then
    { phase := .established, txKey := k1, rxKey := k2
      txNonce := 0, rxNonce := 0, maxNonce := maxNonce }
  else
    { phase := .established, txKey := k2, rxKey := k1
      txNonce := 0, rxNonce := 0, maxNonce := maxNonce }

/-! ### Universal `NoiseSymState` Theorems -/

theorem noiseSym_init_lengths (protocolName : List UInt8) :
    (NoiseSymState.init protocolName).ck.length = 32 ∧
    (NoiseSymState.init protocolName).h.length = 32 :=
  ⟨rfl, rfl⟩

theorem noiseSym_mixHash_h_length (st : NoiseSymState) (data : List UInt8) :
    (st.mixHash data).h.length = 32 := rfl

theorem noiseSym_mixKey_props (st : NoiseSymState) (dhOut : List UInt8) :
    (st.mixKey dhOut).ck.length = 32 ∧
    (st.mixKey dhOut).n = 0 ∧
    ∃ k', (st.mixKey dhOut).k = some k' ∧ k'.length = 32 := by
  unfold NoiseSymState.mixKey
  dsimp only
  exact ⟨(noiseHkdf2_lengths st.ck dhOut).1, rfl,
         (noiseHkdf2 st.ck dhOut).2, rfl, (noiseHkdf2_lengths st.ck dhOut).2⟩

theorem noiseSym_encryptAndHash_length_keyed (st : NoiseSymState) (key pt : List UInt8)
    (hk : st.k = some key) :
    (st.encryptAndHash pt).2.length = pt.length + 16 := by
  rcases st with ⟨ck, h, k, n⟩
  dsimp only at hk
  subst hk
  exact aeadSeal_length key (encodeNonce96 n) h pt

/-- **Universal Noise Symmetric Encrypt/Decrypt Roundtrip
(`noiseSym_encrypt_decrypt_roundtrip`)**:
for every `NoiseSymState` (keyed or unkeyed) and arbitrary plaintext `pt`, `decryptAndHash`
on the output of `encryptAndHash` recovers `pt` and produces the exact same updated state
(identical `ck`, `h'`, `k`, and `n'`). -/
theorem noiseSym_encrypt_decrypt_roundtrip (st : NoiseSymState) (pt : List UInt8) :
    ∃ st' ct,
      st.encryptAndHash pt = (st', ct) ∧
      st.decryptAndHash ct = some (st', pt) ∧
      st'.h = blake3HashList (st.h ++ ct) ∧
      st'.n = (match st.k with | some _ => st.n + 1 | none => st.n) := by
  rcases st with ⟨ck, h, k, n⟩
  cases k with
  | none =>
    refine ⟨NoiseSymState.mixHash ⟨ck, h, none, n⟩ pt, pt, rfl, rfl, rfl, rfl⟩
  | some key =>
    let ct := aeadSeal key (encodeNonce96 n) h pt
    let st' := NoiseSymState.mixHash ⟨ck, h, some key, n + 1⟩ ct
    refine ⟨st', ct, rfl, ?_, rfl, rfl⟩
    unfold NoiseSymState.decryptAndHash
    dsimp only [ct]
    rw [aeadOpen_aeadSeal]

/-- `encryptAndHash` never modifies the AEAD key slot `st.k`. -/
theorem noiseSym_encryptAndHash_k (st st' : NoiseSymState) (pt ct : List UInt8)
    (h : st.encryptAndHash pt = (st', ct)) : st'.k = st.k := by
  rcases st with ⟨ck, h0, k, n⟩
  cases k <;> { injection h with hs _; rw [← hs]; rfl }

private theorem flipByteBit_append_right (xs ys : List UInt8) (idx : Nat) (mask : UInt8) :
    flipByteBit (xs ++ ys) (xs.length + idx) mask = xs ++ flipByteBit ys idx mask := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons]
    have hadd : xs.length + 1 + idx = (xs.length + idx) + 1 := by omega
    rw [hadd]
    simp only [flipByteBit, ih]

private theorem flipByteBit_eq_set (ys : List UInt8) (idx : Nat) (mask : UInt8)
    (hidx : idx < ys.length) :
    flipByteBit ys idx mask = ys.set idx (NetCrypto.getByteD ys idx ^^^ mask) := by
  induction ys generalizing idx with
  | nil => simp at hidx
  | cons y ys ih =>
    cases idx with
    | zero => rfl
    | succ n =>
      simp only [List.length_cons] at hidx
      simp only [flipByteBit, List.set_cons_succ, NetCrypto.getByteD]
      rw [ih n (by omega)]

/-- **Universal Noise Symmetric Tamper Rejection (`noiseSym_decrypt_rejects_tamper`)**:
when `st` holds an AEAD key (`st.k = some key`), flipping any byte `idx < 16` of the
16-byte Poly1305 tag in `(st.encryptAndHash pt).2` with any nonzero `mask ≠ 0` causes
`st.decryptAndHash` to fail closed (`none`). -/
theorem noiseSym_decrypt_rejects_tamper (st : NoiseSymState) (key pt : List UInt8)
    (idx : Nat) (mask : UInt8) (hk : st.k = some key) (hidx : idx < 16) (hmask : mask ≠ 0) :
    let ct := (st.encryptAndHash pt).2
    let badCt := flipByteBit ct (pt.length + idx) mask
    st.decryptAndHash badCt = none := by
  rcases st with ⟨ck, h, k, n⟩
  dsimp only at hk
  subst hk
  intro ct badCt
  let encPt := chacha20Xor key 1 (encodeNonce96 n) pt
  let tag := poly1305Mac (poly1305KeyGen key (encodeNonce96 n)) (aeadMacData h encPt)
  have hctEq : ct = encPt ++ tag := rfl
  have hencLen : encPt.length = pt.length := chacha20Xor_length _ _ _ _
  have htagLen : tag.length = 16 := poly1305Mac_length _ _
  have hbadEq : badCt = encPt ++ tag.set idx (NetCrypto.getByteD tag idx ^^^ mask) := by
    change flipByteBit ct (pt.length + idx) mask = _
    rw [hctEq, ← hencLen, flipByteBit_append_right,
        flipByteBit_eq_set tag idx mask (by omega)]
  unfold NoiseSymState.decryptAndHash
  rw [hbadEq]
  have hrej : aeadOpen key (encodeNonce96 n) h
      (encPt ++ tag.set idx (NetCrypto.getByteD tag idx ^^^ mask)) = none :=
    aeadOpen_rejects_flipped_tag_byte key (encodeNonce96 n) h pt idx mask hidx hmask
  dsimp only
  rw [hrej]

/-- **Universal Paired Split (`noiseSym_split_paired`)**:
splitting any `NoiseSymState` for initiator (`true`) and responder (`false`) produces
`.established` `SecureChannelState`s with swapped 32-byte directional traffic keys
(`init.txKey = resp.rxKey`, `init.rxKey = resp.txKey`) and zero initial nonces. -/
theorem noiseSym_split_paired (st : NoiseSymState) (maxN : Nat) :
    let init := st.split true maxN
    let resp := st.split false maxN
    init.txKey = resp.rxKey ∧
    init.rxKey = resp.txKey ∧
    init.txKey.length = 32 ∧
    init.rxKey.length = 32 ∧
    init.txNonce = 0 ∧
    init.rxNonce = 0 ∧
    resp.txNonce = 0 ∧
    resp.rxNonce = 0 ∧
    init.phase = .established ∧
    resp.phase = .established ∧
    init.maxNonce = maxN ∧
    resp.maxNonce = maxN := by
  dsimp only [NoiseSymState.split]
  exact ⟨rfl, rfl, (noiseHkdf2_lengths st.ck []).1, (noiseHkdf2_lengths st.ck []).2,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Ed25519 Peer Identity Certificate & Pinning (`PeerIdentityCert`, `PeerPinPolicy`) -/

/-- 16-byte ASCII domain separator `"IXOS-NOISE-ID-V1"` signed by a peer's Ed25519
identity key to bind its static X25519 public key. -/
def peerIdBindingDomain : List UInt8 :=
  [ 0x49, 0x58, 0x4f, 0x53, 0x2d, 0x4e, 0x4f, 0x49
  , 0x53, 0x45, 0x2d, 0x49, 0x44, 0x2d, 0x56, 0x31 ]

/-- Exact domain-separated binding message `"IXOS-NOISE-ID-V1" ++ staticX25519Pub`. -/
def peerIdBindingMessage (staticX25519Pub : List UInt8) : List UInt8 :=
  peerIdBindingDomain ++ staticX25519Pub

/-- Peer identity certificate binding a 32-byte static X25519 public key to a pinned
32-byte Ed25519 identity key via a 64-byte RFC 8032 Ed25519 signature over
`"IXOS-NOISE-ID-V1" ++ staticX25519Pub`. -/
structure PeerIdentityCert where
  staticX25519Pub : List UInt8
  ed25519Pub      : List UInt8
  bindingSig      : List UInt8
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Issue a `PeerIdentityCert` from an Ed25519 32-byte secret seed and static X25519
public key. -/
def PeerIdentityCert.issue (ed25519Seed staticX25519Pub : List UInt8) : PeerIdentityCert :=
  { staticX25519Pub := staticX25519Pub
    ed25519Pub      := ed25519PublicKey ed25519Seed
    bindingSig      := ed25519Sign ed25519Seed (peerIdBindingMessage staticX25519Pub) }

/-- Fail-closed cryptographic verification of a `PeerIdentityCert`'s Ed25519 binding
signature (`staticX25519Pub.length == 32` and strict RFC 8032 `ed25519Verify`). -/
def PeerIdentityCert.verifyBinding (cert : PeerIdentityCert) : Bool :=
  cert.staticX25519Pub.length == 32 &&
  ed25519Verify cert.ed25519Pub (peerIdBindingMessage cert.staticX25519Pub) cert.bindingSig

/-- Serialize a `PeerIdentityCert` as `staticX25519Pub || ed25519Pub || bindingSig`
(128 bytes for well-formed certificates). -/
def PeerIdentityCert.encode (cert : PeerIdentityCert) : List UInt8 :=
  cert.staticX25519Pub ++ cert.ed25519Pub ++ cert.bindingSig

/-- Strict fail-closed 128-byte parser for `PeerIdentityCert`. -/
def PeerIdentityCert.decode (bs : List UInt8) : Option PeerIdentityCert :=
  if bs.length != 128 then
    none
  else
    some
      { staticX25519Pub := bs.take 32
        ed25519Pub      := (bs.drop 32).take 32
        bindingSig      := bs.drop 64 }

theorem PeerIdentityCert.encode_length (cert : PeerIdentityCert)
    (hs : cert.staticX25519Pub.length = 32)
    (he : cert.ed25519Pub.length = 32)
    (hb : cert.bindingSig.length = 64) :
    cert.encode.length = 128 := by
  unfold PeerIdentityCert.encode
  simp [hs, he, hb]

theorem PeerIdentityCert.decode_encode (cert : PeerIdentityCert)
    (hs : cert.staticX25519Pub.length = 32)
    (he : cert.ed25519Pub.length = 32)
    (hb : cert.bindingSig.length = 64) :
    PeerIdentityCert.decode cert.encode = some cert := by
  rcases cert with ⟨s, e, b⟩
  dsimp only at hs he hb
  unfold PeerIdentityCert.decode PeerIdentityCert.encode
  have hlen : (s ++ e ++ b).length = 128 := by simp [hs, he, hb]
  have htake1 : (s ++ e ++ b).take 32 = s := by
    rw [List.append_assoc, ← hs, List.take_left]
  have hdrop1 : (s ++ e ++ b).drop 32 = e ++ b := by
    rw [List.append_assoc, ← hs, List.drop_left]
  have htake2 : (e ++ b).take 32 = e := by
    rw [← he, List.take_left]
  have hdrop2 : (s ++ e ++ b).drop 64 = b := by
    have hse : (s ++ e).length = 64 := by simp [hs, he]
    rw [← hse, List.drop_left]
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, htake1, hdrop1, htake2,
    hdrop2]

theorem PeerIdentityCert.decode_rejects_bad_len (bs : List UInt8) (h : bs.length ≠ 128) :
    PeerIdentityCert.decode bs = none := by
  unfold PeerIdentityCert.decode
  have hne : (bs.length != 128) = true := by simp [bne_iff_ne, h]
  simp [hne]

/-- Constant-time-style byte-list membership check using `ctEqBytes`. -/
def bytesInList (target : List UInt8) : List (List UInt8) → Bool
  | [] => false
  | k :: ks =>
    let rest := bytesInList target ks
    ctEqBytes target k || rest

theorem bytesInList_iff (target : List UInt8) (ks : List (List UInt8)) :
    bytesInList target ks = true ↔ target ∈ ks := by
  induction ks with
  | nil => simp [bytesInList]
  | cons k ks ih =>
    simp only [bytesInList, Bool.or_eq_true, ctEqBytes_eq_iff, ih, List.mem_cons]

/-- Fail-closed peer identity pinning policy restricting accepted peers to explicitly
pinned 32-byte X25519 static keys and/or pinned 32-byte Ed25519 identity keys. -/
structure PeerPinPolicy where
  allowedStaticKeys  : List (List UInt8)
  allowedEd25519Keys : List (List UInt8)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Fail-closed static X25519 public-key pin check: accepts iff `staticPub` is 32 bytes
and appears in `pol.allowedStaticKeys`. -/
def PeerPinPolicy.checkStaticPin (pol : PeerPinPolicy) (staticPub : List UInt8) : Bool :=
  staticPub.length == 32 && bytesInList staticPub pol.allowedStaticKeys

/-- Fail-closed Ed25519 identity public-key pin check: accepts iff `edPub` is 32 bytes
and appears in `pol.allowedEd25519Keys`. -/
def PeerPinPolicy.checkEd25519Pin (pol : PeerPinPolicy) (edPub : List UInt8) : Bool :=
  edPub.length == 32 && bytesInList edPub pol.allowedEd25519Keys

/-- Fail-closed peer certificate check: rejects any certificate whose static X25519 key is
unpinned, whose Ed25519 key is unpinned, or whose Ed25519 binding signature fails strict
RFC 8032 verification. -/
def PeerPinPolicy.checkPeerCert (pol : PeerPinPolicy) (cert : PeerIdentityCert) : Bool :=
  pol.checkStaticPin cert.staticX25519Pub &&
  pol.checkEd25519Pin cert.ed25519Pub &&
  cert.verifyBinding

/-- Exact soundness and completeness characterization of `PeerPinPolicy.checkPeerCert`. -/
theorem peerPin_checkPeerCert_iff (pol : PeerPinPolicy) (cert : PeerIdentityCert) :
    pol.checkPeerCert cert = true ↔
      cert.staticX25519Pub.length = 32 ∧
      cert.staticX25519Pub ∈ pol.allowedStaticKeys ∧
      cert.ed25519Pub.length = 32 ∧
      cert.ed25519Pub ∈ pol.allowedEd25519Keys ∧
      ed25519Verify cert.ed25519Pub (peerIdBindingMessage cert.staticX25519Pub)
        cert.bindingSig = true := by
  unfold PeerPinPolicy.checkPeerCert PeerPinPolicy.checkStaticPin PeerPinPolicy.checkEd25519Pin
    PeerIdentityCert.verifyBinding
  simp only [Bool.and_eq_true, beq_iff_eq, bytesInList_iff]
  constructor
  · rintro ⟨⟨⟨hsLen, hsMem⟩, ⟨heLen, heMem⟩⟩, ⟨_, hsig⟩⟩
    exact ⟨hsLen, hsMem, heLen, heMem, hsig⟩
  · rintro ⟨hsLen, hsMem, heLen, heMem, hsig⟩
    exact ⟨⟨⟨hsLen, hsMem⟩, ⟨heLen, heMem⟩⟩, ⟨hsLen, hsig⟩⟩

/-- **Universal Unpinned Static Key Rejection (`peerPin_rejects_unpinned_static`)**:
any static X25519 public key absent from `pol.allowedStaticKeys` is unconditionally
rejected by both `pol.checkStaticPin` and `pol.checkPeerCert`. -/
theorem peerPin_rejects_unpinned_static (pol : PeerPinPolicy) (staticPub : List UInt8)
    (h : staticPub ∉ pol.allowedStaticKeys) :
    pol.checkStaticPin staticPub = false ∧
    ∀ cert : PeerIdentityCert, cert.staticX25519Pub = staticPub →
      pol.checkPeerCert cert = false := by
  have hmem : bytesInList staticPub pol.allowedStaticKeys = false := by
    cases hb : bytesInList staticPub pol.allowedStaticKeys with
    | false => rfl
    | true => exact absurd ((bytesInList_iff _ _).mp hb) h
  have hstat : pol.checkStaticPin staticPub = false := by
    unfold PeerPinPolicy.checkStaticPin
    simp [hmem]
  refine ⟨hstat, ?_⟩
  intro cert hc
  unfold PeerPinPolicy.checkPeerCert
  rw [hc, hstat]
  rfl

/-- **Universal Unpinned Ed25519 Key Rejection (`peerPin_rejects_unpinned_ed25519`)**:
any certificate whose Ed25519 identity key is absent from `pol.allowedEd25519Keys` is
unconditionally rejected by `pol.checkPeerCert`. -/
theorem peerPin_rejects_unpinned_ed25519 (pol : PeerPinPolicy) (cert : PeerIdentityCert)
    (h : cert.ed25519Pub ∉ pol.allowedEd25519Keys) :
    pol.checkPeerCert cert = false := by
  have hmem : bytesInList cert.ed25519Pub pol.allowedEd25519Keys = false := by
    cases hb : bytesInList cert.ed25519Pub pol.allowedEd25519Keys with
    | false => rfl
    | true => exact absurd ((bytesInList_iff _ _).mp hb) h
  unfold PeerPinPolicy.checkPeerCert PeerPinPolicy.checkEd25519Pin
  simp [hmem]

/-- **Universal Invalid Ed25519 Binding Signature Rejection (`peerPin_rejects_bad_ed25519_sig`)**:
any certificate whose Ed25519 binding signature fails `ed25519Verify` is unconditionally
rejected by `pol.checkPeerCert`. -/
theorem peerPin_rejects_bad_ed25519_sig (pol : PeerPinPolicy) (cert : PeerIdentityCert)
    (h : ed25519Verify cert.ed25519Pub (peerIdBindingMessage cert.staticX25519Pub)
           cert.bindingSig = false) :
    pol.checkPeerCert cert = false := by
  unfold PeerPinPolicy.checkPeerCert PeerIdentityCert.verifyBinding
  simp [h]

/-! ## 3. Full `Noise_IK` Handshake (`<- s; ... -> e, es, s, ss; <- e, ee, se`) -/

/-- Participant role in a `Noise_IK` handshake. -/
inductive NoiseIKRole where
  | initiator
  | responder
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Wire message 1 of `Noise_IK` (`-> e, es, s, ss` + encrypted payload). -/
structure NoiseIKMsg1 where
  ephemPub         : List UInt8
  encryptedStatic  : List UInt8
  encryptedPayload : List UInt8
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Wire message 2 of `Noise_IK` (`<- e, ee, se` + encrypted payload). -/
structure NoiseIKMsg2 where
  ephemPub         : List UInt8
  encryptedPayload : List UInt8
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Encode `NoiseIKMsg1` to wire bytes (`32B ephemPub || 48B encryptedStatic || payload`). -/
def NoiseIKMsg1.encode (m : NoiseIKMsg1) : List UInt8 :=
  m.ephemPub ++ m.encryptedStatic ++ m.encryptedPayload

/-- Strict fail-closed wire decoder for `NoiseIKMsg1` (requires `≥ 96` bytes: 32B `e` +
48B encrypted `s` + ≥16B encrypted payload tag). -/
def NoiseIKMsg1.decode (bs : List UInt8) : Option NoiseIKMsg1 :=
  if bs.length < 96 then
    none
  else
    some
      { ephemPub         := bs.take 32
        encryptedStatic  := (bs.drop 32).take 48
        encryptedPayload := bs.drop 80 }

/-- Encode `NoiseIKMsg2` to wire bytes (`32B ephemPub || encryptedPayload`). -/
def NoiseIKMsg2.encode (m : NoiseIKMsg2) : List UInt8 :=
  m.ephemPub ++ m.encryptedPayload

/-- Strict fail-closed wire decoder for `NoiseIKMsg2` (requires `≥ 48` bytes: 32B `e` +
≥16B encrypted payload tag). -/
def NoiseIKMsg2.decode (bs : List UInt8) : Option NoiseIKMsg2 :=
  if bs.length < 48 then
    none
  else
    some
      { ephemPub         := bs.take 32
        encryptedPayload := bs.drop 32 }

/-- `Noise_IK` initiator handshake state (knows responder's static X25519 public key
`respStaticPub` out-of-band before sending Msg 1). -/
structure NoiseIKInitiator where
  sym           : NoiseSymState
  staticPriv    : List UInt8
  staticPub     : List UInt8
  ephemPriv     : Option (List UInt8)
  ephemPub      : Option (List UInt8)
  respStaticPub : List UInt8
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- `Noise_IK` responder handshake state. -/
structure NoiseIKResponder where
  sym           : NoiseSymState
  staticPriv    : List UInt8
  staticPub     : List UInt8
  initEphemPub  : Option (List UInt8)
  initStaticPub : Option (List UInt8)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Initialize a `Noise_IK` initiator with 32-byte `staticPriv`, pinned 32-byte
`respStaticPub`, and optional `prologue`. Processes pre-message `<- s`. -/
def NoiseIKInitiator.init (staticPriv respStaticPub : List UInt8)
    (prologue : List UInt8 := []) : Option NoiseIKInitiator :=
  if staticPriv.length != 32 || respStaticPub.length != 32 || isAllZero32 respStaticPub then
    none
  else
    let staticPub := x25519Base staticPriv
    if isAllZero32 staticPub then
      none
    else
      let sym0 := NoiseSymState.init noiseIKProtocolName
      let sym1 := sym0.mixHash prologue
      let sym2 := sym1.mixHash respStaticPub
      some
        { sym := sym2
          staticPriv := staticPriv
          staticPub := staticPub
          ephemPriv := none
          ephemPub := none
          respStaticPub := respStaticPub }

/-- Send `Noise_IK` Msg 1 (`-> e, es, s, ss` + encrypted `payload`). Fails closed if
Msg 1 was already sent, if `ephemPriv` is not 32 bytes, or if any X25519 ECDH yields the
all-zero low-order output. -/
def NoiseIKInitiator.writeMsg1 (st : NoiseIKInitiator) (ephemPriv payload : List UInt8) :
    Option (NoiseIKInitiator × NoiseIKMsg1) :=
  if st.ephemPriv.isSome || ephemPriv.length != 32 then
    none
  else
    let ePub := x25519Base ephemPriv
    if isAllZero32 ePub then
      none
    else
      let sym1 := st.sym.mixHash ePub
      match x25519Checked ephemPriv st.respStaticPub with
      | none => none
      | some es =>
        let sym2 := sym1.mixKey es
        let (sym3, encStatic) := sym2.encryptAndHash st.staticPub
        match x25519Checked st.staticPriv st.respStaticPub with
        | none => none
        | some ss =>
          let sym4 := sym3.mixKey ss
          let (sym5, encPayload) := sym4.encryptAndHash payload
          some
            ( { st with sym := sym5, ephemPriv := some ephemPriv, ephemPub := some ePub }
            , { ephemPub := ePub, encryptedStatic := encStatic, encryptedPayload := encPayload } )

/-- Initialize a `Noise_IK` responder with 32-byte `staticPriv` and optional `prologue`.
Processes pre-message `<- s`. -/
def NoiseIKResponder.init (staticPriv : List UInt8)
    (prologue : List UInt8 := []) : Option NoiseIKResponder :=
  if staticPriv.length != 32 then
    none
  else
    let staticPub := x25519Base staticPriv
    if isAllZero32 staticPub then
      none
    else
      let sym0 := NoiseSymState.init noiseIKProtocolName
      let sym1 := sym0.mixHash prologue
      let sym2 := sym1.mixHash staticPub
      some
        { sym := sym2
          staticPriv := staticPriv
          staticPub := staticPub
          initEphemPub := none
          initStaticPub := none }

/-- Receive and authenticate `Noise_IK` Msg 1 (`-> e, es, s, ss` + encrypted payload).
Enforces `pinPolicy.checkStaticPin` fail-closed on the decrypted initiator static key
before computing `ss` or releasing the decrypted payload. -/
def NoiseIKResponder.readMsg1 (st : NoiseIKResponder) (pinPolicy : PeerPinPolicy)
    (msg : NoiseIKMsg1) : Option (NoiseIKResponder × List UInt8) :=
  if st.initEphemPub.isSome || st.initStaticPub.isSome then
    none
  else if msg.ephemPub.length != 32 || isAllZero32 msg.ephemPub then
    none
  else if msg.encryptedStatic.length != 48 then
    none
  else
    let sym1 := st.sym.mixHash msg.ephemPub
    match x25519Checked st.staticPriv msg.ephemPub with
    | none => none
    | some es =>
      let sym2 := sym1.mixKey es
      match sym2.decryptAndHash msg.encryptedStatic with
      | none => none
      | some (sym3, initStaticPub) =>
        if !pinPolicy.checkStaticPin initStaticPub || isAllZero32 initStaticPub then
          none
        else
          match x25519Checked st.staticPriv initStaticPub with
          | none => none
          | some ss =>
            let sym4 := sym3.mixKey ss
            match sym4.decryptAndHash msg.encryptedPayload with
            | none => none
            | some (sym5, payload) =>
              some
                ( { st with
                      sym := sym5
                      initEphemPub := some msg.ephemPub
                      initStaticPub := some initStaticPub }
                , payload )

/-- Send `Noise_IK` Msg 2 (`<- e, ee, se` + encrypted `payload`) and split into the
responder's `.established` `SecureChannelState` (`sym.split false maxNonce`). -/
def NoiseIKResponder.writeMsg2 (st : NoiseIKResponder) (ephemPriv payload : List UInt8)
    (maxNonce : Nat := 2 ^ 32) : Option (NoiseSymState × SecureChannelState × NoiseIKMsg2) :=
  match st.initEphemPub, st.initStaticPub with
  | some iePub, some isPub =>
    if ephemPriv.length != 32 then
      none
    else
      let rePub := x25519Base ephemPriv
      if isAllZero32 rePub then
        none
      else
        let sym1 := st.sym.mixHash rePub
        match x25519Checked ephemPriv iePub with
        | none => none
        | some ee =>
          let sym2 := sym1.mixKey ee
          match x25519Checked ephemPriv isPub with
          | none => none
          | some se =>
            let sym3 := sym2.mixKey se
            let (sym4, encPayload) := sym3.encryptAndHash payload
            let chan := sym4.split false maxNonce
            some (sym4, chan, { ephemPub := rePub, encryptedPayload := encPayload })
  | _, _ => none

/-- Receive and authenticate `Noise_IK` Msg 2 (`<- e, ee, se` + encrypted payload) and split
into the initiator's `.established` `SecureChannelState` (`sym.split true maxNonce`). -/
def NoiseIKInitiator.readMsg2 (st : NoiseIKInitiator) (msg : NoiseIKMsg2)
    (maxNonce : Nat := 2 ^ 32) : Option (NoiseSymState × SecureChannelState × List UInt8) :=
  match st.ephemPriv with
  | none => none
  | some iePriv =>
    if msg.ephemPub.length != 32 || isAllZero32 msg.ephemPub then
      none
    else
      let sym1 := st.sym.mixHash msg.ephemPub
      match x25519Checked iePriv msg.ephemPub with
      | none => none
      | some ee =>
        let sym2 := sym1.mixKey ee
        match x25519Checked st.staticPriv msg.ephemPub with
        | none => none
        | some se =>
          let sym3 := sym2.mixKey se
          match sym3.decryptAndHash msg.encryptedPayload with
          | none => none
          | some (sym4, payload) =>
            let chan := sym4.split true maxNonce
            some (sym4, chan, payload)

/-! ## 4. Full `Noise_XX` Handshake (`-> e; <- e, ee, s, es; -> s, se`) with Ed25519 Pinning -/

/-- Participant role in a `Noise_XX` handshake. -/
inductive NoiseXXRole where
  | initiator
  | responder
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Wire message 1 of `Noise_XX` (`-> e` + cleartext payload hashed into `h`). -/
structure NoiseXXMsg1 where
  ephemPub : List UInt8
  payload  : List UInt8
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Wire message 2 of `Noise_XX` (`<- e, ee, s, es` + AEAD-encrypted responder
`PeerIdentityCert` and application payload). -/
structure NoiseXXMsg2 where
  ephemPub         : List UInt8
  encryptedStatic  : List UInt8
  encryptedPayload : List UInt8
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Wire message 3 of `Noise_XX` (`-> s, se` + AEAD-encrypted initiator
`PeerIdentityCert` and application payload). -/
structure NoiseXXMsg3 where
  encryptedStatic  : List UInt8
  encryptedPayload : List UInt8
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- `Noise_XX` initiator state carrying its own static key and `PeerIdentityCert`. -/
structure NoiseXXInitiator where
  sym           : NoiseSymState
  staticPriv    : List UInt8
  staticPub     : List UInt8
  cert          : PeerIdentityCert
  ephemPriv     : Option (List UInt8)
  ephemPub      : Option (List UInt8)
  respEphemPub  : Option (List UInt8)
  respStaticPub : Option (List UInt8)
  respCert      : Option PeerIdentityCert
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- `Noise_XX` responder state carrying its own static key and `PeerIdentityCert`. -/
structure NoiseXXResponder where
  sym           : NoiseSymState
  staticPriv    : List UInt8
  staticPub     : List UInt8
  cert          : PeerIdentityCert
  ephemPriv     : Option (List UInt8)
  ephemPub      : Option (List UInt8)
  initEphemPub  : Option (List UInt8)
  initStaticPub : Option (List UInt8)
  initCert      : Option PeerIdentityCert
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Initialize a `Noise_XX` initiator, checking that `staticPriv` is 32 bytes, `staticPub`
is non-zero, and `cert` is well-formed and bound to `staticPub`. -/
def NoiseXXInitiator.init (staticPriv : List UInt8) (cert : PeerIdentityCert)
    (prologue : List UInt8 := []) : Option NoiseXXInitiator :=
  if staticPriv.length != 32 then
    none
  else
    let staticPub := x25519Base staticPriv
    if isAllZero32 staticPub then
      none
    else if !ctEqBytes cert.staticX25519Pub staticPub ||
            cert.ed25519Pub.length != 32 || cert.bindingSig.length != 64 then
      none
    else
      let sym1 := (NoiseSymState.init noiseXXProtocolName).mixHash prologue
      some
        { sym := sym1
          staticPriv := staticPriv
          staticPub := staticPub
          cert := cert
          ephemPriv := none
          ephemPub := none
          respEphemPub := none
          respStaticPub := none
          respCert := none }

/-- Initialize a `Noise_XX` responder, checking that `staticPriv` is 32 bytes, `staticPub`
is non-zero, and `cert` is well-formed and bound to `staticPub`. -/
def NoiseXXResponder.init (staticPriv : List UInt8) (cert : PeerIdentityCert)
    (prologue : List UInt8 := []) : Option NoiseXXResponder :=
  if staticPriv.length != 32 then
    none
  else
    let staticPub := x25519Base staticPriv
    if isAllZero32 staticPub then
      none
    else if !ctEqBytes cert.staticX25519Pub staticPub ||
            cert.ed25519Pub.length != 32 || cert.bindingSig.length != 64 then
      none
    else
      let sym1 := (NoiseSymState.init noiseXXProtocolName).mixHash prologue
      some
        { sym := sym1
          staticPriv := staticPriv
          staticPub := staticPub
          cert := cert
          ephemPriv := none
          ephemPub := none
          initEphemPub := none
          initStaticPub := none
          initCert := none }

/-- Send `Noise_XX` Msg 1 (`-> e` + cleartext `payload`). -/
def NoiseXXInitiator.writeMsg1 (st : NoiseXXInitiator) (ephemPriv payload : List UInt8) :
    Option (NoiseXXInitiator × NoiseXXMsg1) :=
  if st.ephemPriv.isSome || ephemPriv.length != 32 then
    none
  else
    let ePub := x25519Base ephemPriv
    if isAllZero32 ePub then
      none
    else
      let sym1 := st.sym.mixHash ePub
      let (sym2, outPayload) := sym1.encryptAndHash payload
      some
        ( { st with sym := sym2, ephemPriv := some ephemPriv, ephemPub := some ePub }
        , { ephemPub := ePub, payload := outPayload } )

/-- Receive `Noise_XX` Msg 1 (`-> e` + cleartext payload). -/
def NoiseXXResponder.readMsg1 (st : NoiseXXResponder) (msg : NoiseXXMsg1) :
    Option (NoiseXXResponder × List UInt8) :=
  if st.initEphemPub.isSome || msg.ephemPub.length != 32 || isAllZero32 msg.ephemPub then
    none
  else
    let sym1 := st.sym.mixHash msg.ephemPub
    match sym1.decryptAndHash msg.payload with
    | none => none
    | some (sym2, payload) =>
      some ({ st with sym := sym2, initEphemPub := some msg.ephemPub }, payload)

/-- Send `Noise_XX` Msg 2 (`<- e, ee, s, es` + AEAD-encrypted `st.cert.encode ++ appPayload`). -/
def NoiseXXResponder.writeMsg2 (st : NoiseXXResponder) (ephemPriv appPayload : List UInt8) :
    Option (NoiseXXResponder × NoiseXXMsg2) :=
  if st.ephemPriv.isSome || ephemPriv.length != 32 then
    none
  else
    match st.initEphemPub with
    | none => none
    | some iePub =>
      let rePub := x25519Base ephemPriv
      if isAllZero32 rePub then
        none
      else
        let sym1 := st.sym.mixHash rePub
        match x25519Checked ephemPriv iePub with
        | none => none
        | some ee =>
          let sym2 := sym1.mixKey ee
          let (sym3, encStatic) := sym2.encryptAndHash st.staticPub
          match x25519Checked st.staticPriv iePub with
          | none => none
          | some es =>
            let sym4 := sym3.mixKey es
            let rawPayload := st.cert.encode ++ appPayload
            let (sym5, encPayload) := sym4.encryptAndHash rawPayload
            some
              ( { st with sym := sym5, ephemPriv := some ephemPriv, ephemPub := some rePub }
              , { ephemPub := rePub, encryptedStatic := encStatic, encryptedPayload := encPayload } )

/-- Receive `Noise_XX` Msg 2 (`<- e, ee, s, es`): decrypts responder's static key and
`PeerIdentityCert`, binds `respCert.staticX25519Pub == rsPub`, and enforces
`pinPolicy.checkPeerCert respCert` fail-closed. -/
def NoiseXXInitiator.readMsg2 (st : NoiseXXInitiator) (pinPolicy : PeerPinPolicy)
    (msg : NoiseXXMsg2) : Option (NoiseXXInitiator × PeerIdentityCert × List UInt8) :=
  if st.respEphemPub.isSome || st.respStaticPub.isSome then
    none
  else if msg.ephemPub.length != 32 || isAllZero32 msg.ephemPub then
    none
  else if msg.encryptedStatic.length != 48 then
    none
  else
    match st.ephemPriv with
    | none => none
    | some iePriv =>
      let sym1 := st.sym.mixHash msg.ephemPub
      match x25519Checked iePriv msg.ephemPub with
      | none => none
      | some ee =>
        let sym2 := sym1.mixKey ee
        match sym2.decryptAndHash msg.encryptedStatic with
        | none => none
        | some (sym3, rsPub) =>
          if rsPub.length != 32 || isAllZero32 rsPub then
            none
          else
            match x25519Checked iePriv rsPub with
            | none => none
            | some es =>
              let sym4 := sym3.mixKey es
              match sym4.decryptAndHash msg.encryptedPayload with
              | none => none
              | some (sym5, rawPayload) =>
                if rawPayload.length < 128 then
                  none
                else
                  match PeerIdentityCert.decode (rawPayload.take 128) with
                  | none => none
                  | some respCert =>
                    if !ctEqBytes respCert.staticX25519Pub rsPub then
                      none
                    else if !pinPolicy.checkPeerCert respCert then
                      none
                    else
                      some
                        ( { st with
                              sym := sym5
                              respEphemPub := some msg.ephemPub
                              respStaticPub := some rsPub
                              respCert := some respCert }
                        , respCert
                        , rawPayload.drop 128 )

/-- Send `Noise_XX` Msg 3 (`-> s, se` + AEAD-encrypted `st.cert.encode ++ appPayload`) and
split into the initiator's `.established` `SecureChannelState`. -/
def NoiseXXInitiator.writeMsg3 (st : NoiseXXInitiator) (appPayload : List UInt8)
    (maxNonce : Nat := 2 ^ 32) : Option (NoiseSymState × SecureChannelState × NoiseXXMsg3) :=
  match st.respEphemPub, st.respCert with
  | some rePub, some _ =>
    let (sym1, encStatic) := st.sym.encryptAndHash st.staticPub
    match x25519Checked st.staticPriv rePub with
    | none => none
    | some se =>
      let sym2 := sym1.mixKey se
      let rawPayload := st.cert.encode ++ appPayload
      let (sym3, encPayload) := sym2.encryptAndHash rawPayload
      let chan := sym3.split true maxNonce
      some (sym3, chan, { encryptedStatic := encStatic, encryptedPayload := encPayload })
  | _, _ => none

/-- Receive `Noise_XX` Msg 3 (`-> s, se`): decrypts initiator's static key and
`PeerIdentityCert`, binds `initCert.staticX25519Pub == isPub`, enforces
`pinPolicy.checkPeerCert initCert` fail-closed, and splits into the responder's
`.established` `SecureChannelState`. -/
def NoiseXXResponder.readMsg3 (st : NoiseXXResponder) (pinPolicy : PeerPinPolicy)
    (msg : NoiseXXMsg3) (maxNonce : Nat := 2 ^ 32) :
    Option (NoiseSymState × SecureChannelState × PeerIdentityCert × List UInt8) :=
  if msg.encryptedStatic.length != 48 then
    none
  else
    match st.ephemPriv with
    | none => none
    | some rePriv =>
      match st.sym.decryptAndHash msg.encryptedStatic with
      | none => none
      | some (sym1, isPub) =>
        if isPub.length != 32 || isAllZero32 isPub then
          none
        else
          match x25519Checked rePriv isPub with
          | none => none
          | some se =>
            let sym2 := sym1.mixKey se
            match sym2.decryptAndHash msg.encryptedPayload with
            | none => none
            | some (sym3, rawPayload) =>
              if rawPayload.length < 128 then
                none
              else
                match PeerIdentityCert.decode (rawPayload.take 128) with
                | none => none
                | some initCert =>
                  if !ctEqBytes initCert.staticX25519Pub isPub then
                    none
                  else if !pinPolicy.checkPeerCert initCert then
                    none
                  else
                    let chan := sym3.split false maxNonce
                    some (sym3, chan, initCert, rawPayload.drop 128)

/-! ## 5. Noise §4.2 Symmetric Rekeying (`rekeyKey`, `rekeyTx`, `rekeyRx`, `rekeyBoth`) -/

/-- Noise Protocol Framework §4.2 one-way symmetric key ratcheting:
`REKEY(k) = ENCRYPT(k, 2^64 - 1, "", 0^32)[0..32]`. -/
def rekeyKey (k : List UInt8) : List UInt8 :=
  (aeadSeal k (encodeNonce96 (2 ^ 64 - 1)) [] (List.replicate 32 0)).take 32

/-- `rekeyKey` always produces an exact 32-byte key. -/
theorem rekeyKey_length (k : List UInt8) : (rekeyKey k).length = 32 := by
  unfold rekeyKey
  rw [List.length_take, aeadSeal_length]
  simp

/-- Fail-closed outbound rekey on `SecureChannelState`: ratchets `txKey` via `rekeyKey`
and resets `txNonce := 0` iff `st.phase = .established`. -/
def _root_.IxOS.NetCrypto.SecureChannelState.rekeyTx (st : SecureChannelState) :
    Option SecureChannelState :=
  if st.phase == .established then
    some { st with txKey := rekeyKey st.txKey, txNonce := 0 }
  else
    none

/-- Fail-closed inbound rekey on `SecureChannelState`: ratchets `rxKey` via `rekeyKey`
and resets `rxNonce := 0` iff `st.phase = .established`. -/
def _root_.IxOS.NetCrypto.SecureChannelState.rekeyRx (st : SecureChannelState) :
    Option SecureChannelState :=
  if st.phase == .established then
    some { st with rxKey := rekeyKey st.rxKey, rxNonce := 0 }
  else
    none

/-- Fail-closed bidirectional rekey on `SecureChannelState`: ratchets both `txKey` and
`rxKey` via `rekeyKey` and resets both `txNonce` and `rxNonce` to `0` iff
`st.phase = .established`. -/
def _root_.IxOS.NetCrypto.SecureChannelState.rekeyBoth (st : SecureChannelState) :
    Option SecureChannelState :=
  if st.phase == .established then
    some { st with
             txKey := rekeyKey st.txKey
             rxKey := rekeyKey st.rxKey
             txNonce := 0
             rxNonce := 0 }
  else
    none

/-- Top-level alias for `SecureChannelState.rekeyTx`. -/
abbrev rekeyTx (st : SecureChannelState) : Option SecureChannelState := st.rekeyTx

/-- Top-level alias for `SecureChannelState.rekeyRx`. -/
abbrev rekeyRx (st : SecureChannelState) : Option SecureChannelState := st.rekeyRx

/-- Top-level alias for `SecureChannelState.rekeyBoth`. -/
abbrev rekeyChannel (st : SecureChannelState) : Option SecureChannelState := st.rekeyBoth

/-- Fail-closed rekey rejection: whenever `st.phase ≠ .established`, all three rekey
operations return `none`. -/
theorem rekey_rejects_unestablished (st : SecureChannelState) (h : st.phase ≠ .established) :
    st.rekeyTx = none ∧ st.rekeyRx = none ∧ st.rekeyBoth = none := by
  have hbeq : (st.phase == .established) = false := beq_false_of_ne h
  refine ⟨?_, ?_, ?_⟩
  · unfold SecureChannelState.rekeyTx; simp [hbeq]
  · unfold SecureChannelState.rekeyRx; simp [hbeq]
  · unfold SecureChannelState.rekeyBoth; simp [hbeq]

/-- Sequential `rekeyTx` followed by `rekeyRx` equals `rekeyBoth` on every state. -/
theorem rekeyBoth_eq_tx_then_rx (st : SecureChannelState) :
    (st.rekeyTx >>= SecureChannelState.rekeyRx) = st.rekeyBoth := by
  rcases st with ⟨phase, txKey, rxKey, txNonce, rxNonce, maxNonce⟩
  cases phase <;> rfl

/-- **Universal Rekey Pairing Preservation (`rekeyBoth_preserves_pairing`)**:
rekeying paired established channels `(tx, rx)` (`tx.txKey = rx.rxKey`,
`tx.rxKey = rx.txKey`) yields paired established channels `(tx', rx')` with matching
32-byte ratcheted keys and zero nonces, immediately ready for `secureChannel_roundtrip`. -/
theorem rekeyBoth_preserves_pairing (tx rx : SecureChannelState)
    (htxPhase : tx.phase = .established)
    (hrxPhase : rx.phase = .established)
    (hkeyAB : tx.txKey = rx.rxKey)
    (hkeyBA : tx.rxKey = rx.txKey) :
    ∃ tx' rx',
      tx.rekeyBoth = some tx' ∧
      rx.rekeyBoth = some rx' ∧
      tx'.phase = .established ∧
      rx'.phase = .established ∧
      tx'.txKey = rx'.rxKey ∧
      tx'.rxKey = rx'.txKey ∧
      tx'.txKey.length = 32 ∧
      tx'.rxKey.length = 32 ∧
      tx'.txNonce = 0 ∧
      tx'.rxNonce = 0 ∧
      rx'.txNonce = 0 ∧
      rx'.rxNonce = 0 ∧
      tx'.maxNonce = tx.maxNonce ∧
      rx'.maxNonce = rx.maxNonce := by
  rcases tx with ⟨p1, txK1, rxK1, tn1, rn1, mn1⟩
  rcases rx with ⟨p2, txK2, rxK2, tn2, rn2, mn2⟩
  dsimp only at htxPhase hrxPhase hkeyAB hkeyBA
  subst htxPhase; subst hrxPhase; subst hkeyAB; subst hkeyBA
  generalize hk1 : rekeyKey txK1 = rk1
  generalize hk2 : rekeyKey rxK1 = rk2
  have hl1 : rk1.length = 32 := hk1 ▸ rekeyKey_length txK1
  have hl2 : rk2.length = 32 := hk2 ▸ rekeyKey_length rxK1
  refine ⟨{ phase := .established, txKey := rk1, rxKey := rk2,
            txNonce := 0, rxNonce := 0, maxNonce := mn1 },
          { phase := .established, txKey := rk2, rxKey := rk1,
            txNonce := 0, rxNonce := 0, maxNonce := mn2 },
          ?_, ?_, rfl, rfl, rfl, rfl, hl1, hl2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold SecureChannelState.rekeyBoth; simp only [beq_self_eq_true, ↓reduceIte, hk1, hk2]
  · unfold SecureChannelState.rekeyBoth; simp only [beq_self_eq_true, ↓reduceIte, hk1, hk2]

/-- **Universal Post-Rekey Bidirectional Roundtrip (`rekeyBoth_roundtrip`)**:
immediately after `rekeyBoth`, paired established channels with `0 < maxNonce` roundtrip
arbitrary authenticated frames in both directions. -/
theorem rekeyBoth_roundtrip (tx rx : SecureChannelState) (aad pt : List UInt8)
    (htxPhase : tx.phase = .established)
    (hrxPhase : rx.phase = .established)
    (hkeyAB : tx.txKey = rx.rxKey)
    (hkeyBA : tx.rxKey = rx.txKey)
    (htxMax : 0 < tx.maxNonce)
    (hrxMax : 0 < rx.maxNonce) :
    ∃ tx1 rx1 tx2 frame rx2,
      tx.rekeyBoth = some tx1 ∧
      rx.rekeyBoth = some rx1 ∧
      tx1.sealFrame aad pt = some (tx2, frame) ∧
      rx1.openFrame aad frame = some (rx2, pt) ∧
      tx2.txNonce = 1 ∧
      rx2.rxNonce = 1 := by
  rcases rekeyBoth_preserves_pairing tx rx htxPhase hrxPhase hkeyAB hkeyBA with
    ⟨tx1, rx1, hrt, hrr, hp1, hp2, hkAB', _, _, _, htn1, _, _, hrn1, htm, hrm⟩
  have htxLt : tx1.txNonce < tx1.maxNonce := by omega
  have hrxLt : rx1.rxNonce < rx1.maxNonce := by omega
  rcases secureChannel_roundtrip tx1 rx1 aad pt hp1 hp2 hkAB' (by omega) htxLt hrxLt with
    ⟨tx2, frame, rx2, hs, ho, hti, hri⟩
  exact ⟨tx1, rx1, tx2, frame, rx2, hrt, hrr, hs, ho, by omega, by omega⟩

/-! ### Fast Single-Block ChaCha20 Helper & Concrete Forward-Secrecy Key Separation -/

private theorem chacha20XorFuel_le64 (key nonce : List UInt8) (fuel : Nat)
    (counter : UInt32) (input : List UInt8) (hfuel : 1 ≤ fuel)
    (hpos : 0 < input.length) (hle : input.length ≤ 64) :
    chacha20XorFuel key nonce fuel counter input =
      xorBytes input (chacha20Block key counter nonce) := by
  cases fuel with
  | zero => omega
  | succ f =>
    cases input with
    | nil => simp at hpos
    | cons b bs =>
      simp only [chacha20XorFuel]
      rw [List.take_of_length_le hle, List.drop_eq_nil_of_le hle]
      have hnil : chacha20XorFuel key nonce f (counter + 1) [] = [] := by cases f <;> rfl
      rw [hnil, List.append_nil]

private theorem chacha20Xor_le64 (key : List UInt8) (counter : UInt32) (nonce input : List UInt8)
    (hpos : 0 < input.length) (hle : input.length ≤ 64) :
    chacha20Xor key counter nonce input =
      xorBytes input (chacha20Block key counter nonce) :=
  chacha20XorFuel_le64 key nonce input.length counter input hpos hpos hle

private def maxNonce96Bytes : List UInt8 :=
  [0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]

private theorem encodeNonce96_max : encodeNonce96 (2 ^ 64 - 1) = maxNonce96Bytes := by
  decide +kernel

private theorem take_append_eq_left {α : Type} (a b : List α) (n : Nat) (h : a.length = n) :
    (a ++ b).take n = a := by
  rw [← h, List.take_left]

private theorem rekeyKey_eq_xor (k : List UInt8) :
    rekeyKey k = xorBytes (List.replicate 32 0) (chacha20Block k 1 maxNonce96Bytes) := by
  unfold rekeyKey aeadSeal
  rw [encodeNonce96_max]
  have hctLen : (chacha20Xor k 1 maxNonce96Bytes (List.replicate 32 0)).length = 32 := by
    rw [chacha20Xor_length]; rfl
  rw [take_append_eq_left _ _ 32 hctLen]
  exact chacha20Xor_le64 k 1 maxNonce96Bytes (List.replicate 32 0)
    (by decide) (by decide)

private def rekeyedSunscreenKey : List UInt8 :=
  [ 0x36, 0xe4, 0x60, 0x08, 0xeb, 0x03, 0x07, 0x44
  , 0x0e, 0x53, 0x38, 0x02, 0x52, 0xff, 0x08, 0xac
  , 0xee, 0x37, 0xf7, 0x55, 0xa4, 0x97, 0xac, 0x7c
  , 0x35, 0xed, 0xb2, 0x7a, 0x75, 0xe7, 0x84, 0xde ]

private def oldFrameOtk : List UInt8 :=
  [ 0xf4, 0xfa, 0x2f, 0xcd, 0xf7, 0x2b, 0x1e, 0xde
  , 0xcd, 0x98, 0xae, 0xb7, 0x63, 0x7c, 0xaf, 0xfb
  , 0x89, 0xeb, 0x57, 0xe2, 0xb2, 0xbf, 0x2d, 0x06
  , 0xeb, 0xab, 0xc0, 0xe5, 0x8a, 0xb9, 0x1e, 0x46 ]

private def oldFrameB1 : List UInt8 :=
  [ 0x2a, 0x5c, 0x1a, 0xad, 0x3e, 0x5a, 0xee, 0xcb
  , 0xcd, 0x31, 0x25, 0xff, 0xa4, 0xdd, 0xad, 0x2a
  , 0x76, 0xc8, 0x6a, 0xb9, 0xc3, 0x7a, 0xc1, 0x68
  , 0xa7, 0x32, 0x52, 0xa6, 0x13, 0x18, 0x0b, 0x8b
  , 0x14, 0x8b, 0x5b, 0x62, 0xde, 0x5c, 0x4f, 0x6c
  , 0x83, 0x24, 0x5f, 0x4d, 0x60, 0xc8, 0xb0, 0x90
  , 0x97, 0xb2, 0xed, 0xe5, 0x7b, 0xd7, 0x14, 0x28
  , 0x2f, 0xb0, 0x0e, 0xdf, 0x5a, 0x68, 0x18, 0x29 ]

private def oldFrameCt : List UInt8 := [0x63, 0x24, 0x55, 0xfe]

private def oldFrameTag : List UInt8 :=
  [ 0xdb, 0x8d, 0x38, 0x5c, 0x1c, 0xf9, 0x45, 0xca
  , 0x99, 0x7f, 0xdc, 0x16, 0xe7, 0xb5, 0x45, 0xd7 ]

private def rekeyedOtk0 : List UInt8 :=
  [ 0x21, 0x47, 0xdf, 0x05, 0x6e, 0xac, 0xf2, 0x6f
  , 0xb1, 0x86, 0x02, 0xf8, 0x92, 0xd4, 0xa2, 0xbf
  , 0x53, 0x4d, 0xf5, 0x24, 0x82, 0x41, 0xa5, 0x1b
  , 0x4a, 0xb2, 0x02, 0x22, 0xae, 0x40, 0xfa, 0xea ]

private def rekeyedTag0 : List UInt8 :=
  [ 0x21, 0x5a, 0xd3, 0xdd, 0x7e, 0x12, 0x56, 0x1b
  , 0xdd, 0x1b, 0xec, 0x8d, 0x0e, 0xa4, 0xe9, 0x6a ]

private theorem rekeyKey_sunscreen_eq :
    rekeyKey rfc8439SunscreenKey = rekeyedSunscreenKey := by
  rw [rekeyKey_eq_xor]
  rfl

/-- **Concrete Forward-Secrecy Key Separation (`rekeyKey_rejects_old_key_frame`)**:
a frame sealed under `rfc8439SunscreenKey` opens cleanly under the original key, whereas
`rekeyKey rfc8439SunscreenKey ≠ rfc8439SunscreenKey` and both raw `aeadOpen` and the
rekeyed `SecureChannelState` reject that exact pre-rekey frame (`none`). -/
theorem rekeyKey_rejects_old_key_frame :
    let pair := SecureChannelState.mkPaired rfc8439SunscreenKey rfc8439BlockTestKey 100
    rekeyKey rfc8439SunscreenKey ≠ rfc8439SunscreenKey ∧
    ∃ tx1 frame0 rxRekeyed,
      pair.1.sealFrame replayTestAad replayTestPt = some (tx1, frame0) ∧
      pair.2.rekeyBoth = some rxRekeyed ∧
      aeadOpen (rekeyKey rfc8439SunscreenKey) (encodeNonce96 0) replayTestAad frame0 = none ∧
      rxRekeyed.openFrame replayTestAad frame0 = none := by
  have hneKey : rekeyKey rfc8439SunscreenKey ≠ rfc8439SunscreenKey := by
    rw [rekeyKey_sunscreen_eq]; decide
  have hotk0 : poly1305KeyGen rfc8439SunscreenKey (encodeNonce96 0) = oldFrameOtk := rfl
  have hb1 : chacha20Block rfc8439SunscreenKey 1 (encodeNonce96 0) = oldFrameB1 := rfl
  have hct : chacha20Xor rfc8439SunscreenKey 1 (encodeNonce96 0) replayTestPt = oldFrameCt := by
    rw [chacha20Xor_le64 _ _ _ _ (by decide) (by decide), hb1]; rfl
  have htag0 : poly1305Mac oldFrameOtk (aeadMacData replayTestAad oldFrameCt) = oldFrameTag := rfl
  have hframe0 :
      aeadSeal rfc8439SunscreenKey (encodeNonce96 0) replayTestAad replayTestPt =
        oldFrameCt ++ oldFrameTag := by
    unfold aeadSeal; dsimp only; rw [hotk0, hct, htag0]
  have hrotk : poly1305KeyGen rekeyedSunscreenKey (encodeNonce96 0) = rekeyedOtk0 := rfl
  have hrtag : poly1305Mac rekeyedOtk0 (aeadMacData replayTestAad oldFrameCt) = rekeyedTag0 := rfl
  have htagNe :
      oldFrameTag ≠
        poly1305Mac (poly1305KeyGen rekeyedSunscreenKey (encodeNonce96 0))
          (aeadMacData replayTestAad oldFrameCt) := by
    rw [hrotk, hrtag]; decide
  have hopenNone :
      aeadOpen (rekeyKey rfc8439SunscreenKey) (encodeNonce96 0) replayTestAad
        (oldFrameCt ++ oldFrameTag) = none := by
    rw [rekeyKey_sunscreen_eq]
    exact aeadOpen_rejects_corrupted_tag rekeyedSunscreenKey (encodeNonce96 0)
      replayTestAad oldFrameCt oldFrameTag rfl htagNe
  dsimp only [SecureChannelState.mkPaired]
  refine ⟨hneKey,
    { phase := .established, txKey := rfc8439SunscreenKey, rxKey := rfc8439BlockTestKey,
      txNonce := 1, rxNonce := 0, maxNonce := 100 },
    oldFrameCt ++ oldFrameTag,
    { phase := .established, txKey := rekeyKey rfc8439BlockTestKey,
      rxKey := rekeyKey rfc8439SunscreenKey, txNonce := 0, rxNonce := 0, maxNonce := 100 },
    ?_, rfl, hopenNone, ?_⟩
  · unfold SecureChannelState.sealFrame
    dsimp only
    rw [hframe0]
    rfl
  · unfold SecureChannelState.openFrame
    dsimp only
    rw [hopenNone]
    rfl

/-! ## 6. Universal Symbolic Handshake Agreement & Fail-Closed Security Theorems -/

/-- **Universal `Noise_IK` Bilateral Agreement (`noiseIK_bilateral_symbolic`)**:
for ANY valid 32-byte keypairs `(initStaticPriv, initEphemPriv, respStaticPriv, respEphemPriv)`
whose public keys are non-zero and whose four X25519 DH computations (`es`, `ss`, `ee`, `se`)
agree bilaterally, ANY `prologue`, `msg1Payload`, `msg2Payload`, `maxNonce`, and ANY
`pinPolicy` containing `initStaticPub`:
1. Both handshake state machines initialize and exchange `Msg1` and `Msg2` cleanly;
2. Both payloads are recovered identically;
3. Both sides derive the exact same final `NoiseSymState` (`symInit = symResp`, hence
   identical transcript hash `h` and chaining key `ck`);
4. Both sides split into paired `.established` `SecureChannelState`s with zero nonces. -/
theorem noiseIK_bilateral_symbolic
    (initStaticPriv initEphemPriv respStaticPriv respEphemPriv : List UInt8)
    (initStaticPub initEphemPub respStaticPub respEphemPub : List UInt8)
    (sharedES sharedSS sharedEE sharedSE : List UInt8)
    (prologue msg1Payload msg2Payload : List UInt8)
    (pinPolicy : PeerPinPolicy) (maxNonce : Nat)
    (hisLen : initStaticPriv.length = 32)
    (hieLen : initEphemPriv.length = 32)
    (hrsLen : respStaticPriv.length = 32)
    (hreLen : respEphemPriv.length = 32)
    (hisPub : x25519Base initStaticPriv = initStaticPub)
    (hiePub : x25519Base initEphemPriv = initEphemPub)
    (hrsPub : x25519Base respStaticPriv = respStaticPub)
    (hrePub : x25519Base respEphemPriv = respEphemPub)
    (hisNZ : isAllZero32 initStaticPub = false)
    (hieNZ : isAllZero32 initEphemPub = false)
    (hrsNZ : isAllZero32 respStaticPub = false)
    (hreNZ : isAllZero32 respEphemPub = false)
    (hesI : x25519Checked initEphemPriv respStaticPub = some sharedES)
    (hesR : x25519Checked respStaticPriv initEphemPub = some sharedES)
    (hssI : x25519Checked initStaticPriv respStaticPub = some sharedSS)
    (hssR : x25519Checked respStaticPriv initStaticPub = some sharedSS)
    (heeI : x25519Checked initEphemPriv respEphemPub = some sharedEE)
    (heeR : x25519Checked respEphemPriv initEphemPub = some sharedEE)
    (hseI : x25519Checked initStaticPriv respEphemPub = some sharedSE)
    (hseR : x25519Checked respEphemPriv initStaticPub = some sharedSE)
    (hpin : initStaticPub ∈ pinPolicy.allowedStaticKeys) :
    ∃ i0 i1 msg1 r0 r1 symResp chanResp msg2 symInit chanInit,
      NoiseIKInitiator.init initStaticPriv respStaticPub prologue = some i0 ∧
      i0.writeMsg1 initEphemPriv msg1Payload = some (i1, msg1) ∧
      NoiseIKResponder.init respStaticPriv prologue = some r0 ∧
      r0.readMsg1 pinPolicy msg1 = some (r1, msg1Payload) ∧
      r1.writeMsg2 respEphemPriv msg2Payload maxNonce = some (symResp, chanResp, msg2) ∧
      i1.readMsg2 msg2 maxNonce = some (symInit, chanInit, msg2Payload) ∧
      symInit = symResp ∧
      symInit.h = symResp.h ∧
      chanInit.phase = .established ∧
      chanResp.phase = .established ∧
      chanInit.txKey = chanResp.rxKey ∧
      chanInit.rxKey = chanResp.txKey ∧
      chanInit.txKey.length = 32 ∧
      chanInit.rxKey.length = 32 ∧
      chanInit.txNonce = 0 ∧
      chanInit.rxNonce = 0 ∧
      chanResp.txNonce = 0 ∧
      chanResp.rxNonce = 0 ∧
      chanInit.maxNonce = maxNonce ∧
      chanResp.maxNonce = maxNonce := by
  have hisPubLen : initStaticPub.length = 32 := by rw [← hisPub]; exact x25519Base_length _
  have hiePubLen : initEphemPub.length = 32 := by rw [← hiePub]; exact x25519Base_length _
  have hrsPubLen : respStaticPub.length = 32 := by rw [← hrsPub]; exact x25519Base_length _
  have hrePubLen : respEphemPub.length = 32 := by rw [← hrePub]; exact x25519Base_length _
  let symBase := ((NoiseSymState.init noiseIKProtocolName).mixHash prologue).mixHash respStaticPub
  let sym1 := symBase.mixHash initEphemPub
  let sym2 := sym1.mixKey sharedES
  rcases noiseSym_encrypt_decrypt_roundtrip sym2 initStaticPub with
    ⟨sym3, encStatic, hencS, hdecS, _, _⟩
  have hencSLen : encStatic.length = 48 := by
    have hmk := noiseSym_mixKey_props sym1 sharedES
    rcases hmk.2.2 with ⟨k', hk', _⟩
    have hlen := noiseSym_encryptAndHash_length_keyed sym2 k' initStaticPub hk'
    have hpair : (sym2.encryptAndHash initStaticPub).2 = encStatic := by rw [hencS]
    rw [hpair, hisPubLen] at hlen
    exact hlen
  let sym4 := sym3.mixKey sharedSS
  rcases noiseSym_encrypt_decrypt_roundtrip sym4 msg1Payload with
    ⟨sym5, encP1, hencP1, hdecP1, _, _⟩
  let sym6 := sym5.mixHash respEphemPub
  let sym7 := sym6.mixKey sharedEE
  let sym8 := sym7.mixKey sharedSE
  rcases noiseSym_encrypt_decrypt_roundtrip sym8 msg2Payload with
    ⟨sym9, encP2, hencP2, hdecP2, _, _⟩
  let i0 : NoiseIKInitiator :=
    { sym := symBase, staticPriv := initStaticPriv, staticPub := initStaticPub,
      ephemPriv := none, ephemPub := none, respStaticPub := respStaticPub }
  let i1 : NoiseIKInitiator :=
    { sym := sym5, staticPriv := initStaticPriv, staticPub := initStaticPub,
      ephemPriv := some initEphemPriv, ephemPub := some initEphemPub,
      respStaticPub := respStaticPub }
  let msg1 : NoiseIKMsg1 :=
    { ephemPub := initEphemPub, encryptedStatic := encStatic, encryptedPayload := encP1 }
  let r0 : NoiseIKResponder :=
    { sym := symBase, staticPriv := respStaticPriv, staticPub := respStaticPub,
      initEphemPub := none, initStaticPub := none }
  let r1 : NoiseIKResponder :=
    { sym := sym5, staticPriv := respStaticPriv, staticPub := respStaticPub,
      initEphemPub := some initEphemPub, initStaticPub := some initStaticPub }
  let msg2 : NoiseIKMsg2 :=
    { ephemPub := respEphemPub, encryptedPayload := encP2 }
  let chanResp := sym9.split false maxNonce
  let chanInit := sym9.split true maxNonce
  have hpinTrue : pinPolicy.checkStaticPin initStaticPub = true := by
    unfold PeerPinPolicy.checkStaticPin
    simp [hisPubLen, (bytesInList_iff _ _).mpr hpin]
  have hsplit := noiseSym_split_paired sym9 maxNonce
  refine ⟨i0, i1, msg1, r0, r1, sym9, chanResp, msg2, sym9, chanInit,
    ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl,
    hsplit.2.2.2.2.2.2.2.2.1, hsplit.2.2.2.2.2.2.2.2.2.1,
    hsplit.1, hsplit.2.1, hsplit.2.2.1, hsplit.2.2.2.1,
    hsplit.2.2.2.2.1, hsplit.2.2.2.2.2.1,
    hsplit.2.2.2.2.2.2.1, hsplit.2.2.2.2.2.2.2.1,
    hsplit.2.2.2.2.2.2.2.2.2.2.1, hsplit.2.2.2.2.2.2.2.2.2.2.2⟩
  · unfold NoiseIKInitiator.init
    simp only [hisLen, hrsPubLen, hrsNZ, hisPub, hisNZ, bne_self_eq_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, i0, symBase]
  · unfold NoiseIKInitiator.writeMsg1
    simp only [i0, i1, msg1, Option.isSome_none, hieLen, bne_self_eq_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hiePub, hieNZ, hesI, hssI]
    rw [show ((symBase.mixHash initEphemPub).mixKey sharedES).encryptAndHash initStaticPub =
              (sym3, encStatic) from hencS]
    dsimp only
    rw [show (sym3.mixKey sharedSS).encryptAndHash msg1Payload = (sym5, encP1) from hencP1]
  · unfold NoiseIKResponder.init
    simp only [hrsLen, hrsPub, hrsNZ, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, r0,
      symBase]
  · unfold NoiseIKResponder.readMsg1
    simp only [r0, r1, msg1, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hiePubLen, hieNZ, hencSLen, bne_self_eq_false, hesR]
    rw [show ((symBase.mixHash initEphemPub).mixKey sharedES).decryptAndHash encStatic =
              some (sym3, initStaticPub) from hdecS]
    simp only [hpinTrue, Bool.not_true, hisNZ, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hssR]
    rw [show (sym3.mixKey sharedSS).decryptAndHash encP1 = some (sym5, msg1Payload) from hdecP1]
  · unfold NoiseIKResponder.writeMsg2
    simp only [r1, msg2, hreLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hrePub, hreNZ,
      heeR, hseR]
    rw [show (((sym5.mixHash respEphemPub).mixKey sharedEE).mixKey sharedSE).encryptAndHash
              msg2Payload = (sym9, encP2) from hencP2]
  · unfold NoiseIKInitiator.readMsg2
    simp only [i1, msg2, hrePubLen, bne_self_eq_false, hreNZ, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, heeI, hseI]
    rw [show (((sym5.mixHash respEphemPub).mixKey sharedEE).mixKey sharedSE).decryptAndHash
              encP2 = some (sym9, msg2Payload) from hdecP2]

private theorem noiseIK_init_some_dest {staticPriv respStaticPub prologue : List UInt8}
    {i0 : NoiseIKInitiator}
    (h : NoiseIKInitiator.init staticPriv respStaticPub prologue = some i0) :
    i0 = { sym := ((NoiseSymState.init noiseIKProtocolName).mixHash prologue).mixHash respStaticPub
           staticPriv := staticPriv
           staticPub := x25519Base staticPriv
           ephemPriv := none
           ephemPub := none
           respStaticPub := respStaticPub } := by
  unfold NoiseIKInitiator.init at h
  by_cases h1 : (staticPriv.length != 32 || respStaticPub.length != 32 ||
                 isAllZero32 respStaticPub) = true
  · rw [ite_eq_left h1] at h; cases h
  · rw [ite_eq_right h1] at h
    dsimp only at h
    by_cases h2 : isAllZero32 (x25519Base staticPriv) = true
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h
      exact (Option.some.inj h).symm

private theorem noiseIK_resp_init_some_dest {staticPriv prologue : List UInt8}
    {r0 : NoiseIKResponder}
    (h : NoiseIKResponder.init staticPriv prologue = some r0) :
    r0 = { sym := ((NoiseSymState.init noiseIKProtocolName).mixHash prologue).mixHash
                    (x25519Base staticPriv)
           staticPriv := staticPriv
           staticPub := x25519Base staticPriv
           initEphemPub := none
           initStaticPub := none } := by
  unfold NoiseIKResponder.init at h
  by_cases h1 : (staticPriv.length != 32) = true
  · rw [ite_eq_left h1] at h; cases h
  · rw [ite_eq_right h1] at h
    dsimp only at h
    by_cases h2 : isAllZero32 (x25519Base staticPriv) = true
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h
      exact (Option.some.inj h).symm

/-- **Universal Unpinned Initiator Rejection for `Noise_IK`
(`noiseIK_rejects_unpinned_initiator_universal`)**:
for any valid `NoiseIKMsg1` produced by `writeMsg1` under matching `es`, if the initiator's
static public key is not present in `pinPolicy.allowedStaticKeys`, `NoiseIKResponder.readMsg1`
unconditionally returns `none`. -/
theorem noiseIK_rejects_unpinned_initiator_universal
    (initStaticPriv initEphemPriv respStaticPriv : List UInt8)
    (initStaticPub initEphemPub respStaticPub sharedES : List UInt8)
    (prologue msg1Payload : List UInt8) (pinPolicy : PeerPinPolicy)
    (i0 i1 : NoiseIKInitiator) (msg1 : NoiseIKMsg1) (r0 : NoiseIKResponder)
    (hisPub : x25519Base initStaticPriv = initStaticPub)
    (hiePub : x25519Base initEphemPriv = initEphemPub)
    (hrsPub : x25519Base respStaticPriv = respStaticPub)
    (hesI : x25519Checked initEphemPriv respStaticPub = some sharedES)
    (hesR : x25519Checked respStaticPriv initEphemPub = some sharedES)
    (hi0 : NoiseIKInitiator.init initStaticPriv respStaticPub prologue = some i0)
    (hm1 : i0.writeMsg1 initEphemPriv msg1Payload = some (i1, msg1))
    (hr0 : NoiseIKResponder.init respStaticPriv prologue = some r0)
    (hunpinned : initStaticPub ∉ pinPolicy.allowedStaticKeys) :
    r0.readMsg1 pinPolicy msg1 = none := by
  have hi0Eq := noiseIK_init_some_dest hi0
  have hr0Eq := noiseIK_resp_init_some_dest hr0
  rw [hisPub] at hi0Eq
  rw [hrsPub] at hr0Eq
  subst hi0Eq
  subst hr0Eq
  unfold NoiseIKInitiator.writeMsg1 at hm1
  dsimp only at hm1
  by_cases hbadE : (initEphemPriv.length != 32) = true
  · simp [hbadE] at hm1
  · have hbadOr : (Option.isSome (none : Option (List UInt8)) || initEphemPriv.length != 32) = true → False := by
      simp [hbadE]
    rw [ite_eq_right hbadOr] at hm1
    rw [hiePub] at hm1
    by_cases hzeroE : isAllZero32 initEphemPub = true
    · rw [ite_eq_left hzeroE] at hm1; cases hm1
    · rw [ite_eq_right hzeroE] at hm1
      rw [hesI] at hm1
      dsimp only at hm1
      let symBase :=
        ((NoiseSymState.init noiseIKProtocolName).mixHash prologue).mixHash respStaticPub
      let sym2 := (symBase.mixHash initEphemPub).mixKey sharedES
      rcases noiseSym_encrypt_decrypt_roundtrip sym2 initStaticPub with
        ⟨sym3, encStatic, hencS, hdecS, _, _⟩
      rw [show ((((NoiseSymState.init noiseIKProtocolName).mixHash prologue).mixHash
                   respStaticPub).mixHash initEphemPub).mixKey sharedES = sym2 from rfl,
          hencS] at hm1
      dsimp only at hm1
      cases hss : x25519Checked initStaticPriv respStaticPub with
      | none => rw [hss] at hm1; cases hm1
      | some ss =>
        rw [hss] at hm1
        dsimp only at hm1
        have hmsg1 : msg1 = { ephemPub := initEphemPub, encryptedStatic := encStatic,
                              encryptedPayload := ((sym3.mixKey ss).encryptAndHash msg1Payload).2 } :=
          (congrArg Prod.snd (Option.some.inj hm1)).symm
        rw [hmsg1]
        have hpinFalse : pinPolicy.checkStaticPin initStaticPub = false :=
          (peerPin_rejects_unpinned_static pinPolicy initStaticPub hunpinned).1
        unfold NoiseIKResponder.readMsg1
        simp only [Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : (initEphemPub.length != 32 || isAllZero32 initEphemPub) = true
        · rw [ite_eq_left h1]
        · rw [ite_eq_right h1]
          by_cases h2 : (encStatic.length != 48) = true
          · rw [ite_eq_left h2]
          · rw [ite_eq_right h2, hesR]
            dsimp only
            rw [show ((((NoiseSymState.init noiseIKProtocolName).mixHash prologue).mixHash
                         respStaticPub).mixHash initEphemPub).mixKey sharedES = sym2 from rfl,
                hdecS]
            simp [hpinFalse]

/-- **Universal `Noise_XX` Bilateral Agreement (`noiseXX_bilateral_symbolic`)**:
for ANY valid 32-byte X25519 keypairs whose three DH pairs (`ee`, `es`, `se`) agree
bilaterally, ANY valid `PeerIdentityCert`s accepted by the peer's `PeerPinPolicy`, and ANY
`prologue`, payloads, and `maxNonce`:
1. All 3 messages (`writeMsg1`/`readMsg1`, `writeMsg2`/`readMsg2`, `writeMsg3`/`readMsg3`)
   succeed;
2. Both peers recover the peer's exact `PeerIdentityCert` and all 3 payloads;
3. Both sides derive the exact same final `NoiseSymState` (`symInit = symResp`, identical
   transcript hash `h` and chaining key `ck`) and paired `.established` channels. -/
theorem noiseXX_bilateral_symbolic
    (initStaticPriv initEphemPriv respStaticPriv respEphemPriv : List UInt8)
    (initStaticPub initEphemPub respStaticPub respEphemPub : List UInt8)
    (sharedEE sharedES sharedSE : List UInt8)
    (initCert respCert : PeerIdentityCert)
    (initPinPolicy respPinPolicy : PeerPinPolicy)
    (prologue msg1Payload msg2Payload msg3Payload : List UInt8) (maxNonce : Nat)
    (hisLen : initStaticPriv.length = 32)
    (hieLen : initEphemPriv.length = 32)
    (hrsLen : respStaticPriv.length = 32)
    (hreLen : respEphemPriv.length = 32)
    (hisPub : x25519Base initStaticPriv = initStaticPub)
    (hiePub : x25519Base initEphemPriv = initEphemPub)
    (hrsPub : x25519Base respStaticPriv = respStaticPub)
    (hrePub : x25519Base respEphemPriv = respEphemPub)
    (hisNZ : isAllZero32 initStaticPub = false)
    (hieNZ : isAllZero32 initEphemPub = false)
    (hrsNZ : isAllZero32 respStaticPub = false)
    (hreNZ : isAllZero32 respEphemPub = false)
    (hicS : initCert.staticX25519Pub = initStaticPub)
    (hicE : initCert.ed25519Pub.length = 32)
    (hicB : initCert.bindingSig.length = 64)
    (hrcS : respCert.staticX25519Pub = respStaticPub)
    (hrcE : respCert.ed25519Pub.length = 32)
    (hrcB : respCert.bindingSig.length = 64)
    (hinitChecksResp : initPinPolicy.checkPeerCert respCert = true)
    (hrespChecksInit : respPinPolicy.checkPeerCert initCert = true)
    (heeI : x25519Checked initEphemPriv respEphemPub = some sharedEE)
    (heeR : x25519Checked respEphemPriv initEphemPub = some sharedEE)
    (hesI : x25519Checked initEphemPriv respStaticPub = some sharedES)
    (hesR : x25519Checked respStaticPriv initEphemPub = some sharedES)
    (hseI : x25519Checked initStaticPriv respEphemPub = some sharedSE)
    (hseR : x25519Checked respEphemPriv initStaticPub = some sharedSE) :
    ∃ i0 i1 i2 msg1 r0 r1 r2 msg2 symInit chanInit msg3 symResp chanResp,
      NoiseXXInitiator.init initStaticPriv initCert prologue = some i0 ∧
      i0.writeMsg1 initEphemPriv msg1Payload = some (i1, msg1) ∧
      NoiseXXResponder.init respStaticPriv respCert prologue = some r0 ∧
      r0.readMsg1 msg1 = some (r1, msg1Payload) ∧
      r1.writeMsg2 respEphemPriv msg2Payload = some (r2, msg2) ∧
      i1.readMsg2 initPinPolicy msg2 = some (i2, respCert, msg2Payload) ∧
      i2.writeMsg3 msg3Payload maxNonce = some (symInit, chanInit, msg3) ∧
      r2.readMsg3 respPinPolicy msg3 maxNonce = some (symResp, chanResp, initCert, msg3Payload) ∧
      symInit = symResp ∧
      symInit.h = symResp.h ∧
      chanInit.phase = .established ∧
      chanResp.phase = .established ∧
      chanInit.txKey = chanResp.rxKey ∧
      chanInit.rxKey = chanResp.txKey ∧
      chanInit.txKey.length = 32 ∧
      chanInit.rxKey.length = 32 ∧
      chanInit.txNonce = 0 ∧
      chanInit.rxNonce = 0 ∧
      chanResp.txNonce = 0 ∧
      chanResp.rxNonce = 0 ∧
      chanInit.maxNonce = maxNonce ∧
      chanResp.maxNonce = maxNonce := by
  have hisPubLen : initStaticPub.length = 32 := by rw [← hisPub]; exact x25519Base_length _
  have hiePubLen : initEphemPub.length = 32 := by rw [← hiePub]; exact x25519Base_length _
  have hrsPubLen : respStaticPub.length = 32 := by rw [← hrsPub]; exact x25519Base_length _
  have hrePubLen : respEphemPub.length = 32 := by rw [← hrePub]; exact x25519Base_length _
  have hrcEncLen : respCert.encode.length = 128 :=
    PeerIdentityCert.encode_length respCert (by rw [hrcS, hrsPubLen]) hrcE hrcB
  have hicEncLen : initCert.encode.length = 128 :=
    PeerIdentityCert.encode_length initCert (by rw [hicS, hisPubLen]) hicE hicB
  have hrcDec : PeerIdentityCert.decode respCert.encode = some respCert :=
    PeerIdentityCert.decode_encode respCert (by rw [hrcS, hrsPubLen]) hrcE hrcB
  have hicDec : PeerIdentityCert.decode initCert.encode = some initCert :=
    PeerIdentityCert.decode_encode initCert (by rw [hicS, hisPubLen]) hicE hicB
  let sym0 := (NoiseSymState.init noiseXXProtocolName).mixHash prologue
  let sym1 := sym0.mixHash initEphemPub
  rcases noiseSym_encrypt_decrypt_roundtrip sym1 msg1Payload with
    ⟨sym2, wireP1, hencP1, hdecP1, _, _⟩
  let sym3 := sym2.mixHash respEphemPub
  let sym4 := sym3.mixKey sharedEE
  rcases noiseSym_encrypt_decrypt_roundtrip sym4 respStaticPub with
    ⟨sym5, encRS, hencRS, hdecRS, _, _⟩
  have hencRSLen : encRS.length = 48 := by
    have hmk := noiseSym_mixKey_props sym3 sharedEE
    rcases hmk.2.2 with ⟨k', hk', _⟩
    have hlen := noiseSym_encryptAndHash_length_keyed sym4 k' respStaticPub hk'
    have hpair : (sym4.encryptAndHash respStaticPub).2 = encRS := by rw [hencRS]
    rw [hpair, hrsPubLen] at hlen
    exact hlen
  let sym6 := sym5.mixKey sharedES
  rcases noiseSym_encrypt_decrypt_roundtrip sym6 (respCert.encode ++ msg2Payload) with
    ⟨sym7, encP2, hencP2, hdecP2, _, _⟩
  rcases noiseSym_encrypt_decrypt_roundtrip sym7 initStaticPub with
    ⟨sym8, encIS, hencIS, hdecIS, _, _⟩
  have hencISLen : encIS.length = 48 := by
    have hmk := noiseSym_mixKey_props sym5 sharedES
    rcases hmk.2.2 with ⟨k', hk', _⟩
    have hsym7k : sym7.k = some k' :=
      (noiseSym_encryptAndHash_k sym6 sym7 _ _ hencP2).trans hk'
    have hlen := noiseSym_encryptAndHash_length_keyed sym7 k' initStaticPub hsym7k
    have hpair : (sym7.encryptAndHash initStaticPub).2 = encIS := by rw [hencIS]
    rw [hpair, hisPubLen] at hlen
    exact hlen
  let sym9 := sym8.mixKey sharedSE
  rcases noiseSym_encrypt_decrypt_roundtrip sym9 (initCert.encode ++ msg3Payload) with
    ⟨sym10, encP3, hencP3, hdecP3, _, _⟩
  let i0 : NoiseXXInitiator :=
    { sym := sym0, staticPriv := initStaticPriv, staticPub := initStaticPub, cert := initCert,
      ephemPriv := none, ephemPub := none, respEphemPub := none, respStaticPub := none,
      respCert := none }
  let i1 : NoiseXXInitiator :=
    { sym := sym2, staticPriv := initStaticPriv, staticPub := initStaticPub, cert := initCert,
      ephemPriv := some initEphemPriv, ephemPub := some initEphemPub,
      respEphemPub := none, respStaticPub := none, respCert := none }
  let i2 : NoiseXXInitiator :=
    { sym := sym7, staticPriv := initStaticPriv, staticPub := initStaticPub, cert := initCert,
      ephemPriv := some initEphemPriv, ephemPub := some initEphemPub,
      respEphemPub := some respEphemPub, respStaticPub := some respStaticPub,
      respCert := some respCert }
  let msg1 : NoiseXXMsg1 := { ephemPub := initEphemPub, payload := wireP1 }
  let r0 : NoiseXXResponder :=
    { sym := sym0, staticPriv := respStaticPriv, staticPub := respStaticPub, cert := respCert,
      ephemPriv := none, ephemPub := none, initEphemPub := none, initStaticPub := none,
      initCert := none }
  let r1 : NoiseXXResponder :=
    { sym := sym2, staticPriv := respStaticPriv, staticPub := respStaticPub, cert := respCert,
      ephemPriv := none, ephemPub := none, initEphemPub := some initEphemPub,
      initStaticPub := none, initCert := none }
  let r2 : NoiseXXResponder :=
    { sym := sym7, staticPriv := respStaticPriv, staticPub := respStaticPub, cert := respCert,
      ephemPriv := some respEphemPriv, ephemPub := some respEphemPub,
      initEphemPub := some initEphemPub, initStaticPub := none, initCert := none }
  let msg2 : NoiseXXMsg2 :=
    { ephemPub := respEphemPub, encryptedStatic := encRS, encryptedPayload := encP2 }
  let msg3 : NoiseXXMsg3 :=
    { encryptedStatic := encIS, encryptedPayload := encP3 }
  let chanInit := sym10.split true maxNonce
  let chanResp := sym10.split false maxNonce
  have hctI : ctEqBytes initCert.staticX25519Pub initStaticPub = true :=
    (ctEqBytes_eq_iff _ _).mpr hicS
  have hctR : ctEqBytes respCert.staticX25519Pub respStaticPub = true :=
    (ctEqBytes_eq_iff _ _).mpr hrcS
  have hrcTake : (respCert.encode ++ msg2Payload).take 128 = respCert.encode :=
    take_append_eq_left respCert.encode msg2Payload 128 hrcEncLen
  have hrcDrop : (respCert.encode ++ msg2Payload).drop 128 = msg2Payload := by
    rw [← hrcEncLen, List.drop_left]
  have hrcGe : ¬ (respCert.encode ++ msg2Payload).length < 128 := by
    rw [List.length_append, hrcEncLen]; omega
  have hicTake : (initCert.encode ++ msg3Payload).take 128 = initCert.encode :=
    take_append_eq_left initCert.encode msg3Payload 128 hicEncLen
  have hicDrop : (initCert.encode ++ msg3Payload).drop 128 = msg3Payload := by
    rw [← hicEncLen, List.drop_left]
  have hicGe : ¬ (initCert.encode ++ msg3Payload).length < 128 := by
    rw [List.length_append, hicEncLen]; omega
  have hsplit := noiseSym_split_paired sym10 maxNonce
  refine ⟨i0, i1, i2, msg1, r0, r1, r2, msg2, sym10, chanInit, msg3, sym10, chanResp,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl,
    hsplit.2.2.2.2.2.2.2.2.1, hsplit.2.2.2.2.2.2.2.2.2.1,
    hsplit.1, hsplit.2.1, hsplit.2.2.1, hsplit.2.2.2.1,
    hsplit.2.2.2.2.1, hsplit.2.2.2.2.2.1,
    hsplit.2.2.2.2.2.2.1, hsplit.2.2.2.2.2.2.2.1,
    hsplit.2.2.2.2.2.2.2.2.2.2.1, hsplit.2.2.2.2.2.2.2.2.2.2.2⟩
  · unfold NoiseXXInitiator.init
    simp only [hisLen, hisPub, hisNZ, hctI, hicE, hicB, bne_self_eq_false, Bool.not_true,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, i0, sym0]
  · unfold NoiseXXInitiator.writeMsg1
    simp only [i0, i1, msg1, Option.isSome_none, hieLen, bne_self_eq_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hiePub, hieNZ]
    rw [show (sym0.mixHash initEphemPub).encryptAndHash msg1Payload = (sym2, wireP1) from hencP1]
  · unfold NoiseXXResponder.init
    simp only [hrsLen, hrsPub, hrsNZ, hctR, hrcE, hrcB, bne_self_eq_false, Bool.not_true,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, r0, sym0]
  · unfold NoiseXXResponder.readMsg1
    simp only [r0, r1, msg1, Option.isSome_none, hiePubLen, bne_self_eq_false, hieNZ, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    rw [show (sym0.mixHash initEphemPub).decryptAndHash wireP1 = some (sym2, msg1Payload) from
          hdecP1]
  · unfold NoiseXXResponder.writeMsg2
    simp only [r1, r2, msg2, Option.isSome_none, hreLen, bne_self_eq_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hrePub, hreNZ, heeR, hesR]
    rw [show ((sym2.mixHash respEphemPub).mixKey sharedEE).encryptAndHash respStaticPub =
              (sym5, encRS) from hencRS]
    dsimp only
    rw [show (sym5.mixKey sharedES).encryptAndHash (respCert.encode ++ msg2Payload) =
              (sym7, encP2) from hencP2]
  · unfold NoiseXXInitiator.readMsg2
    simp only [i1, i2, msg2, Option.isSome_none, hrePubLen, bne_self_eq_false, hreNZ, hencRSLen,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, heeI]
    rw [show ((sym2.mixHash respEphemPub).mixKey sharedEE).decryptAndHash encRS =
              some (sym5, respStaticPub) from hdecRS]
    simp only [hrsPubLen, bne_self_eq_false, hrsNZ, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hesI]
    rw [show (sym5.mixKey sharedES).decryptAndHash encP2 =
              some (sym7, respCert.encode ++ msg2Payload) from hdecP2]
    simp only [hrcGe, ↓reduceIte, hrcTake, hrcDec, hctR, hinitChecksResp, Bool.not_true,
      Bool.false_eq_true, hrcDrop]
  · unfold NoiseXXInitiator.writeMsg3
    dsimp only [i2, msg3]
    rw [hencIS]
    simp only [hseI]
    rw [show (sym8.mixKey sharedSE).encryptAndHash (initCert.encode ++ msg3Payload) =
              (sym10, encP3) from hencP3]
  · unfold NoiseXXResponder.readMsg3
    simp only [r2, msg3, hencISLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hdecIS]
    simp only [hisPubLen, bne_self_eq_false, hisNZ, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hseR]
    rw [show (sym8.mixKey sharedSE).decryptAndHash encP3 =
              some (sym10, initCert.encode ++ msg3Payload) from hdecP3]
    simp only [hicGe, ↓reduceIte, hicTake, hicDec, hctI, hrespChecksInit, Bool.not_true,
      Bool.false_eq_true, hicDrop, chanResp]

/-- **Universal `Noise_XX` Bad Responder Cert Rejection
(`noiseXX_rejects_bad_resp_cert_universal`)**:
if a responder's `PeerIdentityCert` fails `initPinPolicy.checkPeerCert` (unpinned static
key, unpinned Ed25519 key, or invalid/forged Ed25519 binding signature), `NoiseXXInitiator.readMsg2`
unconditionally returns `none`. -/
theorem noiseXX_rejects_bad_resp_cert_universal
    (initStaticPriv initEphemPriv respStaticPriv respEphemPriv : List UInt8)
    (initStaticPub initEphemPub respStaticPub respEphemPub : List UInt8)
    (sharedEE sharedES : List UInt8)
    (initCert respCert : PeerIdentityCert)
    (initPinPolicy : PeerPinPolicy)
    (prologue msg1Payload msg2Payload : List UInt8)
    (hisLen : initStaticPriv.length = 32)
    (hieLen : initEphemPriv.length = 32)
    (hrsLen : respStaticPriv.length = 32)
    (hreLen : respEphemPriv.length = 32)
    (hisPub : x25519Base initStaticPriv = initStaticPub)
    (hiePub : x25519Base initEphemPriv = initEphemPub)
    (hrsPub : x25519Base respStaticPriv = respStaticPub)
    (hrePub : x25519Base respEphemPriv = respEphemPub)
    (hisNZ : isAllZero32 initStaticPub = false)
    (hieNZ : isAllZero32 initEphemPub = false)
    (hrsNZ : isAllZero32 respStaticPub = false)
    (hreNZ : isAllZero32 respEphemPub = false)
    (hicS : initCert.staticX25519Pub = initStaticPub)
    (hicE : initCert.ed25519Pub.length = 32)
    (hicB : initCert.bindingSig.length = 64)
    (hrcS : respCert.staticX25519Pub = respStaticPub)
    (hrcE : respCert.ed25519Pub.length = 32)
    (hrcB : respCert.bindingSig.length = 64)
    (heeI : x25519Checked initEphemPriv respEphemPub = some sharedEE)
    (heeR : x25519Checked respEphemPriv initEphemPub = some sharedEE)
    (hesI : x25519Checked initEphemPriv respStaticPub = some sharedES)
    (hesR : x25519Checked respStaticPriv initEphemPub = some sharedES)
    (hbadCert : initPinPolicy.checkPeerCert respCert = false) :
    ∃ i0 i1 msg1 r0 r1 r2 msg2,
      NoiseXXInitiator.init initStaticPriv initCert prologue = some i0 ∧
      i0.writeMsg1 initEphemPriv msg1Payload = some (i1, msg1) ∧
      NoiseXXResponder.init respStaticPriv respCert prologue = some r0 ∧
      r0.readMsg1 msg1 = some (r1, msg1Payload) ∧
      r1.writeMsg2 respEphemPriv msg2Payload = some (r2, msg2) ∧
      i1.readMsg2 initPinPolicy msg2 = none := by
  have hiePubLen : initEphemPub.length = 32 := by rw [← hiePub]; exact x25519Base_length _
  have hrsPubLen : respStaticPub.length = 32 := by rw [← hrsPub]; exact x25519Base_length _
  have hrePubLen : respEphemPub.length = 32 := by rw [← hrePub]; exact x25519Base_length _
  have hrcEncLen : respCert.encode.length = 128 :=
    PeerIdentityCert.encode_length respCert (by rw [hrcS, hrsPubLen]) hrcE hrcB
  have hrcDec : PeerIdentityCert.decode respCert.encode = some respCert :=
    PeerIdentityCert.decode_encode respCert (by rw [hrcS, hrsPubLen]) hrcE hrcB
  let sym0 := (NoiseSymState.init noiseXXProtocolName).mixHash prologue
  let sym1 := sym0.mixHash initEphemPub
  rcases noiseSym_encrypt_decrypt_roundtrip sym1 msg1Payload with
    ⟨sym2, wireP1, hencP1, hdecP1, _, _⟩
  let sym3 := sym2.mixHash respEphemPub
  let sym4 := sym3.mixKey sharedEE
  rcases noiseSym_encrypt_decrypt_roundtrip sym4 respStaticPub with
    ⟨sym5, encRS, hencRS, hdecRS, _, _⟩
  have hencRSLen : encRS.length = 48 := by
    have hmk := noiseSym_mixKey_props sym3 sharedEE
    rcases hmk.2.2 with ⟨k', hk', _⟩
    have hlen := noiseSym_encryptAndHash_length_keyed sym4 k' respStaticPub hk'
    have hpair : (sym4.encryptAndHash respStaticPub).2 = encRS := by rw [hencRS]
    rw [hpair, hrsPubLen] at hlen
    exact hlen
  let sym6 := sym5.mixKey sharedES
  rcases noiseSym_encrypt_decrypt_roundtrip sym6 (respCert.encode ++ msg2Payload) with
    ⟨sym7, encP2, hencP2, hdecP2, _, _⟩
  let i0 : NoiseXXInitiator :=
    { sym := sym0, staticPriv := initStaticPriv, staticPub := initStaticPub, cert := initCert,
      ephemPriv := none, ephemPub := none, respEphemPub := none, respStaticPub := none,
      respCert := none }
  let i1 : NoiseXXInitiator :=
    { sym := sym2, staticPriv := initStaticPriv, staticPub := initStaticPub, cert := initCert,
      ephemPriv := some initEphemPriv, ephemPub := some initEphemPub,
      respEphemPub := none, respStaticPub := none, respCert := none }
  let msg1 : NoiseXXMsg1 := { ephemPub := initEphemPub, payload := wireP1 }
  let r0 : NoiseXXResponder :=
    { sym := sym0, staticPriv := respStaticPriv, staticPub := respStaticPub, cert := respCert,
      ephemPriv := none, ephemPub := none, initEphemPub := none, initStaticPub := none,
      initCert := none }
  let r1 : NoiseXXResponder :=
    { sym := sym2, staticPriv := respStaticPriv, staticPub := respStaticPub, cert := respCert,
      ephemPriv := none, ephemPub := none, initEphemPub := some initEphemPub,
      initStaticPub := none, initCert := none }
  let r2 : NoiseXXResponder :=
    { sym := sym7, staticPriv := respStaticPriv, staticPub := respStaticPub, cert := respCert,
      ephemPriv := some respEphemPriv, ephemPub := some respEphemPub,
      initEphemPub := some initEphemPub, initStaticPub := none, initCert := none }
  let msg2 : NoiseXXMsg2 :=
    { ephemPub := respEphemPub, encryptedStatic := encRS, encryptedPayload := encP2 }
  have hctI : ctEqBytes initCert.staticX25519Pub initStaticPub = true :=
    (ctEqBytes_eq_iff _ _).mpr hicS
  have hctR : ctEqBytes respCert.staticX25519Pub respStaticPub = true :=
    (ctEqBytes_eq_iff _ _).mpr hrcS
  have hrcTake : (respCert.encode ++ msg2Payload).take 128 = respCert.encode :=
    take_append_eq_left respCert.encode msg2Payload 128 hrcEncLen
  have hrcGe : ¬ (respCert.encode ++ msg2Payload).length < 128 := by
    rw [List.length_append, hrcEncLen]; omega
  refine ⟨i0, i1, msg1, r0, r1, r2, msg2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold NoiseXXInitiator.init
    simp only [hisLen, hisPub, hisNZ, hctI, hicE, hicB, bne_self_eq_false, Bool.not_true,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, i0, sym0]
  · unfold NoiseXXInitiator.writeMsg1
    simp only [i0, i1, msg1, Option.isSome_none, hieLen, bne_self_eq_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hiePub, hieNZ]
    rw [show (sym0.mixHash initEphemPub).encryptAndHash msg1Payload = (sym2, wireP1) from hencP1]
  · unfold NoiseXXResponder.init
    simp only [hrsLen, hrsPub, hrsNZ, hctR, hrcE, hrcB, bne_self_eq_false, Bool.not_true,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, r0, sym0]
  · unfold NoiseXXResponder.readMsg1
    simp only [r0, r1, msg1, Option.isSome_none, hiePubLen, bne_self_eq_false, hieNZ, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    rw [show (sym0.mixHash initEphemPub).decryptAndHash wireP1 = some (sym2, msg1Payload) from
          hdecP1]
  · unfold NoiseXXResponder.writeMsg2
    simp only [r1, r2, msg2, Option.isSome_none, hreLen, bne_self_eq_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hrePub, hreNZ, heeR, hesR]
    rw [show ((sym2.mixHash respEphemPub).mixKey sharedEE).encryptAndHash respStaticPub =
              (sym5, encRS) from hencRS]
    dsimp only
    rw [show (sym5.mixKey sharedES).encryptAndHash (respCert.encode ++ msg2Payload) =
              (sym7, encP2) from hencP2]
  · unfold NoiseXXInitiator.readMsg2
    simp only [i1, msg2, Option.isSome_none, hrePubLen, bne_self_eq_false, hreNZ, hencRSLen,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, heeI]
    rw [show ((sym2.mixHash respEphemPub).mixKey sharedEE).decryptAndHash encRS =
              some (sym5, respStaticPub) from hdecRS]
    simp only [hrsPubLen, bne_self_eq_false, hrsNZ, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hesI]
    rw [show (sym5.mixKey sharedES).decryptAndHash encP2 =
              some (sym7, respCert.encode ++ msg2Payload) from hdecP2]
    simp only [hrcGe, ↓reduceIte, hrcTake, hrcDec, hctR, hbadCert, Bool.not_true, Bool.not_false,
      Bool.false_eq_true]

/-! ## 7. Concrete RFC 7748 / RFC 8032 Bilateral & Adversarial Handshake Theorems -/

/-- X25519 public key derived from `rfc7748Vec1Scalar` (initiator ephemeral key). -/
private def rfc7748Vec1Pub : List UInt8 :=
  [ 0x1c, 0x9f, 0xd8, 0x8f, 0x45, 0x60, 0x6d, 0x93
  , 0x2a, 0x80, 0xc7, 0x18, 0x24, 0xae, 0x15, 0x1d
  , 0x15, 0xd7, 0x3e, 0x77, 0xde, 0x38, 0xe8, 0xe0
  , 0x00, 0x85, 0x2e, 0x61, 0x4f, 0xae, 0x70, 0x19 ]

/-- X25519 public key derived from `rfc7748Vec2Scalar` (responder ephemeral key). -/
private def rfc7748Vec2Pub : List UInt8 :=
  [ 0xff, 0x63, 0xfe, 0x57, 0xbf, 0xbf, 0x43, 0xfa
  , 0x3f, 0x56, 0x36, 0x28, 0xb1, 0x49, 0xaf, 0x70
  , 0x4d, 0x3d, 0xb6, 0x25, 0x36, 0x9c, 0x49, 0x98
  , 0x36, 0x50, 0x34, 0x7a, 0x6a, 0x71, 0xe0, 0x0e ]

/-- Shared secret `es = X25519(Vec1Scalar, BobPub) = X25519(BobPriv, Vec1Pub)`. -/
private def rfc7748SharedES : List UInt8 :=
  [ 0x70, 0x9e, 0x32, 0xd6, 0xae, 0x0a, 0x57, 0x31
  , 0xfe, 0xa8, 0x21, 0x13, 0x32, 0x4f, 0xc0, 0x1e
  , 0x68, 0x6d, 0xc2, 0x8c, 0xb7, 0x78, 0x1e, 0x61
  , 0x48, 0x77, 0x52, 0xfa, 0xf8, 0x75, 0x49, 0x0c ]

/-- Shared secret `ee = X25519(Vec1Scalar, Vec2Pub) = X25519(Vec2Scalar, Vec1Pub)`. -/
private def rfc7748SharedEE : List UInt8 :=
  [ 0x73, 0x93, 0x11, 0xd3, 0x5d, 0x8d, 0x3c, 0x41
  , 0xda, 0x40, 0x62, 0xc7, 0x99, 0xa6, 0xc7, 0x48
  , 0x80, 0x8a, 0x31, 0x34, 0x3f, 0xac, 0xaa, 0xa7
  , 0xaa, 0x7e, 0x31, 0x19, 0x08, 0xc1, 0x84, 0x6e ]

/-- Shared secret `se = X25519(AlicePriv, Vec2Pub) = X25519(Vec2Scalar, AlicePub)`. -/
private def rfc7748SharedSE : List UInt8 :=
  [ 0x90, 0x35, 0x4d, 0xfb, 0x69, 0xff, 0x4a, 0x7d
  , 0xce, 0xc1, 0xce, 0xf9, 0xd6, 0x55, 0x60, 0x03
  , 0x9d, 0xe3, 0xd7, 0xfe, 0xa6, 0xa0, 0x5c, 0x28
  , 0x7c, 0x53, 0x1f, 0x49, 0xf7, 0x82, 0xe0, 0x14 ]

private theorem rfc7748_vec1Pub_eq : x25519Base rfc7748Vec1Scalar = rfc7748Vec1Pub := rfl
private theorem rfc7748_vec2Pub_eq : x25519Base rfc7748Vec2Scalar = rfc7748Vec2Pub := rfl
private theorem rfc7748_es_init :
    x25519Checked rfc7748Vec1Scalar rfc7748BobPubExpected = some rfc7748SharedES := rfl
private theorem rfc7748_es_resp :
    x25519Checked rfc7748BobPriv rfc7748Vec1Pub = some rfc7748SharedES := rfl
private theorem rfc7748_ee_init :
    x25519Checked rfc7748Vec1Scalar rfc7748Vec2Pub = some rfc7748SharedEE := rfl
private theorem rfc7748_ee_resp :
    x25519Checked rfc7748Vec2Scalar rfc7748Vec1Pub = some rfc7748SharedEE := rfl
private theorem rfc7748_se_init :
    x25519Checked rfc7748AlicePriv rfc7748Vec2Pub = some rfc7748SharedSE := rfl
private theorem rfc7748_se_resp :
    x25519Checked rfc7748Vec2Scalar rfc7748AlicePubExpected = some rfc7748SharedSE := rfl

/-- Default pinned policy accepting RFC 7748 Alice's static X25519 key and RFC 8032 TEST 1 key. -/
def rfc7748AlicePinPolicy : PeerPinPolicy :=
  { allowedStaticKeys := [rfc7748AlicePubExpected]
    allowedEd25519Keys := [rfc8032Vec1Pub] }

/-- Default pinned policy accepting RFC 7748 Bob's static X25519 key and RFC 8032 TEST 2 key. -/
def rfc7748BobPinPolicy : PeerPinPolicy :=
  { allowedStaticKeys := [rfc7748BobPubExpected]
    allowedEd25519Keys := [rfc8032Vec2Pub] }

/-- **Concrete End-to-End `Noise_IK` Bilateral Handshake & Transport
(`noiseIK_bilateral_handshake_and_transport`)**:
runs a complete 2-message `Noise_IK_25519_ChaChaPoly_BLAKE3` handshake using real RFC 7748
static and ephemeral keys (`Alice` = initiator, `Bob` = responder), proving that:
1. Initiator and responder derive the exact same transcript hash `symInit.h = symResp.h`
   and full symmetric state `symInit = symResp`;
2. Both sides derive identical paired 32-byte transport traffic keys (`txKey`/`rxKey`);
3. Sealing an application message on `chanInit` and opening it on `chanResp` recovers the
   exact message and advances both transport nonces to `1`. -/
theorem noiseIK_bilateral_handshake_and_transport :
    let msg1Pt : List UInt8 := [0x49, 0x4b, 0x31]
    let msg2Pt : List UInt8 := [0x49, 0x4b, 0x32]
    let appAad : List UInt8 := [0x49, 0x58]
    let appPt  : List UInt8 := [0x49, 0x78, 0x4f, 0x53]
    ∃ i0 i1 msg1 r0 r1 symResp chanResp msg2 symInit chanInit tx1 frame rx1,
      NoiseIKInitiator.init rfc7748AlicePriv rfc7748BobPubExpected [] = some i0 ∧
      i0.writeMsg1 rfc7748Vec1Scalar msg1Pt = some (i1, msg1) ∧
      NoiseIKResponder.init rfc7748BobPriv [] = some r0 ∧
      r0.readMsg1 rfc7748AlicePinPolicy msg1 = some (r1, msg1Pt) ∧
      r1.writeMsg2 rfc7748Vec2Scalar msg2Pt 100 = some (symResp, chanResp, msg2) ∧
      i1.readMsg2 msg2 100 = some (symInit, chanInit, msg2Pt) ∧
      symInit = symResp ∧
      symInit.h = symResp.h ∧
      chanInit.txKey = chanResp.rxKey ∧
      chanInit.rxKey = chanResp.txKey ∧
      chanInit.sealFrame appAad appPt = some (tx1, frame) ∧
      chanResp.openFrame appAad frame = some (rx1, appPt) ∧
      tx1.txNonce = 1 ∧
      rx1.rxNonce = 1 := by
  intro msg1Pt msg2Pt appAad appPt
  rcases noiseIK_bilateral_symbolic
      rfc7748AlicePriv rfc7748Vec1Scalar rfc7748BobPriv rfc7748Vec2Scalar
      rfc7748AlicePubExpected rfc7748Vec1Pub rfc7748BobPubExpected rfc7748Vec2Pub
      rfc7748SharedES rfc7748SharedExpected rfc7748SharedEE rfc7748SharedSE
      [] msg1Pt msg2Pt rfc7748AlicePinPolicy 100
      rfl rfl rfl rfl
      x25519_rfc7748_dh_agreement.1 rfc7748_vec1Pub_eq
      x25519_rfc7748_dh_agreement.2.1 rfc7748_vec2Pub_eq
      rfl rfl rfl rfl
      rfc7748_es_init rfc7748_es_resp
      x25519_rfc7748_dh_agreement.2.2.1 x25519_rfc7748_dh_agreement.2.2.2
      rfc7748_ee_init rfc7748_ee_resp
      rfc7748_se_init rfc7748_se_resp
      (by simp [rfc7748AlicePinPolicy]) with
    ⟨i0, i1, msg1, r0, r1, symResp, chanResp, msg2, symInit, chanInit,
     hi0, hm1, hr0, hrm1, hwm2, hrm2, hsym, hh, hpI, hpR, hkAB, hkBA, _, _,
     htnI, _, _, hrnR, htmI, hrmR⟩
  rcases secureChannel_roundtrip chanInit chanResp appAad appPt hpI hpR hkAB
      (by omega) (by omega) (by omega) with
    ⟨tx1, frame, rx1, hseal, hopen, hti, hri⟩
  exact ⟨i0, i1, msg1, r0, r1, symResp, chanResp, msg2, symInit, chanInit, tx1, frame, rx1,
    hi0, hm1, hr0, hrm1, hwm2, hrm2, hsym, hh, hkAB, hkBA, hseal, hopen,
    by omega, by omega⟩

/-! ### Concrete Adversarial `Noise_IK` Intermediates & Rejection Theorems -/

private def ikH0 : List UInt8 :=
  [ 0x0d, 0x57, 0xb4, 0x94, 0xa5, 0x62, 0x13, 0x8d
  , 0xa5, 0x94, 0xa9, 0xe9, 0x48, 0xdd, 0x58, 0xed
  , 0xaa, 0xac, 0x12, 0x86, 0x31, 0x3a, 0x8a, 0xa3
  , 0xa0, 0xb9, 0x0e, 0xed, 0xbf, 0xc4, 0xf1, 0x2e ]

private def ikH1 : List UInt8 :=
  [ 0x83, 0xcc, 0xef, 0x63, 0xcc, 0xae, 0xc8, 0x4f
  , 0x67, 0x07, 0x33, 0xad, 0x0e, 0x2d, 0xc1, 0xa7
  , 0x66, 0x36, 0x77, 0xc9, 0x44, 0x95, 0x53, 0xcc
  , 0xf1, 0xc7, 0x18, 0x6a, 0xe7, 0x5b, 0x43, 0x89 ]

private def ikH2Bob : List UInt8 :=
  [ 0xd5, 0xe3, 0x21, 0x76, 0x9f, 0xed, 0xef, 0xfd
  , 0x50, 0x62, 0x58, 0xf1, 0x6c, 0xd1, 0xe1, 0x04
  , 0x05, 0x8b, 0xe6, 0xb1, 0xf8, 0x4d, 0xf2, 0x75
  , 0x2e, 0x6c, 0x87, 0x9b, 0x31, 0x03, 0xc9, 0x34 ]

private def ikH3Init : List UInt8 :=
  [ 0x0b, 0xf6, 0xb1, 0xe6, 0xaf, 0x3f, 0x97, 0xab
  , 0xfa, 0x44, 0x13, 0xad, 0x38, 0x7d, 0xfc, 0xbe
  , 0xf3, 0x4b, 0xb8, 0x8e, 0x89, 0xcc, 0x04, 0x87
  , 0xd2, 0x7f, 0x96, 0x3a, 0x23, 0x67, 0x8a, 0x1d ]

private def ikKInit : List UInt8 :=
  [ 0x54, 0xc0, 0xc9, 0xaf, 0x85, 0x44, 0xa3, 0x19
  , 0xd8, 0xbb, 0xf2, 0x7c, 0x1c, 0x2e, 0x57, 0x80
  , 0x18, 0xd4, 0xd0, 0x4f, 0x69, 0x66, 0x4a, 0xe1
  , 0x49, 0x08, 0x67, 0x7d, 0xe2, 0x8a, 0x34, 0x0e ]

private def ikEncStaticB1 : List UInt8 :=
  [ 0x73, 0xb4, 0xd2, 0x98, 0x0e, 0x13, 0x72, 0x44
  , 0x76, 0xba, 0x1b, 0xfb, 0xa4, 0x1d, 0xb2, 0xe7
  , 0x7f, 0xfc, 0x84, 0xe9, 0x45, 0x4d, 0x51, 0x74
  , 0x9d, 0x7d, 0xae, 0x32, 0x6f, 0x9a, 0x71, 0x69
  , 0xff, 0x46, 0xf5, 0x38, 0x7f, 0xaf, 0x55, 0x44
  , 0x44, 0xa2, 0x6d, 0x2f, 0xf7, 0x1a, 0x05, 0x07
  , 0x41, 0x3d, 0x07, 0x11, 0xf6, 0x49, 0xd5, 0xad
  , 0x70, 0xc4, 0x58, 0x08, 0xa2, 0x8d, 0xc9, 0xe8 ]

private def ikEncStaticOtk : List UInt8 :=
  [ 0x08, 0x4c, 0x9e, 0xb5, 0x33, 0x7c, 0x87, 0xd3
  , 0xc0, 0x28, 0x73, 0xb1, 0x8a, 0x55, 0x8c, 0x6d
  , 0x52, 0x0d, 0x3d, 0xf4, 0x0b, 0xd6, 0xb3, 0x7b
  , 0xb6, 0x04, 0x31, 0x76, 0xc8, 0x83, 0x88, 0x90 ]

private def ikEncStaticCt : List UInt8 :=
  [ 0xf6, 0x94, 0x22, 0x91, 0x87, 0x23, 0xd5, 0x10
  , 0x02, 0x31, 0x66, 0x27, 0x10, 0x23, 0x45, 0xbd
  , 0x72, 0x43, 0xbe, 0xe4, 0x63, 0x75, 0x4b, 0x80
  , 0x76, 0xd9, 0x07, 0xbc, 0xc5, 0x01, 0x3f, 0x03 ]

private def ikEncStaticTag : List UInt8 :=
  [ 0x9c, 0xd2, 0xe2, 0x24, 0x16, 0xf8, 0x68, 0x3c
  , 0xf2, 0x6e, 0x6f, 0xdf, 0x35, 0xa0, 0x2e, 0x90 ]

private def ikTamperedES : List UInt8 :=
  [ 0xd2, 0xf9, 0x70, 0xf8, 0xcd, 0xeb, 0x6e, 0xc9
  , 0x4f, 0x04, 0x12, 0xb8, 0x38, 0x40, 0x24, 0x59
  , 0xd0, 0xca, 0x71, 0x01, 0x5e, 0xc6, 0x01, 0xdf
  , 0xd2, 0xa7, 0xf5, 0xa0, 0xe5, 0x5b, 0x0e, 0x00 ]

private def ikH3Mitm : List UInt8 :=
  [ 0x7a, 0xa4, 0x02, 0xc5, 0xab, 0x83, 0x9e, 0x20
  , 0xac, 0x14, 0x93, 0xa5, 0x8a, 0xef, 0x67, 0xe2
  , 0x42, 0x70, 0x74, 0x1a, 0x9b, 0x0e, 0x54, 0x7a
  , 0x34, 0x2d, 0x3b, 0x7d, 0xf1, 0x23, 0x65, 0x70 ]

private def ikKMitm : List UInt8 :=
  [ 0x03, 0xbe, 0xce, 0x95, 0x65, 0xba, 0x49, 0xd5
  , 0xc7, 0xfc, 0x61, 0x23, 0x5a, 0xed, 0x52, 0xd3
  , 0x9b, 0xd3, 0x74, 0x60, 0xc5, 0xe3, 0x67, 0xdf
  , 0xb3, 0x4f, 0x36, 0x47, 0x08, 0x81, 0x01, 0x43 ]

private def ikMitmOtk : List UInt8 :=
  [ 0x7c, 0x0a, 0x16, 0x17, 0x93, 0x67, 0x92, 0x98
  , 0xde, 0x86, 0xaf, 0x12, 0xb2, 0x41, 0x18, 0x84
  , 0x88, 0x84, 0x88, 0x81, 0x42, 0x3e, 0x7e, 0x29
  , 0x54, 0x16, 0xb9, 0x30, 0x2f, 0x7d, 0x5b, 0x30 ]

private def ikMitmExpectedTag : List UInt8 :=
  [ 0xc0, 0xcb, 0xd4, 0x4b, 0xb1, 0xdd, 0x33, 0xc8
  , 0xdc, 0xb5, 0x8f, 0xf5, 0x89, 0xc0, 0xe7, 0x60 ]

private def ikWrongES : List UInt8 :=
  [ 0x2f, 0xb6, 0x19, 0x0b, 0x99, 0xeb, 0x61, 0xd7
  , 0xd9, 0xb8, 0x34, 0x76, 0x49, 0x26, 0x9a, 0x1b
  , 0x92, 0x3d, 0x13, 0x26, 0xd6, 0x0a, 0x01, 0x34
  , 0x0b, 0xa8, 0x8f, 0xa9, 0x76, 0x1b, 0xb6, 0x65 ]

private def ikH2Alice : List UInt8 :=
  [ 0x2b, 0xe4, 0x8f, 0xc9, 0xb9, 0x51, 0xc7, 0xd1
  , 0x94, 0x2f, 0xb1, 0x1f, 0x37, 0xd4, 0xf3, 0x90
  , 0x21, 0x10, 0x37, 0x9a, 0x73, 0x7a, 0xce, 0x13
  , 0x8e, 0x3b, 0xb3, 0x04, 0x7f, 0x26, 0x42, 0x25 ]

private def ikH3Wrong : List UInt8 :=
  [ 0x01, 0xb9, 0x34, 0x4a, 0x44, 0x90, 0xc0, 0xcb
  , 0x50, 0x7c, 0x10, 0x8e, 0xeb, 0xc8, 0x4a, 0x1d
  , 0x28, 0xad, 0xed, 0x7c, 0x02, 0xe4, 0x4f, 0xc7
  , 0x4a, 0xaf, 0x16, 0xe2, 0xf9, 0x9d, 0x01, 0xbe ]

private def ikKWrong : List UInt8 :=
  [ 0xa9, 0xb2, 0xec, 0xdc, 0x59, 0x73, 0x82, 0x1d
  , 0x86, 0x06, 0xb7, 0xbc, 0x0e, 0xc2, 0x07, 0x19
  , 0x72, 0xaf, 0x5a, 0x3c, 0x66, 0x80, 0xd8, 0x2f
  , 0x82, 0x6f, 0x9a, 0x3a, 0xd3, 0x9b, 0xf9, 0x36 ]

private def ikWrongOtk : List UInt8 :=
  [ 0x35, 0x87, 0xf7, 0x27, 0xec, 0xf2, 0x6a, 0x04
  , 0x65, 0x87, 0xac, 0xf7, 0x57, 0xa7, 0x67, 0x1c
  , 0xce, 0x2a, 0x41, 0xd6, 0xfb, 0xff, 0xf3, 0x3a
  , 0x17, 0xc4, 0xac, 0x2b, 0x14, 0x0d, 0x38, 0x82 ]

private def ikWrongExpectedTag : List UInt8 :=
  [ 0xb3, 0x1f, 0x36, 0x61, 0x84, 0x5e, 0x88, 0x78
  , 0x7e, 0x25, 0xdd, 0x41, 0xff, 0x3a, 0x8a, 0xe9 ]

private theorem ikH0_eq : blake3HashList noiseIKProtocolName = ikH0 := by decide +kernel
private theorem ikH1_eq : blake3HashList (ikH0 ++ []) = ikH1 := by decide +kernel
private theorem ikH2Bob_eq :
    blake3HashList (ikH1 ++ rfc7748BobPubExpected) = ikH2Bob := by decide +kernel
private theorem ikH3Init_eq :
    blake3HashList (ikH2Bob ++ rfc7748Vec1Pub) = ikH3Init := by decide +kernel
private theorem ikKInit_eq : (noiseHkdf2 ikH0 rfc7748SharedES).2 = ikKInit := by decide +kernel

private theorem ikEncStatic_eq :
    aeadSeal ikKInit (encodeNonce96 0) ikH3Init rfc7748AlicePubExpected =
      ikEncStaticCt ++ ikEncStaticTag := by
  have hotk : poly1305KeyGen ikKInit (encodeNonce96 0) = ikEncStaticOtk := rfl
  have hb1 : chacha20Block ikKInit 1 (encodeNonce96 0) = ikEncStaticB1 := rfl
  have hct : chacha20Xor ikKInit 1 (encodeNonce96 0) rfc7748AlicePubExpected = ikEncStaticCt := by
    rw [chacha20Xor_le64 _ _ _ _ (by decide) (by decide), hb1]; rfl
  have htag : poly1305Mac ikEncStaticOtk (aeadMacData ikH3Init ikEncStaticCt) = ikEncStaticTag := rfl
  unfold aeadSeal; dsimp only; rw [hotk, hct, htag]

private theorem ikTamperedES_eq :
    x25519Checked rfc7748BobPriv (flipByteBit rfc7748Vec1Pub 0 0x01) = some ikTamperedES := rfl

private theorem ikH3Mitm_eq :
    blake3HashList (ikH2Bob ++ flipByteBit rfc7748Vec1Pub 0 0x01) = ikH3Mitm := by decide +kernel

private theorem ikKMitm_eq :
    (noiseHkdf2 ikH0 ikTamperedES).2 = ikKMitm := by decide +kernel

private theorem ikMitmOpen_none :
    aeadOpen ikKMitm (encodeNonce96 0) ikH3Mitm (ikEncStaticCt ++ ikEncStaticTag) = none := by
  have hotk : poly1305KeyGen ikKMitm (encodeNonce96 0) = ikMitmOtk := rfl
  have htag : poly1305Mac ikMitmOtk (aeadMacData ikH3Mitm ikEncStaticCt) = ikMitmExpectedTag := rfl
  have hne :
      ikEncStaticTag ≠
        poly1305Mac (poly1305KeyGen ikKMitm (encodeNonce96 0))
          (aeadMacData ikH3Mitm ikEncStaticCt) := by
    rw [hotk, htag]; decide
  exact aeadOpen_rejects_corrupted_tag ikKMitm (encodeNonce96 0) ikH3Mitm
    ikEncStaticCt ikEncStaticTag rfl hne

private theorem ikWrongES_eq :
    x25519Checked rfc7748AlicePriv rfc7748Vec1Pub = some ikWrongES := rfl

private theorem ikH2Alice_eq :
    blake3HashList (ikH1 ++ rfc7748AlicePubExpected) = ikH2Alice := by decide +kernel

private theorem ikH3Wrong_eq :
    blake3HashList (ikH2Alice ++ rfc7748Vec1Pub) = ikH3Wrong := by decide +kernel

private theorem ikKWrong_eq :
    (noiseHkdf2 ikH0 ikWrongES).2 = ikKWrong := by decide +kernel

private theorem ikWrongOpen_none :
    aeadOpen ikKWrong (encodeNonce96 0) ikH3Wrong (ikEncStaticCt ++ ikEncStaticTag) = none := by
  have hotk : poly1305KeyGen ikKWrong (encodeNonce96 0) = ikWrongOtk := rfl
  have htag : poly1305Mac ikWrongOtk (aeadMacData ikH3Wrong ikEncStaticCt) = ikWrongExpectedTag := rfl
  have hne :
      ikEncStaticTag ≠
        poly1305Mac (poly1305KeyGen ikKWrong (encodeNonce96 0))
          (aeadMacData ikH3Wrong ikEncStaticCt) := by
    rw [hotk, htag]; decide
  exact aeadOpen_rejects_corrupted_tag ikKWrong (encodeNonce96 0) ikH3Wrong
    ikEncStaticCt ikEncStaticTag rfl hne

private theorem ikSymBaseBob_eq :
    ((NoiseSymState.init noiseIKProtocolName).mixHash []).mixHash rfc7748BobPubExpected =
      { ck := ikH0, h := ikH2Bob, k := none, n := 0 } := by
  unfold NoiseSymState.init NoiseSymState.mixHash
  dsimp only
  rw [ikH0_eq, ikH1_eq, ikH2Bob_eq]

private theorem ikSymBaseAlice_eq :
    ((NoiseSymState.init noiseIKProtocolName).mixHash []).mixHash rfc7748AlicePubExpected =
      { ck := ikH0, h := ikH2Alice, k := none, n := 0 } := by
  unfold NoiseSymState.init NoiseSymState.mixHash
  dsimp only
  rw [ikH0_eq, ikH1_eq, ikH2Alice_eq]

/-- **Adversarial MITM Tampered-Msg1 Rejection (`noiseIK_rejects_mitm_tampered_msg1`)**:
for any `payload` and `pinPolicy`, tampering with a real RFC 7748 `Noise_IK` Msg 1 in ANY
of three ways — (1) flipping a tag byte of `encryptedStatic`, (2) flipping a tag byte of
`encryptedPayload`, or (3) flipping a bit in the cleartext ephemeral key `ephemPub` —
causes `NoiseIKResponder.readMsg1` to fail closed (`none`). -/
theorem noiseIK_rejects_mitm_tampered_msg1 (payload : List UInt8) (pinPolicy : PeerPinPolicy) :
    ∃ i0 i1 msg1 r0,
      NoiseIKInitiator.init rfc7748AlicePriv rfc7748BobPubExpected [] = some i0 ∧
      i0.writeMsg1 rfc7748Vec1Scalar payload = some (i1, msg1) ∧
      NoiseIKResponder.init rfc7748BobPriv [] = some r0 ∧
      r0.readMsg1 pinPolicy
        { msg1 with encryptedStatic := flipByteBit msg1.encryptedStatic 32 0x01 } = none ∧
      r0.readMsg1 pinPolicy
        { msg1 with encryptedPayload := flipByteBit msg1.encryptedPayload payload.length 0x01 } =
          none ∧
      r0.readMsg1 pinPolicy
        { msg1 with ephemPub := flipByteBit msg1.ephemPub 0 0x01 } = none := by
  let symBase : NoiseSymState := { ck := ikH0, h := ikH2Bob, k := none, n := 0 }
  let sym1 := symBase.mixHash rfc7748Vec1Pub
  let sym2 := sym1.mixKey rfc7748SharedES
  rcases noiseSym_encrypt_decrypt_roundtrip sym2 rfc7748AlicePubExpected with
    ⟨sym3, encS, hencS, hdecS, _, _⟩
  have hencSVal : encS = ikEncStaticCt ++ ikEncStaticTag := by
    have h1 : (sym2.encryptAndHash rfc7748AlicePubExpected).2 = encS := by rw [hencS]
    rw [← h1]
    unfold NoiseSymState.encryptAndHash
    dsimp only [sym2, sym1, symBase, NoiseSymState.mixKey, NoiseSymState.mixHash]
    rw [ikH3Init_eq, ikKInit_eq]
    exact ikEncStatic_eq
  have hencSLen : encS.length = 48 := by rw [hencSVal]; rfl
  let sym4 := sym3.mixKey rfc7748SharedExpected
  rcases noiseSym_encrypt_decrypt_roundtrip sym4 payload with
    ⟨sym5, encP, hencP, _, _, _⟩
  let i0 : NoiseIKInitiator :=
    { sym := symBase, staticPriv := rfc7748AlicePriv, staticPub := rfc7748AlicePubExpected,
      ephemPriv := none, ephemPub := none, respStaticPub := rfc7748BobPubExpected }
  let i1 : NoiseIKInitiator :=
    { sym := sym5, staticPriv := rfc7748AlicePriv, staticPub := rfc7748AlicePubExpected,
      ephemPriv := some rfc7748Vec1Scalar, ephemPub := some rfc7748Vec1Pub,
      respStaticPub := rfc7748BobPubExpected }
  let msg1 : NoiseIKMsg1 :=
    { ephemPub := rfc7748Vec1Pub, encryptedStatic := encS, encryptedPayload := encP }
  let r0 : NoiseIKResponder :=
    { sym := symBase, staticPriv := rfc7748BobPriv, staticPub := rfc7748BobPubExpected,
      initEphemPub := none, initStaticPub := none }
  have htamperS : sym2.decryptAndHash (flipByteBit encS 32 0x01) = none := by
    have hmk := noiseSym_mixKey_props sym1 rfc7748SharedES
    rcases hmk.2.2 with ⟨k', hk', _⟩
    have hrej := noiseSym_decrypt_rejects_tamper sym2 k' rfc7748AlicePubExpected 0 0x01
      hk' (by decide) (by decide)
    have hpair : (sym2.encryptAndHash rfc7748AlicePubExpected).2 = encS := by rw [hencS]
    have hlenA : rfc7748AlicePubExpected.length + 0 = 32 := rfl
    simpa only [hpair, hlenA] using hrej
  have htamperP : sym4.decryptAndHash (flipByteBit encP payload.length 0x01) = none := by
    have hmk := noiseSym_mixKey_props sym3 rfc7748SharedExpected
    rcases hmk.2.2 with ⟨k', hk', _⟩
    have hrej := noiseSym_decrypt_rejects_tamper sym4 k' payload 0 0x01
      hk' (by decide) (by decide)
    have hpair : (sym4.encryptAndHash payload).2 = encP := by rw [hencP]
    simpa only [hpair, Nat.add_zero] using hrej
  have hflipSLen : (flipByteBit encS 32 0x01).length = 48 := by rw [hencSVal]; rfl
  have hokInit :
      (rfc7748AlicePriv.length != 32 || rfc7748BobPubExpected.length != 32 ||
       isAllZero32 rfc7748BobPubExpected) = false := rfl
  have hnzA : isAllZero32 rfc7748AlicePubExpected = false := rfl
  have hnzB : isAllZero32 rfc7748BobPubExpected = false := rfl
  have hnzV1 : isAllZero32 rfc7748Vec1Pub = false := rfl
  have hlenB : rfc7748BobPriv.length = 32 := rfl
  have hlenV1 : rfc7748Vec1Scalar.length = 32 := rfl
  have hokV1 : (rfc7748Vec1Pub.length != 32 || isAllZero32 rfc7748Vec1Pub) = false := rfl
  have hokV1Flip :
      ((flipByteBit rfc7748Vec1Pub 0 0x01).length != 32 ||
       isAllZero32 (flipByteBit rfc7748Vec1Pub 0 0x01)) = false := rfl
  refine ⟨i0, i1, msg1, r0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold NoiseIKInitiator.init
    simp only [hokInit, Bool.false_eq_true, ↓reduceIte, x25519_rfc7748_dh_agreement.1, hnzA]
    change some { sym := ((NoiseSymState.init noiseIKProtocolName).mixHash []).mixHash
                           rfc7748BobPubExpected,
                  staticPriv := rfc7748AlicePriv, staticPub := rfc7748AlicePubExpected,
                  ephemPriv := none, ephemPub := none,
                  respStaticPub := rfc7748BobPubExpected } = some i0
    rw [ikSymBaseBob_eq]
  · unfold NoiseIKInitiator.writeMsg1
    simp only [i0, i1, msg1, Option.isSome_none, hlenV1, bne_self_eq_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, rfc7748_vec1Pub_eq, hnzV1, rfc7748_es_init,
      x25519_rfc7748_dh_agreement.2.2.1]
    rw [show ((symBase.mixHash rfc7748Vec1Pub).mixKey rfc7748SharedES).encryptAndHash
              rfc7748AlicePubExpected = (sym3, encS) from hencS]
    dsimp only
    rw [show (sym3.mixKey rfc7748SharedExpected).encryptAndHash payload = (sym5, encP) from hencP]
  · unfold NoiseIKResponder.init
    simp only [hlenB, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      x25519_rfc7748_dh_agreement.2.1, hnzB]
    change some { sym := ((NoiseSymState.init noiseIKProtocolName).mixHash []).mixHash
                           rfc7748BobPubExpected,
                  staticPriv := rfc7748BobPriv, staticPub := rfc7748BobPubExpected,
                  initEphemPub := none, initStaticPub := none } = some r0
    rw [ikSymBaseBob_eq]
  · unfold NoiseIKResponder.readMsg1
    simp only [r0, msg1, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hokV1, hflipSLen, bne_self_eq_false, rfc7748_es_resp]
    rw [show ((symBase.mixHash rfc7748Vec1Pub).mixKey rfc7748SharedES).decryptAndHash
              (flipByteBit encS 32 0x01) = none from htamperS]
  · unfold NoiseIKResponder.readMsg1
    simp only [r0, msg1, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hokV1, hencSLen, bne_self_eq_false, rfc7748_es_resp]
    rw [show ((symBase.mixHash rfc7748Vec1Pub).mixKey rfc7748SharedES).decryptAndHash encS =
              some (sym3, rfc7748AlicePubExpected) from hdecS]
    dsimp only
    by_cases hpin : (!pinPolicy.checkStaticPin rfc7748AlicePubExpected ||
                     isAllZero32 rfc7748AlicePubExpected) = true
    · simp only [hpin, ↓reduceIte]
    · rw [ite_eq_right hpin, x25519_rfc7748_dh_agreement.2.2.2]
      dsimp only
      rw [show (sym3.mixKey rfc7748SharedExpected).decryptAndHash
                (flipByteBit encP payload.length 0x01) = none from htamperP]
  · unfold NoiseIKResponder.readMsg1
    simp only [r0, msg1, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hokV1Flip, hencSLen, bne_self_eq_false, ikTamperedES_eq]
    dsimp only [symBase, NoiseSymState.mixHash, NoiseSymState.mixKey, NoiseSymState.decryptAndHash]
    rw [ikH3Mitm_eq, ikKMitm_eq, hencSVal, ikMitmOpen_none]

/-- **Adversarial Unpinned Initiator Rejection (`noiseIK_rejects_unpinned_initiator`)**:
a valid RFC 7748 `Noise_IK` Msg 1 from Alice is unconditionally rejected (`none`) by Bob
whenever Alice's static public key is not in Bob's `PeerPinPolicy`. -/
theorem noiseIK_rejects_unpinned_initiator (payload : List UInt8) :
    let wrongPolicy : PeerPinPolicy :=
      { allowedStaticKeys := [rfc7748BobPubExpected], allowedEd25519Keys := [] }
    ∃ i0 i1 msg1 r0,
      NoiseIKInitiator.init rfc7748AlicePriv rfc7748BobPubExpected [] = some i0 ∧
      i0.writeMsg1 rfc7748Vec1Scalar payload = some (i1, msg1) ∧
      NoiseIKResponder.init rfc7748BobPriv [] = some r0 ∧
      r0.readMsg1 wrongPolicy msg1 = none := by
  intro wrongPolicy
  rcases noiseIK_bilateral_symbolic
      rfc7748AlicePriv rfc7748Vec1Scalar rfc7748BobPriv rfc7748Vec2Scalar
      rfc7748AlicePubExpected rfc7748Vec1Pub rfc7748BobPubExpected rfc7748Vec2Pub
      rfc7748SharedES rfc7748SharedExpected rfc7748SharedEE rfc7748SharedSE
      [] payload [] rfc7748AlicePinPolicy 100
      rfl rfl rfl rfl
      x25519_rfc7748_dh_agreement.1 rfc7748_vec1Pub_eq
      x25519_rfc7748_dh_agreement.2.1 rfc7748_vec2Pub_eq
      rfl rfl rfl rfl
      rfc7748_es_init rfc7748_es_resp
      x25519_rfc7748_dh_agreement.2.2.1 x25519_rfc7748_dh_agreement.2.2.2
      rfc7748_ee_init rfc7748_ee_resp
      rfc7748_se_init rfc7748_se_resp
      (by simp [rfc7748AlicePinPolicy]) with
    ⟨i0, i1, msg1, r0, _, _, _, _, _, _, hi0, hm1, hr0, _⟩
  refine ⟨i0, i1, msg1, r0, hi0, hm1, hr0, ?_⟩
  exact noiseIK_rejects_unpinned_initiator_universal
    rfc7748AlicePriv rfc7748Vec1Scalar rfc7748BobPriv
    rfc7748AlicePubExpected rfc7748Vec1Pub rfc7748BobPubExpected rfc7748SharedES
    [] payload wrongPolicy i0 i1 msg1 r0
    x25519_rfc7748_dh_agreement.1 rfc7748_vec1Pub_eq x25519_rfc7748_dh_agreement.2.1
    rfc7748_es_init rfc7748_es_resp hi0 hm1 hr0
    (by decide)

/-- **Adversarial Wrong-Responder-Key Rejection (`noiseIK_rejects_wrong_responder_key`)**:
when the initiator builds `Noise_IK` Msg 1 targeting Bob's static public key, a responder
holding a different static private key (`rfc7748AlicePriv`) fails AEAD authentication on
`encryptedStatic` and returns `none` for every `payload` and `pinPolicy`. -/
theorem noiseIK_rejects_wrong_responder_key (payload : List UInt8) (pinPolicy : PeerPinPolicy) :
    ∃ i0 i1 msg1 rWrong,
      NoiseIKInitiator.init rfc7748AlicePriv rfc7748BobPubExpected [] = some i0 ∧
      i0.writeMsg1 rfc7748Vec1Scalar payload = some (i1, msg1) ∧
      NoiseIKResponder.init rfc7748AlicePriv [] = some rWrong ∧
      rWrong.readMsg1 pinPolicy msg1 = none := by
  let symBaseBob : NoiseSymState := { ck := ikH0, h := ikH2Bob, k := none, n := 0 }
  let symBaseAlice : NoiseSymState := { ck := ikH0, h := ikH2Alice, k := none, n := 0 }
  let sym1 := symBaseBob.mixHash rfc7748Vec1Pub
  let sym2 := sym1.mixKey rfc7748SharedES
  rcases noiseSym_encrypt_decrypt_roundtrip sym2 rfc7748AlicePubExpected with
    ⟨sym3, encS, hencS, _, _, _⟩
  have hencSVal : encS = ikEncStaticCt ++ ikEncStaticTag := by
    have h1 : (sym2.encryptAndHash rfc7748AlicePubExpected).2 = encS := by rw [hencS]
    rw [← h1]
    unfold NoiseSymState.encryptAndHash
    dsimp only [sym2, sym1, symBaseBob, NoiseSymState.mixKey, NoiseSymState.mixHash]
    rw [ikH3Init_eq, ikKInit_eq]
    exact ikEncStatic_eq
  have hencSLen : encS.length = 48 := by rw [hencSVal]; rfl
  let sym4 := sym3.mixKey rfc7748SharedExpected
  rcases noiseSym_encrypt_decrypt_roundtrip sym4 payload with
    ⟨sym5, encP, hencP, _, _, _⟩
  let i0 : NoiseIKInitiator :=
    { sym := symBaseBob, staticPriv := rfc7748AlicePriv, staticPub := rfc7748AlicePubExpected,
      ephemPriv := none, ephemPub := none, respStaticPub := rfc7748BobPubExpected }
  let i1 : NoiseIKInitiator :=
    { sym := sym5, staticPriv := rfc7748AlicePriv, staticPub := rfc7748AlicePubExpected,
      ephemPriv := some rfc7748Vec1Scalar, ephemPub := some rfc7748Vec1Pub,
      respStaticPub := rfc7748BobPubExpected }
  let msg1 : NoiseIKMsg1 :=
    { ephemPub := rfc7748Vec1Pub, encryptedStatic := encS, encryptedPayload := encP }
  let rWrong : NoiseIKResponder :=
    { sym := symBaseAlice, staticPriv := rfc7748AlicePriv, staticPub := rfc7748AlicePubExpected,
      initEphemPub := none, initStaticPub := none }
  have hokInit :
      (rfc7748AlicePriv.length != 32 || rfc7748BobPubExpected.length != 32 ||
       isAllZero32 rfc7748BobPubExpected) = false := rfl
  have hlenA : rfc7748AlicePriv.length = 32 := rfl
  have hlenV1 : rfc7748Vec1Scalar.length = 32 := rfl
  have hnzA : isAllZero32 rfc7748AlicePubExpected = false := rfl
  have hnzV1 : isAllZero32 rfc7748Vec1Pub = false := rfl
  have hokV1 : (rfc7748Vec1Pub.length != 32 || isAllZero32 rfc7748Vec1Pub) = false := rfl
  refine ⟨i0, i1, msg1, rWrong, ?_, ?_, ?_, ?_⟩
  · unfold NoiseIKInitiator.init
    simp only [hokInit, Bool.false_eq_true, ↓reduceIte, x25519_rfc7748_dh_agreement.1, hnzA]
    change some { sym := ((NoiseSymState.init noiseIKProtocolName).mixHash []).mixHash
                           rfc7748BobPubExpected,
                  staticPriv := rfc7748AlicePriv, staticPub := rfc7748AlicePubExpected,
                  ephemPriv := none, ephemPub := none,
                  respStaticPub := rfc7748BobPubExpected } = some i0
    rw [ikSymBaseBob_eq]
  · unfold NoiseIKInitiator.writeMsg1
    simp only [i0, i1, msg1, Option.isSome_none, hlenV1, bne_self_eq_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, rfc7748_vec1Pub_eq, hnzV1, rfc7748_es_init,
      x25519_rfc7748_dh_agreement.2.2.1]
    rw [show ((symBaseBob.mixHash rfc7748Vec1Pub).mixKey rfc7748SharedES).encryptAndHash
              rfc7748AlicePubExpected = (sym3, encS) from hencS]
    dsimp only
    rw [show (sym3.mixKey rfc7748SharedExpected).encryptAndHash payload = (sym5, encP) from hencP]
  · unfold NoiseIKResponder.init
    simp only [hlenA, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      x25519_rfc7748_dh_agreement.1, hnzA]
    change some { sym := ((NoiseSymState.init noiseIKProtocolName).mixHash []).mixHash
                           rfc7748AlicePubExpected,
                  staticPriv := rfc7748AlicePriv, staticPub := rfc7748AlicePubExpected,
                  initEphemPub := none, initStaticPub := none } = some rWrong
    rw [ikSymBaseAlice_eq]
  · unfold NoiseIKResponder.readMsg1
    simp only [rWrong, msg1, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      hokV1, hencSLen, bne_self_eq_false, ikWrongES_eq]
    dsimp only [symBaseAlice, NoiseSymState.mixHash, NoiseSymState.mixKey,
      NoiseSymState.decryptAndHash]
    rw [ikH3Wrong_eq, ikKWrong_eq, hencSVal, ikWrongOpen_none]

/-! ### Concrete RFC 7748 + RFC 8032 `Noise_XX` Bilateral & Adversarial Theorems -/

/-- Real RFC 8032 Ed25519 signature by `rfc8032Vec1Seed` binding Alice's static X25519 key. -/
private def rfc8032InitCertSig : List UInt8 :=
  [ 0xf1, 0x82, 0x68, 0x85, 0x9d, 0xf1, 0xc2, 0x87
  , 0x24, 0xc0, 0x6b, 0x88, 0x90, 0xa2, 0xde, 0x11
  , 0xd4, 0xb7, 0xfd, 0xc8, 0x7b, 0x61, 0x8e, 0x2b
  , 0x83, 0x61, 0xb9, 0xe9, 0xfe, 0x43, 0xdd, 0x2d
  , 0xd4, 0xb7, 0xa2, 0x0a, 0xd2, 0x18, 0x6c, 0xb5
  , 0xf5, 0x57, 0xdf, 0x1a, 0xa0, 0x25, 0x19, 0x29
  , 0x54, 0x9e, 0x01, 0xa1, 0x6d, 0x02, 0xc5, 0x41
  , 0x29, 0xcd, 0x5b, 0x1c, 0xe9, 0x17, 0x1b, 0x0b ]

/-- Real RFC 8032 Ed25519 signature by `rfc8032Vec2Seed` binding Bob's static X25519 key. -/
private def rfc8032RespCertSig : List UInt8 :=
  [ 0x33, 0x0b, 0xc4, 0x52, 0x21, 0x05, 0x04, 0xc7
  , 0x13, 0x82, 0xe8, 0x82, 0x42, 0x2b, 0x77, 0x12
  , 0x4d, 0x92, 0x30, 0x7c, 0x01, 0x11, 0x62, 0xad
  , 0x88, 0x17, 0x4a, 0xf4, 0x2b, 0x14, 0x1f, 0x77
  , 0x2a, 0xa0, 0xa5, 0x25, 0x9e, 0x86, 0xf2, 0x83
  , 0xc2, 0x4c, 0x8e, 0x20, 0xaf, 0xaf, 0x99, 0x9f
  , 0xdc, 0x1b, 0x23, 0x00, 0x0d, 0x30, 0x83, 0xe8
  , 0x5f, 0x2c, 0xfe, 0x5f, 0x1b, 0x9d, 0x29, 0x0a ]

/-- Alice's `PeerIdentityCert` issued with `rfc8032Vec1Seed`. -/
def rfc8032AliceCert : PeerIdentityCert :=
  { staticX25519Pub := rfc7748AlicePubExpected
    ed25519Pub      := rfc8032Vec1Pub
    bindingSig      := rfc8032InitCertSig }

/-- Bob's `PeerIdentityCert` issued with `rfc8032Vec2Seed`. -/
def rfc8032BobCert : PeerIdentityCert :=
  { staticX25519Pub := rfc7748BobPubExpected
    ed25519Pub      := rfc8032Vec2Pub
    bindingSig      := rfc8032RespCertSig }

private theorem forceNat_eq' {α : Type} (x : Nat) (k : Nat → α) : forceNat x k = k x := by
  cases x <;> rfl

private theorem forceSha512State_eq' {α : Type} (st : Sha512State) (k : Sha512State → α) :
    forceSha512State st k = k st := by
  cases st; rfl

private theorem sha512State_two_blocks (msg b1 b2 : List UInt8)
    (w1 w2 : Sha512Window) (s1 s2 : Sha512State)
    (hlen : msg.length / 128 + 2 = 2)
    (hpad : sha512Pad msg = b1)
    (hb1 : b1 ≠ [])
    (hr1 : readSha512Block b1 = (w1, b2))
    (hc1 : sha512Compress Sha512State.init w1 = s1)
    (hb2 : b2 ≠ [])
    (hr2 : readSha512Block b2 = (w2, []))
    (hc2 : sha512Compress s1 w2 = s2) :
    sha512State msg = s2 := by
  unfold sha512State
  rw [hlen, hpad]
  cases hb1Eq : b1 with
  | nil => exact absurd hb1Eq hb1
  | cons x xs =>
    rw [hb1Eq] at hr1
    simp only [sha512BlocksFuel, hr1, hc1]
    cases hb2Eq : b2 with
    | nil => exact absurd hb2Eq hb2
    | cons y ys =>
      rw [hb2Eq] at hr2
      simp only [sha512BlocksFuel, hr2, hc2]

private theorem ed25519Sign_of_parts (seed32 msg : List UInt8)
    (hst rst kst : Sha512State) (s pubNat r rNat : Nat) (sig : List UInt8)
    (hhst : sha512State seed32 = hst)
    (hs : NetAsymCrypto.bytesToNatLe (clampScalar25519 hst.loBeBytes) = s)
    (hpub : edEncodePointNat (edScalarMul s edBasepoint) = pubNat)
    (hrst : sha512State (hst.hiBeBytes ++ msg) = rst)
    (hr : rst.toNatLe % ed25519L = r)
    (hrn : edEncodePointNat (edScalarMul r edBasepoint) = rNat)
    (hkst : sha512State (natToBytesLe32 rNat ++ natToBytesLe32 pubNat ++ msg) = kst)
    (hfin : natToBytesLe32 rNat ++
              natToBytesLe32 ((r + (kst.toNatLe % ed25519L) * s) % ed25519L) = sig) :
    ed25519Sign seed32 msg = sig := by
  unfold ed25519Sign
  rw [hhst, forceSha512State_eq', hs, forceNat_eq', hpub, forceNat_eq']
  show (forceSha512State (sha512State (hst.hiBeBytes ++ msg)) fun rst =>
    forceNat (rst.toNatLe % ed25519L) fun r =>
    forceNat (edEncodePointNat (edScalarMul r edBasepoint)) fun rNat =>
    forceSha512State (sha512State (natToBytesLe32 rNat ++ natToBytesLe32 pubNat ++ msg)) fun kst =>
    forceNat (kst.toNatLe % ed25519L) fun k =>
    forceNat ((r + k * s) % ed25519L) fun sVal =>
      natToBytesLe32 rNat ++ natToBytesLe32 sVal) = sig
  rw [hrst, forceSha512State_eq', hr, forceNat_eq', hrn, forceNat_eq', hkst,
      forceSha512State_eq', forceNat_eq', forceNat_eq']
  exact hfin

private theorem ed25519Verify_of_parts (pub32 msg sig64 : List UInt8)
    (sVal : Nat) (ptA ptR : EdPoint) (kst : Sha512State)
    (hlen : ¬ ((pub32.length != 32 || sig64.length != 64) = true))
    (hsVal : NetAsymCrypto.bytesToNatLe (sig64.drop 32) = sVal)
    (hlt : ¬ (sVal ≥ ed25519L))
    (hdecA : edDecodePoint pub32 = some ptA)
    (hdecR : edDecodePoint (sig64.take 32) = some ptR)
    (hsha : sha512State (sig64.take 32 ++ pub32 ++ msg) = kst)
    (heq :
      forceNat (kst.toNatLe % ed25519L) (fun k =>
        let ⟨lx, ly, lz, lt⟩ := edScalarMul sVal edBasepoint
        let ⟨kx, ky, kz, kt⟩ := edScalarMul k ptA
        let ⟨rx, ry, rz, rt⟩ := edAdd ptR ⟨kx, ky, kz, kt⟩
        edPointEq ⟨lx, ly, lz, lt⟩ ⟨rx, ry, rz, rt⟩) = true) :
    ed25519Verify pub32 msg sig64 = true := by
  unfold ed25519Verify
  rw [ite_eq_right hlen]
  show (forceNat (NetAsymCrypto.bytesToNatLe (sig64.drop 32)) fun sVal =>
    if sVal >= ed25519L then false
    else
      match edDecodePoint pub32, edDecodePoint (sig64.take 32) with
      | some ptA, some ptR =>
        forceSha512State (sha512State (sig64.take 32 ++ pub32 ++ msg)) fun kst =>
        forceNat (kst.toNatLe % ed25519L) fun k =>
        let ⟨lx, ly, lz, lt⟩ := edScalarMul sVal edBasepoint
        let ⟨kx, ky, kz, kt⟩ := edScalarMul k ptA
        let ⟨rx, ry, rz, rt⟩ := edAdd ptR ⟨kx, ky, kz, kt⟩
        edPointEq ⟨lx, ly, lz, lt⟩ ⟨rx, ry, rz, rt⟩
      | _, _ => false) = true
  rw [forceNat_eq', hsVal, ite_eq_right hlt, hdecA, hdecR]
  show (forceSha512State (sha512State (sig64.take 32 ++ pub32 ++ msg)) fun kst =>
    forceNat (kst.toNatLe % ed25519L) fun k =>
    let ⟨lx, ly, lz, lt⟩ := edScalarMul sVal edBasepoint
    let ⟨kx, ky, kz, kt⟩ := edScalarMul k ptA
    let ⟨rx, ry, rz, rt⟩ := edAdd ptR ⟨kx, ky, kz, kt⟩
    edPointEq ⟨lx, ly, lz, lt⟩ ⟨rx, ry, rz, rt⟩) = true
  rw [hsha, forceSha512State_eq']
  exact heq

private def sha512Win2Len896 : Sha512Window :=
  { w0 := 0, w1 := 0, w2 := 0, w3 := 0
  , w4 := 0, w5 := 0, w6 := 0, w7 := 0
  , w8 := 0, w9 := 0, w10 := 0, w11 := 0
  , w12 := 0, w13 := 0, w14 := 0, w15 := 896 }

private def aliceCertWin1 : Sha512Window :=
  { w0 := 17402586833202823815, w1 := 2648234815180168721
  , w2 := 15327998894284049963, w3 := 9467052306353872173
  , w4 := 15517882598313495223, w5 := 15369658338902279994
  , w6 := 1072264577961829157,  w7 := 12610670944714182938
  , w8 := 5285061381380263753,  w9 := 6000251871240738353
  , w10 := 9592931130046195540, w11 := 8397944317032724314
  , w12 := 990574271194995444,  w13 := 16979882925306367594
  , w14 := 9223372036854775808, w15 := 0 }

private def aliceCertSt1 : Sha512State :=
  { h0 := 18358993763174020190, h1 := 12435911257048155200
  , h2 := 13906304853689815846, h3 := 3979041173853400406
  , h4 := 2631272905243331155,  h5 := 11954799884616005870
  , h6 := 9614533920145631612,  h7 := 13006933851356562406 }

private def aliceCertKst : Sha512State :=
  { h0 := 15988737832839666200, h1 := 10648540364332447425
  , h2 := 13170917442147029154, h3 := 14624702549738721613
  , h4 := 6625965284948494380,  h5 := 1812833768130768338
  , h6 := 11306885433140347746, h7 := 16593998797328685984 }

private def aliceHst : Sha512State :=
  { h0 := 3854099993999193035,  h1 := 4790192769505820988
  , h2 := 18302390741936160931, h3 := 11898774126494345487
  , h4 := 11191175685748782186, h5 := 8612717466478596128
  , h6 := 6320598916537552790,  h7 := 17700147720492162959 }

private def aliceRst : Sha512State :=
  { h0 := 6746223930597632635,  h1 := 14035044386856669317
  , h2 := 17043706577554744603, h3 := 13179543540944388591
  , h4 := 1199438830716797017,  h5 := 615707842009873118
  , h6 := 12325961125487532785, h7 := 15564743991115856899 }

private def alicePtA : EdPoint :=
  { x := 38815646466658113194383306759739515082307681141926459231621296960732224964046
  , y := 11903303657706407974989296177215005343713679411332034699907763981919547054807
  , z := 1
  , t := 31275909032640112889229532081174740659065478602231738919115306243253221725764 }

private def alicePtR : EdPoint :=
  { x := 29865679563514197506668747534921123570311594165619700261768122914197111296596
  , y := 20745020677008724078582306971025418513084586657885484618555710491020103287537
  , z := 1
  , t := 10755969105301090789322100038627501151906053168468466593477580086924062235663 }

private def bobCertWin1 : Sha512Window :=
  { w0 := 3678249377698481351,  w1 := 1405941679846553362
  , w2 := 5589583396672201389,  w3 := 9806389126177759095
  , w4 := 4413553765005887834,  w5 := 10571930363944992444
  , w6 := 11283818134731265676, w7 := 13892854919803987468
  , w8 := 5285061381380263753,  w9 := 6000251871240738353
  , w10 := 16041500254729519540, w11 := 15229874054709392695
  , w12 := 4576576174145693517,  w13 := 12537034088928258895
  , w14 := 9223372036854775808,  w15 := 0 }

private def bobCertSt1 : Sha512State :=
  { h0 := 5104769315633180299,  h1 := 13973483803699829807
  , h2 := 7407772208107494165,  h3 := 13544524227566192807
  , h4 := 15184380397687722734, h5 := 12973725444252162980
  , h6 := 17536313896242201568, h7 := 5167564629540649892 }

private def bobCertKst : Sha512State :=
  { h0 := 12905442995771589136, h1 := 8465709012294332733
  , h2 := 12926210086189369900, h3 := 6582579983052469696
  , h4 := 11029614457480083460, h5 := 9328901475605793920
  , h6 := 5341442763101103814,  h7 := 7909678758988293498 }

private def bobHst : Sha512State :=
  { h0 := 7979708762510513448,  h1 := 1560907963356707082
  , h2 := 9181831643588074590,  h3 := 2709518464926625297
  , h4 := 5000830132569164530,  h5 := 2723661682794093105
  , h6 := 10244613931633705312, h7 := 18000443482207064349 }

private def bobRst : Sha512State :=
  { h0 := 12640379892434901508, h1 := 1453000549845546324
  , h2 := 9509689008972059718,  h3 := 8197076702858137396
  , h4 := 2297726437871726119,  h5 := 8635353594453684033
  , h6 := 5457423843919519865,  h7 := 4631394575325934719 }

private def bobPtA : EdPoint :=
  { x := 52774231920053734232574595727734981596546427020284349182563870143297718469550
  , y := 5609657767448528674903586191599477543993232845525898641911799861560072421437
  , z := 1
  , t := 9309742961692514850659860522489925904126645789919881184413324359838337921138 }

private def bobPtR : EdPoint :=
  { x := 7905799747094106218593515435842956648625479940662982205636147164084131403048
  , y := 53880140460348151448346507541321190720586142409754612073313766075005965437747
  , z := 1
  , t := 37563678501935566764563720810021523860999381219962122551586634296344762647779 }

private theorem aliceCert_c1 : sha512Compress Sha512State.init aliceCertWin1 = aliceCertSt1 := rfl
private theorem aliceCert_c2 :
    sha512Compress aliceCertSt1 sha512Win2Len896 = aliceCertKst := rfl

private theorem aliceCert_kst :
    sha512State (rfc8032InitCertSig.take 32 ++ rfc8032Vec1Pub ++
                 peerIdBindingMessage rfc7748AlicePubExpected) = aliceCertKst :=
  sha512State_two_blocks _ _ _ aliceCertWin1 sha512Win2Len896 aliceCertSt1 aliceCertKst
    rfl rfl (by decide) rfl aliceCert_c1 (by decide) rfl aliceCert_c2

private theorem bobCert_c1 : sha512Compress Sha512State.init bobCertWin1 = bobCertSt1 := rfl
private theorem bobCert_c2 :
    sha512Compress bobCertSt1 sha512Win2Len896 = bobCertKst := rfl

private theorem bobCert_kst :
    sha512State (rfc8032RespCertSig.take 32 ++ rfc8032Vec2Pub ++
                 peerIdBindingMessage rfc7748BobPubExpected) = bobCertKst :=
  sha512State_two_blocks _ _ _ bobCertWin1 sha512Win2Len896 bobCertSt1 bobCertKst
    rfl rfl (by decide) rfl bobCert_c1 (by decide) rfl bobCert_c2

private def alicePubProj : EdPoint :=
  { x := 52069540094805108245993658047944658699486748405085072701515300271978969953481
  , y := 55080993830489608152599158573691088214913797602666581959951800242868934291194
  , z := 17213662579349870073655161218411940925697596370085316140573216910903657142697
  , t := 51421759340349725897821465825948843713857423474858512306265746409017784983974 }

private def aliceRProj : EdPoint :=
  { x := 43124548205069472345673493673022832088441421631746358889374664331216569283513
  , y := 2365780397221643437809391984855808475449957912208580053041745726806539037637
  , z := 8853511937764874718861486044546047573505578113685306729147130121867174784038
  , t := 8793244297819500015962490386137688186066929166618320713383088070679324619559 }

private def bobPubProj : EdPoint :=
  { x := 52362740933386911309813060062768681645287801417648314056781548211344751883611
  , y := 55338963319210304355989913613285429730175927160942958455046918531080777936958
  , z := 4795875580984757898837548061703375704859369365922328433463271828298586778037
  , t := 41417334264026695636001999167789848576197513792908766860622587604952853728622 }

private def bobRProj : EdPoint :=
  { x := 51475360665967506162539009343320735280247013377126582067272755041232059889239
  , y := 35532119076670349445125085774208315262327068009030090530479122163835715833831
  , z := 52981735231794140497571004756132207205476426940108500863067944779765543589764
  , t := 28400057350689857536232667192162824125961326516306804890817732681839419593409 }

private theorem rfc8032AliceCert_issued :
    PeerIdentityCert.issue rfc8032Vec1Seed rfc7748AlicePubExpected = rfc8032AliceCert := by
  unfold PeerIdentityCert.issue rfc8032AliceCert
  rw [ed25519_rfc8032_vector1.1]
  have hpubPt :
      edScalarMul 36144925721603087658594284515452164870581325872720374094707712194495455132720
        edBasepoint = alicePubProj := rfl
  have hrPt :
      edScalarMul 140745115383445622272576141309819904508714898953557499640416590748598543326
        edBasepoint = aliceRProj := rfl
  have hsig :
      ed25519Sign rfc8032Vec1Seed (peerIdBindingMessage rfc7748AlicePubExpected) =
        rfc8032InitCertSig :=
    ed25519Sign_of_parts rfc8032Vec1Seed (peerIdBindingMessage rfc7748AlicePubExpected)
      aliceHst aliceRst aliceCertKst
      36144925721603087658594284515452164870581325872720374094707712194495455132720
      11903303657706407974989296177215005343713679411332034699907763981919547054807
      140745115383445622272576141309819904508714898953557499640416590748598543326
      20745020677008724078582306971025418513084586657885484618555710491020103287537
      rfc8032InitCertSig
      rfl rfl (by rw [hpubPt]; rfl) rfl rfl (by rw [hrPt]; rfl)
      (by
        have heq :
            natToBytesLe32 20745020677008724078582306971025418513084586657885484618555710491020103287537 ++
            natToBytesLe32 11903303657706407974989296177215005343713679411332034699907763981919547054807 =
              rfc8032InitCertSig.take 32 ++ rfc8032Vec1Pub := rfl
        rw [heq]; exact aliceCert_kst)
      (by
        have hsVal :
            (140745115383445622272576141309819904508714898953557499640416590748598543326 +
              (aliceCertKst.toNatLe % ed25519L) *
              36144925721603087658594284515452164870581325872720374094707712194495455132720) % ed25519L =
            5023311229985005354743065982631728790178430082925147614860013823324458235860 := rfl
        rw [hsVal]; rfl)
  rw [hsig]

private theorem rfc8032BobCert_issued :
    PeerIdentityCert.issue rfc8032Vec2Seed rfc7748BobPubExpected = rfc8032BobCert := by
  unfold PeerIdentityCert.issue rfc8032BobCert
  rw [ed25519_rfc8032_vector2.1]
  have hpubPt :
      edScalarMul 36719169098639693649133653787996834628439804378423932336643700061163197742440
        edBasepoint = bobPubProj := rfl
  have hrPt :
      edScalarMul 4045074088351018420420692438108892480726210401738571779045843482615290018453
        edBasepoint = bobRProj := rfl
  have hsig :
      ed25519Sign rfc8032Vec2Seed (peerIdBindingMessage rfc7748BobPubExpected) =
        rfc8032RespCertSig :=
    ed25519Sign_of_parts rfc8032Vec2Seed (peerIdBindingMessage rfc7748BobPubExpected)
      bobHst bobRst bobCertKst
      36719169098639693649133653787996834628439804378423932336643700061163197742440
      5609657767448528674903586191599477543993232845525898641911799861560072421437
      4045074088351018420420692438108892480726210401738571779045843482615290018453
      53880140460348151448346507541321190720586142409754612073313766075005965437747
      rfc8032RespCertSig
      rfl rfl (by rw [hpubPt]; rfl) rfl rfl (by rw [hrPt]; rfl)
      (by
        have heq :
            natToBytesLe32 53880140460348151448346507541321190720586142409754612073313766075005965437747 ++
            natToBytesLe32 5609657767448528674903586191599477543993232845525898641911799861560072421437 =
              rfc8032RespCertSig.take 32 ++ rfc8032Vec2Pub := rfl
        rw [heq]; exact bobCert_kst)
      (by
        have hsVal :
            (4045074088351018420420692438108892480726210401738571779045843482615290018453 +
              (bobCertKst.toNatLe % ed25519L) *
              36719169098639693649133653787996834628439804378423932336643700061163197742440) % ed25519L =
            4596653527692812328030688822265408153845214313912058708218763460745072320554 := rfl
        rw [hsVal]; rfl)
  rw [hsig]

private theorem rfc8032AliceCert_verifies :
    ed25519Verify rfc8032Vec1Pub (peerIdBindingMessage rfc7748AlicePubExpected)
      rfc8032InitCertSig = true :=
  ed25519Verify_of_parts rfc8032Vec1Pub (peerIdBindingMessage rfc7748AlicePubExpected)
    rfc8032InitCertSig
    5023311229985005354743065982631728790178430082925147614860013823324458235860
    alicePtA alicePtR aliceCertKst
    (by decide) rfl (by decide) rfl rfl aliceCert_kst rfl

private theorem rfc8032BobCert_verifies :
    ed25519Verify rfc8032Vec2Pub (peerIdBindingMessage rfc7748BobPubExpected)
      rfc8032RespCertSig = true :=
  ed25519Verify_of_parts rfc8032Vec2Pub (peerIdBindingMessage rfc7748BobPubExpected)
    rfc8032RespCertSig
    4596653527692812328030688822265408153845214313912058708218763460745072320554
    bobPtA bobPtR bobCertKst
    (by decide) rfl (by decide) rfl rfl bobCert_kst rfl

/-- **Concrete End-to-End `Noise_XX` 3-Message Handshake with Ed25519 Pinning
(`noiseXX_bilateral_handshake_with_ed25519_pin`)**:
runs a complete 3-message `Noise_XX_25519_ChaChaPoly_BLAKE3` handshake with real RFC 7748
X25519 keys and real RFC 8032 Ed25519 identity binding certificates (`PeerIdentityCert.issue`),
proving mutual Ed25519 + static X25519 authentication, identical transcript hash `h`,
paired transport keys, and bidirectional application message delivery. -/
theorem noiseXX_bilateral_handshake_with_ed25519_pin :
    let initCert := PeerIdentityCert.issue rfc8032Vec1Seed rfc7748AlicePubExpected
    let respCert := PeerIdentityCert.issue rfc8032Vec2Seed rfc7748BobPubExpected
    let p1 : List UInt8 := [0x58, 0x58, 0x31]
    let p2 : List UInt8 := [0x58, 0x58, 0x32]
    let p3 : List UInt8 := [0x58, 0x58, 0x33]
    let appAad : List UInt8 := [0x49, 0x58]
    let appPt  : List UInt8 := [0x49, 0x78, 0x4f, 0x53]
    ∃ i0 i1 i2 msg1 r0 r1 r2 msg2 symInit chanInit msg3 symResp chanResp tx1 frame rx1,
      NoiseXXInitiator.init rfc7748AlicePriv initCert [] = some i0 ∧
      i0.writeMsg1 rfc7748Vec1Scalar p1 = some (i1, msg1) ∧
      NoiseXXResponder.init rfc7748BobPriv respCert [] = some r0 ∧
      r0.readMsg1 msg1 = some (r1, p1) ∧
      r1.writeMsg2 rfc7748Vec2Scalar p2 = some (r2, msg2) ∧
      i1.readMsg2 rfc7748BobPinPolicy msg2 = some (i2, respCert, p2) ∧
      i2.writeMsg3 p3 100 = some (symInit, chanInit, msg3) ∧
      r2.readMsg3 rfc7748AlicePinPolicy msg3 100 = some (symResp, chanResp, initCert, p3) ∧
      symInit = symResp ∧
      symInit.h = symResp.h ∧
      chanInit.txKey = chanResp.rxKey ∧
      chanInit.rxKey = chanResp.txKey ∧
      chanInit.sealFrame appAad appPt = some (tx1, frame) ∧
      chanResp.openFrame appAad frame = some (rx1, appPt) ∧
      tx1.txNonce = 1 ∧
      rx1.rxNonce = 1 := by
  intro initCert respCert p1 p2 p3 appAad appPt
  have hic : initCert = rfc8032AliceCert := rfc8032AliceCert_issued
  have hrc : respCert = rfc8032BobCert := rfc8032BobCert_issued
  rw [hic, hrc]
  have hcheckResp : rfc7748BobPinPolicy.checkPeerCert rfc8032BobCert = true := by
    rw [peerPin_checkPeerCert_iff]
    exact ⟨rfl, by simp [rfc7748BobPinPolicy, rfc8032BobCert],
           rfl, by simp [rfc7748BobPinPolicy, rfc8032BobCert],
           rfc8032BobCert_verifies⟩
  have hcheckInit : rfc7748AlicePinPolicy.checkPeerCert rfc8032AliceCert = true := by
    rw [peerPin_checkPeerCert_iff]
    exact ⟨rfl, by simp [rfc7748AlicePinPolicy, rfc8032AliceCert],
           rfl, by simp [rfc7748AlicePinPolicy, rfc8032AliceCert],
           rfc8032AliceCert_verifies⟩
  rcases noiseXX_bilateral_symbolic
      rfc7748AlicePriv rfc7748Vec1Scalar rfc7748BobPriv rfc7748Vec2Scalar
      rfc7748AlicePubExpected rfc7748Vec1Pub rfc7748BobPubExpected rfc7748Vec2Pub
      rfc7748SharedEE rfc7748SharedES rfc7748SharedSE
      rfc8032AliceCert rfc8032BobCert
      rfc7748BobPinPolicy rfc7748AlicePinPolicy
      [] p1 p2 p3 100
      rfl rfl rfl rfl
      x25519_rfc7748_dh_agreement.1 rfc7748_vec1Pub_eq
      x25519_rfc7748_dh_agreement.2.1 rfc7748_vec2Pub_eq
      rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl
      hcheckResp hcheckInit
      rfc7748_ee_init rfc7748_ee_resp
      rfc7748_es_init rfc7748_es_resp
      rfc7748_se_init rfc7748_se_resp with
    ⟨i0, i1, i2, msg1, r0, r1, r2, msg2, symInit, chanInit, msg3, symResp, chanResp,
     hi0, hm1, hr0, hrm1, hwm2, hrm2, hwm3, hrm3, hsym, hh, hpI, hpR, hkAB, hkBA,
     _, _, htnI, _, _, hrnR, htmI, hrmR⟩
  rcases secureChannel_roundtrip chanInit chanResp appAad appPt hpI hpR hkAB
      (by omega) (by omega) (by omega) with
    ⟨tx1, frame, rx1, hseal, hopen, hti, hri⟩
  exact ⟨i0, i1, i2, msg1, r0, r1, r2, msg2, symInit, chanInit, msg3, symResp, chanResp,
    tx1, frame, rx1, hi0, hm1, hr0, hrm1, hwm2, hrm2, hwm3, hrm3, hsym, hh, hkAB, hkBA,
    hseal, hopen, by omega, by omega⟩

/-- **Adversarial `Noise_XX` Forged Ed25519 Certificate Rejection
(`noiseXX_rejects_forged_ed25519_cert`)**:
flipping a single bit in Bob's Ed25519 binding signature causes Alice's `NoiseXXInitiator.readMsg2`
to fail closed (`none`) even though Bob's X25519 static key and Ed25519 public key are both
pinned in `rfc7748BobPinPolicy`. -/
theorem noiseXX_rejects_forged_ed25519_cert :
    let forgedBobCert : PeerIdentityCert :=
      { rfc8032BobCert with bindingSig := flipByteBit rfc8032BobCert.bindingSig 0 0x01 }
    ∃ i0 i1 msg1 r0 r1 r2 msg2,
      NoiseXXInitiator.init rfc7748AlicePriv rfc8032AliceCert [] = some i0 ∧
      i0.writeMsg1 rfc7748Vec1Scalar [] = some (i1, msg1) ∧
      NoiseXXResponder.init rfc7748BobPriv forgedBobCert [] = some r0 ∧
      r0.readMsg1 msg1 = some (r1, []) ∧
      r1.writeMsg2 rfc7748Vec2Scalar [] = some (r2, msg2) ∧
      i1.readMsg2 rfc7748BobPinPolicy msg2 = none := by
  intro forgedBobCert
  have hbadSig :
      ed25519Verify forgedBobCert.ed25519Pub
        (peerIdBindingMessage forgedBobCert.staticX25519Pub)
        forgedBobCert.bindingSig = false := rfl
  have hbadCert : rfc7748BobPinPolicy.checkPeerCert forgedBobCert = false :=
    peerPin_rejects_bad_ed25519_sig rfc7748BobPinPolicy forgedBobCert hbadSig
  exact noiseXX_rejects_bad_resp_cert_universal
    rfc7748AlicePriv rfc7748Vec1Scalar rfc7748BobPriv rfc7748Vec2Scalar
    rfc7748AlicePubExpected rfc7748Vec1Pub rfc7748BobPubExpected rfc7748Vec2Pub
    rfc7748SharedEE rfc7748SharedES
    rfc8032AliceCert forgedBobCert rfc7748BobPinPolicy
    [] [] []
    rfl rfl rfl rfl
    x25519_rfc7748_dh_agreement.1 rfc7748_vec1Pub_eq
    x25519_rfc7748_dh_agreement.2.1 rfc7748_vec2Pub_eq
    rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl
    rfc7748_ee_init rfc7748_ee_resp
    rfc7748_es_init rfc7748_es_resp
    hbadCert

/-! ## 8. End-to-End Composition with Authenticated Remote `.ixsip` Admission -/

/-- **Universal `Noise_IK` -> `admitRemoteModule` Composition
(`noiseIK_compose_admitRemoteModule_universal`)**:
for any commuting X25519 handshake keys and any valid STARK-proven `.ixsip` image `img`,
completing a `Noise_IK` handshake (`split`) and delivering `plainBytes` over the freshly
negotiated session into `IxOS.NetCrypto.admitRemoteModule` authenticates, hash-pins,
STARK-verifies, admits (`mod.elfHash = expectedHash`), advances `rxNonce` to `1`, and caches
the verified admission tuple in `cache'`. -/
theorem noiseIK_compose_admitRemoteModule_universal
    (initStaticPriv initEphemPriv respStaticPriv respEphemPriv : List UInt8)
    (initStaticPub initEphemPub respStaticPub respEphemPub : List UInt8)
    (sharedES sharedSS sharedEE sharedSE : List UInt8)
    (prologue msg1Payload msg2Payload : List UInt8)
    (pinPolicy : PeerPinPolicy) (maxNonce : Nat)
    (pol : Format.AdmissionPolicy) (verifiers : Format.AdmissionVerifiers)
    (cache : Format.AdmissionCache) (hashBytes : List UInt8 → Digest)
    (expectedHash : Digest) (loadBase : UInt64)
    (aad plainBytes : List UInt8) (img : Format.IxSipImage) (claim proof : List UInt8)
    (hisLen : initStaticPriv.length = 32)
    (hieLen : initEphemPriv.length = 32)
    (hrsLen : respStaticPriv.length = 32)
    (hreLen : respEphemPriv.length = 32)
    (hisPub : x25519Base initStaticPriv = initStaticPub)
    (hiePub : x25519Base initEphemPriv = initEphemPub)
    (hrsPub : x25519Base respStaticPriv = respStaticPub)
    (hrePub : x25519Base respEphemPriv = respEphemPub)
    (hisNZ : isAllZero32 initStaticPub = false)
    (hieNZ : isAllZero32 initEphemPub = false)
    (hrsNZ : isAllZero32 respStaticPub = false)
    (hreNZ : isAllZero32 respEphemPub = false)
    (hesI : x25519Checked initEphemPriv respStaticPub = some sharedES)
    (hesR : x25519Checked respStaticPriv initEphemPub = some sharedES)
    (hssI : x25519Checked initStaticPriv respStaticPub = some sharedSS)
    (hssR : x25519Checked respStaticPriv initStaticPub = some sharedSS)
    (heeI : x25519Checked initEphemPriv respEphemPub = some sharedEE)
    (heeR : x25519Checked respEphemPriv initEphemPub = some sharedEE)
    (hseI : x25519Checked initStaticPriv respEphemPub = some sharedSE)
    (hseR : x25519Checked respEphemPriv initStaticPub = some sharedSE)
    (hpin : initStaticPub ∈ pinPolicy.allowedStaticKeys)
    (hmax : 0 < maxNonce)
    (hdec : Format.decodeImage plainBytes = some img)
    (hhash : hashBytes (Format.canonicalImageBytes img) = expectedHash)
    (hval : Format.validateImage img = true)
    (hisa : pol.hostIsa.compatible img.isa = true)
    (hproof : img.proof = .starkProof claim pol.pinnedVkHash proof)
    (hverify : verifiers.verifyStark expectedHash claim pol.pinnedVkHash proof = true)
    (hmiss : cache.contains
      { codeHash := expectedHash, verifierKeyHash := pol.pinnedVkHash,
        isa := img.isa, policy := img.policy } = false) :
    ∃ i0 i1 msg1 r0 r1 symResp chanResp msg2 symInit chanInit tx' frame rx' mod cache',
      NoiseIKInitiator.init initStaticPriv respStaticPub prologue = some i0 ∧
      i0.writeMsg1 initEphemPriv msg1Payload = some (i1, msg1) ∧
      NoiseIKResponder.init respStaticPriv prologue = some r0 ∧
      r0.readMsg1 pinPolicy msg1 = some (r1, msg1Payload) ∧
      r1.writeMsg2 respEphemPriv msg2Payload maxNonce = some (symResp, chanResp, msg2) ∧
      i1.readMsg2 msg2 maxNonce = some (symInit, chanInit, msg2Payload) ∧
      symInit.h = symResp.h ∧
      chanInit.sealFrame aad plainBytes = some (tx', frame) ∧
      admitRemoteModule chanResp pol verifiers cache hashBytes expectedHash loadBase aad frame =
        .admitted rx' mod cache' false ∧
      rx'.rxNonce = 1 ∧
      mod.elfHash = expectedHash ∧
      cache'.contains
        { codeHash := expectedHash, verifierKeyHash := pol.pinnedVkHash,
          isa := img.isa, policy := img.policy } = true := by
  rcases noiseIK_bilateral_symbolic
      initStaticPriv initEphemPriv respStaticPriv respEphemPriv
      initStaticPub initEphemPub respStaticPub respEphemPub
      sharedES sharedSS sharedEE sharedSE
      prologue msg1Payload msg2Payload pinPolicy maxNonce
      hisLen hieLen hrsLen hreLen
      hisPub hiePub hrsPub hrePub
      hisNZ hieNZ hrsNZ hreNZ
      hesI hesR hssI hssR heeI heeR hseI hseR hpin with
    ⟨i0, i1, msg1, r0, r1, symResp, chanResp, msg2, symInit, chanInit,
     hi0, hm1, hr0, hrm1, hwm2, hrm2, _, hh, hpI, hpR, hkAB, _, _, _,
     htnI, _, _, hrnR, htmI, hrmR⟩
  rcases admitRemoteModule_stark_admits_and_caches
      chanInit chanResp pol verifiers cache hashBytes expectedHash loadBase aad plainBytes
      img claim proof hpI hpR hkAB (by omega) (by omega) (by omega)
      hdec hhash hval hisa hproof hverify hmiss with
    ⟨tx', frame, rx', mod, cache', hseal, hadmit, hrInc, helf, hcached⟩
  exact ⟨i0, i1, msg1, r0, r1, symResp, chanResp, msg2, symInit, chanInit,
    tx', frame, rx', mod, cache',
    hi0, hm1, hr0, hrm1, hwm2, hrm2, hh, hseal, hadmit, by omega, helf, hcached⟩

/-- **End-to-End Capstone: `Noise_IK` Handshake Composed with Remote `.ixsip` Admission
(`noiseIK_compose_admitRemoteModule`)**:
with ZERO Diffie-Hellman assumptions, executes a real RFC 7748 `Noise_IK_25519_ChaChaPoly_BLAKE3`
handshake (`Alice` → `Bob`), splits into paired authenticated ChaCha20-Poly1305 channels,
seals an arbitrary valid STARK-proven `.ixsip` binary image over the freshly negotiated
session, and feeds it directly into `IxOS.NetCrypto.admitRemoteModule` — proving
authenticated decryption, content-hash pinning, STARK verification, admission with
`mod.elfHash = expectedHash`, monotonic nonce advancement (`rx'.rxNonce = 1`), and
verified cache population. -/
theorem noiseIK_compose_admitRemoteModule
    (prologue msg1Payload msg2Payload : List UInt8) (maxNonce : Nat)
    (pol : Format.AdmissionPolicy) (verifiers : Format.AdmissionVerifiers)
    (cache : Format.AdmissionCache) (hashBytes : List UInt8 → Digest)
    (expectedHash : Digest) (loadBase : UInt64)
    (aad plainBytes : List UInt8) (img : Format.IxSipImage) (claim proof : List UInt8)
    (hmax : 0 < maxNonce)
    (hdec : Format.decodeImage plainBytes = some img)
    (hhash : hashBytes (Format.canonicalImageBytes img) = expectedHash)
    (hval : Format.validateImage img = true)
    (hisa : pol.hostIsa.compatible img.isa = true)
    (hproof : img.proof = .starkProof claim pol.pinnedVkHash proof)
    (hverify : verifiers.verifyStark expectedHash claim pol.pinnedVkHash proof = true)
    (hmiss : cache.contains
      { codeHash := expectedHash, verifierKeyHash := pol.pinnedVkHash,
        isa := img.isa, policy := img.policy } = false) :
    ∃ i0 i1 msg1 r0 r1 symResp chanResp msg2 symInit chanInit tx' frame rx' mod cache',
      NoiseIKInitiator.init rfc7748AlicePriv rfc7748BobPubExpected prologue = some i0 ∧
      i0.writeMsg1 rfc7748Vec1Scalar msg1Payload = some (i1, msg1) ∧
      NoiseIKResponder.init rfc7748BobPriv prologue = some r0 ∧
      r0.readMsg1 rfc7748AlicePinPolicy msg1 = some (r1, msg1Payload) ∧
      r1.writeMsg2 rfc7748Vec2Scalar msg2Payload maxNonce = some (symResp, chanResp, msg2) ∧
      i1.readMsg2 msg2 maxNonce = some (symInit, chanInit, msg2Payload) ∧
      symInit.h = symResp.h ∧
      chanInit.sealFrame aad plainBytes = some (tx', frame) ∧
      admitRemoteModule chanResp pol verifiers cache hashBytes expectedHash loadBase aad frame =
        .admitted rx' mod cache' false ∧
      rx'.rxNonce = 1 ∧
      mod.elfHash = expectedHash ∧
      cache'.contains
        { codeHash := expectedHash, verifierKeyHash := pol.pinnedVkHash,
          isa := img.isa, policy := img.policy } = true :=
  noiseIK_compose_admitRemoteModule_universal
    rfc7748AlicePriv rfc7748Vec1Scalar rfc7748BobPriv rfc7748Vec2Scalar
    rfc7748AlicePubExpected rfc7748Vec1Pub rfc7748BobPubExpected rfc7748Vec2Pub
    rfc7748SharedES rfc7748SharedExpected rfc7748SharedEE rfc7748SharedSE
    prologue msg1Payload msg2Payload rfc7748AlicePinPolicy maxNonce
    pol verifiers cache hashBytes expectedHash loadBase aad plainBytes img claim proof
    rfl rfl rfl rfl
    x25519_rfc7748_dh_agreement.1 rfc7748_vec1Pub_eq
    x25519_rfc7748_dh_agreement.2.1 rfc7748_vec2Pub_eq
    rfl rfl rfl rfl
    rfc7748_es_init rfc7748_es_resp
    x25519_rfc7748_dh_agreement.2.2.1 x25519_rfc7748_dh_agreement.2.2.2
    rfc7748_ee_init rfc7748_ee_resp
    rfc7748_se_init rfc7748_se_resp
    (by simp [rfc7748AlicePinPolicy])
    hmax hdec hhash hval hisa hproof hverify hmiss

/-- **Rekeyed `Noise_IK` -> `admitRemoteModule` Composition
(`noiseIK_rekey_compose_admitRemoteModule`)**:
ratcheting both `Noise_IK` transport channels via `rekeyBoth` preserves pairing and composes
directly with `IxOS.NetCrypto.admitRemoteModule` for forward-secret remote `.ixsip` delivery. -/
theorem noiseIK_rekey_compose_admitRemoteModule
    (prologue msg1Payload msg2Payload : List UInt8) (maxNonce : Nat)
    (pol : Format.AdmissionPolicy) (verifiers : Format.AdmissionVerifiers)
    (cache : Format.AdmissionCache) (hashBytes : List UInt8 → Digest)
    (expectedHash : Digest) (loadBase : UInt64)
    (aad plainBytes : List UInt8) (img : Format.IxSipImage) (claim proof : List UInt8)
    (hmax : 0 < maxNonce)
    (hdec : Format.decodeImage plainBytes = some img)
    (hhash : hashBytes (Format.canonicalImageBytes img) = expectedHash)
    (hval : Format.validateImage img = true)
    (hisa : pol.hostIsa.compatible img.isa = true)
    (hproof : img.proof = .starkProof claim pol.pinnedVkHash proof)
    (hverify : verifiers.verifyStark expectedHash claim pol.pinnedVkHash proof = true)
    (hmiss : cache.contains
      { codeHash := expectedHash, verifierKeyHash := pol.pinnedVkHash,
        isa := img.isa, policy := img.policy } = false) :
    ∃ i0 i1 msg1 r0 r1 symResp chanResp msg2 symInit chanInit
      chanInitR chanRespR tx' frame rx' mod cache',
      NoiseIKInitiator.init rfc7748AlicePriv rfc7748BobPubExpected prologue = some i0 ∧
      i0.writeMsg1 rfc7748Vec1Scalar msg1Payload = some (i1, msg1) ∧
      NoiseIKResponder.init rfc7748BobPriv prologue = some r0 ∧
      r0.readMsg1 rfc7748AlicePinPolicy msg1 = some (r1, msg1Payload) ∧
      r1.writeMsg2 rfc7748Vec2Scalar msg2Payload maxNonce = some (symResp, chanResp, msg2) ∧
      i1.readMsg2 msg2 maxNonce = some (symInit, chanInit, msg2Payload) ∧
      chanInit.rekeyBoth = some chanInitR ∧
      chanResp.rekeyBoth = some chanRespR ∧
      chanInitR.sealFrame aad plainBytes = some (tx', frame) ∧
      admitRemoteModule chanRespR pol verifiers cache hashBytes expectedHash loadBase aad frame =
        .admitted rx' mod cache' false ∧
      rx'.rxNonce = 1 ∧
      mod.elfHash = expectedHash ∧
      cache'.contains
        { codeHash := expectedHash, verifierKeyHash := pol.pinnedVkHash,
          isa := img.isa, policy := img.policy } = true := by
  rcases noiseIK_bilateral_symbolic
      rfc7748AlicePriv rfc7748Vec1Scalar rfc7748BobPriv rfc7748Vec2Scalar
      rfc7748AlicePubExpected rfc7748Vec1Pub rfc7748BobPubExpected rfc7748Vec2Pub
      rfc7748SharedES rfc7748SharedExpected rfc7748SharedEE rfc7748SharedSE
      prologue msg1Payload msg2Payload rfc7748AlicePinPolicy maxNonce
      rfl rfl rfl rfl
      x25519_rfc7748_dh_agreement.1 rfc7748_vec1Pub_eq
      x25519_rfc7748_dh_agreement.2.1 rfc7748_vec2Pub_eq
      rfl rfl rfl rfl
      rfc7748_es_init rfc7748_es_resp
      x25519_rfc7748_dh_agreement.2.2.1 x25519_rfc7748_dh_agreement.2.2.2
      rfc7748_ee_init rfc7748_ee_resp
      rfc7748_se_init rfc7748_se_resp
      (by simp [rfc7748AlicePinPolicy]) with
    ⟨i0, i1, msg1, r0, r1, symResp, chanResp, msg2, symInit, chanInit,
     hi0, hm1, hr0, hrm1, hwm2, hrm2, _, _, hpI, hpR, hkAB, hkBA, _, _,
     _, _, _, _, htmI, hrmR⟩
  rcases rekeyBoth_preserves_pairing chanInit chanResp hpI hpR hkAB hkBA with
    ⟨chanInitR, chanRespR, hri, hrr, hpIR, hpRR, hkABR, _, _, _,
     htnIR, _, _, hrnRR, htmIR, hrmRR⟩
  rcases admitRemoteModule_stark_admits_and_caches
      chanInitR chanRespR pol verifiers cache hashBytes expectedHash loadBase aad plainBytes
      img claim proof hpIR hpRR hkABR (by omega) (by omega) (by omega)
      hdec hhash hval hisa hproof hverify hmiss with
    ⟨tx', frame, rx', mod, cache', hseal, hadmit, hrInc, helf, hcached⟩
  exact ⟨i0, i1, msg1, r0, r1, symResp, chanResp, msg2, symInit, chanInit,
    chanInitR, chanRespR, tx', frame, rx', mod, cache',
    hi0, hm1, hr0, hrm1, hwm2, hrm2, hri, hrr, hseal, hadmit, by omega, helf, hcached⟩

/-- Minimal valid STARK-proven `.ixsip` fixture for non-vacuity witnessing of
`noiseIK_compose_admitRemoteModule`. -/
def sampleStarkRemoteImage (vkHash : Digest) : Format.IxSipImage :=
  { version := Format.currentVersion
    isa := .x86_64_base
    policy := .plainRc
    initOffset := 0
    minStackBytes := 4096
    envRoot := Digest.ofNats 1 2 3 4
    entries :=
      [ { targetAddr := Digest.ofNats 10 20 30 40
          textOffset := 0
          kind := .pure
          params := []
          retType := Digest.ofNats 5 6 7 8 } ]
    text := [0xc3]
    rodata := []
    relocs := []
    boundaryTypes := []
    proof := .starkProof [0x01] vkHash [0x02] }

/-- **Non-Vacuity Witness for `noiseIK_compose_admitRemoteModule`
(`noiseIK_compose_admitRemoteModule_witness`)**:
zero-hypothesis witness instantiating every premise of `noiseIK_compose_admitRemoteModule`
with a concrete encoded `.ixsip` image and `IxOS.NetBlake3.blake3DigestOfList` as the
content hash function. -/
theorem noiseIK_compose_admitRemoteModule_witness :
    let vkHash : Digest := Digest.ofNats 0xaa 0xbb 0xcc 0xdd
    let img := sampleStarkRemoteImage vkHash
    let plainBytes := Format.encodeImage img
    let expectedHash := blake3DigestOfList (Format.canonicalImageBytes img)
    let pol : Format.AdmissionPolicy :=
      { allowDevUnsigned := false, pinnedVkHash := vkHash, hostIsa := .x86_64_base }
    let verifiers : Format.AdmissionVerifiers :=
      { verifyRecheck := fun _ _ _ => false
        verifyStark := fun h c vk p =>
          h == expectedHash && c == [0x01] && vk == vkHash && p == [0x02] }
    ∃ i0 i1 msg1 r0 r1 symResp chanResp msg2 symInit chanInit tx' frame rx' mod cache',
      NoiseIKInitiator.init rfc7748AlicePriv rfc7748BobPubExpected [] = some i0 ∧
      i0.writeMsg1 rfc7748Vec1Scalar [] = some (i1, msg1) ∧
      NoiseIKResponder.init rfc7748BobPriv [] = some r0 ∧
      r0.readMsg1 rfc7748AlicePinPolicy msg1 = some (r1, []) ∧
      r1.writeMsg2 rfc7748Vec2Scalar [] 100 = some (symResp, chanResp, msg2) ∧
      i1.readMsg2 msg2 100 = some (symInit, chanInit, []) ∧
      symInit.h = symResp.h ∧
      chanInit.sealFrame replayTestAad plainBytes = some (tx', frame) ∧
      admitRemoteModule chanResp pol verifiers Format.AdmissionCache.empty
          blake3DigestOfList expectedHash 0x100000 replayTestAad frame =
        .admitted rx' mod cache' false ∧
      rx'.rxNonce = 1 ∧
      mod.elfHash = expectedHash ∧
      cache'.contains
        { codeHash := expectedHash, verifierKeyHash := vkHash,
          isa := img.isa, policy := img.policy } = true := by
  intro vkHash img plainBytes expectedHash pol verifiers
  exact noiseIK_compose_admitRemoteModule
    [] [] [] 100 pol verifiers Format.AdmissionCache.empty blake3DigestOfList
    expectedHash 0x100000 replayTestAad plainBytes img [0x01] [0x02]
    (by decide) (by decide) rfl (by decide) rfl rfl (by simp [verifiers, pol]) rfl

end IxOS.NetHandshake
