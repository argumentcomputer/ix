/-
  BlackQuartz (`F9 20` / `F9 21`) verification suite:
  - Kernel-checked parameter consistency & `Envelope` round-trip / fail-closed theorems
    (strictly standard axioms `[propext, Classical.choice, Quot.sound]`, zero `native_decide`)
  - FIPS 202 `SHAKE256` KATs (empty, `"abc"`, multi-block 200 B -> 160 B)
  - Authentic NIST ACVP-Server FIPS 205 `SLH-DSA-SHAKE-256s` (`vsId 53`) KATs:
    `keyGen tcId 91 & 92`, `sigGen tg 29 tcId 252` (pure det), `sigGen tg 65 tcId 570` (pure hedged)
  - `SLH-DSA-BLAKE2b-256s` (`F9 20`) keyGen, deterministic/explicit-`optRand` sign, verify,
    tamper rejection, mandatory verify-after-sign fault-injection abort, and exact
    Lean↔Rust parity checks!

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero JSON.
-/

module

public import Ix.Crypto.BlackQuartz.BlackQuartz

set_option autoImplicit false

@[expose] public section

namespace Tests.Ix.Crypto.BlackQuartz

open _root_.Ix.Crypto.BlackQuartz
open _root_.Ix.Crypto.BlackQuartz.Shake256
open _root_.Ix.Crypto.BlackQuartz.Envelope

-- Compile-time axiom audits (must print only subset of [propext, Classical.choice, Quot.sound]).
#print axioms Ix.Crypto.BlackQuartz.params_consistent
#print axioms Ix.Crypto.BlackQuartz.Envelope.header_matches_tag_registry
#print axioms Ix.Crypto.BlackQuartz.Envelope.decode_encode
#print axioms Ix.Crypto.BlackQuartz.Envelope.decodeFor_encode
#print axioms Ix.Crypto.BlackQuartz.Envelope.decode_rejects_wrong_tag
#print axioms Ix.Crypto.BlackQuartz.Envelope.decode_rejects_wrong_version
#print axioms Ix.Crypto.BlackQuartz.Envelope.decode_rejects_truncated_header
#print axioms Ix.Crypto.BlackQuartz.Envelope.decode_rejects_truncated_payload
#print axioms Ix.Crypto.BlackQuartz.Envelope.decode_rejects_trailing_bytes

def assertEq (label : String) (actual expected : String) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"FAIL [{label}]:\n  actual:   {actual}\n  expected: {expected}"

def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"FAIL [{label}]"

def mustHex (label : String) (s : String) : IO ByteArray := do
  match hexToBytes? s with
  | some b => return b
  | none => throw <| IO.userError s!"invalid hex literal in {label}"

-- Authentic NIST ACVP-Server FIPS 205 SLH-DSA-SHAKE-256s vectors (vsId 53).
def kg91SkSeedHex : String := "ff5f8fb96649e664d83377719c089390af3372b8ce8fb1cdb5bc309ffa4c5b9c"
def kg91SkPrfHex  : String := "3efb56e7b995742825b3e54f49c262beea0e448d0acd9c583895a7d43f73d755"
def kg91PkSeedHex : String := "0251db115f174d2470af15cc57a75ed71f4a28a9d544cffee9dbf3ffe1788f52"
def kg91PkHex     : String := "0251db115f174d2470af15cc57a75ed71f4a28a9d544cffee9dbf3ffe1788f52343f3c942f389822cb5db8c5fc21e4e7fb7b5becd5b1f1655c8db8755af5b4d6"

def kg92SkSeedHex : String := "6a2d33a6383469b29549837bf414eb96e9dc4951cf8ef0bd350650b08a71d627"
def kg92SkPrfHex  : String := "8a8fcd1b46d8db8ca348a091e8cf3ea2b5e8fd35b1ce222814649ce36cb93407"
def kg92PkSeedHex : String := "5af81ec307df15ec67d9456367967f80b45f98b458cbff86f90570901dc824c2"
def kg92PkHex     : String := "5af81ec307df15ec67d9456367967f80b45f98b458cbff86f90570901dc824c2bbfa709f797658ef460ff8b870011786a811fabed1e5946aa1d9ddf9f4a55d10"

def sg252SkHex : String := "cf4e8b85e8c928e53aa372bdba1ee190f693f05815ffd5bd72e20b4b110f0ad832ecfa42232bd46765e6fe939719d9a79eb03659f9a774181fc8c0abe408304c1edda595d67da3494e3cb771ab402a77afe0a9ca49a2fe18cf4aaee728c930873df08068bd056b9c6fa1343b2bcf54cd82723cbda82718012edd43fd2aa48929"
def sg252PkHex : String := "1edda595d67da3494e3cb771ab402a77afe0a9ca49a2fe18cf4aaee728c930873df08068bd056b9c6fa1343b2bcf54cd82723cbda82718012edd43fd2aa48929"
def sg252MsgHex : String := "87"
def sg252CtxHex : String := "bc06f3155a65390150893fb890dbcfc2cbf2185b7520ab6321e2599b376322e7d9cc3a5437a51becc8e80969d140417edb070db7edc6edf65b2abb755101ea59f211f9d15aaac9d8aa05226217068ddd58aa9d21bc15f8d29e94fe017ec5f2ea4b206f5f1d99297828cacde5988c8a592b3a3b43ec35796270166b8322f2a377ebbaefa260b91793ee8957367769e9091821f3213ddea53ac2d019352c17017f00444e8196a27b1e5b782191703c32894c979a2471a3bc3a3c8545dbd8720b0f1ac872aaf235a1b24664c5fa18e2c008acf1a838261c4773ee41b73755c18321723a743144de7bf4d0c141b917ab7cf4bd9b9d5c947e4a8ef9b7886d297274"
def sg252SigShakeHex : String := "d433243e4ee3280dada892f606da5096fd8d388b24461b8edd10f3cff700409f"
def sg252SigHeadHex  : String := "445bbe0862cbaa77d30252e44f6b47fe07be1ae17cc99a6fdf6bc73c39af09ba"
def sg252SigTailHex  : String := "35c3f30f9e62813d03ed715467954de7cd84b708c5bc47cd784be6dceb2f5212"

def sg570SkHex : String := "3dc086d99757bb96144aac2711d6504ca64f1b5bb89b37a3c380ac42849c52531ceae95487ed8808a7b3c486443dfef15275cc25d2638772f675e69a8e4177f589a1eef9118699c431b77c49daa50546c9ee7848a09ee0db650cc0dae3c35d76f06083882359f25a6664011916e0b9bff034ce0a4c50c92aedc36c4ab00ac137"
def sg570PkHex : String := "89a1eef9118699c431b77c49daa50546c9ee7848a09ee0db650cc0dae3c35d76f06083882359f25a6664011916e0b9bff034ce0a4c50c92aedc36c4ab00ac137"
def sg570MsgHex : String := "a569d7f230789109c75b469d"
def sg570CtxHex : String := "6d8593e56126cdc28c6372745c1010667c6af7f53772782262738d4651acd578f63bb10c121371e8758db4bf261c0102143fec6cfa3a401f91a5f9d30f434f412399905e1325"
def sg570RndHex : String := "8e7c1267788f1f710581dea1fbac9707f17f55424704ba8e75ceed4097824405"
def sg570SigShakeHex : String := "9593108a785d2c86e739d87355d51fbdd232230ee093b3b52af8fc872fd692ac"
def sg570SigHeadHex  : String := "e180a084f2b3ad3004a163db0ef9cf585956e7882f1140a3bfc2fe0f3e697b2c"
def sg570SigTailHex  : String := "5be8ed8e18033f2f8bd2d6ce1cfbf346bc5d7ff390340f0a37ad38afbaa495d9"

-- Lean <-> Rust parity vectors emitted by `crates/blackquartz` release test run.
def b2bParityPkHex       : String := "0251db115f174d2470af15cc57a75ed71f4a28a9d544cffee9dbf3ffe1788f521305bf5394a478d0664838b46a3d2bfe9c7a5a7c42af509311bb0541bf543aff"
def b2bParityPrfMsgHex   : String := "925f751813b319ff985c5ac494828a1db348472bbe3b3d5f241f8c4a4250f306"
def b2bParityHMsgHex     : String := "c7d167431cea81c0bd5184de173e45e58a0ce85a80c7862d9fb5f1698b7235521f2d2964fc83ef6973edad3dd22d88"
def b2bParitySigShakeHex : String := "05cb0c52ab26356932327f9ff3660732e3a337efe2dd79ff0630d4f8a77f944d"
def b2bParitySigHeadHex  : String := "1c418edee4e3f70367620497332ab3cb46be9ddd100a03ab81faa3884edb24d7"
def b2bParitySigTailHex  : String := "c99583b1c8b42a98650f5daa75196c08bc0a404955a14847a979efb3dc8c2ae2"

def runAll : IO Unit := do
  -- 1. FIPS 202 SHAKE256 KATs
  assertEq "shake256_empty" (bytesToHex (shake256 ByteArray.empty 32))
    "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
  assertEq "shake256_abc" (bytesToHex (shake256 (ByteArray.mk #[0x61, 0x62, 0x63]) 32))
    "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739"
  assertEq "shake256_a5x200_160" (bytesToHex (shake256 (ByteArray.mk (Array.replicate 200 0xA5)) 160))
    "43d4d2e9a142d050383bdbc9c5f21a10b01003e6fc95d0b0d84a073a8cb2ef500fa90ad51f8d7f4a958865ee82e851be4043681357823aab168a4860baa09597e34975fffe819e39a257be051f8671e6925b7324deeea0b98d6227be189a25d8baa0b6b842be4b752bb7aded74b946fe65f24de519995cce44c0ee73a4ce4415575d593588cce8c7158c3ec8cae2188e823ee66b860e343a6fda76723739a16c"
  IO.println "PASS: FIPS 202 SHAKE256 KATs"

  -- 2. NIST ACVP SLH-DSA-SHAKE-256s keyGen tcId 91 & 92
  let kg91 := Shake256s.keygenFromSeeds (← mustHex "kg91_skSeed" kg91SkSeedHex)
    (← mustHex "kg91_skPrf" kg91SkPrfHex) (← mustHex "kg91_pkSeed" kg91PkSeedHex)
  assertEq "acvp_kg91_pk" (bytesToHex kg91.pk) kg91PkHex
  assertEq "acvp_kg91_sk_size" (toString kg91.sk.size) "128"

  let kg92 := Shake256s.keygenFromSeeds (← mustHex "kg92_skSeed" kg92SkSeedHex)
    (← mustHex "kg92_skPrf" kg92SkPrfHex) (← mustHex "kg92_pkSeed" kg92PkSeedHex)
  assertEq "acvp_kg92_pk" (bytesToHex kg92.pk) kg92PkHex
  IO.println "PASS: NIST ACVP SLH-DSA-SHAKE-256s keyGen (tcId 91, 92)"

  -- 3. NIST ACVP SLH-DSA-SHAKE-256s sigGen tg 29 tcId 252 (pure deterministic)
  let sk252 ← mustHex "sg252_sk" sg252SkHex
  let pk252 ← mustHex "sg252_pk" sg252PkHex
  let msg252 ← mustHex "sg252_msg" sg252MsgHex
  let ctx252 ← mustHex "sg252_ctx" sg252CtxHex
  let sig252 ← match Shake256s.signDeterministic sk252 ctx252 msg252 with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"sg252 sign failed: {repr e}"
  assertEq "acvp_sg252_len" (toString sig252.size) "29792"
  assertEq "acvp_sg252_head" (bytesToHex (sig252.extract 0 32)) sg252SigHeadHex
  assertEq "acvp_sg252_tail" (bytesToHex (sig252.extract (sigBytes - 32) sigBytes)) sg252SigTailHex
  assertEq "acvp_sg252_shake" (bytesToHex (shake256_32 sig252)) sg252SigShakeHex
  assertTrue "acvp_sg252_verify" (Shake256s.verify pk252 ctx252 msg252 sig252)
  assertTrue "acvp_sg252_tamper" (!Shake256s.verify pk252 ctx252 msg252 (flipByte sig252 0))
  assertTrue "acvp_sg252_fault"
    (match Shake256s.signWithFault sk252 ctx252 msg252 (sk252.extract 64 96) 10592 with
     | .error .faultDetected => true
     | _ => false)
  IO.println "PASS: NIST ACVP SLH-DSA-SHAKE-256s sigGen/sigVer (tg 29 tcId 252) + fault abort"

  -- 4. NIST ACVP SLH-DSA-SHAKE-256s sigGen tg 65 tcId 570 (pure hedged with additionalRandomness)
  let sk570 ← mustHex "sg570_sk" sg570SkHex
  let pk570 ← mustHex "sg570_pk" sg570PkHex
  let msg570 ← mustHex "sg570_msg" sg570MsgHex
  let ctx570 ← mustHex "sg570_ctx" sg570CtxHex
  let rnd570 ← mustHex "sg570_rnd" sg570RndHex
  let sig570 ← match Shake256s.signWithOptRand sk570 ctx570 msg570 rnd570 with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"sg570 sign failed: {repr e}"
  assertEq "acvp_sg570_head" (bytesToHex (sig570.extract 0 32)) sg570SigHeadHex
  assertEq "acvp_sg570_tail" (bytesToHex (sig570.extract (sigBytes - 32) sigBytes)) sg570SigTailHex
  assertEq "acvp_sg570_shake" (bytesToHex (shake256_32 sig570)) sg570SigShakeHex
  assertTrue "acvp_sg570_verify" (Shake256s.verify pk570 ctx570 msg570 sig570)
  IO.println "PASS: NIST ACVP SLH-DSA-SHAKE-256s sigGen/sigVer (tg 65 tcId 570)"

  -- 5. SLH-DSA-BLAKE2b-256s (F9 20) Lean <-> Rust exact parity + tamper + fault-injection abort
  let b2bSkSeed ← mustHex "b2b_skSeed" kg91SkSeedHex
  let b2bSkPrf  ← mustHex "b2b_skPrf" kg91SkPrfHex
  let b2bPkSeed ← mustHex "b2b_pkSeed" kg91PkSeedHex
  let b2b := Blake2b256s.keygenFromSeeds b2bSkSeed b2bSkPrf b2bPkSeed
  assertEq "b2b_parity_pk" (bytesToHex b2b.pk) b2bParityPkHex
  let b2bCtx := "ix-blackquartz-v1".toUTF8
  let b2bMsg := "hello post-quantum ix 1.0".toUTF8
  let optRand := ByteArray.mk (Array.replicate 32 0x5A)
  let prfOut := Blake2b256s.prfMsg b2bSkPrf optRand b2bMsg
  assertEq "b2b_parity_prf_msg" (bytesToHex prfOut) b2bParityPrfMsgHex
  let hmsgOut := Blake2b256s.hMsg prfOut b2bPkSeed (b2b.pk.extract 32 64) b2bMsg
  assertEq "b2b_parity_h_msg" (bytesToHex hmsgOut) b2bParityHMsgHex
  let b2bSig ← match Blake2b256s.signWithOptRand b2b.sk b2bCtx b2bMsg optRand with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"b2b sign failed: {repr e}"
  assertEq "b2b_parity_sig_head" (bytesToHex (b2bSig.extract 0 32)) b2bParitySigHeadHex
  assertEq "b2b_parity_sig_tail" (bytesToHex (b2bSig.extract (sigBytes - 32) sigBytes)) b2bParitySigTailHex
  assertEq "b2b_parity_sig_shake" (bytesToHex (shake256_32 b2bSig)) b2bParitySigShakeHex
  assertTrue "b2b_verify" (Blake2b256s.verify b2b.pk b2bCtx b2bMsg b2bSig)
  assertTrue "b2b_tamper_r" (!Blake2b256s.verify b2b.pk b2bCtx b2bMsg (flipByte b2bSig 0))
  assertTrue "b2b_tamper_fors" (!Blake2b256s.verify b2b.pk b2bCtx b2bMsg (flipByte b2bSig 32))
  assertTrue "b2b_tamper_ht" (!Blake2b256s.verify b2b.pk b2bCtx b2bMsg (flipByte b2bSig 10592))
  assertTrue "b2b_tamper_tail" (!Blake2b256s.verify b2b.pk b2bCtx b2bMsg (flipByte b2bSig (sigBytes - 1)))
  assertTrue "b2b_fault_abort"
    (match Blake2b256s.signWithFault b2b.sk b2bCtx b2bMsg optRand 32 with
     | .error .faultDetected => true
     | _ => false)
  assertTrue "b2b_ctx_too_long"
    (!Blake2b256s.verify b2b.pk (ByteArray.mk (Array.replicate 256 0x42)) b2bMsg b2bSig)
  IO.println "PASS: SLH-DSA-BLAKE2b-256s Lean<->Rust parity + tamper + fault abort"

  -- 6. Envelope runtime sanity checks matching proved theorems
  let wire20 ← match encode .blake2b256s b2bSig with
    | .ok w => pure w
    | .error e => throw <| IO.userError s!"encode F9 20 failed: {repr e}"
  assertEq "env_size" (toString wire20.size) "29796"
  assertTrue "env_decode_for"
    (match decodeFor .blake2b256s wire20 with
     | .ok s => s == b2bSig
     | .error _ => false)
  assertTrue "env_wrong_alg"
    (match decodeFor .shake256s wire20 with
     | .error (.unexpectedAlgorithm .shake256s .blake2b256s) => true
     | _ => false)
  IO.println "PASS: Envelope F9 20 / F9 21 checks"

end Tests.Ix.Crypto.BlackQuartz

def main : IO Unit :=
  Tests.Ix.Crypto.BlackQuartz.runAll
