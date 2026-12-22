//! `SLH-DSA-BLAKE2b-256s` (`F9 20`) instantiated with RFC 7693 `BLAKE2b-512` and
//! frozen `Ix 1.0` `personal` tags (`ix/slh/{f,h,tl,hmsg,prf,prfmsg}/v1`).

use blake2b_simd::Params;

use crate::params::{
    self, M, N, PERSONAL_SLH_F, PERSONAL_SLH_H, PERSONAL_SLH_HMSG, PERSONAL_SLH_PRF,
    PERSONAL_SLH_PRF_MSG, PERSONAL_SLH_TL, PublicKey, SecretKey, SignError, Signature, SlhHash,
};

struct Blake2bSlhHash;

fn blake2b_trunc_n(personal: &[u8; 16], parts: &[&[u8]]) -> [u8; N] {
    let mut state = Params::new().hash_length(64).personal(personal).to_state();
    for part in parts {
        state.update(part);
    }
    let digest = state.finalize();
    let mut out = [0u8; N];
    out.copy_from_slice(&digest.as_bytes()[0..N]);
    out
}

fn blake2b_keyed_trunc_n(key: &[u8; N], personal: &[u8; 16], parts: &[&[u8]]) -> [u8; N] {
    let mut state = Params::new()
        .hash_length(64)
        .key(key)
        .personal(personal)
        .to_state();
    for part in parts {
        state.update(part);
    }
    let digest = state.finalize();
    let mut out = [0u8; N];
    out.copy_from_slice(&digest.as_bytes()[0..N]);
    out
}

impl SlhHash for Blake2bSlhHash {
    fn f(pk_seed: &[u8; N], adrs: &params::Adrs, m1: &[u8; N]) -> [u8; N] {
        blake2b_trunc_n(PERSONAL_SLH_F, &[pk_seed, &adrs.bytes, m1])
    }

    fn h(pk_seed: &[u8; N], adrs: &params::Adrs, m2_left: &[u8; N], m2_right: &[u8; N]) -> [u8; N] {
        blake2b_trunc_n(PERSONAL_SLH_H, &[pk_seed, &adrs.bytes, m2_left, m2_right])
    }

    fn t_l(pk_seed: &[u8; N], adrs: &params::Adrs, ml: &[u8]) -> [u8; N] {
        blake2b_trunc_n(PERSONAL_SLH_TL, &[pk_seed, &adrs.bytes, ml])
    }

    fn prf(pk_seed: &[u8; N], sk_seed: &[u8; N], adrs: &params::Adrs) -> [u8; N] {
        blake2b_keyed_trunc_n(sk_seed, PERSONAL_SLH_PRF, &[pk_seed, &adrs.bytes])
    }

    fn prf_msg(sk_prf: &[u8; N], opt_rand: &[u8; N], msg: &[u8]) -> [u8; N] {
        blake2b_keyed_trunc_n(sk_prf, PERSONAL_SLH_PRF_MSG, &[opt_rand, msg])
    }

    fn h_msg(r: &[u8; N], pk_seed: &[u8; N], pk_root: &[u8; N], msg: &[u8]) -> [u8; M] {
        let mut state = Params::new()
            .hash_length(64)
            .personal(PERSONAL_SLH_HMSG)
            .to_state();
        state.update(r);
        state.update(pk_seed);
        state.update(pk_root);
        state.update(msg);
        let digest = state.finalize();
        let mut out = [0u8; M];
        out.copy_from_slice(&digest.as_bytes()[0..M]);
        out
    }
}

/// Exposes `H_msg` for Lean↔Rust parity testing.
#[must_use]
pub fn h_msg(r: &[u8; N], pk_seed: &[u8; N], pk_root: &[u8; N], msg: &[u8]) -> [u8; M] {
    Blake2bSlhHash::h_msg(r, pk_seed, pk_root, msg)
}

/// Exposes `PRF_msg` for Lean↔Rust parity testing.
#[must_use]
pub fn prf_msg(sk_prf: &[u8; N], opt_rand: &[u8; N], msg: &[u8]) -> [u8; N] {
    Blake2bSlhHash::prf_msg(sk_prf, opt_rand, msg)
}

/// Deterministic `SLH-DSA-BLAKE2b-256s` key generation from `(SK.seed, SK.prf, PK.seed)`.
#[must_use]
pub fn keygen_from_seeds(
    sk_seed: &[u8; N],
    sk_prf: &[u8; N],
    pk_seed: &[u8; N],
) -> (SecretKey, PublicKey) {
    params::keygen_internal::<Blake2bSlhHash>(sk_seed, sk_prf, pk_seed)
}

/// Generates a fresh `SLH-DSA-BLAKE2b-256s` keypair from the OS CSPRNG.
pub fn keygen() -> Result<(SecretKey, PublicKey), SignError> {
    let sk_seed = params::random_opt_rand()?;
    let sk_prf = params::random_opt_rand()?;
    let pk_seed = params::random_opt_rand()?;
    Ok(keygen_from_seeds(&sk_seed, &sk_prf, &pk_seed))
}

/// Pure-mode hedged `SLH-DSA-BLAKE2b-256s` signing (OS CSPRNG `opt_rand` + verify-after-sign abort).
pub fn sign(sk: &SecretKey, ctx: &[u8], msg: &[u8]) -> Result<Signature, SignError> {
    let opt_rand = params::random_opt_rand()?;
    params::sign_pure_with_rand::<Blake2bSlhHash>(sk, ctx, msg, &opt_rand, None)
}

/// Pure-mode deterministic `SLH-DSA-BLAKE2b-256s` signing (`opt_rand = PK.seed`, FIPS 205 Alg 22,
/// + verify-after-sign).
pub fn sign_deterministic(sk: &SecretKey, ctx: &[u8], msg: &[u8]) -> Result<Signature, SignError> {
    params::sign_pure_with_rand::<Blake2bSlhHash>(sk, ctx, msg, sk.pk_seed(), None)
}

/// Pure-mode `SLH-DSA-BLAKE2b-256s` signing with explicit `opt_rand` (+ verify-after-sign).
pub fn sign_with_opt_rand(
    sk: &SecretKey,
    ctx: &[u8],
    msg: &[u8],
    opt_rand: &[u8; N],
) -> Result<Signature, SignError> {
    params::sign_pure_with_rand::<Blake2bSlhHash>(sk, ctx, msg, opt_rand, None)
}

/// Fault-injection test hook: flips byte `flip_byte_idx` before the mandatory verify-after-sign
/// check, proving corrupt signatures abort with `SignError::FaultDetected`.
pub fn sign_with_fault(
    sk: &SecretKey,
    ctx: &[u8],
    msg: &[u8],
    opt_rand: &[u8; N],
    flip_byte_idx: usize,
) -> Result<Signature, SignError> {
    params::sign_pure_with_rand::<Blake2bSlhHash>(sk, ctx, msg, opt_rand, Some(flip_byte_idx))
}

/// Pure-mode `SLH-DSA-BLAKE2b-256s` verification (`ctx.len() <= 255`).
#[must_use]
pub fn verify(pk: &PublicKey, ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    params::verify_pure::<Blake2bSlhHash>(pk, ctx, msg, sig)
}

/// Internal-interface `SLH-DSA-BLAKE2b-256s` signing (FIPS 205 Algorithm 19).
#[must_use]
pub fn sign_internal(msg: &[u8], sk: &SecretKey, opt_rand: &[u8; N]) -> Signature {
    params::sign_internal::<Blake2bSlhHash>(msg, sk, opt_rand)
}

/// Internal-interface `SLH-DSA-BLAKE2b-256s` verification (FIPS 205 Algorithm 20).
#[must_use]
pub fn verify_internal(msg: &[u8], sig: &[u8], pk: &PublicKey) -> bool {
    params::verify_internal::<Blake2bSlhHash>(msg, sig, pk)
}
