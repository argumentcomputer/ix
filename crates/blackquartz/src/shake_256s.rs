//! FIPS 205 `SLH-DSA-SHAKE-256s` (`F9 21`) over pure `Keccak-f[1600]` / `SHAKE256`.

use crate::params::{self, M, N, PublicKey, SecretKey, SignError, Signature, SlhHash};
use crate::shake256::shake256_fixed;

struct ShakeSlhHash;

impl SlhHash for ShakeSlhHash {
    fn f(pk_seed: &[u8; N], adrs: &params::Adrs, m1: &[u8; N]) -> [u8; N] {
        shake256_fixed(&[pk_seed, &adrs.bytes, m1])
    }

    fn h(pk_seed: &[u8; N], adrs: &params::Adrs, m2_left: &[u8; N], m2_right: &[u8; N]) -> [u8; N] {
        shake256_fixed(&[pk_seed, &adrs.bytes, m2_left, m2_right])
    }

    fn t_l(pk_seed: &[u8; N], adrs: &params::Adrs, ml: &[u8]) -> [u8; N] {
        shake256_fixed(&[pk_seed, &adrs.bytes, ml])
    }

    fn prf(pk_seed: &[u8; N], sk_seed: &[u8; N], adrs: &params::Adrs) -> [u8; N] {
        shake256_fixed(&[pk_seed, &adrs.bytes, sk_seed])
    }

    fn prf_msg(sk_prf: &[u8; N], opt_rand: &[u8; N], msg: &[u8]) -> [u8; N] {
        shake256_fixed(&[sk_prf, opt_rand, msg])
    }

    fn h_msg(r: &[u8; N], pk_seed: &[u8; N], pk_root: &[u8; N], msg: &[u8]) -> [u8; M] {
        shake256_fixed(&[r, pk_seed, pk_root, msg])
    }
}

/// FIPS 205 Algorithm 18: deterministic `SLH-DSA-SHAKE-256s` key generation.
#[must_use]
pub fn keygen_from_seeds(
    sk_seed: &[u8; N],
    sk_prf: &[u8; N],
    pk_seed: &[u8; N],
) -> (SecretKey, PublicKey) {
    params::keygen_internal::<ShakeSlhHash>(sk_seed, sk_prf, pk_seed)
}

/// Generates a fresh `SLH-DSA-SHAKE-256s` keypair from the OS CSPRNG.
pub fn keygen() -> Result<(SecretKey, PublicKey), SignError> {
    let sk_seed = params::random_opt_rand()?;
    let sk_prf = params::random_opt_rand()?;
    let pk_seed = params::random_opt_rand()?;
    Ok(keygen_from_seeds(&sk_seed, &sk_prf, &pk_seed))
}

/// Pure-mode hedged `SLH-DSA-SHAKE-256s` signing (OS CSPRNG `opt_rand` + verify-after-sign abort).
pub fn sign(sk: &SecretKey, ctx: &[u8], msg: &[u8]) -> Result<Signature, SignError> {
    let opt_rand = params::random_opt_rand()?;
    params::sign_pure_with_rand::<ShakeSlhHash>(sk, ctx, msg, &opt_rand, None)
}

/// Pure-mode deterministic `SLH-DSA-SHAKE-256s` signing (`opt_rand = PK.seed`, FIPS 205 Alg 22,
/// + verify-after-sign).
pub fn sign_deterministic(sk: &SecretKey, ctx: &[u8], msg: &[u8]) -> Result<Signature, SignError> {
    params::sign_pure_with_rand::<ShakeSlhHash>(sk, ctx, msg, sk.pk_seed(), None)
}

/// Pure-mode `SLH-DSA-SHAKE-256s` signing with explicit `opt_rand` (+ verify-after-sign).
pub fn sign_with_opt_rand(
    sk: &SecretKey,
    ctx: &[u8],
    msg: &[u8],
    opt_rand: &[u8; N],
) -> Result<Signature, SignError> {
    params::sign_pure_with_rand::<ShakeSlhHash>(sk, ctx, msg, opt_rand, None)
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
    params::sign_pure_with_rand::<ShakeSlhHash>(sk, ctx, msg, opt_rand, Some(flip_byte_idx))
}

/// Pure-mode `SLH-DSA-SHAKE-256s` verification (`ctx.len() <= 255`, FIPS 205 Algorithm 24).
#[must_use]
pub fn verify(pk: &PublicKey, ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    params::verify_pure::<ShakeSlhHash>(pk, ctx, msg, sig)
}

/// Internal-interface `SLH-DSA-SHAKE-256s` signing (FIPS 205 Algorithm 19).
#[must_use]
pub fn sign_internal(msg: &[u8], sk: &SecretKey, opt_rand: &[u8; N]) -> Signature {
    params::sign_internal::<ShakeSlhHash>(msg, sk, opt_rand)
}

/// Internal-interface `SLH-DSA-SHAKE-256s` verification (FIPS 205 Algorithm 20).
#[must_use]
pub fn verify_internal(msg: &[u8], sig: &[u8], pk: &PublicKey) -> bool {
    params::verify_internal::<ShakeSlhHash>(msg, sig, pk)
}
