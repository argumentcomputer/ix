//! `BlackQuartz` Cat-5 stateless hash-based signatures for `Ix 1.0`.
//!
//! Provides:
//! - `SLH-DSA-BLAKE2b-256s` (`F9 20`): RFC 7693 `BLAKE2b-512` tweakable hashes with frozen
//!   `Ix 1.0` `personal` tags (`ix/slh/{f,h,tl,hmsg,prf,prfmsg}/v1`).
//! - `SLH-DSA-SHAKE-256s` (`F9 21`): FIPS 205 over pure zero-dependency `Keccak-f[1600]` /
//!   `SHAKE256`.
//! - Fail-closed `Ix 0.6.0` envelope codecs (`[0xF9, 0x20|0x21, 0x00, 0x06] || sig[29792]`).
//!
//! All signing entry points default to OS-CSPRNG hedged `opt_rand` and enforce a mandatory
//! verify-after-sign self-check that aborts with `SignError::FaultDetected` on any fault.

pub mod blake2b_256s;
pub mod envelope;
pub mod params;
pub mod shake256;
pub mod shake_256s;

pub use envelope::{ENVELOPE_BYTES, EnvelopeError, HEADER_BYTES};
pub use params::{
    Algorithm, IX_VERSION_V0_6, MAX_CONTEXT_BYTES, PK_BYTES, PublicKey, SIG_BYTES, SK_BYTES,
    SecretKey, SignError, Signature, TAG_BLAKE2B_256S, TAG_SHAKE_256S,
};
