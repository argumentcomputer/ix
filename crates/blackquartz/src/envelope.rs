//! `Ix 0.6.0` `F9 20` / `F9 21` signature envelope codec (`[0xF9, 0x20|0x21, 0x00, 0x06] || sig[29792]`).

use crate::params::{
    Algorithm, IX_VERSION_V0_6, SIG_BYTES, Signature, TAG_BLAKE2B_256S, TAG_SHAKE_256S,
};

/// Wire length of the outer envelope header (`tag[2] || IxVersion[2]`).
pub const HEADER_BYTES: usize = 4;
/// Exact wire length of an encoded `F9 20` or `F9 21` signature envelope.
pub const ENVELOPE_BYTES: usize = HEADER_BYTES + SIG_BYTES; // 29_796

/// Structured fail-closed decoding error for `BlackQuartz` envelopes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnvelopeError {
    /// Input had fewer than `HEADER_BYTES` (4) bytes.
    TruncatedHeader(usize),
    /// Tag bytes were neither `F9 20` nor `F9 21`.
    InvalidTag([u8; 2]),
    /// `IxVersion` bytes were not `[0x00, 0x06]`.
    InvalidVersion([u8; 2]),
    /// Algorithm tag did not match the expected algorithm.
    UnexpectedAlgorithm {
        expected: Algorithm,
        actual: Algorithm,
    },
    /// Payload after the 4-byte header was shorter than `SIG_BYTES` (29,792).
    TruncatedPayload(usize),
    /// Payload after the 4-byte header had trailing bytes beyond `SIG_BYTES` (29,792).
    TrailingBytes(usize),
}

/// Encodes `(alg, sig)` as `[0xF9, 0x20|0x21, 0x00, 0x06] || sig[29792]`.
#[must_use]
pub fn encode(alg: Algorithm, sig: &Signature) -> Vec<u8> {
    let mut out = Vec::with_capacity(ENVELOPE_BYTES);
    out.extend_from_slice(&alg.header_bytes());
    out.extend_from_slice(sig.as_bytes());
    out
}

/// Decodes any valid `BlackQuartz` envelope (`F9 20` or `F9 21`), failing closed on any malformation.
pub fn decode(bytes: &[u8]) -> Result<(Algorithm, Signature), EnvelopeError> {
    if bytes.len() < HEADER_BYTES {
        return Err(EnvelopeError::TruncatedHeader(bytes.len()));
    }
    let tag = [bytes[0], bytes[1]];
    let alg = if tag == TAG_BLAKE2B_256S {
        Algorithm::Blake2b256s
    } else if tag == TAG_SHAKE_256S {
        Algorithm::Shake256s
    } else {
        return Err(EnvelopeError::InvalidTag(tag));
    };
    let ver = [bytes[2], bytes[3]];
    if ver != IX_VERSION_V0_6 {
        return Err(EnvelopeError::InvalidVersion(ver));
    }
    let payload = &bytes[HEADER_BYTES..];
    if payload.len() < SIG_BYTES {
        return Err(EnvelopeError::TruncatedPayload(payload.len()));
    }
    if payload.len() > SIG_BYTES {
        return Err(EnvelopeError::TrailingBytes(payload.len() - SIG_BYTES));
    }
    let sig = Signature::from_slice(payload).expect("payload len checked == SIG_BYTES");
    Ok((alg, sig))
}

/// Decodes a `BlackQuartz` envelope and enforces the expected algorithm tag.
pub fn decode_for(expected: Algorithm, bytes: &[u8]) -> Result<Signature, EnvelopeError> {
    let (actual, sig) = decode(bytes)?;
    if actual != expected {
        return Err(EnvelopeError::UnexpectedAlgorithm { expected, actual });
    }
    Ok(sig)
}
