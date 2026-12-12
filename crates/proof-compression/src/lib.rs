//! Legacy pairing-based KZG/PLONK proof compression for Ix: the Aiur-compiled
//! compression stages and the native BN254 / BLS12-381 KZG and PLONK backends
//! they prove with.
//!
//! # Legacy Pairing Disclaimer (Unsupported in Production)
//!
//! All pairing-based compression endpoints in this crate are **legacy academic
//! demonstrations** — **NOT** supported in production, grouped under
//! `ix legacy`, and refused by `ix verify` unless `--allow-legacy` is passed
//! (see `docs/legacy-pairing.md` and `docs/security.md`):
//! - **BLS12-381:** `~113.4` bits classical security (limited by Cheon's
//!   attack on the published `2^28 - 2` Filecoin `challenge_19` setup powers —
//!   **not** 126–128 bits), `0` bits post-quantum (broken by Shor's algorithm).
//! - **BN254:** `~100` bits classical security (limited by exTNFS in `Fq^12`;
//!   `~113.5` bits Cheon on Aztec Ignition), `0` bits post-quantum (Shor).
//!
//! For supported production compression (no trusted setup, hash-based), use
//! `stark-shrinker` (`ix compress --stark` / `ix compress --stark-zk`).

pub mod aiur_backend;
pub mod kzg;
pub mod statement;
mod storage;
#[cfg(test)]
mod test_support;
