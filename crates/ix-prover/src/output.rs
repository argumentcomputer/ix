//! Retired Protocol `v6` proof output module.
//!
//! Protocol `v6` proof emission (`IXAIUR2\0` / `BLAKE3`) was retired in
//! `Ix 0.6.0`; all live proving emits Pure Protocol `v7` (`F9 00 00 06` via
//! [`crate::v7::V7System::prove_outcome`]).

pub(crate) fn retired_v6_proof_error() -> String {
  "Protocol v6 proof emission (IXAIUR2\\0) was retired in Ix 0.6.0; prove with Pure Protocol v7 (V7System::prove_outcome / F9 00)"
    .into()
}
