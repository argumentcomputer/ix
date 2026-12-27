pub use crate::request::Request;
pub use aiur::trace::stark::planning::{Options, RetentionPolicy};
use serde::{Deserialize, Serialize};
use std::path::Path;

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum Kind {
  Ixvm,
  Recursion,
}

/// Cryptographic STARK proving protocol version selected by `ix-prover`.
///
/// Legacy Protocol `v6` (`Fp^3` + BLAKE3) was retired in `Ix 0.6.0`; Pure `v7`
/// (`Fp^5` + `BLAKE2b-512` 128-bit PQ QROM, `mla=4, lfp=8` contractive
/// recursion) is the sole active STARK protocol.
#[derive(Clone, Copy, Debug, Default, Deserialize, Serialize, PartialEq, Eq, Hash)]
#[serde(rename_all = "kebab-case")]
pub enum ProtocolMode {
  /// Protocol `v7` (`F9 00`, `Fp^5` + `BLAKE2b-512` + Stage-1 pinning).
  #[default]
  V7,
  /// Protocol `v7-zk` (`F9 02`, `Fp^5` + `64 B` keyed `BLAKE2b-512` leaf salts
  /// + `W_R = 8` + `fixed_outer_shape = true` + `zk_seed.len() >= 32`).
  V7Zk,
}

impl ProtocolMode {
  pub const fn label(self) -> &'static str {
    match self {
      Self::V7 => "v7 (F9 00)",
      Self::V7Zk => "v7-zk (F9 02)",
    }
  }
}

pub fn atomic_json(path: &Path, value: &impl Serialize) -> Result<(), String> {
  use std::io::Write;
  let tmp = path.with_extension(format!("tmp.{}", std::process::id()));
  // Recursive inputs encode each proof byte as a JSON number. Without a
  // buffer every token is its own write syscall: seconds per proof.
  let mut file = std::io::BufWriter::new(
    std::fs::File::create(&tmp).map_err(|e| e.to_string())?,
  );
  serde_json::to_writer(&mut file, value).map_err(|e| e.to_string())?;
  file.flush().map_err(|e| e.to_string())?;
  drop(file);
  std::fs::rename(tmp, path).map_err(|e| e.to_string())
}

pub fn read_json<T: serde::de::DeserializeOwned>(
  path: &Path,
) -> Result<T, String> {
  let file = std::fs::File::open(path)
    .map_err(|e| format!("{}: {e}", path.display()))?;
  serde_json::from_reader(std::io::BufReader::new(file))
    .map_err(|e| format!("{}: {e}", path.display()))
}
