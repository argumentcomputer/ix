//! Generate immutable BLS12-381 prepared-line fixtures from fixed G2 anchors.
//!
//! The default anchors are two copies of the G2 generator. `--tau` uses the
//! generator and `[tau]G2` for the public test scalar
//! `Fr::from_le_bytes_mod_order(blake3(TEST_TAU_DOMAIN))`; that scalar is a
//! test value, not a trusted-setup secret.

use ark_bls12_381::{Fr, G2Affine};
use ark_ec::{AffineRepr, CurveGroup};
use ark_ff::PrimeField;
use ark_serialize::CanonicalSerialize;
use ix_proof_compression::{
  aiur_backend::native_field::integer, aiur_backend::pairing, kzg::Bls12381,
};
use std::{fs, path::PathBuf};

const TEST_TAU_DOMAIN: &[u8] = b"ix-aiur-bls12-381-pairing-test-tau";

fn main() -> Result<(), Box<dyn std::error::Error>> {
  let directory = PathBuf::from(
    std::env::args()
      .nth(1)
      .ok_or("usage: aiur_pairing_lines_bls12_381 NEW_DIRECTORY [--tau]")?,
  );
  fs::create_dir(&directory)?;
  let tau_mode = std::env::args().any(|arg| arg == "--tau");
  let generator = G2Affine::generator();
  let anchors = if tau_mode {
    let tau =
      Fr::from_le_bytes_mod_order(blake3::hash(TEST_TAU_DOMAIN).as_bytes());
    [generator, (generator * tau).into_affine()]
  } else {
    [generator; 2]
  };
  let rows = pairing::fixed_lines_bls12_381(anchors)?;
  let lines = rows
    .iter()
    .map(|row| {
      row
        .iter()
        .map(|value| integer::<Bls12381>(*value).to_string())
        .collect::<Vec<_>>()
        .join(" ")
    })
    .collect::<Vec<_>>()
    .join("\n")
    + "\n";
  fs::write(directory.join("lines.txt"), &lines)?;
  let mut encoded = vec![];
  for point in anchors {
    point.serialize_compressed(&mut encoded)?;
  }
  fs::write(directory.join("anchors.bin"), &encoded)?;
  let provenance = serde_json::json!({
    "format":"ix-aiur-bls12-381-fixed-lines-v1",
    "anchors": if tau_mode {
      "ark-bls12-381 0.5.0 G2 generator and [tau]G2 for the public test scalar tau"
    } else {
      "two copies of ark-bls12-381 0.5.0 G2 generator"
    },
    "test_tau_domain": tau_mode.then(|| String::from_utf8_lossy(TEST_TAU_DOMAIN).into_owned()),
    "anchor_blake3":blake3::hash(&encoded).to_hex().as_str(),
    "anchor_bytes":encoded,
    "anchor_coordinates":anchors.map(|point| [point.x.c0.to_string(),point.x.c1.to_string(),point.y.c0.to_string(),point.y.c1.to_string()]),
    "lines_blake3":blake3::hash(lines.as_bytes()).to_hex().as_str(),
    "rows":rows.len(),"fields_per_row":63,
    "field_limb_bits":80,"prepared_source":"ark-ec 0.5.0 bls12::G2Prepared"
  });
  fs::write(
    directory.join("provenance.json"),
    serde_json::to_vec_pretty(&provenance)?,
  )?;
  println!("prepared {} authenticated constant rows", rows.len());
  Ok(())
}
