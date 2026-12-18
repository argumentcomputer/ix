//! A shard that owns an inductive block owns every recursor record that
//! eliminates it: IxVM installs a block's formers, constructors and recursors
//! in one step.

use ix_common::address::Address;
use ixon::Env;
use ixon::shard::{
  LeafRefinement, RecursorIndex, ShardManifest, ShardPlanConfig,
  build_static_manifest, static_block_profile,
};
use rustc_hash::FxHashMap;
use std::path::{Path, PathBuf};

fn environments(dir: &Path, out: &mut Vec<PathBuf>) {
  for entry in std::fs::read_dir(dir).unwrap() {
    let entry = entry.unwrap();
    let path = entry.path();
    let kind = entry.file_type().unwrap();
    if kind.is_dir() {
      environments(&path, out);
    } else if kind.is_file() && path.extension().is_some_and(|x| x == "ixe") {
      out.push(path);
    }
  }
}

/// Every `(block, recursor record)` pair of `index` the manifest lists in two
/// different shards.
fn separated(
  manifest: &ShardManifest,
  index: &RecursorIndex,
) -> Vec<(Address, Address)> {
  let mut shard_of: FxHashMap<&Address, usize> = FxHashMap::default();
  for (k, shard) in manifest.shards.iter().enumerate() {
    for block in &shard.blocks {
      shard_of.insert(block, k);
    }
  }
  let mut out = Vec::new();
  for (block, recursors) in index.iter() {
    for r in recursors {
      if let (Some(a), Some(b)) = (shard_of.get(block), shard_of.get(r))
        && a != b
      {
        out.push((block.clone(), r.clone()));
      }
    }
  }
  out
}

/// Over every fixture environment, static partitions into 2, 4, 8 and 16
/// shards, and a bisection of each 2-shard manifest's leaves, keep every
/// inductive block and its recursor records in one shard. A refinement
/// that cuts them apart is refused.
#[test]
fn partitions_keep_recursors_with_their_inductive_block() {
  let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../IxCC/fixtures");
  let mut paths = Vec::new();
  environments(&root, &mut paths);
  paths.sort();
  assert!(!paths.is_empty(), "no fixtures under {}", root.display());
  let mut pairs = 0usize;
  let mut refused = 0usize;
  for path in &paths {
    let bytes = std::fs::read(path).unwrap();
    let env = Env::get(&mut bytes.as_slice())
      .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let index = RecursorIndex::new(&env);
    let profile = static_block_profile(&env);
    for n in [2usize, 4, 8, 16] {
      if n > profile.num_blocks() {
        continue;
      }
      let (manifest, _) = build_static_manifest(
        &profile,
        &ShardPlanConfig::with_target_shards(n),
      );
      let split = separated(&manifest, &index);
      assert!(split.is_empty(), "{} into {n}: {split:?}", path.display());
      if n != 2 {
        continue;
      }
      let ids: Vec<u32> = manifest
        .shards
        .iter()
        .filter(|s| s.blocks.len() > 2)
        .map(|s| s.id)
        .collect();
      if let Ok((bisected, _)) = manifest.bisect_leaves(&profile, &ids) {
        let split = separated(&bisected, &index);
        assert!(split.is_empty(), "{} bisected: {split:?}", path.display());
      }
      // Move one recursor record away from its block: refused.
      if let Some(shard) = manifest.shards.iter().find(|s| {
        s.blocks.iter().any(|b| !index.recursors(b).is_empty())
          && s.blocks.len() > 1
      }) {
        let block =
          shard.blocks.iter().find(|b| !index.recursors(b).is_empty()).unwrap();
        let recursor = &index.recursors(block)[0];
        if recursor != block {
          let rest: Vec<Address> =
            shard.blocks.iter().filter(|b| *b != recursor).cloned().collect();
          let refinement = LeafRefinement {
            id: shard.id,
            parts: vec![rest, vec![recursor.clone()]],
            part_peaks: vec![0, 0],
          };
          let err = manifest.refine(&profile, &[refinement], &[]).unwrap_err();
          assert!(err.contains("is cut from"), "{err}");
          refused += 1;
        }
      }
    }
    pairs += index.iter().map(|(_, r)| r.len()).sum::<usize>();
  }
  assert!(pairs > 0);
  assert!(refused > 0);
}
