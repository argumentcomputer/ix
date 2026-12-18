# Capacities of the pinned 4-hop `lean-tiling2-v1` ladder

`hop2/`, `hop3/` and `hop4/outer-optb.input.json` are the `ix-tiling-v2-input-2` inputs of
`tiling_export2 --goldilocks` from which the pinned keys of hops 2, 3 and 4 were built. No build,
check or `ix` command reads them. The keys stay pinned by digest: `hop_pins` of
`tools/ep1-tiling2/outer-meta.json`, `tools/ep1-tiling2/manifest.json`, and the `lean-tiling2-v1`
lines of `tools/formal-aiur.keys`. The files are here so that those keys can be derived again
without a prover bundle.

## Source

The files come from a run of `Scripts/BuildEp1Tiling2Bundle.sh --gpu-device 0` at `e7f07cd1a2` on
2026-12-14. It started from the Init+Std aggregate root
`2d2e6c58a511c7c3e9ae159991e64b77c5f94cb756208a6c3269007f1183f4ae` and built a 9.69 GB bundle in
737.6 s. Each file is that run's `hopN-t2/outer-optb.input.json`, written by `build_hop_input` from
`tiling2_size`'s sizing of hop N's program on hop N−1's proof.

That bundle's hop-2 and hop-3 keys have the digests of `hop_pins[1]` and `hop_pins[2]`. From
`hop4/` and its hop-3 key, `Scripts/KeyDiffTiling2.lean caps` (below) gives the six committed
`outer-stark-*.vk` byte for byte, with the fixed-trace root taken from each key.

The `artifact` field is the only change from the bundle's files. There it held the absolute path of
the program in the build machine's work directory; here it holds `../hopN-fixed.ixa`.

| file | bytes | BLAKE3 | bundle's file: bytes, BLAKE3 |
|---|---|---|---|
| `hop2/outer-optb.input.json` | 29,279 | `5a93c8085181fffc3b75114f5f36bcf62aaf1498ab72994e01b3d4483aea02aa` | 29,330, `a413a53b9c4e5f278d6f743917a33ab16c507bdec0144a23acc2c85994346a49` |
| `hop3/outer-optb.input.json` | 24,720 | `68a2a0fe21febea272bec3865b534d2716ffa38b225560ea99396370b89d4c0f` | 24,771, `7812801c8a026bd18f50f8b9693d59a19b61880bd9f4d36e29de70f8da6a9b38` |
| `hop4/outer-optb.input.json` | 24,822 | `bf82c61646e1699bdc29ff5626d6119bcddaf304969310002b6fbfb8280a4fa6` | 24,873, `9d36e7ded81fa47196279f6215acb54d43e328c2ab4ba45b0db197cff9790acb` |

With a copy of the bundle's file `F`, this command prints nothing:
`cmp <(jq -S 'del(.artifact)' F) <(jq -S 'del(.artifact)' hopN/outer-optb.input.json)`.

## What each file determines

| hop | `width` | `shards` | `circuits` | `wide` | `rom` | `artifact_blake3` (the hop program) | predecessor key | key built from it |
|---|---|---|---|---|---|---|---|---|
| 2 | 12 | 6 | 312 | 55 | 13 | `43b04f803b378e7934b770002e98f78d2133e72e42e06c6d0b87a81f9ba56bb1` | hop 1, `hop_pins[0]`, 562,219 B | `hop_pins[1]`, 109,863 B |
| 3 | 12 | 5 | 304 | 7 | 13 | `d71bff2b0349a99a90986ca099c7726eebc05f37125bf6dfe036952afe4b84a4` | hop 2 | `hop_pins[2]`, 11,703 B |
| 4 | 20 | 1 | 311 | 1 | 13 | `528545e64e0e99e160485b29f378ed7426cb6be153c8cb06f9511be8b3d7a3d5` | hop 3 | the six `tools/ep1-tiling2/outer-stark-*.vk` |

* **`artifact_blake3`.** This is the BLAKE3 of the output of
  `stark-export export-trace hopN-fixed.ixa --fixed-hop <hop N−1 key>`, the program
  `FixedHop::verify_root` of the predecessor key.
* **What the predecessor key and a file give.** Together they determine the layout that
  `tiling_export2` writes, and so every circuit record and height of the key. They also determine
  the fixed matrices, and so the fixed-trace commitment.
* **The other inputs** are constants of the script:
  * at hops 2 and 3, the `compact` profile, the pinning flag and lookup group size 4;
  * at hop 4, the profile of the key and group size 3.
* **Dependence on the root.** The capacities are row counts measured on proofs that descend from the
  root above. They are the only inputs of these keys that depend on the root.
* **The hop-4 file does not depend on the hop-4 profile or its log blowup.** The sizing executes
  hop 4's program on hop 3's proof. The query bounds of `build_hop_input` read hop 3's key and
  proof.
* **After a re-pin.** `Scripts/BuildEp1Tiling2Bundle.sh --update-pins` verifies the intermediate
  hop VK digests against `hop_pins[0..2]` of `tools/ep1-tiling2/outer-meta.json`, copies
  `hop1.vk`–`hop3.vk` into `tools/ep1-tiling2/`, and snapshots `hop2/`, `hop3/`, and
  `hop4/outer-optb.input.json` from the new run's `hopN-t2/outer-optb.input.json`, rewriting
  `.artifact` to `../hopN-fixed.ixa`.

## `artifact`

`tiling_export2` reads `artifact` as a path and resolves a relative path against the directory of
the input file. It rejects bytes whose BLAKE3 differs from `artifact_blake3`, so the path is not
trusted. `../hopN-fixed.ixa` is where the bundle script's work directory keeps the program: the
input is at `$WORK_DIR/hopN-t2/outer-optb.input.json` and the program at
`$WORK_DIR/hopN-fixed.ixa`. The caps mode of `Scripts/KeyDiffTiling2.lean` does not read
`artifact`.

## Deriving the keys again

### 1. Records, parameters and `vk_digest`

This route runs interpreted in a built checkout. It needs no new target and no GPU; each run takes a
few minutes and about 10 GB of memory. The caps mode of `Scripts/KeyDiffTiling2.lean` takes these
steps:

1. It compiles hop N's program from the predecessor key, as `stark-export export-trace --fixed-hop`
   does, and compares it with `artifact_blake3`.
2. It computes the layout fields that `tiling_export2` writes.
3. It derives the key, takes the fixed-trace root from the given key file, and compares the bytes.

It needs both the predecessor key and the key:

* The hop-4 keys are in `tools/ep1-tiling2/`.
* The hop-1, hop-2 and hop-3 keys are pinned by digest only (`hop_pins`).
* The hop-1 key is the output of
  `Scripts/KeyDiffHop1.lean tools/ep1-tiling2/outer-meta.json --only fri-seg-pad --out-dir DIR`,
  written as `DIR/hop1-lean-fri-seg-pad.vk`. It takes about 35 minutes interpreted.
* The hop-2 and hop-3 key files come from a bundle run's work directory (`hop2-prove/root-vk.bin`,
  `hop3-prove/root-vk.bin`). Check their BLAKE3 against `hop_pins` before use.

```sh
C=tools/ep1-tiling2-caps; K=tools/ep1-tiling2; R="lake env lean --run Scripts/KeyDiffTiling2.lean caps"
# hop 4: compact-lb5, balanced-lb5, fast-lb5; with --zk against outer-stark-zk-<profile>.vk
$R $C/hop4/outer-optb.input.json hop3.vk $K/outer-stark-compact-lb5.vk --profile compact-lb5
$R $C/hop4/outer-optb.input.json hop3.vk $K/outer-stark-zk-compact-lb5.vk --profile compact-lb5 --zk
# hop 3
$R $C/hop3/outer-optb.input.json hop2.vk hop3.vk --profile compact --pinned --lookup-group-size 4
# hop 2 (the program from stark-export, see below)
$R $C/hop2/outer-optb.input.json hop1.vk hop2.vk --profile compact --pinned --lookup-group-size 4 \
  --ixa hop2-fixed.ixa
```

The expected last line is
`key-diff-tiling2 caps: artifact digest equal: true, layout fields equal: true (not compared), key bytes equal: true`,
and the exit code is 0. Two options help:

* `--layout FILE` also compares the 13 layout fields with a `layout.json`.
* `--out FILE` writes the derived key.

At hop 2, compiling the program in the interpreter takes more than an hour. `--ixa` reads instead
the bytes that `stark-export export-trace hop2-fixed.ixa --fixed-hop hop1.vk` writes. Those bytes
are still checked against `artifact_blake3`, but that ties the program to this file, not to the
hop-1 key.

### 2. Layout and fixed tables

This route needs the built tools of the bundle script. Hop 4 is shown; hops 2 and 3 work the same
way:

```sh
W=work; mkdir -p $W/hop4-t2; cp $C/hop4/outer-optb.input.json $W/hop4-t2/
MultiStark/.lake/build/bin/stark-export export-trace $W/hop4-fixed.ixa --fixed-hop hop3.vk
MultiStark/.lake/build/bin/tiling_export2 --goldilocks $W/hop4-t2/outer-optb.input.json \
  $W/hop4-t2/layout.json $W/hop4-t2/fixed.bin $W/hop4-t2/tables.bin
```

The fixed-trace roots are computed from these outputs. The bundle script has no mode that reads
these files in place of sizing.
