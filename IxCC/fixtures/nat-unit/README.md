# The `Nat` library unit's image

`image.bin` is the canonical bytes (`IxCC.Link.UnitImage.bytes`, format `ixcc/nat-unit/1`) of the
library unit's `Fir` image: the `Fir` program `IxCC.Link.produceImage` makes from the library's
closure (the twenty entries `IxCC.BigNat.NatEntry.entryConstNames` as roots) through the front half
of `ixcc compile --rc on`, with the table of its sixteen primitive entries. `image.bin.blake3` is its
BLAKE3 digest; `image.bin.sources` is the BLAKE3 digest of each library source the closure was frozen
from (`IxCC.Link.librarySources`: `NatEntry` and its import closure, and `lean-toolchain`).

`tests-nat-unit` (the `suites` check) reads it: it checks the digest, checks that no library source
changed since the image was made (a change fails the check until the image is regenerated), decodes
the image strictly, and runs `tests-bignat-nativediff`'s cases on it at `Fir` as the test of the two
hypotheses `NatLib.Spec` (required) and `NatLib.TotalBig` (reported; `--require-total` remains
blocked until the three remaining certified-route regressions below are resolved).

The current image (digest `239437b1…4820`, 219 functions, 163 constructors, 16 entries, 104,599
canonical bytes) binds `IxCC.NatRep.toLimbs`/`ofLimbs` to real `ArrOp.toLimbs`/`ofLimbs` primitives
(0 `IxCC.NatRep` reference bodies left; `Array` ops lowered to `Lam.Prim.arr` via `Config.arrays`
and `produceFirUnified`). It was produced from the closure frozen with `--array-equations` on lane
N4 (`jcb/bignat-src` @ `70281e0a2`, incorporating EP1 L3 `144a54701` and L4 Phase 1 `809a83b15`,
ix `4.34.1|0.0.1`, 10,958,316 bytes; reproducible byte-for-byte across two runs).

On this image, `Spec` passes all 72,686 tested cases of the 100,000-case differential (0 refuted, 0
timeouts), and `TotalBig` improves from 3,297 to 13,871 answering cases (0 wrong), but 58,815 cases
still regress under `Instr.run (slowHook L)` due to three remaining non-`toLimbs` causes on the
certified route (details in `notes/nat-link.md`):
1. Dead `call (wrapper (prim pow)) 2 64` in `UInt64.decEq`/`BitVec.toNat`/`normalize`/`cmpLoop`
   (un-erased `{n : Nat} = 2^64` defunctionalized at P8 after the last inline/fold/DCE pass).
2. Unbound `UInt64` comparisons (`decEq`/`decLt`/`decLe`) compiling to `natBeq`/`natBlt`/`natBle`
   on limbs `≥ 2^63` (re-entering `NatEntry.{beq,ble,blt}` via `slowHook`).
3. Unbound `IxCC.BigNat.LimbOps` (`addCarry64`, `subBorrow64`, `mulWide64`, `divWide64`, `clz64`)
   on the certified route (`checkLimb`/`Lam.Erase.Limb` are only wired into the frozen side path).

## Regenerating

1. Freeze the closure with ix (`bignat-unit-probe freeze IX DIR --arrays`, which runs
   `ix compile --no-build --consts <the 20 entries> --equations --word-equations --array-equations …
   IxCC/BigNat/NatEntry.lean`) into `DIR/natlib.ixe` and `DIR/natlib.equations.json`.
2. From the IxCC package directory (once the `--arrays` front half is integrated): `lake build
   nat-unit && .lake/build/bin/nat-unit write DIR fixtures/nat-unit/image.bin` (writes the three
   files; the image is produced twice and must decode back to the same bytes).
3. Run `tests-nat-unit fixtures/nat-unit/image.bin --digest-file fixtures/nat-unit/image.bin.blake3
   --sources fixtures/nat-unit/image.bin.sources --root .` (adding `--require-total` once the three
   regressions above are fixed) and update the trust ledger's pins.
