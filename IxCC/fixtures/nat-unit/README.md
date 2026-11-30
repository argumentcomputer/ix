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
hypotheses `NatLib.Spec` (required) and `NatLib.TotalBig` (reported; required once the representation
primitives `toLimbs`/`ofLimbs` are bound: with their reference bodies every slow path re-enters
the unit without end).

Today's image (digest `efe387e1…1b76`, 259 functions, 112,360 bytes) compiles `toLimbs`/`ofLimbs`
from their reference bodies and runs `Array UInt64` as `List`; it is not the image the compiler will
pin (decision D10). It was made from the closure frozen by lane N0's probe on `fbecd6b15`
(`ix compile --no-build --consts <the 20 entries> --equations … IxCC/BigNat/NatEntry.lean`,
ix `4.34.1|0.0.1`, 10,733,638 bytes).

## Regenerating

1. Freeze the closure with ix (lane N0's `bignat-unit-probe freeze IX DIR`, or the `ix compile` line
   above) into `DIR/natlib.ixe` and `DIR/natlib.equations.json`.
2. From the IxCC package directory: `lake build nat-unit && .lake/build/bin/nat-unit write DIR
   fixtures/nat-unit/image.bin` (writes the three files; the image is produced twice and must decode
   back to the same bytes).
3. Run `tests-nat-unit fixtures/nat-unit/image.bin --digest-file fixtures/nat-unit/image.bin.blake3
   --sources fixtures/nat-unit/image.bin.sources --root .` and update the trust ledger's pins.
