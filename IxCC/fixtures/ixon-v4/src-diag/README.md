# Source admission diagnostics

The five ordinary roots in `diag.ixe` come from `Diag.lean`. The file
`sorry.ixe` is a **synthetic negative for consumer tests only**. The strict
producer refuses `SrcDiag.rootSorry` and writes no output in either named
or anonymous mode.

| Root | Consumer observation |
| --- | --- |
| `SrcDiag.rootPartial` | Refused with `opaque` |
| `SrcDiag.rootMixHash` | Admitted |
| `SrcDiag.rootFloat` | Admitted |
| `SrcDiag.rootClassical` | Refused with `relevant-axiom` |
| `SrcDiag.rootOpaqueId` | Admitted and returns 42 on 41 |
| `SrcDiag.rootSorry` | The entire synthetic input is declined at `kernel` for a use of `sorryAx` |

## Reproduce in a temporary directory

From the checkout root, build the producer and test utility with the pinned
Lean toolchain. The test utility first requires both strict producer refusals
with the exact source diagnostic and no output file. It then exports the five
ordinary roots and the separate clean addition control in `Near.lean`.

The test writer checks the clean named and anonymous forms, verifies their
role binding and checks the positive source on four inputs. It adds exactly
one serialized record that uses the inert role. All original records and the
role binding must survive byte-for-byte. The test requires the same kernel
policy decline from both the new record and the unchanged positive record.
The resulting `sorry.test-only.json` identifies the original source refusal,
the clean base and the synthetic bytes.

```bash
set -euo pipefail
root=$(pwd -P)
lake build ix
lake -d IxCC build pin-src-tables
dir=IxCC/fixtures/ixon-v4/src-diag
work=$(mktemp -d)
cp "$dir/Diag.lean" "$dir/Near.lean" "$work/"
"$root/IxCC/.lake/build/bin/pin-src-tables" \
  --ix "$root/.lake/build/bin/ix" --diagnostics "$work" --work "$work/exports"
cmp "$work/diag.ixe" "$dir/diag.ixe"
cmp "$work/sorry.ixe" "$dir/sorry.ixe"
cmp "$work/sorry.test-only.json" "$dir/sorry.test-only.json"
```

The source and kernel-front tests consume the checked-in bytes separately.
A decode error, a missing root, acceptance of any root in the negative file
or a different kernel refusal fails the regression.
