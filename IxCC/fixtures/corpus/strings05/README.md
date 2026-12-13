# strings05

Roots over Lean's `String` ([`src/Strings.lean`](src/Strings.lean)) for the string slice of
IxCC 0.5: literals, `++`, `length`, `utf8ByteSize`, `==`, `push`, and `Nat.repr`.

`strings05.ixe` is the **named** closure (names kept, so `ixcc` resolves the
`ix/compile-equations/2` sidecar `strings05.equations.json` against it), written by this
repository's ix from `src/` with:

```sh
ix compile --no-build \
  --consts Strings.lit,Strings.app,Strings.len,Strings.size,Strings.eq,Strings.push,Strings.repr,Strings.stringLength \
  --equations --out strings05.ixe --equations-out strings05.equations.json src/Strings.lean
```

with `LEAN_PATH` the toolchain's `lib/lean` (the source imports only `Init`). The family has no
`corpus.json` yet: `String`-valued roots have no manifest result type.
