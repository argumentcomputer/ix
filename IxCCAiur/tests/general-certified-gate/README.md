# General certified-build gate test

`general-certified-gate.sh` runs `ixcc-aiur --certified-build --no-params-entry` on the closures
here: `natCase` must be accepted (`mandatoryOk=true`, `[CERTIFIED]` pin), and `wordCase64`,
`wordCase32`, `wordId64`, `wordCase64b` must be refused with no package written (see
`Programs.lean`). The `.ixe` closures and `.equations.json` sidecars are generated; regenerate
them from the repository root with

```sh
for f in natCase wordCase64 wordCase32 wordId64 wordCase64b; do
  lake env .lake/build/bin/ix compile --no-build IxCCAiur/tests/general-certified-gate/Programs.lean \
    --consts "$f" --out "IxCCAiur/tests/general-certified-gate/$f.ixe" \
    --equations-out "IxCCAiur/tests/general-certified-gate/$f.equations.json"
done
```
