#!/usr/bin/env bash
# Freeze one fixture's closure of `entry` for `ixcc compile`, as bench-peers'
# `freeze` does (`runner/Peers.lean`, `freezeOne` on jcb/ixcc-bench-peers):
# the anonymous closure, its named twin, and an address-resolved
# `ixcc/k1-equations/1` sidecar. Run inside ix's development shell (it needs
# `lean`), from any directory.
#
#   freeze.sh IX FIXTURE_LEAN OUT_DIR [ENTRY]
#
# writes OUT_DIR/{closure.ixe, equations.json, named.ixe, anon.eq.json,
# named.eq.json, anon.log, named.log, freeze.json}.
set -euo pipefail
ix=$(realpath "$1"); src=$(realpath "$2"); out=$3; entry=${4:-entry}
mkdir -p "$out"; out=$(realpath "$out")
cd "$(dirname "$src")"
common=(compile --no-build --consts "$entry")
t0=$(date +%s%N)
"$ix" "${common[@]}" --anon --out "$out/closure.ixe" --equations-out "$out/anon.eq.json" "$src" \
  > "$out/anon.log" 2>&1
t1=$(date +%s%N)
"$ix" "${common[@]}" --out "$out/named.ixe" --equations-out "$out/named.eq.json" "$src" \
  > "$out/named.log" 2>&1
t2=$(date +%s%N)
if ! cmp -s <(jq -S . "$out/anon.eq.json") <(jq -S . "$out/named.eq.json"); then
  echo "freeze: the anonymous and named equation lists differ" >&2; exit 1
fi
[ "$(jq -r .format "$out/named.eq.json")" = "ix/compile-equations/2" ] ||
  { echo "freeze: unexpected ix equations format" >&2; exit 1; }
# every name the sidecar needs, resolved against the named closure
names=$( { echo "$entry"
  jq -r '.equations[] | .definition, .equation' "$out/named.eq.json"
  jq -r '(.theorems // [])[] | .subject, .theorem' "$out/named.eq.json"; } | sort -u)
# (`ix addr-of` takes about 3 s and 0.7 GB per call, so FREEZE_JOBS of them run at once)
resolve() {
  local a
  a=$("$ix" addr-of --ixe "$out/named.ixe" "$1" | sed '/^[[:space:]]*$/d' | tail -n 1 | tr -d '[:space:]')
  printf '%s\t%s\n' "$1" "$a"
}
export -f resolve; export ix out
sed '/^$/d' <<<"$names" | xargs -d '\n' -P "${FREEZE_JOBS:-8}" -n 1 bash -c 'resolve "$1"' _ > "$out/addrs.tsv"
bad=$(awk -F'\t' '$2 !~ /^[0-9a-f]{64}$/' "$out/addrs.tsv")
[ -z "$bad" ] || { echo "freeze: ix addr-of failed for: $bad" >&2; exit 1; }
[ "$(wc -l < "$out/addrs.tsv")" -eq "$(sed '/^$/d' <<<"$names" | wc -l)" ] ||
  { echo "freeze: ix addr-of resolved too few names" >&2; exit 1; }
addrs=$(jq -R -n -c '[inputs | split("\t") | {(.[0]): .[1]}] | add' < "$out/addrs.tsv")
jq --argjson A "$addrs" --arg src "$src" --arg entry "$entry" '
  { format: "ixcc/k1-equations/1", source: $src,
    roots: [ { name: $entry, address: $A[$entry] } ],
    equations: [ .equations[] | { definition, definition_address: $A[.definition],
                                  equation, equation_address: $A[.equation] } ] }
  + (if ((.theorems // []) | length) > 0 then
       { theorems: [ .theorems[] | { kind, subject, subject_address: $A[.subject],
                                     theorem, theorem_address: $A[.theorem] } ] }
     else {} end)
  + { failures: (.failures // []) }' "$out/named.eq.json" > "$out/equations.json"
jq -n --arg src "$src" --arg ix "$ix" --arg ixsha "$(sha256sum "$ix" | cut -d' ' -f1)" \
  --arg srcsha "$(sha256sum "$src" | cut -d' ' -f1)" \
  --arg csha "$(sha256sum "$out/closure.ixe" | cut -d' ' -f1)" \
  --argjson bytes "$(stat -c %s "$out/closure.ixe")" \
  --argjson anon_ms $(( (t1 - t0) / 1000000 )) --argjson named_ms $(( (t2 - t1) / 1000000 )) \
  --argjson eqs "$(jq '.equations | length' "$out/named.eq.json")" \
  --argjson thms "$(jq '(.theorems // []) | length' "$out/named.eq.json")" \
  --argjson fails "$(jq '(.failures // []) | length' "$out/named.eq.json")" \
  '{source: $src, source_sha256: $srcsha, ix: $ix, ix_sha256: $ixsha, closure_sha256: $csha,
    closure_bytes: $bytes, anon_ms: $anon_ms, named_ms: $named_ms, equations: $eqs,
    word_theorems: $thms, failures: $fails}' > "$out/freeze.json"
echo "froze $(basename "$src"): $(cat "$out/freeze.json" | jq -c '{closure_bytes, equations, word_theorems, failures, anon_ms}')"
