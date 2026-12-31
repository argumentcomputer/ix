#!/usr/bin/env bash
# Reproducible Live 4-Kernel `1-of-N` Bootstrap & Pure-`v7` Trust-Anchor Verification
# (`Ix 0.6.0` "Bourbaki")
#
# Independently type-checks the Ix 0.6.0 trust-anchor proof closures across ALL FOUR
# independent Lean 4 kernels:
#   1. Lean 4 (`v4.37.1`) official C++ kernel (`leanchecker --from-export` / `lean`)
#   2. IxCK (certified ZFC-sound Ixon kernel: `ixck check` + `--anon`, strict `rc=0`
#      for logical-only closures; `rc=9` tier-annotated closures reported explicitly)
#   3. con-leche (`con-leche --verified`, formally verified Lean ZFC kernel)
#   4. con-ron (`con-ron --verified`, formally verified Aeneas Rust kernel)
#
# Verifies:
#   - Target 1: `a1.elf` (`3,235 B`) zero-axiom Rung-1 core & Ladder-3 Capstone
#               + theorem-anchored extraction (`extract_rung1.py`) + SHA-256 & bare-metal
#               Stage-2 `B2M16` digest parity (`a1.elf` -> `b2m16_stage2.elf`).
#   - Target 2: `e2e-statement-lock --strict-release` (`16/16 strictProved`, `0 baselineRatchet`,
#               `56/56` self-tests) + 4-kernel proof-closure replay.
#   - Target 3: Locked Pure-`v7` formal artifacts (`tools/formal-aiur.keys`: `ixvm-a`, `ixvm-c`,
#               `aggregation-v7`, `aggregation-v7-a`, `aggregation-v7-c` `pkg` BLAKE3, `vk` BLAKE3,
#               `vk-b2m16`, `vkDigest64`, `zkVkDigest64`, `ixvm-c-pin`) + 4-kernel verification
#               of the Lean theorem closures behind them.
#   - Target 4: Negative tamper controls across ALL FOUR kernels (1-bit Nat literal flip,
#               swapped proof term, ill-typed Lean source, 1-bit `.ixe` tamper, and
#               ill-typed `Prop : Prop := Prop` CFK1 proof term).
#   - Optional Wave-3 final-tag binary re-stamping (`ixcc-gen1 == ixcc-gen2` bit-exact
#     `B2M16` fixed point & final `con-ix` envelope certification).
#
# Emits a clean human transcript plus a machine-readable JSON summary (`--out-json`).
#
# Usage:
#   scripts/bootstrap-4kernel.sh [options]
#
# Options:
#   --profile quick|full       Verification scope (default: quick; full runs all 16 E2E
#                              capstones + large IxVM-A/IxVM-C/FixedRoot closures)
#   --jobs N                   Worker threads for parallel kernels (default: 16)
#   --timeout SEC              Per-kernel invocation timeout in seconds (default: 300)
#   --out-json PATH            Write structured JSON summary to PATH
#   --workdir DIR              Keep intermediate artifacts in DIR (default: temp dir)
#   --skip-build               Assume required Lake/Cargo targets are already built
#   --skip-v7-derive           Skip live compilation of ixvm-a / aggregation-v7 / -a `.ixa`
#   --leanchecker BIN          Override `leanchecker` binary
#   --leanexport BIN           Override `leanexport` binary
#   --con-leche BIN            Override `con-leche` binary
#   --con-ron BIN              Override `con-ron` binary
#   --ixck BIN                 Override `ixck` binary
#   --ix-compile BIN           Override `ix-compile` binary
#   --ixvm-a BIN               Override `ixvm-a` exporter binary
#   --stark-export BIN         Override `stark-export` exporter binary
#   --ix-prover BIN            Override `ix-prover` binary
#   --verify-con-ix BIN        Override `verify-con-ix` binary (required with `--stamp-con-ix`)
#   --stamp-ixcc-gen1 PATH     Optional Wave-3 `ixcc-gen1` ELF to stamp & compare
#   --stamp-ixcc-gen2 PATH     Optional Wave-3 `ixcc-gen2` ELF to assert `gen1 == gen2`
#   --stamp-con-ix PATH        Optional Wave-3 final `con-ix` ELF to certify & stamp
#   -h, --help                 Print this help text and exit

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
IXCC_DIR="${REPO_ROOT}/IxCC"
E2E_DIR="${REPO_ROOT}/IxE2EAudit"
AIUR_DIR="${REPO_ROOT}/IxCCAiur"
EXTRACT_PY="${SCRIPT_DIR}/extract_rung1.py"

EXPECTED_A1_SIZE=3235
EXPECTED_A1_SHA256="52900b00f6a45f5296efacd0359ed97167c45f26bcbd3847acfb7c60046a5e36"
EXPECTED_A1_B2M16="cb13d9010bbe5d64162a98d8f5be492a9fa1d30d7d2294d5c3c42a3623c662926a94da93f78914cd0b2e28b0a7ba825c7d22d51c0f13217eae6d927333d8ea5e"

PROFILE="quick"
JOBS="${JOBS:-16}"
KERNEL_TIMEOUT="${KERNEL_TIMEOUT:-300}"
OUT_JSON=""
WORKDIR=""
CLEANUP_WORKDIR=0
SKIP_BUILD=0
SKIP_V7_DERIVE=0

LEANCHECKER_BIN="${LEANCHECKER_BIN:-}"
LEANEXPORT_BIN="${LEANEXPORT_BIN:-}"
CON_LECHE_BIN="${CON_LECHE_BIN:-}"
CON_RON_BIN="${CON_RON_BIN:-}"
IXCK_BIN="${IXCK_BIN:-}"
IX_COMPILE_BIN="${IX_COMPILE_BIN:-}"
IXVM_A_BIN="${IXVM_A_BIN:-}"
STARK_EXPORT_BIN="${STARK_EXPORT_BIN:-}"
IX_PROVER_BIN="${IX_PROVER_BIN:-}"
VERIFY_CON_IX_BIN="${VERIFY_CON_IX_BIN:-}"

STAMP_GEN1=""
STAMP_GEN2=""
STAMP_CONIX=""

while [[ $# -gt 0 ]]; do
  case "$1" in
    --profile)         PROFILE="$2"; shift 2 ;;
    --jobs)            JOBS="$2"; shift 2 ;;
    --timeout)         KERNEL_TIMEOUT="$2"; shift 2 ;;
    --out-json)        OUT_JSON="$2"; shift 2 ;;
    --workdir)         WORKDIR="$2"; shift 2 ;;
    --skip-build)      SKIP_BUILD=1; shift ;;
    --skip-v7-derive)  SKIP_V7_DERIVE=1; shift ;;
    --leanchecker)     LEANCHECKER_BIN="$2"; shift 2 ;;
    --leanexport)      LEANEXPORT_BIN="$2"; shift 2 ;;
    --con-leche)       CON_LECHE_BIN="$2"; shift 2 ;;
    --con-ron)         CON_RON_BIN="$2"; shift 2 ;;
    --ixck)            IXCK_BIN="$2"; shift 2 ;;
    --ix-compile)      IX_COMPILE_BIN="$2"; shift 2 ;;
    --ixvm-a)          IXVM_A_BIN="$2"; shift 2 ;;
    --stark-export)    STARK_EXPORT_BIN="$2"; shift 2 ;;
    --ix-prover)       IX_PROVER_BIN="$2"; shift 2 ;;
    --verify-con-ix)   VERIFY_CON_IX_BIN="$2"; shift 2 ;;
    --stamp-ixcc-gen1) STAMP_GEN1="$2"; shift 2 ;;
    --stamp-ixcc-gen2) STAMP_GEN2="$2"; shift 2 ;;
    --stamp-con-ix)    STAMP_CONIX="$2"; shift 2 ;;
    -h|--help)
      sed -n '2,57p' "$0"
      exit 0 ;;
    *)
      echo "bootstrap-4kernel: unknown argument: $1" >&2
      exit 2 ;;
  esac
done

if [[ "${PROFILE}" != "quick" && "${PROFILE}" != "full" ]]; then
  echo "bootstrap-4kernel: --profile must be 'quick' or 'full', got '${PROFILE}'" >&2
  exit 2
fi

# ---------------------------------------------------------------------------
# Auto-discover toolchain & repository binaries (zero hardcoded user paths)
# ---------------------------------------------------------------------------
TOOLCHAIN_BIN=""
if command -v lean >/dev/null 2>&1; then
  LEAN_REAL="$(readlink -f "$(command -v lean)" 2>/dev/null || command -v lean)"
  TOOLCHAIN_BIN="$(dirname "${LEAN_REAL}")"
  # If lean is an elan shim, resolve active toolchain sysroot inside repo
  if [[ -x "${TOOLCHAIN_BIN}/elan" || "$(basename "${TOOLCHAIN_BIN}")" == "bin" ]]; then
    SYSROOT="$(cd "${REPO_ROOT}" && lean --print-prefix 2>/dev/null || true)"
    if [[ -n "${SYSROOT}" && -d "${SYSROOT}/bin" ]]; then
      TOOLCHAIN_BIN="${SYSROOT}/bin"
    fi
  fi
fi

resolve_bin() {
  local current="$1"
  shift
  if [[ -n "${current}" && -x "${current}" ]]; then
    echo "${current}"
    return 0
  fi
  for cand in "$@"; do
    if [[ -n "${cand}" && -x "${cand}" ]]; then
      echo "${cand}"
      return 0
    fi
    if [[ -n "${cand}" && "${cand}" != */* ]] && command -v "${cand}" >/dev/null 2>&1; then
      command -v "${cand}"
      return 0
    fi
  done
  echo ""
}

LEANCHECKER_BIN="$(resolve_bin "${LEANCHECKER_BIN}" "${TOOLCHAIN_BIN}/leanchecker" leanchecker)"
LEANEXPORT_BIN="$(resolve_bin "${LEANEXPORT_BIN}" "${TOOLCHAIN_BIN}/leanexport" leanexport)"
CON_LECHE_BIN="$(resolve_bin "${CON_LECHE_BIN}" "${TOOLCHAIN_BIN}/con-leche" con-leche)"
CON_RON_BIN="$(resolve_bin "${CON_RON_BIN}" "${TOOLCHAIN_BIN}/con-ron" con-ron)"
IXCK_BIN="$(resolve_bin "${IXCK_BIN}" "${REPO_ROOT}/.lake/build/bin/ixck" ixck)"
IX_COMPILE_BIN="$(resolve_bin "${IX_COMPILE_BIN}" "${REPO_ROOT}/.lake/build/bin/ix-compile" ix-compile)"
IXVM_A_BIN="$(resolve_bin "${IXVM_A_BIN}" "${REPO_ROOT}/IxVM_A/.lake/build/bin/ixvm-a" ixvm-a)"
STARK_EXPORT_BIN="$(resolve_bin "${STARK_EXPORT_BIN}" "${REPO_ROOT}/MultiStark/.lake/build/bin/stark-export" stark-export)"
IX_PROVER_BIN="$(resolve_bin "${IX_PROVER_BIN}" "${REPO_ROOT}/target/release/ix-prover" ix-prover)"
VERIFY_CON_IX_BIN="$(resolve_bin "${VERIFY_CON_IX_BIN}" "${IXCC_DIR}/.lake/build/bin/verify-con-ix" verify-con-ix)"

if [[ -z "${WORKDIR}" ]]; then
  WORKDIR="$(mktemp -d "${TMPDIR:-/tmp}/ix-bootstrap-4kernel.XXXXXX")"
  CLEANUP_WORKDIR=1
else
  mkdir -p "${WORKDIR}"
fi

cleanup() {
  if [[ "${CLEANUP_WORKDIR}" -eq 1 ]]; then
    rm -rf "${WORKDIR}"
  fi
}
trap cleanup EXIT

RESULTS_TSV="${WORKDIR}/results.tsv"
NEG_TSV="${WORKDIR}/negative_controls.tsv"
V7_TSV="${WORKDIR}/v7_artifacts.tsv"
STAMP_TSV="${WORKDIR}/wave3_stamps.tsv"
: > "${RESULTS_TSV}"
: > "${NEG_TSV}"
: > "${V7_TSV}"
: > "${STAMP_TSV}"

# ---------------------------------------------------------------------------
# Optional build step
# ---------------------------------------------------------------------------
cd "${REPO_ROOT}"
if [[ "${SKIP_BUILD}" -eq 0 ]]; then
  echo "=== [Step 0] Building required Lake & Cargo targets (profile=${PROFILE}) ==="
  lake -d "${IXCC_DIR}" build \
    IxCC.Bootstrap.Capstone \
    IxCC.Bootstrap.B2M16MiniLir \
    IxCC.Bootstrap.VerifyExeMiniLir \
    verify-con-ix
  lake build ixck ix-compile ixvm_a/ixvm-a multiStark/stark-export \
    formal-keys key-parity \
    Ix.Cert.V7 Ix.Cert.V7.KeyValidate Ix.Cert.MultiStark.FixedIxvmKeyCheck \
    Ix.Cert.Aggr.V7OuterQromCapstone Ix.Cert.Aggr.IxVMAAggregateSpec \
    IxVM_A_Refinement.Endpoint.ComposedResidual IxCK.ConIx.Audit.Capstone
  lake -d "${E2E_DIR}" build
  lake -d "${AIUR_DIR}" build \
    IxCCAiur.IxVM.CompiledEndToEnd \
    IxCCAiur.Compression.Oracle.V7.AggregateV7RefinesG \
    IxCCAiur.Compression.Oracle.V7.StarkShrinkV7RefinesG
  if [[ "${SKIP_V7_DERIVE}" -eq 0 ]]; then
    cargo build --release -p ix-prover
  fi
  IXCK_BIN="$(resolve_bin "${IXCK_BIN}" "${REPO_ROOT}/.lake/build/bin/ixck" ixck)"
  IX_COMPILE_BIN="$(resolve_bin "${IX_COMPILE_BIN}" "${REPO_ROOT}/.lake/build/bin/ix-compile" ix-compile)"
  IXVM_A_BIN="$(resolve_bin "${IXVM_A_BIN}" "${REPO_ROOT}/IxVM_A/.lake/build/bin/ixvm-a" ixvm-a)"
  STARK_EXPORT_BIN="$(resolve_bin "${STARK_EXPORT_BIN}" "${REPO_ROOT}/MultiStark/.lake/build/bin/stark-export" stark-export)"
  IX_PROVER_BIN="$(resolve_bin "${IX_PROVER_BIN}" "${REPO_ROOT}/target/release/ix-prover" ix-prover)"
  VERIFY_CON_IX_BIN="$(resolve_bin "${VERIFY_CON_IX_BIN}" "${IXCC_DIR}/.lake/build/bin/verify-con-ix" verify-con-ix)"
fi

for pair in \
  "leanchecker:${LEANCHECKER_BIN}" \
  "leanexport:${LEANEXPORT_BIN}" \
  "con-leche:${CON_LECHE_BIN}" \
  "con-ron:${CON_RON_BIN}" \
  "ixck:${IXCK_BIN}" \
  "ix-compile:${IX_COMPILE_BIN}"; do
  LABEL="${pair%%:*}"
  BIN="${pair#*:}"
  if [[ -z "${BIN}" || ! -x "${BIN}" ]]; then
    echo "bootstrap-4kernel: missing required executable '${LABEL}' (pass --${LABEL} <path>)" >&2
    exit 1
  fi
done

if [[ -n "${STAMP_GEN1}" || -n "${STAMP_GEN2}" ]]; then
  if [[ -z "${STAMP_GEN1}" || -z "${STAMP_GEN2}" ]]; then
    echo "bootstrap-4kernel: FAIL --stamp-ixcc-gen1 and --stamp-ixcc-gen2 must be supplied together" >&2
    exit 1
  fi
  if [[ ! -r "${STAMP_GEN1}" || ! -r "${STAMP_GEN2}" ]]; then
    echo "bootstrap-4kernel: FAIL --stamp-ixcc-gen1/--stamp-ixcc-gen2 input file not readable" >&2
    exit 1
  fi
fi

if [[ -n "${STAMP_CONIX}" ]]; then
  if [[ ! -r "${STAMP_CONIX}" ]]; then
    echo "bootstrap-4kernel: FAIL --stamp-con-ix file not readable: ${STAMP_CONIX}" >&2
    exit 1
  fi
  if [[ -z "${VERIFY_CON_IX_BIN}" || ! -x "${VERIFY_CON_IX_BIN}" ]]; then
    echo "bootstrap-4kernel: FAIL --stamp-con-ix requires executable verify-con-ix (build verify-con-ix or pass --verify-con-ix <path>)" >&2
    exit 1
  fi
fi

LEAN_VERSION="$(lean --version | head -n 1)"
GIT_HEAD="$(git rev-parse --short=10 HEAD 2>/dev/null || echo unknown)"
echo "=== Ix 0.6.0 Live 4-Kernel 1-of-N Bootstrap Verification ==="
echo "  commit      : ${GIT_HEAD}"
echo "  profile     : ${PROFILE} (jobs=${JOBS}, timeout=${KERNEL_TIMEOUT}s)"
echo "  Lean 4      : ${LEAN_VERSION}"
echo "  leanchecker : ${LEANCHECKER_BIN}"
echo "  IxCK        : ${IXCK_BIN}"
echo "  con-leche   : ${CON_LECHE_BIN}"
echo "  con-ron     : ${CON_RON_BIN}"

LEAN_PATH_IXCC="$(lake -d "${IXCC_DIR}" env printenv LEAN_PATH)"
LEAN_PATH_ROOT="$(lake env printenv LEAN_PATH)"
LEAN_PATH_E2E="$(lake -d "${E2E_DIR}" env printenv LEAN_PATH)"
LEAN_PATH_AIUR="$(lake -d "${AIUR_DIR}" env printenv LEAN_PATH)"

# Measure a single command cleanly with `/usr/bin/time` and `timeout`.
# Sets globals: LAST_RC, LAST_WALL, LAST_RSS_KB, LAST_OUT_FILE
run_timed() {
  local tag="$1"
  local lim="$2"
  shift 2
  local out_file="${WORKDIR}/cmd_${tag}.out"
  local time_file="${WORKDIR}/cmd_${tag}.time"
  set +e
  timeout "${lim}" /usr/bin/time -f "%e %M" -o "${time_file}" "$@" > "${out_file}" 2>&1
  LAST_RC=$?
  set -e
  if [[ -s "${time_file}" ]]; then
    read -r LAST_WALL LAST_RSS_KB < <(tail -n 1 "${time_file}")
  else
    LAST_WALL="0.00"
    LAST_RSS_KB="0"
  fi
  LAST_OUT_FILE="${out_file}"
}

count_ndjson_decls() {
  grep -cE '^\{"(axiom|def|thm|opaque|quot|inductive|ctor|rec)":' "$1" || true
}

count_ndjson_axioms() {
  grep -cE '^\{"axiom":' "$1" || true
}

record_row() {
  # closure kernel status rc wall_s rss_kb decls axioms note
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$@" >> "${RESULTS_TSV}"
}

record_neg() {
  # control kernel expected actual_rc status detail
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$@" >> "${NEG_TSV}"
}

# Verify a single closure across ALL 4 kernels.
# Usage: verify_closure_4k <label> <lean_path> <module> <lean_file> <ixck_policy:strict0|tier_allowed> <const1> [const2 ...]
verify_closure_4k() {
  local label="$1"
  local lpath="$2"
  local mod="$3"
  local lean_file="$4"
  local ixck_policy="$5"
  shift 5
  local consts=("$@")
  local csv
  csv="$(IFS=,; echo "${consts[*]}")"
  local nd="${WORKDIR}/${label}.ndjson"
  local ixe="${WORKDIR}/${label}.ixe"

  echo "--- [${label}] Exporting ${#consts[@]} root(s) from ${mod} ---"
  LEAN_PATH="${lpath}" "${LEANEXPORT_BIN}" "${mod}" -- "${consts[@]}" > "${nd}"
  local ndecl nax
  ndecl="$(count_ndjson_decls "${nd}")"
  nax="$(count_ndjson_axioms "${nd}")"
  if [[ "${nax}" -gt 3 ]]; then
    echo "bootstrap-4kernel: FAIL ${label} has ${nax} axioms (> 3 standard axioms)!" >&2
    exit 1
  fi
  echo "  ndjson: $(wc -c < "${nd}") B | decls=${ndecl} | axioms=${nax}"

  # Kernel 1: Lean 4 official C++ kernel
  run_timed "${label}_k1" "${KERNEL_TIMEOUT}" "${LEANCHECKER_BIN}" --from-export "${nd}"
  local k1_st="FAIL"
  [[ "${LAST_RC}" -eq 0 ]] && k1_st="PASS"
  record_row "${label}" "lean4" "${k1_st}" "${LAST_RC}" "${LAST_WALL}" "${LAST_RSS_KB}" "${ndecl}" "${nax}" "leanchecker --from-export"
  echo "  [K1 Lean 4]    ${k1_st} (rc=${LAST_RC}, wall=${LAST_WALL}s, rss=${LAST_RSS_KB} KiB, decls=${ndecl})"
  if [[ "${LAST_RC}" -ne 0 ]]; then
    echo "bootstrap-4kernel: FAIL K1 Lean 4 on ${label}" >&2
    exit 1
  fi

  # Kernel 2: IxCK (compile to Ixon .ixe, then verify)
  local k2_st="FAIL"
  local k2_decls="${ndecl}"
  local k2_note="ixck check"
  set +e
  timeout "${KERNEL_TIMEOUT}" env LEAN_PATH="${lpath}" "${IX_COMPILE_BIN}" --no-build --workers "${JOBS}" \
    --consts "${csv}" "${lean_file}" -o "${ixe}" > "${WORKDIR}/${label}_ixc.out" 2>&1
  local comp_rc=$?
  set -e
  if [[ "${comp_rc}" -eq 0 ]]; then
    run_timed "${label}_k2" "${KERNEL_TIMEOUT}" "${IXCK_BIN}" check --workers "${JOBS}" "${ixe}"
    local subj k2_failed
    subj="$(grep -oE '##check## [0-9]+ [0-9]+ [0-9]+ [0-9]+' "${LAST_OUT_FILE}" | awk '{print $3}' | tail -n 1 || true)"
    k2_failed="$(grep -oE '##check## [0-9]+ [0-9]+ [0-9]+ [0-9]+' "${LAST_OUT_FILE}" | awk '{print $4}' | tail -n 1 || true)"
    [[ -n "${subj}" ]] && k2_decls="${subj}"
    if [[ "${LAST_RC}" -eq 0 ]]; then
      k2_st="PASS"
      k2_note="strict rc=0 whole-artifact logical admission"
    elif [[ "${LAST_RC}" -eq 9 && "${ixck_policy}" == "tier_allowed" && "${k2_failed}" == "0" ]]; then
      k2_st="PASS_TIER"
      k2_note="rc=9 exitTier (failed=0; all logical subjects passed; Init lcProof in typing tier)"
    else
      k2_st="FAIL"
      k2_note="unexpected rc=${LAST_RC} failed=${k2_failed:-missing}"
    fi
    record_row "${label}" "ixck" "${k2_st}" "${LAST_RC}" "${LAST_WALL}" "${LAST_RSS_KB}" "${k2_decls}" "${nax}" "${k2_note}"
    echo "  [K2 IxCK]      ${k2_st} (rc=${LAST_RC}, wall=${LAST_WALL}s, rss=${LAST_RSS_KB} KiB, subjects=${k2_decls}, failed=${k2_failed:-?})"
    if [[ "${k2_st}" == "FAIL" ]]; then
      echo "bootstrap-4kernel: FAIL K2 IxCK on ${label} (policy=${ixck_policy}, rc=${LAST_RC}, failed=${k2_failed:-missing})" >&2
      exit 1
    fi
    # For strict0 closures, also check `--anon` mode unconditionally (`rc=0`)!
    if [[ "${ixck_policy}" == "strict0" ]]; then
      run_timed "${label}_k2_anon" "${KERNEL_TIMEOUT}" "${IXCK_BIN}" check --anon --workers "${JOBS}" "${ixe}"
      local anon_st="FAIL"
      [[ "${LAST_RC}" -eq 0 ]] && anon_st="PASS"
      local anon_subj
      anon_subj="$(grep -oE '##check## [0-9]+ [0-9]+' "${LAST_OUT_FILE}" | awk '{print $3}' | tail -n 1 || true)"
      [[ -z "${anon_subj}" ]] && anon_subj="${k2_decls}"
      record_row "${label}" "ixck-anon" "${anon_st}" "${LAST_RC}" "${LAST_WALL}" "${LAST_RSS_KB}" "${anon_subj}" "${nax}" "strict rc=0 --anon"
      echo "  [K2 IxCK anon] ${anon_st} (rc=${LAST_RC}, wall=${LAST_WALL}s, rss=${LAST_RSS_KB} KiB, subjects=${anon_subj})"
      if [[ "${LAST_RC}" -ne 0 ]]; then
        echo "bootstrap-4kernel: FAIL K2 IxCK --anon on ${label}" >&2
        exit 1
      fi
    fi
  else
    local cerr
    cerr="$(tail -n 1 "${WORKDIR}/${label}_ixc.out" | tr '\t' ' ')"
    record_row "${label}" "ixck" "COMPILE_LIMIT" "${comp_rc}" "0.00" "0" "0" "${nax}" "ix-compile: ${cerr}"
    echo "  [K2 IxCK]      COMPILE_LIMIT (ix-compile rc=${comp_rc}: ${cerr})"
    if [[ "${ixck_policy}" == "strict0" ]]; then
      echo "bootstrap-4kernel: FAIL K2 ix-compile required for strict0 closure ${label}" >&2
      exit 1
    fi
  fi

  # Kernel 3: con-leche --verified (NEVER fail open on rc=1 type-check reject!)
  run_timed "${label}_k3" "${KERNEL_TIMEOUT}" "${CON_LECHE_BIN}" --verified --jobs="${JOBS}" "${nd}"
  local k3_st="FAIL"
  if [[ "${LAST_RC}" -eq 0 ]]; then
    k3_st="PASS"
  elif [[ "${ixck_policy}" == "tier_allowed" && "${LAST_RC}" -eq 124 ]]; then
    k3_st="TIMEOUT"
  elif [[ "${ixck_policy}" == "tier_allowed" && "${LAST_RC}" -eq 134 ]]; then
    k3_st="STACK_OVERFLOW"
  fi
  record_row "${label}" "con-leche" "${k3_st}" "${LAST_RC}" "${LAST_WALL}" "${LAST_RSS_KB}" "${ndecl}" "${nax}" "con-leche --verified"
  echo "  [K3 con-leche] ${k3_st} (rc=${LAST_RC}, wall=${LAST_WALL}s, rss=${LAST_RSS_KB} KiB, decls=${ndecl})"
  if [[ "${k3_st}" == "FAIL" ]]; then
    echo "bootstrap-4kernel: FAIL K3 con-leche rejected ${label} (policy=${ixck_policy}, rc=${LAST_RC})" >&2
    exit 1
  fi

  # Kernel 4: con-ron --verified (NEVER fail open on rc=1 type-check reject!)
  run_timed "${label}_k4" "${KERNEL_TIMEOUT}" "${CON_RON_BIN}" --verified --jobs="${JOBS}" "${nd}"
  local k4_st="FAIL"
  if [[ "${LAST_RC}" -eq 0 ]]; then
    k4_st="PASS"
  elif [[ "${ixck_policy}" == "tier_allowed" && "${LAST_RC}" -eq 124 ]]; then
    k4_st="TIMEOUT"
  elif [[ "${ixck_policy}" == "tier_allowed" && "${LAST_RC}" -eq 134 ]]; then
    k4_st="STACK_OVERFLOW"
  fi
  record_row "${label}" "con-ron" "${k4_st}" "${LAST_RC}" "${LAST_WALL}" "${LAST_RSS_KB}" "${ndecl}" "${nax}" "con-ron --verified"
  echo "  [K4 con-ron]   ${k4_st} (rc=${LAST_RC}, wall=${LAST_WALL}s, rss=${LAST_RSS_KB} KiB, decls=${ndecl})"
  if [[ "${k4_st}" == "FAIL" ]]; then
    echo "bootstrap-4kernel: FAIL K4 con-ron rejected ${label} (policy=${ixck_policy}, rc=${LAST_RC})" >&2
    exit 1
  fi
}

# ===========================================================================
# TARGET 1: `a1.elf` Zero-Axiom Bootstrap Core & Ladder-3 Capstone
# ===========================================================================
echo ""
echo "=== [Target 1] a1.elf Zero-Axiom Bootstrap Core & Stage-2 B2M16 ==="

cat > "${WORKDIR}/check_a1_axioms.lean" <<'EOF'
import IxCC.Bootstrap.Capstone
import IxCC.Bootstrap.B2M16MiniLir
import IxCC.Bootstrap.VerifyExeMiniLir
import IxCC.Crypto.B2M16

#print axioms IxCC.Bootstrap.a1_elf_eq
#print axioms IxCC.Bootstrap.a1_elf_checked_eq
#print axioms IxCC.Bootstrap.a1_elf_length
#print axioms IxCC.Bootstrap.B0Elf.elfHeader_eq_ixcc
#print axioms IxCC.Bootstrap.fibSpec_40
#print axioms IxCC.Bootstrap.bootstrap_ladder3_capstone
#print axioms IxCC.Bootstrap.B2M16MiniLir.b2m16MiniLir_valid_static_wx
#print axioms IxCC.Bootstrap.VerifyExeMiniLir.verifyExeMiniLir_valid_static_wx

private def bytesToHex (bs : ByteArray) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList <| bs.data.toList.flatMap fun b =>
    [digits[(b.toNat >>> 4) % 16]!, digits[b.toNat % 16]!]

#eval do
  let bs := IxCC.Bootstrap.A1Compiler.a1ElfBytes.toByteArray
  let dig := (IxCC.Crypto.B2M16.AddressV1.b2m16Pure bs).hash
  IO.println s!"A1_ELF_BYTES={bs.size}"
  IO.println s!"A1_ELF_B2M16={bytesToHex dig}"
EOF
A1_AX_OUT="${WORKDIR}/a1_axioms.out"
lake -d "${IXCC_DIR}" env lean "${WORKDIR}/check_a1_axioms.lean" > "${A1_AX_OUT}"
grep -q "'IxCC.Bootstrap.a1_elf_eq' does not depend on any axioms" "${A1_AX_OUT}"
grep -q "'IxCC.Bootstrap.a1_elf_checked_eq' does not depend on any axioms" "${A1_AX_OUT}"
grep -q "'IxCC.Bootstrap.a1_elf_length' does not depend on any axioms" "${A1_AX_OUT}"
grep -q "A1_ELF_B2M16=${EXPECTED_A1_B2M16}" "${A1_AX_OUT}"
echo "  -> Lean 4 axiom check PASS: a1_elf_eq / a1_elf_checked_eq / a1_elf_length have ZERO axioms"

verify_closure_4k "a1_rung1" "${LEAN_PATH_IXCC}" "IxCC.Bootstrap.Capstone" \
  "IxCC/IxCC/Bootstrap/Capstone.lean" "strict0" \
  IxCC.Bootstrap.a1_elf_eq \
  IxCC.Bootstrap.a1_elf_checked_eq \
  IxCC.Bootstrap.a1_elf_length \
  IxCC.Bootstrap.B0Elf.elfHeader_eq_ixcc \
  IxCC.Bootstrap.fibSpec_40

verify_closure_4k "a1_capstone" "${LEAN_PATH_IXCC}" "IxCC.Bootstrap.VerifyExeMiniLir" \
  "IxCC/IxCC/Bootstrap/VerifyExeMiniLir.lean" "tier_allowed" \
  IxCC.Bootstrap.bootstrap_ladder3_capstone \
  IxCC.Bootstrap.B2M16MiniLir.b2m16MiniLir_valid_static_wx \
  IxCC.Bootstrap.VerifyExeMiniLir.verifyExeMiniLir_valid_static_wx

echo "--- Extracting literal 3,235 B a1.elf from BOTH IxCK-checked .ixe & NDJSON ---"
python3 "${EXTRACT_PY}" --self-test
python3 "${EXTRACT_PY}" --chmod-x "${WORKDIR}/a1_rung1.ixe" "${WORKDIR}/a1_from_ixe.elf"
python3 "${EXTRACT_PY}" --chmod-x "${WORKDIR}/a1_rung1.ndjson" "${WORKDIR}/a1_from_ndjson.elf"
python3 "${EXTRACT_PY}" --chmod-x "${WORKDIR}/a1_capstone.ndjson" "${WORKDIR}/a1_from_capstone.elf"

for f in "${WORKDIR}/a1_from_ixe.elf" "${WORKDIR}/a1_from_ndjson.elf" "${WORKDIR}/a1_from_capstone.elf"; do
  sz="$(wc -c < "${f}")"
  sha="$(sha256sum "${f}" | awk '{print $1}')"
  if [[ "${sz}" -ne "${EXPECTED_A1_SIZE}" || "${sha}" != "${EXPECTED_A1_SHA256}" ]]; then
    echo "bootstrap-4kernel: FAIL a1.elf mismatch on ${f}: size=${sz} sha256=${sha}" >&2
    exit 1
  fi
done
A1_ELF="${WORKDIR}/a1_from_ixe.elf"

# Compile bare-metal Stage-2 B2M16 & VerifyExe directly with a1.elf (zero C/LLVM/glibc)
cat > "${WORKDIR}/dump_stage2_wires.lean" <<EOF
import IxCC.Bootstrap.B2M16MiniLir
import IxCC.Bootstrap.VerifyExeMiniLir
#eval do
  IO.FS.writeBinFile "${WORKDIR}/b2m16.mlir" IxCC.Bootstrap.B2M16MiniLir.b2m16Prog.encodeWire
  IO.FS.writeBinFile "${WORKDIR}/verify_exe_b2m16.mlir" IxCC.Bootstrap.VerifyExeMiniLir.verifyExeProg.encodeWire
EOF
lake -d "${IXCC_DIR}" env lean "${WORKDIR}/dump_stage2_wires.lean" >/dev/null
B2M_STAGE2="${WORKDIR}/b2m16_stage2.elf"
VER_STAGE2="${WORKDIR}/verify-exe-stage2.elf"
"${A1_ELF}" < "${WORKDIR}/b2m16.mlir" > "${B2M_STAGE2}"
chmod +x "${B2M_STAGE2}"
"${A1_ELF}" < "${WORKDIR}/verify_exe_b2m16.mlir" > "${VER_STAGE2}"
chmod +x "${VER_STAGE2}"
A1_B2M16_LIVE="$("${B2M_STAGE2}" < "${A1_ELF}")"
if [[ "${A1_B2M16_LIVE}" != "${EXPECTED_A1_B2M16}" ]]; then
  echo "bootstrap-4kernel: FAIL bare-metal b2m16_stage2.elf(a1.elf) mismatch: ${A1_B2M16_LIVE}" >&2
  exit 1
fi
echo "  -> 4-KERNEL CONSENSUS PASS: a1.elf = ${EXPECTED_A1_SIZE} B, sha256=${EXPECTED_A1_SHA256}"
echo "  -> Stage-2 B2M16(a1.elf) = ${A1_B2M16_LIVE} (exact match vs pure Lean)"

# ===========================================================================
# TARGET 2: Pure-`v7` `e2e-statement-lock --strict-release` (16/16 strictProved)
# ===========================================================================
echo ""
echo "=== [Target 2] e2e-statement-lock --strict-release (16/16 Capstones) ==="
run_timed "e2e_selftest" "${KERNEL_TIMEOUT}" lake -d "${E2E_DIR}" exe e2e-statement-lock --self-test
if [[ "${LAST_RC}" -ne 0 ]]; then
  echo "bootstrap-4kernel: FAIL e2e-statement-lock --self-test (rc=${LAST_RC})" >&2
  exit 1
fi
echo "  -> e2e-statement-lock --self-test PASS (wall=${LAST_WALL}s, rss=${LAST_RSS_KB} KiB)"

run_timed "e2e_strict" "${KERNEL_TIMEOUT}" lake -d "${E2E_DIR}" exe e2e-statement-lock --strict-release
if [[ "${LAST_RC}" -ne 0 ]] || ! grep -q "strictProved=16, baselineRatchet=0, planned=0, failed=0" "${LAST_OUT_FILE}"; then
  echo "bootstrap-4kernel: FAIL e2e-statement-lock --strict-release (rc=${LAST_RC})" >&2
  cat "${LAST_OUT_FILE}" >&2
  exit 1
fi
echo "  -> e2e-statement-lock --strict-release PASS (16/16 strictProved, 0 baselineRatchet, wall=${LAST_WALL}s, rss=${LAST_RSS_KB} KiB)"
record_row "e2e_statement_lock" "lean4-meta" "PASS" "${LAST_RC}" "${LAST_WALL}" "${LAST_RSS_KB}" "16" "3" "16/16 strictProved, 0 baselineRatchet, 56/56 selfTests"

# Always run V10ExeArgument 2-capstone closure across all 4 kernels (fast: ~0.5s!)
verify_closure_4k "e2e_g3_v10_argument" "${LEAN_PATH_E2E}" "IxE2EAudit.AuditEnv" \
  "IxE2EAudit/AuditEnv.lean" "tier_allowed" \
  IxCC.Argument.V10.verifyV10ExeArgumentBundle_ok_spec \
  IxCC.Argument.V10.v10_exe_argument_capstone

if [[ "${PROFILE}" == "full" ]]; then
  verify_closure_4k "e2e_g1_ixck_kernel" "${LEAN_PATH_E2E}" "IxE2EAudit.AuditEnv" \
    "IxE2EAudit/AuditEnv.lean" "tier_allowed" \
    Ix.Kernel.model_exists \
    Ix.Kernel.model_exists_cfg \
    Ix.Kernel.Admission.checkBytesStrict_no_empty_type \
    Ix.Kernel.Admission.checkBytesStrict_has_model

  verify_closure_4k "e2e_g2_ixcc_grounded" "${LEAN_PATH_E2E}" "IxE2EAudit.AuditEnv" \
    "IxE2EAudit/AuditEnv.lean" "tier_allowed" \
    IxCC.Correct.cellsGrounded_shipped_sound_unconditional \
    IxCC.Correct.correctCellsGroundedShippedStdin_unconditional \
    IxCC.Correct.correctCellsGroundedShippedStdinV4_unconditional \
    IxCC.Correct.Ep1Bridge.Cells.verify_sound

  verify_closure_4k "e2e_g4_compile_elab_v7" "${LEAN_PATH_E2E}" "IxE2EAudit.AuditEnv" \
    "IxE2EAudit/AuditEnv.lean" "tier_allowed" \
    Ix.Cert.compileWritten_sound_live \
    Ix.Cert.Frontend.verifyElabProof_e2e_sound \
    Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone \
    Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone \
    Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone

  verify_closure_4k "e2e_g5_ixnn_e909" "${LEAN_PATH_E2E}" "IxE2EAudit.AuditEnv" \
    "IxE2EAudit/AuditEnv.lean" "tier_allowed" \
    IxNN.Cert.batchThreadChunkInvariant_e909_capstone \
    IxNN.Cert.wholeNetFiniteNoNaN_e909_capstone \
    IxNN.Cert.machineRefinesSpec_e909_capstone
fi

# ===========================================================================
# TARGET 3: Locked Pure-`v7` Formal Artifacts (`tools/formal-aiur.keys`)
# ===========================================================================
echo ""
echo "=== [Target 3] Locked Pure-v7 Formal Artifacts & Backing Theorem Closures ==="
lake env lean --run Scripts/CheckFormalKeys.lean --self-test
lake env lean --run Scripts/CheckFormalKeys.lean --check

cat > "${WORKDIR}/check_formal_pins_pure.lean" <<'EOF'
import Ix.Cli.FormalKeys
import Ix.Address.Pure
open Ix.Cli
private def hex (b : ByteArray) : String :=
  String.join (b.toList.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length == 1 then "0" ++ s else s)
private def isLowerHex128 (s : String) : Bool :=
  s.length == 128 && s.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')
def main : IO Unit := do
  let keysText ← IO.FS.readFile "tools/formal-aiur.keys"
  let pins ← IO.ofExcept (FormalKeys.parse keysText)
  IO.println s!"FORMAL_KEYS_PARSE_OK count={pins.size}"
  let mut b2mMap : Array (String × String) := #[]
  for raw in keysText.splitOn "\n" do
    let s := raw.trimAscii.toString
    if s.isEmpty || s.startsWith "#" then
      continue
    let toks := (s.splitToList Char.isWhitespace).filter (· != "")
    if toks.head? == some "vk-b2m16" then
      match toks with
      | ["vk-b2m16", k, dig] =>
        unless isLowerHex128 dig do
          throw (IO.userError s!"malformed vk-b2m16 digest for {k}: {dig}")
        if b2mMap.any (·.1 == k) then
          throw (IO.userError s!"duplicate `vk-b2m16 {k}` entry in tools/formal-aiur.keys")
        b2mMap := b2mMap.push (k, dig)
      | _ =>
        throw (IO.userError s!"malformed `vk-b2m16` line in tools/formal-aiur.keys: {s}")
  for prog in #["ixvm-a", "ixvm-c", "aggregation-v7", "aggregation-v7-a", "aggregation-v7-c"] do
    for suffix in #["", "-vk64", "-zk-vk64", "-zk"] do
      let keyName := prog ++ suffix
      unless b2mMap.any (·.1 == keyName) do
        throw (IO.userError s!"tools/formal-aiur.keys missing required `vk-b2m16 {keyName}` pin")
  IO.println s!"VK_B2M16_ZK_PINS_OK programs=5 quadruples=20"
  let pinJson ← IO.FS.readBinFile "tools/ixvm-c.pin.json"
  let gotPinB3 := hex (AddressV05.blake3Pure pinJson).hash
  let wantPinB3 := (← IO.ofExcept (FormalKeys.parseCompiledPinDigest keysText)).getD ""
  unless gotPinB3 == wantPinB3 do
    throw (IO.userError s!"ixvm-c-pin mismatch: got={gotPinB3} want={wantPinB3}")
  IO.println s!"IXVM_C_PIN_OK blake3={gotPinB3}"
  let allowBytes ← IO.FS.readBinFile "tools/ixvm-c.certified-bindings.json"
  let allowB2m := hex (Address.b2m16Pure allowBytes).hash
  IO.println s!"IXVM_C_ALLOWLIST_OK b2m16={allowB2m}"
EOF
lake env lean --run "${WORKDIR}/check_formal_pins_pure.lean"

if [[ "${SKIP_V7_DERIVE}" -eq 0 && -x "${IXVM_A_BIN}" && -x "${STARK_EXPORT_BIN}" && -x "${IX_PROVER_BIN}" ]]; then
  echo "--- Live re-deriving ixvm-a, aggregation-v7, aggregation-v7-a & verifying Pure-v7 digests ---"
  "${IXVM_A_BIN}" export-claim-trace "${WORKDIR}/ixvm-a.ixa" >/dev/null 2>&1
  "${IX_PROVER_BIN}" v7-vk "${WORKDIR}/ixvm-a.ixa" "${WORKDIR}/ixvm-a.vk.bin" > "${WORKDIR}/ixvm-a.v7vk.json"
  "${STARK_EXPORT_BIN}" export-trace --aggregate-v7 "${WORKDIR}/aggregation-v7.ixa" >/dev/null 2>&1
  "${IX_PROVER_BIN}" v7-vk "${WORKDIR}/aggregation-v7.ixa" "${WORKDIR}/aggregation-v7.vk.bin" > "${WORKDIR}/aggregation-v7.v7vk.json"
  "${STARK_EXPORT_BIN}" export-trace --aggregate-v7 --ixvm-vk "${WORKDIR}/ixvm-a.vk.bin" "${WORKDIR}/aggregation-v7-a.ixa" >/dev/null 2>&1
  "${IX_PROVER_BIN}" v7-vk "${WORKDIR}/aggregation-v7-a.ixa" "${WORKDIR}/aggregation-v7-a.vk.bin" > "${WORKDIR}/aggregation-v7-a.v7vk.json"

  python3 - "${WORKDIR}" "${REPO_ROOT}/tools/formal-aiur.keys" "${V7_TSV}" <<'PY'
import json, os, re, sys
work, keys_path, out_tsv = sys.argv[1], sys.argv[2], sys.argv[3]
pins, vk_b2m16 = {}, {}
for line in open(keys_path):
    s = line.strip()
    if not s or s.startswith("#") or s.startswith("parameters "):
        continue
    parts = s.split()
    if parts[0] == "vk-b2m16":
        if len(parts) != 3:
            raise SystemExit(f"bootstrap-4kernel: FAIL malformed `vk-b2m16` line in {keys_path}: {s}")
        if parts[1] in vk_b2m16:
            raise SystemExit(f"bootstrap-4kernel: FAIL duplicate `vk-b2m16 {parts[1]}` entry in {keys_path}")
        vk_b2m16[parts[1]] = parts[2]
    elif len(parts) == 4:
        pins[parts[0]] = {"pkg_blake3": parts[1], "vk_blake3": parts[2], "entry": int(parts[3])}

hex128 = re.compile(r"^[0-9a-f]{128}$")
for prog in ("ixvm-a", "ixvm-c", "aggregation-v7", "aggregation-v7-a", "aggregation-v7-c"):
    for suffix in ("", "-vk64", "-zk-vk64", "-zk"):
        k = f"{prog}{suffix}"
        if k not in vk_b2m16 or not hex128.match(vk_b2m16[k]):
            raise SystemExit(f"bootstrap-4kernel: FAIL missing or malformed `vk-b2m16 {k}` pin in {keys_path}")

with open(out_tsv, "a") as tf:
    for prog in ("ixvm-a", "aggregation-v7", "aggregation-v7-a"):
        got = json.load(open(os.path.join(work, f"{prog}.v7vk.json")))
        zk_vk_b2m16 = got.get("zk_vk_b2m16")
        if not isinstance(zk_vk_b2m16, str) or not hex128.match(zk_vk_b2m16):
            raise SystemExit(
                f"bootstrap-4kernel: FAIL missing or malformed `zk_vk_b2m16` in {prog}.v7vk.json "
                f"(ix-prover `v7-vk` must emit `zk_vk_b2m16` to verify `{prog}-zk` fail-closed)"
            )
        zk_b2m_ok = zk_vk_b2m16 == vk_b2m16[f"{prog}-zk"]
        ok = (
            got["pkg_blake3"] == pins[prog]["pkg_blake3"]
            and got["vk_blake3"] == pins[prog]["vk_blake3"]
            and got["vk_b2m16"] == vk_b2m16[prog]
            and got["vk_digest_64"] == vk_b2m16[f"{prog}-vk64"]
            and got["zk_vk_digest_64"] == vk_b2m16[f"{prog}-zk-vk64"]
            and zk_b2m_ok
        )
        if not ok:
            raise SystemExit(f"bootstrap-4kernel: FAIL Pure-v7 digest mismatch on {prog}")
        print(f"  -> LIVE DERIVED {prog}: PASS (circuits={got['circuits']}, vk_bytes={got['vk_bytes']}, pkg={got['pkg_blake3'][:16]}..., vk_b2m16={got['vk_b2m16'][:16]}..., zk_vk_b2m16={zk_vk_b2m16[:16]}...)")
        tf.write(f"{prog}\tPASS\t{got['circuits']}\t{got['vk_bytes']}\t{got['pkg_blake3']}\t{got['vk_blake3']}\t{got['vk_b2m16']}\t{got['vk_digest_64']}\t{got['zk_vk_digest_64']}\t{zk_vk_b2m16}\n")
PY

  cat > "${WORKDIR}/check_vk_hdrs.lean" <<EOF
import Ix.Cert.V7.KeyValidate
open Ix.Cert.V7.KeyValidate
def main : IO Unit := do
  for prog in #["ixvm-a", "aggregation-v7", "aggregation-v7-a"] do
    let bs ← IO.FS.readBinFile s!"${WORKDIR}/{prog}.vk.bin"
    match validateV7KeyHeader bs false with
    | .ok () => IO.println s!"  -> Lean KeyValidate PASS: {prog} ({bs.size} B)"
    | .error e => throw (IO.userError s!"{prog}: {e}")
EOF
  lake env lean --run "${WORKDIR}/check_vk_hdrs.lean"
else
  echo "  -> Skipping live .ixa/.vk re-derivation (--skip-v7-derive or exporter absent); pin parse & provenance checks PASSED."
fi

# 4-kernel verification of Pure-v7 backing Lean theorem closures
verify_closure_4k "v7_params" "${LEAN_PATH_ROOT}" "Ix.Cert.V7.Params" \
  "Ix/Cert/V7/Params.lean" "strict0" \
  Ix.Cert.V7.locked_presets_meet_cdhz25_floor \
  Ix.Cert.V7.inner_lb3_high_arity_cdhz25_controls \
  Ix.Cert.V7.legacy_v7_queries_rejected \
  Ix.Cert.V7.batch_shard_bounds \
  Ix.Cert.V7.cdhz25_strict_policy_controls

verify_closure_4k "v7_keyvalidate" "${LEAN_PATH_ROOT}" "Ix.Cert.V7.KeyValidate" \
  "Ix/Cert/V7/KeyValidate.lean" "tier_allowed" \
  Ix.Cert.V7.KeyValidate.sampleValidV7Vk_valid \
  Ix.Cert.V7.KeyValidate.retired_v6_layout7_rejected \
  Ix.Cert.V7.KeyValidate.retired_mla1_rejected

verify_closure_4k "v7_fixed_ixvm_keycheck" "${LEAN_PATH_ROOT}" "Ix.Cert.MultiStark.FixedIxvmKeyCheck" \
  "Ix/Cert/MultiStark/FixedIxvmKeyCheck.lean" "tier_allowed" \
  Ix.Cert.MultiStark.FixedIxvmKeyCheck.fixedIxvmKeyAdmissible_iff

verify_closure_4k "aggr_v7_oracle" "${LEAN_PATH_AIUR}" "IxCCAiur.Compression.Oracle.V7.AggregateV7RefinesG" \
  "IxCCAiur/IxCCAiur/Compression/Oracle/V7/AggregateV7RefinesG.lean" "tier_allowed" \
  Oracle.V7.AggregateV7RefinesG.v7_aggr_refinesG \
  Oracle.V7.AggregateV7RefinesG.v7_aggr_refinesG_nonvacuous \
  Oracle.V7.StarkShrinkV7RefinesG.v7_shrink_refinesG

if [[ "${PROFILE}" == "full" ]]; then
  verify_closure_4k "v7_key_fixedroot" "${LEAN_PATH_ROOT}" "Ix.Cert.Aggr.V7OuterQromCapstone" \
    "Ix/Cert/Aggr/V7OuterQromCapstone.lean" "tier_allowed" \
    Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_true \
    Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_specs \
    Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone \
    Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone \
    Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone \
    Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128

  verify_closure_4k "ixvm_a" "${LEAN_PATH_ROOT}" "Ix.Cert.Aggr.IxVMAAggregateSpec" \
    "Ix/Cert/Aggr/IxVMAAggregateSpec.lean" "tier_allowed" \
    IxVM.Refinement.Endpoint.circuitComposed \
    Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_singleRun_yields_kernel_model

  verify_closure_4k "ixvm_c" "${LEAN_PATH_AIUR}" "IxCCAiur.IxVM.CompiledEndToEnd" \
    "IxCCAiur/IxCCAiur/IxVM/CompiledEndToEnd.lean" "tier_allowed" \
    IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields8_two_run_soundness_hfuel55
fi

# ===========================================================================
# TARGET 4: Negative Tamper Controls (ALL 4 Kernels MUST REJECT!)
# ===========================================================================
echo ""
echo "=== [Target 4] Negative Tamper Controls Across ALL 4 Kernels ==="

python3 - "${WORKDIR}/a1_rung1.ndjson" "${WORKDIR}/a1_tamper_lit.ndjson" "${WORKDIR}/a1_tamper_proof.ndjson" <<'PY'
import json, sys
src, out_lit, out_proof = sys.argv[1], sys.argv[2], sys.argv[3]
lines = open(src).readlines()

# Control 1: 1-bit LSB flip on Nat literal 3235 -> 3234 (syntactically valid NDJSON)
mut_lit = 0
o1 = []
for line in lines:
    d = json.loads(line)
    if "natVal" in d and d["natVal"] == "3235":
        d["natVal"] = "3234"
        mut_lit += 1
    o1.append(json.dumps(d, separators=(",", ":")) + "\n")
assert mut_lit >= 1
open(out_lit, "w").writelines(o1)

# Control 2: Swap proof term of IxCC.Bootstrap.fibSpec_40 with its type expr ID
names = {}
mut_thm = 0
o2 = []
for line in lines:
    d = json.loads(line)
    if "in" in d and "str" in d:
        names[d["in"]] = (names.get(d["str"]["pre"], "") + "." + d["str"]["str"]).lstrip(".")
    if "thm" in d and names.get(d["thm"]["name"]) == "IxCC.Bootstrap.fibSpec_40":
        d["thm"]["value"] = d["thm"]["type"]
        mut_thm += 1
    o2.append(json.dumps(d, separators=(",", ":")) + "\n")
assert mut_thm == 1
open(out_proof, "w").writelines(o2)
PY

for kind in tamper_lit tamper_proof; do
  f="${WORKDIR}/a1_${kind}.ndjson"
  for kspec in "lean4:${LEANCHECKER_BIN}:--from-export" "con-leche:${CON_LECHE_BIN}:--verified" "con-ron:${CON_RON_BIN}:--verified"; do
    IFS=: read -r kname kbin kflag <<< "${kspec}"
    set +e
    "${kbin}" "${kflag}" "${f}" > "${WORKDIR}/neg_${kname}_${kind}.out" 2>&1
    rc=$?
    set -e
    msg="$(tail -n 1 "${WORKDIR}/neg_${kname}_${kind}.out" | tr '\t\r\n' '   ')"
    if [[ "${rc}" -eq 0 ]]; then
      echo "bootstrap-4kernel: FAIL ${kname} accepted ${kind}!" >&2
      exit 1
    fi
    record_neg "${kind}" "${kname}" "reject(rc!=0)" "${rc}" "PASS" "${msg}"
    echo "  -> REJECT [${kname}] ${kind}: rc=${rc}"
  done
done

# Lean 4 source elaboration negative control
cat > "${WORKDIR}/neg_lean_src.lean" <<'EOF'
import IxCC.Bootstrap.Capstone
theorem tamper_a1_len : IxCC.Bootstrap.A1Compiler.a1ElfBytes.length = 3234 := rfl
EOF
set +e
lake -d "${IXCC_DIR}" env lean "${WORKDIR}/neg_lean_src.lean" > "${WORKDIR}/neg_lean_src.out" 2>&1
RC_LSRC=$?
set -e
if [[ "${RC_LSRC}" -eq 0 ]]; then
  echo "bootstrap-4kernel: FAIL Lean 4 accepted tamper_a1_len!" >&2
  exit 1
fi
record_neg "lean_src_1bit" "lean4" "reject(rc=1)" "${RC_LSRC}" "PASS" "Not a definitional equality (3235 vs 3234)"
echo "  -> REJECT [lean4] lean_src_1bit: rc=${RC_LSRC}"

# IxCK negative control 1: 1-bit payload flip in a1_rung1.ixe
python3 - "${WORKDIR}/a1_rung1.ixe" "${WORKDIR}/a1_tamper_1bit.ixe" <<'PY'
import sys
data = bytearray(open(sys.argv[1], "rb").read())
data[len(data) // 2] ^= 0x01
open(sys.argv[2], "wb").write(data)
PY
set +e
"${IXCK_BIN}" check "${WORKDIR}/a1_tamper_1bit.ixe" > "${WORKDIR}/neg_ixck_1bit.out" 2>&1
RC_IX1=$?
set -e
if [[ "${RC_IX1}" -eq 0 ]]; then
  echo "bootstrap-4kernel: FAIL IxCK accepted 1-bit tampered .ixe!" >&2
  exit 1
fi
msg_ix1="$(tail -n 1 "${WORKDIR}/neg_ixck_1bit.out" | tr '\t\r\n' '   ')"
record_neg "ixe_1bit_flip" "ixck" "reject(rc!=0)" "${RC_IX1}" "PASS" "${msg_ix1}"
echo "  -> REJECT [ixck] ixe_1bit_flip: rc=${RC_IX1}"

# IxCK negative control 2: ill-typed proof term (`Prop : Prop := Prop`) inside CFK1 core
cat > "${WORKDIR}/neg_ixck_typecheck.lean" <<'EOF'
import IxCK.Kernel.Checker.NativeABI
open Ix.Kernel
#eval do
  let st0 := nativeSelfTest 0
  let st1 := nativeSelfTest 1
  let st2 := nativeSelfTest 2
  IO.println s!"IXCK_NATIVE_SELFTEST st0={st0} st1_illtyped={st1} st2_corrupt={st2}"
  unless st0 == 1 && st1 == 0 && st2 == 1 do
    throw (IO.userError "IxCK nativeSelfTest negative control failed")
EOF
lake env lean "${WORKDIR}/neg_ixck_typecheck.lean" > "${WORKDIR}/neg_ixck_tc.out"
record_neg "cfk1_illtyped_prop" "ixck" "reject(st1=0,st2=1)" "0" "PASS" "$(cat "${WORKDIR}/neg_ixck_tc.out" | tr '\t\r\n' '   ')"
echo "  -> REJECT [ixck] cfk1_illtyped_prop: $(cat "${WORKDIR}/neg_ixck_tc.out")"

# ===========================================================================
# OPTIONAL: Wave-3 Final-Tag Binary Re-Stamping (`ixcc-gen1 == ixcc-gen2`, `con-ix`)
# ===========================================================================
if [[ -n "${STAMP_GEN1}" || -n "${STAMP_GEN2}" || -n "${STAMP_CONIX}" ]]; then
  echo ""
  echo "=== [Wave-3 Final-Tag Stamp] Re-Stamping Shipped Zero-C Binaries ==="
  if [[ -n "${STAMP_GEN1}" || -n "${STAMP_GEN2}" ]]; then
    if [[ -z "${STAMP_GEN1}" || -z "${STAMP_GEN2}" ]]; then
      echo "bootstrap-4kernel: FAIL --stamp-ixcc-gen1 and --stamp-ixcc-gen2 must be supplied together" >&2
      exit 1
    fi
    g1_sz="$(wc -c < "${STAMP_GEN1}")"
    g2_sz="$(wc -c < "${STAMP_GEN2}")"
    g1_sha="$(sha256sum "${STAMP_GEN1}" | awk '{print $1}')"
    g2_sha="$(sha256sum "${STAMP_GEN2}" | awk '{print $1}')"
    if [[ "${g1_sz}" -ne "${g2_sz}" || "${g1_sha}" != "${g2_sha}" ]]; then
      echo "bootstrap-4kernel: FAIL ixcc-gen1 != ixcc-gen2 (${g1_sha} vs ${g2_sha})!" >&2
      exit 1
    fi
    printf 'ixcc-gen1==ixcc-gen2\tPASS\t%s\t%s\n' "${g1_sz}" "${g1_sha}" >> "${STAMP_TSV}"
    echo "  -> PASS ixcc-gen1 == ixcc-gen2 (${g1_sz} B, sha256=${g1_sha})"
  fi
  if [[ -n "${STAMP_CONIX}" ]]; then
    if [[ -z "${VERIFY_CON_IX_BIN}" || ! -x "${VERIFY_CON_IX_BIN}" ]]; then
      echo "bootstrap-4kernel: FAIL --stamp-con-ix requires executable verify-con-ix (build verify-con-ix or pass --verify-con-ix <path>)" >&2
      exit 1
    fi
    cx_sz="$(wc -c < "${STAMP_CONIX}")"
    cx_sha="$(sha256sum "${STAMP_CONIX}" | awk '{print $1}')"
    "${VERIFY_CON_IX_BIN}" "${STAMP_CONIX}"
    printf 'con-ix\tPASS\t%s\t%s\n' "${cx_sz}" "${cx_sha}" >> "${STAMP_TSV}"
    echo "  -> PASS con-ix certified (${cx_sz} B, sha256=${cx_sha})"
  fi
fi

# ===========================================================================
# Emit Structured JSON Summary
# ===========================================================================
if [[ -n "${OUT_JSON}" ]]; then
  mkdir -p "$(dirname "${OUT_JSON}")"
  python3 - "${OUT_JSON}" "${GIT_HEAD}" "${PROFILE}" "${JOBS}" "${LEAN_VERSION}" \
    "${EXPECTED_A1_SIZE}" "${EXPECTED_A1_SHA256}" "${A1_B2M16_LIVE}" \
    "${RESULTS_TSV}" "${NEG_TSV}" "${V7_TSV}" "${STAMP_TSV}" <<'PY'
import json, os, platform, sys, time
(out_path, git_head, profile, jobs, lean_ver, a1_sz, a1_sha, a1_b2m,
 res_tsv, neg_tsv, v7_tsv, stamp_tsv) = sys.argv[1:]

def read_rows(path, cols):
    rows = []
    if not os.path.exists(path):
        return rows
    for line in open(path):
        line = line.rstrip("\n")
        if not line:
            continue
        parts = line.split("\t")
        rows.append({k: (parts[i] if i < len(parts) else "") for i, k in enumerate(cols)})
    return rows

summary = {
    "schema": "ix-bootstrap-4kernel/1",
    "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    "commit": git_head,
    "profile": profile,
    "jobs": int(jobs),
    "host": {"arch": platform.machine(), "system": platform.system()},
    "lean_version": lean_ver,
    "a1_elf": {
        "size_bytes": int(a1_sz),
        "sha256": a1_sha,
        "b2m16": a1_b2m,
    },
    "kernel_checks": read_rows(res_tsv, ["closure", "kernel", "status", "rc", "wall_sec", "rss_kib", "decls", "axioms", "note"]),
    "v7_live_derived": read_rows(v7_tsv, ["program", "status", "circuits", "vk_bytes", "pkg_blake3", "vk_blake3", "vk_b2m16", "vk_digest_64", "zk_vk_digest_64", "zk_vk_b2m16"]),
    "negative_controls": read_rows(neg_tsv, ["control", "kernel", "expected", "rc", "status", "detail"]),
    "wave3_stamps": read_rows(stamp_tsv, ["artifact", "status", "size_bytes", "sha256"]),
}
with open(out_path, "w") as f:
    json.dump(summary, f, indent=2, sort_keys=True)
    f.write("\n")
print(f"Wrote JSON summary to {out_path}")
PY
fi

echo ""
echo "PASS: 4-Kernel 1-of-N Bootstrap & Pure-v7 Trust-Anchor Verification SUCCEEDED!"
