#!/usr/bin/env bash
# VerifyIxvmTranslateClosure.sh — Reproducible, zero-mutation whole-closure
# verification of `IxCCTranslate` (`CD3RootAgreement` / `hRunTrans`) on the
# real `IxCCAiur.IxVM.verify` closure.
#
# Runs the entire pipeline in an isolated workdir (never mutating repo
# `.lake/build/` or tracked Lean sources):
#   1. Export `pureVerify.ixe` via `.lake/build/bin/ix compile --no-build`.
#   2. Dump `IxCCTranslate.Closure.Data{,1..N}.lean`, `order.tsv`, `strs.tsv`, and `census/`
#      using `driver-certified` `ixvm-translate` (built into `$WORKDIR/bin/` from prebuilt
#      `.c.o.export` objects when `IxCCAiur/.lake/build/bin/ixvm-translate` is absent).
#   3. Generate `Hand.lean`, `All.lean`, `RootUse.lean` (from `RootUse.lean.in`), and
#      `CheckAll.lean` (from `CheckAll.lean.in`) inside `$WORKDIR/src/`.
#   4. Compile `Data1..N.lean` (in parallel), `Data.lean`, `Hand.lean`, and `CheckAll.lean`
#      into `$WORKDIR/lib/lean/` using a read-only symlink overlay prepended to `LEAN_PATH`.
#   5. Kernel-check `All.lean` (`-DmaxHeartbeats=40000000`) and `RootUse.lean`
#      (`-DwarningAsError=true`, checking all `CompiledIxVMClosureManifest.roots`
#      discharges and `#guard_msgs in #print axioms` fences).
#      Strictly replay every generated module before accepting the translation.
#   6. Run `CheckAll` (`agrees`, `root_arity_17`, `front_ctors_ok`, `translator_binding_ok`)
#      natively inside `$WORKDIR/bin/ixvm-translate-check-all` (or via `lean --run`).
#
# Prerequisites (read-only; this script never runs `lake build`):
#   - `.lake/build/bin/ix`
#   - `IxCCAiur/.lake/build/lib/lean/IxCCAiur/IxVM/PureVerify.olean`
#   - `IxCCAiur/.lake/build/lib/lean/IxCCAiur/Translate/PureVerifyBridge.olean`
#   - `IxCCAiur/.lake/build/lib/lean/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.olean`
#   - `IxCC/.lake/build/lib/lean/IxCCTranslate/{Core,Gen}.olean`
#
# Usage:
#   Scripts/VerifyIxvmTranslateClosure.sh [OPTIONS]
#
# Options:
#   --workdir DIR            Use DIR instead of a fresh mktemp directory (implies --keep-workdir)
#   --keep-workdir           Do not delete the temporary workdir on exit
#   --root CONST             Root Lean constant (default: IxCCAiur.IxVM.verify)
#   --root-mod MODULE        Root Lean module to import (default: IxCCAiur.IxVM.PureVerify;
#                            auto-defaults to IxCCAiur.Frontend.Schedule in frontend mode)
#   --mode ixvm|frontend     Gate mode (default: auto-detected from --root)
#   --ixe PATH               Reuse an existing exported .ixe closure instead of running ix compile
#   --hb HEARTBEATS          Per-command maxHeartbeats in All.lean (default: 1000000)
#   --parts N                Number of Data parts (default: 12)
#   --jobs N                 Parallel jobs for Data*.lean / C compilation (default: 12)
#   --interpreted-check-all  Run CheckAll.lean with `lean --run` instead of native link
#   --skip-check-all         Check translation only. Reports pass=0 and cannot install.
#   --install-lake           Install generated sources under `IxTranslateClosure.*`
#                            in `IxCCAiur/.lake/translate-closure/` and build via
#                            `lake -d IxCCAiur build IxTranslateClosure` so downstream
#                            modules can `import IxTranslateClosure.RootUse`
#   -h, --help               Show this help message

set -euo pipefail

export PATH="${HOME}/.elan/bin:${HOME}/.cargo/bin:${PATH}"

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BOX_DIR="${REPO_ROOT}/IxCC/IxCCTranslate/Tools/box"

WORKDIR=""
KEEP_WORKDIR=0
ROOT="IxCCAiur.IxVM.verify"
ROOT_MOD=""
MODE=""
PRE_IXE=""
HB=1000000
PARTS=12
JOBS=12
INTERPRETED_CHECK_ALL=0
SKIP_CHECK_ALL=0
INSTALL_LAKE=0

usage() {
  sed -n '/^# Usage:/,/^$/p' "$0" | sed 's/^# \{0,1\}//'
}

while [ $# -gt 0 ]; do
  case "$1" in
    --workdir)
      WORKDIR="$2"; KEEP_WORKDIR=1; shift 2 ;;
    --keep-workdir)
      KEEP_WORKDIR=1; shift ;;
    --root)
      ROOT="$2"; shift 2 ;;
    --root-mod)
      ROOT_MOD="$2"; shift 2 ;;
    --mode)
      MODE="$2"; shift 2 ;;
    --ixe)
      PRE_IXE="$2"; shift 2 ;;
    --hb)
      HB="$2"; shift 2 ;;
    --parts)
      PARTS="$2"; shift 2 ;;
    --jobs)
      JOBS="$2"; shift 2 ;;
    --interpreted-check-all)
      INTERPRETED_CHECK_ALL=1; shift ;;
    --skip-check-all)
      SKIP_CHECK_ALL=1; shift ;;
    --install-lake)
      INSTALL_LAKE=1; shift ;;
    -h|--help)
      usage; exit 0 ;;
    *)
      echo "error: unknown argument: $1" >&2
      usage >&2
      exit 2 ;;
  esac
done

if [ "${INSTALL_LAKE}" = 1 ] && [ "${SKIP_CHECK_ALL}" = 1 ]; then
  echo "error: --install-lake requires CheckAll" >&2
  exit 2
fi

if [ -z "${MODE}" ]; then
  case "${ROOT}" in
    IxCCAiur.Frontend.*) MODE="frontend" ;;
    *) MODE="ixvm" ;;
  esac
fi

if [ -z "${ROOT_MOD}" ]; then
  if [ "${MODE}" = "frontend" ]; then
    ROOT_MOD="IxCCAiur.Frontend.Schedule"
  else
    ROOT_MOD="IxCCAiur.IxVM.PureVerify"
  fi
fi

# ---------------------------------------------------------------------------
# Preflight checks (strictly read-only on repo and .lake/build/)
# ---------------------------------------------------------------------------
IX_BIN="${REPO_ROOT}/.lake/build/bin/ix"
REQ_LIST=(
  "${IX_BIN}"
  "${REPO_ROOT}/IxCC/.lake/build/lib/lean/IxCCTranslate/Core.olean"
  "${REPO_ROOT}/IxCC/.lake/build/lib/lean/IxCCTranslate/Gen.olean"
  "${REPO_ROOT}/IxCCAiur/.lake/build/lib/lean/IxCCAiur/Translate/PureVerifyBridge.olean"
  "${BOX_DIR}/Root.lean.in"
  "${BOX_DIR}/CheckAll.lean.in"
)
if [ "${MODE}" = "frontend" ]; then
  REQ_LIST+=(
    "${REPO_ROOT}/IxCCAiur/.lake/build/lib/lean/IxCCAiur/Frontend/Schedule.olean"
    "${REPO_ROOT}/IxCCAiur/.lake/build/lib/lean/IxCCAiur/Compression/Refine/EndToEnd/FrontendDriverBridge.olean"
    "${REPO_ROOT}/IxCCAiur/.lake/build/lib/lean/IxCCAiur/Compression/Refine/EndToEnd/FrontendLinkGateSound.olean"
    "${REPO_ROOT}/Scripts/FrontendTranslate/RootUseFrontend.lean.in"
  )
else
  REQ_LIST+=(
    "${REPO_ROOT}/IxCCAiur/.lake/build/lib/lean/IxCCAiur/IxVM/PureVerify.olean"
    "${REPO_ROOT}/IxCCAiur/.lake/build/lib/lean/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.olean"
    "${BOX_DIR}/RootUse.lean.in"
  )
fi
for req in "${REQ_LIST[@]}"; do
  if [ ! -e "$req" ]; then
    echo "error: missing required prebuilt artifact or template: $req" >&2
    exit 1
  fi
done

if ! command -v lake >/dev/null 2>&1; then
  echo "error: 'lake' not found in PATH (checked ~/.elan/bin)" >&2
  exit 1
fi

BASE_LEAN_PATH="$(lake -d "${REPO_ROOT}/IxCCAiur" env printenv LEAN_PATH)"
LEAN_BIN="$(lake -d "${REPO_ROOT}/IxCCAiur" env which lean)"
TOOLCHAIN_PREFIX="$("${LEAN_BIN}" --print-prefix)"
CLANG_BIN="${TOOLCHAIN_PREFIX}/bin/clang"

if [ -z "${WORKDIR}" ]; then
  WORKDIR="$(mktemp -d "${TMPDIR:-/tmp}/ixvm-translate-closure.XXXXXX")"
else
  mkdir -p "${WORKDIR}"
fi
WORKDIR="$(cd "${WORKDIR}" && pwd)"

cleanup() {
  if [ "${KEEP_WORKDIR}" = 0 ] && [ -n "${WORKDIR}" ] && [ -d "${WORKDIR}" ]; then
    rm -rf "${WORKDIR}"
  fi
}
trap cleanup EXIT

mkdir -p \
  "${WORKDIR}/bin" \
  "${WORKDIR}/ir/checkall" \
  "${WORKDIR}/logs" \
  "${WORKDIR}/data" \
  "${WORKDIR}/census" \
  "${WORKDIR}/src/IxCCTranslate/Closure" \
  "${WORKDIR}/src/IxCCAiur/Translate" \
  "${WORKDIR}/lib/lean/IxCCTranslate/Closure" \
  "${WORKDIR}/lib/lean/IxCCTranslate/Tools" \
  "${WORKDIR}/lib/lean/IxCCAiur/Translate"

# ---------------------------------------------------------------------------
# Read-only symlink overlay in $WORKDIR/lib/lean so generated/fresh modules
# override package subtrees without writing a single byte to repo .lake/build/
# ---------------------------------------------------------------------------
ln -sf "${REPO_ROOT}/IxCC/.lake/build/lib/lean/IxCCTranslate/Core.olean" \
  "${WORKDIR}/lib/lean/IxCCTranslate/Core.olean"
ln -sf "${REPO_ROOT}/IxCC/.lake/build/lib/lean/IxCCTranslate/Gen.olean" \
  "${WORKDIR}/lib/lean/IxCCTranslate/Gen.olean"
if [ -f "${REPO_ROOT}/IxCCAiur/.lake/build/lib/lean/IxCCAiur.olean" ]; then
  ln -sf "${REPO_ROOT}/IxCCAiur/.lake/build/lib/lean/IxCCAiur.olean" \
    "${WORKDIR}/lib/lean/IxCCAiur.olean"
fi
for f in "${REPO_ROOT}/IxCCAiur/.lake/build/lib/lean/IxCCAiur"/*; do
  b="$(basename "$f")"
  [ "$b" = "Translate" ] && continue
  ln -sfn "$f" "${WORKDIR}/lib/lean/IxCCAiur/$b"
done
for f in "${REPO_ROOT}/IxCCAiur/.lake/build/lib/lean/IxCCAiur/Translate"/*; do
  b="$(basename "$f")"
  case "$b" in
    Front.*|Tool.*|All.*|RootUse.*|CheckAll.*) continue ;;
  esac
  ln -sfn "$f" "${WORKDIR}/lib/lean/IxCCAiur/Translate/$b"
done

OVERLAY_LEAN_PATH="${WORKDIR}/lib/lean:${BASE_LEAN_PATH}"
IXE="${WORKDIR}/pureVerify.ixe"
STUB="${WORKDIR}/ExportRoot.lean"

clang_compile() {
  local opt="$1" src="$2" out="$3"
  "${CLANG_BIN}" -c -o "$out" "$src" \
    -I "${TOOLCHAIN_PREFIX}/include" \
    -fstack-clash-protection -ffp-contract=off \
    -fdata-sections -ffunction-sections \
    -fPIC -fvisibility=hidden \
    -Wno-unused-command-line-argument \
    --sysroot "${TOOLCHAIN_PREFIX}" -nostdinc \
    -isystem "${TOOLCHAIN_PREFIX}/include/clang" \
    "$opt" -DNDEBUG -DLEAN_EXPORTING
}

echo "=== VerifyIxvmTranslateClosure ==="
echo "repo:    ${REPO_ROOT}"
echo "workdir: ${WORKDIR}"
echo "root:    ${ROOT} (module ${ROOT_MOD})"

# ---------------------------------------------------------------------------
# Stage 1: Export pureVerify.ixe (read-only LEAN_PATH)
# ---------------------------------------------------------------------------
T0="$(date +%s)"
if [ -n "${PRE_IXE}" ]; then
  echo "[1/6] Reusing pre-exported closure ${PRE_IXE}..."
  cp "${PRE_IXE}" "${IXE}"
else
  printf 'import %s\n' "${ROOT_MOD}" > "${STUB}"
  echo "[1/6] Exporting ${ROOT} closure via ix compile --no-build..."
  LEAN_PATH="${BASE_LEAN_PATH}" "${IX_BIN}" compile --no-build "${STUB}" \
    --consts "${ROOT}" \
    --equations --word-equations \
    --out "${IXE}" \
    > "${WORKDIR}/logs/export.out" 2>&1
fi
T1="$(date +%s)"
echo "      done in $((T1 - T0))s ($(du -sh "${IXE}" | cut -f1) .ixe)"

# ---------------------------------------------------------------------------
# Stage 2: Build/locate ixvm-translate (in $WORKDIR/bin) and dump closure data
# ---------------------------------------------------------------------------
echo "[2/6] Running driver-certified ixvm-translate dump (${PARTS} parts)..."
IXCC_AIUR_RSP="${REPO_ROOT}/IxCCAiur/.lake/build/bin/ixcc-aiur.rsp"
DUMP_ARGS=(
  --ixe "${IXE}" --root "${ROOT}"
  --all --out "${WORKDIR}/src/IxCCTranslate/Closure/Data.lean"
  --parts "${PARTS}" --module IxCCTranslate.Closure.Data --ns IxccAll
  --order "${WORKDIR}/data/order.tsv"
  --strs "${WORKDIR}/data/strs.tsv"
  --census "${WORKDIR}/census"
)

if [ -x "${REPO_ROOT}/IxCCAiur/.lake/build/bin/ixvm-translate" ]; then
  if [ -f "${REPO_ROOT}/IxCC/.lake/build/lib/lean/IxCCTranslate/Tools/Dump.olean" ]; then
    ln -sf "${REPO_ROOT}/IxCC/.lake/build/lib/lean/IxCCTranslate/Tools/Dump.olean" \
      "${WORKDIR}/lib/lean/IxCCTranslate/Tools/Dump.olean"
  else
    LEAN_PATH="${OVERLAY_LEAN_PATH}" "${LEAN_BIN}" \
      -R "${REPO_ROOT}/IxCC" \
      -o "${WORKDIR}/lib/lean/IxCCTranslate/Tools/Dump.olean" \
      -c "${WORKDIR}/ir/Dump.c" \
      "${REPO_ROOT}/IxCC/IxCCTranslate/Tools/Dump.lean"
  fi
  for mod in Front Tool; do
    if [ -f "${REPO_ROOT}/IxCCAiur/.lake/build/lib/lean/IxCCAiur/Translate/${mod}.olean" ]; then
      ln -sf "${REPO_ROOT}/IxCCAiur/.lake/build/lib/lean/IxCCAiur/Translate/${mod}.olean" \
        "${WORKDIR}/lib/lean/IxCCAiur/Translate/${mod}.olean"
    else
      LEAN_PATH="${OVERLAY_LEAN_PATH}" "${LEAN_BIN}" \
        -R "${REPO_ROOT}/IxCCAiur" \
        -o "${WORKDIR}/lib/lean/IxCCAiur/Translate/${mod}.olean" \
        -c "${WORKDIR}/ir/${mod}.c" \
        "${REPO_ROOT}/IxCCAiur/IxCCAiur/Translate/${mod}.lean"
    fi
  done
  "${REPO_ROOT}/IxCCAiur/.lake/build/bin/ixvm-translate" "${DUMP_ARGS[@]}" \
    > "${WORKDIR}/logs/dump.out" 2>&1
elif [ -f "${IXCC_AIUR_RSP}" ] && [ -x "${CLANG_BIN}" ]; then
  LEAN_PATH="${OVERLAY_LEAN_PATH}" "${LEAN_BIN}" \
    -R "${REPO_ROOT}/IxCC" \
    -o "${WORKDIR}/lib/lean/IxCCTranslate/Tools/Dump.olean" \
    -c "${WORKDIR}/ir/Dump.c" \
    "${REPO_ROOT}/IxCC/IxCCTranslate/Tools/Dump.lean"
  LEAN_PATH="${OVERLAY_LEAN_PATH}" "${LEAN_BIN}" \
    -R "${REPO_ROOT}/IxCCAiur" \
    -o "${WORKDIR}/lib/lean/IxCCAiur/Translate/Front.olean" \
    -c "${WORKDIR}/ir/Front.c" \
    "${REPO_ROOT}/IxCCAiur/IxCCAiur/Translate/Front.lean"
  LEAN_PATH="${OVERLAY_LEAN_PATH}" "${LEAN_BIN}" \
    -R "${REPO_ROOT}/IxCCAiur" \
    -o "${WORKDIR}/lib/lean/IxCCAiur/Translate/Tool.olean" \
    -c "${WORKDIR}/ir/Tool.c" \
    "${REPO_ROOT}/IxCCAiur/IxCCAiur/Translate/Tool.lean"
  # Dump imports IxCC.Src.Load, which the main driver may not import.
  # Compile its generated C in the private directory if Lake omitted the
  # object from the driver's response file.
  load_object=""
  if ! grep -Fq '/IxCC/Src/Load.c.o.export"' "${IXCC_AIUR_RSP}"; then
    load_object="$WORKDIR/ir/Load.c.o"
    clang_compile -O3 "$REPO_ROOT/IxCC/.lake/build/ir/IxCC/Src/Load.c" "$load_object"
  fi
  clang_compile -O3 "${WORKDIR}/ir/Dump.c"  "${WORKDIR}/ir/Dump.c.o"
  clang_compile -O3 "${WORKDIR}/ir/Front.c" "${WORKDIR}/ir/Front.c.o"
  clang_compile -O3 "${WORKDIR}/ir/Tool.c"  "${WORKDIR}/ir/Tool.c.o"
  python3 - "${IXCC_AIUR_RSP}" "${WORKDIR}/ixvm-translate.rsp" "${WORKDIR}" "$load_object" <<'PY'
import sys
rsp_in, rsp_out, workdir = sys.argv[1], sys.argv[2], sys.argv[3]
lines = open(rsp_in).read().splitlines()
out = []
replaced = False
for l in lines:
    if l.strip().endswith('/IxCCAiur/Main.c.o.export"'):
        out.append(f'"{workdir}/ir/Tool.c.o"')
        out.append(f'"{workdir}/ir/Front.c.o"')
        out.append(f'"{workdir}/ir/Dump.c.o"')
        if sys.argv[4]:
            out.append(f'"{sys.argv[4]}"')
        replaced = True
    else:
        out.append(l)
if not replaced:
    raise SystemExit("Main.c.o.export not found in ixcc-aiur.rsp")
open(rsp_out, "w").write("\n".join(out) + "\n")
PY
  "${CLANG_BIN}" -o "${WORKDIR}/bin/ixvm-translate" "@${WORKDIR}/ixvm-translate.rsp"
  "${WORKDIR}/bin/ixvm-translate" "${DUMP_ARGS[@]}" \
    > "${WORKDIR}/logs/dump.out" 2>&1
else
  LEAN_PATH="${OVERLAY_LEAN_PATH}" "${LEAN_BIN}" --run \
    "${REPO_ROOT}/IxCCAiur/IxCCAiur/Translate/Tool.lean" "${DUMP_ARGS[@]}" \
    > "${WORKDIR}/logs/dump.out" 2>&1
fi
T2="$(date +%s)"
ORDER_COUNT="$(wc -l < "${WORKDIR}/data/order.tsv" | tr -d ' ')"
echo "      done in $((T2 - T1))s (${ORDER_COUNT} functions in order.tsv)"

# ---------------------------------------------------------------------------
# Stage 3: Generate Hand.lean, All.lean, RootUse.lean, CheckAll.lean
# ---------------------------------------------------------------------------
echo "[3/6] Generating Hand.lean, All.lean, RootUse.lean, CheckAll.lean..."
HAND_SRC="${REPO_ROOT}/IxCCAiur/IxCCAiur/Translate/Slice/Hand.lean"
if [ ! -f "${HAND_SRC}" ]; then
  HAND_SRC="${REPO_ROOT}/IxCC/IxCCTranslate/Slice/Hand.lean"
fi
sed -e 's/IxccSlice/IxccAll/g' \
    -e 's/import IxCCAiur\.Translate\.Slice\.Data/import IxCCTranslate.Closure.Data/' \
    -e 's/import IxCCTranslate\.Slice\.Data/import IxCCTranslate.Closure.Data/' \
  "${HAND_SRC}" > "${WORKDIR}/src/IxCCTranslate/Closure/Hand.lean"

if [ "${MODE}" = "frontend" ]; then
  sed -e "s/@ROOT@/${ROOT}/g" \
    "${REPO_ROOT}/Scripts/FrontendTranslate/RootUseFrontend.lean.in" \
    > "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean"
elif [ -f "${REPO_ROOT}/IxCCAiur/IxCCAiur/Translate/ClosureRootUse.lean.in" ]; then
  cp "${REPO_ROOT}/IxCCAiur/IxCCAiur/Translate/ClosureRootUse.lean.in" \
    "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean"
else
  cp "${BOX_DIR}/RootUse.lean.in" "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean"
fi
cp "${BOX_DIR}/CheckAll.lean.in" "${WORKDIR}/src/IxCCAiur/Translate/CheckAll.lean"

{
  echo "import IxCCTranslate.Closure.Hand"
  echo "import ${ROOT_MOD}"
  echo ""
  echo "/-! Generated by Scripts/VerifyIxvmTranslateClosure.sh; not committed. -/"
  echo ""
  echo "set_option maxHeartbeats ${HB}"
  echo "set_option maxRecDepth 100000"
  echo ""
  if [ "${MODE}" = "frontend" ]; then
    echo "-- Ix.Syntax is a nested inductive unreachable at runtime (Wire/IxonLite reject .ofSyntax);"
    echo "-- pre-declaring its relation triggers Gen.ensureIndRel's existing-decl bypass."
    echo "def IxccAll.rel.Ix.Syntax (_P : IxCC.Src.Program) (_x : Ix.Syntax) (_v : IxCC.Src.Value) : Prop := True"
    echo ""
  fi
  awk -F'\t' '{ printf "ixcc_one IxccAll \"%s\" %s\n", $1, $2 }' "${WORKDIR}/data/order.tsv"
  echo ""
  if [ "${MODE}" = "ixvm" ] && [ "${ROOT}" = "IxCCAiur.IxVM.verify" ]; then
    cat <<'LEAN'
-- ixcc_one logs a failed translation instead of throwing. Require actual body
-- theorems for the literal branches that need the positive decision equation.
run_cmd do
  let env := (← Lean.getEnv).toKernelEnv
  for name in [`IxccAll.sat.Ix.Kernel.crumbOfNat.match_1.l1,
      `IxccAll.sat.IxCCAiur.IxVM.B2M16Linear.xorCrumb.match_1.l1,
      `IxccAll.sat.IxCCAiur.IxVM.ClaimVerify.natBit.match_1.l1] do
    unless (env.find? name).any (· matches .thmInfo _) do
      throwError "Missing literal matcher translation theorem {name}"
LEAN
  fi
  echo "ixcc_axioms IxccAll"
  sed -e "s/IxCCAiur\.IxVM\.verify/${ROOT}/g" "${BOX_DIR}/Root.lean.in"
} > "${WORKDIR}/src/IxCCAiur/Translate/All.lean"

# ---------------------------------------------------------------------------
# Stage 4: Compile Data1..N (in parallel), Data, Hand, and CheckAll
# ---------------------------------------------------------------------------
echo "[4/6] Compiling Data1..${PARTS}, Data, Hand, and CheckAll (jobs=${JOBS})..."
T3="$(date +%s)"
export OVERLAY_LEAN_PATH LEAN_BIN WORKDIR
seq 1 "${PARTS}" | xargs -P "${JOBS}" -I{} bash -euo pipefail -c '
  i="$1"
  LEAN_PATH="${OVERLAY_LEAN_PATH}" "${LEAN_BIN}" \
    -R "${WORKDIR}/src" \
    -o "${WORKDIR}/lib/lean/IxCCTranslate/Closure/Data${i}.olean" \
    -c "${WORKDIR}/ir/Data${i}.c" \
    "${WORKDIR}/src/IxCCTranslate/Closure/Data${i}.lean"
' _ {}

LEAN_PATH="${OVERLAY_LEAN_PATH}" "${LEAN_BIN}" \
  -R "${WORKDIR}/src" \
  -o "${WORKDIR}/lib/lean/IxCCTranslate/Closure/Data.olean" \
  -c "${WORKDIR}/ir/Data.c" \
  "${WORKDIR}/src/IxCCTranslate/Closure/Data.lean"

LEAN_PATH="${OVERLAY_LEAN_PATH}" "${LEAN_BIN}" \
  -R "${WORKDIR}/src" \
  -o "${WORKDIR}/lib/lean/IxCCTranslate/Closure/Hand.olean" \
  "${WORKDIR}/src/IxCCTranslate/Closure/Hand.lean" \
  > "${WORKDIR}/logs/hand.out" 2>&1

LEAN_PATH="${OVERLAY_LEAN_PATH}" "${LEAN_BIN}" \
  -R "${WORKDIR}/src" \
  -o "${WORKDIR}/lib/lean/IxCCAiur/Translate/CheckAll.olean" \
  -c "${WORKDIR}/ir/CheckAll.c" \
  "${WORKDIR}/src/IxCCAiur/Translate/CheckAll.lean"
T4="$(date +%s)"
echo "      done in $((T4 - T3))s"

# ---------------------------------------------------------------------------
# Step 5: Kernel-check All.lean and RootUse.lean
# ---------------------------------------------------------------------------
echo "[5/6] Kernel-checking All.lean (-DmaxHeartbeats=40000000)..."
set +e
LEAN_PATH="${OVERLAY_LEAN_PATH}" "${LEAN_BIN}" \
  -R "${WORKDIR}/src" \
  -DwarningAsError=true -DmaxHeartbeats=40000000 \
  -o "${WORKDIR}/lib/lean/IxCCAiur/Translate/All.olean" \
  "${WORKDIR}/src/IxCCAiur/Translate/All.lean" \
  > "${WORKDIR}/logs/all.out" 2>&1
RC_ALL=$?
set -e
T5="$(date +%s)"
echo "      All.lean rc=${RC_ALL} in $((T5 - T4))s"
"${LEAN_BIN}" --run "${REPO_ROOT}/Scripts/ClassifyTranslateLog.lean" "${WORKDIR}/logs/all.out" 90 4 \
  > "${WORKDIR}/logs/all.classes" 2>&1 || true
cat "${WORKDIR}/logs/all.classes"

RC_USE=1
if [ "$RC_ALL" = 0 ] && [ -f "${WORKDIR}/lib/lean/IxCCAiur/Translate/All.olean" ]; then
  echo "      Kernel-checking RootUse.lean (-DwarningAsError=true)..."
  set +e
  LEAN_PATH="${OVERLAY_LEAN_PATH}" "${LEAN_BIN}" \
    -R "${WORKDIR}/src" \
    -DwarningAsError=true \
    -o "${WORKDIR}/lib/lean/IxCCAiur/Translate/RootUse.olean" \
    "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean" \
    > "${WORKDIR}/logs/rootuse.out" 2>&1
  RC_USE=$?
  set -e
  if (( RC_USE != 0 )); then tail -60 "${WORKDIR}/logs/rootuse.out" >&2; fi
fi
echo "      RootUse.lean rc=${RC_USE} in $(($(date +%s) - T5))s"

# Check serialized declarations independently, including unused declarations.
# A failed kernel insertion can otherwise leave a recovery axiom outside the
# root theorem's transitive dependencies.
RC_REPLAY=1
if [ "$RC_ALL" = 0 ] && [ "$RC_USE" = 0 ]; then
  replay_modules=()
  for i in $(seq 1 "${PARTS}"); do
    replay_modules+=("IxCCTranslate.Closure.Data${i}")
  done
  replay_modules+=(IxCCTranslate.Closure.Data IxCCTranslate.Closure.Hand
    IxCCAiur.Translate.All IxCCAiur.Translate.RootUse IxCCAiur.Translate.CheckAll)
  RC_REPLAY=0
  LEAN_PATH="${OVERLAY_LEAN_PATH}" "${LEAN_BIN}" --run "${REPO_ROOT}/Scripts/KernelReplay.lean" \
    --worker-strict "${replay_modules[@]}" > "${WORKDIR}/logs/replay.out" 2>&1 || RC_REPLAY=$?
  cat "${WORKDIR}/logs/replay.out"
fi
T6="$(date +%s)"

# ---------------------------------------------------------------------------
# Stage 6: Run CheckAll (agrees, root_arity_17, front_ctors_ok, translator_binding_ok)
# ---------------------------------------------------------------------------
RC_CHECK=0
if [ "${SKIP_CHECK_ALL}" = 0 ]; then
  echo "[6/6] Running CheckAll manifest + binding check..."
  set +e
  if [ "${INTERPRETED_CHECK_ALL}" = 0 ] && [ -f "${IXCC_AIUR_RSP}" ] && [ -x "${CLANG_BIN}" ]; then
    python3 - "${REPO_ROOT}" "${WORKDIR}" "${TOOLCHAIN_PREFIX}" "${JOBS}" <<'PY'
import os, re, sys, subprocess, concurrent.futures

repo, workdir, toolchain, jobs = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
clang = os.path.join(toolchain, "bin", "clang")
out_dir = os.path.join(workdir, "ir", "checkall")
os.makedirs(out_dir, exist_ok=True)

roots = [
    os.path.join(repo, "IxCCAiur", ".lake", "build", "ir"),
    os.path.join(repo, "IxCC", ".lake", "build", "ir"),
    os.path.join(repo, "Aiur", ".lake", "build", "ir"),
    os.path.join(repo, ".lake", "build", "ir"),
    os.path.join(repo, ".lake", "kernel", "ir"),
    os.path.join(repo, "IxVM_A", ".lake", "build", "ir"),
    os.path.join(repo, "MultiStark", ".lake", "build", "ir"),
    os.path.join(repo, "vendor", "Blake3", ".lake", "build", "ir"),
    os.path.join(os.path.dirname(repo), "Cryptix", ".lake", "build", "ir"),
    os.path.join(os.path.dirname(repo), "Cryptix", "Proofs", ".lake", "build", "ir"),
    os.path.join(workdir, "ir"),
]
pkgs_dir = os.path.join(repo, ".lake", "packages")
if os.path.isdir(pkgs_dir):
    for entry in sorted(os.listdir(pkgs_dir)):
        roots.append(os.path.realpath(os.path.join(pkgs_dir, entry)))

c_by_init = {}
obj_by_c = {}
for root in roots:
    if not os.path.isdir(root):
        continue
    for dirpath, _, files in os.walk(root):
        for f in files:
            if not f.endswith(".c"):
                continue
            p = os.path.abspath(os.path.join(dirpath, f))
            with open(p, errors="ignore") as fh:
                txt = fh.read()
            m = re.search(r"LEAN_EXPORT lean_object\* (initialize_\w+)\(", txt)
            if m:
                c_by_init[m.group(1)] = p
                c_mtime = os.path.getmtime(p)
                for cand in (p + ".o.export", p + ".o"):
                    if os.path.exists(cand) and os.path.getmtime(cand) >= c_mtime:
                        obj_by_c[p] = cand
                        break

start = os.path.join(workdir, "ir", "CheckAll.c")
seen, have_obj, need_compile = set(), [], []
q = [start]
while q:
    p = q.pop()
    if p in seen:
        continue
    seen.add(p)
    if p in obj_by_c:
        have_obj.append(obj_by_c[p])
    else:
        need_compile.append(p)
    txt = open(p, errors="ignore").read()
    for sym in re.findall(r"res = (initialize_\w+)\(builtin\);", txt):
        if sym in ("initialize_Init", "initialize_Std", "initialize_Lean", "initialize_Lake"):
            continue
        if sym in c_by_init:
            q.append(c_by_init[sym])

def compile_one(item):
    idx, src = item
    out = os.path.join(out_dir, f"obj_{idx:04d}.o")
    opt = "-O2" if os.path.basename(src) in ("CheckAll.c", "PureVerifyBridge.c", "Core.c") else "-O0"
    cmd = [
        clang, "-c", "-o", out, src,
        "-I", os.path.join(toolchain, "include"),
        "-fstack-clash-protection", "-ffp-contract=off",
        "-fdata-sections", "-ffunction-sections",
        "-fPIC", "-fvisibility=hidden",
        "-Wno-unused-command-line-argument",
        "--sysroot", toolchain, "-nostdinc",
        "-isystem", os.path.join(toolchain, "include", "clang"),
        opt, "-DNDEBUG", "-DLEAN_EXPORTING",
    ]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"clang failed for {src}:\n{r.stderr}")
    return out

with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
    compiled = list(ex.map(compile_one, enumerate(sorted(need_compile))))

rsp_in = os.path.join(repo, "IxCCAiur", ".lake", "build", "bin", "ixcc-aiur.rsp")
flags = [l.strip() for l in open(rsp_in) if l.strip() and not l.strip().endswith('.c.o.export"')]
extra_libs = []
for lib in (
    os.path.join(repo, ".lake", "build", "lib", "libix_ffi_default.a"),
    os.path.join(repo, "vendor", "Blake3", "rust", "target", "release", "libblake3_rs.a"),
    os.path.join(repo, ".lake", "packages", "Blake3", "rust", "target", "release", "libblake3_rs.a"),
):
    if os.path.exists(lib):
        extra_libs.append(f'"{lib}"')

all_objs = [f'"{p}"' for p in compiled + sorted(have_obj) if not p.endswith("/IxCCAiur/Main.c.o.export")]
rsp_out = os.path.join(workdir, "checkall.rsp")
with open(rsp_out, "w") as f:
    for line in all_objs + extra_libs + flags:
        f.write(line + "\n")
PY
    BUILD_CHECK_RC=$?
    if [ "${BUILD_CHECK_RC}" = 0 ]; then
      "${CLANG_BIN}" -o "${WORKDIR}/bin/ixvm-translate-check-all" "@${WORKDIR}/checkall.rsp" \
        > "${WORKDIR}/logs/checkall.out" 2>&1
      BUILD_CHECK_RC=$?
    fi
    if [ "${BUILD_CHECK_RC}" = 0 ]; then
      "${WORKDIR}/bin/ixvm-translate-check-all" "${IXE}" "${ROOT}" \
        >> "${WORKDIR}/logs/checkall.out" 2>&1
      RC_CHECK=$?
    else
      RC_CHECK="${BUILD_CHECK_RC}"
    fi
  else
    LEAN_PATH="${OVERLAY_LEAN_PATH}" "${LEAN_BIN}" --run \
      "${WORKDIR}/src/IxCCAiur/Translate/CheckAll.lean" \
      "${IXE}" "${ROOT}" \
      > "${WORKDIR}/logs/checkall.out" 2>&1
    RC_CHECK=$?
  fi
  set -e
  cat "${WORKDIR}/logs/checkall.out"
else
  echo "[6/6] Skipped CheckAll (--skip-check-all)."
fi
T7="$(date +%s)"

# ---------------------------------------------------------------------------
# Gate assertions for the whole-closure translation check
# ---------------------------------------------------------------------------
KERN_REJ="$(cat "${WORKDIR}/logs/all.out" "${WORKDIR}/logs/rootuse.out" "${WORKDIR}/logs/checkall.out" 2>/dev/null | grep -a -c "error: (kernel)" || true)"
GUARD_MISM="$(cat "${WORKDIR}/logs/all.out" "${WORKDIR}/logs/rootuse.out" 2>/dev/null | grep -a -c "Docstring on" || true)"
ROOT_GUARD="$(grep -c "#print axioms IxccAll.verify_eq_one" "${WORKDIR}/src/IxCCAiur/Translate/All.lean" || true)"

if [ "${SKIP_CHECK_ALL}" = 0 ]; then
  AGREES_OK="$(grep -c "^agrees: true$" "${WORKDIR}/logs/checkall.out" || true)"
  ARITY_OK="$(grep -c "^root_arity_17: true$" "${WORKDIR}/logs/checkall.out" || true)"
  CTORS_OK="$(grep -c "^front_ctors_ok: true$" "${WORKDIR}/logs/checkall.out" || true)"
  BIND_OK="$(grep -c "^translator_binding_ok: true$" "${WORKDIR}/logs/checkall.out" || true)"
else
  AGREES_OK=0; ARITY_OK=0; CTORS_OK=0; BIND_OK=0
fi

# Keep a development translation-only check separate from release evidence.
checks_passed() {
  [ "$RC_REPLAY" = 0 ] && {
    [ "$SKIP_CHECK_ALL" = 1 ] || {
      [ "$AGREES_OK" -ge 1 ] && [ "$ARITY_OK" -ge 1 ] &&
        [ "$CTORS_OK" -ge 1 ] && [ "$BIND_OK" -ge 1 ]
    }
  }
}
PASS=0
if [ "${MODE}" = "frontend" ]; then
  RUNTRANS_GUARD="$(grep -c "#print axioms IxccAll.frontend_root_runTrans_instantiated" "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean" || true)"
  AGREE_GUARD="$(grep -c "#print axioms IxccAll.frontFrontendAgreement_instantiated" "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean" || true)"
  GATE_GUARD="$(grep -c "#print axioms IxccAll.frontend_link_gate_single_run_instantiated" "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean" || true)"
  if [ "${RC_ALL}" = 0 ] && [ "${RC_USE}" = 0 ] && [ "${RC_CHECK}" = 0 ] \
     && [ "${KERN_REJ}" = 0 ] && [ "${GUARD_MISM}" = 0 ] \
     && [ "${ROOT_GUARD}" -ge 1 ] && [ "${RUNTRANS_GUARD}" -ge 1 ] && [ "${AGREE_GUARD}" -ge 1 ] && [ "${GATE_GUARD}" -ge 1 ] \
     && checks_passed; then
    PASS=1
  fi
  SUMMARY="mode=frontend root=${ROOT} rc_all=${RC_ALL} rc_use=${RC_USE} rc_check=${RC_CHECK} kernel_rejections=${KERN_REJ} guard_mismatches=${GUARD_MISM} root_guard=${ROOT_GUARD} runtrans_guard=${RUNTRANS_GUARD} agree_guard=${AGREE_GUARD} gate_guard=${GATE_GUARD} agrees=${AGREES_OK} arity17=${ARITY_OK} ctors=${CTORS_OK} bind=${BIND_OK} export_secs=$((T1 - T0)) dump_secs=$((T2 - T1)) data_secs=$((T4 - T3)) all_secs=$((T5 - T4)) use_secs=$((T6 - T5)) check_secs=$((T7 - T6)) total_secs=$((T7 - T0))"
else
  CD3_GUARD="$(grep -c "#print axioms IxccAll.cd3RootAgreement" "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean" || true)"
  H10_GUARD="$(grep -c "#print axioms IxccAll.h10_ixvmC_sound_instantiated" "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean" || true)"
  H10_VSET_GUARD="$(grep -c "#print axioms IxccAll.h10_ixvmC_no_False_VSet_instantiated" "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean" || true)"
  E2E_GUARD="$(grep -c "#print axioms IxccAll.compiled_ixvm_driver_certified_two_run_soundness_instantiated" "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean" || true)"
  BITS123_GUARD="$(grep -c "#print axioms IxccAll.compiled_ixvm_driver_certified_two_run_bits_123_instantiated" "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean" || true)"
  BITS124_GUARD="$(grep -c "#print axioms IxccAll.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124_instantiated" "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean" || true)"
  GATE_S_GUARD="$(grep -c "#print axioms IxccAll.shipped_link_gate_single_run_instantiated" "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean" || true)"
  GATE_T_GUARD="$(grep -c "#print axioms IxccAll.shipped_link_gate_two_run_instantiated" "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean" || true)"
  if [ "${RC_ALL}" = 0 ] && [ "${RC_USE}" = 0 ] && [ "${RC_CHECK}" = 0 ] \
     && [ "${KERN_REJ}" = 0 ] && [ "${GUARD_MISM}" = 0 ] \
     && [ "${ROOT_GUARD}" -ge 1 ] && [ "${CD3_GUARD}" -ge 1 ] \
     && [ "${H10_GUARD}" -ge 1 ] && [ "${H10_VSET_GUARD}" -ge 1 ] \
     && [ "${E2E_GUARD}" -ge 1 ] && [ "${BITS123_GUARD}" -ge 1 ] && [ "${BITS124_GUARD}" -ge 1 ] \
     && [ "${GATE_S_GUARD}" -ge 1 ] && [ "${GATE_T_GUARD}" -ge 1 ] \
     && checks_passed; then
    PASS=1
  fi
  SUMMARY="rc_all=${RC_ALL} rc_use=${RC_USE} rc_check=${RC_CHECK} kernel_rejections=${KERN_REJ} guard_mismatches=${GUARD_MISM} root_guard=${ROOT_GUARD} cd3_guard=${CD3_GUARD} h10_guard=${H10_GUARD} h10_vset_guard=${H10_VSET_GUARD} e2e_guard=${E2E_GUARD} bits123_guard=${BITS123_GUARD} bits124_guard=${BITS124_GUARD} gate_s_guard=${GATE_S_GUARD} gate_t_guard=${GATE_T_GUARD} agrees=${AGREES_OK} arity17=${ARITY_OK} ctors=${CTORS_OK} bind=${BIND_OK} export_secs=$((T1 - T0)) dump_secs=$((T2 - T1)) data_secs=$((T4 - T3)) all_secs=$((T5 - T4)) use_secs=$((T6 - T5)) check_secs=$((T7 - T6)) total_secs=$((T7 - T0))"
fi
DIAGNOSTICS="$(grep -ac '^ixcc_fail' "${WORKDIR}/logs/all.out" || true)"
SUMMARY+=" rc_replay=${RC_REPLAY} translation_failures=${DIAGNOSTICS} skip_check_all=${SKIP_CHECK_ALL}"
if [ "$SKIP_CHECK_ALL" = 1 ]; then
  echo "${SUMMARY} pass=0 translation_only_pass=${PASS}" | tee "${WORKDIR}/logs/summary.env"
  test "$PASS" = 1
  exit
fi
echo "${SUMMARY} pass=${PASS}" | tee "${WORKDIR}/logs/summary.env"

if [ "${PASS}" = 1 ] && [ "${INSTALL_LAKE}" = 1 ] && [ "${MODE}" != "frontend" ]; then
  LAKE_STAGE="${REPO_ROOT}/IxCCAiur/.lake/translate-closure/IxTranslateClosure"
  echo "[lake] Installing generated closure sources into ${LAKE_STAGE}..."
  rm -rf "${REPO_ROOT}/IxCCAiur/.lake/translate-closure"
  mkdir -p "${LAKE_STAGE}/Data"
  for i in $(seq 1 "${PARTS}"); do
    sed -e 's/IxCCTranslate\.Closure\.Data\([0-9][0-9]*\)/IxTranslateClosure.Data.P\1/g' \
        -e 's/IxCCTranslate\.Closure\./IxTranslateClosure./g' \
      "${WORKDIR}/src/IxCCTranslate/Closure/Data${i}.lean" > "${LAKE_STAGE}/Data/P${i}.lean"
  done
  sed -e 's/IxCCTranslate\.Closure\.Data\([0-9][0-9]*\)/IxTranslateClosure.Data.P\1/g' \
      -e 's/IxCCTranslate\.Closure\./IxTranslateClosure./g' \
    "${WORKDIR}/src/IxCCTranslate/Closure/Data.lean" > "${LAKE_STAGE}/Data.lean"
  sed -e 's/IxCCTranslate\.Closure\./IxTranslateClosure./g' \
    "${WORKDIR}/src/IxCCTranslate/Closure/Hand.lean" > "${LAKE_STAGE}/Hand.lean"
  sed -e 's/IxCCTranslate\.Closure\./IxTranslateClosure./g' \
    "${WORKDIR}/src/IxCCAiur/Translate/All.lean" > "${LAKE_STAGE}/All.lean"
  sed -e 's/^import IxCCAiur\.Translate\.All$/import IxTranslateClosure.All/' \
    "${WORKDIR}/src/IxCCAiur/Translate/RootUse.lean" > "${LAKE_STAGE}/RootUse.lean"
  sed -e 's/IxCCTranslate\.Closure\./IxTranslateClosure./g' \
    "${WORKDIR}/src/IxCCAiur/Translate/CheckAll.lean" > "${LAKE_STAGE}/CheckAll.lean"
  echo "[lake] Building Lake target IxTranslateClosure (jobs=${JOBS})..."
  LAKE_JOBS="${JOBS}" lake -d "${REPO_ROOT}/IxCCAiur" build IxTranslateClosure
fi

test "${PASS}" = 1
