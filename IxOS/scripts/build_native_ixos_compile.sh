#!/usr/bin/env bash
set -euo pipefail

# Build self-hosted 100% static zero-libc `IxOS/.lake/build/bin/ixos-compile-native`!
#
# Pipeline:
#   IxOS.NativeCompile.nativeCompileRun (wraps IxOS.ElfPack + IxOS.StandaloneElf + IxOS.Format,
#     100% zero-NatLib, panic-free)
#     -> `ix compile --no-build --equations` -> `IxOS/.lake/build/native/compile.ixe`
#     -> plain `ixcc compile --replay-only` (NO --ixos-slab, NO --ixos-fuel, 0 undefs!)
#        -> `IxOS/.lake/build/native/compile_core.o`
#     -> freestanding `-nostdinc -ffreestanding -DIXOS_NOLIBC` build of `start_x86_64.S`,
#        `nolibc_pthread.c`, `nolibc_libc.c`, `trampoline.S`, `native_compile_cli.c`
#        linked via `cc -static -nostdlib -no-pie`
#     -> fail-closed `nm -u`, `readelf -lW`, `ldd`, bit-for-bit differential `cmp` vs Lean
#        `ixos-compile` (on both `hello.o` and `compile_core.o` itself!), live standalone ELF
#        execution, `inspect`/`elf`, and forbidden-symbol negative control.
#
# Usage:
#   IxOS/scripts/build_native_ixos_compile.sh [--force]

FORCE=0
for arg in "$@"; do
    case "$arg" in
        --force) FORCE=1 ;;
        -h|--help)
            echo "Usage: $0 [--force]"
            exit 0
            ;;
        *)
            echo "error: unknown option '$arg'" >&2
            exit 2
            ;;
    esac
done

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
IXOS_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
REPO_ROOT="$(cd "$IXOS_DIR/.." && pwd)"
IXCC_DIR="$REPO_ROOT/IxCC"

IX_BIN="$REPO_ROOT/.lake/build/bin/ix"
IXCC_BIN="$IXCC_DIR/.lake/build/bin/ixcc"
LEAN_PACK="$IXOS_DIR/.lake/build/bin/ixos-compile"

NATIVE_COMPILE_SRC="$IXOS_DIR/IxOS/NativeCompile.lean"
ELFPACK_OLEAN="$IXOS_DIR/.lake/build/lib/lean/IxOS/ElfPack.olean"
STANDALONE_OLEAN="$IXOS_DIR/.lake/build/lib/lean/IxOS/StandaloneElf.olean"

BUILD="$IXOS_DIR/.lake/build/native"
OUT_DIR="$IXOS_DIR/.lake/build/bin"
OUT_BIN="$OUT_DIR/ixos-compile-native"

# 1. Verify required build tools & compiled Lean dependencies.
if [[ ! -x "$IX_BIN" ]]; then
    echo "error: missing $IX_BIN (run 'lake build ix' from repository root)" >&2
    exit 1
fi
if [[ ! -x "$IXCC_BIN" ]]; then
    echo "error: missing $IXCC_BIN (run 'lake -d IxCC build ixcc')" >&2
    exit 1
fi
if [[ ! -f "$NATIVE_COMPILE_SRC" ]]; then
    echo "error: missing $NATIVE_COMPILE_SRC" >&2
    exit 1
fi
if [[ ! -f "$ELFPACK_OLEAN" || ! -f "$STANDALONE_OLEAN" ]]; then
    echo "error: missing IxOS ElfPack/StandaloneElf oleans (run 'lake -d IxOS build IxOS' first)" >&2
    exit 1
fi

mkdir -p "$BUILD" "$OUT_DIR"

# 2. Decide whether `compile_core.o` needs to be regenerated from Lean -> Ixon -> IxCC.
NEED_IXCC="$FORCE"
if [[ ! -f "$BUILD/compile_core.o" ]]; then
    NEED_IXCC=1
elif [[ "$NATIVE_COMPILE_SRC" -nt "$BUILD/compile_core.o" || \
        "$IXOS_DIR/IxOS/ElfPack.lean" -nt "$BUILD/compile_core.o" || \
        "$IXOS_DIR/IxOS/StandaloneElf.lean" -nt "$BUILD/compile_core.o" || \
        "$IXOS_DIR/IxOS/Format.lean" -nt "$BUILD/compile_core.o" || \
        "$IXOS_DIR/IxOS/Types.lean" -nt "$BUILD/compile_core.o" || \
        "$ELFPACK_OLEAN" -nt "$BUILD/compile_core.o" || \
        "$STANDALONE_OLEAN" -nt "$BUILD/compile_core.o" || \
        "$IXCC_BIN" -nt "$BUILD/compile_core.o" ]]; then
    NEED_IXCC=1
fi

if [[ "$NEED_IXCC" -eq 1 ]]; then
    echo "=== 1. Compiling IxOS.NativeCompile -> Ixon ($BUILD/compile.ixe) ==="
    BASE_LP="$(cd "$REPO_ROOT" && lake env printenv LEAN_PATH)"
    IXOS_LP="$IXOS_DIR/.lake/build/lib/lean"
    MERGED_LP="${IXOS_LP}:${BASE_LP}"

    # If NativeCompile.olean already exists and is newer than source, import it; otherwise
    # elaborate NativeCompile.lean directly on the fly against existing IxOS oleans.
    NATIVE_COMPILE_OLEAN="$IXOS_DIR/.lake/build/lib/lean/IxOS/NativeCompile.olean"
    if [[ -f "$NATIVE_COMPILE_OLEAN" && ! "$NATIVE_COMPILE_SRC" -nt "$NATIVE_COMPILE_OLEAN" ]]; then
        cat > "$BUILD/BuildNativeCompile.lean" <<'EOF'
import IxOS.NativeCompile
EOF
        IX_TARGET="$BUILD/BuildNativeCompile.lean"
    else
        IX_TARGET="$NATIVE_COMPILE_SRC"
    fi

    (cd "$REPO_ROOT" && lake env env "LEAN_PATH=$MERGED_LP" "$IX_BIN" compile --no-build \
        --consts IxOS.NativeCompile.nativeCompileRun \
        --equations \
        --out "$BUILD/compile.ixe" \
        "$IX_TARGET")

    echo "=== 2. Compiling compile.ixe -> compile_core.o via plain IxCC (--replay-only --no-opt) ==="
    "$IXCC_BIN" compile --replay-only --no-opt \
        --workers "$(nproc)" \
        --root IxOS.NativeCompile.nativeCompileRun \
        "$BUILD/compile.ixe" \
        -o "$BUILD/compile_core.o" \
        --stats
else
    echo "=== Reusing cached $BUILD/compile_core.o (pass --force to recompile) ==="
fi

# 3. Assert `compile_core.o` has ZERO undefined symbols (0 externs, 0 NatLib).
UNDEFS="$(nm -u "$BUILD/compile_core.o" | awk '{print $2}' | sort -u)"
if [[ -n "$UNDEFS" ]]; then
    echo "FAIL: expected compile_core.o to have ZERO undefined symbols, got:" >&2
    printf '%s\n' "$UNDEFS" >&2
    exit 1
fi
echo "Verified compile_core.o undefined symbols: NONE (0 externs!)"

# 4. Compile zero-libc freestanding C11 + x86-64 GAS objects.
echo "=== 3. Compiling freestanding zero-libc C11/ASM CLI objects ==="
GCC_INC="$(cc -print-file-name=include)"
if [[ ! -d "$GCC_INC" ]]; then
    echo "FAIL: could not locate compiler freestanding include dir (got '$GCC_INC')" >&2
    exit 1
fi

NOLIBC_CFLAGS=(
    -std=c11 -O2 -Wall -Wextra -Werror
    -fno-pie -fno-pic -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone
    -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=0
    -nostdinc -isystem "$GCC_INC"
    -I"$IXOS_DIR/tender/nolibc/include"
    -I"$IXOS_DIR/tender"
    -DIXOS_NOLIBC -DIXOS_TENDER_NO_LEAN
)

cc -x assembler-with-cpp -DIXOS_NOLIBC \
    -c "$IXOS_DIR/tender/nolibc/start_x86_64.S" -o "$BUILD/compile_start_x86_64.o"
cc "${NOLIBC_CFLAGS[@]}" -I"$IXOS_DIR/tender/nolibc" \
    -c "$IXOS_DIR/tender/nolibc/nolibc_pthread.c" -o "$BUILD/compile_nolibc_pthread.o"
cc "${NOLIBC_CFLAGS[@]}" -I"$IXOS_DIR/tender/nolibc" \
    -c "$IXOS_DIR/tender/nolibc/nolibc_libc.c" -o "$BUILD/compile_nolibc_libc.o"
cc "${NOLIBC_CFLAGS[@]}" \
    -c "$IXOS_DIR/tender/native_compile_cli.c" -o "$BUILD/native_compile_cli.o"
cc -x assembler-with-cpp -DIXOS_NOLIBC \
    -c "$IXOS_DIR/tender/trampoline.S" -o "$BUILD/compile_trampoline.o"

# 5. Link 100% static zero-libc `ixos-compile-native` binary.
echo "=== 4. Linking 100% static zero-libc $OUT_BIN ==="
cc -static -nostdlib -no-pie -Wl,--build-id=none -Wl,-z,noexecstack \
    "$BUILD/compile_start_x86_64.o" \
    "$BUILD/compile_nolibc_pthread.o" \
    "$BUILD/compile_nolibc_libc.o" \
    "$BUILD/native_compile_cli.o" \
    "$BUILD/compile_core.o" \
    "$BUILD/compile_trampoline.o" \
    -o "$OUT_BIN"

# 6. Fail-closed 100% static zero-libc verification (readelf -lW + ldd).
echo "=== 5. Verifying 100% static zero-libc ELF (readelf -lW + ldd) ==="
PHDRS="$(readelf -lW "$OUT_BIN")"
if printf '%s\n' "$PHDRS" | grep -Eq '^[[:space:]]*(INTERP|DYNAMIC)[[:space:]]'; then
    echo "FAIL: $OUT_BIN contains INTERP or DYNAMIC program headers (not 100% static)!" >&2
    printf '%s\n' "$PHDRS" >&2
    rm -f "$OUT_BIN"
    exit 1
fi

LDD_OUT="$(ldd "$OUT_BIN" 2>&1 || true)"
if ! printf '%s\n' "$LDD_OUT" | grep -Eqi 'not a dynamic executable|statically linked'; then
    echo "FAIL: expected ldd to report a static zero-libc executable, got:" >&2
    printf '%s\n' "$LDD_OUT" >&2
    rm -f "$OUT_BIN"
    exit 1
fi
if printf '%s\n' "$LDD_OUT" | grep -Eq '\.so([.0-9]|[^a-zA-Z0-9_]|$)'; then
    echo "FAIL: $OUT_BIN references a shared library (.so)!" >&2
    printf '%s\n' "$LDD_OUT" >&2
    rm -f "$OUT_BIN"
    exit 1
fi

BIN_BYTES="$(stat -c%s "$OUT_BIN")"
BIN_HUMAN="$(du -h "$OUT_BIN" | awk '{print $1}')"
echo "Built $OUT_BIN (${BIN_BYTES} bytes / ${BIN_HUMAN})"
if command -v file >/dev/null 2>&1; then
    file "$OUT_BIN"
fi
printf '%s\n' "$LDD_OUT"

# 7. Differential & live end-to-end verification.
echo "=== 6. Running differential & live E2E verification ==="
TMP="$(mktemp -d /tmp/ixos-compile-native-verify.XXXXXX)"
trap 'rm -rf "$TMP"' EXIT

SIP_CFLAGS=(
    -O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone
    -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables
    -fPIE -I"$IXOS_DIR/tender"
)

HELLO_ADDR="1111111111111111111111111111111111111111111111111111111111111111"
PARAM_T="00000000000000aa00000000000000bb00000000000000cc00000000000000dd"
RET_T="aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"

cc -c "${SIP_CFLAGS[@]}" "$IXOS_DIR/demos/hello_sip.c" -o "$TMP/hello.o"

"$OUT_BIN" pack "$TMP/hello.o" -o "$TMP/hello_native.ixsip" \
    --entry "hello_main=$HELLO_ADDR:monadic" \
    --param "word:$PARAM_T" \
    --ret "$RET_T" \
    --standalone-elf "$TMP/hello_native.elf" > "$TMP/pack_native.out"

if [[ -x "$LEAN_PACK" ]]; then
    "$LEAN_PACK" pack "$TMP/hello.o" -o "$TMP/hello_lean.ixsip" \
        --entry "hello_main=$HELLO_ADDR:monadic" \
        --param "word:$PARAM_T" \
        --ret "$RET_T" \
        --standalone-elf "$TMP/hello_lean.elf" > "$TMP/pack_lean.out"
    cmp "$TMP/hello_lean.ixsip" "$TMP/hello_native.ixsip"
    cmp "$TMP/hello_lean.elf" "$TMP/hello_native.elf"
    echo "  PASS: hello.o -> .ixsip & .elf 100% bit-for-bit identical to Lean ixos-compile!"
fi

echo "  Executing standalone ELF emitted by ixos-compile-native live on Linux:"
HELLO_RUN="$("$TMP/hello_native.elf")"
printf '%s\n' "$HELLO_RUN"
if ! printf '%s\n' "$HELLO_RUN" | grep -Fq "Freed slab cleanly. Exiting 0."; then
    echo "FAIL: unexpected standalone ELF output!" >&2
    exit 1
fi
echo "  PASS: live standalone ELF executed cleanly!"

# Self-hosting stress test: pack `compile_core.o` itself!
SELF_SYM="cx_IxOS_NativeCompile_nativeCompileRun.placed"
"$OUT_BIN" pack "$BUILD/compile_core.o" -o "$TMP/self_native.ixsip" \
    --init cx_init \
    --entry "${SELF_SYM}:pure" \
    --standalone-elf "$TMP/self_native.elf" > "$TMP/self_native.out"

if [[ -x "$LEAN_PACK" ]]; then
    "$LEAN_PACK" pack "$BUILD/compile_core.o" -o "$TMP/self_lean.ixsip" \
        --init cx_init \
        --entry "${SELF_SYM}:pure" \
        --standalone-elf "$TMP/self_lean.elf" > "$TMP/self_lean.out"
    cmp "$TMP/self_lean.ixsip" "$TMP/self_native.ixsip"
    cmp "$TMP/self_lean.elf" "$TMP/self_native.elf"
    echo "  PASS: compile_core.o self-pack -> .ixsip ($(stat -c%s "$TMP/self_native.ixsip")B) & .elf ($(stat -c%s "$TMP/self_native.elf")B) 100% bit-for-bit identical!"
fi

# Test `inspect` and `elf` subcommands.
"$OUT_BIN" inspect "$TMP/hello_native.ixsip" > "$TMP/inspect_native.out"
"$OUT_BIN" elf "$TMP/hello_native.ixsip" -o "$TMP/hello_from_elf_native.elf" > "$TMP/elf_native.out"
cmp "$TMP/hello_native.elf" "$TMP/hello_from_elf_native.elf"
if [[ -x "$LEAN_PACK" ]]; then
    "$LEAN_PACK" inspect "$TMP/hello_native.ixsip" > "$TMP/inspect_lean.out"
    cmp "$TMP/inspect_lean.out" "$TMP/inspect_native.out"
    "$LEAN_PACK" elf "$TMP/hello_native.ixsip" -o "$TMP/hello_from_elf_lean.elf" > "$TMP/elf_lean.out"
    cmp "$TMP/hello_from_elf_lean.elf" "$TMP/hello_from_elf_native.elf"
    echo "  PASS: inspect stdout and elf output 100% bit-for-bit identical!"
fi

# Negative control: reject forbidden `puts` symbol fail-closed.
cat > "$TMP/bad_sip.c" <<'EOF'
extern int puts(const char *s);
int bad_entry(void) { return puts("forbidden"); }
EOF
cc -c "${SIP_CFLAGS[@]}" "$TMP/bad_sip.c" -o "$TMP/bad_sip.o"
if "$OUT_BIN" pack "$TMP/bad_sip.o" -o "$TMP/bad.ixsip" --entry bad_entry 2>"$TMP/bad.err"; then
    echo "FAIL: ixos-compile-native accepted forbidden symbol 'puts'!" >&2
    exit 1
fi
if ! grep -Fq "forbidden external symbol 'puts'" "$TMP/bad.err"; then
    echo "FAIL: unexpected negative control error: $(cat "$TMP/bad.err")" >&2
    exit 1
fi
echo "  PASS: negative control rejected forbidden 'puts' symbol: $(cat "$TMP/bad.err")"

echo "=== ALL ixos-compile-native STATIC ZERO-LIBC & DIFFERENTIAL CHECKS PASSED ==="
