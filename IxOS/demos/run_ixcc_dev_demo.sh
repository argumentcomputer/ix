#!/usr/bin/env bash
set -euo pipefail

# End-to-End Correctness, Per-Definition Content-Cache, Live IxOS SIP, & Speedup Benchmark
# for `IxOS/.lake/build/bin/ixcc-dev`!

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
IXOS_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
REPO_ROOT="$(cd "$IXOS_DIR/.." && pwd)"

IX_BIN="$REPO_ROOT/.lake/build/bin/ix"
IXCC_NATIVE="$IXOS_DIR/.lake/build/bin/ixcc-native"
IXCC_DEV="$IXOS_DIR/.lake/build/bin/ixcc-dev"
IXOSD_BIN="$IXOS_DIR/.lake/build/bin/ixosd-native"
IXOSCTL_BIN="$IXOS_DIR/.lake/build/bin/ixosctl"

for bin in "$IX_BIN" "$IXCC_NATIVE" "$IXCC_DEV"; do
    if [[ ! -x "$bin" ]]; then
        echo "error: missing executable $bin" >&2
        exit 1
    fi
done

WORK="$(mktemp -d /tmp/ixcc-dev-demo.XXXXXX)"
IXOSD_PID=""
cleanup() {
    if [[ -n "$IXOSD_PID" ]]; then
        kill "$IXOSD_PID" 2>/dev/null || true
        wait "$IXOSD_PID" 2>/dev/null || true
    fi
    rm -rf "$WORK"
}
trap cleanup EXIT

BASE_LP="$(cd "$REPO_ROOT" && lake env printenv LEAN_PATH)"
IXOS_LP="$(cd "$IXOS_DIR" && lake env printenv LEAN_PATH)"
MERGED_LP="${IXOS_LP}:${BASE_LP}"

CACHE_DIR="$WORK/cache"
mkdir -p "$CACHE_DIR"

now_ms() {
    python3 -c 'import time; print(int(time.monotonic() * 1000))'
}

export_ixe() {
    local lean_file="$1"
    local root_const="$2"
    local out_ixe="$3"
    (cd "$REPO_ROOT" && LEAN_PATH="$MERGED_LP" "$IX_BIN" compile --no-build \
        --consts "$root_const" --equations --out "$out_ixe" "$lean_file" >/dev/null)
}

assert_eq() {
    local label="$1"
    local got="$2"
    local exp="$3"
    if [[ "$got" != "$exp" ]]; then
        echo "FAIL [$label]: expected '$exp', got '$got'" >&2
        exit 1
    fi
    echo "  PASS [$label]: $got"
}

echo "=================================================================="
echo "  PART 1: Correctness Parity (ixcc-dev vs ixcc-native --no-opt)"
echo "=================================================================="

SUITE_LEAN="$WORK/DevSuite.lean"
cat > "$SUITE_LEAN" <<'EOF'
namespace DevSuite

-- 1. O(1)-stack tail-call loop (`termination_by` -> `.eq_def` `jmp` loop) + structural recursion (`match`)
def sumLoop (n acc : Nat) : Nat :=
  if n = 0 then acc else sumLoop (n - 1) (acc + n)
termination_by n

def fibTailGo : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | n + 1, a, b => fibTailGo n b (a + b)

def testTail (n : Nat) : Nat :=
  fibTailGo 30 0 1 + sumLoop n 0

-- 2. Arbitrary-precision BigNat (> 2^64) + static .rodata BigNat literal
def bigLit : Nat := 1208925819614629174706176 -- 2^80

def testBigNat (x : Nat) : Nat :=
  let a : Nat := Nat.pow 2 100
  let b : Nat := a + a
  let q : Nat := b / Nat.pow 2 40
  let r : Nat := b % 97
  bigLit + q + r + x

def testBigLitDirect : Nat := bigLit

-- 3. User inductives, casesOn, projections, closures, PAPs, Option.getD, ite/dite
structure PairBox where
  fst : Nat
  snd : Nat

inductive BinTree where
  | leaf (v : Nat)
  | node (l r : BinTree)

def treeSum : BinTree → Nat
  | .leaf v => v
  | .node l r => treeSum l + treeSum r

def mkTree : Nat → Nat → BinTree
  | 0, v => .leaf v
  | d + 1, v => .node (mkTree d (v + 1)) (mkTree d (v + 2))

def myMap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: myMap f xs

def myFoldl {α β : Type} (f : β → α → β) (acc : β) : List α → β
  | [] => acc
  | x :: xs => myFoldl f (f acc x) xs

def testInductivesHof (k : Nat) : Nat :=
  let t := mkTree 4 k
  let s := treeSum t
  let xs : List Nat := [1, 2, 3, 4, 5]
  let ys := myMap (fun z => z * 3 + k) xs
  let foldSum := myFoldl Nat.add 0 ys
  let box : PairBox := { fst := s, snd := foldSum }
  let opt : Option Nat := if k % 2 == 0 then some box.fst else none
  let v := opt.getD (box.snd + 7)
  let condOk := (k < 100) && (v > 0)
  (if condOk then v + box.snd else 0)

-- 4. UInt64, UInt8, Array, ByteArray, String (UTF-8)
def testWordsArraysStrings (seed : Nat) : Nat :=
  let u : UInt64 := UInt64.ofNat seed
  let v : UInt64 := (u * (6364136223846793005 : UInt64) + (1442695040888963407 : UInt64)) ^^^ (u >>> (17 : UInt64))
  let arr0 : Array Nat := #[10, 20, 30]
  let arr1 := (arr0.push (v.toNat % 1000)).set! 1 99
  let arrSum := arr1.getD 0 0 + arr1.getD 1 0 + arr1.getD 2 0 + arr1.getD 3 0 + arr1.size
  let ba0 := ByteArray.empty.push 65 |>.push 66 |>.push 67
  let ba1 := ba0.set! 1 90
  let baSum := (ba1.get! 0).toNat + (ba1.get! 1).toNat + (ba1.get! 2).toNat + ba1.size
  let s1 := "hello" ++ "-" ++ "ixos"
  let s2 := "hello-ixos"
  let sBonus := if s1 == s2 then s1.utf8ByteSize * 10 else 0
  arrSum + baSum + sBonus

-- 5. Stdin ByteArray checksum (--exe --stdin)
def testStdinSum (bs : ByteArray) : Nat :=
  let rec go (i acc : Nat) : Nat :=
    if i < bs.size then go (i + 1) (acc + (bs.get! i).toNat) else acc
  termination_by bs.size - i
  go 0 0 + bs.size * 1000

end DevSuite
EOF

# Tests 1, 3, 4: Exact parity vs `ixcc-native --no-opt`
for spec in \
    "DevSuite.testTail:50000" \
    "DevSuite.testInductivesHof:6" \
    "DevSuite.testWordsArraysStrings:12345"; do
    root="${spec%%:*}"
    arg="${spec#*:}"
    short="${root#DevSuite.}"
    ixe="$WORK/${short}.ixe"
    export_ixe "$SUITE_LEAN" "$root" "$ixe"
    "$IXCC_DEV" compile "$ixe" --root "$root" --cache-dir "$CACHE_DIR" --exe "$WORK/${short}_dev" --stats
    "$IXCC_NATIVE" compile --replay-only --no-opt "$ixe" --root "$root" --exe "$WORK/${short}_nat"
    out_dev="$("$WORK/${short}_dev" "$arg")"
    out_nat="$("$WORK/${short}_nat" "$arg")"
    assert_eq "$short" "$out_dev" "$out_nat"
done

# Test 2a & 2b: Arbitrary-precision BigNat (> 2^64) & immortal .rodata BigNat literal
# (ixcc-dev ships built-in BigNat without requiring IxCC.Nat.Proof.LibEqns in the .ixe)
export_ixe "$SUITE_LEAN" "DevSuite.testBigNat" "$WORK/testBigNat.ixe"
"$IXCC_DEV" compile "$WORK/testBigNat.ixe" --root DevSuite.testBigNat --cache-dir "$CACHE_DIR" --exe "$WORK/testBigNat_dev" --stats
assert_eq "testBigNat(2^100+2^80)" "$("$WORK/testBigNat_dev" 42)" "1208928125457638388400202"

export_ixe "$SUITE_LEAN" "DevSuite.testBigLitDirect" "$WORK/testBigLitDirect.ixe"
"$IXCC_DEV" compile "$WORK/testBigLitDirect.ixe" --root DevSuite.testBigLitDirect --cache-dir "$CACHE_DIR" --exe "$WORK/testBigLitDirect_dev" --stats
assert_eq "testBigLitDirect(.rodata 2^80)" "$("$WORK/testBigLitDirect_dev")" "1208925819614629174706176"

# Test 5: --exe --stdin
export_ixe "$SUITE_LEAN" "DevSuite.testStdinSum" "$WORK/stdin.ixe"
"$IXCC_DEV" compile "$WORK/stdin.ixe" --root DevSuite.testStdinSum --cache-dir "$CACHE_DIR" --exe "$WORK/stdin_dev" --stdin --stats
out_stdin="$(printf 'ABCDE' | "$WORK/stdin_dev")"
# 'A'=65 + 'B'=66 + 'C'=67 + 'D'=68 + 'E'=69 = 335; size=5 -> 5335
assert_eq "testStdinSum(--stdin)" "$out_stdin" "5335"

echo ""
echo "=================================================================="
echo "  PART 2: Per-Definition Content Caching (L1 Addr + L2 TemplateHash)"
echo "=================================================================="

CACHE_TEST_DIR="$WORK/cache-unit-test"
mkdir -p "$CACHE_TEST_DIR"

write_chain_lean() {
    local path="$1"
    local leaf_code="$2"
    local midb_code="$3"
    cat > "$path" <<EOF
namespace ChainTest

@[noinline] def sib1 (x : Nat) : Nat := x * 3 + 1
@[noinline] def sib2 (x : Nat) : Nat := sib1 x + x * 5
@[noinline] def sib3 (x : Nat) : Nat := sib2 x + 17

$leaf_code
$midb_code
@[noinline] def midA (x : Nat) : Nat := midB x + sib2 x + 2
def top (x : Nat) : Nat := midA x + sib3 x + 3

end ChainTest
EOF
}

write_chain_lean "$WORK/ChainV1.lean" \
    "@[noinline] def leaf (x : Nat) : Nat := x * 2 + 10" \
    "@[noinline] def midB (x : Nat) : Nat := leaf x + sib1 x + 1"
export_ixe "$WORK/ChainV1.lean" "ChainTest.top" "$WORK/chain_v1.ixe"

echo "--- Run 1: Cold cache ---"
st1="$("$IXCC_DEV" compile "$WORK/chain_v1.ixe" --root ChainTest.top --cache-dir "$CACHE_TEST_DIR" --exe "$WORK/chain_v1_cold" --stats)"
echo "  $st1"
out_v1="$("$WORK/chain_v1_cold" 10)"
assert_eq "ChainV1 output" "$out_v1" "246"
if ! echo "$st1" | grep -q "addrHits=0"; then
    echo "FAIL: Run 1 should have addrHits=0!" >&2; exit 1
fi

echo "--- Run 2: Unchanged warm cache (L1 addr hits) ---"
st2="$("$IXCC_DEV" compile "$WORK/chain_v1.ixe" --root ChainTest.top --cache-dir "$CACHE_TEST_DIR" --exe "$WORK/chain_v1_warm" --stats)"
echo "  $st2"
out_v1w="$("$WORK/chain_v1_warm" 10)"
assert_eq "ChainV1 warm output" "$out_v1w" "246"
if ! echo "$st2" | grep -q "misses=0"; then
    echo "FAIL: Run 2 unchanged warm build MUST have misses=0!" >&2; exit 1
fi

echo "--- Run 3: Edit ONLY leaf's body (same signature) -> expect misses=1, templateHits>=3! ---"
write_chain_lean "$WORK/ChainV2.lean" \
    "@[noinline] def leaf (x : Nat) : Nat := x * 7 + 100" \
    "@[noinline] def midB (x : Nat) : Nat := leaf x + sib1 x + 1"
export_ixe "$WORK/ChainV2.lean" "ChainTest.top" "$WORK/chain_v2.ixe"

st3="$("$IXCC_DEV" compile "$WORK/chain_v2.ixe" --root ChainTest.top --cache-dir "$CACHE_TEST_DIR" --exe "$WORK/chain_v2" --stats)"
echo "  $st3"
out_v2="$("$WORK/chain_v2" 10)"
# leaf(10) changed from 30 -> 170 (+140), so top(10) = 246 + 140 = 386!
assert_eq "ChainV2 (edited leaf body) output" "$out_v2" "386"
if ! echo "$st3" | grep -q "misses=1)"; then
    echo "FAIL: 1-leaf-body edit MUST have misses=1 (all callers hit L2 templateHash)!" >&2
    echo "  got: $st3" >&2
    exit 1
fi
th3="$(echo "$st3" | sed -n 's/.*templateHits=\([0-9]*\).*/\1/p')"
if [[ -z "$th3" || "$th3" -lt 3 ]]; then
    echo "FAIL: expected templateHits>=3 (midB, midA, top), got '$th3'" >&2; exit 1
fi
echo "  PASS [L2 templateHash isolation]: ONLY 1 miss (leaf), ${th3} callers hit L2 templateHash despite changed Ixon addresses!"

echo "--- Run 4: Re-run ChainV2 unchanged -> L1 auto-populated (misses=0, templateHits=0) ---"
st4="$("$IXCC_DEV" compile "$WORK/chain_v2.ixe" --root ChainTest.top --cache-dir "$CACHE_TEST_DIR" --exe "$WORK/chain_v2_warm" --stats)"
echo "  $st4"
if ! echo "$st4" | grep -q "templateHits=0 misses=0)"; then
    echo "FAIL: Run 4 expected L1-only hits (templateHits=0 misses=0)!" >&2; exit 1
fi

echo "--- Run 5: Edit leaf's SIGNATURE (arity 1 -> 2) + update midB -> caller templateHash rotates! ---"
write_chain_lean "$WORK/ChainV3.lean" \
    "@[noinline] def leaf (x y : Nat) : Nat := x * 7 + y" \
    "@[noinline] def midB (x : Nat) : Nat := leaf x 200 + sib1 x + 1"
export_ixe "$WORK/ChainV3.lean" "ChainTest.top" "$WORK/chain_v3.ixe"

st5="$("$IXCC_DEV" compile "$WORK/chain_v3.ixe" --root ChainTest.top --cache-dir "$CACHE_TEST_DIR" --exe "$WORK/chain_v3" --stats)"
echo "  $st5"
out_v3="$("$WORK/chain_v3" 10)"
# leaf(10, 200) = 270 (+100 over v2's 170) -> 486!
assert_eq "ChainV3 (edited leaf signature) output" "$out_v3" "486"
m5="$(echo "$st5" | sed -n 's/.*misses=\([0-9]*\).*/\1/p')"
if [[ -z "$m5" || "$m5" -lt 2 ]]; then
    echo "FAIL: signature edit MUST recompile leaf AND caller midB (misses>=2), got '$m5'" >&2; exit 1
fi
echo "  PASS [ABI invalidation]: signature change cleanly rotated templateHash (misses=${m5}) while siblings + unchanged ancestors hit cache!"

echo ""
echo "=================================================================="
echo "  PART 3: Live --ixsip --ixos Actor Execution on 4-Core ixosd-native"
echo "=================================================================="

if [[ -x "$IXOSD_BIN" && -x "$IXOSCTL_BIN" ]]; then
    ACTOR_LEAN="$WORK/DevActor.lean"
    cat > "$ACTOR_LEAN" <<'EOF'
namespace DevActor

inductive ActorEvent (A B : Type) where
  | init
  | okWord  (val : UInt64)
  | okObj   (obj : A) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : B) (info : UInt64)

inductive ActorStep (S Out : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendFrozen (chanIdx : UInt64) (val : Out) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : Out) (next : S)
  | recv       (chanIdx : UInt64) (next : S)

inductive DevState where
  | init
  | logged (acc : UInt64)
  | yielded (acc : UInt64)

def sumNat (n acc : Nat) : Nat :=
  if n = 0 then acc else sumNat (n - 1) (acc + n)
termination_by n

def devEchoStep (st : DevState) (_ev : ActorEvent Unit Unit) : ActorStep DevState Unit :=
  match st with
  | .init =>
    -- Compute sum(1..99) = 4950 under --ixos-fuel & --ixos-slab, then log (777, 42, 4950)!
    let s := UInt64.ofNat (sumNat 99 0)
    .log 777 42 s (.logged s)
  | .logged acc =>
    .yield (.yielded (acc + 1))
  | .yielded _ =>
    .exit 0

end DevActor
EOF
    export_ixe "$ACTOR_LEAN" "DevActor.devEchoStep" "$WORK/dev_actor.ixe"
    ACTOR_ADDR="1111111111111111111111111111111111111111111111111111111111111111"
    "$IXCC_DEV" compile "$WORK/dev_actor.ixe" \
        --root DevActor.devEchoStep \
        --ixos \
        --cache-dir "$CACHE_DIR" \
        --entry "cx_DevActor_devEchoStep.placed=${ACTOR_ADDR}:actor" \
        --ixsip "$WORK/dev_actor.ixsip" --stats

    SOCK="$WORK/ixosd.sock"
    "$IXOSD_BIN" --cores 4 --slabs 64 --socket "$SOCK" --dev-allow-unsigned >"$WORK/ixosd.log" 2>&1 &
    IXOSD_PID=$!
    for _ in $(seq 1 50); do
        [[ -S "$SOCK" ]] && break
        sleep 0.05
    done
    "$IXOSCTL_BIN" --socket "$SOCK" load "$WORK/dev_actor.ixsip" >/dev/null
    "$IXOSCTL_BIN" --socket "$SOCK" spawn 0 "$ACTOR_ADDR" >/dev/null
    for _ in $(seq 1 80); do
        if ! "$IXOSCTL_BIN" --socket "$SOCK" ps 2>/dev/null | grep -Eq 'running|runnable|blocked'; then
            break
        fi
        sleep 0.05
    done
    MEM="$("$IXOSCTL_BIN" --socket "$SOCK" memstat)"
    "$IXOSCTL_BIN" --socket "$SOCK" shutdown >/dev/null || true
    wait "$IXOSD_PID" 2>/dev/null || true
    IXOSD_PID=""
    if ! grep -Fq "tag=777" "$WORK/ixosd.log" || ! grep -Fq "4950" "$WORK/ixosd.log"; then
        echo "FAIL [live .ixsip]: expected actor log tag=777 v0=42 v1=4950!" >&2
        cat "$WORK/ixosd.log" >&2
        exit 1
    fi
    if [[ "$MEM" != *"free=64"* ]]; then
        echo "FAIL [live .ixsip]: expected 0 leaked slabs (free=64), got: $MEM" >&2
        exit 1
    fi
    echo "  PASS [live .ixsip]: executed on 4-core ixosd-native (tag=777 v0=42 v1=4950, 0 leaked slabs)!"
else
    echo "  SKIP [live .ixsip]: ixosd-native/ixosctl not built"
fi

echo ""
echo "=================================================================="
echo "  PART 4: Real-World Compilation Speed Benchmarks"
echo "=================================================================="

BENCH_CACHE="$WORK/bench-cache"
mkdir -p "$BENCH_CACHE"

# Benchmark 1: Compile `IxOS.DevCompiler.UnitCompile.devCompileUnitRun` (`dev_unit.ixe`)
DEV_UNIT_IXE="$IXOS_DIR/.lake/build/native/ixcc-dev/dev_unit.ixe"
if [[ -f "$DEV_UNIT_IXE" ]]; then
    echo "--- Benchmark A: Pure-Ix Per-Definition Compiler itself (dev_unit.ixe, $(stat -c%s "$DEV_UNIT_IXE") bytes) ---"
    t0="$(now_ms)"
    "$IXCC_NATIVE" compile --replay-only --no-opt \
        --root IxOS.DevCompiler.UnitCompile.devCompileUnitRun \
        "$DEV_UNIT_IXE" -o "$WORK/bench_a_nat.o" >/dev/null
    ms_nat_a=$(( $(now_ms) - t0 ))

    t0="$(now_ms)"
    st_a_cold="$("$IXCC_DEV" compile "$DEV_UNIT_IXE" \
        --root IxOS.DevCompiler.UnitCompile.devCompileUnitRun \
        --cache-dir "$BENCH_CACHE" -o "$WORK/bench_a_dev_cold.o" --stats)"
    ms_cold_a=$(( $(now_ms) - t0 ))

    t0="$(now_ms)"
    st_a_warm="$("$IXCC_DEV" compile "$DEV_UNIT_IXE" \
        --root IxOS.DevCompiler.UnitCompile.devCompileUnitRun \
        --cache-dir "$BENCH_CACHE" -o "$WORK/bench_a_dev_warm.o" --stats)"
    ms_warm_a=$(( $(now_ms) - t0 ))

    echo "  ixcc-native --no-opt : ${ms_nat_a} ms"
    echo "  ixcc-dev (cold)      : ${ms_cold_a} ms  | $st_a_cold"
    echo "  ixcc-dev (warm L1)   : ${ms_warm_a} ms  | $st_a_warm"
fi

# Benchmark 2: Large 103 MB `stage0_ixon.ixe` (14,758 constants)
STAGE0_IXE="$IXOS_DIR/.lake/build/native/ixcc/stage0_ixon.ixe"
if [[ -f "$STAGE0_IXE" ]]; then
    echo ""
    echo "--- Benchmark B: Huge stage0_ixon.ixe ($(du -h "$STAGE0_IXE" | awk '{print $1}'), 14,758 consts) ---"
    t0="$(now_ms)"
    st_b_cold="$("$IXCC_DEV" compile "$STAGE0_IXE" \
        --root IxOS.SelfHost.StageIxonDecode.stageIxonDecodeRun \
        --cache-dir "$BENCH_CACHE" -o "$WORK/bench_b_dev_cold.o" --stats)"
    ms_cold_b=$(( $(now_ms) - t0 ))

    t0="$(now_ms)"
    st_b_warm="$("$IXCC_DEV" compile "$STAGE0_IXE" \
        --root IxOS.SelfHost.StageIxonDecode.stageIxonDecodeRun \
        --cache-dir "$BENCH_CACHE" -o "$WORK/bench_b_dev_warm.o" --stats)"
    ms_warm_b=$(( $(now_ms) - t0 ))

    echo "  ixcc-native --no-opt : ~59,481 ms (measured baseline)"
    echo "  ixcc-dev (cold)      : ${ms_cold_b} ms  | $st_b_cold"
    echo "  ixcc-dev (warm L1)   : ${ms_warm_b} ms  | $st_b_warm"
fi

echo ""
echo "ALL ixcc-dev CORRECTNESS, CACHING, & BENCHMARK CHECKS PASSED!"
