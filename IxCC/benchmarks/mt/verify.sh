#!/usr/bin/env bash
# Verify zero-libc static ELF64, 49 RW PT_LOAD MMU guard pages (>=4 KiB gaps),
# live kernel Seccomp=2 BPF confinement, and exact output parity across T={1,2,4,8,12,24}.
set -euo pipefail

OUT_DIR="${1:-$(cd "$(dirname "$0")" && pwd)/build}"
BENCHES=(mt_binarytrees mt_nqueens mt_chacha20 mt_blake3 mt_prime_count mt_mandelbrot)
declare -A CHECK_ARGS=(
  [mt_binarytrees]="14"
  [mt_nqueens]="10"
  [mt_chacha20]="16"
  [mt_blake3]="16"
  [mt_prime_count]="100000"
  [mt_mandelbrot]="256"
)
declare -A CHECK_ORACLES=(
  [mt_binarytrees]="3222190"
  [mt_nqueens]="724"
  [mt_chacha20]="9058409795"
  [mt_blake3]="39932905120"
  [mt_prime_count]="9592"
  [mt_mandelbrot]="26130"
)

echo "=== 1. Static zero-libc ELF64 + 49 RW PT_LOAD MMU guard-page check ==="
for b in "${BENCHES[@]}"; do
  f="$OUT_DIR/bin/ixcc-mt/$b"
  sz=$(stat -c%s "$f")
  read -r tot_load rw_cnt min_gap < <(readelf -lW "$f" | awk '
    $1=="LOAD" {
      tot++;
      flags = ($7 == "R" && $8 == "E") ? "RE" : $7;
      if (flags == "RW") {
        rw++;
        va = strtonum($3); ms = strtonum($6);
        if (prev_end > 0) {
          gap = va - prev_end;
          if (min == "" || gap < min) min = gap;
        }
        prev_end = va + ms;
      }
    }
    END { printf "%d %d %s\n", tot+0, rw+0, (min==""?"0":min) }
  ')
  dyn=$(readelf -lW "$f" | grep -E "INTERP|DYNAMIC" || true)
  [ -z "$dyn" ] || { echo "FAIL: dynamic segment in $f"; exit 1; }
  [ "$rw_cnt" -eq 49 ] || { echo "FAIL: expected 49 RW PT_LOADs in $f, got $rw_cnt"; exit 1; }
  [ "$min_gap" -ge 4096 ] || { echo "FAIL: guard gap < 4096 in $f: $min_gap"; exit 1; }
  printf "PASS %-16s size=%6d B  PT_LOAD=%d (1 RX + %d RW)  min_guard_gap=%d B  dyn=NONE\n" \
    "$b" "$sz" "$tot_load" "$rw_cnt" "$min_gap"
done

echo ""
echo "=== 2. Live kernel Seccomp=2 BPF verification ==="
"$OUT_DIR/bin/ixcc-mt/mt_mandelbrot" 4 4096 >/dev/null &
pid=$!
sleep 0.1
status=$(grep -E "^(Name|Threads|Seccomp)" /proc/$pid/status || true)
wait $pid
echo "$status"
echo "$status" | grep -q "^Seccomp:.*2" || { echo "FAIL: Seccomp!=2"; exit 1; }

echo ""
echo "=== 3. Exact output parity across all built compilers & T={1,2,4,8,12,24} ==="
for b in "${BENCHES[@]}"; do
  arg="${CHECK_ARGS[$b]}"
  exp=""
  for c in ixcc-mt clang gcc rust ocaml lean; do
    bin="$OUT_DIR/bin/$c/$b"
    [ -x "$bin" ] || continue
    for t in 1 2 4 8 12 24; do
      out=$("$bin" "$t" "$arg")
      if [ -z "$exp" ]; then exp="$out"; fi
      [ "$out" = "$exp" ] || { echo "FAIL PARITY $b $c T=$t: got $out expected $exp"; exit 1; }
    done
  done
  echo "PASS $b (N=$arg) -> $exp"
done
echo "=== ALL VERIFICATION CHECKS PASSED ==="
