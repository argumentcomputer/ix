#!/usr/bin/env bash
set -euo pipefail

OUT_TSV="${1:-/tmp/mt-benches/results/head_8e35_full.tsv}"
REPS="${2:-3}"
MEASURE=/tmp/mt-benches/bin/mt_measure

ln -sfn /tmp/mt-benches/ixcc-mt-8e35 /tmp/mt-benches/bin/ixcc-mt

COMPILERS=(ixcc-mt clang gcc rust ocaml lean)
THREADS=(1 2 4 8 12 24)
BENCH_NAMES=(mt_binarytrees mt_nqueens mt_chacha20 mt_blake3 mt_prime_count mt_mandelbrot)
declare -A BENCH_ARGS=(
  [mt_binarytrees]="${MT_BT_N:-21}"
  [mt_nqueens]="${MT_NQ_N:-14}"
  [mt_chacha20]="${MT_CC_N:-1024}"
  [mt_blake3]="${MT_B3_N:-1024}"
  [mt_prime_count]="${MT_PC_N:-20000000}"
  [mt_mandelbrot]="${MT_MB_N:-4096}"
)

mkdir -p "$(dirname "$OUT_TSV")"
printf "bench\targ\tcompiler\tthreads\trep\twall_ms\tuser_ms\tsys_ms\trss_kb\tout\n" > "$OUT_TSV"

for bench in "${BENCH_NAMES[@]}"; do
  arg="${BENCH_ARGS[$bench]}"
  oracle=""
  runs=0
  for rep in $(seq 1 "$REPS"); do
    for t in "${THREADS[@]}"; do
      for comp in "${COMPILERS[@]}"; do
        bin="/tmp/mt-benches/bin/${comp}/${bench}"
        if [ ! -x "$bin" ]; then
          continue
        fi
        line=$("$MEASURE" "$bin" "$t" "$arg")
        exit_code=$(echo "$line" | sed -n 's/.*exit=\([^ ]*\).*/\1/p')
        wall_ms=$(echo "$line" | sed -n 's/.*wall_ms=\([^ ]*\).*/\1/p')
        user_ms=$(echo "$line" | sed -n 's/.*user_ms=\([^ ]*\).*/\1/p')
        sys_ms=$(echo "$line" | sed -n 's/.*sys_ms=\([^ ]*\).*/\1/p')
        rss_kb=$(echo "$line" | sed -n 's/.*rss_kb=\([^ ]*\).*/\1/p')
        out=$(echo "$line" | sed -n 's/.*out=\(.*\)/\1/p')
        if [ "$exit_code" != "0" ]; then
          echo "ERROR: $bench $comp T=$t rep=$rep exit=$exit_code line=$line" >&2
          exit 1
        fi
        if [ -z "$oracle" ]; then
          oracle="$out"
        elif [ "$out" != "$oracle" ]; then
          echo "PARITY MISMATCH: $bench $comp T=$t arg=$arg got=$out expected=$oracle" >&2
          exit 1
        fi
        printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n" \
          "$bench" "$arg" "$comp" "$t" "$rep" "$wall_ms" "$user_ms" "$sys_ms" "$rss_kb" "$out" >> "$OUT_TSV"
        runs=$((runs + 1))
      done
    done
    echo "[REP $rep/$REPS] $bench (N=$arg, oracle=$oracle)" >&2
  done
  echo "[DONE] $bench (N=$arg, oracle=$oracle, $runs/$runs runs parity-verified!)" >&2
done
