#!/usr/bin/env bash
set -euo pipefail
TSV="${1:?usage: summarize_head_8e35.sh RESULTS.tsv}"

awk -F'\t' '
NR == 1 { next }
{
  bench = $1; arg = $2; comp = $3; t = $4; rep = $5;
  wall = $6 + 0; rss = $9 + 0; out = $10;
  key = bench "|" comp "|" t;
  cnt[key]++;
  vals[key, cnt[key]] = wall;
  rssv[key, cnt[key]] = rss;
  if (!(bench in seen_b)) { seen_b[bench] = 1; benches[++nb] = bench; barg[bench] = arg; bout[bench] = out; }
  if (!(comp in seen_c)) { seen_c[comp] = 1; comps[++nc] = comp; }
  if (!(t in seen_t)) { seen_t[t] = 1; threads[++nt] = t + 0; }
}
function median(arr_k, n,   i, j, tmp, a) {
  for (i = 1; i <= n; i++) a[i] = vals[arr_k, i];
  for (i = 1; i <= n; i++)
    for (j = i + 1; j <= n; j++)
      if (a[j] < a[i]) { tmp = a[i]; a[i] = a[j]; a[j] = tmp; }
  if (n % 2 == 1) return a[(n + 1) / 2];
  return (a[n / 2] + a[n / 2 + 1]) / 2.0;
}
function median_rss(arr_k, n,   i, j, tmp, a) {
  for (i = 1; i <= n; i++) a[i] = rssv[arr_k, i];
  for (i = 1; i <= n; i++)
    for (j = i + 1; j <= n; j++)
      if (a[j] < a[i]) { tmp = a[i]; a[i] = a[j]; a[j] = tmp; }
  if (n % 2 == 1) return a[(n + 1) / 2];
  return (a[n / 2] + a[n / 2 + 1]) / 2.0;
}
END {
  for (i = 1; i <= nt; i++)
    for (j = i + 1; j <= nt; j++)
      if (threads[j] < threads[i]) { tmp = threads[i]; threads[i] = threads[j]; threads[j] = tmp; }

  for (bi = 1; bi <= nb; bi++) {
    b = benches[bi];
    is_crypto = (b == "mt_chacha20" || b == "mt_blake3");
    bytes = is_crypto ? (barg[b] * 65536.0) : 0;

    ix1  = median(b "|ixcc-mt|1", cnt[b "|ixcc-mt|1"]);
    ix12 = median(b "|ixcc-mt|12", cnt[b "|ixcc-mt|12"]);
    ix24 = median(b "|ixcc-mt|24", cnt[b "|ixcc-mt|24"]);

    printf "\n### `%s` (N=%s, oracle=`%s`%s)\n", b, barg[b], bout[b], (is_crypto ? sprintf(", %.0f MiB", bytes/1048576.0) : "");
    if (is_crypto) {
      printf "| Compiler | T=1 (ms) | T=2 (ms) | T=4 (ms) | T=8 (ms) | T=12 (ms) | T=24 (ms) | 12T Spd | 24T Spd | 12T/24T GB/s | IxCC vs Peer (12T/24T) | RSS 1T/12T (MiB) |\n";
      printf "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|\n";
    } else {
      printf "| Compiler | T=1 (ms) | T=2 (ms) | T=4 (ms) | T=8 (ms) | T=12 (ms) | T=24 (ms) | 12T Spd | 24T Spd | IxCC vs Peer (12T/24T) | RSS 1T/12T (MiB) |\n";
      printf "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|\n";
    }
    for (ci = 1; ci <= nc; ci++) {
      c = comps[ci];
      k1 = b "|" c "|1";
      if (!(k1 in cnt)) continue;
      m1  = median(k1, cnt[k1]);
      r1  = median_rss(k1, cnt[k1]) / 1024.0;
      m12 = median(b "|" c "|12", cnt[b "|" c "|12"]);
      r12 = median_rss(b "|" c "|12", cnt[b "|" c "|12"]) / 1024.0;
      m24 = median(b "|" c "|24", cnt[b "|" c "|24"]);
      sp12 = m1 / m12;
      sp24 = m1 / m24;
      rat1  = m1 / ix1;
      rat12 = m12 / ix12;
      rat24 = m24 / ix24;
      sum_log1[c] += log(rat1);
      sum_log12[c] += log(rat12);
      sum_log24[c] += log(rat24);
      n_gm[c]++;
      if (b != "mt_mandelbrot") {
        sum5_log1[c] += log(rat1);
        sum5_log12[c] += log(rat12);
        sum5_log24[c] += log(rat24);
        n5_gm[c]++;
      }

      printf "| %-8s | %8.1f |", c, m1;
      for (ti = 2; ti <= nt; ti++) {
        tt = threads[ti];
        mt = median(b "|" c "|" tt, cnt[b "|" c "|" tt]);
        printf " %8.1f |", mt;
      }
      rstr = (c == "ixcc-mt") ? "ref / ref" : sprintf("%.2fx / %.2fx", rat12, rat24);
      if (is_crypto) {
        g12 = (bytes / 1e9) / (m12 / 1000.0);
        g24 = (bytes / 1e9) / (m24 / 1000.0);
        printf " %6.2fx | %6.2fx | %4.2f / %4.2f | %13s | %5.1f / %5.1f |\n", sp12, sp24, g12, g24, rstr, r1, r12;
      } else {
        printf " %6.2fx | %6.2fx | %13s | %5.1f / %5.1f |\n", sp12, sp24, rstr, r1, r12;
      }
    }
  }

  printf "\n### Overall Geometric Mean (`Peer / IxCC`, >1.00x = IxCC faster)\n";
  printf "| Peer Compiler | 5-Bench (T=1) | 5-Bench (T=12) | 5-Bench (T=24) | 6-Bench incl. Mandelbrot (T=1 / T=12 / T=24) |\n";
  printf "|---|---:|---:|---:|---:|\n";
  for (ci = 1; ci <= nc; ci++) {
    c = comps[ci];
    if (c == "ixcc-mt") continue;
    g5_1  = exp(sum5_log1[c] / n5_gm[c]);
    g5_12 = exp(sum5_log12[c] / n5_gm[c]);
    g5_24 = exp(sum5_log24[c] / n5_gm[c]);
    if (n_gm[c] == 6) {
      g6_1  = exp(sum_log1[c] / 6);
      g6_12 = exp(sum_log12[c] / 6);
      g6_24 = exp(sum_log24[c] / 6);
      printf "| %-8s | %6.2fx | %6.2fx | %6.2fx | %.2fx / %.2fx / %.2fx |\n", c, g5_1, g5_12, g5_24, g6_1, g6_12, g6_24;
    } else {
      printf "| %-8s | %6.2fx | %6.2fx | %6.2fx | (5-bench only; nix-gc cleaned ocamlopt) |\n", c, g5_1, g5_12, g5_24;
    }
  }
}
' "$TSV"
