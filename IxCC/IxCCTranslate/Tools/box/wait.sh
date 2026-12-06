#!/bin/bash
# wait.sh <tag> [secs] [lines]: wait for a done-marker, then print it and the tail of the log.
W="${W:-$HOME/runs/ixvm-con-cd3-w105b}"
tag="$1"; n="${2:-540}"; lines="${3:-120}"
for _ in $(seq 1 "$n"); do [ -f "$W/logs/$tag.done" ] && break; sleep 1; done
if [ -f "$W/logs/$tag.done" ]; then cat "$W/logs/$tag.done"; else echo "STILL RUNNING"; fi
grep -nE "^error|error:|^warning: .*IxCCTranslate" -A12 "$W/logs/$tag.out" | cut -c1-400 | head -n "$lines"
tail -n 4 "$W/logs/$tag.out" | cut -c1-300
