#!/usr/bin/env bash
# usage: watchrun.sh <log> <lean-file> ; runs runlean.sh on the file under capped-run,
# kills the lean process if its CPU time stays flat for 90 s.
log=$1; file=$2
/home/sam/repos/ix-pr694-audit/capped-run.sh /tmp/claude-1000/s/931617689106/scratchpad/runlean.sh "$file" > "$log" 2>&1 &
cp=$!
P=""
last=-1; same=0
while kill -0 $cp 2>/dev/null; do
  if [ -z "$P" ]; then P=$(pgrep -f "bin/lean --load-dynlib.*$(basename $file)" | head -1); fi
  if [ -n "$P" ] && [ -r /proc/$P/stat ]; then
    t=$(awk '{print $14+$15}' /proc/$P/stat)
    if [ "$t" = "$last" ]; then same=$((same+1)); else same=0; fi
    last=$t
    if [ $same -ge 18 ]; then echo "STALLED (cpu ticks $t), killing" >> "$log"; kill $P; fi
  fi
  sleep 5
done
wait $cp; echo "exit $?" >> "$log"
