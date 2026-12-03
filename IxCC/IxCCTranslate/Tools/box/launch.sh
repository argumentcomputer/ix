#!/bin/bash
# launch.sh <tag> <lake args...>: run build.sh detached under the shared heavy lock.
DIR="$(cd "$(dirname "$0")" && pwd)"
W="${W:-$HOME/runs/ixvm-con-cd3-w105b}"
tag="$1"
mkdir -p "$W/logs"
rm -f "$W/logs/$tag.done"
setsid -f bash -c "flock -s \"$HOME/runs/heavy.lock\" bash \"$DIR/build.sh\" $*" < /dev/null > /dev/null 2>&1
echo "launched $tag"
