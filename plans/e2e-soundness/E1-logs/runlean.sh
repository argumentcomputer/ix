#!/usr/bin/env bash
# usage: runlean.sh <file.lean> ; env vars pass through
cd /home/sam/repos/ix.e2e-soundness
B=.lake/packages/Blake3/.lake/build/lib
exec lake -d IxCCAiur env lean --load-dynlib=$B/libBlake3_Blake3.so --load-dynlib=$B/libBlake3_Blake3Rust.so "$@"
