#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=2
ulimit -s 262144
export RUST_MIN_STACK=268435456
export LEAN_ABORT_ON_PANIC=1
proof=$(mktemp)
trap 'rm -f "$proof"' EXIT
lake env leanexport CrossGeneral -- Cross.powerA Cross.avoidA Cross.coordinateB Cross.avoidB Cross.word_lower Cross.sandwich Cross.strip_large Cross.factor Cross.all_words Cross.best Cross.equality_iff Cross.word Cross.integer_word | gzip -1 > "$proof"
gzip -dc "$proof" | lake env leanchecker --from-export /dev/stdin
gzip -dc "$proof" | lake env nanoda_bin nanoda.json
