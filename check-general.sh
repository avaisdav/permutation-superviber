#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=2
ulimit -s 262144
export RUST_MIN_STACK=268435456
export LEAN_ABORT_ON_PANIC=1
proof=$(mktemp)
trap 'rm -f "$proof"' EXIT
lake env leanexport GeneralBound -- Sixteen.word Sixteen.exact_lower Sixteen.previous Superviber.all_words Superviber.uniform Superviber.strict Superviber.word_improvement Strip.improvement Strip.strict Strip.minimum17 Strip.minimum20 Strip.previous17 Strip.previous20 Strip.closeA Strip.closeB Strip.ledger Peak.word_lower Peak.improvement Peak.strict Peak.minimum15 Peak.minimum18 Peak.previous15 Peak.previous18 Peak.order15 Peak.order18 | gzip -1 > "$proof"
gzip -dc "$proof" | lake env nanoda_bin nanoda.json
gzip -dc "$proof" | lake env leanchecker --from-export /dev/stdin
