#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=2
ulimit -s 262144
export RUST_MIN_STACK=268435456
export LEAN_ABORT_ON_PANIC=1
proof=$(mktemp)
trap 'rm -f "$proof"' EXIT
lake env leanexport LiftMin -- Lift.unique Lift.tail_best Lift.tail_word Lift.feasible Lift.estimate Lift.threshold Lift.second_threshold Lift.exponent Lift.sandwich Lift.order_formula Lift.power_iff Lift.period_eq Lift.quartic Lift.fourth Lift.sharp Lift.away Lift.equal65 Lift.equality_iff Lift.bracket Lift.best Lift.word Lift.integer_word | gzip -1 > "$proof"
gzip -dc "$proof" | lake env leanchecker --from-export /dev/stdin
gzip -dc "$proof" | lake env nanoda_bin nanoda.json
