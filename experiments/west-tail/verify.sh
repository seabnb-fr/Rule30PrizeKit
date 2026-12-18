#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$src"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for m in Rule30WestPeriodLift Rule30WestPeriodThree Rule30WestPeriodSpacing Rule30WestResetUnique
do
  lean -o "$build/$m.olean" "$m.lean"
done
cat > "$build/Audit.lean" <<'LEAN'
import Rule30WestResetUnique
#print axioms Rule30WestPeriodLift.period_two_before_white
#print axioms Rule30WestPeriodThree.least_period_profile
#print axioms Rule30WestPeriodSpacing.spaced_least_period_profile
#print axioms Rule30WestResetUnique.reset_word_sync
#print axioms Rule30WestResetUnique.reset_unique_iff
LEAN
lean "$build/Audit.lean"
