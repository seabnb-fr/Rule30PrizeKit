#!/bin/sh
# census: every rule, both sides, depths 0..64; window given as $1 (e.g. T700 or 14)
W=$1; OUT=out/census_$W${PDIV:+_d$PDIV}; mkdir -p $OUT
for r in $(seq 0 255); do for s in L R; do ./diag $r $s 64 $W > $OUT/${r}${s}.txt; done; done
