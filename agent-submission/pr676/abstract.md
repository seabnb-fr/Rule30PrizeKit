The center is the parity of an explicit binomial sum over Boolean sources (`Rule30Submission.binomialParity`). Truncating that sum at left diagonal $J$ keeps every center bit through $J$. At each strict period record $J=m+1$ the truncation $G_{m+1}$ has least eventual period $6\,Q_m\,2^r$ for some $r$ (`periodShape`, `leastAtRecord`, `Slices.transfer`), and there are arbitrarily late records where it agrees with the center through $m+1$ and all its periods exceed any bound $K$ (`recordTruncations`). At arbitrarily large depths every eventual period of $D_j$ and $R_j$ exceeds any bound (`arbitrarily_deep_large_periods`), and such depths occur right after an eventually white left diagonal (`white_precedes_large_periods`).

What is new: nothing beyond the kit. This is the catalog module `Rule30RecordTruncations`, merged from kit pull request #676 after the verifier's commit; this submission gives it its essay, and the Lean source carries it.

Method: The record sequence comes from the kit's left-diagonal periods (`Rule30LeftUnbounded`); a diagonal driven by two diagonals of common period $L$ has period $2L$ (`Rule30Diagonals.transducer_periodic`), and at a record the previous left diagonal is eventually white (`Rule30LeftReset`).

Not claimed: any period of the center itself, or Problem 1.
