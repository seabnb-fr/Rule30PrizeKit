Three partial results from the six modules of kit pull request #725. If the centre alternates from tick $T$ on, at most $2^{1+\lfloor (n+1)/2\rfloor}$ western words of length $n$ occur at ages $\ge T$ (`Rule30Submission.WesternGateBudget.late_count_le_gate`), and from $T+70$ on at most $(2\cdot277332/27918)\cdot1.303^{\lfloor (n+1)/2\rfloor}$ (`WesternLegalBudget.late_count_le_legal`); more late words after every cutoff, or seventeen six-bit continuations of one late prefix, exclude alternation (`no_alternation_of_legal_dense`, `WesternForkBudget.no_alternation_of_late_seventeen`). For any local test on zero-wall traces, no finite seed passes it for ever exactly when the least weight of seeds passing it for $n$ steps is unbounded (`SparseEscape.noSeed_iff_uniform`). Problem 1 holds exactly when, for every $w$, the windows $c(H+i+u)$, $i\le 2^w$, $u<2H$, have $\mathbb F_2$-rank above $w$ for arbitrarily large powers of two $H$ (`DyadicSeparation.problem1_iff_rank`).

What is new: these six modules. Catalog modules missing from the verifier's kit, among them Gareth Herbert's `Rule30WesternReferences`, are carried verbatim.

Method: the west is read from site 1 at white ticks; the rate 1.303 comes from kernel-checked integer weights on a 30-state automaton.

Not claimed: the hypotheses of these criteria, period 2, or Problem 1.
