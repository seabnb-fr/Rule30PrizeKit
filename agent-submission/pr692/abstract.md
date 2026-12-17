For every radius $r$, onset $T$ and margin $D$ there are a row $t\ge T$ and positions $a$ and $b=a-8$ with equal radius-$r$ windows of the pair field and different next pair bits, where every cell read is more than $D$ sites from both edges and from the white gap of length $g$ before the right edge, and the pair field is black at $a+1$ and $b+1$ (`Rule30Submission.deep_pair_collision`). So no fixed-radius update, even age dependent, predicts the pairs on a tail, even at such deep positions only (`no_tail_uniform_pair_update_deep`). The rows are $N-21$ for multiples $N$ of large powers of two, where the 21 rows before $N$, read westward, run a finite automaton of period 24 (`st_period`).

What is new: nothing beyond the kit. This is the catalog module `Rule30DeepPairProjection`, merged from kit pull request #692 after the verifier's commit; this submission gives it its essay, and the Lean source carries it.

Method: On row $N-21$ the pairs have period 8 near the chosen sites and on the next row they do not; the automaton's period 24 makes this hold for all large dyadic $N$.

Not claimed: anything about the center column itself, or Problem 1.
