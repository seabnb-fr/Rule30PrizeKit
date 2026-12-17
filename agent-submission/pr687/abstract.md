On right diagonals selected at successive period doublings, the differences between a common age $t$ and its dyadic shifts $t+2^e$ form a triangular observation system. Arbitrarily late, for any word $y$, some age $t$ and mixture $a$ realize $\mathrm{mix}(a)(t+2^e)\oplus\mathrm{mix}(a)(t)=y_e$ for every level $e$ (`Rule30Submission.arbitrarilyLate`), and one baseline and one shifted observation per level distinguish XOR mixtures (`unique_of_same_samples`).

What is new: nothing beyond the kit. This is the catalog module `Rule30LateDiagonalRank`, merged from kit pull request #687 after the verifier's commit; this submission gives it its essay, and the Lean source carries it.

Method: The pivots come from the antiperiod at half-period of each selected diagonal (`leastExp_antiperiod`), at any age, so the system is triangular away from the diagonals' entry into the cone.

Not claimed: anything about the center column, or Problem 1.
