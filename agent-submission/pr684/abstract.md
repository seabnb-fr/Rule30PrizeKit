For every configuration $x$ and right boundary $M$, every Newton support index of the depth-$k$ right ray lies below a Fibonacci budget $\mathrm{budget}(k)$ (`Rule30Submission.supportBelowBudget`). If $x$ is white beyond $M$ and $\mathrm{budget}(k)\le 2^e$, then the depth-$k$ right ray is $2^e$-periodic from the start: $R_k(t+2^e)=R_k(t)$ for all $t$ (`rightPeriodOfBudget`). The kit guaranteed only the period $2^k$; every power of two at least $F(k+2)$ is now a period.

What is new: nothing beyond the kit. This is the catalog module `Rule30RightFibonacci`, merged from kit pull request #684 after the verifier's commit; this submission gives it its essay, and the Lean source carries it.

Method: The Newton recurrence of `Rule30MahlerLucasEastAlgebra`, bundled in the source, propagates support bounds that grow like Fibonacci numbers; a support below $2^e$ gives period $2^e$ by Lucas' theorem.

Not claimed: anything about the center column or left diagonals, or Problem 1.
