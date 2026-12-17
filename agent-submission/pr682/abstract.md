In the nonnegative graded lift of Rule 30, the coefficients at the center reach exactly the grade bound $\mathrm{grade}(t)$ and vanish above it (`Rule30Submission.center_grade_exact`). The parity of the extreme coefficient at depth $d$ is one binomial digit modulo two (`top_parity`). For every central age $t\ge5$ the top parity is zero, so the lower grades alone give the official center bit: $\mathrm{odd}\big(\sum_{k<\mathrm{grade}(t)}c_{t,t,k}\big)=A(t,0)$ (`center_parity_below_top`). The grade bound is a Fibonacci number, attained from age equal to the depth.

What is new: nothing beyond the kit. This is the catalog module `Rule30GradedRightEdge`, merged from kit pull request #682 after the verifier's commit; this submission gives it its essay, and the Lean source carries it.

Method: Lucas' theorem in the Mahler–Lucas algebra of the right diagonals, bundled from `Rule30MahlerLucasEastAlgebra`.

Not claimed: anything about periodicity of the center, or Problem 1.
