For any finite right boundary $M$ with $x_p=0$ for $p>M$, any depth $d$ and any dyadic phase $r\in\{0,1\}^k$, the decimated right diagonal $t\mapsto R_d(2^k t+r)$ equals the evaluation of the Newton support restricted to that phase, with repeated indices cancelling in XOR (`Rule30Submission.diagonal_decim`). Two blocks agree on a whole face iff their folded coefficient blocks agree (`fixed_axis_iff`), and on a downward-closed set of phases, observed values and Newton blocks carry the same information (`down_iff`).

What is new: the kit's `Rule30MahlerLucasEastAlgebra` gives the Newton expansion of the right diagonals; kit pull request #706 adds its exact decimation by dyadic phase and the invertibility of the submask transform on downward-closed phase sets.

Method: Lucas' theorem splits each binomial index by its low $k$ bits; dropping or folding the coefficient layers that do not match the phase gives the decimated support, and the zeta transform on submasks is triangular, hence invertible on downward-closed sets.

Not claimed: anything about a fixed column, the center, or Problem 1.
