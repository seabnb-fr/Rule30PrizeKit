On actual singleton right diagonals at strict period doublings, each AND mask of selected diagonals has exact Newton order equal to the sum of their half-periods: its $w$-th difference is identically 1 and its $(w+1)$-th vanishes, with $w$ the weight (`Rule30Submission.exact_monomial_order`). A Boolean ANF with a unique top-weight monomial has exactly that order (`exact_anf_order`), and every order $n$ is realized (`every_index_realized`).

What is new: nothing beyond the kit. This is the catalog module `Rule30RightRecordMaskOrder`, merged from kit pull request #690 after the verifier's commit; this submission gives it its essay, and the Lean source carries it.

Method: Each record diagonal flips under its half-period shift; a product of such antiperiodic streams has iterated differences computed term by term in the dyadic basis.

Not claimed: anything about the center column, or Problem 1.
