Every strict left-period record $m$ has a center-reconstructing truncation $G_{m+1}$ with the explicit period $3H$ from age $m+1+H$, where $H=2^k$ is the dyadic bound coming from the earlier record and $H\le 2(m+1)Q_m$ (`Rule30Submission.effective_record_truncation`). The step behind it: if $D_m$ is white from $m+2^k$ on and $D_{m+1}$ is $2^k$-periodic from $m+1+2^k$, then $G_{m+1}$ is $3\cdot2^k$-periodic from $m+1+2^k$ (`period_from_dyadic_settlement`).

What is new: nothing beyond the kit. This is the catalog module `Rule30RecordTruncationDyadicOnset`, merged from kit pull request #691 after the verifier's commit; this submission gives it its essay, and the Lean source carries it.

Method: The settlement of the previous diagonal to white and the dyadic period of the next one combine through the binomial reconstruction of `Rule30RecordTruncations`, bundled in the source.

Not claimed: any period of the center itself, or Problem 1.
