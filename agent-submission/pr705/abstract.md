For Trevor Cappallo's actual terminal pair, if the two older diagonals agree across a dyadic jump $2^l$ from offset $m<2^l$, then the sparse order of diagonal $j+2$ is at most $m$ if and only if one terminal discrepancy vanishes (`Rule30Submission.order_le_one_read`). If the discrepancy is present and the first black reset occurs at $m+d<2^l$, the order is exactly $m+d+1$ (`order_first_reset`). For each cutoff $j$ the older-pair hypothesis holds from a common offset for all large jumps (`older_agree_eventually`).

What is new: the kit's `Rule30TruncationPeriods` gives Cappallo's sparse period test, built on the binomial reconstruction of `Rule30RecordTruncations`; kit pull request #705 adds this one-discrepancy readout of the unsettled suffix.

Method: the diagonal step law `Rule30Diagonals.D_step` links the actual streams, so once the older pair agrees, a black bit on the nearer older diagonal resets the last discrepancy.

Not claimed: a cost bound for checking the hypothesis or reading the reset mask, or anything about Problem 1 itself.
