For two Rule 30 histories agreeing on $[-d-1,d)$ at time 0, the leading and next eastern discrepancies satisfy exact recurrences (`Rule30Submission.two_arrival_recurrences`). For two singleton rows $a,b$ agreeing there, if the leading discrepancy has died by step $s\le d+1$, the centers differ at time $d+1$ exactly when the next discrepancy is present at step $s$ and the cells $A(\cdot,d-t)$ are white for $s\le t\le d$ (`singleton_delayed_arrival`).

What is new: nothing beyond the kit. This is the catalog module `Rule30SecondArrival`, merged from kit pull request #686 after the verifier's commit; this submission gives it its essay, and the Lean source carries it.

Method: The discrepancy recurrences of `Rule30CoincidentForks`, bundled in the source, extended to the second eastern front.

Not claimed: that such a second arrival occurs, or Problem 1.
