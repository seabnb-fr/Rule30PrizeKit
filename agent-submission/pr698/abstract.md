In the alternating-center 18-column strip with free column 19, one access path from the empty driven half-line entry window reaches a window that supports two distinct 28-step return words (`Rule30Submission.reachable_branching`). Consequently the relaxation admits at least $2^k$ first-column words of length $28k$, injectively indexed by control words (`arbitrary_branching`).

What is new: nothing beyond the kit. This is the catalog module `Rule30GateTrapBranching`, merged from kit pull request #698 after the verifier's commit; this submission gives it its essay, and the Lean source carries it.

Method: Kernel-checked runs of the strip's transducer: one access run and two return loops at a pivot window.

Not claimed: anything about a single actual orbit; this concerns the relaxed strip, and says that this relaxation cannot exclude the alternating center by counting.
