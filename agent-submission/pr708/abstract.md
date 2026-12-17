A formalization of Jimmy Söderman's clock lemmas. After an odd first departure from the alternating third at distance $m$, the two cells below the moving front are both white and then both black at every complete double row $n<m$ (`Rule30Submission.actual_phase_persists`). The moving-frame view of the actual orbit equals the triangular clock at every double row $n\le m$ (`orbit_rounds`), so its prefixes return with every dyadic period, $\mathrm{view}(n)$ and $\mathrm{view}(n+2^k)$ agreeing below $k$ whenever $n+2^k\le m$ (`orbit_dyadic_clock`), and an antiperiodic read bit selects exactly one of two phases (`orbit_read_antiperiod_selects`).

What is new: kit pull request #707 gives the first departure; #708 identifies the real orbit with Söderman's clock throughout the pre-contact interval, not only at the first return.

Method: as in `Rule30GateClocks.prefix_period_iff`, the prefix laws follow from triangular XOR updates; here one clock round composes two different gates.

Not claimed: anything after the front reaches the wall, or Problem 1. The mathematics is Söderman's; this submission formalizes it.
