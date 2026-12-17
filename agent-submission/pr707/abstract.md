A formalization of Jimmy Söderman's theorem on leaving the alternating 2-adic seed $1/3$. For every odd departure distance $2m+1$, the first two checks of the run are exact (`Rule30Submission.odd_departure`). Consequently every finite seed $X$ whose positive even-depth cells are all white has a white cell at time $2t$ for some $t$ (`gray_fern_fails`), and every seed whose trace is black at all odd times has a black cell at some positive even depth after one step (`odd_trace_requires_even_black`), a constraint on the traces required by the period-two condition GE2.

What is new: the kit has the zero-wall dynamics (`Rule30ZeroBoundary`) and the GE2 gap rules; kit pull request #707 adds Söderman's departure checks and the Gray-fern exclusion stated on the kit's integer orbit.

Method: Söderman's analysis of the front that leaves the alternating third, expressed with the zero-wall map $F$ and the coordinates of `Rule30GE2Returns`.

Not claimed: the exclusion of period two, or Problem 1. The mathematics is Söderman's; this submission formalizes it.
