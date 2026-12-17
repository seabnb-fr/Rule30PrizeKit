For each of the four GE2 gaps $g$, a seed $X$ produces that gap exactly when $X\equiv\mathrm{rep}(g)\pmod{2^{\mathrm{horizon}(g)}}$ (`Rule30Submission.hasGap_iff`). For each of the nine allowed consecutive gap pairs $(g,h)$, the pair occurs at the start and after the return map exactly when $X$ is congruent to an explicit representative modulo $2^{\mathrm{pairHorizon}(g,h)}$ (`transition_iff`). Two length-$N$ boundary traces agree exactly when the lowest $N$ seed bits agree.

What is new: nothing beyond the kit. This is the catalog module `Rule30GE2Returns`, merged from kit pull request #699 after the verifier's commit; this submission gives it its essay, and the Lean source carries it.

Method: The zero-wall map $F$ is a triangular function of the seed bits, so a finite trace prefix depends on exactly a finite prefix of the seed, checked by kernel computation for each gap and pair.

Not claimed: anything that decides the period-two question, or Problem 1. The congruences hold for every finite seed.
