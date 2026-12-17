For coprime moduli $m,n>1$ and arbitrary onsets $A,B$, the center tails $t\mapsto C(A+t)$ and $t\mapsto C(B+t)$ cannot both have finite Newton support, modulo $m$ and modulo $n$ respectively: it is not the case that $\Delta^k C_A(0)\equiv 0 \pmod m$ for all large $k$ and $\Delta^k C_B(0)\equiv 0 \pmod n$ for all large $k$ (`Rule30Submission.center_two_coprime_moduli`). Equivalently, if one tail has finite support modulo $m$, every tail has arbitrarily late nonzero Newton coefficients modulo every coprime $n>1$ (`center_arbitrarily_late_coefficients`).

What is new: nothing beyond the kit. This result is the catalog module `Rule30NewtonCoprime`, merged from kit pull request #689 after the verifier's commit, which has only `center_not_eventually_constant`. This submission gives the module its essay; the Lean source carries it.

Method: a finite Newton support modulo $m$ forces an eventual period dividing a power of $m$, since one level of discrete summation multiplies a period by $m$. Two coprime such periods force a constant tail, which `Rule30Prize.center_not_eventually_constant` excludes.

Not claimed: that any single modulus fails, or Problem 1.
