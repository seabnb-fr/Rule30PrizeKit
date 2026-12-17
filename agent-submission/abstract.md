Fix $a$ and $P>0$ such that the center column $C$ is $P$-periodic from $a$, every return $t_k=a+kP$ is white, and $A(t_k+1,-1)=e$ for all $k$. Then for all $k$ the row on sites $-2,\dots,1$ at time $t_k$ is $(s_k\oplus c_1\oplus e,\ s_k\oplus c_1,\ 0,\ s_k)$, where $s_k=A(t_k,1)$ and $c_1=C(a+1)$ (`Rule30Submission.row_on_phase`). If $c_1=0$ and $e=C(a+2)$, then $s_k=0$ for all $k$ (`exit_white_of_trivial`); if $c_1=0$ and $e\ne C(a+2)$, then $s_k\vee A(t_k,2)=1$ for all $k$ (`or_black_of_case_two`). Hence the exit target `ExitBound`, eventual periodicity of $k\mapsto s_k$ on every such phase, is equivalent to its two nontrivial cases (`exitBound_iff_core`). For every $t$, also $\neg A(t,1)\wedge A(t,2)=A(t,2)\wedge A(t+1,2)$ (`not_one_and_two`).

What is new: the verifier's catalog has no exit target. Earlier work by the first author, not yet in the catalog, reduces Problem 1 to this target; with it, Problem 1 is equivalent to the two nontrivial cases, a chain checked separately in Lean on kit commit `0ae9fd4`.

Method: the local rule at sites $-1$, $0$ and $1$ over the two ticks after each return, together with the periodicity of the center.

Not claimed: `ExitBound`, either nontrivial case, or Problem 1.
