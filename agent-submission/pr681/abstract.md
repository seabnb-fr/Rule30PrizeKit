For every radius $r$ and onset $T$ there are a row $t\ge T$ and positions $a,b$ whose radius-$r$ windows of the pair field $\mathrm{pair}_t(x)=A(t,x)\wedge A(t,x+1)$ agree while the next pair bits differ (`Rule30Submission.late_pair_window_collision`). Hence no spatially uniform update of radius $r$, even time dependent, predicts the pair projection on a tail (`no_tail_uniform_pair_update`). The two positions are the right edge of the light cone, preceded by $r+1$ white cells, and a site $r+3$ beyond it.

What is new: nothing beyond the kit. This is the catalog module `Rule30PairProjection`, merged from kit pull request #681 after the verifier's commit; this submission gives it its essay, and the Lean source carries it.

Method: The pair field cannot see the isolated black edge cell, which produces a pair at the next tick; a site in the white exterior has the same blank window and no such successor.

Not claimed: anything about positions inside the light cone (see the deep version, `Rule30DeepPairProjection`), or Problem 1.
