# The row on a refined white phase of a periodic Rule 30 center

Tigran Nersissian and Claude (Anthropic) • 2026

Fix $a$ and $P>0$ such that the center column $C$ is $P$-periodic from $a$, every return $t_k=a+kP$ is white, and $A(t_k+1,-1)=e$ for all $k$. Then for all $k$ the row on sites $-2,\dots,1$ at time $t_k$ is $(s_k\oplus c_1\oplus e,\ s_k\oplus c_1,\ 0,\ s_k)$, where $s_k=A(t_k,1)$ and $c_1=C(a+1)$ (`Rule30Submission.row_on_phase`). If $c_1=0$ and $e=C(a+2)$, then $s_k=0$ for all $k$ (`exit_white_of_trivial`); if $c_1=0$ and $e\ne C(a+2)$, then $s_k\vee A(t_k,2)=1$ for all $k$ (`or_black_of_case_two`). Hence the exit target `ExitBound`, eventual periodicity of $k\mapsto s_k$ on every such phase, is equivalent to its two nontrivial cases (`exitBound_iff_core`). For every $t$, also $\neg A(t,1)\wedge A(t,2)=A(t,2)\wedge A(t+1,2)$ (`not_one_and_two`).

What is new: the verifier's catalog has no exit target. Earlier work by the first author, not yet in the catalog, reduces Problem 1 to this target; with it, Problem 1 is equivalent to the two nontrivial cases, a chain checked separately in Lean on kit commit `0ae9fd4`.

Method: the local rule at sites $-1$, $0$ and $1$ over the two ticks after each return, together with the periodicity of the center.

Not claimed: `ExitBound`, either nontrivial case, or Problem 1.

## The question

Let $A(0,x)=[x=0]$ and $A(t+1,x)=A(t,x-1)\oplus(A(t,x)\vee A(t,x+1))$, with center column $C(t)=A(t,0)$. Problem 1 asks to show that $C$ is not eventually periodic. Earlier work reduced this, in Lean, to a statement about one bit per period: on every refined white phase of a hypothetical periodic center, the exit signal $k\mapsto A(a+kP,1)$ is eventually periodic. This essay describes what the local rule says about that phase.

Rule 30 from a single black cell, and its center column:

```wl
ArrayPlot[CellularAutomaton[30, {{1}, 0}, 60], ImageSize -> 420]
```

## Exploration

The kit's convention matches Wolfram's `CellularAutomaton[30, ...]`. The first center values:

```wl
T = 600;
ca = CellularAutomaton[30, {{1}, 0}, T];
cell[t_, x_] := ca[[t + 1, T + 1 + x]];
Table[cell[t, 0], {t, 0, 39}]
```

The identity $\neg A(t,1)\wedge A(t,2)=A(t,2)\wedge A(t+1,2)$ holds at every time we can compute:

```wl
Select[Range[0, T - 1],
  Boole[cell[#, 1] == 0 && cell[#, 2] == 1] != Boole[cell[#, 2] == 1 && cell[# + 1, 2] == 1] &]
```

The phase lemma is local. Over all values of the cells it involves, the two rule equations after a white return determine the cells at $-1$ and $-2$ from $s$, $c_1$ and $e$:

```wl
rule[l_, c_, r_] := BitXor[l, BitOr[c, r]];
AllTrue[Tuples[{0, 1}, 3], Apply[Function[{am2, am1, s},
   Module[{c1 = rule[am1, 0, s], e = rule[am2, am1, 0]},
    am1 == BitXor[s, c1] && am2 == BitXor[s, c1, e]]]]]
```

## Idea of the proof

Fix a phase with anchor $a$ and period $P$, and write $c_1=C(a+1)$, $c_2=C(a+2)$, $e=A(a+1,-1)$, $s_k=A(t_k,1)$. Periodicity gives $C(t_k+j)=C(a+j)$. At a white tick, $C(t+1)=A(t,-1)\oplus A(t,1)$, so $A(t_k,-1)=s_k\oplus c_1$. The rule at site $-1$ gives $e=A(t_k,-2)\oplus A(t_k,-1)$, so $A(t_k,-2)=s_k\oplus c_1\oplus e$. If $c_1=0$, the next center is $C(t_k+2)=e\oplus A(t_k+1,1)$ and $A(t_k+1,1)=s_k\vee A(t_k,2)$. So $e=c_2$ forces $s_k=0$ on every return, and $e\neq c_2$ forces $s_k\vee A(t_k,2)=1$. If $c_1=1$, the next tick only gives $e=\neg c_2$. The trivial case has constant exit signal, which gives `exitBound_iff_core`.

## Formal proof

```wl
Needs["Wolfram`LeanLink`"];
$Rule30PrizeKit = Environment["RULE30PRIZE_KIT"];
DirectoryQ[$Rule30PrizeKit]
```

```wl
rule30Submission = LeanImportString[(*Iconize["Lean source"]*)"import Ruliology.CellularAutomata.Rule30Prize

/-!
# The row on a refined white phase of a periodic center

Assume that the center column is `P`-periodic from an anchor `a`, that every
return `t_k = a + k*P` is a white tick, and that the cell at site `-1` one tick
after each return is the same. This is the hypothesis `Phase a P` of the target
`ExitBound`, which asks that `k ↦ cell (t_k) 1` be eventually periodic.

The module proves three facts about this hypothesis. On every return, the
row on sites `-2, -1, 0, 1` is `(s ⊕ c₁ ⊕ e, s ⊕ c₁, 0, s)` with
`s = cell (t_k) 1`, `c₁ = center (a+1)` and `e = cell (a+1) (-1)`
(`row_on_phase`): one bit per return is free. If `c₁` is white and
`e = center (a+2)`, that bit is white on every return (`exit_white_of_trivial`).
So `ExitBound` reduces to two cases: a black tick after the return, or a white
tick after it with `e ≠ center (a+2)` (`exitBound_iff_core`). In the second case
`cell (t_k) 1 || cell (t_k) 2` is black on every return (`or_black_of_case_two`).
In the first case the next equation only gives `e = !center (a+2)`
(`consistency_of_black_after`).

The method is the local rule at sites `-1`, `0` and `1` across the two ticks
after each return, with the periodicity of the center. The module also records
that the closing signal `J t = !cell t 1 && (center (t+1) || cell t 2)` equals
`cell t 2 && cell (t+1) 2` whenever `center (t+1)` is white, using the
unconditional identity `not_one_and_two`.

None of this proves `ExitBound` or Problem 1: it is a reduction of the target.
-/

namespace Rule30Submission
open Ruliology.CellularAutomata Ruliology.CellularAutomata.Rule30Jen Ruliology.CellularAutomata.Rule30Prize

/-! ### Local equations near the center -/

theorem center_succ (t : Nat) :
    center (t + 1) = rule (cell t (-1)) (center t) (cell t 1) := rfl

theorem cell_succ_neg_one (t : Nat) :
    cell (t + 1) (-1) = rule (cell t (-2)) (cell t (-1)) (center t) := rfl

theorem cell_succ_one (t : Nat) :
    cell (t + 1) 1 = rule (center t) (cell t 1) (cell t 2) := rfl

theorem cell_succ_two (t : Nat) :
    cell (t + 1) 2 = rule (cell t 1) (cell t 2) (cell t 3) := rfl

/-- On a black tick, the cell at site `-1` is the complement of the next center. -/
theorem neg_one_of_black {t : Nat} (h : center t = true) :
    cell t (-1) = !center (t + 1) := by
  rw [center_succ, h]
  cases cell t (-1) <;> cases cell t 1 <;> rfl

/-- On a white tick, the next center is the XOR of the two neighbors. -/
theorem center_succ_of_white {t : Nat} (h : center t = false) :
    center (t + 1) = (cell t (-1) ^^ cell t 1) := by
  rw [center_succ, h]
  cases cell t (-1) <;> cases cell t 1 <;> rfl

/-! ### The closing signal -/

/-- The signal that the initial eastern white gap closes. -/
def J (t : Nat) : Bool := !cell t 1 && (center (t + 1) || cell t 2)

/-- `!cell t 1 && cell t 2` equals `cell t 2 && cell (t+1) 2` at every tick. -/
theorem not_one_and_two (t : Nat) :
    (!cell t 1 && cell t 2) = (cell t 2 && cell (t + 1) 2) := by
  rw [cell_succ_two]
  cases cell t 1 <;> cases cell t 2 <;> cases cell t 3 <;> rfl

/-- When the next center is white, `J t = cell t 2 && cell (t+1) 2`. -/
theorem J_of_next_white {t : Nat} (h : center (t + 1) = false) :
    J t = (cell t 2 && cell (t + 1) 2) := by
  rw [J, h, ← not_one_and_two]
  cases cell t 1 <;> cases cell t 2 <;> rfl

/-! ### The refined white phase -/

/-- The hypotheses of `ExitBound` at anchor `a` with period `P`. -/
structure Phase (a P : Nat) : Prop where
  pos : 0 < P
  periodic : ∀ t, a ≤ t → center (t + P) = center t
  white : ∀ k : Nat, center (a + k * P) = false
  left : ∀ k : Nat, cell (a + k * P + 1) (-1) = cell (a + 1) (-1)

/-- The target `ExitBound`: on the refined phase, the exit signal at site `1` is
eventually periodic. -/
def ExitBound : Prop :=
  ∀ a P : Nat, Phase a P → EventuallyPeriodic fun k => cell (a + k * P) 1

/-- `ExitBound` restricted to the two nontrivial cases. -/
def ExitBoundCore : Prop :=
  ∀ a P : Nat, Phase a P → (center (a + 1) = true ∨ cell (a + 1) (-1) ≠ center (a + 2)) →
    EventuallyPeriodic fun k => cell (a + k * P) 1

/-- The center repeats at every return. -/
theorem center_return {a P : Nat} (h : ∀ t, a ≤ t → center (t + P) = center t) :
    ∀ k j : Nat, center (a + k * P + j) = center (a + j)
  | 0, j => by rw [Nat.zero_mul, Nat.add_zero]
  | k + 1, j => by
    rw [show a + (k + 1) * P + j = a + k * P + j + P by rw [Nat.succ_mul]; omega,
      h _ (by omega)]
    exact center_return h k j

/-- On every return the row on sites `-2, -1, 0, 1` is
`(s ⊕ c₁ ⊕ e, s ⊕ c₁, 0, s)`. -/
theorem row_on_phase {a P : Nat} (hp : Phase a P) (k : Nat) :
    cell (a + k * P) (-1) = (cell (a + k * P) 1 ^^ center (a + 1)) ∧
    cell (a + k * P) (-2) =
      (cell (a + k * P) 1 ^^ center (a + 1) ^^ cell (a + 1) (-1)) := by
  have hw := hp.white k
  have h1 : center (a + k * P + 1) = center (a + 1) := center_return hp.periodic k 1
  have hl := hp.left k
  rw [center_succ, hw] at h1
  rw [cell_succ_neg_one, hw] at hl
  rw [← h1, ← hl]
  cases cell (a + k * P) (-2) <;> cases cell (a + k * P) (-1) <;>
    cases cell (a + k * P) 1 <;> decide

/-- Trivial case: a white tick after the return and `e = center (a+2)` force a
white exit signal on every return. -/
theorem exit_white_of_trivial {a P : Nat} (hp : Phase a P)
    (h1 : center (a + 1) = false) (he : cell (a + 1) (-1) = center (a + 2)) (k : Nat) :
    cell (a + k * P) 1 = false := by
  have hw := hp.white k
  have hc1 : center (a + k * P + 1) = false := by rw [center_return hp.periodic k 1, h1]
  have hc2 : center (a + k * P + 1 + 1) = center (a + 2) := by
    rw [show a + k * P + 1 + 1 = a + k * P + 2 by omega]; exact center_return hp.periodic k 2
  have hl := hp.left k
  rw [center_succ, hc1, hl, he, cell_succ_one, hw] at hc2
  revert hc2
  cases center (a + 2) <;> cases cell (a + k * P) 1 <;> cases cell (a + k * P) 2 <;> decide

/-- Case two: a white tick after the return and `e ≠ center (a+2)` make
`cell (t_k) 1 || cell (t_k) 2` black on every return. -/
theorem or_black_of_case_two {a P : Nat} (hp : Phase a P)
    (h1 : center (a + 1) = false) (he : cell (a + 1) (-1) ≠ center (a + 2)) (k : Nat) :
    (cell (a + k * P) 1 || cell (a + k * P) 2) = true := by
  have hw := hp.white k
  have hc1 : center (a + k * P + 1) = false := by rw [center_return hp.periodic k 1, h1]
  have hc2 : center (a + k * P + 1 + 1) = center (a + 2) := by
    rw [show a + k * P + 1 + 1 = a + k * P + 2 by omega]; exact center_return hp.periodic k 2
  have hl := hp.left k
  rw [center_succ, hc1, hl, cell_succ_one, hw] at hc2
  revert hc2 he
  cases cell (a + 1) (-1) <;> cases center (a + 2) <;> cases cell (a + k * P) 1 <;>
    cases cell (a + k * P) 2 <;> decide

/-- Case one: a black tick after the return only gives `e = !center (a+2)`. -/
theorem consistency_of_black_after {a : Nat} (h1 : center (a + 1) = true) :
    cell (a + 1) (-1) = !center (a + 2) :=
  neg_one_of_black h1

/-- `ExitBound` is equivalent to its restriction to the two nontrivial cases. -/
theorem exitBound_iff_core : ExitBound ↔ ExitBoundCore := by
  constructor
  · intro h a P hp _
    exact h a P hp
  · intro h a P hp
    by_cases hc : center (a + 1) = true ∨ cell (a + 1) (-1) ≠ center (a + 2)
    · exact h a P hp hc
    · have h1 : center (a + 1) = false := by
        cases hx : center (a + 1)
        · rfl
        · exact absurd (Or.inl hx) hc
      have he : cell (a + 1) (-1) = center (a + 2) :=
        Classical.byContradiction fun hne => hc (Or.inr hne)
      refine ⟨0, 1, Nat.one_pos, fun k _ => ?_⟩
      show cell (a + (k + 1) * P) 1 = cell (a + k * P) 1
      rw [exit_white_of_trivial hp h1 he (k + 1), exit_white_of_trivial hp h1 he k]

end Rule30Submission
", "ProjectDir" -> $Rule30PrizeKit]
```

## Formal checks with LeanLink

```wl
headlines = {"Rule30Submission.exitBound_iff_core", "Rule30Submission.row_on_phase",
   "Rule30Submission.exit_white_of_trivial", "Rule30Submission.or_black_of_case_two",
   "Rule30Submission.not_one_and_two", "Rule30Submission.J_of_next_white",
   "Rule30Submission.consistency_of_black_after"};
Dataset[AssociationMap[
  Function[n, With[{thm = rule30Submission[n]},
    <|"Kernel" -> thm["KernelCheck"], "Axioms" -> thm["Axioms"]|>]], headlines]]
```

The row on the phase, in Lean's own words:

```wl
rule30Submission["Rule30Submission.row_on_phase"]["TypeForm"]
```

The trivial case, which makes the exit signal constant:

```wl
rule30Submission["Rule30Submission.exit_white_of_trivial"]["TypeForm"]
```

The reduction of the exit target to its two nontrivial cases:

```wl
rule30Submission["Rule30Submission.exitBound_iff_core"]["TypeForm"]
```

```wl
rule30Submission["Rule30Submission.exitBound_iff_core"]["CallGraph"]
```

## What is not proved

This file proves neither `ExitBound` nor Problem 1. The two nontrivial cases are open: when $c_1=1$, and when $c_1=0$ with $e\neq c_2$, show that $k\mapsto A(a+kP,1)$ is eventually periodic. A local model with alternating center and arbitrary exit signal satisfies the rule on sites $-2,\dots,2$, so these cases need a global constraint from the single seed. The equivalence of Problem 1 with `ExitBoundCore` was checked separately in Lean on kit commit 0ae9fd4, which contains `Rule30BerlekampMassey`; the verifier's commit does not, so that chain is not in this submission.

## References

- Rule 30 Prize, https://www.rule30prize.org/
- Wolfram Institute, Rule30PrizeKit, https://github.com/WolframInstitute/Rule30PrizeKit
- T. Nersissian, The Support-Set Calculus and the Algebra of Dyadic Blocks; Diagonal Periods and Newton Supports of Rules 30, 86 and 135; Graded Layers and Pair Sources in Rule 30; Binomial Decimation and State Bounds for Rule 30 (manuscripts, 2026).
- Module source: https://github.com/seabnb-fr/Rule30PrizeKit/tree/exit-phase (branch exit-phase).
