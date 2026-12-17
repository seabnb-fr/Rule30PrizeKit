# No uniform local update predicts the Rule 30 pair projection on a tail

Tigran Nersissian, ChatGPT (OpenAI), Claude (Anthropic) • 2026

For every radius $r$ and onset $T$ there are a row $t\ge T$ and positions $a,b$ whose radius-$r$ windows of the pair field $\mathrm{pair}_t(x)=A(t,x)\wedge A(t,x+1)$ agree while the next pair bits differ (`Rule30Submission.late_pair_window_collision`). Hence no spatially uniform update of radius $r$, even time dependent, predicts the pair projection on a tail (`no_tail_uniform_pair_update`). The two positions are the right edge of the light cone, preceded by $r+1$ white cells, and a site $r+3$ beyond it.

What is new: nothing beyond the kit. This is the catalog module `Rule30PairProjection`, merged from kit pull request #681 after the verifier's commit; this submission gives it its essay, and the Lean source carries it.

Method: The pair field cannot see the isolated black edge cell, which produces a pair at the next tick; a site in the white exterior has the same blank window and no such successor.

Not claimed: anything about positions inside the light cone (see the deep version, `Rule30DeepPairProjection`), or Problem 1.

## The question

Rule 30 updates each cell to its left neighbor XOR (itself OR its right neighbor). From a single black cell, the center column looks random, and Problem 1 asks to prove that it is never eventually periodic. The pattern and its center column:

```wl
ArrayPlot[CellularAutomaton[30, {{1}, 0}, 60], ImageSize -> 420]
```

```wl
CellularAutomaton[30, {{1}, 0}, {40, {{0}}}] // Flatten
```

The pair field marks adjacent black pairs. If it evolved by a local rule of its own, it would be a simpler shadow of Rule 30.

## Exploration

```wl
rows = CellularAutomaton[30, {{1}, 0}, 64];
ArrayPlot[Table[Boole[r[[i]] == 1 && r[[i + 1]] == 1], {r, rows}, {i, Length[rows[[1]]] - 1}], ImageSize -> 420]
```

The pair field: a cell is black when it and its right neighbor are both black.

## Idea of the proof

At the right edge of the cone the cell is black and its neighbors to the west are white, so the pair field is blank there; one tick later the edge produces a pair. Far to the east the field is also blank but stays blank. The two windows agree and their successors differ, which no update depending only on the window can do.

## Formal proof

```wl
Needs["Wolfram`LeanLink`"];
$Rule30PrizeKit = Environment["RULE30PRIZE_KIT"];
DirectoryQ[$Rule30PrizeKit]
```

```wl
rule30Submission = LeanImportString[(*Iconize["Lean source"]*)StringRiffle[{
"import Ruliology.CellularAutomata.Rule30RightPeriods",
"",
"/-! Rule 30 Prize submission for the kit module `Rule30PairProjection` (Tigran Nersissian with ChatGPT (OpenAI); merged into the kit's catalog from kit pull request #681), renamed under `Rule30Submission` so that it builds at the verifier's kit commit. -/",
"",
"open Ruliology.CellularAutomata",
"",
"/-!",
"# Nonautonomy of the adjacent black-pair projection of Rule 30",
"",
"Specializes the pair-source projection of *Graded Layers and Pair Sources in",
"Rule 30* (https://doi.org/10.5281/zenodo.22747649, Theorem 9 and Remarks 21–22)",
"to the singleton orbit. Arbitrarily late, two positions with the same pair",
"window at any prescribed radius have unequal successor pair bits.",
"The two positions are the right edge, preceded by r + 1 white cells, and a",
"site r + 3 further east in the white exterior; positions inside the light cone",
"are not treated.",
"The argument uses Rule30RightPeriods.per_R_periodic and Rule30RightPeriods.R_init",
"to obtain a sufficiently long white region before the isolated right edge.",
"-/",
"",
"namespace Rule30Submission",
"open Rule30Jen Rule30Diagonals Rule30RightPeriods",
"",
"/-- Adjacent black pairs are the nonlinear source in the additive pair-source decomposition of Rule 30. -/",
"def pair (t : Nat) (x : Int) : Bool := cell t x && cell t (x+1)",
"",
"/-- At arbitrarily late singleton times two spatial points have identical pair fields throughout a prescribed radius but different next pair bits. -/",
"theorem late_pair_window_collision (r T : Nat) :",
"    ∃ (t : Nat) (a b : Int), T ≤ t ∧",
"      (∀ j : Int, -(r:Int) ≤ j → j ≤ r → pair t (a+j) = pair t (b+j)) ∧",
"      pair (t+1) a ≠ pair (t+1) b := by",
"  let t := 2^(r+1)*(T+1)",
"  have ht : T ≤ t := by",
"    have e := Nat.mul_le_mul_right (T+1) (show 1 ≤ 2^(r+1) from Nat.two_pow_pos _)",
"    simp only [Nat.one_mul] at e",
"    dsimp [t]",
"    omega",
"  have gap (k : Nat) (hk : 1 ≤ k) (hkr : k ≤ r+1) :",
"      cell t ((t:Int)-k) = false := by",
"    change R k (2^(r+1)*(T+1)) = false",
"    rw [((per_R_periodic k).pow_mono hkr).at_mul, R_init hk]",
"  have atEdge : cell t (t:Int) = true := by simpa [R] using R_zero t",
"  have out (j : Int) (h : (t:Int)<j) : cell t j = false := cell_eq_false_of_gt t j h",
"  have pred : cell t ((t:Int)-1) = false := by simpa using gap 1 (by omega) (by omega)",
"  let a : Int := t",
"  let b : Int := (t:Int)+r+3",
"  refine ⟨t,a,b,ht, ?_, ?_⟩",
"  · intro j low high",
"    have hb : (t:Int)<b+j := by dsimp [b]; omega",
"    unfold pair",
"    rw [out _ hb, Bool.false_and]",
"    by_cases hj : j < 0",
"    · have hneg : 0 ≤ -j := by omega",
"      have cast : (((-j).toNat : Nat) : Int) = -j := Int.toNat_of_nonneg hneg",
"      have h := gap (-j).toNat (by omega) (by omega)",
"      have eq : a+j = (t:Int)-(((-j).toNat : Nat):Int) := by dsimp [a]; omega",
"      rw [eq, h, Bool.false_and]",
"    · have ho : (t:Int)<a+j+1 := by dsimp [a]; omega",
"      rw [out _ ho, Bool.and_false]",
"  · have rightt : cell (t+1) a = true := by",
"      change rule (cell t (a-1)) (cell t a) (cell t (a+1)) = true",
"      dsimp [a]",
"      rw [pred, atEdge, out _ (by omega)]",
"      rfl",
"    have rightnext : cell (t+1) (a+1) = true := by",
"      have eq : (a+1:Int) = ((t+1:Nat):Int) - 0 := by dsimp [a]; omega",
"      rw [eq]",
"      exact R_zero (t+1)",
"    have far : cell (t+1) b = false := cell_eq_false_of_gt _ _ (by dsimp [b]; omega)",
"    simp [pair,rightt,rightnext,far]",
"",
"/-- No translation-invariant finite-radius update computes the pair projection on a tail of the singleton orbit. The local update can even depend on time. -/",
"theorem no_tail_uniform_pair_update (r T : Nat)",
"    (update : Nat → (Int → Bool) → Bool) (respects :",
"      ∀ t (u v : Int → Bool), (∀ j : Int, -(r:Int) ≤ j → j ≤ r → u j = v j) →",
"        update t u = update t v) :",
"    ¬ ∀ t, T ≤ t → ∀ x : Int, pair (t+1) x = update t (fun j => pair t (x+j)) := by",
"  intro works",
"  obtain ⟨t,a,b,ht,eq,diff⟩ := late_pair_window_collision r T",
"  apply diff",
"  rw [works t ht a, works t ht b]",
"  exact respects t _ _ eq",
"",
"#print axioms late_pair_window_collision",
"#print axioms no_tail_uniform_pair_update",
"end Rule30Submission"
}, "\n"] <> "\n", "ProjectDir" -> $Rule30PrizeKit]
```

## Formal checks with LeanLink

The headline theorems, in Lean's own words:

`late_pair_window_collision`:

```wl
rule30Submission["Rule30Submission.late_pair_window_collision"]["TypeForm"]
```

`no_tail_uniform_pair_update`:

```wl
rule30Submission["Rule30Submission.no_tail_uniform_pair_update"]["TypeForm"]
```

Their axioms:

```wl
AssociationMap[rule30Submission[#]["Axioms"] &, {"Rule30Submission.late_pair_window_collision", "Rule30Submission.no_tail_uniform_pair_update"}]
```

`"KernelCheck"` replays every declaration of the module through the Lean kernel, as the verifier does:

```wl
rule30Submission["Rule30Submission.late_pair_window_collision"]["KernelCheck"]
```

## What is not proved

This module does not claim anything about positions inside the light cone (see the deep version, `Rule30DeepPairProjection`), or Problem 1.

## References

- Rule 30 Prize, https://www.rule30prize.org/
- Wolfram Institute, Rule30PrizeKit, https://github.com/WolframInstitute/Rule30PrizeKit (module `Rule30PairProjection`)
- Kit pull request: https://github.com/WolframInstitute/Rule30PrizeKit/pull/681
- Earlier work of Tigran Nersissian on which this builds:
  - The Support-Set Calculus and the Algebra of Dyadic Blocks, https://doi.org/10.5281/zenodo.22747739
  - Diagonal Periods and Newton Supports of Rules 30, 86 and 135, https://arxiv.org/abs/2609.25077
  - Diagonal Bases and Diagonal Periods of Elementary Cellular Automata, https://arxiv.org/abs/2609.25078 (Theorem 6: the Newton support formula of the diagonals)
  - Graded Layers and Pair Sources in Rule 30, https://doi.org/10.5281/zenodo.22747649
  - Binomial Decimation and State Bounds for Rule 30, https://doi.org/10.5281/zenodo.22747521
  - Monotone Branch Rigidity in Conditional Cellular Automata (manuscript, 2026)
  - An exact algebraic framework for Rule 30 (Wolfram Community, March 2026), https://community.wolfram.com/groups/-/m/t/3647733
