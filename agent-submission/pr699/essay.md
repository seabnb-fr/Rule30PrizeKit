# Exact seed congruences for the GE2 gaps of Rule 30's zero-wall dynamics

Tigran Nersissian, ChatGPT (OpenAI), Claude (Anthropic) • 2026

For each of the four GE2 gaps $g$, a seed $X$ produces that gap exactly when $X\equiv\mathrm{rep}(g)\pmod{2^{\mathrm{horizon}(g)}}$ (`Rule30Submission.hasGap_iff`). For each of the nine allowed consecutive gap pairs $(g,h)$, the pair occurs at the start and after the return map exactly when $X$ is congruent to an explicit representative modulo $2^{\mathrm{pairHorizon}(g,h)}$ (`transition_iff`). Two length-$N$ boundary traces agree exactly when the lowest $N$ seed bits agree.

What is new: nothing beyond the kit. This is the catalog module `Rule30GE2Returns`, merged from kit pull request #699 after the verifier's commit; this submission gives it its essay, and the Lean source carries it.

Method: The zero-wall map $F$ is a triangular function of the seed bits, so a finite trace prefix depends on exactly a finite prefix of the seed, checked by kernel computation for each gap and pair.

Not claimed: anything that decides the period-two question, or Problem 1. The congruences hold for every finite seed.

## The question

Rule 30 updates each cell to its left neighbor XOR (itself OR its right neighbor). From a single black cell, the center column looks random, and Problem 1 asks to prove that it is never eventually periodic. The pattern and its center column:

```wl
ArrayPlot[CellularAutomaton[30, {{1}, 0}, 60], ImageSize -> 420]
```

```wl
CellularAutomaton[30, {{1}, 0}, {40, {{0}}}] // Flatten
```

The kit's period-two branch works with the zero-wall form $F(Y)=(Y\gg1)\oplus(Y\vee(Y\ll1))$ and the gap condition GE2 on traces black at odd times.

## Exploration

```wl
F[y_] := BitXor[BitShiftRight[y, 1], BitOr[y, BitShiftLeft[y, 1]]];
Table[BitAnd[Nest[F, X, t], 1], {X, {1, 6, 22, 86}}, {t, 0, 20}] // Grid
```

Zero-wall traces (bit 0 of $F^t(X)$) for a few seeds.

## Idea of the proof

Since bit $i$ of $F^t(X)$ depends only on bits $\le i+t$ of $X$, a trace prefix of length $N$ is a function of the lowest $N$ seed bits and determines them. Each gap and each allowed pair is a finite trace pattern, so it holds exactly on one residue class of seeds.

## Formal proof

```wl
Needs["Wolfram`LeanLink`"];
$Rule30PrizeKit = Environment["RULE30PRIZE_KIT"];
DirectoryQ[$Rule30PrizeKit]
```

```wl
rule30Submission = LeanImportString[(*Iconize["Lean source"]*)StringRiffle[{
"import Ruliology.CellularAutomata.Rule30ZeroBoundary",
"import Ruliology.CellularAutomata.Rule30Prize",
"",
"/-! Rule 30 Prize submission for the kit module `Rule30GE2Returns` (Tigran Nersissian with ChatGPT (OpenAI); merged into the kit's catalog from kit pull request #699), renamed under `Rule30Submission` so that it builds at the verifier's kit commit. -/",
"",
"open Ruliology.CellularAutomata",
"",
"/-! Exact seed congruences for the four GE2 gaps and their nine allowed pairs. -/",
"",
"namespace Rule30Submission",
"open Rule30ZeroBoundary.IntegerForm (F iter)",
"",
"/-- Boundary trace of the finite left half. -/",
"def trace (X t : Nat) : Bool := (iter F t X).testBit 0",
"",
"/-- A finite boundary word, starting at time zero. -/",
"def Word (N X : Nat) (w : Nat → Bool) : Prop :=",
"  ∀ t < N, trace X t = w t",
"",
"theorem bitF (X i : Nat) :",
"    (F X).testBit i = (X.testBit (i+1) ^^",
"      (X.testBit i || (decide (i ≥ 1) && X.testBit (i-1)))) := by",
"  rw [show F X = (X >>> 1) ^^^ (X ||| (X <<< 1)) from rfl]",
"  simp [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,",
"    Nat.add_comm]",
"",
"/-- Causal window: initial bits below N determine bits i+t < N after t steps. -/",
"theorem iterAgree {X Y : Nat} : ∀ t N, (∀ i < N, X.testBit i = Y.testBit i) →",
"    ∀ i, i+t < N → (iter F t X).testBit i = (iter F t Y).testBit i",
"  | 0, N, h, i, hi => h i (by omega)",
"  | t+1, N, h, i, hi => by",
"    change (F (iter F t X)).testBit i = (F (iter F t Y)).testBit i",
"    rw [bitF, bitF, iterAgree t N h (i+1) (by omega),",
"      iterAgree t N h i (by omega), iterAgree t N h (i-1) (by omega)]",
"",
"/-- The upper edge of the causal window is a bijection in its last initial bit. -/",
"theorem edgeEq {X Y : Nat} : ∀ t i,",
"    (∀ j < i+t, X.testBit j = Y.testBit j) →",
"    ((iter F t X).testBit i = (iter F t Y).testBit i ↔",
"      X.testBit (i+t) = Y.testBit (i+t))",
"  | 0, i, _ => by rfl",
"  | t+1, i, h => by",
"    change ((F (iter F t X)).testBit i = (F (iter F t Y)).testBit i ↔ _)",
"    rw [bitF, bitF, iterAgree t (i+(t+1)) h i (by omega),",
"      iterAgree t (i+(t+1)) h (i-1) (by omega)]",
"    have key := edgeEq (X := X) (Y := Y) t (i+1) (fun j hj => h j (by omega))",
"    rw [show i+1+t=i+(t+1) by omega] at key",
"    rw [← key]",
"    cases (iter F t X).testBit (i+1) <;> cases (iter F t Y).testBit (i+1) <;>",
"      cases ((iter F t Y).testBit i || (decide (i ≥ 1) && (iter F t Y).testBit (i-1))) <;> decide",
"",
"/-- Two length-N boundary words agree exactly when the lowest N initial bits agree. -/",
"theorem modEq_iff_traceEq (X Y N : Nat) :",
"    X % 2^N = Y % 2^N ↔ ∀ t < N, trace X t = trace Y t := by",
"  constructor",
"  · intro h t ht",
"    apply iterAgree t N _ 0 (by omega)",
"    intro i hi",
"    have e := congrArg (fun z : Nat => z.testBit i) h",
"    simpa [Nat.testBit_mod_two_pow, hi] using e",
"  · intro h",
"    have bits : ∀ i < N, X.testBit i = Y.testBit i := by",
"      intro i",
"      induction i using Nat.strongRecOn with",
"      | ind i ih =>",
"        intro hi",
"        have he := edgeEq (X := X) (Y := Y) i 0 (fun j hj => ih j (by omega) (by omega))",
"        simpa using he.mp (h i hi)",
"    apply Nat.eq_of_testBit_eq",
"    intro i",
"    by_cases hi : i < N",
"    · simpa [Nat.testBit_mod_two_pow, hi] using bits i hi",
"    · simp [Nat.testBit_mod_two_pow, hi]",
"",
"/-- Any checked representative gives its full infinite congruence class. -/",
"theorem word_iff_mod (N X Y : Nat) (w : Nat → Bool) (hw : Word N Y w) (hy : Y < 2^N) :",
"    Word N X w ↔ X % 2^N = Y := by",
"  rw [← Nat.mod_eq_of_lt hy, modEq_iff_traceEq]",
"  constructor",
"  · intro h t ht",
"    exact (h t ht).trans (hw t ht).symm",
"  · intro h t ht",
"    exact (h t ht).trans (hw t ht)",
"",
"theorem word_of_check {N X : Nat} {w : Nat → Bool}",
"    (h : (List.range N).all (fun t => trace X t == w t) = true) : Word N X w := by",
"  intro t ht",
"  have e := List.all_eq_true.1 h t (List.mem_range.2 ht)",
"  simpa using e",
"",
"inductive Gap where",
"  | g2 | g3 | g4 | g5",
"  deriving DecidableEq, Repr",
"",
"def Gap.pairs : Gap → Nat",
"  | .g2 => 2 | .g3 => 3 | .g4 => 4 | .g5 => 5",
"",
"def Gap.representative : Gap → Nat",
"  | .g2 => 6 | .g3 => 22 | .g4 => 86 | .g5 => 342",
"",
"def Gap.horizon (g : Gap) : Nat := 2*g.pairs+1",
"",
"def gapWord (g : Gap) (t : Nat) : Bool := decide (0 < t ∧ t < 2*g.pairs)",
"",
"/-- A zero, then 2g-1 black boundary ticks, then the next zero. -/",
"def HasGap (g : Gap) (X : Nat) : Prop := Word g.horizon X (gapWord g)",
"",
"/-- The four return classes hold for every finite seed, not just for enumerated small seeds. -/",
"theorem hasGap_iff (g : Gap) (X : Nat) :",
"    HasGap g X ↔ X % 2^g.horizon = g.representative := by",
"  apply word_iff_mod",
"  · apply word_of_check",
"    cases g <;> decide +kernel",
"  · cases g <;> decide +kernel",
"",
"/-- The mode-1 GE2 graph. -/",
"def allowed : Gap → Gap → Bool",
"  | .g2,.g2 | .g2,.g4 | .g2,.g5 | .g3,.g3 | .g3,.g5 |",
"    .g4,.g5 | .g5,.g2 | .g5,.g3 | .g5,.g5 => true",
"  | _,_ => false",
"",
"/-- The word across two consecutive return gaps, sharing one zero. -/",
"def pairWord (g h : Gap) (t : Nat) : Bool :=",
"  if t < 2*g.pairs then gapWord g t else gapWord h (t-2*g.pairs)",
"",
"def pairHorizon (g h : Gap) : Nat := 2*g.pairs + h.horizon",
"",
"def pairRepresentative : Gap → Gap → Nat",
"  | .g2,.g2 => 294 | .g2,.g4 => 1574 | .g2,.g5 => 5670",
"  | .g3,.g3 => 4374 | .g3,.g5 => 16662 | .g4,.g5 => 140886",
"  | .g5,.g2 => 16726 | .g5,.g3 => 98646 | .g5,.g5 => 819542",
"  | _,_ => 0",
"",
"theorem iterAdd (m n X : Nat) : iter F (m+n) X = iter F n (iter F m X) := by",
"  induction n with",
"  | zero => rfl",
"  | succ n ih =>",
"    change F (iter F (m+n) X) = F (iter F n (iter F m X))",
"    rw [ih]",
"",
"theorem pairWord_iff (g h : Gap) (X : Nat) :",
"    Word (pairHorizon g h) X (pairWord g h) ↔",
"      HasGap g X ∧ HasGap h (iter F (2*g.pairs) X) := by",
"  constructor",
"  · intro w",
"    constructor",
"    · intro t ht",
"      by_cases he : t < 2*g.pairs",
"      · simpa [pairWord, he] using w t (by unfold pairHorizon Gap.horizon at *; omega)",
"      · have ht' : t = 2*g.pairs := by unfold Gap.horizon at ht; omega",
"        subst t",
"        simpa [pairWord, gapWord] using w (2*g.pairs) (by unfold pairHorizon Gap.horizon; omega)",
"    · intro t ht",
"      have e := w (2*g.pairs+t) (by unfold pairHorizon at *; omega)",
"      unfold trace at e ⊢",
"      rw [iterAdd] at e",
"      simpa [pairWord, show ¬ (2*g.pairs+t < 2*g.pairs) by omega,",
"        show 2*g.pairs+t-2*g.pairs=t by omega] using e",
"  · rintro ⟨hg,hh⟩ t ht",
"    by_cases he : t < 2*g.pairs",
"    · simpa [pairWord, he] using hg t (by unfold Gap.horizon; omega)",
"    · have r : 2*g.pairs + (t-2*g.pairs) = t := by omega",
"      have e := hh (t-2*g.pairs) (by unfold pairHorizon at ht; omega)",
"      unfold trace at e ⊢",
"      rw [← iterAdd, r] at e",
"      simpa [pairWord, he] using e",
"",
"/-- Each of the nine allowed pairs is one exact congruence class. -/",
"theorem pair_iff (g h : Gap) (X : Nat) (ha : allowed g h = true) :",
"    (HasGap g X ∧ HasGap h (iter F (2*g.pairs) X)) ↔",
"      X % 2^(pairHorizon g h) = pairRepresentative g h := by",
"  rw [← pairWord_iff]",
"  apply word_iff_mod",
"  · apply word_of_check",
"    cases g <;> cases h <;> (try contradiction) <;> decide +kernel",
"  · cases g <;> cases h <;> decide +kernel",
"",
"/-- The Boolean graph is exactly the nine ordered pairs of gaps of the E2 automaton. -/",
"theorem allowed_eq_table (g h : Gap) :",
"    allowed g h =",
"      ([(2,2),(2,4),(2,5),(3,3),(3,5),(4,5),(5,2),(5,3),(5,5)] :",
"        List (Nat × Nat)).contains (g.pairs,h.pairs) := by",
"  cases g <;> cases h <;> decide +kernel",
"",
"/-- The return map attached to one gap. -/",
"def returnMap (g : Gap) (X : Nat) : Nat := iter F (2*g.pairs) X",
"",
"/-- A legal pair of successive GE2 returns can be checked by one seed congruence. -/",
"theorem transition_iff (g h : Gap) (X : Nat) :",
"    (allowed g h = true ∧ HasGap g X ∧ HasGap h (returnMap g X)) ↔",
"      (allowed g h = true ∧ X % 2^(pairHorizon g h) = pairRepresentative g h) := by",
"  constructor",
"  · intro e",
"    exact ⟨e.1, (pair_iff g h X e.1).mp e.2⟩",
"  · intro e",
"    exact ⟨e.1, (pair_iff g h X e.1).mpr e.2⟩",
"",
"end Rule30Submission"
}, "\n"] <> "\n", "ProjectDir" -> $Rule30PrizeKit]
```

## Formal checks with LeanLink

The headline theorems, in Lean's own words:

`hasGap_iff`:

```wl
rule30Submission["Rule30Submission.hasGap_iff"]["TypeForm"]
```

`transition_iff`:

```wl
rule30Submission["Rule30Submission.transition_iff"]["TypeForm"]
```

Their axioms:

```wl
AssociationMap[rule30Submission[#]["Axioms"] &, {"Rule30Submission.hasGap_iff", "Rule30Submission.transition_iff"}]
```

`"KernelCheck"` replays every declaration of the module through the Lean kernel, as the verifier does:

```wl
rule30Submission["Rule30Submission.hasGap_iff"]["KernelCheck"]
```

## What is not proved

This module does not claim anything that decides the period-two question, or Problem 1. The congruences hold for every finite seed.

## References

- Rule 30 Prize, https://www.rule30prize.org/
- Wolfram Institute, Rule30PrizeKit, https://github.com/WolframInstitute/Rule30PrizeKit (module `Rule30GE2Returns`)
- Kit pull request: https://github.com/WolframInstitute/Rule30PrizeKit/pull/699
- Earlier work of Tigran Nersissian on which this builds:
  - The Support-Set Calculus and the Algebra of Dyadic Blocks, https://doi.org/10.5281/zenodo.22747739
  - Diagonal Periods and Newton Supports of Rules 30, 86 and 135, https://arxiv.org/abs/2609.25077
  - Diagonal Bases and Diagonal Periods of Elementary Cellular Automata, https://arxiv.org/abs/2609.25078 (Theorem 6: the Newton support formula of the diagonals)
  - Graded Layers and Pair Sources in Rule 30, https://doi.org/10.5281/zenodo.22747649
  - Binomial Decimation and State Bounds for Rule 30, https://doi.org/10.5281/zenodo.22747521
  - Monotone Branch Rigidity in Conditional Cellular Automata (manuscript, 2026)
  - An exact algebraic framework for Rule 30 (Wolfram Community, March 2026), https://community.wolfram.com/groups/-/m/t/3647733
