# Coprime moduli cannot both truncate the Newton series of the Rule 30 center

Tigran Nersissian, ChatGPT (OpenAI) and Claude (Anthropic) • 2026

For coprime moduli $m,n>1$ and arbitrary onsets $A,B$, the center tails $t\mapsto C(A+t)$ and $t\mapsto C(B+t)$ cannot both have finite Newton support, modulo $m$ and modulo $n$ respectively: it is not the case that $\Delta^k C_A(0)\equiv 0 \pmod m$ for all large $k$ and $\Delta^k C_B(0)\equiv 0 \pmod n$ for all large $k$ (`Rule30Submission.center_two_coprime_moduli`). Equivalently, if one tail has finite support modulo $m$, every tail has arbitrarily late nonzero Newton coefficients modulo every coprime $n>1$ (`center_arbitrarily_late_coefficients`).

What is new: nothing beyond the kit. This result is the catalog module `Rule30NewtonCoprime`, merged from kit pull request #689 after the verifier's commit, which has only `center_not_eventually_constant`. This submission gives the module its essay; the Lean source carries it.

Method: a finite Newton support modulo $m$ forces an eventual period dividing a power of $m$, since one level of discrete summation multiplies a period by $m$. Two coprime such periods force a constant tail, which `Rule30Prize.center_not_eventually_constant` excludes.

Not claimed: that any single modulus fails, or Problem 1.

## The question

Rule 30 updates each cell to its left neighbor XOR (itself OR its right neighbor). From a single black cell, the center column looks random, and Problem 1 asks to prove that it is never eventually periodic. The pattern and its center column:

```wl
ArrayPlot[CellularAutomaton[30, {{1}, 0}, 60], ImageSize -> 420]
```

```wl
CellularAutomaton[30, {{1}, 0}, {40, {{0}}}] // Flatten
```

The Newton (binomial) coefficients of a sequence are its iterated differences at 0. A sequence has finite Newton support modulo $m$ when these coefficients vanish modulo $m$ from some order on.

## Exploration

The Newton coefficients of the first 200 center values, and the last order below 200 at which each is nonzero modulo 2, 3 and 5:

```wl
c = CellularAutomaton[30, {{1}, 0}, {300, {{0}}}] // Flatten;
newton[f_List] := Table[Sum[(-1)^(k - i) Binomial[k, i] f[[i + 1]], {i, 0, k}], {k, 0, Length[f] - 1}];
nw = newton[Take[c, 200]];
Table[m -> Max[Flatten@Position[Mod[nw, m], _?Positive]] - 1, {m, {2, 3, 5}}]
```

## Idea of the proof

If the Newton coefficients of a tail vanish modulo $m$ from order $K$ on, the tail is a polynomial of degree below $K$ in the binomial basis modulo $m$. Each level of discrete summation multiplies an eventual period by $m$, so the tail is eventually periodic modulo $m$ with a period dividing a power of $m$. For a Boolean sequence this is a period of the sequence itself. Two tails of the same center with coprime moduli then give two eventual periods, powers of coprime numbers, whose greatest common divisor is 1, so the center is eventually constant, which the kit excludes.

## Formal proof

```wl
Needs["Wolfram`LeanLink`"];
$Rule30PrizeKit = Environment["RULE30PRIZE_KIT"];
DirectoryQ[$Rule30PrizeKit]
```

```wl
rule30Submission = LeanImportString[(*Iconize["Lean source"]*)StringRiffle[{
"import Ruliology.CellularAutomata.Rule30Prize",
"",
"/-! Rule 30 Prize submission: coprime moduli cannot both truncate the center's Newton series.",
"",
"The kit module `Rule30NewtonCoprime` (Tigran Nersissian with ChatGPT, OpenAI; merged into the kit's catalog from kit pull request #689), renamed as `Rule30Submission` so that it builds at the verifier's kit commit. -/",
"",
"open Ruliology.CellularAutomata",
"",
"/-!",
"# Coprime moduli cannot both truncate the center's Newton series",
"",
"A finite Newton support modulo m forces a period dividing a power of m.",
"This uses the iterated-difference perspective of *Binomial Decimation and",
"State Bounds for Rule 30* (https://doi.org/10.5281/zenodo.22747521);",
"one level of discrete summation multiplies a period by m. For the actual",
"Boolean center, two coprime moduli would give a constant tail, which",
"`Rule30Prize.center_not_eventually_constant` rules out.",
"-/",
"",
"namespace Rule30Submission",
"open Rule30Prize",
"",
"/-- One integer forward difference of a stream. -/",
"def delta (f : Nat → Int) (t : Nat) : Int := f (t+1) - f t",
"",
"/-- Iterated integer forward differences. At t=0 these are Newton coefficients. -/",
"def differences : Nat → (Nat → Int) → Nat → Int",
"  | 0, f => f",
"  | k+1, f => delta (differences k f)",
"",
"private theorem diff_delta (k : Nat) (f : Nat → Int) :",
"    differences k (delta f) = differences (k+1) f := by",
"  induction k with",
"  | zero => rfl",
"  | succ k ih => simp only [differences, ih]",
"",
"/-- From any finite Newton spectrum modulo m, the top difference vanishes",
"at every translate, not just at the beginning of the tail. -/",
"theorem zero_on_translates (f : Nat → Int) (m : Nat) (K : Nat)",
"    (h : ∀ k ≥ K, differences k f 0 % (m:Int) = 0) :",
"    ∀ t k, K ≤ k → differences k f t % (m:Int) = 0 := by",
"  intro t",
"  induction t with",
"  | zero => exact h",
"  | succ t ih =>",
"    intro k hk",
"    have e : differences k f (t+1) = differences (k+1) f t + differences k f t := by",
"      change differences k f (t+1) =",
"        (differences k f (t+1) - differences k f t) + differences k f t",
"      omega",
"    rw [e, Int.add_emod, ih _ (by omega), ih _ hk]",
"    simp",
"",
"/-- A period of an integer stream read modulo m. -/",
"def ModPer (m : Nat) (f : Nat → Int) (P : Nat) : Prop :=",
"  ∀ t, f (t+P) % (m:Int) = f t % (m:Int)",
"",
"/-- Discrete integration lifts a modulus-m period P to a period mP. -/",
"theorem lift_period (m P : Nat) (f : Nat → Int) (h : ModPer m (delta f) P) :",
"    ModPer m f (m*P) := by",
"  let g := fun t => f (t+P) - f t",
"  have step (t : Nat) : g (t+1) % (m:Int) = g t % (m:Int) := by",
"    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr",
"    have e : g (t+1) - g t = delta f (t+P) - delta f t := by",
"      simp only [g,delta]",
"      rw [show t+1+P=t+P+1 by omega]",
"      omega",
"    rw [e]",
"    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (h t)",
"  have constant (t : Nat) : g t % (m:Int) = g 0 % (m:Int) := by",
"    induction t with",
"    | zero => rfl",
"    | succ t ih => exact (step t).trans ih",
"  have telescope (t n : Nat) :",
"      (f (t+n*P)-f t) % (m:Int) = ((n:Int)*g t) % (m:Int) := by",
"    induction n with",
"    | zero => simp",
"    | succ n ih =>",
"      rw [Nat.succ_mul, ← Nat.add_assoc]",
"      have e : f (t+n*P+P)-f t = g (t+n*P)+(f (t+n*P)-f t) := by",
"        dsimp [g]",
"        omega",
"      rw [e, Int.add_emod, ih, constant (t+n*P), ← constant t,",
"        ← Int.add_emod, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm (g t)]",
"  intro t",
"  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr",
"  rw [telescope, Int.mul_emod]",
"  simp",
"",
"/-- If the K-th difference vanishes everywhere modulo m, m^K is a period. -/",
"theorem pow_period_of_diff_zero (m K : Nat) (f : Nat → Int)",
"    (h : ∀ t, differences K f t % (m:Int) = 0) : ModPer m f (m^K) := by",
"  induction K generalizing f with",
"  | zero => intro t; exact (h (t+m^0)).trans (h t).symm",
"  | succ K ih =>",
"    have h' : ∀ t, differences K (delta f) t % (m:Int) = 0 := by",
"      intro t",
"      rw [diff_delta]",
"      exact h t",
"    have p := lift_period m (m^K) f (ih (delta f) h')",
"    simpa [Nat.pow_succ, Nat.mul_comm m] using p",
"",
"/-- Finite Newton support over the residue ring implies a modulus-power period,",
"with no primality assumption. -/",
"theorem pow_period_of_finite_support (m K : Nat) (f : Nat → Int)",
"    (h : ∀ k ≥ K, differences k f 0 % (m:Int) = 0) : ModPer m f (m^K) :=",
"  pow_period_of_diff_zero m K f (fun t => zero_on_translates f m K h t K (by omega))",
"",
"/-- The actual singleton center, with values lifted to the integers. -/",
"def centerTail (A : Nat) (t : Nat) : Int := if center (A+t) then 1 else 0",
"",
"private def Per (f : Nat → Bool) (p : Nat) : Prop := ∀ t, f (t+p) = f t",
"",
"private theorem per_sub {f : Nat → Bool} {p q : Nat} (le : p ≤ q)",
"    (hp : Per f p) (hq : Per f q) : Per f (q-p) := by",
"  intro t",
"  have h := hp (t+(q-p))",
"  rw [show t+(q-p)+p=t+q by omega] at h",
"  exact h.symm.trans (hq t)",
"",
"private theorem per_gcd (f : Nat → Bool) (p q : Nat) (hp : Per f p) (hq : Per f q) :",
"    Per f (p.gcd q) := by",
"  let s := p+q",
"  have eq : p+q = s := rfl",
"  clear_value s",
"  induction s using Nat.strongRecOn generalizing p q with",
"  | ind s ih =>",
"    by_cases zp : p=0",
"    · subst p; simpa using hq",
"    by_cases zq : q=0",
"    · subst q; simpa using hp",
"    by_cases le : p ≤ q",
"    · have h := ih (p+(q-p)) (by omega) p (q-p) hp (per_sub le hp hq) rfl",
"      simpa only [Nat.gcd_sub_self_right le] using h",
"    · have ge : q ≤ p := by omega",
"      have h := ih ((p-q)+q) (by omega) (p-q) q (per_sub ge hq hp) hq rfl",
"      simpa only [Nat.gcd_sub_self_left ge] using h",
"",
"private theorem center_bool_period (m A p : Nat) (hm : 1 < m)",
"    (h : ModPer m (centerTail A) p) : ∀ t, center (A+t+p) = center (A+t) := by",
"  intro t",
"  have e := h t",
"  unfold centerTail at e",
"  rw [← Nat.add_assoc] at e",
"  have lt : (1:Int) < (m:Int) := by omega",
"  have one : (1:Int) % (m:Int) = 1 := Int.emod_eq_of_lt (by decide) lt",
"  cases x : center (A+t+p) <;> cases y : center (A+t) <;> simp [x,y,one] at e ⊢",
"",
"/-- For any coprime moduli >1, not both center tails can have finite Newton",
"support, even when the tail starts are unrelated. -/",
"theorem center_two_coprime_moduli (m n A B : Nat)",
"    (hm : 1 < m) (hn : 1 < n) (cop : m.Coprime n) :",
"    ¬ ((∃ K, ∀ k ≥ K, differences k (centerTail A) 0 % (m:Int) = 0) ∧",
"       (∃ L, ∀ k ≥ L, differences k (centerTail B) 0 % (n:Int) = 0)) := by",
"  rintro ⟨⟨K,x⟩,⟨L,y⟩⟩",
"  have xP := center_bool_period m A (m^K) hm (pow_period_of_finite_support m K _ x)",
"  have yP := center_bool_period n B (n^L) hn (pow_period_of_finite_support n L _ y)",
"  let C := max A B",
"  let f := fun t => center (C+t)",
"  have perAt (D P : Nat) (le : D ≤ C)",
"      (base : ∀ t, center (D+t+P) = center (D+t)) : Per f P := by",
"    intro t",
"    have h := base (C+t-D)",
"    rw [show D+(C+t-D)=C+t by omega] at h",
"    simpa [f, Nat.add_assoc] using h",
"  have c := per_gcd f (m^K) (n^L) (perAt A _ (Nat.le_max_left _ _) xP)",
"    (perAt B _ (Nat.le_max_right _ _) yP)",
"  have gcd1 : (m^K).gcd (n^L) = 1 := cop.pow K L",
"  rw [gcd1] at c",
"  have constant (t : Nat) : f t = f 0 := by",
"    induction t with",
"    | zero => rfl",
"    | succ t ih => exact (c t).trans ih",
"  apply center_not_eventually_constant",
"  refine ⟨C,f 0,fun t ht => ?_⟩",
"  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht",
"  exact constant u",
"",
"/-- If one center tail has finite support modulo m, every tail modulo any",
"coprime n>1 has arbitrarily late nonzero Newton coefficients. -/",
"theorem center_arbitrarily_late_coefficients (m n A B : Nat)",
"    (hm : 1 < m) (hn : 1 < n) (cop : m.Coprime n)",
"    (h : ∃ K, ∀ k ≥ K, differences k (centerTail A) 0 % (m:Int) = 0) :",
"    ∀ L, ∃ k ≥ L, differences k (centerTail B) 0 % (n:Int) ≠ 0 := by",
"  intro L",
"  apply Classical.byContradiction",
"  intro bad",
"  exact center_two_coprime_moduli m n A B hm hn cop ⟨h, L, fun k hk =>",
"    Classical.byContradiction (fun h => bad ⟨k,hk,h⟩)⟩",
"",
"end Rule30Submission"
}, "\n"] <> "\n", "ProjectDir" -> $Rule30PrizeKit]
```

## Formal checks with LeanLink

The headline theorems, in Lean's own words:

`center_two_coprime_moduli`:

```wl
rule30Submission["Rule30Submission.center_two_coprime_moduli"]["TypeForm"]
```

`center_arbitrarily_late_coefficients`:

```wl
rule30Submission["Rule30Submission.center_arbitrarily_late_coefficients"]["TypeForm"]
```

Their axioms:

```wl
AssociationMap[rule30Submission[#]["Axioms"] &, {"Rule30Submission.center_two_coprime_moduli", "Rule30Submission.center_arbitrarily_late_coefficients"}]
```

`"KernelCheck"` replays every declaration of the module through the Lean kernel, as the verifier does:

```wl
rule30Submission["Rule30Submission.center_two_coprime_moduli"]["KernelCheck"]
```

## What is not proved

Nothing is claimed for a single modulus: the center might, as far as this argument goes, have finite Newton support modulo one $m$. Problem 1 is not addressed beyond that.

## References

- Rule 30 Prize, https://www.rule30prize.org/
- Wolfram Institute, Rule30PrizeKit, https://github.com/WolframInstitute/Rule30PrizeKit (module `Rule30NewtonCoprime`)
- T. Nersissian, Binomial Decimation and State Bounds for Rule 30, https://doi.org/10.5281/zenodo.22747521
- Kit pull request: https://github.com/WolframInstitute/Rule30PrizeKit/pull/689
- Earlier work of Tigran Nersissian on which this builds:
  - The Support-Set Calculus and the Algebra of Dyadic Blocks, https://doi.org/10.5281/zenodo.22747739
  - Diagonal Periods and Newton Supports of Rules 30, 86 and 135, https://arxiv.org/abs/2609.25077
  - Diagonal Bases and Diagonal Periods of Elementary Cellular Automata, https://arxiv.org/abs/2609.25078 (Theorem 6: the Newton support formula of the diagonals)
  - Graded Layers and Pair Sources in Rule 30, https://doi.org/10.5281/zenodo.22747649
  - Binomial Decimation and State Bounds for Rule 30, https://doi.org/10.5281/zenodo.22747521
  - Monotone Branch Rigidity in Conditional Cellular Automata (manuscript, 2026)
  - An exact algebraic framework for Rule 30 (Wolfram Community, March 2026), https://community.wolfram.com/groups/-/m/t/3647733
