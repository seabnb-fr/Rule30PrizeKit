module

public import Ruliology.CellularAutomata.Rule30DyadicStarts
public import Ruliology.CellularAutomata.Rule30NeighbourAges
public import Ruliology.CellularAutomata.Rule30GE2Growth
public import Ruliology.CellularAutomata.Rule30PeriodTwoWesternErrors
public import Ruliology.CellularAutomata.Rule30ThreeBlockLanguage
public import Ruliology.CellularAutomata.Rule30SingletonTraceRigidity
public import Ruliology.CellularAutomata.Rule30EditedTraceResets

/-! One entry point for eventual period 2 of the singleton center column.

`PeriodTwo` is `∃ T₀, ∀ t ≥ T₀, center (t + 2) = center t`, constant tails included. The
theorems below only combine results proved elsewhere; none of them decides `PeriodTwo`.

* `equivalent_forms`: `¬ PeriodTwo` is the escape property of
  `Rule30SingletonPeriodTwoTarget`, the dyadic two-start test of `Rule30DyadicStarts`, and the
  Newton predictor condition of `Rule30NewtonEscape`.
* `language_chain`: the trace languages `Strong ⊂ Refined ⊂ GE2FamilyWords ⊂ GE2ThirtyWords`,
  each inclusion strict. `noSeed_chain`: the matching `NoSeed` hypotheses get weaker along the
  chain, and the weakest one, `Rule30ThreeBlockLanguage.NoSeed`, already excludes period 2.
* `sufficient`: seven conditions, each of which excludes period 2: the three-block `NoSeed`,
  the GE2 weight search at every budget, one late western word outside the cover, one late
  window miss, 158 281 late western words of width 76, low complexity of the even sources, and
  the absence of dyadic collisions.
* `consequences`: what an eventual period 2 forces at once: one cover and one window test for
  all late western words, the growth bound `7^N · #words ≤ 2890 · 8^N`, no long lag-2 returns
  in column −1, and, from an alternation age `T`, a lag-2 western error in every late
  ten-tick window, no swap-block tail, the three-block language on late white starts, the
  ternary scale failures, the impossibility of tripling a 98-periodic free right part, the
  rigidity of edited west traces, and, for an edit from a black age, a reset in one of three
  consecutive rows of the edited west half.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodTwoSynthesis
open Rule30Jen Rule30PeriodTwoWidth13
open Rule30SingletonPeriodTwoTarget Rule30NewtonEscape Rule30DyadicStarts
open Rule30PeriodTwoGE6Exclusions (GE2ThirtyWords NoSeedGE2ThirtyWords)
open Rule30PeriodTwoGapFamilies (GE2FamilyWords NoSeedGE2FamilyWords)
open Rule30SwapLanguage (Refined)
open Rule30ThreeBlockLanguage (Strong)

/-- Eventual period 2 of the center column, constant tails included. -/
abbrev PeriodTwo : Prop :=
  ∃ T₀, ∀ t, t ≥ T₀ → Rule30Prize.center (t + 2) = Rule30Prize.center t

/-- Three restatements of the target. -/
theorem equivalent_forms :
    (¬ PeriodTwo ↔ Escape) ∧
    (¬ PeriodTwo ↔ ∀ M, ∃ k, M ≤ 2 ^ k ∧ Test (2 ^ k)) ∧
    (¬ PeriodTwo ↔ ∀ T, 0 < T → Passed T →
      (∃ n, T < 2 * n + 2 ∧ east T n ≠ predict (east T) n) ∨
      ∃ n, T < 2 * n + 3 ∧ oddSource (east T) n = true) :=
  ⟨escape_iff.symm, dyadic_iff, escape_iff.symm.trans predictor_iff⟩

/-- The trace languages used against period 2, from the largest to the smallest. Every
inclusion is strict. -/
theorem language_chain :
    (∀ b m, Strong b m → Refined b m) ∧
    (∀ b m, Refined b m → GE2FamilyWords b m) ∧
    (∀ b m, GE2FamilyWords b m → GE2ThirtyWords b m) ∧
    (∃ b, (∀ m, Refined b m) ∧ ¬ Strong b 133) ∧
    (∃ b, (∀ m, GE2FamilyWords b m) ∧ ¬ ∀ m, Refined b m) ∧
    (∃ b, (∀ m, GE2ThirtyWords b m) ∧ ¬ ∀ m, GE2FamilyWords b m) := by
  refine ⟨fun _ _ h => h.1, fun _ _ h => h.1, fun _ _ h => h.1,
    Rule30ThreeBlockLanguage.strict, ?_,
    Rule30PeriodTwoGapFamilies.strict_refinement_GE2FamilyWords_lt_GE2ThirtyWords.2⟩
  let c : Nat → Bool := fun _ => true
  obtain ⟨all, not⟩ := Rule30SwapLanguage.strict c 0 rfl
  exact ⟨Rule30PeriodTwoSwapBlocks.tape c, all, fun h => not (h _)⟩

/-- The `NoSeed` hypotheses along the chain. Each implies the next one, and the last one
excludes period 2. -/
theorem noSeed_chain :
    (NoSeedGE2 → NoSeedGE2ThirtyWords) ∧
    (NoSeedGE2ThirtyWords → NoSeedGE2FamilyWords) ∧
    (NoSeedGE2FamilyWords → Rule30SwapLanguage.NoSeed) ∧
    (Rule30SwapLanguage.NoSeed → Rule30ThreeBlockLanguage.NoSeed) ∧
    (Rule30ThreeBlockLanguage.NoSeed → ¬ PeriodTwo) :=
  ⟨fun h X hX => h X (fun m => (hX m).1),
   fun h X hX => h X (fun m => (hX m).1),
   fun h X hX => h X (fun m => (hX m).1),
   fun h X hX => h X (fun m => (hX m).1),
   Rule30ThreeBlockLanguage.exclude_of_noSeed⟩

/-- Seven conditions, each sufficient to exclude period 2. -/
theorem sufficient :
    (Rule30ThreeBlockLanguage.NoSeed → ¬ PeriodTwo) ∧
    ((∀ k, 21 ≤ k → ∃ n, Rule30GE2Budget.dead n 1 0 10 k = true) → ¬ PeriodTwo) ∧
    ((∀ B, ∃ t, t ≥ B ∧ ∃ N, ¬ rowNat t % 2 ^ N ∈ Rule30GE2Cover.cover N) → ¬ PeriodTwo) ∧
    ((∀ B, ∃ t, t ≥ B ∧ ¬ Rule30GE2Window.Window (rowNat t)) → ¬ PeriodTwo) ∧
    ((∀ B, Rule30GE2Variety.Many rowNat B 76 158280) → ¬ PeriodTwo) ∧
    ((∀ T, 0 < T → Passed T →
        Rule30WhitePhaseComplexity.Low (evenSource (east T))) → ¬ PeriodTwo) ∧
    ((∀ M, ∃ k, M ≤ 2 ^ k ∧ ∀ A, 2 ^ k ≤ A → A ≤ 2 ^ k + 1 → Passed A →
        ∀ n, 2 ^ k ≤ n → n < 2 * 2 ^ k + A / 2 →
          newton (east A) n = true → evenSource (east A) n = false) → ¬ PeriodTwo) :=
  ⟨Rule30ThreeBlockLanguage.exclude_of_noSeed,
   fun h => not_eventually_period_two_of_noSeed_GE2 (Rule30GE2Budget.schedule h),
   Rule30GE2Cover.exclude_of_escape,
   Rule30GE2Window.exclude_of_misses,
   Rule30GE2Variety.exclude_by_76,
   Rule30NewtonObstruction.escape_of_low,
   dyadic_no_collision⟩

/-- What an eventual period 2 forces, all at once. -/
theorem consequences (per : PeriodTwo) :
    (∃ B, ∀ t, t ≥ B → ∀ N, rowNat t % 2 ^ N ∈ Rule30GE2Cover.cover N) ∧
    (∃ B, ∀ t, t ≥ B → Rule30GE2Window.Window (rowNat t)) ∧
    (∃ B, ∀ N (words : List Nat), words.Nodup →
      (∀ w, w ∈ words → ∃ t, t ≥ B ∧ rowNat t % 2 ^ N = w) →
        7 ^ N * words.length ≤ 8 ^ N * 2890) ∧
    ¬ Rule30ClockEntry.LongReturns 2 ∧
    ∃ T, AltFrom T ∧
      (∃ B, ∀ t, B ≤ t → ∃ k, t < k ∧ k ≤ t + 10 ∧ ¬ Rule30ClockEntry.West 2 k) ∧
      (∀ s c, ¬ ∀ t, cell (T + 2 * s + 1 + t) (-1) = Rule30PeriodTwoSwapBlocks.tape c t) ∧
      (∃ K, ∀ k, k ≥ K → cell (T + 2 * k + 1) (-1) = false →
        ∀ m, Strong (fun t => cell (T + 2 * k + 1 + t) (-1)) m) ∧
      (∀ m, ∃ K, ∀ k, k ≥ K → Rule30SingletonScales.Good 2 ((T + 1) % 2) m k) ∧
      (∀ A (f : Nat → Bool), (∀ t, f (t + 98) = f t) →
        ¬ ∀ j t, A + 98 * (3 ^ j + 1) ≤ t → t < A + 98 * 3 ^ (j + 1) →
          Rule30GapRepetitions.freeRight t = f t) ∧
      (∀ k d E (v : Nat → Bool), T + 2 * k + 1 ≤ d →
        (∀ t, t < d → v t = cell (T + 2 * k + 1 + t) (-1)) →
        v d ≠ cell (T + 2 * k + 1 + d) (-1) →
        (∀ t, t ≥ E → v t = cell (T + 2 * k + 1 + t) (-1)) →
        ¬ ∃ X, ∀ t, Rule30GE2Returns.trace X t = v t) ∧
      (∀ k d E t (v : Nat → Bool), (∀ i, i < d → v i = cell (T + 2 * k + i) (-1)) →
        v d ≠ cell (T + 2 * k + d) (-1) →
        (∀ i, i ≥ E → v i = cell (T + 2 * k + i) (-1)) → T + 2 * k + 2 * (t + 1) ≤ d →
        ∃ i : Fin 3, ¬ Rule30ResetFreeStrip.EventuallyAvoidReset
          (Rule30ZeroBoundary.zrow (Rule30ZeroBoundary.lam v) (t + i.val))) := by
  obtain ⟨T₀, hp⟩ := per
  obtain ⟨T, alt⟩ := Rule30PeriodTwo.normalize (T0 := T₀) hp
  have alt' : Rule30PeriodTwoMass.AltFrom T := alt
  have cell_per : ∀ t, T₀ ≤ t → cell (t + 2) 0 = cell t 0 := hp
  refine ⟨Rule30GE2Cover.late_cover ⟨T₀, hp⟩, Rule30GE2Window.late_windows ⟨T₀, hp⟩,
    Rule30GE2Growth.west_growth_limit ⟨T₀, hp⟩,
    Rule30PeriodTwoWesternErrors.not_longReturns_two_of_alt T alt, T, alt,
    Rule30PeriodTwoWesternErrors.west_error_within_ten T alt,
    fun s c => Rule30SingletonSwapExclusion.no_singleton_swap_tail alt s c,
    Rule30ThreeBlockLanguage.necessary T alt,
    fun m => Rule30SingletonScales.alternating alt m,
    fun A f hf => Rule30SingletonScales.no_tripling (A := A) cell_per f hf,
    fun k d E v late early different suffix =>
      Rule30SingletonTraceRigidity.edited_singleton_west_no_finite_seed alt' late early
        different suffix, ?_⟩
  intro k d E t v early changed suffix late
  have altk : ∀ j, cell (T + 2 * k + 2 * j) 0 = true ∧ cell (T + 2 * k + 2 * j + 1) 0 = false :=
    fun j => by
      rw [show T + 2 * k + 2 * j = T + 2 * (k + j) by omega]
      exact alt (k + j)
  exact Rule30EditedTraceResets.singleton_edited_resets altk v early changed suffix late

end Ruliology.CellularAutomata.Rule30PeriodTwoSynthesis
