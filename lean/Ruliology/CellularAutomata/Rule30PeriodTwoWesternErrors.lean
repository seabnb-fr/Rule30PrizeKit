module

public import Ruliology.CellularAutomata.Rule30PeriodTwoSwapBlocks
public import Ruliology.CellularAutomata.Rule30ClockEntry

/-!
# Bounded western errors under a period-2 center

`Rule30ClockEntry` (Trevor Cappallo) compares the column `-1` with itself at lag `p` while the center
has period `p` (`Center T p`, `West p t`). Its criterion `returns_iff_last_error` says that arbitrarily
long, arbitrarily late runs of successful comparisons (`LongReturns p`) happen exactly when a two-sided
limit of late singleton windows has a last western error. It locates the obstruction to bounded gaps
between western errors, for every `p`.

For `p = 2` the gaps are bounded. If the center has period 2 from some tick on, then from some tick on
every 10 consecutive ticks contain a lag-2 error in the column `-1` (`west_error_within_ten`). So
`LongReturns 2` fails (`not_longReturns_two`) and no late singleton limit has a last error at lag 2
(`no_lastError_two`).

The proof uses the period-2 language of `Rule30PeriodTwoWidth13`. Late traces of the column `-1` satisfy
`GE2` (`lang_GE2`): black at the odd ticks of a pair, no two consecutive whites at the even ticks, and a
defined run of the gap automaton `E2`. Every state of that automaton is below 60 after one step
(`delta_lt`), and a direct check shows that none survives 10 ticks without a kick (`no_ten_quiet`). So
any 10 consecutive ticks contain a white at an even tick, and the even tick after it is black: the lag-2
comparison fails there.

A constant center is excluded by `center_not_eventually_constant`, and an alternating one is not excluded
here. Period 2 is not decided.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30PeriodTwoWesternErrors

open Rule30Jen Rule30Prize
open Rule30PeriodTwoWidth13 (AltFrom GE2 run run_succ delta_lt lang_GE2)
open Rule30PeriodTwoGE6Exclusions (exists_white_m1_after)
open Rule30PeriodTwoSwapBlocks (run_add)
open Rule30ClockEntry (Center West LongReturns SeedLimit LastError returns_iff_last_error)

/-- No state of the gap automaton below 60 survives 10 ticks without a kick. -/
theorem no_ten_quiet_check :
    (List.range 60).all (fun q => run 1 (fun _ => false) q 10 == none) = true := by
  decide +kernel

theorem no_ten_quiet {q : Nat} (hq : q < 60) : run 1 (fun _ => false) q 10 = none := by
  have h := List.all_eq_true.mp no_ten_quiet_check q (List.mem_range.mpr hq)
  simpa using h

/-- The states of the `E2` run are below 60. -/
theorem run_lt (k : Nat → Bool) : ∀ j q, run 1 k 10 j = some q → q < 60
  | 0, q, h => by simp [Rule30PeriodTwoWidth13.run] at h; omega
  | j + 1, q, h => by
    rw [run_succ] at h
    cases hj : run 1 k 10 j with
    | none => simp [hj] at h
    | some q' => simp only [hj, Option.bind_some] at h; exact delta_lt _ _ _ _ h

/-- A run only reads its inputs at the times `1 … n`. -/
theorem run_quiet (k : Nat → Bool) (q : Nat) : ∀ n, (∀ i, 1 ≤ i → i ≤ n → k i = false) →
    run 1 k q n = run 1 (fun _ => false) q n
  | 0, _ => rfl
  | n + 1, h => by
    rw [run_succ, run_succ, run_quiet k q n (fun i hi hin => h i hi (by omega)), h (n + 1) (by omega)
      (by omega)]

/-- **A kick within every 10 ticks.** If the `E2` run of `b` is defined up to `j + 10`, some time
`i` with `j < i ≤ j + 10` is even with `b i` white. -/
theorem kick_within_ten (b : Nat → Bool) (j : Nat)
    (hrun : (run 1 (fun s => s % 2 == 0 && !b s) 10 (j + 10)).isSome = true) :
    ∃ i, j < i ∧ i ≤ j + 10 ∧ i % 2 = 0 ∧ b i = false := by
  apply Classical.byContradiction
  intro hno
  have quiet : ∀ i, 1 ≤ i → i ≤ 10 → (fun s => s % 2 == 0 && !b s) (j + i) = false := by
    intro i hi hi10
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Bool.not_eq_false']
    by_cases h2 : (j + i) % 2 = 0
    · right
      cases hb : b (j + i)
      · exact absurd ⟨j + i, by omega, by omega, h2, hb⟩ hno
      · rfl
    · left; exact h2
  rw [run_add] at hrun
  cases hj : run 1 (fun s => s % 2 == 0 && !b s) 10 j with
  | none => simp [hj] at hrun
  | some q =>
    simp only [hj, Option.bind_some] at hrun
    rw [run_quiet _ q 10 quiet, no_ten_quiet (run_lt _ j q hj)] at hrun
    simp at hrun

/-- **Lag-2 errors within every 10 ticks.** If the center alternates from `T`, then from some tick
on every window of 10 consecutive ticks holds a tick `k` with `cell (k + 2) (-1) ≠ cell k (-1)`. -/
theorem west_error_within_ten (T : Nat) (hT : AltFrom T) :
    ∃ B, ∀ t, B ≤ t → ∃ k, t < k ∧ k ≤ t + 10 ∧ ¬ West 2 k := by
  obtain ⟨K, hK⟩ := lang_GE2 T hT
  obtain ⟨k0, hk0, hw⟩ := exists_white_m1_after T hT K
  refine ⟨T + 2 * k0 + 1, fun t ht => ?_⟩
  obtain ⟨⟨-, -, hpair⟩, hrun⟩ := hK k0 hk0 hw (t - (T + 2 * k0 + 1) + 13)
  obtain ⟨i, hi1, hi2, hev, hwi⟩ := kick_within_ten (fun s => cell (T + 2 * k0 + 1 + s) (-1))
    (t - (T + 2 * k0 + 1)) (hrun _ (by omega))
  refine ⟨T + 2 * k0 + 1 + i, by omega, by omega, fun hW => ?_⟩
  have hnext := hpair (i / 2) (by omega)
  rw [show 2 * (i / 2) = i by omega] at hnext
  simp only at hwi hnext
  rw [hwi, Bool.false_or] at hnext
  unfold West at hW
  rw [show T + 2 * k0 + 1 + i + 2 = T + 2 * k0 + 1 + (i + 2) by omega, hnext, hwi] at hW
  exact Bool.noConfusion hW

/-- Under alternation the runs of successful lag-2 comparisons are eventually shorter than 10. -/
theorem not_longReturns_two_of_alt (T : Nat) (hT : AltFrom T) : ¬ LongReturns 2 := by
  intro h
  obtain ⟨B, hB⟩ := west_error_within_ten T hT
  obtain ⟨t, ht, hblock⟩ := h 11 B
  obtain ⟨k, hk1, hk2, hk⟩ := hB t ht
  exact hk (hblock k (by omega) (by omega))

/-- A center of period 2 from `T` alternates from `T` or from `T + 1`, or is constant from `T`. -/
theorem alt_or_const {T : Nat} (c : Center T 2) :
    AltFrom T ∨ AltFrom (T + 1) ∨ ∀ t, T ≤ t → center t = center T := by
  have per : ∀ k, cell (T + 2 * k) 0 = cell T 0 ∧ cell (T + 2 * k + 1) 0 = cell (T + 1) 0 := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [show T + 2 * (k + 1) = T + 2 * k + 2 by omega, c _ (by omega), ih.1]
      · rw [show T + 2 * (k + 1) + 1 = T + 2 * k + 1 + 2 by omega, c _ (by omega), ih.2]
  cases h0 : cell T 0 <;> cases h1 : cell (T + 1) 0
  · right; right
    intro t ht
    unfold center
    obtain ⟨k, rfl | rfl⟩ : ∃ k, t = T + 2 * k ∨ t = T + 2 * k + 1 :=
      ⟨(t - T) / 2, by omega⟩
    · rw [(per k).1]
    · rw [(per k).2, h0, h1]
  · right; left
    intro k
    refine ⟨?_, ?_⟩
    · rw [show T + 1 + 2 * k = T + 2 * k + 1 by omega, (per k).2, h1]
    · rw [show T + 1 + 2 * k + 1 = T + 2 * (k + 1) by omega, (per (k + 1)).1, h0]
  · left
    intro k
    exact ⟨(per k).1.trans h0, (per k).2.trans h1⟩
  · right; right
    intro t ht
    unfold center
    obtain ⟨k, rfl | rfl⟩ : ∃ k, t = T + 2 * k ∨ t = T + 2 * k + 1 :=
      ⟨(t - T) / 2, by omega⟩
    · rw [(per k).1]
    · rw [(per k).2, h0, h1]

/-- **For period 2 the western errors have bounded gaps.** If the center has period 2 from some tick
on, `LongReturns 2` fails. -/
theorem not_longReturns_two {T : Nat} (c : Center T 2) : ¬ LongReturns 2 := by
  rcases alt_or_const c with h | h | h
  · exact not_longReturns_two_of_alt T h
  · exact not_longReturns_two_of_alt (T + 1) h
  · exact fun _ => center_not_eventually_constant ⟨T, center T, h⟩

/-- **No last error at lag 2.** If the center has period 2 from some tick on, no two-sided limit of
late singleton windows has a last western error at lag 2 (`Rule30ClockEntry.returns_iff_last_error`). -/
theorem no_lastError_two {T : Nat} (c : Center T 2) : ¬ ∃ X, SeedLimit X ∧ LastError 2 X :=
  fun h => not_longReturns_two c ((returns_iff_last_error (by decide) c).mpr h)

end Rule30PeriodTwoWesternErrors
end Ruliology.CellularAutomata
