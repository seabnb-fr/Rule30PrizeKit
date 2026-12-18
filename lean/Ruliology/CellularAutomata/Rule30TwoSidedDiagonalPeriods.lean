module

public import Ruliology.CellularAutomata.Rule30RightPeriods
public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30RecordTruncations

/-!
# Period data on both flanks of the singleton Rule 30 orbit

The period bounds from Rule30RightPeriods and Rule30LeftUnbounded give
arbitrarily deep pairs of diagonals at common depths where both least eventual
periods exceed any prescribed bound. At such scales a white left diagonal can
stand immediately before a left diagonal with a large period. These two
statements were later folded into Rule30RecordTruncations (as
`arbitrarily_deep_large_periods` and `white_precedes_large_periods`, with
`Tail = Rule30LeftReset.EvPer`); here they are restated from there, so the
catalog keeps one proof of each.

The comparison array theorem uses Rule30RightPeriods.R_half and
Rule30RightPeriods.period_gt to preserve the right period profile while
making the center eventually white. It preserves any prescribed number
of initial rows and the entire strict west half-plane, which fixes every
eventual left trace including its phase. Rule30CenterRuns.exists_black'
ensures that this array differs from the true orbit arbitrarily late.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TwoSidedDiagonalPeriods
open Rule30Diagonals Rule30RightPeriods Rule30LeftReset

/-- An eventual period of a stream with a positive pure period also holds
from time zero. Uses Rule30RightPeriods.PerF.mul. -/
private theorem fromStart {f : Nat → Bool} {period lag : Nat}
    (positive : 0 < period) (periodic : PerF f period) (eventual : EvPer f lag) :
    PerF f lag := by
  obtain ⟨onset, h⟩ := eventual
  intro t
  have large : onset ≤ onset * period := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left onset positive
  have eq := h (t + onset * period) (by omega)
  rw [show t + onset * period + lag = (t + lag) + onset * period by omega,
    periodic.mul onset (t + lag), periodic.mul onset t] at eq
  exact eq

/-- At arbitrarily large common depths, every positive eventual period of both
diagonals exceeds any prescribed bound. The proof is
Rule30RecordTruncations.arbitrarily_deep_large_periods. -/
theorem arbitrarily_deep_large_periods (depth bound : Nat) :
    ∃ j ≥ depth, (∀ p, 0 < p → EvPer (D j) p → bound < p) ∧
      ∀ p, 0 < p → EvPer (R j) p → bound < p :=
  Rule30RecordTruncations.arbitrarily_deep_large_periods depth bound

/-- Arbitrarily deep eventually white left diagonals are followed immediately
by left diagonals of arbitrarily large least eventual period. Both right
diagonals at those depths also have large least eventual periods. The proof is
Rule30RecordTruncations.white_precedes_large_periods. -/
theorem white_precedes_large_periods (depth bound : Nat) :
    ∃ j ≥ depth, EvWhite (D j) ∧
      (∀ p, 0 < p → EvPer (D (j+1)) p → bound < p) ∧
      ∀ p, 0 < p → (EvPer (R j) p ∨ EvPer (R (j+1)) p) → bound < p :=
  Rule30RecordTruncations.white_precedes_large_periods depth bound

/-- The canonical right period from Rule30RightPeriods.leastExp_spec. -/
private noncomputable def rightPeriod (j : Nat) : Nat := 2 ^ leastExp j

/-- The least dyadic right period holds from time zero. -/
private theorem rightRepeat (j : Nat) : PerF (R j) (rightPeriod j) :=
  (leastExp_spec j).1

/-- The first black cell lies strictly before the period ends. -/
private theorem rightLower {j : Nat} (positive : 1 ≤ j) :
    (j+1)/2 < rightPeriod j := period_gt positive (Nat.two_pow_pos _) (rightRepeat j)

/-- Discard phases at or after the diagonal meets the center, leaving the first two
diagonals and all diagonals below the cutoff intact. -/
private noncomputable def comparison (cutoff j t : Nat) : Bool :=
  if j < max 2 cutoff then R j t else
    if t % rightPeriod j < j then R j (t % rightPeriod j) else false

/-- Periodic reduction of a time index preserves the original diagonal value. -/
private theorem reduceTime (j t : Nat) : R j (t % rightPeriod j) = R j t := by
  have eq := (rightRepeat j).mul (t / rightPeriod j) (t % rightPeriod j)
  rw [Nat.mul_comm, Nat.mod_add_div] at eq
  exact eq.symm

/-- Every sample strictly west of the center is preserved. -/
private theorem west (cutoff j t : Nat) (inside : t < j) : comparison cutoff j t = R j t := by
  unfold comparison
  split
  · rfl
  · rw [ite_eq_left (Nat.lt_of_le_of_lt (Nat.mod_le _ _) inside), reduceTime]

/-- Every comparison diagonal repeats from time zero with the original dyadic period. -/
private theorem repeats (cutoff j : Nat) : PerF (comparison cutoff j) (rightPeriod j) := by
  intro t
  unfold comparison
  rw [Nat.add_mod_right, rightRepeat j]

/-- A modified diagonal retains its first black cell and excludes the half period.
Uses Rule30RightPeriods.R_half and Rule30RightPeriods.R_lt. -/
private theorem excludesHalf (cutoff j q : Nat) (modified : max 2 cutoff ≤ j)
    (half : rightPeriod j = q + q) : ¬ PerF (comparison cutoff j) q := by
  intro periodic
  let first := (j+1)/2
  have jtwo : 2 ≤ j := Nat.le_trans (Nat.le_max_left _ _) modified
  have pos : 0 < q := by have := Nat.two_pow_pos (leastExp j); unfold rightPeriod at half; omega
  have beforeEnd : first < q + q := by rw [← half]; exact rightLower (by omega)
  have black : comparison cutoff j first = true :=
    (west _ _ _ (by unfold first; omega)).trans (R_half (by omega))
  by_cases earlier : q ≤ first
  · have eq  := periodic (first-q)
    rw [Nat.sub_add_cancel earlier, black, west _ _ _ (by unfold first; omega),
      R_lt (by unfold first; omega)] at eq
    contradiction
  · have eq  := periodic first
    rw [black] at eq
    have white : comparison cutoff j (first+q) = false := by
      unfold comparison
      rw [ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega),
        ite_eq_right (by unfold first at *; omega)]
    rw [white] at eq
    contradiction

/-- For a dyadic period, excluding the half period forces every period to be
a multiple of the full period. Uses Rule30RightPeriods.PerF.gcd. -/
private theorem fullDivides {f : Nat → Bool} (k p : Nat) (dyadic : PerF f (2^k))
    (noHalf : ∀ e, k = e+1 → ¬ PerF f (2^e)) (per : PerF f p) : 2^k ∣ p := by
  cases k with
  | zero => exact Nat.one_dvd p
  | succ e =>
    have common := PerF.gcd p (2^(e+1)) per dyadic
    rcases dvd_two_pow_succ (Nat.gcd_dvd_right p (2^(e+1))) with full | small
    · rw [← full]
      exact Nat.gcd_dvd_left _ _
    · obtain ⟨q, hq⟩ := small
      exfalso
      apply noHalf e rfl
      rw [hq, Nat.mul_comm]
      exact common.mul q

/-- The comparison and original right diagonals have precisely the same periods. -/
private theorem sameRightPeriods (cutoff j p : Nat) :
    PerF (comparison cutoff j) p ↔ PerF (R j) p := by
  by_cases untouched : j < max 2 cutoff
  · have eq : comparison cutoff j = R j := funext (fun t => by simp [comparison, untouched])
    rw [eq]
  · have originalDivides (h : PerF (R j) p) : rightPeriod j ∣ p :=
      fullDivides _ p (rightRepeat j)
        (fun e he no => (leastExp_spec j).2 e (by omega) no) h
    have modelDivides (h : PerF (comparison cutoff j) p) : rightPeriod j ∣ p :=
      fullDivides _ p (repeats cutoff j)
        (fun e he => excludesHalf cutoff j (2^e) (by omega) (by
          rw [rightPeriod, he, Nat.pow_succ, Nat.mul_two])) h
    constructor
    · intro h
      obtain ⟨k, rfl⟩ := modelDivides h
      rw [Nat.mul_comm]
      exact (rightRepeat j).mul k
    · intro h
      obtain ⟨k, rfl⟩ := originalDivides h
      rw [Nat.mul_comm]
      exact (repeats cutoff j).mul k

/-- After the cutoff the comparison center is white. A wrapped time lies before
the first black cell by the lower bound on the right period. -/
private theorem whiteCenter (cutoff t : Nat) (late : max 2 cutoff ≤ t) :
    comparison cutoff t t = false := by
  unfold comparison
  rw [ite_eq_right (by omega)]
  split
  next wrapped =>
    have pos : 1 ≤ t := Nat.le_trans (by omega : 1 ≤ max 2 cutoff) late
    have bound := rightLower pos
    have modEq := Nat.mod_add_div t (rightPeriod t)
    have divPos : 1 ≤ t / rightPeriod t := by
      by_cases zero : t / rightPeriod t = 0
      · rw [zero, Nat.mul_zero] at modEq
        omega
      · exact Nat.pos_of_ne_zero zero
    have le := Nat.mul_le_mul_left (rightPeriod t) divPos
    rw [Nat.mul_one] at le
    exact R_lt (by omega)
  · rfl

/-- For each cutoff, a binary array in right-diagonal coordinates has the same
initial rows, west half-plane, pure and eventual right periods, and eventual
left traces as the singleton orbit. Its center is eventually white and differs
from the actual Rule 30 center arbitrarily late. -/
theorem matching_period_profiles (cutoff : Nat) :
    ∃ a : Nat → Nat → Bool,
      (∀ j t, t < cutoff ∨ t < j → a j t = R j t) ∧
      (∀ j p, PerF (a j) p ↔ PerF (R j) p) ∧
      (∀ j p, EvPer (a j) p ↔ EvPer (R j) p) ∧
      (∀ j t, j < t → a (2*t-j) t = D j t) ∧
      (∀ t, max 2 cutoff ≤ t → a t t = false) ∧
      (∀ start, ∃ t ≥ start, a t t ≠ Rule30Prize.center t) := by
  refine ⟨comparison cutoff, ?_, sameRightPeriods cutoff, ?_, ?_,
    whiteCenter cutoff, ?_⟩
  · intro j t early
    rcases early with h | h
    · by_cases shallow : j < max 2 cutoff
      · simp [comparison, shallow]
      · exact west _ _ _ (by omega)
    · exact west _ _ _ h
  · intro j p
    constructor
    · intro h
      exact ⟨0, fun t _ => (sameRightPeriods cutoff j p).mp
        (fromStart (Nat.two_pow_pos _) (repeats cutoff j) h) t⟩
    · intro h
      exact ⟨0, fun t _ => (sameRightPeriods cutoff j p).mpr
        (fromStart (Nat.two_pow_pos _) (R_periodic j) h) t⟩
  · intro j t westOfCenter
    rw [west _ _ _ (by omega)]
    unfold R D
    apply cell_congr
    omega
  · intro start
    let a := max start (max 2 cutoff)
    have pos : 1 ≤ a := by unfold a; omega
    obtain ⟨t, hta, _, black⟩ := Rule30CenterRuns.exists_black' a pos
    have late : max 2 cutoff ≤ t := by unfold a at hta; omega
    exact ⟨t, by unfold a at hta; omega, by rw [whiteCenter _ _ late, black]; decide⟩

end Ruliology.CellularAutomata.Rule30TwoSidedDiagonalPeriods
