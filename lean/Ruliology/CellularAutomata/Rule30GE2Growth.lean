module
public import Ruliology.CellularAutomata.Rule30GE2Variety
/-! An all-width upper bound via a positive weight on each of the 120
automaton states. The kernel checks the local inequality over both phases. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30GE2Budget
open Rule30PeriodTwoWidth13 Rule30Prize

private def weights : List Nat :=
  [699, 798, 622, 798, 622, 710, 522, 710, 522, 596, 392, 596, 392, 448, 223, 448, 222, 254, 1, 253, 289, 1, 1, 330, 377, 1, 1, 430, 260, 1, 1, 297, 210, 1, 1, 240, 203, 1, 1, 232, 231, 1, 1, 264, 301, 1, 1, 343, 161, 1, 1, 184, 210, 1, 1, 240, 203, 1, 1, 232, 129, 1, 1, 147, 168, 1, 1, 192, 219, 1, 1, 250, 156, 1, 1, 178, 203, 1, 1, 232, 71, 1, 1, 81, 92, 1, 1, 105, 120, 1, 1, 137, 156, 1, 1, 178, 203, 1, 1, 232, 265, 1, 1, 302, 345, 1, 1, 394, 219, 1, 1, 250, 156, 1, 1, 178, 203, 1, 1, 232]

private def W (p : Bool) : Option Nat → Nat
  | none => 0
  | some q => weights[2*q+p.toNat]?.getD 1

set_option maxHeartbeats 2000000 in
private theorem local_bound : ∀ q : Fin 60, ∀ p : Bool,
    1 ≤ W p (some q.val) ∧
    7*(W (!p) (extend p q.val false) + W (!p) (extend p q.val true)) ≤
      8*W p (some q.val) := by decide +kernel

private theorem growth (n : Nat) (p : Bool) (q : Option Nat)
    (hq : ∀ r, q = some r → r < 60) :
    7^n * count n p q ≤ 8^n * W p q := by
  induction n generalizing p q with
  | zero =>
    cases q with
    | none => exact Nat.le_refl _
    | some q => simpa [count] using (local_bound ⟨q,hq q rfl⟩ p).1
  | succ n ih =>
    cases q with
    | none => simp [count,W]
    | some q =>
      have bound (b : Bool) (r : Nat) (e : extend p q b = some r) : r < 60 := by
        unfold extend at e
        split at e
        · exact delta_lt _ _ _ _ e
        · contradiction
      have a := Nat.add_le_add (ih (!p) _ (bound false)) (ih (!p) _ (bound true))
      rw [← Nat.mul_add,← Nat.mul_add] at a
      have b := Nat.mul_le_mul_left (8^n) (local_bound ⟨q,hq q rfl⟩ p).2
      rw [count,Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 7,
        ← Nat.mul_assoc,Nat.mul_assoc (8^n)]
      apply Nat.le_trans (Nat.mul_le_mul_right 7 a)
      rw [Nat.mul_assoc,Nat.mul_comm _ 7]
      exact b

private theorem pad (m N : Nat) (le : m ≤ N) :
    7^N * count m false (some 10) ≤ 8^N * 289 := by
  have a : 7^m * count m false (some 10) ≤ 8^m * 289 :=
    growth m false (some 10) (by intro r e; cases e; decide)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => exact a
  | succ n ih =>
    rw [← Nat.add_assoc]
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm _ 7,Nat.mul_comm _ 8,
      Nat.mul_assoc,Nat.mul_assoc 8]
    exact Nat.mul_le_mul (by decide) ih

theorem all_widths (N : Nat) : 7^N * total N ≤ 8^N * 2890 := by
  have aux (l : List Nat) :
      7^N * (l.map fun d => count (N-(d+1)) false (some 10)).sum ≤
      8^N * (289*l.length) := by
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_succ,
        Nat.mul_add,Nat.add_comm (8^N * _)]
      exact Nat.add_le_add (pad _ _ (by omega)) ih
  simpa [total] using aux (List.range 10)

theorem west_growth_limit (per : ∃ T₀, ∀ t ≥ T₀, center (t+2) = center t) :
    ∃ B, ∀ N (words : List Nat), words.Nodup →
      (∀ w ∈ words, ∃ t ≥ B, rowNat t % 2^N = w) →
      7^N * words.length ≤ 8^N * 2890 := by
  obtain ⟨B,h⟩ := late_cover per
  refine ⟨B,?_⟩
  intro N words nd seen
  have le : words.length ≤ total N :=
    Nat.le_of_not_lt (fun large => bound (fun t ht => h t ht N) ⟨words,nd,large,seen⟩)
  exact Nat.le_trans (Nat.mul_le_mul_left _ le) (all_widths N)

end Ruliology.CellularAutomata.Rule30GE2Budget
#print axioms Ruliology.CellularAutomata.Rule30GE2Budget.west_growth_limit
