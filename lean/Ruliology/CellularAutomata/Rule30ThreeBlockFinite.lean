module
public import Ruliology.CellularAutomata.Rule30ThreeBlock

/-! Local consequence. Alternation from a black tick through relative
tick 266 suffices. No hypothesis is made about subsequent ticks. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ThreeBlockFinite
open Rule30Jen Rule30Ether Rule30PeriodTwoSideways Rule30PeriodTwoCoupled
open Rule30SwapCover (want)

def Alternates (T : Nat) := ∀ j ≤ 266, cell (T+j) 0 = altCol j

theorem right_agree {T : Nat} (h : Alternates T) (j : Nat) (hj : j ≤ 266) (q : Nat) :
    cell (T+j) q = drv altCol (fun p => cell T p) j q := by
  induction j generalizing q with
  | zero =>
    cases q with
    | zero => exact h 0 (by decide)
    | succ q => rfl
  | succ j ih =>
    cases q with
    | zero => rw [drv_col0]; exact h _ hj
    | succ q =>
      rw [← Nat.add_assoc,cell,drv,← ih (by omega),← ih (by omega),← ih (by omega)]
      simp [rule,Int.add_assoc]

theorem finite_mismatch {T : Nat} (h : Alternates T) :
    ∃ i, 6 ≤ i ∧ i ≤ 132 ∧ want i ≠ 2 ∧
      (!cell (T+(2*i+1)) (-1)).toNat ≠ want i := by
  obtain ⟨i,lo,hi,act,ne⟩ :=
    Rule30ThreeBlock.mismatch (fun p => cell T p) 0
  rw [Nat.zero_add] at ne
  refine ⟨i,lo,hi,act,?_⟩
  have w := (h (2*i+1) (by omega)).trans (altCol_odd i)
  have b := (h (2*(i+1)) (by omega)).trans (altCol_even (i+1))
  rw [show T+2*(i+1)=T+(2*i+1)+1 by omega,cell,w] at b
  have e : (!cell (T+(2*i+1)) (-1)) = cell (T+(2*i+1)) 1 := by
    change rule (cell (T+(2*i+1)) (-1)) false (cell (T+(2*i+1)) 1) = true at b
    cases a : cell (T+(2*i+1)) (-1) <;> cases c : cell (T+(2*i+1)) 1 <;>
      simp [rule,a,c] at b ⊢
  rw [e]
  have east : cell (T+(2*i+1)) 1 = u (fun p => cell T p) i :=
    right_agree h _ (by omega) 1
  rwa [east]

end Ruliology.CellularAutomata.Rule30ThreeBlockFinite
#print axioms Ruliology.CellularAutomata.Rule30ThreeBlockFinite.finite_mismatch
