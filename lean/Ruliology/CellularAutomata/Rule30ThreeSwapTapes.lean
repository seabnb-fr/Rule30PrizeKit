module
public import Ruliology.CellularAutomata.Rule30ThreeBlockFinite
public import Ruliology.CellularAutomata.Rule30SingletonSwapExclusion

/-! No three consecutive 98-tick blocks, for every choice stream.
A disagreement is forced by white sample 132, counting from zero. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ThreeSwapTapes
open Rule30SwapCover (want)
open Rule30ThreeBlock (Common no_three)
open Rule30ThreeBlockFinite (Alternates finite_mismatch)
open Rule30PeriodTwoSideways (u)
open Rule30SwapCollapse (Block mark)
open Rule30PeriodTwoSwapBlocks (tape)
open Rule30SingletonSwapExclusion (mark_tape)
open Rule30Jen (cell)

private theorem table : ∀ b : Bool, ∀ i : Fin 49,
    want i.val = 2 ∨ (mark b i.val).toNat = want i.val := by decide +kernel

theorem common_of_block {v : Nat → Bool} {s : Nat} {b : Bool} (h : Block v s b) :
    Common v s := by
  intro i hi
  rw [h i hi]
  exact table b ⟨i,hi⟩

theorem no_three_blocks (R : Nat → Bool) (s : Nat) (x y z : Bool) :
    ¬ (Block (u R) s x ∧ Block (u R) (s+49) y ∧ Block (u R) (s+98) z) := by
  rintro ⟨a,b,c⟩
  exact no_three R s (common_of_block a) (common_of_block b) (common_of_block c)

/-- Even the partial third block is impossible. -/
theorem finite_tape_error {T : Nat} (h : Alternates T) (c : Nat → Bool) :
    ∃ i, 6 ≤ i ∧ i ≤ 132 ∧ want i ≠ 2 ∧ cell (T+1+2*i) (-1) ≠ tape c (2*i) := by
  obtain ⟨i,lo,hi,act,ne⟩ := finite_mismatch h
  refine ⟨i,lo,hi,act,?_⟩
  intro e
  apply ne
  rw [show T+(2*i+1)=T+1+2*i by omega,e,
    show 2*i=98*(i/49)+2*(i%49) by omega,mark_tape c _ _ (by omega)]
  have eq : want (i%49) = want i := by unfold want; rw [Nat.mod_mod]
  have a := table (c (i/49)) ⟨i%49,by omega⟩
  change want (i%49) = 2 ∨ (mark _ (i%49)).toNat = want (i%49) at a
  rw [eq] at a
  exact a.resolve_left act

theorem singleton_bound {T : Nat} (h : Rule30PeriodTwoWidth13.AltFrom T)
    (s : Nat) (c : Nat → Bool) :
    ∃ i, 6 ≤ i ∧ i ≤ 132 ∧ want i ≠ 2 ∧
      cell (T+2*s+1+2*i) (-1) ≠ tape c (2*i) := by
  apply finite_tape_error (T:=T+2*s) _ c
  intro j _
  obtain ⟨k,rfl|rfl⟩ : ∃ k, j=2*k ∨ j=2*k+1 := ⟨j/2,by omega⟩
  · rw [Rule30PeriodTwoSideways.altCol_even,show T+2*s+2*k=T+2*(s+k) by omega]
    exact (h _).1
  · rw [Rule30PeriodTwoSideways.altCol_odd,show T+2*s+(2*k+1)=T+2*(s+k)+1 by omega]
    exact (h _).2

end Ruliology.CellularAutomata.Rule30ThreeSwapTapes
#print axioms Ruliology.CellularAutomata.Rule30ThreeSwapTapes.no_three_blocks
#print axioms Ruliology.CellularAutomata.Rule30ThreeSwapTapes.finite_tape_error
#print axioms Ruliology.CellularAutomata.Rule30ThreeSwapTapes.singleton_bound
