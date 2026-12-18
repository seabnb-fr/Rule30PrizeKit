module
public import Ruliology.CellularAutomata.Rule30SwapCollapse
public import Ruliology.CellularAutomata.Rule30PeriodTwoSwapBlocks

/-! Direct specialization to the kit's tape, using only white samples. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SingletonSwapExclusion
open Rule30PeriodTwoSwapBlocks (tape rawBlock)
open Rule30SwapCollapse Rule30Jen
open Rule30PeriodTwoWidth13 (AltFrom)

private theorem mark_raw : ∀ b : Bool, ∀ i : Fin 49,
    (!((rawBlock b)[2*i.val]?).getD false) = mark b i.val := by decide +kernel

theorem mark_tape (c : Nat → Bool) (n i : Nat) (hi : i < 49) :
    (!tape c (98*n+2*i)) = mark (c n) i := by
  unfold tape
  rw [show (98*n+2*i)/98=n by omega,show (98*n+2*i)%98=2*i by omega]
  exact mark_raw _ ⟨i,hi⟩

theorem tape_bound {T : Nat} (alt : AltFrom T) (s N : Nat) (c : Nat → Bool)
    (matchesTape : ∀ j < 49*N, cell (T+2*s+1+2*j) (-1) = tape c (2*j)) :
    98*N < T+2*s+590 := by
  apply run_bound (s:=s) alt c
  intro n hn i hi
  unfold east
  rw [Rule30PeriodTwo.p1_odd alt,show T+2*(s+49*n+i)+1=T+2*s+1+2*(49*n+i) by omega,
    matchesTape _ (by omega),show 2*(49*n+i)=98*n+2*i by omega]
  exact mark_tape c n i hi

/-- Uniform in the start and in every choice of swaps, even if the
choice sequence depends on the entire singleton. -/
theorem first_error {T : Nat} (alt : AltFrom T) (s : Nat) (c : Nat → Bool) :
    ∃ j < 49*((T+2*s+589)/98+1), cell (T+2*s+1+2*j) (-1) ≠ tape c (2*j) := by
  apply Classical.byContradiction
  intro hn
  have := tape_bound alt s ((T+2*s+589)/98+1) c
    (fun j hj => Classical.byContradiction fun ne => hn ⟨j,hj,ne⟩)
  omega

theorem no_singleton_swap_tail {T : Nat} (alt : AltFrom T) (s : Nat) (c : Nat → Bool) :
    ¬ ∀ t, cell (T+2*s+1+t) (-1) = tape c t := by
  intro h
  obtain ⟨j,_,ne⟩ := first_error alt s c
  exact ne (h _)

end Ruliology.CellularAutomata.Rule30SingletonSwapExclusion
#print axioms Ruliology.CellularAutomata.Rule30SingletonSwapExclusion.first_error
#print axioms Ruliology.CellularAutomata.Rule30SingletonSwapExclusion.no_singleton_swap_tail
