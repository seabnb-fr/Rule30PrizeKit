module
public import Ruliology.CellularAutomata.Rule30SingletonSwapExclusion

/-! Strict refinement of GE2FamilyWords. Within the refined language
no swap schedule has a finite wall seed. The general NoSeed statement
remains a hypothesis. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SwapLanguage
open Rule30Jen Rule30SwapStrip Rule30SwapCollapse Rule30SingletonSwapExclusion
open Rule30PeriodTwoExclusions (kickOfLeft AvoidsWordBefore cellRight)
open Rule30PeriodTwoGapFamilies (GE2FamilyWords lang_GE2FamilyWords kick_eq_u)
open Rule30PeriodTwoWidth13 (tr rowNat tr_rowNat alt_guard AltFrom)
open Rule30PeriodTwoSwapBlocks (tape tape_GE2FamilyWords Top macro_lag_breaks)
open Rule30PeriodTwoSideways (u)
open Rule30GateTrapWords (Reads)

def Refined (v : Nat → Bool) (m : Nat) : Prop :=
  GE2FamilyWords v m ∧ AvoidsWordBefore v m wa ∧ AvoidsWordBefore v m wb

theorem necessary (T : Nat) (alt : AltFrom T) :
    ∃ K, ∀ k ≥ K, cell (T+2*k+1) (-1) = false →
      ∀ m, Refined (fun t => cell (T+2*k+1+t) (-1)) m := by
  obtain ⟨K,hK⟩ := lang_GE2FamilyWords T alt
  refine ⟨K+1,?_⟩
  intro k hk hw m
  have lift (w : List Bool) (bad : ∀ s ≥ 1, ¬ Reads (u (cellRight T)) s w) :
      AvoidsWordBefore (fun t => cell (T+2*k+1+t) (-1)) m w := by
    intro j _ hr
    apply bad (k+j) (by omega)
    intro i hi
    have e := hr i hi
    dsimp only [kickOfLeft] at e
    rw [show T+2*k+1+2*(j+i)=T+2*(k+j+i)+1 by omega,kick_eq_u alt] at e
    exact e
  exact ⟨hK k (by omega) hw m,lift wa (fun _ hs => noA _ hs),lift wb (fun _ hs => noB _ hs)⟩

theorem choice_forced (c : Nat → Bool) (n : Nat)
    (h : Refined (tape c) (49*n+110)) : c (n+2) = false := by
  have blockAt (k : Nat) : Block (kickOfLeft (tape c)) (49*k) (c k) := by
    intro i hi
    unfold kickOfLeft
    rw [show 2*(49*k+i)=98*k+2*i by omega]
    exact mark_tape c k i hi
  apply forced_of_avoid (s:=49*n) (x:=c n) (y:=c (n+1)) (f:=kickOfLeft (tape c))
  · exact h.2.1 _ (by rw [show wa.length=66 by rfl]; omega)
  · exact h.2.2 _ (by rw [show wb.length=71 by rfl]; omega)
  · exact blockAt n
  · rw [show 49*n+49=49*(n+1) by omega]; exact blockAt _
  · rw [show 49*n+98=49*(n+2) by omega]; exact blockAt _

theorem strict (c : Nat → Bool) (n : Nat) (hc : c (n+2) = true) :
    (∀ m, GE2FamilyWords (tape c) m) ∧ ¬ Refined (tape c) (49*n+110) := by
  refine ⟨tape_GE2FamilyWords c,?_⟩
  intro h
  have := choice_forced c n h
  simp [hc] at this

theorem no_swap_seed (X : Nat) (c : Nat → Bool)
    (eq : ∀ t, tr X t = tape c t) : ¬ ∀ m, Refined (tr X) m := by
  intro h
  rw [funext eq] at h
  have nz : X ≠ 0 := by
    intro e
    have a := eq 1
    rw [e] at a
    cases b : c 0 <;> simp [tape,b] at a <;> revert a <;> decide
  have top : Top X X.log2 := by
    refine ⟨Nat.testBit_log2 nz,?_⟩
    intro i hi
    exact Nat.testBit_lt_two_pow ((Nat.log2_lt nz).mp hi)
  obtain ⟨k,_,ne⟩ := macro_lag_breaks top eq 2 1 (by decide)
  apply ne
  rw [show 2+k=k+2 by omega,show k+2+1=k+1+2 by omega,
    choice_forced c k (h _),choice_forced c (k+1) (h _)]

def NoSeed : Prop := ∀ X, ¬ ∀ m, Refined (tr X) m

theorem no_period_two_of_noSeed (h : NoSeed) :
    ¬ ∃ T0, ∀ t ≥ T0, Rule30Prize.center (t+2) = Rule30Prize.center t := by
  rintro ⟨_,per⟩
  obtain ⟨T,alt⟩ := Rule30PeriodTwo.normalize per
  obtain ⟨K,hK⟩ := necessary T alt
  obtain ⟨k,hk,hw⟩ := Rule30PeriodTwoGE6Exclusions.exists_white_m1_after T alt K
  apply h (rowNat (T+2*k+1))
  rw [show tr (rowNat (T+2*k+1)) = fun t => cell (T+2*k+1+t) (-1) from
    funext (tr_rowNat _ (alt_guard alt k))]
  exact hK k hk hw

end Ruliology.CellularAutomata.Rule30SwapLanguage
#print axioms Ruliology.CellularAutomata.Rule30SwapLanguage.no_swap_seed
#print axioms Ruliology.CellularAutomata.Rule30SwapLanguage.no_period_two_of_noSeed
