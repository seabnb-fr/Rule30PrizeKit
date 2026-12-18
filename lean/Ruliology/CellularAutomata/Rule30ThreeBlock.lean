module
public import Ruliology.CellularAutomata.Rule30SwapCoverRun

/-! The three-block obstruction needs only positions 6 through 132
(inclusive) of 147 white samples. Within that window four more positions
are free. All 123 fixed samples belong to the common part of A and B. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ThreeBlock
open Rule30PeriodTwoSideways (u)
open Rule30SwapCover (want impossible)

def Common (v : Nat → Bool) (start : Nat) : Prop :=
  ∀ i < 49, want i = 2 ∨ (v (start+i)).toNat = want i

theorem no_three (R : Nat → Bool) (s : Nat)
    (a : Common (u R) s) (b : Common (u R) (s+49))
    (c : Common (u R) (s+98)) : False := by
  apply impossible R s
  intro t _ ht
  by_cases h : t < 49
  · exact a t h
  by_cases h' : t < 98
  · have e : want t = want (t-49) := by
      unfold want; rw [show t%49=(t-49)%49 by omega]
    rw [e,show s+t=s+49+(t-49) by omega]
    exact b _ (by omega)
  have e : want t = want (t-98) := by
    unfold want; rw [show t%49=(t-98)%49 by omega]
  rw [e,show s+t=s+98+(t-98) by omega]
  exact c _ (by omega)

theorem mismatch (R : Nat → Bool) (s : Nat) :
    ∃ i, 6 ≤ i ∧ i ≤ 132 ∧ want i ≠ 2 ∧ (u R (s+i)).toNat ≠ want i := by
  apply Classical.byContradiction
  intro hn
  apply impossible R s
  intro t ht hi
  by_cases h : want t = 2
  · exact Or.inl h
  exact Or.inr (Classical.byContradiction fun ne => hn ⟨t,ht,hi,h,ne⟩)

end Ruliology.CellularAutomata.Rule30ThreeBlock
#print axioms Ruliology.CellularAutomata.Rule30ThreeBlock.no_three
