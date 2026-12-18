module
public import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-! Exact singleton target. An arbitrary finite right half need not be considered.
Only right halves of the genuine orbit that pass a finite comparison matter. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SingletonPeriodTwoTarget
open Rule30Jen Rule30Realization Rule30ZeroBoundary Rule30PeriodTwoSideways
open Rule30PeriodTwoCoupled (altCol)
open Rule30Prize (center)

def right (T i : Nat) := cell T (i : Int)
def candidate (T : Nat) := Psi (right T)
def Passed (T : Nat) : Prop :=
  cell T 0 = true ∧ ∀ i, 1 ≤ i → i ≤ T → leftRow T i = candidate T i

/-- This is the outstanding mathematical assertion, not an axiom. -/
def Escape : Prop := ∀ T, Passed T → ∃ d > T, candidate T d = true

private theorem restart {T : Nat} (black : cell T 0 = true) (t : Nat) (i : Int) :
    evol (glue (leftRow T) (right T)) t i = cell (T+t) i := by
  induction t generalizing i with
  | zero =>
    change glue (leftRow T) (right T) i = cell T i
    unfold glue leftRow right
    split
    · congr 1; omega
    split
    · subst i; exact black.symm
    congr 1; omega
  | succ t ih =>
    rw [evol,ih,ih,ih,← Nat.add_assoc]
    rfl

theorem match_iff {T : Nat} (black : cell T 0 = true) :
    (∀ i, 1 ≤ i → leftRow T i = candidate T i) ↔
    ∀ j, cell (T+j) 0 = altCol j := by
  constructor
  · intro eq j
    rw [← restart black]
    apply (alternates_iff_meets _ _ j).mpr _ j (Nat.le_refl j)
    intro k _
    unfold Meets
    rw [zrow_light_cone (L':=candidate T) k 1 (fun i hi _ => eq i hi)]
    exact Psi_col _ _
  · intro alt i hi
    have meet (j : Nat) : Meets (right T) (leftRow T) j :=
      (alternates_iff_meets _ _ (j+1)).mp (fun t _ => (restart black t 0).trans (alt t)) j (by omega)
    have same : zrow (leftRow T) 0 = Psi (right T) := by
      apply Psi_unique
      · intro s
        have h := meet (2*s)
        rwa [Meets,alt_even] at h
      · intro s
        have h := meet (2*s+1)
        rw [Meets,alt_odd] at h
        exact h
    have e := congrFun same i
    simpa [zrow,show i ≠ 0 by omega,candidate] using e

/-- For a start passing the finite comparison, the first black depth
past the old edge is exactly the first failed alternation tick. -/
theorem first_escape {T d : Nat} (h : Passed T) (hd : T < d)
    (gap : ∀ i, T < i → i < d → candidate T i = false)
    (black : candidate T d = true) :
    (∀ j < d, cell (T+j) 0 = altCol j) ∧ cell (T+d) 0 ≠ altCol d := by
  have pre (i : Nat) (hi : 1 ≤ i) (id : i < d) : leftRow T i = candidate T i := by
    by_cases b : i ≤ T
    · exact h.2 i hi b
    rw [leftRow_fin T i (by omega),gap i (by omega) id]
  have ne : leftRow T d ≠ candidate T d := by rw [leftRow_fin T d hd,black]; decide
  obtain ⟨upto,stop⟩ := exact_death_center (L:=leftRow T) (R:=right T)
    (d:=d) (by omega) pre ne
  exact ⟨fun j hj => (restart h.1 j 0).symm.trans (upto j hj),
    fun eq => stop ((restart h.1 d 0).trans eq)⟩

/-- A structural way to prove Escape: a finite prefix of the forced
trace must reconstruct a black cell beyond the singleton's left edge. -/
theorem reconstruction_iff : Escape ↔
    ∀ T, Passed T → ∃ d > T,
      recon (alt (fun i => !u (right T) i)) d 0 = true := by
  rfl

theorem escape_iff :
    Escape ↔ ¬ ∃ T0, ∀ t ≥ T0, center (t+2) = center t := by
  constructor
  · rintro escape ⟨_,per⟩
    obtain ⟨T,alt⟩ := Rule30PeriodTwo.normalize per
    have black : cell T 0 = true := (alt 0).1
    have eq := (match_iff black).mpr (by
      intro t
      rcases (show t=2*(t/2) ∨ t=2*(t/2)+1 by omega) with e|e
      · rw [e,altCol_even]; exact (alt _).1
      · rw [e,altCol_odd,← Nat.add_assoc]; exact (alt _).2)
    obtain ⟨d,hd,b⟩ := escape T ⟨black,fun i hi _ => eq i hi⟩
    have a := eq d (by omega)
    rw [leftRow_fin T d hd,b] at a
    contradiction
  · intro no T passT
    apply Classical.byContradiction
    intro hn
    have eq (i : Nat) (hi : 1 ≤ i) : leftRow T i = candidate T i := by
      by_cases h : i ≤ T
      · exact passT.2 i hi h
      rw [leftRow_fin T i (by omega)]
      cases e : candidate T i
      · rfl
      · exact False.elim (hn ⟨i,by omega,e⟩)
    have alt := (match_iff passT.1).mp eq
    apply no
    refine ⟨T,?_⟩
    intro t ht
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
    change cell (T+j+2) 0 = cell (T+j) 0
    rw [Nat.add_assoc,alt,alt,Rule30PeriodTwoCoupled.altCol_add_two]

end Ruliology.CellularAutomata.Rule30SingletonPeriodTwoTarget
#print axioms Ruliology.CellularAutomata.Rule30SingletonPeriodTwoTarget.escape_iff
