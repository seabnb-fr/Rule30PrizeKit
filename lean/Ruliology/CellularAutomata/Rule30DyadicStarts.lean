module
public import Ruliology.CellularAutomata.Rule30NewtonObstruction

/-! A cofinal two-start test. At scale H only ages H and H+1 are tested. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30NewtonEscape
open Rule30Jen Rule30ZeroBoundary Rule30PeriodTwoSideways Rule30SingletonPeriodTwoTarget
open Rule30PeriodTwoCoupled (altCol)
open Rule30Prize (center)

def Test (H : Nat) : Prop :=
  ∀ A, H ≤ A → A ≤ H+1 → Passed A →
    ∃ d, A < d ∧ d ≤ A+4*H ∧ candidate A d = true

private theorem scale (t : Nat) (ht : 1 < t) : ∃ k : Nat, 2^k < t ∧ t ≤ 2*2^k := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : 1 < t
    · obtain ⟨k,lo,hi⟩ := ih h
      by_cases a : t < 2*2^k
      · exact ⟨k,by omega,by omega⟩
      · exact ⟨k+1,by rw [Nat.pow_succ]; omega,by rw [Nat.pow_succ]; omega⟩
    · exact ⟨0,by simp; omega,by simp; omega⟩

private theorem covers {A H t : Nat} (lo : H ≤ A) (hi : A ≤ H+1)
    (ht : H < t) (stop : t ≤ 2*H) (pass : Passed A)
    (no : ¬ ∃ d, A < d ∧ d ≤ A+4*H ∧ candidate A d = true) :
    center (t+2) = center t := by
  have eq (i : Nat) (hi' : 1 ≤ i) (le : i ≤ A+4*H) : leftRow A i = candidate A i := by
    by_cases b : i ≤ A
    · exact pass.2 i hi' b
    rw [leftRow_fin A i (by omega)]
    cases e : candidate A i
    · rfl
    · exact False.elim (no ⟨i,by omega,le,e⟩)
  have alt (j : Nat) (hj : j ≤ A+4*H) : cell (A+j) 0 = altCol j := by
    rw [← restart pass.1]
    apply (alternates_iff_meets _ _ j).mpr _ j (Nat.le_refl j)
    intro k hk
    unfold Meets
    rw [zrow_light_cone (L':=candidate A) k 1 (fun i a b => eq i a (by omega))]
    exact Psi_col _ _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show A ≤ t by omega)
  change cell (A+j+2) 0 = cell (A+j) 0
  rw [Nat.add_assoc,alt _ (by omega),alt _ (by omega),Rule30PeriodTwoCoupled.altCol_add_two]

theorem dyadic_iff : (¬ ∃ T₀, ∀ t ≥ T₀, center (t+2) = center t) ↔
    ∀ M : Nat, ∃ k : Nat, M ≤ 2^k ∧ Test (2^k) := by
  constructor
  · intro no M
    apply Classical.byContradiction
    intro hn
    apply no
    refine ⟨2*M+2,?_⟩
    intro t ht
    obtain ⟨k,lo,hi⟩ := scale t (by omega)
    apply Classical.byContradiction
    intro ne
    apply hn
    refine ⟨k,by omega,?_⟩
    intro A a b pass
    exact Classical.byContradiction (fun h => ne (covers a b lo hi pass h))
  · rintro tests ⟨_,per⟩
    obtain ⟨T,alt⟩ := Rule30PeriodTwo.normalize per
    obtain ⟨k,hk,test⟩ := tests T
    let j := (2^k-T+1)/2
    let A := T+2*j
    have black : cell A 0 = true := (alt j).1
    have eq := (match_iff black).mpr (by
      intro i
      obtain ⟨s,rfl|rfl⟩ : ∃ s,i=2*s ∨ i=2*s+1 := ⟨i/2,by omega⟩
      · rw [show A+2*s=T+2*(j+s) by unfold A; omega,altCol_even]
        exact (alt _).1
      · rw [show A+(2*s+1)=T+2*(j+s)+1 by unfold A; omega,altCol_odd]
        exact (alt _).2)
    obtain ⟨d,hd,_,e⟩ := test A (by unfold A j; omega) (by unfold A j; omega)
      ⟨black,fun i hi _ => eq i hi⟩
    have a := eq d (by omega)
    rw [leftRow_fin A d hd,e] at a
    contradiction

/-- A sufficient condition, potentially stronger than Test. -/
theorem dyadic_no_collision (h : ∀ M : Nat, ∃ k : Nat, M ≤ 2^k ∧
    ∀ A, 2^k ≤ A → A ≤ 2^k+1 → Passed A →
      ∀ n, 2^k ≤ n → n < 2*2^k+A/2 →
        newton (east A) n = true → evenSource (east A) n = false) :
    ¬ ∃ T₀, ∀ t ≥ T₀, center (t+2) = center t := by
  apply dyadic_iff.mpr
  intro M
  obtain ⟨k,le,hk⟩ := h M
  refine ⟨k,le,?_⟩
  intro A lo hi pass
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  rcases collision (by omega) pass k (by omega) with esc | ⟨n,a,b,e,c⟩
  · exact esc
  rw [hk A lo hi pass n a b e] at c
  contradiction

end Ruliology.CellularAutomata.Rule30NewtonEscape
#print axioms Ruliology.CellularAutomata.Rule30NewtonEscape.dyadic_iff
#print axioms Ruliology.CellularAutomata.Rule30NewtonEscape.dyadic_no_collision
