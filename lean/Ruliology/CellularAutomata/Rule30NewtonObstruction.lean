module
public import Ruliology.CellularAutomata.Rule30NewtonEscape
public import Ruliology.CellularAutomata.Rule30WhitePhaseComplexity

/-! Complexity cost of persistent cancellation in the sideways Newton formula. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30NewtonEscape
open Rule30Jen Rule30ZeroBoundary Rule30PeriodTwoSideways Rule30SingletonPeriodTwoTarget
open Rule30WhitePhaseComplexity Rule30BerlekampMassey

theorem involution (f : Nat → Bool) : newton (newton f) = f := by
  funext n
  exact transpose f n 0

/-- All difference rows inherit the same tail period. A repeated prefix
of length T+P therefore gives a repeated entire row. -/
theorem periodic_newton {f : Nat → Bool} (h : EventuallyPeriodic f) :
    EventuallyPeriodic (newton f) := by
  obtain ⟨T,P,hp,per⟩ := h
  have rows (n t : Nat) (ht : T ≤ t) : D f n (t+P) = D f n t := by
    induction n generalizing t with
    | zero => exact per _ ht
    | succ n ih =>
      rw [D,D,show t+P+1=t+1+P by omega,ih _ ht,ih _ (by omega)]
  let win := fun n => (List.range (T+P)).map (D f n)
  obtain ⟨m,n,mn,_,e⟩ := pigeonhole (T+P) win (by intro i; simp [win])
  have same (i : Nat) : D f m i = D f n i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi : i < T+P
      · exact List.map_inj_left.mp e i (List.mem_range.mpr hi)
      have a := rows m (i-P) (by omega)
      have b := rows n (i-P) (by omega)
      rw [show i-P+P=i by omega] at a b
      exact a.trans ((ih (i-P) (by omega)).trans b.symm)
  refine ⟨m,n-m,by omega,?_⟩
  intro t ht
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  unfold newton
  rw [show m+j+(n-m)=n+j by omega,add_order,add_order,funext same]

theorem periodic_iff (f : Nat → Bool) :
    EventuallyPeriodic (newton f) ↔ EventuallyPeriodic f := by
  exact ⟨fun h => involution f ▸ periodic_newton h, periodic_newton⟩

/-- No assumption about the origin or finiteness of the right half. -/
theorem obstruction (R : Nat → Bool) (fin : FinSupp (Psi R)) :
    ¬ Low (evenSource (u R)) := by
  intro low
  obtain ⟨T,P,hp,per⟩ := (low_iff _).mp low
  apply not_finSupp_Psi_of_eventuallyPeriodic R _ fin
  apply (periodic_iff _).mp
  obtain ⟨W,hw⟩ := fin
  have eq (n : Nat) (hn : W ≤ n) : newton (u R) n = evenSource (u R) n := by
    have e : X (u R) (2*n+2) 0 = false := hw (2*n+2) (by omega)
    rw [even_depth] at e
    simpa using e
  refine ⟨T+W,P,hp,?_⟩
  intro n hn
  rw [eq _ (by omega),eq _ (by omega),per _ (by omega)]

theorem cost (R : Nat → Bool) (fin : FinSupp (Psi R))
    (s d : Nat) (ds : List Nat) (M : Nat) :
    ∃ n ≥ M, n < 2 * linComp (differences (d::ds) (dropSamples s (evenSource (u R)))) n := by
  apply Classical.byContradiction
  intro h
  exact obstruction R fin ⟨s,d,ds,M,fun n hn => Nat.le_of_not_lt (fun e => h ⟨n,hn,e⟩)⟩

theorem escape_of_low (h : ∀ T, 0 < T → Passed T → Low (evenSource (east T))) :
    ¬ ∃ T₀, ∀ t ≥ T₀, Rule30Prize.center (t+2) = Rule30Prize.center t := by
  apply escape_iff.mp
  intro T pass
  by_cases z : T = 0
  · subst T; exact ⟨1,by decide,rfl⟩
  apply Classical.byContradiction
  intro no
  apply obstruction (right T) _ (h T (by omega) pass)
  refine ⟨T,?_⟩
  intro i hi
  cases e : Psi (right T) i
  · rfl
  · exact False.elim (no ⟨i,hi,e⟩)

end Ruliology.CellularAutomata.Rule30NewtonEscape
#print axioms Ruliology.CellularAutomata.Rule30NewtonEscape.cost
#print axioms Ruliology.CellularAutomata.Rule30NewtonEscape.escape_of_low
