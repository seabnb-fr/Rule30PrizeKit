module
public import Ruliology.CellularAutomata.Rule30RayEntropyAndDryCollapse

/-! A bridge from the three-row theorem of Rule30RayEntropyAndDryCollapse
to the west-tail bleaching test. Its exported conclusion gives a period
of five. No assumption about the phase or the word 00111 is needed. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ResetBeforeWhite
open Rule30RayEntropyAndDryCollapse (three_reset_free_tails_exact)
open Rule30ResetFreeStrip (EventuallyAvoidReset)

def West (r : Nat → Nat → Bool) : Prop :=
  ∀ t j, r (t+1) (j+1) = (r t (j+2) ^^ (r t (j+1) || r t j))

def White (x : Nat → Bool) : Prop := ∃ B, ∀ i ≥ B, x i = false
def Five (x : Nat → Bool) : Prop := ∃ B, ∀ i ≥ B, x (i+5) = x i

private def f (a b c : Bool) := c ^^ (b || a)
private def g (a b c d e : Bool) := f (f a b c) (f b c d) (f c d e)

/-- On a five-cycle, if the second image is white, the first already was. -/
private theorem ring : ∀ a b c d e : Bool,
    g a b c d e = false → g b c d e a = false → g c d e a b = false →
    g d e a b c = false → g e a b c d = false → f a b c = false := by decide +kernel

variable {r : Nat → Nat → Bool}

theorem five_next (hr : West r) (t : Nat) (h : Five (r t)) : Five (r (t+1)) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B+1,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  rw [show j+1+5=j+5+1 by omega,hr,hr,show j+5+2=j+2+5 by omega,
    show j+5+1=j+1+5 by omega,hB _ (by omega),hB _ (by omega),hB j (by omega)]

theorem back (hr : West r) (t : Nat) (h : Five (r t)) (w : White (r (t+2))) :
    White (r (t+1)) := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨C,hC⟩ := w
  have two (i : Nat) (hi : C ≤ i) :
      g (r t i) (r t (i+1)) (r t (i+2)) (r t (i+3)) (r t (i+4)) = false := by
    have e := hC (i+2) (by omega)
    rw [hr,hr,hr,hr] at e
    exact e
  refine ⟨B+C+1,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  have a := two (j+1) (by omega)
  have b := two (j+2) (by omega)
  have c := two (j+3) (by omega)
  have d := two (j+4) (by omega)
  have p := hB j (by omega)
  have q := hB (j+1) (by omega)
  have u := hB (j+2) (by omega)
  have v := hB (j+3) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at a b c d q u v
  rw [p] at a
  rw [p,q] at b
  rw [p,q,u] at c
  rw [p,q,u,v] at d
  rw [hr]
  exact ring _ _ _ _ _ (two j (by omega)) a b c d

theorem five_bleaches (hr : West r) (n t : Nat) (h : Five (r t))
    (endWhite : White (r (t+1+n))) : White (r (t+1)) := by
  induction n generalizing t with
  | zero => exact endWhite
  | succ n ih =>
    apply back hr t h
    apply ih (t+1) (five_next hr t h)
    rw [show t+1+1+n=t+1+(n+1) by omega]
    exact endWhite

/-- If the next row is not eventually white, but a later row is, one of
the three rows beginning here contains reset words arbitrarily far west. -/
theorem resets_before_white (hr : West r) {t E : Nat} (lt : t+1 ≤ E)
    (endWhite : White (r E)) (non : ¬ White (r (t+1))) :
    ∃ i : Fin 3, ¬ EventuallyAvoidReset (r (t+i.val)) := by
  apply Classical.byContradiction
  intro hn
  let x : Fin 3 → Nat → Bool := fun i => r (t+i.val)
  have avoid (i : Fin 3) : EventuallyAvoidReset (x i) :=
    Classical.byContradiction fun h => hn ⟨i,h⟩
  obtain ⟨_,_,M,h⟩ := three_reset_free_tails_exact x (by
    intro i p hp
    obtain ⟨j,rfl⟩ : ∃ j, p=j+1 := ⟨p-1,by omega⟩
    change r (t+(i.val+1)) (j+1) = _
    rw [← Nat.add_assoc,hr]
    rfl) avoid
  apply non
  apply five_bleaches hr (E-(t+1)) t
  · refine ⟨M,?_⟩
    change (∀ i ≥ M, r t i = false) ∨ (∀ i ≥ M, r t i = true) ∨ (∀ i ≥ M, r t (i+5) = r t i) at h
    rcases h with a|a|a
    · exact fun i hi => (a _ (by omega)).trans (a i hi).symm
    · exact fun i hi => (a _ (by omega)).trans (a i hi).symm
    · exact a
  · rw [show t+1+(E-(t+1))=E by omega]; exact endWhite

end Ruliology.CellularAutomata.Rule30ResetBeforeWhite
#print axioms Ruliology.CellularAutomata.Rule30ResetBeforeWhite.resets_before_white
