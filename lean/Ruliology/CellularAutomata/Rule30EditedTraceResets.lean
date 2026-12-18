module
public import Ruliology.CellularAutomata.Rule30ResetBeforeWhite
public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-! A direct application of the three-row tail classification to edits.
The resets are in the inverse of the changed trace, not the finite reference. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EditedTraceResets
open Rule30ZeroBoundary Rule30ResetBeforeWhite Rule30ResetFreeStrip

private theorem top {x : Nat → Bool} {m : Nat} (hm : x m = true)
    (w : White x) : ∃ n ≥ m, x n = true ∧ ∀ j > n, x j = false := by
  obtain ⟨B,hB⟩ := w
  induction B with
  | zero => rw [hB m (by omega)] at hm; contradiction
  | succ B ih =>
    have bm : m ≤ B := by
      by_cases e : m ≤ B
      · exact e
      rw [hB m (by omega)] at hm; contradiction
    cases b : x B with
    | true => exact ⟨B,bm,b,fun j hj => hB j hj⟩
    | false =>
      apply ih
      intro j hj
      by_cases e : j=B
      · subst j; exact b
      exact hB j (by omega)

theorem edited_resets {L : Nat → Bool} {W d E t : Nat}
    (finite : ∀ i > W, L i = false) (v : Nat → Bool)
    (early : ∀ i < d, v i = zrow L i 1)
    (changed : v d ≠ zrow L d 1)
    (suffix : ∀ i ≥ E, v i = zrow L i 1)
    (late : W + 2*(t+1) ≤ d) :
    ∃ i : Fin 3, ¬ EventuallyAvoidReset (zrow (lam v) (t+i.val)) := by
  have dE : d < E := by
    by_cases h : d < E
    · exact h
    exact False.elim (changed (suffix d (by omega)))
  have col (i : Nat) : zrow (lam v) i 1 = v i := by rw [zrow_lam]; rfl
  have same (j : Nat) : zrow (lam v) E j = zrow L E j := by
    apply zrow_det
    intro i _
    rw [col,suffix _ (by omega)]
  apply resets_before_white (r:=zrow (lam v)) (t:=t) (E:=E)
    (fun s j => zrow_succ _ s j) (by omega)
  · exact ⟨W+E+1,fun j hj => (same j).trans (zrow_fin finite E j (by omega))⟩
  intro white
  let k := d-(t+1)
  have kd : t+1+k=d := by unfold k; omega
  have bk : zrow (lam v) (t+1) (k+1) = true := by
    have pivot := zrow_pivot (lam v) L k (t+1) (by
      intro i hi
      rw [col,early _ (by omega)])
    rw [kd,col,zrow_fin finite (t+1) (k+1) (by omega)] at pivot
    cases e : v d <;> cases f : zrow L d 1 <;> simp [e,f] at changed pivot ⊢
    all_goals assumption
  obtain ⟨n,hn,black,tail⟩ := top bk white
  have e := (zrow_edge (by omega : 1 ≤ n) black tail (E-(t+1))).1
  rw [← zrow_shift,show t+1+(E-(t+1))=E by omega,same,
    zrow_fin finite _ _ (by omega)] at e
  contradiction

/-- Original singleton, with an edit first made at relative time d
and undone from E onward. The conclusion concerns the edited inverse. -/
theorem singleton_edited_resets {A d E t : Nat}
    (alt : ∀ k, Rule30Jen.cell (A+2*k) 0 = true ∧ Rule30Jen.cell (A+2*k+1) 0 = false)
    (v : Nat → Bool)
    (early : ∀ i < d, v i = Rule30Jen.cell (A+i) (-1))
    (changed : v d ≠ Rule30Jen.cell (A+d) (-1))
    (suffix : ∀ i ≥ E, v i = Rule30Jen.cell (A+i) (-1))
    (late : A + 2*(t+1) ≤ d) :
    ∃ i : Fin 3, ¬ EventuallyAvoidReset (zrow (lam v) (t+i.val)) := by
  have guard : ∀ j ≥ A, (Rule30Prize.center j && Rule30Prize.center (j+1)) = false := by
    intro j hj
    obtain ⟨k,rfl|rfl⟩ : ∃ k, j=A+2*k ∨ j=A+2*k+1 := ⟨(j-A)/2,by omega⟩
    · unfold Rule30Prize.center; rw [(alt k).2]; simp
    · unfold Rule30Prize.center; rw [(alt k).2]; rfl
  have col (i : Nat) : zrow (leftRow A) i 1 = Rule30Jen.cell (A+i) (-1) :=
    left_half_is_zbl guard i 1 (by decide)
  apply edited_resets (E:=E) (leftRow_fin A) v _ _ _ late
  · intro i hi; rw [col]; exact early i hi
  · rw [col]; exact changed
  · intro i hi; rw [col]; exact suffix i hi

end Ruliology.CellularAutomata.Rule30EditedTraceResets
#print axioms Ruliology.CellularAutomata.Rule30EditedTraceResets.edited_resets
#print axioms Ruliology.CellularAutomata.Rule30EditedTraceResets.singleton_edited_resets
