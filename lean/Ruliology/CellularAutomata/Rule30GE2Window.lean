module
public import Ruliology.CellularAutomata.Rule30GE2Budget
public import Ruliology.CellularAutomata.Rule30GE2Returns

/-! A necessary condition on one spatial window of every sufficiently late row. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30GE2Budget
open Rule30PeriodTwoWidth13 Rule30Jen Rule30PeriodTwo Rule30Prize
open Rule30ZeroBoundary.IntegerForm (F iter)

/-- A finite test on the 76 cells immediately west of the center. -/
def Window (y : Nat) : Prop :=
  ∃ d < 10, let z := iter F d (y % 2^76)
            z % 16777216 ∈ seeds12 ∧ 21 ≤ wtH 67 z

theorem nearby {y : Nat} (h : ∀ m, GE2 (tr y) m) (t : Nat) :
    ∃ j, t ≤ 2*j ∧ 2*j < t+10 ∧ tr y (2*j) = false := by
  by_cases z : t = 0
  · subst t; exact ⟨0,by decide,by decide,(h 1).1.1 (by decide)⟩
  apply Classical.byContradiction
  intro hn
  have grow (i : Nat) (hi : i ≤ 10) :
      ∃ q, state y (t-1+i) = some q ∧ i ≤ q%10 := by
    induction i with
    | zero =>
      obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp ((h t).2 (t-1) (by omega))
      exact ⟨q,hq,by omega⟩
    | succ i ih =>
      obtain ⟨q,hq,a⟩ := ih (by omega)
      obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp
        ((h (t+10)).2 (t-1+i+1) (by omega))
      refine ⟨r,hr,?_⟩
      unfold state at hq
      rw [run_succ,hq] at hr
      have off : ((t-1+i+1)%2 == 0 && !tr y (t-1+i+1)) = false := by
        by_cases even : (t-1+i+1)%2 = 0
        · have e : tr y (t-1+i+1) ≠ false := by
            intro eq
            exact hn ⟨(t-1+i+1)/2,by omega,by omega,by
              rw [show 2*((t-1+i+1)/2)=t-1+i+1 by omega]; exact eq⟩
          simp [e]
        simp [even]
      simp only [Option.bind_some,off,delta,Bool.false_eq_true,ite_false] at hr
      split at hr <;> split at hr
      all_goals try split at hr
      all_goals simp only [Option.some.injEq,reduceCtorEq] at hr <;> omega
  obtain ⟨q,_,a⟩ := grow 10 (by decide)
  omega

theorem window_of_survival {y : Nat} (h : ∀ m, GE2 (tr y) m) (t : Nat) :
    Window (iter F t y) := by
  obtain ⟨j,hj,hlast,hz⟩ := nearby h t
  let d := 2*j-t
  have hd : d < 10 := by unfold d; omega
  have td : t+d = 2*j := by unfold d; omega
  have ge (m : Nat) : GE2 (tr (iter F (2*j) y)) m :=
    ge2_shift_at_even_zero (h (j+m)) hz
  let z := iter F d (iter F t y % 2^76)
  have agree (i : Nat) (hi : i < 67) :
      z.testBit i = (iter F (2*j) y).testBit i := by
    rw [← td,iter_add]
    apply Rule30GE2Returns.iterAgree d 76 _ i (by omega)
    intro l hl
    rw [Nat.testBit_mod_two_pow]; simp [hl]
  refine ⟨d,hd,?_,?_⟩
  · have eq : z % 2^24 = iter F (2*j) y % 2^24 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
      by_cases a : i < 24
      · rw [agree i (by omega)]
      · simp [a]
    change z % 2^24 ∈ seeds12
    rw [eq]
    exact (ge2_twelve_twenty_six_seeds_and_mass_excess _ (ge 12)).1
  · change 21 ≤ wtH 67 z
    rw [wtH_congr 67 agree]
    exact floor67 (ge 34)

/-- Re-anchor at one late white time, as in the kit's NoSeedGE2 bridge. -/
theorem late_orbit (per : ∃ T₀, ∀ t ≥ T₀, center (t+2) = center t) :
    ∃ B, (∀ m, GE2 (tr (rowNat B)) m) ∧ ∀ t, rowNat (B+t) = iter F t (rowNat B) := by
  obtain ⟨_,hp⟩ := per
  obtain ⟨T,alt⟩ := normalize hp
  obtain ⟨K,hK⟩ := lang_GE2 T alt
  obtain ⟨k,hk,hw⟩ : ∃ k ≥ K, cell (T+2*k+1) (-1) = false := by
    apply Classical.byContradiction
    intro hn
    apply not_eventually_const (rowNat T) (2*K)
    intro t ht
    rw [tr_rowNat T (alt_guard0 alt) t]
    obtain ⟨j,rfl|rfl⟩ := exists_half t
    · exact m1_even alt j
    rw [← Nat.add_assoc]
    cases e : cell (T+2*j+1) (-1)
    · exact False.elim (hn ⟨j,by omega,e⟩)
    · rfl
  let B := T+2*k+1
  have g := alt_guard alt k
  have eq : tr (rowNat B) = fun s => cell (B+s) (-1) := funext (tr_rowNat B g)
  have all (m : Nat) : GE2 (tr (rowNat B)) m := by rw [eq]; exact hK k hk hw m
  exact ⟨B,all,fun s => (rowNat_iter B g s).symm⟩

theorem late_windows (per : ∃ T₀, ∀ t ≥ T₀, center (t+2) = center t) :
    ∃ B, ∀ t ≥ B, Window (rowNat t) := by
  obtain ⟨B,all,orbit⟩ := late_orbit per
  refine ⟨B,?_⟩
  intro t ht
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [orbit]
  exact window_of_survival all s

theorem exclude_of_misses (miss : ∀ B, ∃ t ≥ B, ¬ Window (rowNat t)) :
    ¬ ∃ T₀, ∀ t ≥ T₀, center (t+2) = center t := by
  intro per
  obtain ⟨B,h⟩ := late_windows per
  obtain ⟨t,ht,ne⟩ := miss B
  exact ne (h t ht)

end Ruliology.CellularAutomata.Rule30GE2Budget
#print axioms Ruliology.CellularAutomata.Rule30GE2Budget.late_windows
