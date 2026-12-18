module
public import Ruliology.CellularAutomata.Rule30SwapStrip
public import Ruliology.CellularAutomata.Rule30SingletonScales

/-! No eventual 98-tick swap schedule beside an alternating singleton.
Each letter describes 49 white observations. A forbidden word starts in
the last one or two gaps of the first of three letters, uses the entire
second letter and finishes 11 white steps into the third. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SwapCollapse
open Rule30SwapStrip Rule30Jen Rule30PeriodTwoSideways
open Rule30PeriodTwoExclusions (cellRight cell_eq_drv_altCol)
open Rule30PeriodTwoWidth13 (AltFrom)
open Rule30GateTrapWords (Reads)
open Rule30GapRepetitions (freeRight)

def mark (b : Bool) (i : Nat) : Bool :=
  [0,if b then 5 else 3,8,11,16,21,26,31,34,39,44].contains i

def Block (f : Nat → Bool) (s : Nat) (b : Bool) : Prop :=
  ∀ i < 49, f (s+i) = mark b i

def triple (x y : Bool) (i : Nat) : Bool :=
  if i < 49 then mark x i else if i < 98 then mark y (i-49) else mark true (i-98)

private theorem tableA : ∀ x : Bool, ∀ i : Fin 66,
    triple x false (44+i.val) = wa.getD i.val false := by decide +kernel
private theorem tableB : ∀ x : Bool, ∀ i : Fin 71,
    triple x true (39+i.val) = wb.getD i.val false := by decide +kernel

/-- Neither choice of the preceding two blocks permits a B next. -/
theorem forced_of_avoid {f : Nat → Bool} {s : Nat} {x y z : Bool}
    (na : ¬ Reads f (s+44) wa) (nb : ¬ Reads f (s+39) wb)
    (a : Block f s x) (b : Block f (s+49) y) (c : Block f (s+98) z) :
    z = false := by
  cases z with
  | false => rfl
  | true =>
    exfalso
    have read (i : Nat) (hi : i < 147) : f (s+i) = triple x y i := by
      unfold triple
      split
      · exact a i (by omega)
      split
      · rw [show s+i=s+49+(i-49) by omega]; exact b _ (by omega)
      · rw [show s+i=s+98+(i-98) by omega]; exact c _ (by omega)
    cases y with
    | false =>
      apply na
      intro i hi
      change i < 66 at hi
      rw [Nat.add_assoc,read _ (by omega)]
      exact tableA x ⟨i,hi⟩
    | true =>
      apply nb
      intro i hi
      change i < 71 at hi
      rw [Nat.add_assoc,read _ (by omega)]
      exact tableB x ⟨i,hi⟩

theorem forced (R : Nat → Bool) {s : Nat} {x y z : Bool}
    (a : Block (u R) s x) (b : Block (u R) (s+49) y) (c : Block (u R) (s+98) z) :
    z = false :=
  forced_of_avoid (noA R (by omega)) (noB R (by omega)) a b c

def Schedule (f : Nat → Bool) (s : Nat) (c : Nat → Bool) : Prop :=
  ∀ n, Block f (s+49*n) (c n)

theorem tail_A (R : Nat → Bool) {s : Nat} {c : Nat → Bool}
    (h : Schedule (u R) s c) (n : Nat) : c (n+2) = false := by
  apply forced R (h n) (y:=c (n+1))
  · rw [show s+49*n+49=s+49*(n+1) by omega]; exact h _
  · rw [show s+49*n+98=s+49*(n+2) by omega]; exact h _

theorem locks (R : Nat → Bool) {s : Nat} {c : Nat → Bool}
    (h : Schedule (u R) s c) (t : Nat) (ht : s+98 ≤ t) :
    u R (t+49) = u R t := by
  let n := (t-s)/49-2
  let j := (t-s)%49
  have hj : j < 49 := by unfold j; omega
  have a := h (n+2) j hj
  have b := h (n+1+2) j hj
  rw [tail_A R h n,show s+49*(n+2)+j=t by unfold j n; omega] at a
  rw [tail_A R h (n+1),show s+49*(n+1+2)+j=t+49 by unfold j n; omega] at b
  exact b.trans a.symm

theorem no_finite_partner (R : Nat → Bool) {s : Nat} {c : Nat → Bool}
    (h : Schedule (u R) s c) : ¬ Rule30ZeroBoundary.FinSupp (Psi R) :=
  not_finSupp_Psi_of_eventuallyPeriodic R ⟨s+98,49,by decide,locks R h⟩

/-- The measured east word on the white steps. -/
def east (T i : Nat) := cell (T+2*i+1) 1

theorem east_eq {T : Nat} (alt : AltFrom T) (i : Nat) :
    east T i = u (cellRight T) i := by
  unfold east u
  rw [Nat.add_assoc]
  exact cell_eq_drv_altCol alt (2*i+1) 1

/-- An N-block run beginning at the absolute white age A=T+2*s+1
satisfies 98*N < A+589. In particular there is no infinite run. -/
theorem run_bound {T s N : Nat} (alt : AltFrom T) (c : Nat → Bool)
    (h : ∀ n < N, Block (east T) (s+49*n) (c n)) :
    98*N < T+2*s+590 := by
  have blocks (n : Nat) (hn : n < N) : Block (u (cellRight T)) (s+49*n) (c n) := by
    rw [← funext (east_eq alt)]
    exact h n hn
  have flat (n : Nat) (hn : n+2 < N) : c (n+2) = false := by
    apply forced (cellRight T) (blocks n (by omega)) (y:=c (n+1))
    · rw [show s+49*n+49=s+49*(n+1) by omega]; exact blocks _ (by omega)
    · rw [show s+49*n+98=s+49*(n+2) by omega]; exact blocks _ hn
  have rep (i : Nat) (lo : s+98 ≤ i) (hi : i+49 < s+49*N) :
      east T (i+49) = east T i := by
    let n := (i-s)/49-2
    let j := (i-s)%49
    have hj : j < 49 := by unfold j; omega
    have hn : n+1+2 < N := by unfold n; omega
    have a := h (n+2) (by omega) j hj
    have b := h (n+1+2) hn j hj
    rw [flat n (by omega),show s+49*(n+2)+j=i by unfold j n; omega] at a
    rw [flat (n+1) hn,show s+49*(n+1+2)+j=i+49 by unfold j n; omega] at b
    exact b.trans a.symm
  by_cases small : 98*N < T+2*s+590
  · exact small
  let a := T+2*s+197
  have colors (t : Nat) (ht : T ≤ t) : cell t 0 = cell (t+98) 0 := by
    let i := (t-T)/2
    rcases (show t=T+2*i ∨ t=T+2*i+1 by unfold i; omega) with e|e
    · rw [e,show T+2*i+98=T+2*(i+49) by omega,(alt i).1,(alt (i+49)).1]
    · rw [e,show T+2*i+1+98=T+2*(i+49)+1 by omega,(alt i).2,(alt (i+49)).2]
  have impossible := Rule30GapRepetitions.singleton_mask_window
    (s:=a) (t:=a+98) (w:=a+98) (by unfold a; omega) (by omega)
    (by intro k _; rw [show a+98+k=a+k+98 by omega]; exact colors _ (by unfold a; omega))
    (by
      intro k hk
      rw [show a+98+k=a+k+98 by omega]
      let i := (a+k-T)/2
      rcases (show a+k=T+2*i ∨ a+k=T+2*i+1 by unfold i a; omega) with e|e
      · unfold freeRight; rw [← colors _ (by omega),e,(alt i).1]; simp
      · unfold freeRight
        rw [← colors _ (by omega),e,show T+2*i+1+98=T+2*(i+49)+1 by omega]
        have r := rep i (by unfold a at *; omega) (by unfold a at *; omega)
        unfold east at r
        rw [r])
  exact False.elim (Nat.lt_irrefl _ impossible)

theorem no_schedule {T : Nat} (alt : AltFrom T) (s : Nat) (c : Nat → Bool) :
    ¬ Schedule (east T) s c := by
  intro h
  have := run_bound (s:=s) (N:=T+2*s+590) alt c (fun n _ => h n)
  omega

end Ruliology.CellularAutomata.Rule30SwapCollapse
#print axioms Ruliology.CellularAutomata.Rule30SwapCollapse.run_bound
#print axioms Ruliology.CellularAutomata.Rule30SwapCollapse.no_finite_partner
