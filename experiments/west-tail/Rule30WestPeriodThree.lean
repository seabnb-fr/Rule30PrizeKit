import Rule30WestPeriodLift

namespace Rule30WestPeriodThree
open Rule30WestPeriodLift

theorem tail_period_forward {x y : Nat → Bool} (h : WestStep x y)
    {p : Nat} (per : TailPeriod x p) : TailPeriod y p := by
  obtain ⟨A,hA⟩ := per
  refine ⟨A+1, fun j hj => ?_⟩
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  rw [show i+1+p=(i+p)+1 by omega,h,h]
  rw [show i+p+2=(i+2)+p by omega,show i+p+1=(i+1)+p by omega,
    hA _ (by omega),hA _ (by omega),hA _ (by omega)]

theorem tail_period_future {r : Nat → Nat → Bool} (h : ∀ t, WestStep (r t) (r (t+1)))
    {p : Nat} (per : TailPeriod (r 0) p) (t : Nat) : TailPeriod (r t) p := by
  induction t with
  | zero => exact per
  | succ t ih => exact tail_period_forward (h t) ih

theorem period_sub {v : Nat → Bool} {p q : Nat} (hp : TailPeriod v p)
    (hq : TailPeriod v q) (hl : p≤q) : TailPeriod v (q-p) := by
  obtain ⟨A,ha⟩ := hp
  obtain ⟨B,hb⟩ := hq
  refine ⟨max A B,fun j hj => ?_⟩
  have a := ha (j+(q-p)) (by omega)
  rw [show j+(q-p)+p=j+q by omega,hb _ (by omega)] at a
  exact a.symm

theorem period_mod_three {v : Nat → Bool} (h3 : TailPeriod v 3)
    {p : Nat} (hp : TailPeriod v p) : TailPeriod v (p%3) := by
  have h := period_sub (per_mul h3 (p/3)) hp (by omega)
  rwa [show p-3*(p/3)=p%3 by omega] at h

theorem period_one_const {v : Nat → Bool} (h : TailPeriod v 1) : TailConst v := by
  obtain ⟨A,ha⟩ := h
  have H (n : Nat) : v (A+n) = v A := by
    induction n with
    | zero => rfl
    | succ n ih => rw [show A+(n+1)=A+n+1 by omega,ha _ (by omega),ih]
  exact ⟨A,v A,fun j hj => by simpa [show A+(j-A)=j by omega] using H (j-A)⟩

theorem period_three_dvd {v : Nat → Bool} (per3 : TailPeriod v 3)
    (mixed : ¬ TailConst v) {p : Nat} (per : TailPeriod v p) : 3 ∣ p := by
  have h := period_mod_three per3 per
  have not1 : ¬ TailPeriod v 1 := fun h => mixed (period_one_const h)
  have not2 : ¬ TailPeriod v 2 := fun h => not1 (period_sub h per3 (by decide))
  by_cases e : p%3=0
  · omega
  · have H : p%3=1 ∨ p%3=2 := by omega
    rcases H with h1|h2
    · exact False.elim (not1 (by rwa [h1] at h))
    · exact False.elim (not2 (by rwa [h2] at h))

def White (v : Nat → Bool) : Prop := ∃ A, ∀ j≥A, v j=false

theorem const_to_white {x y : Nat → Bool} (h : WestStep x y) (hx : TailConst x) : White y := by
  obtain ⟨A,b,hb⟩ := hx
  refine ⟨A+1,fun j hj => ?_⟩
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  rw [h,hb _ (by omega),hb _ (by omega),hb _ (by omega)]
  cases b <;> rfl

/-- If the first all-white tail occurs after at least two steps, every
spatial period of the initial tail includes the factor 3. -/
theorem first_white_requires_three {r : Nat → Nat → Bool}
    (h : ∀ t, WestStep (r t) (r (t+1))) {E p : Nat}
    (white : White (r (E+2))) (prev : ¬ White (r (E+1)))
    (per : TailPeriod (r 0) p) : 3 ∣ p := by
  have c := white_pre_const (h (E+1)) white
  have h3 := constant_successor_period_three (h E) c
  have hm : ¬ TailConst (r E) := fun hc => prev (const_to_white (h E) hc)
  exact period_three_dvd h3 hm (tail_period_future h per E)


theorem least_period_dvd {v : Nat → Bool} {p q : Nat} (hp : 0<p)
    (period : TailPeriod v p) (least : ∀ a, 0<a → TailPeriod v a → p≤a)
    (other : TailPeriod v q) : p ∣ q := by
  have h := period_sub (per_mul period (q/p)) other
    (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self q p)
  have rem : TailPeriod v (q%p) := by
    simpa [Nat.mod_eq_sub_mul_div, Nat.mul_comm] using h
  by_cases z : q%p=0
  · exact Nat.dvd_of_mod_eq_zero z
  · have e := least (q%p) (by omega) rem
    exact False.elim (Nat.not_lt_of_ge e (Nat.mod_lt _ hp))

/-- The factor 3 is mandatory and occurs only once in the available
period bound. The remaining factor of the least period divides a power of 2. -/
theorem least_period_profile {r : Nat → Nat → Bool}
    (h : ∀ t, WestStep (r t) (r (t+1))) {E p : Nat}
    (white : White (r (E+2))) (prev : ¬ White (r (E+1)))
    (hPos : 0<p) (per : TailPeriod (r 0) p)
    (least : ∀ a, 0<a → TailPeriod (r 0) a → p≤a) :
    3 ∣ p ∧ p ∣ 3*2^E :=
  ⟨first_white_requires_three h white prev per,
   least_period_dvd hPos per least (period_two_before_white h white)⟩

end Rule30WestPeriodThree

#print axioms Rule30WestPeriodThree.first_white_requires_three

#print axioms Rule30WestPeriodThree.least_period_profile
