import Rule30WestPeriodThree

namespace Rule30WestPeriodSpacing
open Rule30WestPeriodLift

theorem lock_period {v : Nat → Bool} {r : Nat → State} {A p i : Nat}
    (h : Follows v r) (per : ∀ j≥A, v (j+p)=v j)
    (hi : A≤i) (eq : r (i+p)=r i) :
    ∃ B, ∀ j≥B, r (j+p)=r j := by
  refine ⟨i,fun j hj => ?_⟩
  have H (n : Nat) : r (i+n+p)=r (i+n) := by
    induction n with
    | zero => exact eq
    | succ n ih =>
      rw [show i+(n+1)+p=i+n+p+1 by omega,h,
        show i+(n+1)=i+n+1 by omega,h,ih,per _ (by omega)]
  simpa only [show i+(j-i)=j by omega] using H (j-i)


theorem sync010 (b : Bool) (x y : State) :
    advance b (advance false (advance true (advance false x))) =
    advance b (advance false (advance true (advance false y))) := by
  obtain ⟨a,c⟩ := x
  obtain ⟨d,e⟩ := y
  cases b <;> cases a <;> cases c <;> cases d <;> cases e <;> rfl

theorem sync_preserves {v : Nat → Bool} {r : Nat → State} {A p i : Nat}
    (h : Follows v r) (per : ∀ j≥A, v (j+p)=v j)
    (hi : A≤i) (hz : v i=false) (ho : v (i+1)=true) (hz' : v (i+2)=false) :
    ∃ B, ∀ j≥B, r (j+p)=r j := by
  apply lock_period h per (i:=i+4) (by omega)
  rw [show i+4+p=i+p+4 by omega,follow_run h (i+p) 4,follow_run h i 4]
  simp only [run, Nat.add_zero]
  rw [show i+p+1=i+1+p by omega,show i+p+2=i+2+p by omega,
      show i+p+3=i+3+p by omega,per _ hi,per _ (by omega),per _ (by omega),
      per _ (by omega),hz,ho,hz']
  exact sync010 _ _ _

theorem follow_row {x y : Nat → Bool} (h : WestStep x y) :
    Follows (fun j => y (j+1)) (fun j => (x j,x (j+1))) := by
  intro i
  simp only [advance]
  rw [h]
  cases x (i+2) <;> cases x (i+1) <;> cases x i <;> rfl

def Has010 (x : Nat → Bool) : Prop := ∀ A, ∃ i≥A, x i=false ∧ x (i+1)=true ∧ x (i+2)=false

theorem isolated_preserves {x y : Nat → Bool} {p : Nat} (h : WestStep x y)
    (per : TailPeriod y p) (sync : Has010 y) : TailPeriod x p := by
  obtain ⟨A,hA⟩ := per
  obtain ⟨j,hj,h0,h1,h2⟩ := sync (A+1)
  have he : j-1+1=j := by omega
  have vper (j : Nat) (hj : A≤j) : y ((j+p)+1)=y (j+1) := by
    rw [show j+p+1=j+1+p by omega,hA _ (by omega)]
  obtain ⟨B,hB⟩ := sync_preserves (follow_row h) vper (i:=j-1) (by omega)
    (by simpa only [he] using h0)
    (by simpa only [Nat.add_assoc,show j-1+(1+1)=j+1 by omega] using h1)
    (by simpa only [Nat.add_assoc,show j-1+(2+1)=j+2 by omega] using h2)
  exact ⟨B,fun j hj => congrArg Prod.fst (hB j hj)⟩

theorem doubling_forces_isolated {x y : Nat → Bool} {p : Nat} (h : WestStep x y)
    (per : TailPeriod y p) (mix : ¬ TailConst y)
    (notPer : ¬ TailPeriod x p) : Has010 x := by
  intro M
  let v := fun j => y (j+1)
  let r := fun j => (x j,x (j+1))
  have hr : Follows v r := follow_row h
  obtain ⟨A,hA⟩ := per
  have vper (j : Nat) (hj : A≤j) : v (j+p)=v j := by
    dsimp [v]
    rw [show j+p+1=j+1+p by omega,hA _ (by omega)]
  have mv : ¬ TailConst v := by
    rintro ⟨B,b,hb⟩
    apply mix
    exact ⟨B+1,b,fun j hj => by
      have e := hb (j-1) (by omega)
      simpa only [v,show j-1+1=j by omega] using e⟩
  obtain ⟨i,hi,h0,h1⟩ := has_01_of_not_tail_const mv (max M A)
  have h2 : v (i+2)=true := by
    cases e : v (i+2)
    · apply False.elim (notPer ?_)
      obtain ⟨B,hB⟩ := sync_preserves hr vper (by omega : A≤i) h0 h1 e
      exact ⟨B,fun j hj => congrArg Prod.fst (hB j hj)⟩
    · rfl
  have hA0 : r (i+2)=S0 ∨ r (i+2)=S1 := by
    rw [follow_run hr i 2]
    simpa [run,h0,h1] using collapse (r i)
  have hA1 : r (i+p+2)=S0 ∨ r (i+p+2)=S1 := by
    rw [follow_run hr (i+p) 2]
    simp only [run,Nat.add_zero,show i+p+1=i+1+p by omega,
      vper i (by omega),vper (i+1) (by omega),h0,h1]
    exact collapse _
  have bad : r (i+p+2)≠r (i+2) := by
    intro eq
    apply notPer
    obtain ⟨B,hB⟩ := lock_period hr vper (by omega : A≤i+2)
      (by simpa only [show i+2+p=i+p+2 by omega] using eq)
    exact ⟨B,fun j hj => congrArg Prod.fst (hB j hj)⟩
  have out (j : Nat) (hj : M≤j) (h0 : r j=S0) (h1 : v j=true) :
      ∃ i≥M, x i=false ∧ x (i+1)=true ∧ x (i+2)=false := by
    refine ⟨j,hj,congrArg Prod.fst h0,congrArg Prod.snd h0,?_⟩
    have e := hr j
    rw [h0,h1] at e
    exact congrArg Prod.snd e
  rcases hA0 with a|a
  · exact out (i+2) (by omega) a h2
  · rcases hA1 with b|b
    · exact out (i+p+2) (by omega) b
        (by rwa [show i+p+2=i+2+p by omega,vper _ (by omega)])
    · exact False.elim (bad (b.trans a.symm))


/-- For a period divisible by 3, at most one doubling over two backward steps. -/
theorem period_two_steps {x y z : Nat → Bool} {p : Nat}
    (hxy : WestStep x y) (hyz : WestStep y z)
    (per : TailPeriod z (3*p)) (hp : 0<p) :
    TailPeriod x (3*(2*p)) := by
  by_cases py : TailPeriod y (3*p)
  · exact lift_multiple_three hxy py hp
  · have mixed : ¬ TailConst z := by
      intro c
      exact py (per_mul (constant_successor_period_three hyz c) p)
    exact isolated_preserves hxy (lift_multiple_three hyz per hp)
      (doubling_forces_isolated hyz per mixed py)

/-- The initial period bound for a white tail at time 2K+2. -/
theorem even_distance_period {r : Nat → Nat → Bool}
    (h : ∀ t, WestStep (r t) (r (t+1))) {K : Nat}
    (white : ∃ A, ∀ j≥A, r (2*K+2) j=false) :
    TailPeriod (r 0) (3*2^K) := by
  have terminal := constant_successor_period_three (h (2*K))
    (white_pre_const (h (2*K+1)) (by simpa [Nat.add_assoc] using white))
  have aux (n t : Nat) (ht : TailPeriod (r (t+2*n)) 3) :
      TailPeriod (r t) (3*2^n) := by
    induction n generalizing t with
    | zero => simpa using ht
    | succ n ih =>
      have pp := ih (t+2) (by rwa [show t+2+2*n=t+2*(n+1) by omega])
      have hh := period_two_steps (h t)
        (show WestStep (r (t+1)) (r (t+2)) from h (t+1)) pp (Nat.two_pow_pos n)
      simpa [Nat.pow_succ,Nat.mul_comm] using hh
  exact aux K 0 (by simpa using terminal)

theorem white_forward {x y : Nat → Bool} (h : WestStep x y)
    (wx : ∃ A, ∀ j≥A, x j=false) : ∃ A, ∀ j≥A, y j=false := by
  obtain ⟨A,hA⟩ := wx
  refine ⟨A+1,fun j hj => ?_⟩
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  rw [h,hA _ (by omega),hA _ (by omega),hA _ (by omega)]
  rfl

theorem spaced_period_before_white {r : Nat → Nat → Bool}
    (h : ∀ t, WestStep (r t) (r (t+1))) {E : Nat}
    (white : ∃ A, ∀ j≥A, r (E+2) j=false) :
    TailPeriod (r 0) (3*2^((E+1)/2)) := by
  by_cases he : E%2=0
  · apply even_distance_period h
    simpa only [show 2*((E+1)/2)+2=E+2 by omega] using white
  · apply even_distance_period h
    simpa only [show 2*((E+1)/2)+2=(E+2)+1 by omega] using white_forward (h (E+2)) white


theorem black_pre_isolated {x y : Nat → Bool} (h : WestStep x y)
    (black : ∃ A, ∀ j≥A, y j=true) : Has010 x := by
  obtain ⟨A,hA⟩ := black
  intro M
  let r := fun j => (x j,x (j+1))
  let i := max A M
  have hr : Follows (fun j => y (j+1)) r := follow_row h
  have step (j : Nat) (hj : i≤j) : r (j+1)=advance true (r j) := by
    rw [hr]
    have hb := hA (j+1) (by dsimp [i] at hj; omega)
    simp only [hb]
  have found : ∃ j≥i, r j=S0 := by
    have e1 := step i (by omega)
    have e2 := step (i+1) (by omega)
    have e3 := step (i+2) (by omega)
    rw [e1] at e2
    rw [show i+2=i+1+1 by omega,e2] at e3
    rcases ee : r i with ⟨a,b⟩
    rw [ee] at e1 e2
    cases a <;> cases b
    · exact ⟨i+1,by omega,e1⟩
    · exact ⟨i,by omega,ee⟩
    · exact ⟨i+1+1,by omega,e2⟩
    · have h3 := step (i+1+1) (by omega)
      rw [e2] at h3
      exact ⟨i+1+1+1,by omega,h3⟩
  obtain ⟨j,hj,h0⟩ := found
  have h1 := step j hj
  rw [h0] at h1
  exact ⟨j,by dsimp [i] at hj; omega,congrArg Prod.fst h0,congrArg Prod.snd h0,congrArg Prod.snd h1⟩

theorem spaced_period_first_white {r : Nat → Nat → Bool}
    (h : ∀ t, WestStep (r t) (r (t+1))) {E : Nat}
    (white : ∃ A, ∀ j≥A, r (E+2) j=false)
    (prev : ¬ ∃ A, ∀ j≥A, r (E+1) j=false) :
    TailPeriod (r 0) (3*2^(E/2)) := by
  obtain ⟨A,b,hA⟩ := white_pre_const (h (E+1)) white
  have black : ∃ A, ∀ j≥A, r (E+1) j=true := by
    cases b
    · exact False.elim (prev ⟨A,hA⟩)
    · exact ⟨A,hA⟩
  have p3 : TailPeriod (r E) 3 := constant_successor_period_three (h E) ⟨A,b,hA⟩
  have aux (n t : Nat) (ht : TailPeriod (r (t+2*n)) 3) :
      TailPeriod (r t) (3*2^n) := by
    induction n generalizing t with
    | zero => simpa using ht
    | succ n ih =>
      have pp := ih (t+2) (by rwa [show t+2+2*n=t+2*(n+1) by omega])
      have hh := period_two_steps (h t)
        (show WestStep (r (t+1)) (r (t+2)) from h (t+1)) pp (Nat.two_pow_pos n)
      simpa [Nat.pow_succ,Nat.mul_comm] using hh
  apply aux (E/2) 0
  by_cases e : E%2=0
  · simpa only [show 0+2*(E/2)=E by omega] using p3
  · have prev3 := isolated_preserves (h (E-1))
      (show TailPeriod (r (E-1+1)) 3 by rwa [show E-1+1=E by omega])
      (show Has010 (r (E-1+1)) by
        rw [show E-1+1=E by omega]
        exact black_pre_isolated (h E) black)
    simpa only [show 0+2*(E/2)=E-1 by omega] using prev3


theorem spaced_least_period_profile {r : Nat → Nat → Bool}
    (h : ∀ t, WestStep (r t) (r (t+1))) {E p : Nat}
    (white : Rule30WestPeriodThree.White (r (E+2)))
    (prev : ¬ Rule30WestPeriodThree.White (r (E+1)))
    (hPos : 0<p) (per : TailPeriod (r 0) p)
    (least : ∀ a, 0<a → TailPeriod (r 0) a → p≤a) :
    3 ∣ p ∧ p ∣ 3*2^(E/2) :=
  ⟨Rule30WestPeriodThree.first_white_requires_three h white prev per,
   Rule30WestPeriodThree.least_period_dvd hPos per least
    (spaced_period_first_white h white prev)⟩

end Rule30WestPeriodSpacing

#print axioms Rule30WestPeriodSpacing.doubling_forces_isolated
#print axioms Rule30WestPeriodSpacing.spaced_period_before_white

#print axioms Rule30WestPeriodSpacing.spaced_period_first_white

#print axioms Rule30WestPeriodSpacing.spaced_least_period_profile
