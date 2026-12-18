import Std

/-! A mixed periodic downstream tail can at most double its period
in one west-oriented Rule 30 predecessor. -/
namespace Rule30WestPeriodLift

abbrev State := Bool × Bool

def advance (b : Bool) (x : State) : State :=
  (x.2, b ^^ (x.1 || x.2))

def run (v : Nat → Bool) (i : Nat) : Nat → State → State
  | 0, x => x
  | n+1, x => advance (v (i+n)) (run v i n x)

theorem run_add (v : Nat → Bool) (i m n : Nat) (x : State) :
    run v i (m+n) x = run v (i+m) n (run v i m x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show m+(n+1)=m+n+1 by omega, run, ih, run, Nat.add_assoc]

theorem run_shift {v : Nat → Bool} {B p : Nat}
    (h : ∀ j ≥ B, v (j+p) = v j) {i : Nat} (hi : B ≤ i)
    (n : Nat) (x : State) :
    run v (i+p) n x = run v i n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih, show i+p+n=i+n+p by omega, h _ (by omega)]

def S0 : State := (false,true)
def S1 : State := (true,false)

theorem collapse (x : State) :
    advance true (advance false x) = S0 ∨ advance true (advance false x) = S1 := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> decide

theorem two_image {f : State → State}
    (H : ∀ x, f x = S0 ∨ f x = S1) (x : State) :
    f (f (f (f x))) = f (f x) := by
  rcases H x with hx|hx <;>
  rcases H S0 with h0|h0 <;>
  rcases H S1 with h1|h1 <;> rw [hx] <;> simp only [h0,h1]

def Follows (v : Nat → Bool) (r : Nat → State) : Prop :=
  ∀ i, r (i+1) = advance (v i) (r i)

theorem follow_run {v : Nat → Bool} {r : Nat → State} (h : Follows v r)
    (i n : Nat) : r (i+n) = run v i n (r i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show i+(n+1)=i+n+1 by omega, h, ih, run]

theorem advance_period {v : Nat → Bool} {r : Nat → State} {B p : Nat}
    (h : Follows v r)
    (per : ∀ j≥B, v (j+p)=v j)
    (hp : 2≤p)
    (h0 : v (B+p-2)=false) (h1 : v (B+p-1)=true) :
    ∀ j≥B+2*p, r (j+2*p)=r j := by
  let f := fun x => run v B p x
  have H (x : State) : f x=S0 ∨ f x=S1 := by
    have e : f x = advance true (advance false (run v B (p-2) x)) := by
      dsimp [f]
      have l := run_add v B (p-2) 2 x
      rw [show (p-2)+2=p by omega] at l
      rw [l]
      simp only [run]
      rw [show B+(p-2)+0=B+p-2 by omega, show B+(p-2)+1=B+p-1 by omega,h0,h1]
    rw [e]
    exact collapse _
  have jump (i : Nat) : r (B+(i+1)*p)=f (r (B+i*p)) := by
    have fold (n : Nat) (x : State) : run v (B+n*p) p x = f x := by
      induction n with
      | zero => simp [f]
      | succ n ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, run_shift per (by omega : B ≤ B+n*p), ih]
    rw [Nat.succ_mul, ← Nat.add_assoc, follow_run h, fold]
  have base : r ((B+2*p)+2*p)=r (B+2*p) := by
    rw [show (B+2*p)+2*p=B+4*p by omega, jump 3, jump 2, jump 1, jump 0]
    exact two_image H _
  intro j hj
  let n := j-(B+2*p)
  have e : B+2*p+n=j := by dsimp [n]; omega
  have eq (m : Nat) : r (B+2*p+m+2*p) = r (B+2*p+m) := by
    induction m with
    | zero => simpa using base
    | succ m ih =>
      rw [show B+2*p+(m+1)+2*p=(B+2*p+m+2*p)+1 by omega, h,
        show B+2*p+(m+1)=(B+2*p+m)+1 by omega, h, ih,
        show B+2*p+m+2*p=(B+2*p+m+p)+p by omega,
        per _ (by omega), per _ (by omega)]
  simpa only [e] using eq n

/-- Starting after an occurrence of 01 makes it the last pair of the next
period. No bound on the size of that period is used. -/
theorem period_lift_at_01 {v : Nat → Bool} {r : Nat → State} {A p i : Nat}
    (h : Follows v r) (per : ∀ j≥A, v (j+p)=v j)
    (hi : A≤i) (pPos : 0<p) (h0 : v i=false) (h1 : v (i+1)=true) :
    ∀ j≥i+2+2*p, r (j+2*p)=r j := by
  have hp : 2≤p := by
    apply Classical.byContradiction; intro hn
    have e := per i hi
    rw [show p=1 by omega, h0,h1] at e
    contradiction
  apply advance_period h (B:=i+2) (fun j hj => per j (by omega)) hp
  · rw [show i+2+p-2=i+p by omega,per i hi,h0]
  · rw [show i+2+p-1=(i+1)+p by omega,per (i+1) (by omega),h1]

def TailConst (v : Nat → Bool) : Prop := ∃ B b, ∀ j≥B, v j=b

theorem has_01_of_not_tail_const {v : Nat → Bool} (mixed : ¬ TailConst v) (A : Nat) :
    ∃ i≥A, v i=false ∧ v (i+1)=true := by
  apply Classical.byContradiction; intro h
  have hz : ∃ i≥A, v i=false := by
    apply Classical.byContradiction; intro hz
    apply mixed
    refine ⟨A,true,fun j hj => ?_⟩
    cases hjb : v j with
    | true => rfl
    | false => exact False.elim (hz ⟨j,hj,hjb⟩)
  obtain ⟨i,hi,hib⟩ := hz
  have suffix (n : Nat) : v (i+n)=false := by
    induction n with
    | zero => exact hib
    | succ n ih =>
      cases b : v (i+(n+1)) with
      | false => rfl
      | true => exact False.elim (h ⟨i+n,by omega,ih,b⟩)
  apply mixed
  exact ⟨i,false,fun j hj => by simpa [show i+(j-i)=j by omega] using suffix (j-i)⟩

theorem mixed_period_lift {v : Nat → Bool} {r : Nat → State} {A p : Nat}
    (h : Follows v r) (per : ∀ j≥A, v (j+p)=v j)
    (pPos : 0<p) (mixed : ¬ TailConst v) :
    ∃ B, ∀ j≥B, r (j+2*p)=r j := by
  obtain ⟨i,hi,h0,h1⟩ := has_01_of_not_tail_const mixed A
  exact ⟨i+2+2*p,period_lift_at_01 h per hi pPos h0 h1⟩


def TailPeriod (v : Nat → Bool) (p : Nat) : Prop := ∃ A, ∀ j≥A, v (j+p)=v j

theorem per_mul {v : Nat → Bool} {p : Nat} (h : TailPeriod v p) (m : Nat) :
    TailPeriod v (p*m) := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A, fun j hj => ?_⟩
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,hA _ (by omega),ih]

theorem const_to_three {v : Nat → Bool} {r : Nat → State} {A : Nat} {b : Bool}
    (h : Follows v r) (hc : ∀ i≥A, v i=b) :
    ∀ j≥A+2, r (j+3)=r j := by
  intro j hj
  let i := j-2
  have hij : i+2=j := by dsimp [i]; omega
  have e : r (i+5)=r (i+2) := by
    rw [follow_run h i 5,follow_run h i 2]
    simp only [run]
    rw [hc _ (by omega),hc _ (by omega),hc _ (by omega),hc _ (by omega),hc _ (by omega)]
    obtain ⟨c,d⟩ := r i
    cases b <;> cases c <;> cases d <;> rfl
  rwa [show i+5=j+3 by omega,hij] at e

def WestStep (x y : Nat → Bool) : Prop :=
  ∀ j, y (j+1) = (x (j+2) ^^ (x (j+1) || x j))

theorem lift_multiple_three {x y : Nat → Bool} {p : Nat} (h : WestStep x y)
    (per : TailPeriod y (3*p)) (hp : 0<p) :
    TailPeriod x (3*(2*p)) := by
  let v := fun j => y (j+1)
  let r := fun j => (x j,x (j+1))
  have hr : Follows v r := by
    intro i
    simp only [v,r,advance]
    rw [h]
    cases x (i+2) <;> cases x (i+1) <;> cases x i <;> rfl
  by_cases hc : TailConst v
  · obtain ⟨A,b,hb⟩ := hc
    have H : TailPeriod x 3 := ⟨A+2,fun j hj => congrArg Prod.fst (const_to_three hr hb j hj)⟩
    exact per_mul H (2*p)
  · obtain ⟨A, hy⟩ := per
    have hv (j : Nat) (hj : A≤j) : v (j+3*p)=v j := by
      dsimp [v]
      rw [show j+3*p+1=(j+1)+3*p by omega,hy _ (by omega)]
    obtain ⟨B,hB⟩ := mixed_period_lift hr hv (by omega) hc
    exact ⟨B,fun j hj => by
      rw [show 3*(2*p)=2*(3*p) by omega]
      exact congrArg Prod.fst (hB j hj)⟩

/-- After E backward steps from a white tail, a spatial period has no
prime factors beyond 2 and a single factor 3. -/
theorem period_from_white {r : Nat → Nat → Bool}
    (h : ∀ t, WestStep (r t) (r (t+1))) {E : Nat}
    (white : ∃ A, ∀ j≥A, r E j=false) :
    TailPeriod (r 0) (3*2^E) := by
  have aux (n t : Nat) (hw : ∃ A, ∀ j≥A, r (t+n) j=false) :
      TailPeriod (r t) (3*2^n) := by
    induction n generalizing t with
    | zero =>
      obtain ⟨A,hA⟩ := hw
      exact ⟨A,fun j hj => (hA _ (by omega)).trans (hA _ hj).symm⟩
    | succ n ih =>
      have pp := ih (t+1) (by rwa [show t+1+n=t+(n+1) by omega])
      have hh := lift_multiple_three (h t) pp (Nat.two_pow_pos n)
      simpa [Nat.pow_succ,Nat.mul_comm] using hh
  exact aux E 0 (by simpa using white)


theorem white_pre_const {x y : Nat → Bool} (h : WestStep x y)
    (white : ∃ A, ∀ j≥A, y j=false) : TailConst x := by
  obtain ⟨A,hA⟩ := white
  let v := fun j => y (j+1)
  let r := fun j => (x j,x (j+1))
  have hr : Follows v r := by
    intro i
    simp only [v,r,advance]
    rw [h]
    cases x (i+2) <;> cases x (i+1) <;> cases x i <;> rfl
  have zero (i : Nat) (hi : A≤i) : v i=false := hA _ (by omega)
  have st : advance false (r (A+2))=r (A+2) := by
    rw [follow_run hr A 2]
    simp only [run]
    rw [zero _ (by omega),zero _ (by omega)]
    obtain ⟨a,b⟩ := r A
    cases a <;> cases b <;> rfl
  have constant (n : Nat) : r (A+2+n)=r (A+2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show A+2+(n+1)=A+2+n+1 by omega,hr,ih,zero _ (by omega),st]
  refine ⟨A+2,x (A+2),fun j hj => ?_⟩
  have e := congrArg Prod.fst (constant (j-(A+2)))
  rwa [show A+2+(j-(A+2))=j by omega] at e

theorem constant_successor_period_three {x y : Nat → Bool} (h : WestStep x y)
    (c : TailConst y) : TailPeriod x 3 := by
  obtain ⟨A,b,hA⟩ := c
  let v := fun j => y (j+1)
  let r := fun j => (x j,x (j+1))
  have hr : Follows v r := by
    intro i
    simp only [v,r,advance]
    rw [h]
    cases x (i+2) <;> cases x (i+1) <;> cases x i <;> rfl
  exact ⟨A+2,fun j hj => congrArg Prod.fst
    (const_to_three hr (fun i hi => hA (i+1) (by omega)) j hj)⟩

theorem period_two_before_white {r : Nat → Nat → Bool}
    (h : ∀ t, WestStep (r t) (r (t+1))) {E : Nat}
    (white : ∃ A, ∀ j≥A, r (E+2) j=false) :
    TailPeriod (r 0) (3*2^E) := by
  have initial := constant_successor_period_three (h E)
    (white_pre_const (h (E+1)) (by simpa [Nat.add_assoc] using white))
  have aux (n t : Nat) (ht : TailPeriod (r (t+n)) 3) :
      TailPeriod (r t) (3*2^n) := by
    induction n generalizing t with
    | zero => simpa using ht
    | succ n ih =>
      have pp := ih (t+1) (by rwa [show t+1+n=t+(n+1) by omega])
      have hh := lift_multiple_three (h t) pp (Nat.two_pow_pos n)
      simpa [Nat.pow_succ,Nat.mul_comm] using hh
  exact aux E 0 (by simpa using initial)

end Rule30WestPeriodLift

#print axioms Rule30WestPeriodLift.advance_period

#print axioms Rule30WestPeriodLift.mixed_period_lift

#print axioms Rule30WestPeriodLift.period_from_white

#print axioms Rule30WestPeriodLift.period_two_before_white
