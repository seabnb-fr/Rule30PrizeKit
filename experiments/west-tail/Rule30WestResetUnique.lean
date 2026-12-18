import Rule30WestPeriodSpacing

namespace Rule30WestResetUnique
open Rule30WestPeriodLift Rule30WestPeriodSpacing

def Reset (v : Nat → Bool) (i k : Nat) : Prop :=
  v i=false ∧ (∀ j, j<3*k+1 → v (i+1+j)=true) ∧ v (i+3*k+2)=false

theorem ones_three (x : State) (hx : x=S0 ∨ x=S1) :
    advance true (advance true (advance true x))=x := by
  rcases hx with e|e <;> rw [e] <;> rfl

theorem ones_run {v : Nat → Bool} {i k : Nat} {x : State}
    (hx : x=S0 ∨ x=S1) (h : ∀ j, j<3*k → v (i+j)=true) :
    run v i (3*k) x=x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have H := ih (fun j hj => h j (by omega))
    rw [show 3*(k+1)=3*k+3 by omega,run_add,H]
    simp only [run,Nat.add_zero]
    rw [show i+3*k+2=i+(3*k+2) by omega, show i+3*k+1=i+(3*k+1) by omega,h (3*k+2) (by omega),h (3*k+1) (by omega),h (3*k) (by omega)]
    exact ones_three x hx

theorem reset_word_sync {v : Nat → Bool} {i k : Nat}
    (h : Reset v i k) (x y : State) :
    run v i (3*k+4) x=run v i (3*k+4) y := by
  obtain ⟨hz,ones,hend⟩ := h
  have two (s : State) : run v i 2 s=advance true (advance false s) := by
    simp only [run, Nat.add_zero]
    rw [hz,ones 0 (by omega)]
  have chunk (s : State) : run v i (3*k+4) s =
    advance (v (i+3*k+3)) (advance false (advance true (advance false s))) := by
    rw [show 3*k+4=2+(3*k+2) by omega,run_add]
    rw [show 3*k+2=3*k+2 by rfl]
    rw [run_add, two, ones_run (collapse s)
      (fun j hj => by rw [show i+2+j=i+1+(j+1) by omega,ones _ (by omega)])]
    simp only [run,Nat.add_zero]
    rw [show i+2+3*k=i+3*k+2 by omega,
      show i+3*k+2+1=i+3*k+3 by omega,hend]
  rw [chunk,chunk]
  exact sync010 _ _ _

def TailEq (x y : Nat → Bool) : Prop := ∃ A, ∀ j≥A, x j=y j

def ManyResets (v : Nat → Bool) : Prop := ∀ A, ∃ i≥A, ∃ k, Reset v i k

theorem reset_tail_unique {x x' y y' : Nat → Bool}
    (h : WestStep x y) (h' : WestStep x' y') (eq : TailEq y y')
    (resets : ManyResets y) : TailEq x x' := by
  obtain ⟨A,hA⟩ := eq
  obtain ⟨j,hj,k,hk⟩ := resets (A+1)
  let i := j-1
  let v := fun j => y (j+1)
  let v' := fun j => y' (j+1)
  let r := fun j => (x j,x (j+1))
  let r' := fun j => (x' j,x' (j+1))
  have hr : Follows v r := follow_row h
  have hr' : Follows v' r' := follow_row h'
  have agree (a : Nat) (ha : i≤a) : v a=v' a := hA _ (by dsimp [i] at ha; omega)
  have reset : Reset v i k := by
    constructor
    · simpa only [v,i,show j-1+1=j by omega] using hk.1
    constructor
    · intro a ha
      simpa only [v,i,show j-1+1+a+1=j+1+a by omega] using hk.2.1 a ha
    · simpa only [v,i,show j-1+3*k+2+1=j+3*k+2 by omega] using hk.2.2
  have run_eq (n : Nat) (s : State) : run v i n s=run v' i n s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [run,run,ih,agree _ (by omega)]
  let B := i+(3*k+4)
  have base : r B=r' B := by
    dsimp [B]
    rw [follow_run hr,follow_run hr',← run_eq]
    exact reset_word_sync reset _ _
  have ext (n : Nat) : r (B+n)=r' (B+n) := by
    induction n with
    | zero => exact base
    | succ n ih =>
      rw [show B+(n+1)=B+n+1 by omega,hr,hr',ih,agree _ (by dsimp [B]; omega)]
  refine ⟨B,fun j hj => ?_⟩
  have e := congrArg Prod.fst (ext (j-B))
  rwa [show B+(j-B)=j by omega] at e


def eventualNoReset (y : Nat → Bool) : Prop := ∃ A, ∀ i≥A, ∀ k, ¬ Reset y i k

def swapped (r s a b : State) : Prop := (r=a ∧ s=b) ∨ (r=b ∧ s=a)

instance (r s a b : State) : Decidable (swapped r s a b) := by
  unfold swapped
  infer_instance

def profile (d : Fin 3) (r s : State) : Prop :=
  if d=0 then swapped r s (false,false) (false,true) ∨
              swapped r s (false,false) (true,true)
  else if d=1 then swapped r s (false,true) (true,false)
  else swapped r s (false,false) (true,false)

instance (d : Fin 3) (r s : State) : Decidable (profile d r s) := by
  unfold profile
  infer_instance

theorem profile_ne : ∀ (d : Fin 3) (r s : State), profile d r s → r ≠ s := by
  intro d r s
  obtain ⟨a,b⟩ := r
  obtain ⟨c,e⟩ := s
  have hd : d=0 ∨ d=1 ∨ d=2 := by
    rcases d with ⟨n,hn⟩
    have he : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases he with h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hd with h|h|h <;> subst d <;> cases a <;> cases b <;> cases c <;> cases e <;> decide
theorem profile_true : ∀ (d : Fin 3) (r s : State), profile d r s →
    profile (d+1) (advance true r) (advance true s) := by
  intro d r s
  obtain ⟨a,b⟩ := r
  obtain ⟨c,e⟩ := s
  have hd : d=0 ∨ d=1 ∨ d=2 := by
    rcases d with ⟨n,hn⟩
    have he : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases he with h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hd with h|h|h <;> subst d <;> cases a <;> cases b <;> cases c <;> cases e <;> decide
theorem profile_false : ∀ (d : Fin 3) (r s : State), d ≠ 1 → profile d r s →
    profile 0 (advance false r) (advance false s) := by
  intro d r s
  obtain ⟨a,b⟩ := r
  obtain ⟨c,e⟩ := s
  have hd : d=0 ∨ d=1 ∨ d=2 := by
    rcases d with ⟨n,hn⟩
    have he : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases he with h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hd with h|h|h <;> subst d <;> cases a <;> cases b <;> cases c <;> cases e <;> decide

def run0 (y : Nat → Bool) (B : Nat) (s : State) (n : Nat) : State :=
  run (fun j => y (B+1+j)) 0 n s

theorem no_reset_distinct_states {y : Nat → Bool} {B : Nat} (hz : y B=false)
    (safe : ∀ i≥B, ∀ k, ¬ Reset y i k) :
    ∀ n, run0 y B (false,false) n ≠ run0 y B (false,true) n := by
  let r := run0 y B (false,false)
  let s := run0 y B (false,true)
  let md := fun d : Nat => (⟨d%3, Nat.mod_lt _ (by decide)⟩ : Fin 3)
  have st (z : State) (n : Nat) :
      run0 y B z (n+1)=advance (y (B+1+n)) (run0 y B z n) := by simp [run0,run]
  have inv (n : Nat) : ∃ i d, B≤i ∧ i+d=B+n ∧ y i=false ∧
      (∀ j<d, y (i+1+j)=true) ∧ profile (md d) (r n) (s n) := by
    induction n with
    | zero => exact ⟨B,0,by omega,rfl,hz,fun j hj => by omega,by
        change profile 0 (false,false) (false,true)
        decide⟩
    | succ n ih =>
      obtain ⟨i,d,hi,hD,h0,hones,hpair⟩ := ih
      have er := st (false,false) n
      have es := st (false,true) n
      cases hbit : y (B+1+n)
      · have d1 : md d≠1 := by
          intro e
          have ev := congrArg Fin.val e
          change d%3=1 at ev
          let k := d/3
          have hd : d=3*k+1 := by dsimp [k]; omega
          apply safe i hi k
          refine ⟨h0,?_ ,?_⟩
          · intro j hj
            exact hones j (by omega)
          · rwa [show i+3*k+2=B+1+n by omega]
        have e := profile_false (md d) (r n) (s n) d1 hpair
        rw [hbit] at er es
        refine ⟨B+1+n,0,by omega,by omega,hbit,fun j hj => by omega,?_⟩
        rw [show r (n+1)=_ from er,show s (n+1)=_ from es]
        exact e
      · have e := profile_true (md d) (r n) (s n) hpair
        rw [hbit] at er es
        refine ⟨i,d+1,hi,by omega,h0,?_ ,?_⟩
        · intro j hj
          by_cases hjd : j<d
          · exact hones j hjd
          · rwa [show i+1+j=B+1+n by omega]
        · rw [show r (n+1)=_ from er,show s (n+1)=_ from es,
            show md (d+1)=md d+1 from Fin.ext (by
              simp only [md,Fin.val_add,Fin.val_one]; omega)]
          exact e
  intro n
  obtain ⟨i,d,_,_,_,_,hp⟩ := inv n
  exact profile_ne _ _ _ hp

theorem run0_predecessor (y : Nat → Bool) (B : Nat) (s : State) :
    WestStep (fun j => (run0 y B s j).1) (fun j => y (B+j)) := by
  intro j
  have e : ∀ n, (run0 y B s (n+1)).1=(run0 y B s n).2 := fun _ => rfl
  have f : (run0 y B s (j+1)).2 =
    (y (B+1+j) ^^ ((run0 y B s j).1 || (run0 y B s j).2)) := by simp [run0,run,advance]
  change y (B+(j+1)) = ((run0 y B s (j+2)).1 ^^ ((run0 y B s (j+1)).1 || (run0 y B s j).1))
  rw [show j+2=(j+1)+1 by omega,e (j+1),e j,f,show B+(j+1)=B+1+j by omega, Bool.or_comm]
  cases y (B+1+j) <;> cases (run0 y B s j).1 <;> cases (run0 y B s j).2 <;> rfl

theorem avoid_has_two_tails {y : Nat → Bool} (hr : eventualNoReset y)
    (hzero : ∀ A, ∃ B≥A, y B=false) :
    ∃ B x x', WestStep x (fun j => y (B+j)) ∧ WestStep x' (fun j => y (B+j)) ∧
      ¬ TailEq x x' := by
  obtain ⟨A,hA⟩ := hr
  obtain ⟨B,hB,hz⟩ := hzero A
  refine ⟨B,_,_,run0_predecessor y B (false,false),run0_predecessor y B (false,true),?_⟩
  have h := no_reset_distinct_states hz (fun i hi => hA i (by omega))
  rintro ⟨M,hM⟩
  apply h M
  apply Prod.ext (hM M (by omega))
  exact hM (M+1) (by omega)


def UniquePredecessorTail (y : Nat → Bool) : Prop :=
  ∀ B x x', WestStep x (fun j => y (B+j)) → WestStep x' (fun j => y (B+j)) →
    TailEq x x'

theorem resets_shift {y : Nat → Bool} (hr : ManyResets y) (B : Nat) :
    ManyResets (fun j => y (B+j)) := by
  intro A
  obtain ⟨i,hi,k,hk⟩ := hr (B+A)
  let j := i-B
  have e : B+j=i := by dsimp [j]; omega
  refine ⟨j,by dsimp [j]; omega,k,?_⟩
  unfold Reset at hk ⊢
  simpa only [← Nat.add_assoc,e] using hk

theorem reset_unique_iff {y : Nat → Bool}
    (hzero : ∀ A, ∃ B≥A, y B=false) :
    UniquePredecessorTail y ↔ ManyResets y := by
  constructor
  · intro uni
    apply Classical.byContradiction
    intro no
    have av : eventualNoReset y := by
      unfold ManyResets at no
      have q := Classical.not_forall.mp no
      obtain ⟨A,hA⟩ := q
      exact ⟨A, fun i hi k hk => hA ⟨i,hi,k,hk⟩⟩
    obtain ⟨B,x,x',hx,hx',hne⟩ := avoid_has_two_tails av hzero
    exact hne (uni B x x' hx hx')
  · intro all B x x' hx hx'
    exact reset_tail_unique hx hx' ⟨0,fun _ _ => rfl⟩ (resets_shift all B)

end Rule30WestResetUnique

#print axioms Rule30WestResetUnique.reset_tail_unique

#print axioms Rule30WestResetUnique.avoid_has_two_tails

#print axioms Rule30WestResetUnique.reset_unique_iff
