module
public import Ruliology.CellularAutomata.Rule30GapRepetitions

/-! Simultaneous lag failures on the unmodified singleton. The clocked
window estimate is from Rule30GapRepetitions. A single failure at a
common multiple certifies every divisor inside the very same interval. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SingletonScales
open Rule30Jen Rule30GapRepetitions

def Break (P r d k : Nat) : Prop :=
  ∃ t, 3^k ≤ t ∧ t+d*P < 3^(k+1) ∧ t%P = r ∧ cell t 0 = false ∧
    cell t 1 ≠ cell (t+d*P) 1 ∧ cell t (-1) ≠ cell (t+d*P) (-1)

def Good (P r m k : Nat) : Prop := ∀ d, 0 < d → d ≤ m → Break P r d k

private theorem multiple (m : Nat) :
    ∃ q, 0 < q ∧ ∀ d, 0 < d → d ≤ m → d ∣ q := by
  induction m with
  | zero => exact ⟨1,by decide,by intros; omega⟩
  | succ m ih =>
    obtain ⟨q,hq,h⟩ := ih
    refine ⟨q*(m+1),Nat.mul_pos hq (by omega),?_⟩
    intro d hd dm
    by_cases e : d=m+1
    · subst d; exact Nat.dvd_mul_left _ _
    exact Nat.dvd_trans (h d hd (by omega)) (Nat.dvd_mul_right _ _)

private theorem splitLag {P T : Nat}
    (per : ∀ t, T ≤ t → cell (t+P) 0 = cell t 0)
    (k d n t : Nat) (ht : T ≤ t) (lo : 3^k ≤ t)
    (hi : t+n*(d*P) < 3^(k+1)) (hw : cell t 0 = false)
    (diff : cell t 1 ≠ cell (t+n*(d*P)) 1) : Break P (t%P) d k := by
  induction n with
  | zero => simp at diff
  | succ n ih =>
    let u := t+n*(d*P)
    rw [Nat.succ_mul, ← Nat.add_assoc] at hi diff
    by_cases e : cell t 1 = cell u 1
    · have htu : T ≤ u := by unfold u; omega
      have cp (a b : Nat) (ha : T ≤ a) : cell (a+b*P) 0 = cell a 0 :=
        periodic_mul (f:=fun i => cell i 0) per b a ha
      have wu : cell u 0 = false := by
        unfold u; rw [← Nat.mul_assoc, cp t _ ht, hw]
      have r : cell u 1 ≠ cell (u+d*P) 1 := fun h => diff (e.trans h)
      refine ⟨u,by unfold u; omega,hi,?_,wu,r,?_⟩
      · unfold u; rw [← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      · rw [show (-1:Int) = 0-1 by decide, cell_left u 0, cell_left (u+d*P) 0,
          cp u d htu, show u+d*P+1=u+1+d*P by omega, cp (u+1) d (by omega), wu]
        change (cell (u+1) 0 ^^ (false || cell u 1)) ≠
          (cell (u+1) 0 ^^ (false || cell (u+d*P) 1))
        cases c : cell (u+1) 0 <;> simp [r]
    exact ih (by omega) e

theorem every_scale {P T : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → cell (t+P) 0 = cell t 0) (m : Nat) :
    ∃ K, ∀ k ≥ K, ∃ r < P, Good P r m k := by
  obtain ⟨q,hq,div⟩ := multiple m
  refine ⟨T+2*(q*P),?_⟩
  intro k hk
  let s := 3^k
  let b := s+q*P
  have sk : k < s := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2≤3) k)
  have sb : s < b := Nat.lt_add_of_pos_right (Nat.mul_pos hq hp)
  have cp (i : Nat) : cell (s+i) 0 = cell (b+i) 0 := by
    rw [show b+i=s+i+q*P by unfold b; omega]
    exact (periodic_mul (f:=fun t => cell t 0) per q _ (by omega)).symm
  have bad : ¬ BlockEq freeRight s b b := by
    intro e
    exact (Nat.lt_irrefl _) (singleton_mask_window (by omega) sb (fun i _ => cp i) e)
  unfold BlockEq at bad
  replace bad : ∃ i, i < b ∧ freeRight (s+i) ≠ freeRight (b+i) := by
    apply Classical.byContradiction
    intro hn
    exact bad (fun i hi => Classical.byContradiction fun ne => hn ⟨i,hi,ne⟩)
  obtain ⟨i,hi,ne⟩ := bad
  unfold freeRight at ne
  rw [← cp i] at ne
  have w : cell (s+i) 0 = false := by
    cases h : cell (s+i) 0
    · rfl
    · simp [h] at ne
  rw [w] at ne
  refine ⟨(s+i)%P,Nat.mod_lt _ hp,?_⟩
  intro d hd dm
  obtain ⟨n,en⟩ := div d hd dm
  have eq : s+i+n*(d*P)=b+i := by
    rw [← Nat.mul_assoc,Nat.mul_comm n d,← en]; unfold b; omega
  apply splitLag per k d n (s+i) (by omega) (by unfold s; omega) _ w
  · rw [eq]; exact ne
  · rw [eq,Nat.pow_succ]; change b+i < s*3; unfold b at *; omega

open Classical in
noncomputable def hits (f : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => hits f n + if f n then 1 else 0

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

private theorem cover (G : Nat → Nat → Prop) (K P : Nat)
    (h : ∀ k ≥ K, ∃ r < P, G r k) (n : Nat) :
    n ≤ K + total (fun r => hits (G r) n) P := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : K ≤ n
    · obtain ⟨r,hr,hg⟩ := h n hn
      have step (p : Nat) :
          total (fun j => hits (G j) n) p + (if r<p then 1 else 0) ≤
          total (fun j => hits (G j) (n+1)) p := by
        induction p with
        | zero => simp [total]
        | succ p ip =>
          rw [total,total,hits]
          by_cases e : r=p
          · subst p; simp [hg] at ip ⊢; omega
          split <;> split at ip <;> omega
      have a := step P
      rw [ite_eq_left hr] at a
      omega
    · omega

private theorem peak (f : Nat → Nat) {p : Nat} (hp : 0 < p) :
    ∃ r < p, total f p ≤ p * f r := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases h : 0 < p
    · obtain ⟨r,hr,e⟩ := ih h
      by_cases a : f p ≤ f r
      · exact ⟨r,by omega,by rw [total,Nat.succ_mul]; omega⟩
      · have := Nat.mul_le_mul_left p (show f r ≤ f p by omega)
        exact ⟨p,by omega,by rw [total,Nat.succ_mul]; omega⟩
    · have : p=0 := by omega
      subst p; exact ⟨0,by decide,by simp [total]⟩

private theorem often (Q : Nat → Nat → Prop) (p : Nat)
    (h : ∀ a, ∃ m ≥ a, ∃ r < p, Q r m) :
    ∃ r < p, ∀ a, ∃ m ≥ a, Q r m := by
  induction p with
  | zero => obtain ⟨_,_,_,hr,_⟩ := h 0; omega
  | succ p ih =>
    by_cases e : ∀ a, ∃ m ≥ a, Q p m
    · exact ⟨p,by omega,e⟩
    have cutoff : ∃ a, ∀ m ≥ a, ¬ Q p m := by
      apply Classical.byContradiction
      intro hn
      apply e
      intro a
      apply Classical.byContradiction
      exact fun he => hn ⟨a,fun m hm em => he ⟨m,hm,em⟩⟩
    obtain ⟨a,ha⟩ := cutoff
    obtain ⟨r,hr,er⟩ := ih (by
      intro b
      obtain ⟨m,hm,r,hr,em⟩ := h (a+b)
      have ne : r ≠ p := fun eq => ha m (by omega) (eq ▸ em)
      exact ⟨m,by omega,r,by omega,em⟩)
    exact ⟨r,by omega,er⟩

/-- A fixed phase works for unbounded lag cutoffs m. At least
m/((m+1)P) of the first n scales work simultaneously for all lags
1,...,m in units of P. The horizons n are themselves unbounded. -/
theorem fixed_phase {P T : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → cell (t+P) 0 = cell t 0) :
    ∃ r < P, ∀ a, ∃ m ≥ a, ∃ n > m,
      m*n ≤ (m+1)*(P*hits (Good P r m) n) := by
  apply often (fun r m => ∃ n > m, m*n ≤ (m+1)*(P*hits (Good P r m) n)) P
  intro m
  obtain ⟨K,hK⟩ := every_scale hp per m
  let n := (m+1)*(K+1)
  have eq : n = (m+1)*K+(m+1) := Nat.mul_succ _ _
  have bound := cover (fun r => Good P r m) K P hK n
  obtain ⟨r,hr,high⟩ := peak (fun r => hits (Good P r m) n) hp
  refine ⟨m,Nat.le_refl _,r,hr,n,by omega,?_⟩
  have b := Nat.mul_le_mul_left (m+1) (show n ≤ K + P*hits (Good P r m) n by omega)
  rw [Nat.mul_add,Nat.succ_mul m n] at b
  omega

/-- For an alternating center, all sufficiently late scales work, with
no subsequence and no loss of frequency. -/
theorem alternating {T : Nat}
    (alt : ∀ i, cell (T+2*i) 0 = true ∧ cell (T+2*i+1) 0 = false) (m : Nat) :
    ∃ K, ∀ k ≥ K, Good 2 ((T+1)%2) m k := by
  have color (t : Nat) (ht : T ≤ t) : cell t 0 = decide (t%2 = T%2) := by
    by_cases h : t%2 = T%2
    · simp only [h,decide_true]
      exact (show t = T+2*((t-T)/2) by omega) ▸ (alt ((t-T)/2)).1
    · rw [decide_eq_false h]
      exact (congrArg (fun i => cell i 0) (show t=T+2*((t-T)/2)+1 by omega)).trans (alt _).2
  have per (t : Nat) (ht : T ≤ t) : cell (t+2) 0 = cell t 0 := by
    rw [color _ (by omega),color t ht,Nat.add_mod_right]
  obtain ⟨K,hK⟩ := every_scale (by decide : 0<2) per (m+1)
  refine ⟨K+T,?_⟩
  intro k hk
  obtain ⟨r,_,hr⟩ := hK k (by omega)
  obtain ⟨t,lo,_,phase,w,_⟩ := hr 1 (by decide) (by omega)
  have kt : k < 3^k := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2≤3) k)
  rw [color t (by omega),decide_eq_false_iff_not] at w
  rw [show (T+1)%2=r by omega]
  exact fun d hd dm => hr d hd (by omega)

/-- A predictor may choose a new short period independently in each
interval. At each sufficiently late scale it still makes a mistake on
a white tick on either specified neighbor. -/
theorem prediction_error {T : Nat}
    (alt : ∀ i, cell (T+2*i) 0 = true ∧ cell (T+2*i+1) 0 = false) (m : Nat) :
    ∃ K, ∀ k ≥ K, ∀ d, 0<d → d≤m → ∀ f : Nat → Bool,
    (∀ t, 3^k ≤ t → t+d*2 < 3^(k+1) → t%2=(T+1)%2 → f t = f (t+d*2)) →
    ∀ x : Int, x = 1 ∨ x = -1 →
    ∃ u, 3^k ≤ u ∧ u < 3^(k+1) ∧ u%2=(T+1)%2 ∧ cell u 0=false ∧ f u ≠ cell u x := by
  obtain ⟨K,hK⟩ := alternating alt m
  refine ⟨K+T,?_⟩
  intro k hk d hd dm f hf x hx
  obtain ⟨t,lo,hi,r,w,east,west⟩ := hK k (by omega) d hd dm
  have ne : cell t x ≠ cell (t+d*2) x := by rcases hx with rfl|rfl <;> assumption
  by_cases e : f t = cell t x
  · have kt : k < 3^k := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2≤3) k)
    refine ⟨t+d*2,by omega,hi,by omega,?_,?_⟩
    · have eq : t+d*2 = T+2*((t+d*2-T)/2)+1 := by omega
      exact congrArg (fun i => cell i 0) eq |>.trans (alt _).2
    · rw [← hf t lo hi r,e]; exact ne
  exact ⟨t,lo,by omega,r,w,e⟩

/-- If errors are measured against a p-periodic prediction of the masked
east trace, a fresh error must occur before twice the later start. -/
theorem error_deadline {T p : Nat} (hp : 0 < p)
    (per : ∀ t, T ≤ t → cell (t+p) 0 = cell t 0)
    (f : Nat → Bool) (s : Nat) (hs : T ≤ s) (pos : 0 < s)
    (period : ∀ t, s ≤ t → t < 2*s+p → f (t+p) = f t) :
    ∃ t, s ≤ t ∧ t < 2*(s+p) ∧ freeRight t ≠ f t := by
  apply Classical.byContradiction
  intro hn
  have eq (t : Nat) (a : s ≤ t) (b : t < 2*(s+p)) : freeRight t = f t :=
    Classical.byContradiction fun ne => hn ⟨t,a,b,ne⟩
  apply Nat.lt_irrefl (s+p)
  apply singleton_mask_window pos (by omega)
  · intro j _
    rw [show s+p+j=s+j+p by omega,per _ (by omega)]
  · intro j hj
    rw [eq _ (by omega) (by omega),eq _ (by omega) (by omega),
      show s+p+j=s+j+p by omega,period _ (by omega) (by omega)]

/-- Sparse exceptional blocks of any content, with an arbitrary offset A.
Between block n and its next possible exception b the predictor is exact.
This forces b < 2n+4+A/98 (real division). -/
theorem exceptional_blocks {T A n b : Nat}
    (per : ∀ t, T ≤ t → cell (t+98) 0 = cell t 0)
    (start : T ≤ A+98*(n+1))
    (f : Nat → Bool) (period : ∀ t, f (t+98) = f t)
    (clean : ∀ t, A+98*(n+1) ≤ t → t < A+98*b → freeRight t = f t) :
    98*b < A+196*n+392 := by
  obtain ⟨t,lo,hi,ne⟩ := error_deadline (by decide : 0<98) per f _ start
    (by omega) (fun t _ _ => period t)
  by_cases e : t < A+98*b
  · exact False.elim (ne (clean _ lo e))
  omega

theorem no_tripling {T A : Nat}
    (per : ∀ t, T ≤ t → cell (t+2) 0 = cell t 0)
    (f : Nat → Bool) (period : ∀ t, f (t+98) = f t) :
    ¬ ∀ j, ∀ t, A+98*(3^j+1) ≤ t → t < A+98*3^(j+1) → freeRight t = f t := by
  intro clean
  let j := T+A+5
  have hj : j < 3^j := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2≤3) j)
  have p98 (t : Nat) (ht : T ≤ t) : cell (t+98) 0 = cell t 0 :=
    periodic_mul (f:=fun a => cell a 0) per 49 t ht
  have bound := exceptional_blocks (n:=3^j) (b:=3^(j+1)) (A:=A) p98
    (by unfold j at *; omega) f period (clean j)
  rw [Nat.pow_succ] at bound
  unfold j at *
  omega

end Ruliology.CellularAutomata.Rule30SingletonScales
#print axioms Ruliology.CellularAutomata.Rule30SingletonScales.fixed_phase
#print axioms Ruliology.CellularAutomata.Rule30SingletonScales.prediction_error
#print axioms Ruliology.CellularAutomata.Rule30SingletonScales.no_tripling
