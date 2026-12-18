module
public import Ruliology.CellularAutomata.Rule30SingletonPeriodTwoTarget

/-! Sideways Newton decomposition for a prescribed alternating center.
The indices of D are the difference order and the time origin.
The phase calculation uses binary decimation, in the spirit of
Tigran Nersissian's Binomial Decimation and State Bounds for Rule 30.
The forcing term counts white cells with a black eastern neighbour. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30NewtonEscape
open Rule30SingletonPeriodTwoTarget Rule30ZeroBoundary Rule30PeriodTwoSideways

def D (f : Nat → Bool) : Nat → Nat → Bool
  | 0,t => f t
  | n+1,t => D f n t ^^ D f n (t+1)

def newton (f : Nat → Bool) (n : Nat) := D f n 0

def wall (v : Nat → Bool) := alt (fun i => !v i)
def X (v : Nat → Bool) := recon (wall v)

/-- Boundary between a white cell at depth j and black at j-1. -/
def source (v : Nat → Bool) (j t : Nat) :=
  !X v j t && X v (j-1) t

/-- Linear transport of the internal sources, indexed by depth minus one. -/
def correction (v : Nat → Bool) : Nat → Nat → Bool
  | 0,_ => false
  | k+1,t => (correction v k t ^^ correction v k (t+1)) ^^ source v (k+1) t

theorem decompose (v : Nat → Bool) (k t : Nat) :
    X v (k+1) t = (D (wall v) k t ^^ correction v k t) := by
  induction k generalizing t with
  | zero => simp [X,recon,D,correction]
  | succ k ih =>
    have step : X v (k+2) t = (X v (k+1) (t+1) ^^ (X v (k+1) t || X v k t)) :=
      recon_two _ _ _
    rw [step,D,correction,source,Nat.add_sub_cancel,ih,ih]
    generalize D (wall v) k t = a
    generalize D (wall v) k (t+1) = b
    generalize correction v k t = c
    generalize correction v k (t+1) = d
    cases a <;> cases b <;> cases c <;> cases d <;> cases X v k t <;> rfl

theorem twice (f : Nat → Bool) (n t : Nat) :
    D f (n+2) t = (D f n t ^^ D f n (t+2)) := by
  simp only [D]
  cases D f n t <;> cases D f n (t+1) <;> cases D f n (t+2) <;> rfl

theorem decimate (v : Nat → Bool) (n t : Nat) :
    D (wall v) (2*n+1) (2*t) = D v n t := by
  induction n generalizing t with
  | zero =>
    change (wall v (2*t) ^^ wall v (2*t+1)) = v t
    unfold wall
    rw [alt_even,alt_odd]
    cases v t <;> rfl
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+2 by omega,twice,ih,show 2*t+2=2*(t+1) by omega,ih,D]

theorem constant_phase (v : Nat → Bool) (n t : Nat) :
    D (wall v) (2*n+2) (2*t) = false := by
  induction n generalizing t with
  | zero =>
    rw [twice]
    change (wall v (2*t) ^^ wall v (2*t+2)) = false
    unfold wall
    rw [show 2*t+2=2*(t+1) by omega,alt_even,alt_even]; rfl
  | succ n ih =>
    rw [show 2*(n+1)+2=2*n+2+2 by omega,twice,ih,show 2*t+2=2*(t+1) by omega,ih]; rfl

def evenSource (v : Nat → Bool) (n : Nat) := correction v (2*n+1) 0
def oddSource (v : Nat → Bool) (n : Nat) := correction v (2*n+2) 0

theorem even_depth (v : Nat → Bool) (n : Nat) :
    X v (2*n+2) 0 = (newton v n ^^ evenSource v n) := by
  rw [decompose,show D (wall v) (2*n+1) 0 = D v n 0 from decimate v n 0]
  rfl

theorem odd_depth (v : Nat → Bool) (n : Nat) :
    X v (2*n+3) 0 = oddSource v n := by
  rw [decompose,show D (wall v) (2*n+2) 0 = false from constant_phase v n 0]
  simp [oddSource]

private theorem diff_aff (v w : Nat → Bool) (n t : Nat)
    (h : ∀ i < n, v (t+i) = w (t+i)) :
    (D v n t ^^ D w n t) = (v (t+n) ^^ w (t+n)) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have e := ih t (fun i hi => h i (by omega))
    rw [h n (by omega)] at e
    have same : D v n t = D w n t := by
      cases a : D v n t <;> cases b : D w n t <;> simp [a,b] at e ⊢
    have a := ih (t+1) (by
      intro i hi
      rw [show t+1+i=t+(i+1) by omega]; exact h _ (by omega))
    rw [D,D,same,show t+(n+1)=t+1+n by omega,← a]
    cases D w n t <;> simp

/-- The correction can be computed without knowing the new eastern bit. -/
theorem causal (v w : Nat → Bool) (n : Nat) (h : ∀ i < n, v i = w i) :
    evenSource v n = evenSource w n := by
  have a := tri_even (fun i => !v i) (fun i => !w i) n
    (by intro i hi; rw [h i hi])
  change (X v (2*n+2) 0 ^^ X w (2*n+2) 0) = ((!v n) ^^ (!w n)) at a
  rw [even_depth,even_depth] at a
  have b : (newton v n ^^ newton w n) = (v n ^^ w n) := by
    simpa [newton] using diff_aff v w n 0 (by simpa using h)
  cases x : newton v n <;> cases y : newton w n <;>
    cases z : evenSource v n <;> cases q : evenSource w n <;>
    cases i : v n <;> cases j : w n <;> simp [x,y,z,q,i,j] at a b ⊢

def east (T : Nat) := u (right T)

theorem even_candidate (T n : Nat) :
    candidate T (2*n+2) = (newton (east T) n ^^ evenSource (east T) n) :=
  even_depth _ _

theorem odd_candidate (T n : Nat) :
    candidate T (2*n+3) = oddSource (east T) n := odd_depth _ _

def past (v : Nat → Bool) (n i : Nat) := if i < n then v i else false
def predict (v : Nat → Bool) (n : Nat) :=
  newton (past v n) n ^^ evenSource (past v n) n

theorem prediction (T n : Nat) :
    candidate T (2*n+2) = (east T n ^^ predict (east T) n) := by
  let v := east T
  have h : ∀ i < n, v i = past v n i := by intro i hi; simp [past,hi]
  have b : (newton v n ^^ newton (past v n) n) = v n := by
    have e := diff_aff v (past v n) n 0 (by simpa using h)
    simpa [newton,show past v n n = false by simp [past]] using e
  rw [even_candidate]
  change (newton v n ^^ evenSource v n) = (v n ^^ predict v n)
  rw [causal v _ n h,predict,← b]
  cases newton v n <;> cases newton (past v n) n <;> simp

theorem predictor_iff : Escape ↔ ∀ T, 0 < T → Passed T →
    (∃ n, T < 2*n+2 ∧ east T n ≠ predict (east T) n) ∨
    (∃ n, T < 2*n+3 ∧ oddSource (east T) n = true) := by
  constructor
  · intro esc T pos pass
    obtain ⟨d,hd,b⟩ := esc T pass
    obtain ⟨n,rfl|rfl⟩ : ∃ n,d=2*n+2 ∨ d=2*n+3 := ⟨(d-2)/2,by omega⟩
    · refine Or.inl ⟨n,hd,?_⟩
      intro e
      simp [prediction,e] at b
    · exact Or.inr ⟨n,hd,(odd_candidate T n).symm.trans b⟩
  · intro h T pass
    by_cases z : T = 0
    · subst T; exact ⟨1,by decide,rfl⟩
    rcases h T (by omega) pass with ⟨n,hn,b⟩|⟨n,hn,b⟩
    · refine ⟨_,hn,?_⟩
      rw [prediction]
      cases a : east T n <;> cases c : predict (east T) n <;> simp [a,c] at b ⊢
    · exact ⟨_,hn,(odd_candidate T n).trans b⟩

theorem add_order (f : Nat → Bool) (a b t : Nat) :
    D f (a+b) t = D (D f a) b t := by
  induction b generalizing t with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc,D,ih,ih,D]

theorem dyadic (f : Nat → Bool) (k t : Nat) :
    D f (2^k) t = (f t ^^ f (t+2^k)) := by
  induction k generalizing f t with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two,add_order,ih,ih,ih,Nat.add_assoc]
    cases f t <;> cases f (t+2^k) <;> cases f (t+(2^k+2^k)) <;> rfl

theorem transpose (f : Nat → Bool) (t n : Nat) :
    D (newton f) t n = D f n t := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [D,ih,ih,D]
    cases D f n t <;> simp

theorem gap (v : Nat → Bool) (k t : Nat)
    (h : ∀ i ≤ t, newton v (2^k+i) = false) : v (t+2^k) = v t := by
  have zero (s n : Nat) (hz : ∀ i ≤ s, newton v (n+i) = false) :
      D (newton v) s n = false := by
    induction s generalizing n with
    | zero => exact hz 0 (by omega)
    | succ s ih =>
      rw [D,ih n (fun i hi => hz i (by omega)),ih (n+1) (by
        intro i hi; rw [show n+1+i=n+(i+1) by omega]; exact hz _ (by omega))]
      rfl
  have e := zero t _ h
  rw [transpose,dyadic] at e
  cases a : v t <;> cases b : v (t+2^k) <;> simp [a,b] at e ⊢

/-- The comparison only needs to survive through depth T+4H.
If it does, the dyadic band contains a nonzero Newton coefficient. -/
theorem band {T : Nat} (pos : 0 < T) (pass : Passed T) (k : Nat)
    (white : ∀ d, T < d → d ≤ T+4*2^k → candidate T d = false) :
    ∃ n, 2^k ≤ n ∧ n < 2*2^k+T/2 ∧ newton (east T) n = true := by
  apply Classical.byContradiction
  intro no
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  have read (t : Nat) (ht : t < T+4*2^k) :
      zrow (leftRow T) t 1 = alt (fun i => !east T i) t := by
    rw [zrow_light_cone (L':=candidate T) t 1 (by
      intro i hi le
      by_cases a : i ≤ T
      · exact pass.2 i hi a
      rw [leftRow_fin T i (by omega),white i (by omega) (by omega)])]
    exact Psi_col _ _
  have bound := jen_clock (L:=leftRow T) (m:=T) pos (Rule30Jen.cell_left_edge T)
    (leftRow_fin T) (T:=0) (ℓ:=T+4*2^k-1) (P:=2*2^k) (by omega) (by
      intro t _ ht
      rw [read _ (by omega),read _ (by omega)]
      obtain ⟨s,rfl|rfl⟩ : ∃ s,t=2*s ∨ t=2*s+1 := ⟨t/2,by omega⟩
      · rw [show 2*s+2*2^k=2*(s+2^k) by omega,alt_even,alt_even]
      · rw [show 2*s+1+2*2^k=2*(s+2^k)+1 by omega,alt_odd,alt_odd]
        have e := gap (east T) k s (by
          intro i hi
          cases a : newton (east T) (2^k+i)
          · rfl
          · exact False.elim (no ⟨_,by omega,by omega,a⟩))
        rw [e])
  omega

/-- Either a finite escape occurs or at least one pair of ones
cancels inside this explicit band. -/
theorem collision {T : Nat} (pos : 0 < T) (pass : Passed T) (k : Nat)
    (large : T < 2*2^k+2) :
    (∃ d, T < d ∧ d ≤ T+4*2^k ∧ candidate T d = true) ∨
    (∃ n, 2^k ≤ n ∧ n < 2*2^k+T/2 ∧
      newton (east T) n = true ∧ evenSource (east T) n = true) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  have white (d : Nat) (hd : T < d) (le : d ≤ T+4*2^k) : candidate T d = false := by
    cases a : candidate T d
    · rfl
    · exact False.elim (no ⟨_,hd,le,a⟩)
  obtain ⟨n,lo,hi,e⟩ := band pos pass k white
  refine ⟨n,lo,hi,e,?_⟩
  have a := white (2*n+2) (by omega) (by omega)
  rw [even_candidate,e] at a
  simpa using a

end Ruliology.CellularAutomata.Rule30NewtonEscape
#print axioms Ruliology.CellularAutomata.Rule30NewtonEscape.collision
#print axioms Ruliology.CellularAutomata.Rule30NewtonEscape.predictor_iff
