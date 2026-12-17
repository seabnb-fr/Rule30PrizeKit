import Std
import Ruliology.CellularAutomata.Rule30LeftUnbounded
import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30RightPeriods

/-! Rule 30 Prize submission: diagonal resets shorten the truncation period test (kit pull request #705).

Bundled so that the source builds at the verifier's kit commit: `Rule30RecordTruncations` (Tigran Nersissian with ChatGPT, OpenAI), `Rule30TruncationPeriods` (Trevor Cappallo with OpenAI Codex and Dot; submission R30-20261216-1866d7) and `Rule30TruncationReset` (Tigran Nersissian with Dot), renamed under `Rule30Submission`. -/

open Ruliology.CellularAutomata

/-!
# Binomial reconstruction and period transfer at left-diagonal records

All indices refer directly to Rule30Diagonals.D in the single-seed orbit.
The source at a site is the right bit AND the negated current bit. This
splits Rule 30 into a Pascal update plus a Boolean correction.
Starting from Rule30Jen.cell and Rule30Diagonals.D_step, binomialParity
reconstructs Rule30Prize.center as the parity of the weighted sources.
Slices.prefix_eq truncates this reconstruction at diagonal J through time J.

Q m is the largest least eventual period through left diagonal m.
Rule30Diagonals.D_periodic makes these periods dyadic and
Rule30Diagonals.transducer_periodic bounds each increase by doubling.
At a strict increase Rule30LeftReset.D_evper_or_evwhite forces the preceding
diagonal to settle to white. Slices.transfer extracts a spaced difference of
the truncated reconstruction with least period 6 * Q m. Applying the inverse
period bound gives leastAtRecord and periodShape for the truncation itself.
Finally recordTruncations uses Rule30LeftUnbounded.D_period_unbounded to
obtain arbitrarily long exact center prefixes with arbitrarily large least
eventual periods of their extensions. This leaves center periodicity open.

arbitrarily_deep_large_periods combines Rule30LeftUnbounded.D_least_period_unbounded
with Rule30RightPeriods.period_gt: at arbitrarily large depths j every positive
eventual period of D j and of R j exceeds any given bound. white_precedes_large_periods
takes j at a strict record, so D j is eventually white while every positive eventual
period of D (j + 1), R j and R (j + 1) exceeds the bound.
-/

namespace Rule30Submission.RecordTruncations
open Rule30Diagonals Rule30LeftReset

/-- Eventual periodicity with the indicated period, as in Rule30LeftReset.EvPer. -/
abbrev Tail := Rule30LeftReset.EvPer

/-- Every multiple of an eventual period is an eventual period. -/
theorem multiple {f : Nat → Bool} {p : Nat} (h : Tail f p) (k : Nat) :
    Tail f (p*k) := Rule30LeftUnbounded.EvPer.of_dvd h (Nat.dvd_mul_right _ _)

/-- The least positive eventual period of a Boolean stream. -/
def Least (f : Nat → Bool) (p : Nat) :=
  0 < p ∧ Tail f p ∧ ∀ q, 0 < q → Tail f q → p ≤ q

/-- A positive eventual period guarantees a least positive eventual period. -/
theorem least_exists {f : Nat → Bool} (p : Nat) (hp : 0 < p) (e : Tail f p) :
    ∃ q, Least f q := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases h : ∃ q < p, 0 < q ∧ Tail f q
    · obtain ⟨q,a,b,c⟩ := h; exact ih q a b c
    exact ⟨p,hp,e,fun q hq t => Nat.le_of_not_gt (fun lt => h ⟨q,lt,hq,t⟩)⟩

/-- The least eventual period divides every eventual period by division with remainder. -/
theorem least_dvd {f : Nat → Bool} {p q : Nat} (h : Least f p) (e : Tail f q) :
    p ∣ q := by
  apply Nat.dvd_of_mod_eq_zero
  have a := Nat.mod_lt q h.1
  by_cases b : q%p = 0
  · exact b
  obtain ⟨s,u⟩ := multiple h.2.1 (q/p)
  obtain ⟨t,v⟩ := e
  apply False.elim
  apply Nat.not_le_of_lt a
  apply h.2.2 _ (by omega)
  refine ⟨s+t,?_⟩
  intro i hi
  rw [← u (i+q%p) (by omega),Nat.add_assoc,Nat.mod_add_div,v _ (by omega)]

/-- Every natural divisor of a power of two is a power of two. -/
theorem dyadic {p : Nat} (n : Nat) (h : p ∣ 2^n) : ∃ k, p = 2^k := by
  induction n generalizing p with
  | zero =>
    rw [Nat.pow_zero] at h
    exact ⟨0,Nat.eq_one_of_dvd_one h⟩
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at h
    obtain ⟨q,e⟩ := h
    by_cases a : p%2 = 0
    · have hp : p = 2*(p/2) := by omega
      rw [hp,Nat.mul_assoc] at e
      obtain ⟨k,b⟩ := ih (p := p/2) ⟨q,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e⟩
      exact ⟨k+1,by rw [hp,b,Nat.pow_succ,Nat.mul_comm]⟩
    · have eq := congrArg (fun x : Nat => x%2) e
      change 2*2^n % 2 = p*q % 2 at eq
      rw [Nat.mul_mod p q, Nat.mul_mod_right] at eq
      rw [show p%2 = 1 by omega,Nat.one_mul,Nat.mod_mod] at eq
      have hq : q = 2*(q/2) := by omega
      rw [hq,Nat.mul_left_comm] at e
      exact ih ⟨q/2,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e⟩

/-- Rule30Diagonals.D_periodic implies a dyadic least eventual period on each left diagonal. -/
theorem leastDyadic (j : Nat) : ∃ k, Least (D j) (2^k) := by
  obtain ⟨p,h⟩ := least_exists _ (Nat.pow_pos (by decide : 0 < 2)) (D_periodic j)
  obtain ⟨k,e⟩ := dyadic j (least_dvd h (D_periodic j))
  exact ⟨k,e ▸ h⟩

/-- Base-two logarithm of the least eventual period of the specified left diagonal. -/
noncomputable def exponent (j : Nat) := Classical.choose (leastDyadic j)

/-- The chosen exponent realizes the least eventual period of the diagonal. -/
theorem minimal (j : Nat) : Least (D j) (2^exponent j) := Classical.choose_spec (leastDyadic j)

/-- Largest period exponent among left diagonals up to the given depth. -/
noncomputable def peak : Nat → Nat
| 0 => exponent 0
| j+1 => max (peak j) (exponent (j+1))

/-- The running maximum dominates each earlier period exponent. -/
theorem dominates (j i : Nat) (h : i ≤ j) : exponent i ≤ peak j := by
  induction j with
  | zero => have e : i = 0 := by omega
            simp [e,peak]
  | succ j ih =>
    rw [peak]
    by_cases e : i = j+1
    · subst i; omega
    have := ih (by omega); omega

/-- Every diagonal through depth j eventually repeats with period two to the peak exponent. -/
theorem shared (j i : Nat) (h : i ≤ j) : Tail (D i) (2^peak j) := by
  have a := multiple (minimal i).2.1 (2^(peak j-exponent i))
  rw [← Nat.pow_add,Nat.add_sub_of_le (dominates j i h)] at a
  exact a

/-- Maximum of the least eventual periods of D 0 through D m. -/
noncomputable def Q (m : Nat) := 2^peak m

/-- Rule30LeftUnbounded.D_period_unbounded bounds depth in terms of its period record. -/
theorem bound (m : Nat) : m < 2^(2*Q m) := by
  obtain ⟨j,hj,bad⟩ := Rule30LeftUnbounded.D_period_unbounded (Q m) (Nat.two_pow_pos _)
  exact Nat.lt_of_not_ge (fun h => bad (shared m j (Nat.le_trans hj h)))

/-- A strict increase in the running record is attained by the new diagonal. -/
theorem newLeast (m : Nat) (h : Q m < Q (m+1)) : Least (D (m+1)) (Q (m+1)) := by
  unfold Q at *
  rw [peak] at h ⊢
  cases Nat.le_total (exponent (m+1)) (peak m) with
  | inl a => rw [Nat.max_eq_left a] at h; omega
  | inr a => rw [Nat.max_eq_right a]; exact minimal _

/-- A record diagonal cannot eventually repeat with the previous record period. -/
theorem noOld (m : Nat) (h : Q m < Q (m+1)) : ¬ Tail (D (m+1)) (Q m) :=
  fun e => Nat.not_le_of_lt h ((newLeast m h).2.2 _ (Nat.two_pow_pos _) e)

/-- Rule30LeftReset.D_evper_or_evwhite forces white stabilization immediately before each
record. -/
theorem reset (m : Nat) (h : Q m < Q (m+1)) : EvWhite (D m) := by
  cases m with
  | zero => exact False.elim (noOld 0 h (D_one_evper _))
  | succ j => exact (D_evper_or_evwhite (shared (j+1) j (by omega))
      (shared (j+1) (j+1) (by omega))).resolve_left (noOld _ h)

/-- Every strict increase of Q doubles it, by Rule30Diagonals.transducer_periodic. -/
theorem record (m : Nat) (h : Q m < Q (m+1)) : Q (m+1) = Q m * 2 := by
  have t : Tail (D (m+1)) (Q m * 2) := by
    cases m with
    | zero => exact D_one_evper _
    | succ j =>
      obtain ⟨a,u⟩ := shared (j+1) j (by omega)
      obtain ⟨b,v⟩ := shared (j+1) (j+1) (by omega)
      rw [Nat.mul_comm]
      refine ⟨a+b+Q (j+1),transducer_periodic
        (F := fun t x => D j t ^^ (D (j+1) t || x))
        (fun t _ => D_step j t) (fun t ht => ?_)⟩
      funext x
      unfold Q
      rw [u _ (by omega), v _ (by omega)]
  have b := (newLeast m h).2.2 _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide)) t
  have lt : peak m < peak (m+1) := Nat.lt_of_not_ge
    (fun e => Nat.not_le_of_lt h (Nat.pow_le_pow_right (by decide : 0 < 2) e))
  exact Nat.le_antisymm b (by unfold Q; rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) lt)

/-- The depth bound forces a doubling beyond every prescribed depth. -/
theorem infinitely_many_doublings (N : Nat) :
    ∃ m ≥ N, Q m < Q (m+1) ∧ Q (m+1) = Q m * 2 := by
  apply Classical.byContradiction
  intro hn
  have b (k : Nat) : Q (N+k) ≤ Q N := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have h : Q (N+k+1) ≤ Q (N+k) := Nat.le_of_not_gt
        (fun a => hn ⟨N+k,by omega,a,record _ a⟩)
      exact Nat.le_trans h ih

  have e := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_left 2 (b (2^(2*Q N))))
  have a := bound (N+2^(2*Q N))
  omega

/-- A positive eventual period of a right diagonal already holds from time
zero, since the right diagonal has a positive period from time zero. -/
private theorem rightTail_gt {j p : Nat} (hj : 1 ≤ j) (hp : 0 < p)
    (tail : Tail (R j) p) : (j + 1) / 2 < p := by
  apply Rule30RightPeriods.period_gt hj hp
  obtain ⟨onset, h⟩ := tail
  intro t
  have large : onset ≤ onset * 2 ^ j := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left onset (Nat.two_pow_pos j)
  have e := h (t + onset * 2 ^ j) (by omega)
  rw [show t + onset * 2 ^ j + p = (t + p) + onset * 2 ^ j by omega,
    Rule30RightPeriods.PerF.mul (R_periodic j) onset (t + p),
    Rule30RightPeriods.PerF.mul (R_periodic j) onset t] at e
  exact e

/-- At arbitrarily large common depths, all positive eventual periods of
both diagonals exceed any prescribed bound. -/
theorem arbitrarily_deep_large_periods (depth limit : Nat) :
    ∃ j ≥ depth, (∀ p, 0 < p → Tail (D j) p → limit < p) ∧
      ∀ p, 0 < p → Tail (R j) p → limit < p := by
  let cutoff := depth + 2 * limit + 1
  obtain ⟨j, noSmall⟩ :=
    Rule30LeftUnbounded.D_least_period_unbounded (max limit (2 ^ cutoff))
  have deep : cutoff < j := by
    apply Nat.lt_of_not_ge
    intro shallow
    exact noSmall _ (Nat.two_pow_pos _) (Nat.le_trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) shallow) (Nat.le_max_right _ _)) (D_periodic j)
  unfold cutoff at deep
  refine ⟨j, by omega, ?_, ?_⟩
  · intro p pos per
    exact Nat.lt_of_not_ge (fun small => noSmall p pos
      (Nat.le_trans small (Nat.le_max_left _ _)) per)
  · intro p pos per
    have low := rightTail_gt (by omega : 1 ≤ j) pos per
    omega

/-- Arbitrarily deep white left diagonals immediately precede left diagonals
with large least periods. Both corresponding right diagonals also have large
least periods. -/
theorem white_precedes_large_periods (depth limit : Nat) :
    ∃ j ≥ depth, EvWhite (D j) ∧
      (∀ p, 0 < p → Tail (D (j + 1)) p → limit < p) ∧
      ∀ p, 0 < p → (Tail (R j) p ∨ Tail (R (j + 1)) p) → limit < p := by
  obtain ⟨j, deep, recordStep, _⟩ :=
    infinitely_many_doublings (depth + 2 ^ (2 * limit) + 2 * limit + 2)
  have powPositive : 0 < 2 ^ (2 * limit) := Nat.two_pow_pos _
  have large : limit < Q j := by
    apply Nat.lt_of_not_ge
    intro small
    have monotone := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left 2 small)
    have depthBound := bound j
    omega
  refine ⟨j, by omega, reset j recordStep, ?_, ?_⟩
  · intro p pos per
    exact Nat.lt_of_le_of_lt (Nat.le_of_lt large)
      (Nat.lt_of_lt_of_le recordStep ((newLeast j recordStep).2.2 p pos per))
  · intro p pos per
    rcases per with h | h
    · have low := rightTail_gt (by omega : 1 ≤ j) pos h
      omega
    · have low := rightTail_gt (by omega : 1 ≤ j + 1) pos h
      omega

namespace Newton

/-- Periodicity starting at index zero. -/
def Per (f : Nat → Bool) (p : Nat) := ∀ t, f (t+p) = f t

/-- A Boolean stream indexed by natural numbers. -/
abbrev S := Nat → Bool

/-- Pointwise XOR of two streams. -/
def plus (f g : S) : S := fun i => f i ^^ g i

/-- Shift a stream forward by one sample. -/
def sh (f : S) : S := fun i => f (i+1)

/-- For a stream periodic from zero, every eventual period holds from zero. -/
theorem pure_tail {f : S} {p q : Nat} (hp : 0 < p) (h : Per f p) (t : Tail f q) : Per f q := by
  obtain ⟨τ,b⟩ := t
  have move (i k : Nat) : f (i+p*k) = f i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]
  intro i
  have l := Nat.mul_le_mul_right τ hp
  rw [← move (i+q) τ,show i+q+p*τ=i+p*τ+q by omega,b _ (by omega),move]
end Newton
namespace Lift

/-- An integer local update on a three-cell neighborhood. -/
abbrev Rule := Nat → Nat → Nat → Nat

/-- Parity of a natural number. -/
def bit (a : Nat) := decide (a%2=1)

/-- Oriented Pascal update with a unit correction for a white center and black right cell. -/
def side (a b c : Nat) := a+b+(bit c && !bit b).toNat

/-- A local update is compatible when parity commutes with the Rule 30 update. -/
def Compatible (g : Rule) := ∀ a b c, bit (g a b c) = Rule30Jen.rule (bit a) (bit b) (bit c)

/-- Parity sends addition to XOR. -/
theorem bit_add (a b : Nat) : bit (a+b) = (bit a ^^ bit b) := by
  unfold bit
  rw [Nat.add_mod]
  rcases show a%2=0 ∨ a%2=1 by omega with h|h <;>
    rcases show b%2=0 ∨ b%2=1 by omega with j|j <;> rw [h,j] <;> decide

/-- Embedding a bit as a natural number preserves its parity. -/
theorem bit_bool (x : Bool) : bit x.toNat = x := by cases x <;> decide

/-- The oriented Pascal correction reproduces Rule30Jen.rule modulo two. -/
theorem side_ok : Compatible side := by
  intro a b c
  simp only [side,bit_add,bit_bool,Rule30Jen.rule]
  cases bit a <;> cases bit b <;> cases bit c <;> rfl

/-- Integer orbit with a single unit at the origin. -/
def run (g : Rule) : Nat → Int → Nat
| 0,x => if x=0 then 1 else 0
| t+1,x => g (run g t (x-1)) (run g t x) (run g t (x+1))

/-- Every compatible integer orbit reduces to Rule30Jen.cell at every site and time. -/
theorem reduction (g : Rule) (h : Compatible g) (t : Nat) (x : Int) :
    bit (run g t x) = Rule30Jen.cell t x := by
  induction t generalizing x with
  | zero => by_cases a : x=0 <;> simp [run,Rule30Jen.cell,a,bit]
  | succ t ih => rw [run,h,ih,ih,ih,Rule30Jen.cell]
end Lift

namespace Source
open Lift

/-- Source indicator on positive diagonal j at offset d from the center. -/
def mark (j d : Nat) := D j (j+d-1) && !(D (j-1) (j+d-1))

/-- Each positive-index source reads a white cell with a black eastern neighbor. -/
theorem physical (m d : Nat) :
    mark (m+1) d = (Rule30Jen.cell (m+d) (-(d:Int)+1) && !Rule30Jen.cell (m+d) (-(d:Int))) := by
  unfold mark
  rw [show m+1+d-1=m+d by omega,Nat.add_sub_cancel,D,D]
  rw [show (↑(m+1:Nat):Int)-↑(m+d:Nat) = -(d:Int)+1 by omega,
      show (m:Int)-↑(m+d:Nat) = -(d:Int) by omega]

/-- The oriented integer lift is a Pascal recurrence driven by the Boolean source. -/
theorem force (m d : Nat) :
    run side (m+d+1) (-(d:Int)) =
      run side (m+d) (-(d:Int)-1) + run side (m+d) (-(d:Int)) + (mark (m+1) d).toNat := by
  rw [run,side,reduction _ side_ok,reduction _ side_ok,physical]
end Source
namespace Slices
open Newton Source

/-- Left diagonal j starting when it meets the center. -/
def b (j d : Nat) := D j (j+d)

/-- Source streams with a unit boundary at diagonal zero. -/
def src : Nat → S
| 0 => fun _ => true
| j+1 => mark (j+1)

/-- Coefficients of f(z²/(1+z))/(1+z) in characteristic two. -/
def B (f : S) : Nat → Bool
| 0 => f 0
| 1 => f 0
| n+2 => B f (n+1) ^^ B (sh f) n

/-- XOR of delayed source transforms from diagonal zero through the truncation index. -/
def G : Nat → S
| 0 => B (src 0)
| j+1 => fun n => G j n ^^ (if j+1 ≤ n then B (src (j+1)) (n-(j+1)) else false)

/-- The source transform B is linear over binary streams. -/
theorem distrib (f g : S) (n : Nat) :
    B (plus f g) n = (B f n ^^ B g n) := by
  induction n using Nat.strongRecOn generalizing f g with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | n+2 =>
      rw [B,B.eq_3 f,B.eq_3 g,ih (n+1) (by omega),
          show sh (plus f g) = plus (sh f) (sh g) by rfl,ih n (by omega)]
      cases B f (n+1) <;> cases B g (n+1) <;> cases B (sh f) n <;> cases B (sh g) n <;> rfl

/-- The first sample of b j is the official center bit at time j. -/
theorem atCenter (j : Nat) : b j 0 = Rule30Prize.center j := by
  rw [b,D,Nat.add_zero,Int.sub_self]; rfl

/-- Rule30Diagonals.D_zero initializes the zeroth source. -/
theorem init0 : b 0 = src 0 := funext (fun d => by
  unfold b; rw [D_zero]; rfl)

/-- The first source is the XOR of the first two diagonal tails. -/
theorem init1 : src 1 = plus (b 1) (b 0) := by
  funext d
  change mark 1 d = _
  rw [mark,show 1+d-1=d by omega,show 1-1=0 by decide,D_zero]
  unfold plus b
  rw [show 1+d=d+1 by omega,D_one,D_zero]
  simp

/-- Rule30Diagonals.D_step expresses the source using three adjacent diagonal tails. -/
theorem source_step (j : Nat) :
    src (j+2) = plus (plus (b (j+2)) (b (j+1))) (sh (b j)) := by
  funext d
  rw [src,mark,Nat.add_sub_cancel,show j+1+1+d-1=j+1+d by omega]
  unfold plus sh b
  rw [show j+2+d=j+1+d+1 by omega,show j+(d+1)=j+1+d by omega,D_step j]
  generalize D j (j+1+d) = x
  generalize D (j+1) (j+1+d) = y
  generalize D (j+2) (j+1+d) = z
  cases x <;> cases y <;> cases z <;> rfl

/-- Adding the next source adds its transform with the appropriate delay. -/
theorem insert (j n : Nat) :
    G (j+1) (j+1+n) = (G j (j+1+n) ^^ B (src (j+1)) n) := by
  simp [G,Nat.le_add_right]

/-- Adjacent source terms cancel, leaving only two boundary diagonals after truncation. -/
theorem telescope (j n : Nat) :
    G (j+1) (j+1+n) =
      (B (b (j+1)) n ^^ B (b j) (n+1) ^^ B (b j) n) := by
  induction j generalizing n with
  | zero =>
    rw [insert,G,← init0,init1,distrib,show 0+1+n=n+1 by omega]
    cases B (b 0) (n+1) <;> cases B (b 1) n <;> cases B (b 0) n <;> rfl
  | succ j ih =>
    rw [insert,show j+1+1+n=j+1+(n+1) by omega,ih,source_step,
        distrib,distrib,B.eq_3 (b j) n]
    generalize B (b (j+1)) (n+1) = a
    generalize B (b j) (n+1) = c
    generalize B (sh (b j)) n = d
    generalize B (b (j+2)) n = e
    generalize B (b (j+1)) n = f
    cases a <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-- For every J, the truncated source sum G J agrees with Rule30Prize.center at all times
through J. -/
theorem prefix_eq (J t : Nat) (h : t ≤ J) : G J t = Rule30Prize.center t := by
  induction J with
  | zero =>
    have : t=0 := by omega
    subst t; rw [G,← init0,B,atCenter]
  | succ J ih =>
    by_cases q : t=J+1
    · subst t
      have a := telescope J 0
      simp only [Nat.add_zero,B,atCenter] at a
      simpa using a
    simp [G,show ¬ J+1 ≤ t by omega,ih (by omega)]
end Slices
namespace Slices
open Newton

/-- Discard the first d terms of a stream. -/
def dropN (f : S) (d : Nat) : S := fun i => f (i+d)

/-- XOR the two translates by d and twice d. -/
def M (f : S) (d : Nat) : S := fun i => f (i+d) ^^ f (i+d+d)

/-- Applying the spaced XOR twice doubles its lag. -/
theorem doubled (f : S) (d : Nat) : M (M f d) d = M f (d*2) := by
  funext i
  simp only [M, show i+d+d=i+d*2 by omega,show i+d*2+d+d=i+d*2+d*2 by omega]
  simp

/-- A dyadic spaced XOR of the transformed stream shifts the input by the same dyadic amount. -/
theorem jump (f : S) (k : Nat) :
    M (B f) (2^k) = B (dropN f (2^k)) := by
  induction k generalizing f with
  | zero =>
    funext i
    change (B f (i+1) ^^ B f (i+2)) = B (sh f) i
    rw [B.eq_3 f i]; simp
  | succ k ih =>
    rw [Nat.pow_succ,← doubled,ih,ih]
    congr 1
    funext i
    unfold dropN
    rw [show i+2^k+2^k=i+2^k*2 by omega]

/-- The source transform B determines the input stream uniquely. -/
theorem inject (f g : S) (h : B f = B g) : f=g := by
  have e (i : Nat) : B (dropN f i) = B (dropN g i) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      have u := congrArg (fun s => M s (2^0)) ih
      rw [jump,jump] at u
      have l (s : S) : dropN (dropN s i) (2^0) = dropN s (i+1) := by
        funext t; unfold dropN; rw [show t+2^0+i=t+(i+1) by omega]
      rwa [l,l] at u
  funext i
  have u := congrFun (e i) 0
  simpa [B,dropN] using u

/-- An odd divisor of three times a power of two divides three. -/
theorem divides_aux (d k : Nat) (h : d ∣ 3*2^k) (a : d%2=1) : d ∣ 3 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at h
    obtain ⟨m,e⟩ := h
    have v := congrArg (fun x : Nat => x%2) e
    rw [Nat.mul_mod d m,a] at v
    have z : m=2*(m/2) := by omega
    apply ih
    refine ⟨m/2,?_⟩
    rw [z,Nat.mul_left_comm] at e
    omega

/-- For a stream of period twice a dyadic lag but without that half-period, B triples the least
period. -/
theorem exact_B (f : S) (k : Nat)
    (periodic : Per f (2^k*2)) (short : ¬ Per f (2^k)) :
    Least (B f) (3*(2^k*2)) := by
  let r := 2^k
  let s := B f
  have rp : 0 < r := Nat.pow_pos (by decide)
  have full : M s (r*2) = s := by
    change M (B f) (2^k*2) = B f
    rw [← Nat.pow_succ,jump,show dropN f (2^(k+1))=f by
      funext i; rw [dropN,Nat.pow_succ]; exact periodic i]
  have low : M s r ≠ s := by
    intro e
    unfold s r at e
    rw [jump] at e
    exact short (fun t => congrFun (inject _ _ e) t)
  have rel (i : Nat) : (s (i+2*r) ^^ s (i+4*r)) = s i := by
    have := congrFun full i
    unfold M at this
    rwa [show i+r*2+r*2=i+4*r by omega,show i+r*2=i+2*r by omega] at this
  have all : Per s (3*(r*2)) := by
    intro i
    have a := rel i
    have b := rel (i+2*r)
    rw [show i+2*r+2*r=i+4*r by omega,show i+2*r+4*r=i+3*(r*2) by omega] at b
    rw [← a,← b]; cases s (i+4*r) <;> cases s (i+3*(r*2)) <;> rfl
  have big : ¬ Per s (r*2) := by
    intro w
    have a (i : Nat) : s i = false := by
      have b := congrFun full i
      unfold M at b
      rw [w (i+r*2),w i] at b; simpa using b.symm
    apply low; funext i; simp [M,a]
  have mid : ¬ Per s (3*r) := by
    intro w
    apply low; funext i
    have a := rel i
    rw [show i+4*r=i+r+3*r by omega,w,Bool.xor_comm,show i+2*r=i+r+r by omega] at a
    exact a
  have hp : 0 < 3*(r*2) := by omega
  have ht : Tail s (3*(r*2)) := ⟨0,fun i _ => all i⟩
  obtain ⟨p,hp'⟩ := least_exists _ hp ht
  obtain ⟨d,e⟩ := least_dvd hp' ht
  have pos := hp'.1
  have z : 0 < d := Nat.pos_of_ne_zero (by intro u; rw [u,Nat.mul_zero] at e; omega)
  have rep (l n : Nat) (hn : p*l=n) : Per s n := by
    subst n
    exact pure_tail hp all (multiple hp'.2.1 l)
  by_cases a : d%2=0
  · have b : d=d/2*2 := by omega
    rw [b,← Nat.mul_assoc p] at e
    exact False.elim (mid (rep (d/2) _ (by omega)))
  have u := divides_aux d (k+1) (by rw [Nat.pow_succ]; exact ⟨p,e.trans (Nat.mul_comm _ _)⟩)
    (by omega)
  obtain ⟨l,g⟩ := u
  have v := Nat.le_of_dvd (by decide : 0<3) (show d ∣ 3 from ⟨l,g⟩)
  have h : d=1 ∨ d=3 := by omega
  rcases h with h|h
  · rw [h,Nat.mul_one] at e
    change Least s (3*(r*2))
    rwa [e]
  rw [h] at e
  exact False.elim (big (rep 1 _ (by omega)))

/-- The transform of the zero stream vanishes. -/
theorem vanish (f : S) (h : ∀ i, f i = false) (n : Nat) : B f n = false := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    match n with
    | 0 | 1 => exact h 0
    | n+2 =>
      rw [B,ih (n+1) (by omega) _ h,ih n (by omega) (sh f) (fun j => h (j+1))]
      rfl

/-- After the preceding diagonal settles to white, the dyadic difference isolates the next
diagonal. -/
theorem extract (m k : Nat) (off : ∀ i, b m (i+2^k)=false) :
    M (dropN (G (m+1)) (m+1)) (2^k) = B (dropN (b (m+1)) (2^k)) := by
  have z (i : Nat) : (B (b m) (i+2^k) ^^ B (b m) (i+2^k+2^k)) = false := by
    have e := congrFun (jump (b m) k) i
    exact e.trans (vanish _ off i)
  have a (i : Nat) : B (b m) (i+2^k) = B (b m) (i+2^k+2^k) := by
    have e := z i
    exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ e
  rw [← jump]
  funext i
  simp only [M,dropN,Nat.add_comm (i+2^k) (m+1),Nat.add_comm (i+2^k+2^k) (m+1),
     telescope,show i+2^k+1=i+1+2^k by omega,show i+2^k+2^k+1=i+1+2^k+2^k by omega]
  rw [a (i+1),a i]
  cases B (b m) (i+1+2^k+2^k) <;> cases B (b m) (i+2^k+2^k) <;>
    cases B (b (m+1)) (i+2^k) <;> cases B (b (m+1)) (i+2^k+2^k) <;> rfl

/-- At every left-diagonal record m+1, some dyadic spaced XOR of the truncated sum starting at
m+1 has least eventual period three times the new record. Uses
Rule30LeftReset.D_evper_or_evwhite via reset and the transform law exact_B. -/
theorem transfer (m : Nat) (h : Q m < Q (m+1)) :
    ∃ k, Least (M (dropN (G (m+1)) (m+1)) (2^k)) (3*(Q m*2)) := by
  have z := newLeast m h
  rw [record m h] at z
  obtain ⟨T,g⟩ := reset m h
  obtain ⟨U,u⟩ := z.2.1
  let k := T+U
  have high : T+U < 2^k := Nat.lt_two_pow_self
  refine ⟨k,?_⟩
  rw [extract _ _ (by intro i; unfold b; apply g; omega)]
  apply exact_B _ (peak m)
  · intro i
    change D (m+1) (m+1+(i+Q m*2+2^k)) = D (m+1) (m+1+(i+2^k))
    rw [show m+1+(i+Q m*2+2^k)=m+1+(i+2^k)+Q m*2 by omega,u _ (by omega)]
  · intro bad
    have pos : 0 < Q m := Nat.pow_pos (by decide)
    have v : Tail (D (m+1)) (Q m) := by
      refine ⟨m+1+2^k,fun i hi => ?_⟩
      have e := bad (i-(m+1+2^k))
      change D (m+1) (m+1+(i-(m+1+2^k)+Q m+2^k)) =
        D (m+1) (m+1+(i-(m+1+2^k)+2^k)) at e
      rwa [show m+1+(i-(m+1+2^k)+Q m+2^k)=i+Q m by omega,
        show m+1+(i-(m+1+2^k)+2^k)=i by omega] at e
    have := z.2.2 _ pos v
    omega

/-- Every eventual period of a record truncation is divisible by six times the previous record.
-/
theorem divisible (m p : Nat) (h : Q m < Q (m+1)) (hp : Tail (G (m+1)) p) :
    6 * Q m ∣ p := by
  obtain ⟨k,least⟩ := transfer m h
  rw [show 6*Q m=3*(Q m*2) by omega]
  apply least_dvd least
  obtain ⟨T,g⟩ := hp
  refine ⟨T,fun i hi => ?_⟩
  unfold M dropN
  rw [show i+p+2^k+(m+1)=i+2^k+(m+1)+p by omega,
    show i+p+2^k+2^k+(m+1)=i+2^k+2^k+(m+1)+p by omega,g _ (Nat.le_trans hi (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),g _ (Nat.le_trans hi (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)))]

end Slices
namespace IntegralSlices
open Lift Slices Source Newton

/-- The oriented integer lift in left-diagonal coordinates. -/
def Y (j d : Nat) := run side (j+d) (-(d:Int))

/-- The binary source embedded as a natural number. -/
def impulse (j d : Nat) := (src j d).toNat

/-- The oriented lift vanishes strictly west of the light cone. -/
theorem out (n : Nat) (i : Int) (h : i < -(n:Int)) : run side n i = 0 := by
  induction n generalizing i with
  | zero => simp [run,show i ≠ 0 by omega]
  | succ n ih =>
    rw [run,ih _ (by omega),ih i (by omega),ih _ (by omega)]; rfl

/-- The left boundary of the oriented lift is identically one. -/
theorem edge_val (d : Nat) : Y 0 d = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold Y at *
    rw [Nat.zero_add] at *
    rw [run,side,out d _ (by omega),out d _ (by omega),
      show -(↑(d+1:Nat):Int)+1= -(d:Int) by omega,ih]; rfl

/-- The first inner diagonal adds its source to the boundary value. -/
theorem one_val (d : Nat) : Y 1 d = Y 0 d + impulse 1 d := by
  unfold Y impulse
  rw [show 1+d=0+d+1 by omega,force 0 d,
      out (0+d) (-(d:Int)-1) (by omega),Nat.zero_add (run side _ _)]
  rfl

/-- Interior lifted diagonals obey the driven Pascal recurrence in diagonal coordinates. -/
theorem recY (j d : Nat) : Y (j+2) d = Y (j+1) d + Y j (d+1) + impulse (j+2) d := by
  unfold Y impulse
  rw [show j+2+d=j+1+d+1 by omega,force (j+1) d, Nat.add_comm (run side _ _),
      show j+1+d=j+(d+1) by omega,show -(d:Int)-1= -(↑(d+1:Nat):Int) by omega]
  rfl

/-- Weighted paths with steps of length one and two, sampling f once per path according to its
number of double steps. -/
def paths (f : Nat → Nat) : Nat → Nat
 | 0 => f 0
 | 1 => f 0
 | n+2 => paths f (n+1) + paths (fun d => f (d+1)) n

/-- Sum the contributions of successive source diagonals up to the specified depth. -/
def partialSum (j d : Nat) : Nat → Nat
 | 0 => impulse j d
 | n+1 => paths (fun i => impulse j (d+i)) (n+1) + partialSum (j+1) d n

/-- Path summation modulo two gives the Boolean source transform B. -/
theorem readParity (f : S) (n : Nat) :
    bit (paths (fun d => (f d).toNat) n) = B f n := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    match n with
    | 0 | 1 => exact bit_bool _
    | n+2 =>
      rw [paths,bit_add,ih (n+1) (by omega),B.eq_3]; exact congrArg (fun x => B f (n+1) ^^ x) (ih n (by omega) (sh f))

/-- The finite source sum obeys the same forced recurrence as the oriented lift. -/
theorem recSum (j d n : Nat) :
    partialSum j d (n+2) = partialSum j d (n+1) + partialSum j (d+1) n + impulse (j+n+2) d := by
  induction n generalizing j with
  | zero =>
    simp only [partialSum,paths,Nat.add_zero]
    ac_rfl
  | succ n ih =>
    rw [partialSum,paths,ih (j+1),partialSum.eq_2 j d (n+1),partialSum.eq_2 j (d+1) n]
    have eq : (fun i => impulse j (d+(i+1))) = (fun i => impulse j (d+1+i)) := by
      funext i; rw [show d+(i+1)=d+1+i by omega]
    rw [eq,show j+1+n+2=j+(n+1)+2 by omega]; omega

/-- The lifted diagonal equals the path sum of all contributing sources. -/
theorem decomposition (n d : Nat) : Y n d = partialSum 0 d n := by
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    match n with
    | 0 => rw [edge_val]; rfl
    | 1 => rw [one_val,edge_val,partialSum,paths,partialSum]; rfl
    | n+2 =>
      rw [recY,ih (n+1) (by omega),ih n (by omega),recSum,Nat.zero_add]

/-- The center of the oriented lift is a finite sum of source contributions. -/
theorem center (n : Nat) : run side n 0 = partialSum 0 0 n := by
  simpa [Y] using decomposition n 0
end IntegralSlices
namespace IntegralSlices

/-- Natural binomial coefficient defined by Pascal recursion. -/
def choose : Nat → Nat → Nat
 | _,0 => 1
 | 0,_+1 => 0
 | n+1,k+1 => choose n (k+1)+choose n k

/-- Binomial coefficients vanish above the row index. -/
theorem over (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose,ih _ (by omega),ih _ (by omega)]

/-- Number of paths of length n with d double steps. -/
def weight (n d : Nat) := choose (n-d) d

/-- Paths with d double steps need at least twice d units of length. -/
theorem vanish (n d : Nat) (h : n < 2*d) : weight n d = 0 :=
  over _ _ (by omega)

/-- Partition paths by the length of the last step. -/
theorem identity (n d : Nat) : weight (n+2) (d+1) =
    weight (n+1) (d+1)+weight n d := by
  by_cases a : n<d
  · rw [vanish _ _ (by omega),vanish (n+1) _ (by omega),vanish _ _ (by omega)]
  unfold weight
  rw [show n+2-(d+1)=n-d+1 by omega,show n+1-(d+1)=n-d by omega,choose]

/-- Sum a function on the initial segment of the specified length. -/
def sum (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | k+1 => sum f k + f k

/-- Binomial path sum truncated to fewer than k double steps. -/
def formula (f : Nat → Nat) (n k : Nat) := sum (fun d => f d * weight n d) k

/-- The weighted sum splits into the two possible final step lengths. -/
theorem sumRule (f : Nat → Nat) (n k : Nat) :
    formula f (n+2) (k+1) = formula f (n+1) (k+1) + formula (fun i => f (i+1)) n k := by
  unfold formula
  induction k with
  | zero => simp [sum,weight,choose]
  | succ k ih =>
    rw [sum,ih,sum.eq_2 (fun d => f d * weight (n+1) d) (k+1),
      sum.eq_2 (fun d => f (d+1)*weight n d) k,identity,Nat.mul_add]
    dsimp only; omega

/-- At length zero or one the only path uses no double steps. -/
theorem tiny (f : Nat → Nat) (n k : Nat) (h : n≤1) :
    formula f n (k+1) = f 0 := by
  unfold formula
  induction k with
  | zero => simp [sum,weight,choose]
  | succ k ih => rw [sum,ih,vanish n _ (by omega),Nat.mul_zero,Nat.add_zero]

/-- Including all feasible double-step counts gives the exact path sum. -/
theorem expansion (f : Nat → Nat) (n k : Nat) (h : n<2*k) :
    paths f n = formula f n k := by
  induction n using Nat.strongRecOn generalizing k f with
  | ind n ih =>
    cases k with
    | zero => omega
    | succ k =>
      match n with
      | 0 | 1 => rw [tiny _ _ _ (by omega)]; rfl
      | n+2 =>
        rw [paths,ih (n+1) (by omega) _ _ (show n+1<2*(k+1) by omega),
          ih n (by omega) _ _ (show n<2*k by omega),sumRule]

/-- Sum the delayed binomial expansions of successive source diagonals. -/
def allSlices (j : Nat) : Nat → Nat
 | 0 => impulse j 0
 | n+1 => formula (impulse j) (n+1) ((n+1)/2+1) + allSlices (j+1) n

/-- Replacing path sums by their finite binomial formulas preserves the reconstruction. -/
theorem expand_all (n j : Nat) : partialSum j 0 n = allSlices j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [partialSum,allSlices,ih,show (fun i => impulse j (0+i)) = impulse j by simp,
        expansion _ _ ((n+1)/2+1) (by omega)]

/-- The oriented integer center is exactly the binomial sum over sources. -/
theorem binomial_center (n : Nat) : Lift.run Lift.side n 0 = allSlices 0 n := by
  rw [center,expand_all]
end IntegralSlices

open Lift

/-- At every time t, Rule30Prize.center t is the parity of the sum over j from 0 to t and d from
0 to floor((t-j)/2) of choose(t-j-d,d) times impulse(j,d). This uses Rule30Jen.cell through the
oriented Pascal update. -/
theorem binomialParity (t : Nat) :
    bit (IntegralSlices.allSlices 0 t) = Rule30Prize.center t := by
  rw [← IntegralSlices.binomial_center,reduction _ side_ok]
  rfl

/-- A periodic spaced Boolean difference gives an explicit period of the source. -/
theorem recoverPeriod (f : Nat → Bool) (a d p : Nat)
    (h : Tail (Slices.M (Slices.dropN f a) d) p) :
    Tail f (d*p + d*p) := by
  obtain ⟨T,hT⟩ := multiple h d
  rw [Nat.mul_comm p d] at hT
  let g := fun t => f (t+d*p) ^^ f t
  have move (t : Nat) (ht : T+d+a ≤ t) : g (t+d) = g t := by
    have e := hT (t-d-a) (by omega)
    simp only [Slices.M,Slices.dropN,
      show t-d-a+d*p+d+a = t+d*p by omega,
      show t-d-a+d*p+d+d+a = t+d+d*p by omega,
      show t-d-a+d+a = t by omega,
      show t-d-a+d+d+a = t+d by omega] at e
    unfold g
    cases b : f (t+d*p) <;> cases c : f (t+d+d*p) <;>
      cases u : f t <;> cases v : f (t+d) <;> simp_all
  obtain ⟨U,hU⟩ := multiple (show Tail g d from ⟨T+d+a,move⟩) p
  refine ⟨U,fun t ht => ?_⟩
  have e := hU t ht
  unfold g at e
  rw [← Nat.add_assoc]
  cases b : f (t+d*p+d*p) <;> cases c : f (t+d*p) <;> cases v : f t <;>
    simp [b,c,v] at e ⊢

/-- At every strict increase of Q, the least eventual period of G (m+1) is a multiple of 6 times
the previous record and divides that multiple of 6 times a power of two, by Slices.transfer and
recoverPeriod. -/
theorem leastAtRecord (m : Nat) (h : Q m < Q (m+1)) :
    ∃ k p, Least (Slices.G (m+1)) p ∧ 6 * Q m ∣ p ∧ p ∣ 6 * Q m * 2^(k+1) := by
  obtain ⟨k,w⟩ := Slices.transfer m h
  have t := recoverPeriod _ _ _ _ w.2.1
  rw [← Nat.mul_two, Nat.mul_comm (2^k), Nat.mul_assoc, ← Nat.pow_succ,
    show 3*(Q m*2)=6*Q m by omega] at t
  have pos : 0 < 6*Q m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0 < 2))
  obtain ⟨p,hp⟩ := least_exists _ (Nat.mul_pos pos (Nat.pow_pos (by decide))) t
  exact ⟨k,p,hp,Slices.divisible m p h hp.2.1,least_dvd hp t⟩

/-- At every strict increase of the left-diagonal period record Q, the truncated source sum
G (m+1) has least eventual period 6 times Q m times a power of two. Its odd part is exactly
three, by leastAtRecord and Rule30Diagonals.D_periodic. -/
theorem periodShape (m : Nat) (h : Q m < Q (m+1)) :
    ∃ r, Least (Slices.G (m+1)) (6 * Q m * 2^r) := by
  obtain ⟨k,p,hp,⟨q,hq⟩,hu⟩ := leastAtRecord m h
  rw [hq] at hu hp
  have pos : 0 < 6*Q m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0 < 2))
  have hd : q ∣ 2^(k+1) := by
    obtain ⟨c,hc⟩ := hu
    rw [Nat.mul_assoc (6 * Q m) q c] at hc
    exact ⟨c,Nat.eq_of_mul_eq_mul_left pos hc⟩
  obtain ⟨r,hr⟩ := dyadic _ hd
  rw [hr] at hp
  exact ⟨r,hp⟩

/-- For arbitrary depth N and bound K, there is a record m+1 with m at least N whose source sum
agrees with Rule30Prize.center through m+1 and has all positive eventual periods greater than K
and divisible by 6 times Q m. Uses Rule30LeftUnbounded.D_period_unbounded via bound. -/
theorem recordTruncations (N K : Nat) :
    ∃ m ≥ N, Q (m+1) = Q m * 2 ∧
      (∀ t ≤ m+1, Slices.G (m+1) t = Rule30Prize.center t) ∧
      (∃ p, Least (Slices.G (m+1)) p) ∧
      ∀ p > 0, Tail (Slices.G (m+1)) p → 6 * Q m ∣ p ∧ K < p := by
  obtain ⟨m,hm,hq,hd⟩ := infinitely_many_doublings (N+2^(2*K))
  obtain ⟨_,q,hmin,_⟩ := leastAtRecord m hq
  refine ⟨m,Nat.le_trans (Nat.le_add_right _ _) hm,hd,?_,⟨q,hmin⟩,?_⟩
  · intro t ht
    exact Slices.prefix_eq _ _ ht
  · intro p hp h
    have d := Slices.divisible m p hq h
    refine ⟨d,?_⟩
    have e := Nat.le_of_dvd hp d
    apply Classical.byContradiction
    intro a
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*Q m ≤ 2*K by omega)
    have v := bound m
    omega

end Rule30Submission.RecordTruncations

/-!
# The least eventual period at every cutoff of the binomial reconstruction

The two boundary streams are recovered by iterating E + E², where E shifts time.
A large dyadic iterate separates their periodic continuation from the finite errors.
The latter contribute a power of two computed by an XOR at offsets 0, 1, 3, 7, ...
The argument uses only streams, including at cutoffs between records.

Trevor Cappallo and OpenAI Codex, from Dot's two-pole observation at records.
The reconstruction and the spaced XOR transform are Tigran Nersissian's.
-/

namespace Rule30Submission.TruncationPeriods
open Rule30Diagonals Rule30Submission.RecordTruncations
open Rule30Submission.RecordTruncations.Newton Rule30Submission.RecordTruncations.Slices

/-- The part of the truncation beginning at the cutoff. -/
def H (J : Nat) := dropN (G J) J

/-- Boundary bits at equal physical ages. -/
def A (J i : Nat) := D J (J+i)
def V : Nat → S
  | 0 => fun _ => false
  | j+1 => fun i => D j (j+1+i)

/-- Iterate the operator E + E². -/
def layer (f : S) : Nat → S
  | 0 => f
  | i+1 => M (layer f i) 1

theorem layers (f : S) (i j : Nat) : layer (layer f i) j = layer f (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [layer,ih,Nat.add_succ,layer]

theorem binary_jump (f : S) (k : Nat) : layer f (2^k) = M f (2^k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,Nat.mul_two,← layers,ih,ih,doubled,Nat.mul_two]

private theorem lift_B (a : S) (i : Nat) : layer (B a) i = B (dropN a i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [layer,ih,show 1=2^0 by rfl,jump]
    have e : dropN (dropN a i) (2^0) = dropN a (i+1) := by
      funext n; unfold dropN; rw [show n+2^0+i=n+(i+1) by omega]
    rw [e]

private theorem boundary (j i n : Nat) :
    layer (H (j+1)) i n =
    (layer (B (b (j+1))) i n ^^ layer (B (b j)) i (n+1) ^^ layer (B (b j)) i n) := by
  induction i generalizing n with
  | zero =>
    unfold H
    rw [layer,dropN,Nat.add_comm n,telescope]
    rfl
  | succ i ih =>
    simp only [layer,M,ih]
    simp [Bool.xor_comm,Bool.xor_left_comm]

/-- The terminal pair is read back from two adjacent samples of each layer. -/
theorem decode (J i : Nat) :
    layer (H J) i 0 = A J i ∧ (layer (H J) i 1 ^^ layer (H J) i 0) = V J i := by
  cases J with
  | zero =>
    have h : H 0 = B (src 0) := rfl
    simp [h,lift_B,B,dropN,A,V,src,D_zero]
  | succ j =>
    simp only [boundary,lift_B,B,dropN,sh,b,A,V,Nat.zero_add, Nat.add_comm 1 i,
      ← Nat.add_assoc]
    simp [Bool.xor_left_comm,Bool.xor_comm, Nat.add_comm, Nat.add_assoc]

private theorem ext_layers {f g : S} (h : ∀ i, layer f i 0 = layer g i 0 ∧
    (layer f i 1 ^^ layer f i 0) = (layer g i 1 ^^ layer g i 0)) : f = g := by
  suffices ∀ n i, layer f i n = layer g i n from funext (fun n => this n 0)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i
    match n with
    | 0 => exact (h i).1
    | 1 =>
      have e := (h i).2
      rw [(h i).1] at e
      simpa using e
    | n+2 =>
      have e := ih n (by omega) (i+1)
      simp only [layer,M,ih (n+1) (by omega) i] at e
      simpa using e

theorem translate_iff (J n p : Nat) :
    layer (H J) (n+p) = layer (H J) n ↔
    ∀ i, A J (n+i+p) = A J (n+i) ∧ V J (n+i+p) = V J (n+i) := by
  have e (m i : Nat) := decode J (m+i)
  constructor
  · intro h i
    specialize e (n+p) i
    rw [← layers,h,layers,show n+p+i=n+i+p by omega,(decode J (n+i)).2,
      (decode J (n+i)).1] at e
    exact ⟨e.1.symm,e.2.symm⟩
  · intro h
    apply ext_layers
    intro i
    rw [layers,layers,show n+p+i=n+i+p by omega]
    constructor
    · rw [(decode _ _).1,(decode _ _).1,(h i).1]
    · rw [(decode _ _).2,(decode _ _).2,(h i).2]

/-- Both terminal diagonals have settled by physical age J + n. -/
def Settled (J n : Nat) : Prop :=
  ∀ i, A J (n+i+Q J) = A J (n+i) ∧ V J (n+i+Q J) = V J (n+i)

theorem settles (J : Nat) : ∃ n, Settled J n := by
  obtain ⟨u,a⟩ := shared J J (by omega)
  obtain ⟨v,b'⟩ := shared J (J-1) (by omega)
  refine ⟨u+v,fun i => ?_⟩
  constructor
  · unfold A Q; rw [← Nat.add_assoc,a _ (by omega)]
  · cases J with
    | zero => rfl
    | succ j =>
      simp only [Nat.add_sub_cancel] at b'
      simp only [V,Q]
      rw [← Nat.add_assoc,b' _ (by omega)]

private theorem west (j u v : Nat) (h : ∀ i, D (j+1) (u+i) = D (j+1) (v+i))
    (g : ∀ i, D j (u+i) = D j (v+i)) :
    ∀ l ≤ j+1, ∀ i, D l (u+i) = D l (v+i) := by
  induction j with
  | zero =>
    intro l hl
    rcases (show l=0 ∨ l=1 by omega) with rfl|rfl
    · exact g
    · exact h
  | succ j ih =>
    have b' (i : Nat) : D j (u+i) = D j (v+i) := by
      have e := h (i+1)
      rw [← Nat.add_assoc,← Nat.add_assoc,D_step,D_step,g i,h i] at e
      simpa using e
    intro l hl
    by_cases e : l=j+2
    · subst l; exact h
    exact ih g b' l (by omega)

private theorem peak_bound (j p : Nat) (hp : 0 < p) (h : ∀ i ≤ j, Tail (D i) p) :
    Q j ≤ p := by
  unfold Q
  induction j with
  | zero => rw [peak]; exact (minimal 0).2.2 _ hp (h 0 (by omega))
  | succ j ih =>
    rw [peak]
    rcases Nat.le_total (peak j) (exponent (j+1)) with a|a
    · rw [Nat.max_eq_right a]; exact (minimal _).2.2 _ hp (h _ (by omega))
    · rw [Nat.max_eq_left a]; exact ih (fun i hi => h i (by omega))

theorem period_bound (J n p : Nat) (hp : 0 < p)
    (e : layer (H J) (n+p) = layer (H J) n) : Q J ≤ p := by
  have c := (translate_iff J n p).mp e
  have a (i : Nat) : D J (J+n+p+i) = D J (J+n+i) := by
    rw [show J+n+p+i=J+(n+i+p) by omega, Nat.add_assoc J n i]
    exact (c i).1
  apply peak_bound J p hp
  have all (l : Nat) (hl : l ≤ J) (i : Nat) :
      D l (J+n+p+i) = D l (J+n+i) := by
    cases J with
    | zero => have : l=0 := by omega
              subst l; exact a i
    | succ j =>
      refine west j _ _ a ?_ l hl i
      intro r
      rw [show j+1+n+p+r=j+1+(n+r+p) by omega,Nat.add_assoc (j+1) n r]
      exact (c r).2
  intro i hi
  refine ⟨J+n,fun m hm => ?_⟩
  simpa only [show J+n+p+(m-(J+n))=m+p by omega, Nat.add_sub_of_le hm] using
    all i hi (m-(J+n))

private theorem nonzero (J n : Nat) : layer (H J) n ≠ (fun _ => false) := by
  intro e
  have z (i : Nat) : A J (n+i) = false ∧ V J (n+i) = false := by
    have a := decode J (n+i)
    rw [← layers,e] at a
    have b' (m : Nat) : layer (fun _ => false) m = fun _ => false := by
      induction m with
      | zero => rfl
      | succ m ih => rw [layer,ih]; rfl
    rw [b'] at a
    exact ⟨a.1.symm,a.2.symm⟩
  cases J with
  | zero => have a := (z 0).1; simp [A,D_zero] at a
  | succ j =>
    have back (l : Nat) (s : ∀ i, D (l+1) (j+1+(n+i)) = false)
        (t : ∀ i, D l (j+1+(n+i)) = false) : False := by
      induction l with
      | zero => simpa [D_zero] using t 0
      | succ l ih =>
        apply ih t
        intro i
        have h := s (i+1)
        rw [← Nat.add_assoc n,← Nat.add_assoc,D_step,t i,s i] at h
        simpa using h
    exact back j (fun i => (z i).1) (fun i => (z i).2)

private theorem grow {f : S} {n p : Nat} (h : layer f (n+p) = layer f n)
    (m : Nat) (hm : n ≤ m) : layer f (m+p) = layer f m := by
  rw [show m+p=n+p+(m-n) by omega,← layers,h,layers,Nat.add_sub_of_le hm]

private theorem tower {f : S} {k : Nat} (h : M f (2^k) = f) (l : Nat) (le : k ≤ l) :
    M f (2^l) = f := by
  induction le with
  | refl => exact h
  | step _ ih => rw [Nat.pow_succ,← doubled,ih,ih]

theorem triple {f : S} {p : Nat} (h : M f p = f) : Per f (3*p) := by
  intro i
  have a := congrFun h i
  have b' := congrFun h (i+p)
  unfold M at a b'
  rw [show i+3*p=i+p+p+p by omega,← a,← b']
  simp [Bool.xor_comm]

private theorem triple_down {f : S} {k l : Nat} (le : k ≤ l)
    (h : M f (2^l) = f) (e : Per f (3*2^k)) : M f (2^k) = f := by
  have fix : M (M f (2^k)) (2^k) = M f (2^k) := by
    rw [doubled]
    funext i
    unfold M
    rw [show i+2^k*2+2^k*2=i+2^k+3*2^k by omega,e,show i+2^k*2=i+2^k+2^k by omega]
    exact Bool.xor_comm _ _
  have same (r : Nat) (hr : k ≤ r) : M f (2^r) = M f (2^k) := by
    induction hr with
    | refl => rfl
    | @step r hkr hh => rw [Nat.pow_succ,← doubled,hh,tower fix r hkr]
  exact (same l le).symm.trans h

private theorem tail_add {f g : S} {p : Nat} (a : Tail f p) (b' : Tail g p) :
    Tail (plus f g) p := by
  obtain ⟨s,u⟩ := a
  obtain ⟨t,v⟩ := b'
  exact ⟨s+t,fun i hi => by unfold plus; rw [u _ (by omega),v _ (by omega)]⟩

theorem tail_M {f : S} {p : Nat} (a : Tail f p) (l : Nat) : Tail (M f l) p := by
  obtain ⟨s,u⟩ := a
  refine ⟨s,fun i hi => ?_⟩
  unfold M
  rw [show i+p+l+l=i+l+l+p by omega,show i+p+l=i+l+p by omega,u _ (by omega),u _ (by omega)]

private theorem kill_odd {f : S} {k l : Nat} (h : Tail f (2^l))
    (e : Tail f (3*2^k)) : Tail f (2^k) := by
  by_cases le : l ≤ k
  · exact Rule30LeftUnbounded.EvPer.of_dvd h (Nat.pow_dvd_pow _ le)
  have reduce (n : Nat) (b' : k ≤ n) (v : Tail f (2^n)) : Tail f (2^k) := by
    induction b' with
    | refl => exact v
    | @step j hj ih =>
      apply ih
      obtain ⟨s,u⟩ := v
      have z := Rule30LeftUnbounded.EvPer.of_dvd e
        (Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 2 hj))
      obtain ⟨t,w⟩ := z
      refine ⟨s+t,fun i hi => ?_⟩
      rw [← u (i+2^j) (Nat.le_trans (Nat.le_trans (Nat.le_add_right s t) hi) (Nat.le_add_right _ _)),Nat.pow_succ,show i+2^j+2^j*2=i+3*2^j by omega,
        w _ (by omega)]
  exact reduce l (by omega) h

/-- XOR the first stream with the second at offsets 2^r - 1 for r < b. -/
def sparse (a c : S) (i : Nat) : Nat → Bool
  | 0 => a i
  | b'+1 => sparse a c i b' ^^ c (i+(2^b'-1))

private theorem predecessor (f : S) (k : Nat) :
    (layer f (2^k-1) 1 ^^ layer f (2^k-1) 0) = (f (2^k-1) ^^ f (2^(k+1)-1)) := by
  let g : S := fun i => f (i-1)
  have lift' (m i : Nat) : layer g m (i+1) = layer f m i := by
    induction m generalizing i with
    | zero => rfl
    | succ m ih =>
      simp only [layer,M]
      rw [ih (i+1),ih (i+1+1)]
  have e := congrFun (binary_jump g k) 0
  have pos := Nat.two_pow_pos k
  conv at e => lhs; rw [show 2^k=2^k-1+1 by omega,layer,M]
  rw [lift' _ 0,lift' _ 1] at e
  simp only [M,g,Nat.zero_add] at e
  rw [Bool.xor_comm,e,Nat.pow_succ,Nat.mul_two]

/-- The sparse cancellation test reads a single bit in the shifted layer. -/
theorem sparse_sample (f a c : S) (h : ∀ i, layer f i 0 = a i ∧
    (layer f i 1 ^^ layer f i 0) = c i) (i k : Nat) :
    sparse a c i k = layer f i (2^k-1) := by
  induction k with
  | zero => exact (h i).1.symm
  | succ k ih =>
    rw [sparse,ih,← (h _).2,← layers,predecessor]
    simp

private theorem at_layer {f : S} {p : Nat} (h : Tail f p) (n : Nat) :
    Tail (layer f n) p := by
  induction n with
  | zero => exact h
  | succ n ih => rw [layer]; exact tail_M ih 1

private theorem off_forward {f : S} {d : Nat} (z : layer f d = (fun _ => false))
    (n : Nat) (hn : d ≤ n) : layer f n = (fun _ => false) := by
  induction hn with
  | refl => exact z
  | step _ ih => rw [layer,ih]; rfl

private theorem zero_cycle (f : S) (l : Nat) (z : layer f (2^l) = (fun _ => false)) :
    ∀ i, 2^l ≤ i → f (i+2^l) = f i := by
  rw [binary_jump] at z
  intro i hi
  have e := congrFun z (i-2^l)
  simp only [M,Nat.sub_add_cancel hi] at e
  symm; simpa using e

private theorem nil_iff (f : S) (l : Nat) (z : layer f (2^l) = (fun _ => false))
    (k : Nat) :
    Tail f (2^k) ↔ ∀ i ≥ 2^k, layer f i (2^(l+1)-1) = false := by
  have hd := Nat.two_pow_pos l
  have off (i : Nat) : layer (layer f i) (2^l) = (fun _ => false) := by
    rw [layers]; exact off_forward z _ (by omega)
  constructor
  · intro t i hi
    obtain ⟨n,u⟩ := at_layer t (i-2^k)
    have ez (m : Nat) (hm : n ≤ m) : layer f i m = false := by
      rw [← Nat.sub_add_cancel hi,← layers,binary_jump,M]
      rw [u (m+2^k) (Nat.le_trans hm (Nat.le_add_right _ _))]; simp
    have a := Rule30LeftReset.periodic_iter (zero_cycle _ _ (off i)) n
      (2^(l+1)-1) (by rw [Nat.pow_succ];omega)
    rw [← a,ez _ (by have := Nat.mul_le_mul_left n hd; omega)]
  · intro tests
    have step (i : Nat) (hi : 2^k ≤ i) : ∀ m ≥ 2^(l+1)-1, layer f i m = false := by
      suffices ∀ b j, 2^k ≤ j → 2^l ≤ j+b → ∀ m ≥ 2^(l+1)-1, layer f j m = false from
        this (2^l) i hi (by omega)
      intro b
      induction b with
      | zero =>
        intro j _ hj m _
        rw [off_forward z j (by omega)]
      | succ b ih =>
        intro j hj hjb m hm
        induction hm with
        | refl => exact tests j hj
        | @step m h prev =>
          have c := zero_cycle _ _ (off j)
          have hm' : 2^l ≤ m := Nat.le_trans (show 2^l ≤ 2^(l+1)-1 by rw [Nat.pow_succ]; omega) h
          have ee := ih (j+1) (by omega) (by omega) (m+2^l-1) (by omega)
          rw [layer,M,Nat.sub_add_cancel (show 1 ≤ m+2^l by omega),
            show m+2^l+1=m+1+2^l by omega,c m hm',c (m+1) (by omega),prev] at ee
          simpa using ee
    refine ⟨2^(l+1)-1+2^k,fun i hi => ?_⟩
    have a := step (2^k) (by omega) (i-2^k) (by omega)
    rw [binary_jump,M] at a
    simp only [Nat.sub_add_cancel (show 2^k ≤ i by omega)] at a
    symm; simpa using a

/-- Error between the observed bit and its settled value one large dyadic jump later. -/
def error (f : S) (l i : Nat) := f i ^^ f (2^l+i)

/-- A test at boundary offset i. Only the original diagonals enter the test. -/
def test (J l i : Nat) := sparse (error (A J) l) (error (V J) l) i (l+1)

/-- Last nonzero test plus one, or zero when all tests vanish. -/
def last (e : S) : Nat → Nat
  | 0 => 0
  | n+1 => if e n then n+1 else last e n

theorem last_spec (e : S) (n b' : Nat) :
    last e n ≤ b' ↔ ∀ i ≥ b', i < n → e i = false := by
  induction n with
  | zero => simp [last]
  | succ n ih =>
    rw [last]
    cases a : e n with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,ih]
      constructor
      · intro h i hi il
        by_cases u : i=n
        · exact u.symm ▸ a
        exact h i hi (by omega)
      · exact fun h i hi il => h i hi (by omega)
    | true =>
      simp only [↓reduceIte]
      constructor
      · intro _ _ _ _; omega
      · intro h
        apply Nat.le_of_not_gt
        intro b
        have := h n (by omega) (by omega)
        simp_all

/-- The transient order using a settled dyadic offset 2^l divisible by Q J. -/
def order (J l : Nat) := last (test J l) (2^l)

private theorem split_data (J l : Nat) (le : peak J ≤ l) (z : Settled J (2^l)) :
    M (layer (H J) (2^l)) (Q J) = layer (H J) (2^l) ∧
    layer (plus (H J) (layer (H J) (2^l))) (2^l) = (fun _ => false) := by
  have core : M (layer (H J) (2^l)) (Q J) = layer (H J) (2^l) := by
    rw [Q,← binary_jump,layers]
    exact (translate_iff _ _ _).mpr z
  refine ⟨core,?_⟩
  have u := tower core l le
  rw [binary_jump]
  have dist (f g : S) (m : Nat) : M (plus f g) m = plus (M f m) (M g m) := by
    funext i; simp [M,plus,Bool.xor_comm,Bool.xor_left_comm]
  rw [dist,u,← binary_jump]
  funext i; simp [plus]

private theorem err_sample (J l i : Nat) :
    test J l i = layer (plus (H J) (layer (H J) (2^l))) i (2^(l+1)-1) := by
  apply sparse_sample
  intro n
  have dist (f g : S) (m : Nat) : layer (plus f g) m = plus (layer f m) (layer g m) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [layer,ih,layer,layer]
      funext j; simp [M,plus,Bool.xor_left_comm]
  rw [dist,layers]
  constructor
  · simp only [plus,(decode _ _).1,error]
  · unfold plus error
    rw [← (decode _ _).2,← (decode _ _).2]
    simp [Bool.xor_comm,Bool.xor_left_comm]

theorem transient_period (J l k : Nat) (le : peak J ≤ l) (z : Settled J (2^l)) :
    Tail (plus (H J) (layer (H J) (2^l))) (2^k) ↔ order J l ≤ 2^k := by
  have a := (split_data J l le z).2
  rw [nil_iff _ l a,order,last_spec]
  constructor
  · intro t i hi _
    rw [err_sample,t i hi]
  · intro t i hi
    by_cases h : i < 2^l
    · rw [← err_sample,t i hi h]
    rw [off_forward a _ (by omega)]

private theorem tail_drop (f : S) (J p : Nat) : Tail f p ↔ Tail (dropN f J) p := by
  constructor
  · rintro ⟨n,u⟩
    refine ⟨n,fun i hi => ?_⟩
    rw [dropN,dropN,show i+p+J=i+J+p by omega,u _ (by omega)]
  · rintro ⟨n,u⟩
    refine ⟨n+J,fun i hi => ?_⟩
    have e := u (i-J) (by omega)
    rwa [dropN,dropN,show i-J+p+J=i+p by omega, Nat.sub_add_cancel (by omega)] at e

private theorem core_bound {J l k : Nat} (c : M (layer (H J) (2^l)) (Q J) =
    layer (H J) (2^l)) (h : Tail (H J) (3*2^k)) : peak J ≤ k := by
  have p := Nat.two_pow_pos (peak J)
  have t := pure_tail (by unfold Q;omega : 0 < 3*Q J) (triple c) (at_layer h (2^l))
  by_cases le : peak J ≤ k
  · exact le
  have u := triple_down (k:=k) (l:=peak J) (by omega) c t
  rw [← binary_jump,layers] at u
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (period_bound J _ _ (Nat.two_pow_pos _) u)

/-- Exact criterion for every dyadic candidate multiplier, at every cutoff. -/
theorem triple_iff (J l k : Nat) (le : peak J ≤ l) (z : Settled J (2^l)) :
    Tail (G J) (3*2^k) ↔ Q J ≤ 2^k ∧ order J l ≤ 2^k := by
  obtain ⟨c,a⟩ := split_data J l le z
  have pwr := Nat.pow_le_pow_iff_right (a:=2) (n:=peak J) (m:=k) (by decide)
  rw [tail_drop _ J]
  change Tail (H J) _ ↔ _
  constructor
  · intro h
    refine ⟨pwr.mpr (core_bound c h),(transient_period _ _ _ le z).mp ?_⟩
    exact kill_odd (l:=l) ⟨2^l,zero_cycle _ _ a⟩ (tail_add h (at_layer h (2^l)))
  · rintro ⟨hp,hs⟩
    have u := (transient_period _ _ _ le z).mpr hs
    have v := triple (tower c k (pwr.mp hp))
    have w := multiple u 3
    rw [Nat.mul_comm] at w
    have b' := tail_add w (show Tail _ (3*2^k) from ⟨0,fun i _ => v i⟩)
    have cancel (f g : S) : plus (plus f g) g = f := by funext i; simp [plus]
    rwa [cancel] at b'

/-- The odd part cannot disappear, even away from period records. -/
theorem not_dyadic (J k : Nat) : ¬ Tail (G J) (2^k) := by
  intro h
  obtain ⟨n,u⟩ := (tail_drop _ J _).mp h
  have a : ∀ i ≥ n, H J (i+2^k) = H J i := u
  let l := n+k
  have le : n ≤ 2^l := Nat.le_trans (Nat.le_add_right n k) (Nat.le_of_lt Nat.lt_two_pow_self)
  have e := Rule30LeftReset.periodic_iter a (2^n)
  apply nonzero J (2^l)
  rw [binary_jump]
  funext i
  have b' := e (i+2^l) (by omega)
  rw [← Nat.pow_add] at b'
  change (H J (i+2^l) ^^ H J (i+2^l+2^l)) = false
  change H J (i+2^l+2^l) = _ at b'
  rw [b']; simp

/-- If both boundary streams settle within m offsets, the order is at most m. -/
theorem order_bound (J l m : Nat) (le : peak J ≤ l) (z : Settled J m) :
    order J l ≤ m := by
  have eq := (translate_iff J m (Q J)).mpr z
  have b' : M (layer (H J) m) (Q J) = layer (H J) m := by
    rw [Q,← binary_jump,layers]; exact eq
  have h := tower b' l le
  rw [← binary_jump,layers] at h
  rw [order,last_spec]
  intro i hi _
  have zero (j : Nat) (hj : m ≤ j) : error (A J) l j = false ∧ error (V J) l j = false := by
    have a := (translate_iff J j (2^l)).mp (grow h j hj) 0
    simp only [Nat.add_zero] at a
    unfold error
    rw [Nat.add_comm (2^l),a.1,a.2]
    simp
  suffices ∀ b', sparse (error (A J) l) (error (V J) l) i b' = false from this _
  intro b'
  induction b' with
  | zero => exact (zero i hi).1
  | succ b' ih => rw [sparse,ih,(zero _ (by omega)).2]; rfl

private theorem sharp (J k : Nat) (t : Tail (G J) (3*2^k))
    (m : ∀ i, i < k → ¬ Tail (G J) (3*2^i)) : Least (G J) (3*2^k) := by
  have pos := Nat.two_pow_pos k
  obtain ⟨p,hp⟩ := least_exists _ (by omega) t
  obtain ⟨d,e⟩ := least_dvd hp t
  have nz := hp.1
  have z : 0 < d := Nat.pos_of_ne_zero (by intro u; rw [u,Nat.mul_zero] at e; omega)
  by_cases even : d%2=0
  · have b' : d=d/2*2 := by omega
    rw [b',← Nat.mul_assoc p] at e
    cases k with
    | zero => simp at e; omega
    | succ k =>
      rw [Nat.pow_succ] at e
      have q : 3*2^k=p*(d/2) := by omega
      exact False.elim (m k (by omega) (q.symm ▸ multiple hp.2.1 (d/2)))
  have u := divides_aux d k ⟨p,e.trans (Nat.mul_comm _ _)⟩ (by omega)
  obtain ⟨r,hr⟩ := u
  have v := Nat.le_of_dvd (by decide : 0<3) (show d ∣ 3 from ⟨r,hr⟩)
  rcases (show d=1 ∨ d=3 by omega) with h|h
  · rw [h,Nat.mul_one] at e
    rwa [e]
  rw [h] at e
  have g : 2^k=p := by omega
  exact False.elim (not_dyadic J k (g.symm ▸ hp.2.1))

/-- A certificate for the smallest power of two at least the larger of Q and the order. -/
def Ceiling (x k : Nat) : Prop := x ≤ 2^k ∧ ∀ i < k, 2^i < x

theorem ceiling_exists (x : Nat) : ∃ k, Ceiling x k := by
  suffices ∀ n, x ≤ 2^n → ∃ k, Ceiling x k from this x (Nat.le_of_lt Nat.lt_two_pow_self)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : ∃ i < n, x ≤ 2^i
    · obtain ⟨i,u,v⟩ := h; exact ih i u v
    exact ⟨n,hn,fun i hi => Nat.lt_of_not_ge (fun e => h ⟨i,hi,e⟩)⟩

/-- Full least-period formula. A settled dyadic offset and the finite XOR test suffice. -/
theorem exact_period (J l k : Nat) (le : peak J ≤ l) (z : Settled J (2^l))
    (h : Ceiling (max (Q J) (order J l)) k) : Least (G J) (3*2^k) := by
  refine sharp J k ((triple_iff J l k le z).mpr (by have := h.1; omega)) ?_
  intro i hi t
  obtain ⟨a,b'⟩ := (triple_iff J l i le z).mp t
  have := h.2 i hi
  omega

/-- No record assumption or a priori settling bound is needed. -/
theorem every_cutoff (J : Nat) : ∃ l k, peak J ≤ l ∧ Settled J (2^l) ∧
    Ceiling (max (Q J) (order J l)) k ∧ Least (G J) (3*2^k) := by
  obtain ⟨n,u⟩ := settles J
  let l := n+peak J
  have hn : n ≤ 2^l := Nat.le_trans (Nat.le_add_right n _) (Nat.le_of_lt Nat.lt_two_pow_self)
  have le : peak J ≤ l := by unfold l; omega
  have z := (translate_iff J (2^l) (Q J)).mp (grow ((translate_iff _ _ _).mpr u) _ hn)
  obtain ⟨k,h⟩ := ceiling_exists (max (Q J) (order J l))
  exact ⟨l,k,le,z,h,exact_period _ _ _ le z h⟩

/-- Settling by age J + Q J makes the least eventual period exactly 3 Q J. -/
theorem early_settling (J : Nat) (z : Settled J (Q J)) : Least (G J) (3*Q J) := by
  have a := order_bound J (peak J) _ (Nat.le_refl _) z
  apply exact_period J (peak J) (peak J) (Nat.le_refl _) z
  rw [Nat.max_eq_left a]
  refine ⟨Nat.le_refl _,fun i hi => Nat.lt_of_not_ge (fun e => ?_)⟩
  exact Nat.not_le_of_gt hi ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e)

end Rule30Submission.TruncationPeriods

/-!
A one-discrepancy readout for the unsettled suffix of an actual Rule 30
truncation. Trevor Cappallo's sparse period test in `Rule30Submission.TruncationPeriods`
uses the binomial reconstruction of Tigran Nersissian in
`Rule30Submission.RecordTruncations`. Here `Rule30Diagonals.D_step` links the actual
streams: once the two older diagonals agree across the chosen jump, a black
bit on the nearer older diagonal resets the last discrepancy. Reading the
reset mask and establishing the hypothesis are separate costs.
-/

namespace Rule30Submission
open Rule30Diagonals (D D_step)
open Rule30Submission.TruncationPeriods (A V error test sparse order last_spec)

def U (j i : Nat) : Bool := D j (j+2+i)

def OlderAgree (j l m : Nat) : Prop :=
  ∀ i ≥ m, error (V (j+2)) l i = false ∧ error (U j) l i = false

open Rule30Submission.RecordTruncations (shared peak)

/-- For each cutoff the older-pair hypothesis holds from a common offset for
all sufficiently large dyadic jumps. This is a promise on actual diagonals. -/
theorem older_agree_eventually (j : Nat) :
    ∃ m, ∀ l, peak (j+2) ≤ l → OlderAgree j l m := by
  obtain ⟨mv,hv⟩ := shared (j+2) (j+1) (by omega)
  obtain ⟨mu,hu⟩ := shared (j+2) j (by omega)
  refine ⟨mv+mu, fun l le i hi => ?_⟩
  have pow : 2^l = 2^(peak (j+2))*2^(l-peak (j+2)) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le le]
  have vv : D (j+1) (2^l+(j+2+i)) = D (j+1) (j+2+i) := by
    have loop (n : Nat) : D (j+1) ((j+2+i)+n*2^peak (j+2)) = D (j+1) (j+2+i) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show (j+2+i)+(n+1)*2^peak (j+2) =
          ((j+2+i)+n*2^peak (j+2))+2^peak (j+2) by rw [Nat.add_mul,Nat.one_mul]; omega]
        exact (hv _ (by omega)).trans ih
    simpa only [pow,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      loop (2^(l-peak (j+2)))
  have uu : D j (2^l+(j+2+i)) = D j (j+2+i) := by
    have loop (n : Nat) : D j ((j+2+i)+n*2^peak (j+2)) = D j (j+2+i) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show (j+2+i)+(n+1)*2^peak (j+2) =
          ((j+2+i)+n*2^peak (j+2))+2^peak (j+2) by rw [Nat.add_mul,Nat.one_mul]; omega]
        exact (hu _ (by omega)).trans ih
    simpa only [pow,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      loop (2^(l-peak (j+2)))
  change (D (j+1) (j+2+i) ^^ D (j+1) (j+2+(2^l+i))) = false ∧
    (D j (j+2+i) ^^ D j (j+2+(2^l+i))) = false
  rw [show j+2+(2^l+i)=2^l+(j+2+i) by omega, vv,uu]
  simp

theorem terminal_step (j i : Nat) :
    A (j+2) (i+1) = (U j i ^^ (V (j+2) i || A (j+2) i)) := by
  change D (j+2) (j+2+(i+1)) =
    (D j (j+2+i) ^^ (D (j+1) (j+2+i) || D (j+2) (j+2+i)))
  exact D_step j (j+2+i)

private theorem eq_of_xor_false (a b : Bool) (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

/-- The newer error is held on white and erased on black. This is an exact
identity on the Kit's two original diagonal reads at the two physical ages. -/
theorem error_reset (j l i : Nat)
    (hv : error (V (j+2)) l i = false)
    (hu : error (U j) l i = false) :
    error (A (j+2)) l (i+1) =
      (!V (j+2) i && error (A (j+2)) l i) := by
  have v := eq_of_xor_false _ _ hv
  have u := eq_of_xor_false _ _ hu
  change V (j+2) i = V (j+2) (2^l+i) at v
  change U j i = U j (2^l+i) at u
  unfold error
  rw [show 2^l+(i+1)=(2^l+i)+1 from rfl, terminal_step,terminal_step,← v,← u]
  cases U j i <;> cases V (j+2) i <;>
    cases A (j+2) i <;> cases A (j+2) (2^l+i) <;> rfl

theorem test_reads_A {j l m i : Nat} (old : OlderAgree j l m) (hi : m ≤ i) :
    test (j+2) l i = error (A (j+2)) l i := by
  unfold test
  suffices ∀ b, sparse (error (A (j+2)) l) (error (V (j+2)) l) i b =
       error (A (j+2)) l i from this _
  intro b
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [sparse,ih,(old _ (by omega)).1, Bool.xor_false]

theorem zero_stays_zero {j l m : Nat} (old : OlderAgree j l m)
    (zero : error (A (j+2)) l m = false) :
    ∀ d, error (A (j+2)) l (m+d) = false := by
  intro d
  induction d with
  | zero => exact zero
  | succ d ih =>
    obtain ⟨hv,hu⟩ := old (m+d) (by omega)
    rw [show m+(d+1)=(m+d)+1 from rfl,error_reset _ _ _ hv hu,ih]
    simp

/-- Once the older pair agrees, a single newer-diagonal discrepancy suffices
to decide whether the sparse order exceeds m. This does not assume that
checking the older diagonals or forming a discrepancy is free. -/
theorem order_le_one_read {j l m : Nat} (old : OlderAgree j l m) (hm : m < 2^l) :
    order (j+2) l ≤ m ↔ error (A (j+2)) l m = false := by
  rw [order,last_spec]
  constructor
  · intro h
    rw [← test_reads_A old (Nat.le_refl _)]
    exact h m (Nat.le_refl _) hm
  · intro z i hi _
    rw [test_reads_A old hi, show i=m+(i-m) by omega]
    exact zero_stays_zero old z (i-m)

/-- If a discrepancy is present and the first black reset occurs before the
end of the lookup window, that reset index determines the exact sparse order. -/
theorem order_first_reset {j l m d : Nat} (old : OlderAgree j l m)
    (hm : m+d < 2^l) (one : error (A (j+2)) l m = true)
    (white : ∀ i < d, V (j+2) (m+i) = false)
    (black : V (j+2) (m+d) = true) :
    order (j+2) l = m+d+1 := by
  have pulse : ∀ i ≤ d, error (A (j+2)) l (m+i) = true := by
    intro i
    induction i with
    | zero => intro _; exact one
    | succ i ih =>
      intro hi
      obtain ⟨hv,hu⟩ := old (m+i) (by omega)
      rw [show m+(i+1)=(m+i)+1 from rfl,error_reset _ _ _ hv hu,
        ih (by omega),white i (by omega)]
      rfl
  have upper : order (j+2) l ≤ m+d+1 := by
    obtain ⟨hv,hu⟩ := old (m+d) (by omega)
    have z : error (A (j+2)) l (m+d+1) = false := by
      rw [error_reset _ _ _ hv hu,black]; rfl
    have old' : OlderAgree j l (m+d+1) := fun i hi => old i (by omega)
    rw [order,last_spec]
    intro i hi _
    rw [test_reads_A old (by omega), show i=m+d+1+(i-(m+d+1)) by omega]
    exact zero_stays_zero old' z _
  have lower : ¬ order (j+2) l ≤ m+d := by
    intro low
    have z := (order_le_one_read (j := j) (l := l) (m := m+d)
      (fun i hi => old i (by omega)) hm).mp low
    rw [pulse d (Nat.le_refl _)] at z
    contradiction
  omega

end Rule30Submission
