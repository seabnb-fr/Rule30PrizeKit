import Std
import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30Jen
import Ruliology.CellularAutomata.Rule30GateClocks
import Ruliology.CellularAutomata.Rule30UniformEntry
import Ruliology.CellularAutomata.Rule30CoincidentForks
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30PeriodTwoMass
import Ruliology.CellularAutomata.Rule30PeriodTwoWidth13

/-! Rule 30 Prize submission: western budgets, sparse escape and dyadic windows (kit pull request #725).

Bundles six modules of kit pull request #725, renamed under `Rule30Submission`:
`Rule30WesternForkBudget`, `Rule30WesternGrowthBudget`, `Rule30WesternGateBudget`,
`Rule30WesternLegalBudget`, `Rule30SparseEscape` and `Rule30DyadicSeparation`.
They build on Gareth Herbert's catalog module `Rule30WesternReferences` (kit pull
request #719), which is carried here unchanged as `Rule30Submission.WesternReferences`
so that the file also builds at a kit commit that predates it. The period-2 strip
certificates of pull request #725 are not bundled. -/

open Ruliology.CellularAutomata

/-!
# Lowry's marks for arbitrary western words

Read the single seed's west outwards from site −1: depth `j` is site `−(j+1)`. A row departs from a fixed
infinite western word `R` at depth `d` when its first `d` western cells agree with `R` and the next one differs.
With a common centre input, the difference reaches site −1 at tick `d` and can affect
the centre at tick `d+1`. `Rule30MarkedGaps`
(`problem1_of_marks`) is the case of the all-white word with a black centre at arrival.

* `SeedFamilies.problem1_of_black`, `SeedFamilies.problem1_of_visible`, `SeedFamilies.problem1_of_batches`: for any
  fixed reference, departures at unbounded depths arriving at a black centre, or at a white centre that passes the
  local test, give Problem 1. Arbitrarily large finite batches of ages, split pairwise at visible first differences,
  also suffice without a common reference.
* `Visibility.visible_iff`, `Visibility.forever`: the local test on the earlier readings is exact. When it fails, an unrestricted row first differs in the west at that depth and has the same entire centre future. Its west is recovered column by
  column as in `Rule30Realization.column_realizable_unique`, here with a prescribed first difference.
  `Visibility.stripe_visible`: departures from `1010…` at depth `d ≥ 9` arrive white and are visible.
* `Recurrent.small_iff_tail_period`: for a radius-one rule that may vary by site, with a free boundary, a finite list
  covers all late prefixes exactly when one period holds at every sufficiently deep site. This is the window
  argument in Kopra's Theorem 4.7 (published version, see `Rule30Equivalents.LimitPoints`), with a common period and the
  converse. With Jen's theorem it replaces the late forks of `Rule30LateForks` as the input below.
* `Recurrent.recurrent_residue`, `SeedLimits.recurring_siblings`: in every residue class of ages, one reference has
  departures at unbounded depths, each recurring after every age cutoff with one arrival colour, and the departing
  limit words can be followed to every width.
* `SeedFamilies.hidden_in_every_phase`, `SeedLimits.one_arrival_phase`: under
  an eventual period, each launch phase has a branch of hidden splits at white arrivals with opposite
  eastern neighbours. One arrival phase hides splits at every depth. The pairs may vary with depth.
* `Stripe.read_next`, `Stripe.prescribe`, `Stripe.read_visible`, `Stripe.three_bits`, `Stripe.code_repeats`: after
  `K ≥ 7m+2` alternating western cells, black first, the next `1 ≤ h < 4m` western cells and the centre readings at
  ticks `K+1` to `K+h` determine each other, whatever the centre and the east. The shield is that of
  `Rule30BlackRuns` and `Rule30StripeWall`, and the stripe's first defect moves as in `Rule30ZeroBoundaryStripe`.
* `CodeClock.least_period`, `CodeClock.half_rate`, `CodeClock.lower`: the code repeats in `K` exactly at the common
  periods of the odd right-edge words of width `h+2`, with the bounds of `Rule30GateClocks` and
  `Rule30RecordCharge`. The doubling is the departure clock of `Rule30ThirdDeparture` and `Rule30DepartureClock`,
  read at the centre.
* `SeedBudget.no_alternation`: four western prefixes departing at `d`, `d+2` and `d+4` and matching through `d+5`,
  for some `d ≥ 14`, at arbitrarily late ages, exclude an eventually alternating centre, by `Rule30UniformEntry`.

Compare `Rule30CoincidentForks`, `Rule30MaskedForkRate` and `Rule30DrivenRightCode`. Spacetime arrays obey Rule 30
in the sense of `Rule30CoincidentForks.IsR30`, and rows evolve by `Rule30Realization.evol`. None of these statements
settles a prize problem.
-/

namespace Rule30Submission.WesternReferences

open Ruliology.CellularAutomata.Rule30CoincidentForks (IsR30)

section

/-!
# The western row at the first change of the centre

Positions increase eastward, the centre has coordinate zero, and time starts on
the given row. The theorem concerns any first change time r. It requires only
the nearest black east if visible through distance r, and only on a white start.
The right-edge clock is stated at all bit positions, without a period bound.
-/

abbrev Film := Nat → Int → Bool
abbrev Row := Nat → Bool

/-- The kit's `Rule30CoincidentForks.IsR30`, with Rule 30 written out. -/
theorem isR30_iff {x : Film} :
    IsR30 x ↔ ∀ t i, x (t+1) i = (x t (i-1) ^^ (x t i || x t (i+1))) := Iff.rfl

def Run (x : Film) (c : Bool) (r : Nat) : Prop :=
  (∀ t < r, x t 0 = c) ∧ x r 0 = !c

/-- D may be any number above r if no eastern black is in range. -/
def East (x : Film) (c : Bool) (r D : Nat) : Prop :=
  c = false → ∀ j : Nat, 0 < j → j ≤ r → j ≤ D → x 0 (j : Int) = decide (j = D)

variable {x : Film} {c : Bool} {r D : Nat}

theorem east_one (hx : IsR30 x) (hc : ∀ t < r, x t 0 = false) (he : East x false r D)
    (hd : 0 < D) : ∀ t < r, x t 1 = decide (D ≤ t+1) := by
  have advance : ∀ t i : Nat, 0 < i → t+i ≤ r → t+i ≤ D →
      x t (i : Int) = decide (t+i = D) := by
    intro t
    induction t with
    | zero =>
      intro i hi hr hD
      simp only [Nat.zero_add] at *
      exact he rfl i hi hr hD
    | succ t ih =>
      intro i hi hr hD
      have west : x t ((i : Int)-1) = false := by
        by_cases a : i = 1
        · subst i
          exact hc t (by omega)
        rw [show (i : Int)-1 = ((i-1 : Nat) : Int) by omega,
            ih (i-1) (by omega) (by omega) (by omega), decide_eq_false (by omega)]
      rw [isR30_iff.1 hx, west, ih i hi (by omega) (by omega), decide_eq_false (by omega),
          show (i : Int)+1 = ((i+1 : Nat) : Int) by omega,
          ih (i+1) (by omega) (by omega) (by omega),
          show t+(i+1) = t+1+i by omega]
      simp
  intro t
  induction t with
  | zero =>
    intro hr
    have a := advance 0 1 (by omega) (by omega) (by omega)
    simpa [show (D ≤ 1) = (1 = D) by apply propext; omega] using a
  | succ t ih =>
    intro hr
    by_cases h : t+1+1 ≤ D
    · have a := advance (t+1) 1 (by omega) (by omega) h
      simpa [show (D ≤ t+1+1) = (t+1+1 = D) by apply propext; omega] using a
    rw [isR30_iff.1 hx, show (1:Int)-1 = 0 by rfl, hc t (by omega), ih (by omega),
        decide_eq_true (by omega), decide_eq_true (by omega)]
    simp

/-- The constant-centre templates in physical coordinates. -/
def template (c : Bool) (D t k : Nat) : Bool :=
  if c then decide (k % 2 = 0)
  else decide (0 < k ∧ D ≤ t+k ∧ (k % 2 = 1 ∨ t+k = D))

private theorem template_step (c : Bool) (D t j : Nat) :
    template c D t (j+2) =
      (template c D (t+1) (j+1) ^^ (template c D t (j+1) || template c D t j)) := by
  cases c <;> simp only [template] <;> grind

/-- At the first difference from the template the digit is complemented.
The same description applies at every earlier point of its right-going ray. -/
theorem west_triangle (hx : IsR30 x) (hc : Run x c r) (he : East x c r D) (hd : 0 < D) :
    ∀ k t : Nat, t+k ≤ r →
      x t (-(k : Int)) = (template c D t k ^^ decide (t+k = r)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k hist =>
   match k with
   | 0 =>
    intro t ht
    by_cases h : t = r
    · subst t
      cases c <;> simp [hc.2, template]
    · rw [show -((0:Nat) : Int) = 0 by rfl, hc.1 t (by omega)]
      cases c <;> simp [template,h]
   | 1 =>
    intro t ht
    have left := hx t 0
    have centre : x (t+1) 0 = (c ^^ decide (t+1 = r)) := by
      by_cases h : t+1 = r
      · rw [h,hc.2]
        simp
      · rw [hc.1 (t+1) (by omega),decide_eq_false h]
        simp
    rw [centre, hc.1 t (by omega)] at left
    change _ = (x t (-1) ^^ (c || x t 1)) at left
    cases c
    · rw [east_one hx hc.1 he hd t (by omega)] at left
      simp only [template]
      grind
    · simp only [template]
      grind
   | k+2 =>
    have ih := hist k (by omega)
    have ih' := hist (k+1) (by omega)
    intro t ht
    have left := hx t (-((k+1 : Nat) : Int))
    rw [show -((k+1 : Nat) : Int) - 1 = -((k+2 : Nat) : Int) by omega,
        show -((k+1 : Nat) : Int) + 1 = -(k : Int) by omega,
        ih' (t+1) (by omega), ih' t (by omega), ih t (by omega),
        decide_eq_false (show t+(k+1) ≠ r by omega),
        decide_eq_false (show t+k ≠ r by omega),
        show t+1+(k+1) = t+(k+2) by omega] at left
    rw [template_step]
    have flip : ∀ a b d e : Bool, (a ^^ e) = (b ^^ d) → b = ((a ^^ d) ^^ e) := by decide
    simp only [Bool.xor_false] at left
    exact flip _ _ _ _ left

/-- Four cap lengths. The three-bit cap has separate black and white phases. -/
inductive Mode where
  | bare | far | near | pair (black : Bool)
  deriving DecidableEq

def mode (c : Bool) (D r : Nat) : Mode :=
  if c then .pair true else
  if r < D then .far else
  if r = D then .bare else
  if r = D+1 then .near else .pair false

def width : Mode → Nat
  | .bare => 0
  | .far => 1
  | .near => 2
  | .pair _ => 3

def cons (b : Bool) (y : Row) : Row
  | 0 => b
  | j+1 => y j

def parity (b : Bool) (k : Nat) : Bool := decide (k%2 = 0) ^^ b

def prepare (m : Mode) (k : Nat) (y : Row) : Row :=
  match m with
  | .bare => y
  | .far => cons true y
  | .near => cons true (cons (parity false k) y)
  | .pair b => cons true (cons (parity b k) (cons (parity b k) y))

def prev := cons false

def step (y : Row) (j : Nat) : Bool := y j ^^ (prev y j || prev (prev y) j)

def clock (y : Row) : Nat → Row
  | 0 => y
  | t+1 => step (clock y t)

def Shape (m : Mode) (k : Nat) (y : Row) : Prop :=
  match m with
  | .bare => True
  | .far => y 0 = true
  | .near => y 0 = true ∧ y 1 = parity false k
  | .pair b => y 0 = true ∧ y 1 = parity b k ∧ y 2 = parity b k

private theorem shape_step {m : Mode} {k : Nat} {y : Row} (h : Shape m (k+1) y) :
    Shape m k (step y) := by
  have flip : ∀ b : Bool, parity b (k+1) = !(parity b k) := by
    intro b
    unfold parity
    cases b <;> grind
  cases m <;> simp [Shape,step,prev,cons,flip] at * <;> grind

private theorem clock_shape (m : Mode) (y : Row) (t : Nat) (ht : t ≤ r) :
    Shape m (r-t) (clock (prepare m r y) t) := by
  induction t with
  | zero => cases m <;> simp [Shape,clock,prepare,cons]
  | succ t ih =>
    rw [clock]
    apply shape_step
    rw [show r-(t+1)+1 = r-t by omega]
    exact ih (by omega)

/-- The virtual neighbours agree with the real ones, except that in the
two-bit case the farther neighbour is complemented on the last tick. -/
theorem driving_pair (hx : IsR30 x) (hc : Run x c r) (he : East x c r D) (hd : 0 < D)
    {t : Nat} (ht : t < r) {y : Row} (hy : Shape (mode c D r) (r-t) y) :
    let n := width (mode c D r)
    x t (-((r-t : Nat) : Int)) = prev y n ∧
    x t (-((r-t-1 : Nat) : Int)) =
      (prev (prev y) n ^^ decide (mode c D r = .near ∧ t+1 = r)) := by
  dsimp only
  rw [west_triangle hx hc he hd (r-t) t (by omega),
      west_triangle hx hc he hd (r-t-1) t (by omega),
      decide_eq_true (show t+(r-t) = r by omega),
      decide_eq_false (show t+(r-t-1) ≠ r by omega)]
  cases c
  · rcases Nat.lt_trichotomy r D with h|h|h
    · simp [mode,h,Shape,width,prev,cons,template,show ¬D ≤ t+(r-t) by omega,
            show ¬D ≤ t+(r-t-1) by omega] at hy ⊢
      grind
    · simp [mode,h,Shape,width,prev,cons,template,show 0 < D-t by omega,
            show t+(D-t) = D by omega, show ¬D ≤ t+(D-t-1) by omega] at hy ⊢
    · by_cases ha : r = D+1
      · have hm : mode false D r = .near := by simp [mode]; grind
        rw [hm] at hy ⊢
        simp only [Shape,width,prev,cons,template,parity] at hy ⊢
        by_cases e : (r-t)%2 = 0 <;> grind
      · have hm : mode false D r = .pair false := by simp [mode]; grind
        rw [hm] at hy ⊢
        simp only [Shape,width,prev,cons,template,parity] at hy ⊢
        by_cases e : (r-t)%2 = 0 <;> grind
  · simp only [mode,Shape,width,prev,cons,template,parity,ite_true] at hy ⊢
    by_cases e : (r-t)%2 = 0 <;> grind

/-- Cells strictly west of the first mismatch, nearest first. -/
def tail (x : Film) (r : Nat) (j : Nat) := x 0 (-(r : Int)-1-(j : Int))

private theorem moving (hx : IsR30 x) (hc : Run x c r) (he : East x c r D) (hd : 0 < D)
    (t : Nat) (ht : t ≤ r) (j : Nat) :
    let m := mode c D r
    let a := clock (prepare m r (tail x r)) t
    x t ((t : Int)-r-1-j) = (a (width m + j) ^^ decide (m = .near ∧ t = r ∧ j = 0)) := by
  dsimp only
  induction t generalizing j with
  | zero =>
    rw [decide_eq_false (by intro e; simp [mode, show r = 0 by omega] at e; grind)]
    cases mode c D r <;> simp [clock,prepare,width,tail,cons,Nat.add_comm]
  | succ t ih =>
    let m := mode c D r
    let y := clock (prepare m r (tail x r)) t
    have h := driving_pair hx hc he hd (show t < r by omega) (clock_shape m (tail x r) t (by omega))
    have now (i : Nat) : x t ((t : Int)-r-1-i) = y (width m+i) := by
      simpa only [decide_eq_false (show ¬(mode c D r = .near ∧ t = r ∧ i = 0) by omega),
        Bool.xor_false] using ih (by omega) i
    change x (t+1) _ = (step y (width m + j) ^^ decide (m = .near ∧ t+1 = r ∧ j = 0))
    rw [isR30_iff.1 hx]
    match j with
    | 0 =>
      rw [show (((t+1 : Nat) : Int)-r-1-(↑(0 : Nat):Int))-1 = (t:Int)-r-1-(↑(0 : Nat):Int) by omega,
          now, show ((t+1 : Nat) : Int)-r-1-(↑(0 : Nat):Int) = -((r-t : Nat) : Int) by omega,
          show -((r-t : Nat) : Int)+1 = -((r-t-1 : Nat) : Int) by omega,h.1,h.2]
      change (y (width m+0) ^^ (prev y (width m) ||
        (prev (prev y) (width m) ^^ decide (m = .near ∧ t+1 = r)))) = _
      by_cases a : m = .near ∧ t+1 = r
      · have hm := a.1
        have hs : Shape m (r-t) y := clock_shape m (tail x r) t (by omega)
        rw [hm] at hs ⊢
        simp [Shape,parity,show r-t=1 by omega] at hs
        simp [step,width,prev,cons,hs.1,hs.2,a.2]
      · simp only [Nat.add_zero,step,and_true,decide_eq_false a,Bool.xor_false]
    | 1 =>
      rw [show (((t+1 : Nat) : Int)-r-1-(↑(1 : Nat):Int))-1 = (t:Int)-r-1-(↑(1 : Nat):Int) by omega,
          now, show ((t+1 : Nat) : Int)-r-1-(↑(1 : Nat):Int) = (t:Int)-r-1-(↑(0 : Nat):Int) by omega,now,
          show ((t:Int)-r-1-(↑(0 : Nat):Int))+1 = -((r-t : Nat) : Int) by omega,h.1]
      simp [step,prev,cons,m,y]
    | k+2 =>
      rw [show (((t+1 : Nat) : Int)-r-1-(↑(k+2):Int))-1 = (t:Int)-r-1-(↑(k+2):Int) by omega,
          now,show ((t+1 : Nat) : Int)-r-1-(↑(k+2):Int) = (t:Int)-r-1-(↑(k+1):Int) by omega,now,
          show ((t:Int)-r-1-(↑(k+1):Int))+1 = (t:Int)-r-1-(k:Int) by omega,now]
      simp [step,prev,cons,← Nat.add_assoc]

/-- The entire west at the first switch is an ordinary right-edge clock
with at most three appended digits and one explicit possible bit correction. -/
theorem break_west (hx : IsR30 x) (hc : Run x c r) (he : East x c r D) (hd : 0 < D)
    (j : Nat) :
    let m := mode c D r
    let a := clock (prepare m r (tail x r)) r
    x r (-(j : Int)-1) = (a (width m + j) ^^ decide (m = .near ∧ j = 0)) := by
  have h := moving hx hc he hd r (by omega) j
  simpa [show (-1 : Int)-(j : Int) = -(j : Int)-1 by omega] using h

end

section

/-!
# How far does one observation of the east determine a centre trace?

Only a finite western interval is assumed equal. If one trace exhibits the
specified runs, every compatible completion has the same run lengths.
-/

def shift (x : Film) (a : Nat) : Film := fun t => x (a+t)

theorem shift_rule {x : Film} (hx : IsR30 x) (a : Nat) : IsR30 (shift x a) := by
  intro t i
  exact hx (a+t) i

def SameWest (x y : Film) (n : Nat) : Prop :=
  ∀ i : Int, -(n:Int) ≤ i → i ≤ 0 → x 0 i = y 0 i

variable {x y : Film} {c : Bool} {r s k D : Nat}

/-- Through a run the eastern contribution is determined by just D.
On a black run even this datum is unnecessary. -/
theorem through_run (hx : IsR30 x) (hy : IsR30 y) (xr : Run x c r)
    (ex : East x c r D) (ey : East y c r D) (hd : 0 < D)
    (hw : SameWest x y (r+k)) :
    Run y c r ∧ SameWest (shift x r) (shift y r) k := by
  have same : ∀ t ≤ r, ∀ i : Int, -(↑r+↑k) + ↑t ≤ i → i ≤ 0 → x t i = y t i := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht i hlo hhi
      cases t with
      | zero => exact hw i (by omega) hhi
      | succ t =>
        have prev := ih t (by omega) (by omega)
        have mid := prev i (by omega) hhi
        rw [isR30_iff.1 hx,isR30_iff.1 hy,prev (i-1) (by omega) (by omega)]
        by_cases z : i = 0
        · subst i
          rw [← mid,xr.1 t ht]
          cases c
          · have wy : ∀ u < t+1, y u 0 = false := by
              intro u hu
              rw [← ih u hu (by omega) 0 (by omega) (by omega),xr.1 u (by omega)]
            have ee : East y false (t+1) D := by
              intro h j hj hj' hl
              exact ey h j hj (by omega) hl
            rw [show (0:Int)+1=1 by rfl, east_one hx xr.1 ex hd t ht,
                east_one hy wy ee hd t (by omega)]
          · simp
        · rw [mid,prev (i+1) (by omega) (by omega)]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t ht
    rw [← same t (by omega) 0 (by omega) (by omega),xr.1 t ht]
  · rw [← same r (by omega) 0 (by omega) (by omega),xr.2]
  · intro i hi hi'
    exact same r (by omega) i (by omega) hi'

/-- White then black. The first eastern black can be arbitrarily far.
D>r also represents a right half white through r, including an empty one. -/
theorem two_runs (hx : IsR30 x) (hy : IsR30 y) (xr : Run x false r)
    (xs : Run (shift x r) true s)
    (ex : East x false r D) (ey : East y false r D) (hd : 0 < D)
    (hw : SameWest x y (r+s)) : Run y false r ∧ Run (shift y r) true s := by
  obtain ⟨yr,w⟩ := through_run hx hy xr ex ey hd hw
  exact ⟨yr,(through_run (k:=0) (D:=1) (shift_rule hx r) (shift_rule hy r)
    xs (by simp [East]) (by simp [East]) (by decide) w).1⟩

/-- Three runs from a black pin. The eastern measurement is taken at the
first change. In particular, this covers the nine-black shield. -/
theorem three_runs (hx : IsR30 x) (hy : IsR30 y) (xr : Run x true r)
    (xs : Run (shift x r) false s) (xk : Run (shift (shift x r) s) true k)
    (ex : East (shift x r) false s D) (ey : East (shift y r) false s D) (hd : 0 < D)
    (hw : SameWest x y (r+(s+k))) :
    Run y true r ∧ Run (shift y r) false s ∧ Run (shift (shift y r) s) true k := by
  obtain ⟨yr,w⟩ := through_run (D:=1) hx hy xr (by simp [East]) (by simp [East]) (by decide) hw
  exact ⟨yr,two_runs (shift_rule hx r) (shift_rule hy r) xs xk ex ey hd w⟩

theorem stays_01 (hx : IsR30 x) (xr : Run x true r)
    (a : x 0 1 = false) (b : x 0 2 = true) :
    ∀ t ≤ r, x t 1 = false ∧ x t 2 = true := by
  intro t
  induction t with
  | zero => exact fun _ => ⟨a,b⟩
  | succ t ih =>
    intro h
    obtain ⟨e,f⟩ := ih (by omega)
    rw [isR30_iff.1 hx,isR30_iff.1 hx]
    simp [show (1:Int)-1=0 by rfl,show (1:Int)+1=2 by rfl,show (2:Int)-1=1 by rfl,
          e,f,xr.1 t h]

end

section

/-!
# A single reference with recurrent first departures

Let W t be the infinite western word of row t, nearest bit first. For every
lower bound suppose there is a split at some greater or equal depth,
witnessed by pairs of arbitrarily late rows. The depth can change with the
lower bound. We construct one infinite reference with arbitrarily deep
departures. Each selected depth has witnesses after every cutoff.

At step j an arbitrary finite colour of each row may also be prescribed.
The construction chooses one colour at each step. Departures can be
required to respect as many initial choices as desired. The argument is
noncomputable and does not prescribe the colour at the arrival tick.
-/

namespace Recurrent

abbrev Word := Nat → Bool

def Prefix (X Y : Word) (n : Nat) : Prop := ∀ j < n, X j = Y j

def Departure (X Y : Word) (n : Nat) : Prop := Prefix X Y n ∧ X n ≠ Y n

def LateSplits (W : Nat → Word) : Prop :=
  ∀ n, ∃ d ≥ n, ∀ T, ∃ a ≥ T, ∃ b ≥ T, Departure (W a) (W b) d

/-- A finite list covers every fixed observation width once enough time has
elapsed. The cutoff can depend on the width but the list cannot. -/
def Small (W : Nat → Word) (P : Nat → Prop) : Prop :=
  ∃ S : List Word, ∀ n, ∃ T, ∀ t ≥ T, P t → ∃ Y ∈ S, Prefix (W t) Y n

variable {W : Nat → Word} {P Q : Nat → Prop}

theorem finite_bound {α : Type} (S : List α) (f : α → Nat) :
    ∃ n, ∀ a ∈ S, f a ≤ n := by
  induction S with
  | nil => exact ⟨0, by simp⟩
  | cons a S ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max (f a) n, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with eq | h'
    · subst b; exact Nat.le_max_left _ _
    exact Nat.le_trans (h b h') (Nat.le_max_right _ _)

/-- Once the first difference between any two distinct members of a finite
list is visible, no deeper prefix split can occur within that list. -/
theorem separate (S : List Word) :
    ∃ n, ∀ X ∈ S, ∀ Y ∈ S, Prefix X Y n → X = Y := by
  have h : ∀ X Y : Word, ∃ n, Prefix X Y n → X = Y := by
    intro X Y
    by_cases h : X = Y
    · exact ⟨0,fun _ => h⟩
    obtain ⟨i,hi⟩ : ∃ i, X i ≠ Y i :=
      Classical.byContradiction fun no => h (funext fun i =>
        Classical.byContradiction fun ne => no ⟨i,ne⟩)
    exact ⟨i+1,fun p => False.elim (hi (p i (by omega)))⟩
  have h' : ∀ X, ∃ n, ∀ Y ∈ S, Prefix X Y n → X = Y := by
    intro X
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice (h X)
    obtain ⟨n,hn⟩ := finite_bound S f
    exact ⟨n,fun Y hy p => hf Y (fun i hi => p i (Nat.lt_of_lt_of_le hi (hn Y hy)))⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h'
  obtain ⟨n,hn⟩ := finite_bound S f
  exact ⟨n,fun X hx Y hy p => hf X Y hy (fun i hi => p i (Nat.lt_of_lt_of_le hi (hn X hx)))⟩

theorem no_cover (h : LateSplits W) : ¬ Small W (fun _ => True) := by
  rintro ⟨S, cover⟩
  obtain ⟨n, separateAt⟩ := separate S
  obtain ⟨d,hd,fork⟩ := h n
  obtain ⟨T,hT⟩ := cover (d+1)
  obtain ⟨a,ha,b,hb,agree,diff⟩ := fork T
  obtain ⟨X,hX,xa⟩ := hT a ha trivial
  obtain ⟨Y,hY,yb⟩ := hT b hb trivial
  have eq := separateAt X hX Y hY (fun i hi =>
    (xa i (by omega)).symm.trans ((agree i (by omega)).trans (yb i (by omega))))
  subst Y
  exact diff ((xa d (by omega)).trans (yb d (by omega)).symm)

theorem small_union {U : Nat → Prop} (h : ∀ t, U t → P t ∨ Q t)
    (p : Small W P) (q : Small W Q) : Small W U := by
  obtain ⟨S,hs⟩ := p
  obtain ⟨L,hl⟩ := q
  refine ⟨S ++ L,fun n => ?_⟩
  obtain ⟨s,hns⟩ := hs n
  obtain ⟨l,hnl⟩ := hl n
  refine ⟨max s l,fun t ht u => ?_⟩
  rcases h t u with v | v
  · obtain ⟨X,hx,px⟩ := hns t (by omega) v
    exact ⟨X,List.mem_append_left _ hx,px⟩
  obtain ⟨X,hx,px⟩ := hnl t (by omega) v
  exact ⟨X,List.mem_append_right _ hx,px⟩

private theorem finite_colour {α : Type} (f : Nat → α) (S : List α)
    (cover : ∀ t, P t → f t ∈ S) (h : ¬ Small W P) :
    ∃ a, ¬ Small W (fun t => P t ∧ f t = a) := by
  induction S generalizing P with
  | nil =>
    exact False.elim (h ⟨[],fun n => ⟨0,fun t _ p => False.elim (List.not_mem_nil (cover t p))⟩⟩)
  | cons a S ih =>
    by_cases hu : Small W (fun t => P t ∧ f t = a)
    · have hv : ¬ Small W (fun t => P t ∧ f t ∈ S) := by
        intro hv
        apply h
        apply small_union _ hu hv
        intro t p
        rcases List.mem_cons.mp (cover t p) with eq | mem
        · exact Or.inl ⟨p,eq⟩
        exact Or.inr ⟨p,mem⟩
      obtain ⟨b,hb⟩ := ih (fun _ hp => hp.2) hv
      refine ⟨b,fun hh => hb ?_⟩
      obtain ⟨C,m⟩ := hh
      refine ⟨C,fun n => ?_⟩
      obtain ⟨T,l⟩ := m n
      exact ⟨T,fun t ht p => l t ht ⟨p.1.1,p.2⟩⟩
    exact ⟨a,hu⟩

private theorem escape (h : ¬ Small W P) (R : Word) (n : Nat)
    (agrees : ∀ t, P t → Prefix (W t) R n) :
    ∃ d ≥ n, ∀ T, ∃ t ≥ T, P t ∧ Departure (W t) R d := by
  refine Classical.byContradiction fun no => ?_
  have close : ∀ m, ∃ T, ∀ t ≥ T, P t → Prefix (W t) R m := by
    intro m
    induction m with
    | zero => exact ⟨0,fun _ _ _ _ hi => by omega⟩
    | succ m ih =>
      by_cases hmn : m < n
      · exact ⟨0,fun t _ p i hi => agrees t p i (by omega)⟩
      obtain ⟨A,ha⟩ := ih
      obtain ⟨B,hb⟩ : ∃ B, ¬ ∃ t ≥ B, P t ∧ Departure (W t) R m :=
        Classical.byContradiction fun bad => no ⟨m,by omega,fun T =>
          Classical.byContradiction fun nt => bad ⟨T,nt⟩⟩
      refine ⟨max A B, fun t ht p j hj => ?_⟩
      by_cases eq : j = m
      · subst j
        exact Classical.byContradiction fun ne => hb ⟨t,by omega,p,ha t (by omega) p,ne⟩
      exact ha t (by omega) p j (by omega)
  apply h
  refine ⟨[R],fun m => ?_⟩
  obtain ⟨T,hT⟩ := close m
  exact ⟨T,fun t ht p => ⟨R,by simp,hT t ht p⟩⟩

/-- A reference R and a sequence of selected colours q. For every n,
some departure depth d ≥ n recurs after every cutoff, among rows having
those first n colours. In particular R itself is approached arbitrarily
late at every finite width. -/
def Branch (W : Nat → Word) (tag : Nat → Nat → Nat) (R : Word) (q : Nat → Nat)
    (P : Nat → Prop := fun _ => True) : Prop :=
  ∀ n, ∃ d ≥ n, ∀ T, ∃ t ≥ T, P t ∧ Departure (W t) R d ∧ ∀ j < n, tag j t = q j

theorem branch_of_no_cover (h : ¬ Small W P) (tag : Nat → Nat → Nat)
    (bounded : ∀ n, ∃ b, ∀ t, tag n t < b) :
    ∃ R q, Branch W tag R q P := by
  classical
  let U := {P : Nat → Prop // ¬ Small W P}
  let value := fun n t => (W t n, tag n t)
  have pick : ∀ n, ∀ p : U, ∃ v, ¬ Small W (fun t => p.val t ∧ value n t = v) := by
    intro n p
    obtain ⟨b,hb⟩ := bounded n
    apply finite_colour (value n)
      (((List.range b).map (fun a => (false,a))) ++ ((List.range b).map (fun a => (true,a)))) _ p.property
    intro t _
    have ht := List.mem_range.mpr (hb t)
    simp only [value,List.mem_append]
    cases W t n with
    | false => exact Or.inl (List.mem_map.mpr ⟨_,ht,rfl⟩)
    | true => exact Or.inr (List.mem_map.mpr ⟨_,ht,rfl⟩)
  let v := fun n p => Classical.choose (pick n p)
  let nextU := fun n (p : U) =>
    (⟨fun t => p.val t ∧ value n t = v n p,Classical.choose_spec (pick n p)⟩ : U)
  let chain := Nat.rec (motive := fun _ => U) ⟨P,h⟩ nextU
  let choice := fun n => v n (chain n)
  have same : ∀ n t, (chain n).val t → ∀ j < n, value j t = choice j := by
    intro n
    induction n with
    | zero => intro t _ j hj; omega
    | succ n ih =>
      intro t p j hj
      change (chain n).val t ∧ value n t = choice n at p
      by_cases eq : j = n
      · subst j; exact p.2
      exact ih t p.1 j (by omega)
  have stays : ∀ n t, (chain n).val t → P t := by
    intro n
    induction n with
    | zero => exact fun _ p => p
    | succ n ih => exact fun t p => ih t p.1
  let R : Word := fun n => (choice n).1
  refine ⟨R,fun n => (choice n).2,fun n => ?_⟩
  obtain ⟨d,hd,late⟩ := escape (chain n).property R n
    (fun t p j hj => congrArg Prod.fst (same n t p j hj))
  refine ⟨d,hd,fun T => ?_⟩
  obtain ⟨t,ht,p,e⟩ := late T
  exact ⟨t,ht,stays n t p,e,fun j hj => congrArg Prod.snd (same n t p j hj)⟩

theorem recurrent_branch (h : LateSplits W) (tag : Nat → Nat → Nat)
    (bounded : ∀ n, ∃ b, ∀ t, tag n t < b) :
    ∃ R q, Branch W tag R q :=
  branch_of_no_cover (no_cover h) tag bounded

/-- A late split may occur entirely within one fixed colour, with reference
and colour independent of the requested depth and age cutoff. -/
theorem one_colour (h : LateSplits W) (f : Nat → Nat) {k : Nat} (bound : ∀ t, f t < k) :
    ∃ R c, c < k ∧ ∀ n, ∃ d ≥ n, ∀ T, ∃ t ≥ T, f t = c ∧ Departure (W t) R d := by
  obtain ⟨R,q,a⟩ := recurrent_branch h (fun _ => f) (fun _ => ⟨k,bound⟩)
  refine ⟨R,q 0,?_,fun n => ?_⟩
  · obtain ⟨d,_,u⟩ := a 1
    obtain ⟨t,_,_,_,v⟩ := u 0
    rw [← v 0 (by omega)]
    exact bound t
  obtain ⟨d,hd,u⟩ := a (n+1)
  refine ⟨d,by omega,fun T => ?_⟩
  obtain ⟨t,ht,_,p,v⟩ := u T
  exact ⟨t,ht,v 0 (by omega),p⟩

/-- Any binary test on each departure can be fixed along unboundedly
many cofinally witnessed levels. The value is chosen, not prescribed. -/
theorem branch_colour {R : Word} {q : Nat → Nat} {tag : Nat → Nat → Nat}
    (h : Branch W tag R q P) (a : Nat → Nat → Bool) :
    ∃ b, ∀ n, ∃ d ≥ n, ∀ T, ∃ t ≥ T, P t ∧ Departure (W t) R d ∧
      (∀ j < n, tag j t = q j) ∧ a d t = b := by
  let seen := fun n d t => P t ∧ Departure (W t) R d ∧ ∀ j < n, tag j t = q j
  let black := fun n => ∃ d ≥ n, ∀ T, ∃ t ≥ T, seen n d t ∧ a d t = true
  by_cases hb : ∃ k, ¬ black k
  · obtain ⟨k,stop⟩ := hb
    refine ⟨false,fun n => ?_⟩
    obtain ⟨d,hd,late⟩ := h (max k n)
    have fail : ∃ B, ¬ ∃ t ≥ B, seen k d t ∧ a d t = true :=
      Classical.byContradiction fun no => stop ⟨d,by omega,fun T =>
        Classical.byContradiction fun bad => no ⟨T,bad⟩⟩
    obtain ⟨B,hB⟩ := fail
    refine ⟨d,by omega,fun T => ?_⟩
    obtain ⟨t,ht,p,m,c⟩ := late (max T B)
    refine ⟨t,by omega,p,m,fun j hj => c j (by omega),?_⟩
    cases v : a d t
    · rfl
    exact False.elim (hB ⟨t,by omega,⟨p,m,fun j hj => c j (by omega)⟩,v⟩)
  refine ⟨true,fun n => ?_⟩
  obtain ⟨d,hd,late⟩ : black n := Classical.byContradiction fun no => hb ⟨n,no⟩
  refine ⟨d,hd,fun T => ?_⟩
  obtain ⟨t,ht,⟨p,m,c⟩,v⟩ := late T
  exact ⟨t,ht,p,m,c,v⟩

end Recurrent

end

section

/-!
# Extending a stripe toward the centre

A finite alternating interval ends black at its eastern end. Closer cells
can have arbitrary colours. After a delay controlled by the distance to
the centre, the first western mismatch becomes visible there even in the
phase with a white arrival.

The shield used below is the mechanism of the kit's Rule30BlackRuns,
Rule30FiniteBlackRuns and Quint's Rule30MultiStrainHealing. We recheck
the eight-step cone allowing either colour at the final boundary tick.
-/
namespace Stripe

/-- Western sites indexed by depth from −1, nearest first. -/
def stripe (j : Nat) : Bool := decide (j % 2 = 0)

def drive (c : Bool) (w : Row) : Row
  | 0 => w 1 ^^ (w 0 || c)
  | j+1 => w (j+2) ^^ (w (j+1) || w j)

/-- Only this stripe is unchanged by both possible centre inputs. -/
theorem unique_fixed (w : Row) : (∀ c, drive c w = w) ↔ w = stripe := by
  have flip (j : Nat) : stripe (j+1) = !stripe j := by
    unfold stripe
    grind
  constructor
  · intro h
    have a := congrFun (h false) 0
    have b := congrFun (h true) 0
    simp only [drive] at a b
    funext j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      match j with
      | 0 => change w 0 = true; grind
      | 1 => change w 1 = false; grind
      | k+2 =>
        have t := congrFun (h false) (k+1)
        simp only [drive] at t
        rw [ih k (by omega), ih (k+1) (by omega), flip] at t
        rw [flip, flip]
        cases v : stripe k <;> simp_all
  · rintro rfl c
    funext j
    cases j with
    | zero => rfl
    | succ j =>
      simp only [drive,flip]
      cases stripe j <;> decide

variable {x : Film}

private def take (x : Film) (t : Nat) (i : Int) : Nat → List Bool
  | 0 => []
  | n+1 => x t i :: take x t (i+1) n

private def tick (a : Bool) : List Bool → List Bool
  | b :: c :: tail => (a ^^ (b || c)) :: tick b (c :: tail)
  | _ => []

private def black : Nat → List Bool → List Bool
  | 0, row => row
  | n+1, row => black n (tick true row)

private theorem window (hx : IsR30 x) (t : Nat) (n : Nat) (i : Int) :
    tick (x t (i-1)) (take x t i (n+1)) = take x (t+1) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have h := ih (i+1)
    rw [show i+1-1=i by omega] at h
    change (x t (i-1) ^^ (x t i || x t (i+1))) :: tick (x t i) (take x t (i+1) (n+1))
      = x (t+1) i :: take x (t+1) (i+1) n
    rw [h,isR30_iff.1 hx]

private theorem drive_window (hx : IsR30 x) (t n : Nat) (i : Int)
    (h : ∀ u, t ≤ u → u < t+n → x u (i-1) = true) :
    black n (take x t i (3+n)) = take x (t+n) i 3 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have a := window hx t (3+n) i
    rw [h t (by omega) (by omega)] at a
    rw [show 3+(n+1)=3+n+1 by omega, black, a, ih (t+1) (fun u hu hu' => h u (by omega) (by omega)),
        show t+1+n=t+(n+1) by omega]

private def ready : List Bool → Bool
  | [a,b,c] => (a || b) && (a ^^ (b || c))
  | _ => false

private theorem eight :
    ∀ a b c d e f g h i j k : Bool, ready (black 8 [a,b,c,d,e,f,g,h,i,j,k]) = true := by
  decide +kernel

/-- Eight black inputs followed by any bit b give the neighbouring pair (!b,1).
The usual nine-black shield is the b=1 case. -/
theorem shield (hx : IsR30 x) (i : Int) (t : Nat)
    (h : ∀ u, t ≤ u → u < t+8 → x u i = true) :
    x (t+9) (i+1) = !x (t+8) i ∧ x (t+9) (i+2) = true := by
  have a : ready (black 8 (take x t (i+1) 11)) = true := eight _ _ _ _ _ _ _ _ _ _ _
  have b := drive_window hx t 8 (i+1) (by rw [show i+1-1=i by omega]; exact h)
  rw [b] at a
  simp only [take, ready, Bool.and_eq_true] at a
  rw [isR30_iff.1 hx (t+8), isR30_iff.1 hx (t+8), show i+2 = i+1+1 by omega, show i+1+1-1=i+1 by omega,
      show i+1-1=i by omega,a.1, Bool.xor_true]
  exact ⟨rfl,a.2⟩

/-- An interval of black ticks whose immediate successor is white. -/
def Ends (x : Film) (i : Int) (a b : Nat) :=
  (∀ t, a ≤ t → t < b → x t i = true) ∧ x b i = false

/-- The black interval ending at offset b−1 drives a white interval one site
east and a black interval two sites east, each with a determined end. -/
theorem transfer (hx : IsR30 x) {i : Int} {a b : Nat} (h : Ends x i a b)
    (h8 : a+8 ≤ b) :
    ((∀ t, a+9 ≤ t → t ≤ b → x t (i+1) = false) ∧ x (b+1) (i+1) = true) ∧
    Ends x (i+2) (a+9) (b+2) := by
  have hv (u : Nat) (ha : a+8 ≤ u) (hb : u ≤ b) :
      x (u+1) (i+1) = !x u i ∧ x (u+1) (i+2) = true := by
    have m := shield hx i (u-8) (fun t ht ht' => h.1 t (by omega) (by omega))
    rwa [show u-8+9=u+1 by omega,show u-8+8=u by omega] at m
  have z := hv b h8 (by omega)
  rw [h.2] at z
  refine ⟨⟨?_,z.1⟩,?_,?_⟩
  · intro t ht ht'
    have f := (hv (t-1) (by omega) (by omega)).1
    rwa [show t-1+1=t by omega,h.1 (t-1) (by omega) (by omega)] at f
  · intro t ht ht'
    have f := (hv (t-1) (by omega) (by omega)).2
    rwa [show t-1+1=t by omega] at f
  · rw [hx (b+1),show i+2-1=i+1 by omega,z.1,z.2]
    rfl

/-- d cells agree with the alternating west ending black at site i.
The next more western cell differs. -/
def Departure (x : Film) (i : Int) (d : Nat) :=
  ∀ j ≤ d, x 0 (i-(j:Int)) = (stripe j ^^ decide (j = d))

theorem erode (hx : IsR30 x) {i : Int} {d : Nat} (h : Departure x i d) :
    ∀ t j : Nat, t+j ≤ d →
    x t (i-(j:Int)) = (stripe j ^^ decide (t+j = d)) := by
  intro t
  induction t with
  | zero => simpa [Departure] using h
  | succ t ih =>
    intro j hj
    rw [isR30_iff.1 hx, show i-(j:Int)-1=i-↑(j+1) by omega, ih (j+1) (by omega),
        ih j (by omega),decide_eq_false (show t+j ≠ d by omega),
        show t+(j+1)=t+1+j by omega]
    cases j with
    | zero => simp [stripe]
    | succ j =>
      rw [show i-↑(j+1)+1=i-↑j by omega, ih j (by omega),decide_eq_false (show t+j ≠ d by omega)]
      unfold stripe
      grind

theorem first_end (hx : IsR30 x) {i : Int} {d : Nat} (h : Departure x i d) :
    Ends x i 0 d := by
  constructor
  · intro t _ ht
    simpa [stripe,show t ≠ d by omega] using erode hx h t 0 (by omega)
  · simpa [stripe] using erode hx h d 0 (by omega)

/-- The white arrival is exactly followed by black. -/
theorem white_rise (hx : IsR30 x) {d : Nat} (h : Departure x (-1) d) (hd : 9 ≤ d) :
    (∀ t, 9 ≤ t → t ≤ d → x t 0 = false) ∧ x (d+1) 0 = true :=
  (transfer hx (first_end hx h) (by omega)).1

private theorem advance (hx : IsR30 x) {d j : Nat} {i : Int}
    (h : Departure x i d) (n : 9*j+1 ≤ d+2*j) :
    Ends x (i+2*(j:Int)) (9*j) (d+2*j) := by
  induction j with
  | zero => simpa using first_end hx h
  | succ j ih =>
    have a := (transfer hx (ih (by omega)) (by omega)).2
    rwa [show i+2*(j:Int)+2=i+2*↑(j+1) by omega,
         show 9*j+9=9*(j+1) by omega,show d+2*j+2=d+2*(j+1) by omega] at a

/-- An alternating interval from −d to −k ending black, and a mismatch
at −d−1. The gap of k−1 inner bits, the pin and all eastern bits are free. -/
theorem stripe_window (hx : IsR30 x) {d k : Nat} (_hk : 1 ≤ k) (hkd : k ≤ d)
    (h : Departure x (-(k:Int)) (d-k+1)) (wide : 9*((k+1)/2) ≤ d) :
    (∀ t, 9*((k+1)/2) ≤ t → t ≤ d → x t 0 = decide (k % 2 = 0)) ∧
    x (d+1) 0 = !decide (k % 2 = 0) := by
  by_cases even : k%2=0
  · have a := advance (j:=(k+1)/2) hx h (by omega)
    rw [show -(k:Int)+2*↑((k+1)/2)=0 by omega,show d-k+1+2*((k+1)/2)=d+1 by omega] at a
    rw [decide_eq_true even]
    exact ⟨fun t ht hu => a.1 t ht (by omega),a.2⟩
  · have a := advance (j:=k/2) hx h (by omega)
    rw [show -(k:Int)+2*↑(k/2) = -1 by omega,show d-k+1+2*(k/2)=d by omega] at a
    have b := (transfer hx a (by omega)).1
    rw [show 9*(k/2)+9=9*((k+1)/2) by omega] at b
    rw [decide_eq_false even]
    exact b

/-- Reversing the black run template at an arbitrary named site. -/
theorem departure_iff (hx : IsR30 x) (i : Int) (d : Nat) :
    Departure x i d ↔ Ends x i 0 d := by
  refine ⟨first_end hx,fun h => ?_⟩
  let y : Film := fun t p => x t (i+p)
  have hy : IsR30 y := by
    intro t j
    simp only [y]
    rw [hx,Int.add_sub_assoc,Int.add_assoc]
  have r : Run y true d := by
    simp only [Run,y,Int.add_zero,Bool.not_true]
    exact ⟨fun t ht => h.1 t (by omega) ht,h.2⟩
  intro j hj
  have q := west_triangle (D:=1) hy r (by simp [East]) (by decide) j 0 (by omega)
  simpa [y,template,stripe,Int.sub_eq_add_neg] using q

/-- Arbitrarily large excess of the available time over the shielding time. -/
def Wide (x : Film) : Prop :=
  ∀ n : Nat, ∃ s d k : Nat, 1 ≤ k ∧ k ≤ d ∧ 9*((k+1)/2)+n ≤ d ∧
    Departure (fun t => x (s+t)) (-(k:Int)) (d-k+1)

private theorem later (hx : IsR30 x) (s : Nat) : IsR30 (fun t => x (s+t)) := by
  intro t i
  exact hx (s+t) i

/-- Allowing arbitrary inner words is useful at a given finite scale.
At unbounded scales the exact remaining condition is long black runs
ending at one of the two named sites. -/
theorem wide_iff (hx : IsR30 x) :
    Wide x ↔ ∀ n : Nat, ∃ i : Int, ∃ s b : Nat,
      (i = -1 ∨ i = 0) ∧ s+n ≤ b ∧ Ends x i s b := by
  constructor
  · intro w n
    obtain ⟨s,d,k,hk,hkd,hb,h⟩ := w n
    have a := advance (j:=k/2) (later hx s) h (by omega)
    refine ⟨-(k:Int)+2*↑(k/2),s+9*(k/2),s+(d-k+1+2*(k/2)),by omega,by omega,?_,a.2⟩
    intro u hu hu'
    have z := a.1 (u-s) (by omega) (by omega)
    simpa only [show s+(u-s)=u by omega] using z
  · intro b n
    obtain ⟨i,s,t,hi,hb,h⟩ := b (n+10)
    have a : Ends (fun u => x (s+u)) i 0 (t-s) := by
      refine ⟨fun u _ hu => h.1 _ (by omega) (by omega),?_⟩
      change x (s+(t-s)) i = false
      rw [Nat.add_sub_of_le (show s ≤ t by omega)]
      exact h.2
    have z := (departure_iff (later hx s) i (t-s)).mpr a
    rcases hi with rfl|rfl
    · refine ⟨s,t-s,1,by omega,by omega,by omega,?_⟩
      rw [show t-s-1+1=t-s by omega]
      exact z
    · refine ⟨s,t-s-1,2,by omega,by omega,by omega,?_⟩
      intro j hj
      have y := z (j+2) (by omega)
      rw [show (0:Int)-↑(j+2) = -(2:Int)-(j:Int) by omega,
          show stripe (j+2) = stripe j by unfold stripe; grind,
          show decide (j+2 = t-s) = decide (j = t-s-1-2+1) by grind] at y
      exact y

/-- A constant centre window with the opposite endpoint breaks any
candidate eventual period once the surplus covers the onset and period. -/
theorem not_periodic (hx : IsR30 x) (w : Wide x) (T P : Nat) (hp : 0 < P) :
    ¬ ∀ t, T ≤ t → x (t+P) 0 = x t 0 := by
  intro per
  obtain ⟨s,d,k,hk,hkd,hb,h⟩ := w (T+P)
  obtain ⟨a,b⟩ := stripe_window (later hx s) hk hkd h (by omega)
  have z := a (d+1-P) (by omega) (by omega)
  have v := per (s+(d+1-P)) (by omega)
  rw [show s+(d+1-P)+P=s+(d+1) by omega,b,z] at v
  revert v
  cases decide (k%2=0) <;> decide

end Stripe

end

section

/-!
# A western stripe fixes an eastern window and preserves western differences

The eastern part restates the kit's black shield with a spatial hypothesis.
For the western part, two films may have completely different pins and eastern
halves. The black site −1 makes their two inputs from the pin irrelevant
while the stripe lasts. A first western disagreement travels exactly one
place toward the centre on every step.
-/

namespace Stripe

/-- K initial western digits, measured from site −1. No mismatch is required. -/
def Prefix (x : Film) (K : Nat) : Prop :=
  ∀ j : Nat, j < K → x 0 (-1-(j:Int)) = stripe j

variable {x y : Film} {K h m : Nat}

theorem stripe_at (hx : IsR30 x) (a : Prefix x K) :
    ∀ t j : Nat, t+j < K → x t (-1-(j:Int)) = stripe j := by
  intro t
  induction t with
  | zero => simpa [Prefix] using a
  | succ t ih =>
    intro j hj
    rw [isR30_iff.1 hx,show -1-(j:Int)-1 = -1-↑(j+1) by omega,ih (j+1) (by omega),ih j (by omega)]
    cases j with
    | zero => simp [stripe]
    | succ j =>
      rw [show -1-↑(j+1)+1 = -1-(j:Int) by omega,ih j (by omega)]
      unfold stripe
      grind

theorem pinned (hx : IsR30 x) (a : Prefix x K) : ∀ t < K, x t (-1) = true := by
  intro t ht
  simpa [stripe] using stripe_at hx a t 0 (by omega)

/-- Starting a black pair of columns extends the alternating shield. -/
private theorem advance_pair (hx : IsR30 x) {q t : Nat} (ht : 9*(q+1) ≤ t)
    (h : ∀ u, 9*q ≤ u → u < t → x u (-1+2*(q:Int)) = true) :
    x t (2*(q:Int)) = false ∧ x t (2*(q:Int)+1) = true := by
  have a := shield hx (-1+2*(q:Int)) (t-9) (fun u hu hu' => h u (by omega) (by omega))
  rwa [show t-9+9=t by omega, show -1+2*(q:Int)+1=2*(q:Int) by omega,
       show -1+2*(q:Int)+2=2*(q:Int)+1 by omega,
       h (t-9+8) (by omega) (by omega)] at a

/-- The first 2m sites starting at zero are fixed at tick K. -/
theorem pinned_strip (hx : IsR30 x) (a : Prefix x K) (wide : 9*m ≤ K) :
    ∀ i : Nat, i < 2*m → x K (i:Int) = decide (i%2 = 1) := by
  have black : ∀ q t : Nat, 9*q ≤ t → t < K → x t (-1+2*(q:Int)) = true := by
    intro q
    induction q with
    | zero => exact fun t _ ht => pinned hx a t ht
    | succ q ih =>
      intro t ht hu
      rw [show -1+2*(↑(q+1):Int)=2*(q:Int)+1 by omega]
      exact (advance_pair (q:=q) hx ht (fun u h h' => ih u h (by omega))).2
  intro i hi
  obtain ⟨e,f⟩ := advance_pair (t:=K) (q:=i/2) hx (by omega) (black (i/2))
  by_cases p : i%2 = 1
  · rw [decide_eq_true p]
    rwa [show 2*(↑(i/2):Int)+1 = i by omega] at f
  · rw [decide_eq_false p]
    rwa [show 2*(↑(i/2):Int) = i by omega] at e

private theorem same_triangle (hx : IsR30 x) (hy : IsR30 y) (a : Prefix x K) (b : Prefix y K)
    (hw : ∀ j : Nat, j < K+h → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int))) :
    ∀ t ≤ K, ∀ j : Nat, t+j < K+h → x t (-1-(j:Int)) = y t (-1-(j:Int)) := by
  intro t
  induction t with
  | zero => intro _; simpa using hw
  | succ t ih =>
    intro ht j hj
    rw [isR30_iff.1 hx,isR30_iff.1 hy,show -1-(j:Int)-1 = -1-↑(j+1) by omega,
      ih (by omega) (j+1) (by omega)]
    cases j with
    | zero =>
      simp [pinned hx a t ht,pinned hy b t ht]
    | succ j =>
      rw [show -1-↑(j+1)+1 = -1-(j:Int) by omega,ih (by omega) j (by omega),
          ih (by omega) (j+1) (by omega)]

theorem west_same (hx : IsR30 x) (hy : IsR30 y) (a : Prefix x K) (b : Prefix y K)
    (hw : ∀ j : Nat, j < K+h → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int))) :
    ∀ j : Nat, j < h → x K (-1-(j:Int)) = y K (-1-(j:Int)) :=
  fun j hj => same_triangle hx hy a b hw K (by omega) j (by omega)

theorem west_diff (hx : IsR30 x) (hy : IsR30 y) (a : Prefix x K) (b : Prefix y K)
    (hw : ∀ j : Nat, j < K+h → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int)))
    (hd : x 0 (-1-↑(K+h)) ≠ y 0 (-1-↑(K+h))) :
    x K (-1-(h:Int)) ≠ y K (-1-(h:Int)) := by
  have keep : ∀ p q r : Bool, p ≠ q → (p ^^ r) ≠ (q ^^ r) := by decide
  have same := same_triangle hx hy a b hw
  have front : ∀ t ≤ K, ∀ j : Nat, t+j = K+h → x t (-1-(j:Int)) ≠ y t (-1-(j:Int)) := by
    intro t
    induction t with
    | zero =>
      intro _ j hj
      rw [show j=K+h by omega]
      exact hd
    | succ t ih =>
      intro ht j hj
      rw [isR30_iff.1 hx,isR30_iff.1 hy,show -1-(j:Int)-1 = -1-↑(j+1) by omega]
      have g : (x t (-1-(j:Int)) || x t (-1-(j:Int)+1)) =
          (y t (-1-(j:Int)) || y t (-1-(j:Int)+1)) := by
        cases j with
        | zero => simp [pinned hx a t ht,pinned hy b t ht]
        | succ j =>
          rw [show -1-↑(j+1)+1 = -1-(j:Int) by omega,same t (by omega) j (by omega),
              same t (by omega) (j+1) (by omega)]
      rw [g]
      exact keep _ _ _ (ih (by omega) (j+1) (by omega))
  exact front K (by omega) h rfl

end Stripe

end

section

/-!
# Exactly which western departures can the centre distinguish?

The observed centre drives the east. Keep every eastern input consistent
with the preceding masked readings. The next mask is forced iff no change
of eastern input can hide the next western digit for one more reading.
This is a local statement with *arbitrary* completions on the two sides.
-/
namespace Visibility
open Recurrent

def west (x : Film) (j : Nat) : Bool := x 0 (-(j:Int)-1)
def gate (x : Film) (t : Nat) : Bool := x t 0 || x t 1
def Agree (x y : Film) (d : Nat) := ∀ t ≤ d, x t 0 = y t 0

/-- A candidate east driven by the pin. No western or pin update required. -/
def Fits (x y : Film) (d : Nat) : Prop :=
  Agree x y d ∧
  (∀ t < d, ∀ i : Int, 0 < i →
    y (t+1) i = (y t (i-1) ^^ (y t i || y t (i+1)))) ∧
  ∀ t < d, gate x t = gate y t

def Forced (x : Film) (d : Nat) := ∀ y, Fits x y d → gate x d = gate y d

/-- The observation is made at offset d and its consequence read at d+1. -/
def Visible (x : Film) (d : Nat) :=
  ∀ z, IsR30 z → Prefix (west x) (west z) d → Agree x z (d+1) → west x d = west z d

variable {x y z : Film} {d : Nat}

private theorem change (a b p q : Bool) (u : a ≠ b) (v : p ≠ q) :
    (a ^^ p) = (b ^^ q) := by revert u v; cases a <;> cases b <;> cases p <;> cases q <;> decide

private theorem cancel (a b p : Bool) : ((a ^^ p) = (b ^^ p)) ↔ a = b := by
  cases p <;> simp

theorem black (h : x d 0 = true) : Forced x d := by
  intro y hy
  simp [gate, ← hy.1 d (by omega),h]

/-- A second simple case. On the previous white tick the gate was already open. -/
theorem latch (hc : x d 0 = false) (hg : gate x d = true) (hx : IsR30 x) :
    Forced x (d+1) := by
  intro y hy
  have c := hy.1 d (by omega)
  have g := hy.2.2 d (by omega)
  simp [gate, hc, ← c] at hg g
  rw [gate,gate,isR30_iff.1 hx d 1,hy.2.1 d (by omega) 1 (by decide)]
  simp [show (1:Int)-1 = 0 by decide, ← c, hc, hg, ← g]

/-- The triangular light cone and the left XOR, in the coordinates of the
western readout. Compare Kurtuluş's Rule30SamePhaseFork.front_moves. -/
theorem front (hx : IsR30 x) (hz : IsR30 z) (p : Prefix (west x) (west z) d) (c : Agree x z d) :
    ∀ t ≤ d, (∀ i : Int, -(d:Int)+t ≤ i → i ≤ 0 → x t i = z t i) ∧
      (x t (-(d:Int)+t-1) = z t (-(d:Int)+t-1) ↔ west x d = west z d) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨?_,by simp [west]⟩
    intro i lo hi
    by_cases h : i = 0
    · exact h ▸ c 0 (by omega)
    have a := p (-i-1).toNat (by omega)
    unfold west at a
    rwa [show -((↑(-i-1).toNat):Int)-1 = i by omega] at a
  | succ t ih =>
    intro ht
    obtain ⟨s,a⟩ := ih (by omega)
    constructor
    · intro i lo hi
      by_cases h : i = 0
      · subst i; exact c _ ht
      rw [isR30_iff.1 hx,isR30_iff.1 hz,s (i-1) (by omega) (by omega),s i (by omega) hi,s (i+1) (by omega) (by omega)]
    · rw [show -(d:Int)+↑(t+1)-1 = -(d:Int)+t by omega,isR30_iff.1 hx,isR30_iff.1 hz,
          s (-(d:Int)+t) (by omega) (by omega),s (-(d:Int)+t+1) (by omega) (by omega),
          cancel,a]

theorem fits_of_prefix (hx : IsR30 x) (hz : IsR30 z) (p : Prefix (west x) (west z) d)
    (c : Agree x z d) : Fits x z d := by
  refine ⟨c,fun t _ i _ => hz t i,?_⟩
  intro t ht
  have a := (front hx hz p c t (by omega)).1 (-1) (by omega) (by omega)
  have b := c (t+1) ht
  rw [hx,hz,show (0:Int)-1 = -1 by decide,a] at b
  change (z t (-1) ^^ gate x t) = (z t (-1) ^^ gate z t) at b
  cases v : z t (-1) <;> simpa [v] using b

theorem visible_of_forced (hx : IsR30 x) (f : Forced x d) : Visible x d := by
  intro z hz p c
  have c' : Agree x z d := fun t ht => c t (by omega)
  have g := f z (fits_of_prefix hx hz p c')
  have a := (front hx hz p c' d (by omega)).2
  rw [show -(d:Int)+d-1 = -1 by omega] at a
  have b := c (d+1) (by omega)
  rw [hx,hz,show (0:Int)-1 = -1 by decide] at b
  change (x d (-1) ^^ gate x d) = (z d (-1) ^^ gate z d) at b
  rwa [g,cancel,a] at b

/-- A different admissible gate hides the changed western digit. Use the
candidate east with the original west except for this one bit. -/
theorem hidden (hx : IsR30 x) (hy : Fits x y d) (ne : gate x d ≠ gate y d) :
    ∃ z, IsR30 z ∧ Departure (west x) (west z) d ∧ Agree x z (d+1) ∧
      ∀ i : Int, i < 0 → i ≠ -(d:Int)-1 → z 0 i = x 0 i := by
  let start := fun i : Int =>
    if 0 < i then y 0 i else if i = -(d:Int)-1 then !x 0 i else x 0 i
  let z := Rule30Realization.evol start
  have hz : IsR30 z := by intro t i; rfl
  have p : Departure (west x) (west z) d := by
    constructor
    · intro j hj
      simp [west,z,Rule30Realization.evol,start,show ¬ 1 < -(j:Int) by omega,
          show -(j:Int)-1 ≠ -(d:Int)-1 by omega]
    · simp [west,z,Rule30Realization.evol,start,show ¬ 1 < -(d:Int) by omega]
  have both : ∀ t ≤ d, (∀ i : Int, -(d:Int)+t ≤ i → i ≤ 0 → x t i = z t i) ∧
      (∀ i : Int, 0 ≤ i → z t i = y t i) := by
    intro t
    induction t with
    | zero =>
      intro _
      constructor
      · intro i lo hi
        simp [z,Rule30Realization.evol,start,show ¬ 0 < i by omega,show i ≠ -(d:Int)-1 by omega]
      · intro i hi
        by_cases a : i = 0
        · subst i
          simpa [z,Rule30Realization.evol,start,show (0:Int) ≠ -(d:Int)-1 by omega] using hy.1 0 (by omega)
        simp [z,Rule30Realization.evol,start,show 0 < i by omega]
    | succ t ih =>
      intro ht
      obtain ⟨ww,ee⟩ := ih (by omega)
      have a : x (t+1) 0 = z (t+1) 0 := by
        rw [isR30_iff.1 hx,isR30_iff.1 hz,ww (0-1) (by omega) (by omega),ee 0 (by omega),ee (0+1) (by omega)]
        exact congrArg (fun b => z t (0-1) ^^ b) (hy.2.2 t ht)
      constructor
      · intro i lo hi
        by_cases b : i = 0
        · subst i; exact a
        rw [isR30_iff.1 hx,isR30_iff.1 hz,ww (i-1) (by omega) (by omega),ww i (by omega) hi,ww (i+1) (by omega) (by omega)]
      · intro i lo
        by_cases b : i = 0
        · subst i; exact a.symm.trans (hy.1 _ ht)
        rw [isR30_iff.1 hz,hy.2.1 t ht i (by omega),ee (i-1) (by omega),ee i lo,ee (i+1) (by omega)]
  have c : Agree x z d := fun t ht => (both t ht).1 0 (by omega) (by omega)
  have flip := (front hx hz p.1 c d (by omega)).2
  rw [show -(d:Int)+d-1 = -1 by omega] at flip
  refine ⟨z,hz,p,?_,?_⟩
  · intro u hu
    by_cases b : u ≤ d
    · exact c u b
    have e := (both d (by omega)).2
    rw [show u = d+1 by omega,isR30_iff.1 hx,isR30_iff.1 hz,show (0:Int)-1 = -1 by decide,
        e 0 (by omega), e (0+1) (by omega)]
    exact change _ _ _ _ (mt flip.mp p.2) ne
  · intro i hi h
    simp [z,Rule30Realization.evol,start,show ¬ 0 < i by omega,h]

theorem visible_iff (hx : IsR30 x) : Visible x d ↔ Forced x d := by
  refine ⟨?_,visible_of_forced hx⟩
  intro v y h
  by_cases a : gate x d = gate y d
  · exact a
  obtain ⟨z,hz,p,c,_⟩ := hidden hx h a
  exact (p.2 (v z hz p.1 c)).elim

end Visibility

end

section

/-!
# An invisible departure can be hidden for ever with an unrestricted west

The modified row here can have an infinite western tail. The one-tick
construction in Visibility.hidden keeps every other western cell unchanged.
We do not impose the single-seed constraint on alternative completions.
-/
namespace Visibility
open Recurrent

variable {x y z : Film} {d : Nat}

/-- Under centre agreement the first differing western bit and the first
differing OR input have the same zero-based index. -/
theorem digit_iff (hx : IsR30 x) (hz : IsR30 z) (p : Prefix (west x) (west z) d)
    (c : Agree x z (d+1)) : west x d = west z d ↔ gate x d = gate z d := by
  have a := (front hx hz p (fun t ht => c t (by omega)) d (by omega)).2
  rw [show -(d:Int)+d-1 = -1 by omega] at a
  have b := c (d+1) (by omega)
  rw [hx,hz,show (0:Int)-1 = -1 by decide] at b
  change (x d (-1) ^^ gate x d) = (z d (-1) ^^ gate z d) at b
  rw [← a]
  revert b
  cases x d (-1) <;> cases z d (-1) <;> cases gate x d <;> cases gate z d <;> decide

theorem prefix_iff (hx : IsR30 x) (hz : IsR30 z) (c : Agree x z d) :
    Prefix (west x) (west z) d ↔ Prefix (gate x) (gate z) d := by
  induction d with
  | zero => simp [Prefix]
  | succ n ih =>
    refine ⟨fun p => (fits_of_prefix hx hz p c).2.2,?_⟩
    intro p
    have w := (ih (fun t ht => c t (by omega))).mpr (fun t ht => p t (by omega))
    intro t ht
    by_cases h : t < n
    · exact w t h
    rw [show t=n by omega]
    exact (digit_iff hx hz w c).mpr (p n (by omega))

/-- The east runs forward from y's row zero with x's pin. -/
private def right (x y : Film) : Film
  | 0 => fun i => if i = 0 then x 0 0 else y 0 i
  | t+1 => fun i => if i = 0 then x (t+1) 0 else
      right x y t (i-1) ^^ (right x y t i || right x y t (i+1))

private theorem pin (t : Nat) : right x y t 0 = x t 0 := by
  cases t <;> simp [right]

/-- Solve for the left parent, one spatial column at a time. -/
private def solve (x y : Film) : Nat → Nat → Bool
  | 0 => fun t => x t 0
  | 1 => fun t => x (t+1) 0 ^^ (x t 0 || right x y t 1)
  | j+2 => fun t => solve x y (j+1) (t+1) ^^ (solve x y (j+1) t || solve x y j t)

private def extend (x y : Film) : Film :=
  fun t i => if 0 ≤ i then right x y t i else solve x y (-i).toNat t

private theorem extneg (t j : Nat) : extend x y t (-(j:Int)) = solve x y j t := by
  cases j with
  | zero => simp [extend,solve,pin]
  | succ j =>
    rw [extend,ite_eq_right (by omega),show (-(-(↑(j+1):Int))).toNat = j+1 by omega]

private theorem twice (u b : Bool) : u = ((u ^^ b) ^^ b) := by cases b <;> simp

private theorem extRule : IsR30 (extend x y) := by
  rw [isR30_iff]
  intro t i
  by_cases h : 0 < i
  · simp only [extend,ite_eq_left (show 0 ≤ i by omega), ite_eq_left (show 0 ≤ i-1 by omega),
      ite_eq_left (show 0 ≤ i+1 by omega)]
    simp only [right,ite_eq_right (show i ≠ 0 by omega)]
  rw [show i = -((↑(-i).toNat):Int) by omega]
  generalize (-i).toNat = j
  cases j with
  | zero =>
    change extend x y (t+1) 0 = (extend x y t (-1) ^^
      (extend x y t 0 || extend x y t 1))
    simp only [extend,show (0:Int) ≤ 0 by decide,show (0:Int) ≤ 1 by decide,
      show ¬ (0:Int) ≤ -1 by decide,ite_true,ite_false,pin]
    change x (t+1) 0 = (solve x y 1 t ^^ (x t 0 || right x y t 1))
    rw [solve]; exact twice _ _
  | succ j =>
    rw [show -(↑(j+1):Int)-1 = -(↑(j+2):Int) by omega,
        show -(↑(j+1):Int)+1 = -(j:Int) by omega,
        extneg,extneg,extneg,extneg]
    conv => rhs; lhs; rw [solve]
    exact twice _ _

private theorem agree_right (hy : Fits x y d) :
    ∀ t ≤ d, ∀ i : Int, 0 ≤ i → extend x y t i = y t i := by
  intro t
  induction t with
  | zero =>
    intro _ i hi
    by_cases v : i = 0
    · subst i; simpa [extend,pin] using hy.1 0 (by omega)
    simp [extend,right,hi,v]
  | succ t ih =>
    intro ht i hi
    by_cases v : i = 0
    · subst i; simpa [extend,pin] using hy.1 (t+1) ht
    rw [isR30_iff.1 extRule,hy.2.1 t ht i (by omega),ih (by omega) (i-1) (by omega),
      ih (by omega) i hi,ih (by omega) (i+1) (by omega)]

/-- No future pin information at any depth can repair an ambiguous bit,
unless some restriction on possible completions is used. -/
theorem forever (hx : IsR30 x) :
    ¬ Visible x d ↔ ∃ z, IsR30 z ∧ Departure (west x) (west z) d ∧ ∀ t, x t 0 = z t 0 := by
  constructor
  · intro h
    have nf := mt (visible_iff hx).mpr h
    unfold Forced at nf
    obtain ⟨y,h⟩ := Classical.not_forall.mp nf
    have hy := Classical.byContradiction (fun n => h (fun f => (n f).elim)) (p := Fits x y d)
    have eq (t : Nat) (ht : t ≤ d) : gate (extend x y) t = gate y t := by
      rw [gate,agree_right hy t ht 0 (by omega),agree_right hy t ht 1 (by omega)]
      rfl
    have c (t : Nat) : x t 0 = extend x y t 0 := by simp [extend,pin]
    have p : Prefix (west x) (west (extend x y)) d :=
      (prefix_iff hx extRule (fun t _ => c t)).mpr
        (fun t ht => (hy.2.2 t ht).trans (eq t (by omega)).symm)
    refine ⟨extend x y,extRule,⟨p,fun a => h (fun _ => ?_)⟩,c⟩
    exact ((digit_iff hx extRule p (fun t _ => c t)).mp a).trans (eq d (by omega))
  · rintro ⟨z,hz,p,c⟩ v
    exact p.2 (v z hz p.1 (fun t _ => c t))

/-- In particular a deep departure from 1010… has a *white* but visible
arrival. Any compatible west gives exactly the same eight black inputs. -/
theorem stripe_visible (hx : IsR30 x) (h : Stripe.Departure x (-1) d) (hd : 9 ≤ d) :
    x d 0 = false ∧ Visible x d := by
  refine ⟨(Stripe.white_rise hx h hd).1 d hd (by omega),?_⟩
  intro z hz p c
  have old (u : Nat) (hu : u < d) : x u (-1) = true :=
    (Stripe.first_end hx h).1 u (by omega) hu
  have ctr : Agree x z d := fun t ht => c t (by omega)
  have inputs (u : Nat) (a : d-9 ≤ u) (b : u < d-9+8) : z u (-1) = true :=
    ((front hx hz p ctr u (by omega)).1 (-1) (by omega) (by omega)).symm.trans (old u (by omega))
  have sx := (Stripe.shield hx (-1) (d-9) (fun u _ b => old u (by omega))).2
  have sz := (Stripe.shield hz (-1) (d-9) inputs).2
  rw [show d-9+9=d by omega,show (-1:Int)+2=1 by decide] at sx sz
  exact (digit_iff hx hz p c).mpr (by simp [gate,sx,sz])

end Visibility

end

section

/-!
# From a branch, or a tree of branches, to different centre futures

For each pair only one of the two rows needs to see the first departure.
The reference, depth and side with a visible arrival may change per pair.
-/
namespace Families
open Recurrent Visibility

def Apart (a b : Film) : Prop :=
  ∃ d, Departure (west a) (west b) d ∧ (Visible a d ∨ Visible b d)

def Batch (x : Film) (ages : List Nat) : Prop :=
  ages.Pairwise (fun i j => Apart (shift x i) (shift x j))

def Period (x : Film) (T P : Nat) := ∀ t ≥ T, x (t+P) 0 = x t 0

def phase (T P t : Nat) := if t < T then t else T + (t-T)%P

variable {x a b : Film} {T P d e : Nat} {R : Word}

theorem apart_differs (ha : IsR30 a) (hb : IsR30 b) (s : Apart a b) :
    ¬ (∀ t, a t 0 = b t 0) := by
  rintro eq
  obtain ⟨j,⟨p,n⟩,v|v⟩ := s
  · exact n (v b hb p (fun t _ => eq t))
  · exact n (v a ha (fun i hi => (p i hi).symm) (fun t _ => (eq t).symm)).symm

theorem earlier (u : Departure (west a) R d) (v : Prefix (west b) R (d+1)) :
    Departure (west a) (west b) d := by
  refine ⟨fun j hj => (u.1 j hj).trans (v j (by omega)).symm,?_⟩
  exact fun h => u.2 (h.trans (v d (by omega)))

/-- A row at the deeper departure may see the split even if the shallower
row itself does not. -/
theorem chain (u : Departure (west a) R d) (v : Departure (west b) R e)
    (h : d < e) (vis : Visible a d ∨ Visible b d) : Apart a b :=
  ⟨d,earlier u (fun j hj => v.1 j (by omega)), vis⟩

theorem periodic_move (per : Period x T P) (s : Nat) (hs : T ≤ s) (n : Nat) :
    x (s+P*n) 0 = x s 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,per _ (by omega),ih]

theorem equal_mod (per : Period x T P) {s t : Nat} (hs : T ≤ s) (ht : T ≤ t)
    (eq : s % P = t % P) (j : Nat) : shift x s j 0 = shift x t j 0 := by
  have a := Nat.mod_add_div s P
  have b := Nat.mod_add_div t P
  unfold shift
  rw [← periodic_move per (s+j) (by omega) (t/P), ← periodic_move per (t+j) (by omega) (s/P)]
  apply congrArg (fun t => x t 0)
  omega

theorem phase_eq (per : Period x T P) (s j : Nat) :
    shift x s j 0 = shift x (phase T P s) j 0 := by
  unfold phase shift
  split
  · rfl
  · have v := Nat.mod_add_div (s-T) P
    rw [← periodic_move per (T+(s-T)%P+j) (by omega) ((s-T)/P)]
    apply congrArg (fun t => x t 0)
    omega

/-- No restriction on how many different references are used. -/
theorem batch_bound (hx : IsR30 x) (hp : 0 < P) (per : Period x T P)
    {ages : List Nat} (cert : Batch x ages) : ages.length ≤ T+P := by
  have distinct : (ages.map (phase T P)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ cert
    intro i j s eq
    apply apart_differs (shift_rule hx i) (shift_rule hx j) s
    intro k
    rw [phase_eq per i k,phase_eq per j k,eq]
  have h := distinct.length_le_of_subset (l₂:=List.range (T+P)) (by
    intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    apply List.mem_range.mpr
    have m := Nat.mod_lt (i-T) hp
    unfold phase
    split <;> omega)
  simpa using h

theorem many_batches (hx : IsR30 x) (many : ∀ n, ∃ ages, n < ages.length ∧ Batch x ages)
    (t p : Nat) (hp : 0 < p) : ¬ Period x t p := by
  intro per
  obtain ⟨l,h,v⟩ := many (t+p)
  exact Nat.not_lt_of_le (batch_bound hx hp per v) h

/-- A fresh reference may be chosen for each finite family. -/
theorem many_references (hx : IsR30 x)
    (many : ∀ n : Nat, ∃ (r : Word) (t w : Nat → Nat),
      (∀ i < n, Departure (west (shift x (t i))) r (w i) ∧ Visible (shift x (t i)) (w i)) ∧
      ∀ i j, i < j → j < n → w i < w j)
    (T P : Nat) (hp : 0 < P) : ¬ Period x T P := by
  apply many_batches hx _ T P hp
  intro n
  obtain ⟨r,t,w,v,g⟩ := many (n+1)
  refine ⟨(List.range (n+1)).map t,by simp,?_⟩
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro i j hi hj lt
  have a := v i (List.mem_range.mp hi)
  have b := v j (List.mem_range.mp hj)
  exact chain a.1 b.1 (g i j lt (List.mem_range.mp hj)) (Or.inl a.2)

/-- In the same phase of an eventual period, any split is necessarily
invisible on BOTH sides. The earlier gate histories coincide and the two
white arrivals use opposite east neighbours. -/
theorem hidden_split (ha : IsR30 a) (hb : IsR30 b) (eq : ∀ t, a t 0 = b t 0)
    (u : Departure (west a) (west b) d) :
    ¬ Visible a d ∧ ¬ Visible b d ∧ Prefix (gate a) (gate b) d ∧
    a d 0 = false ∧ b d 0 = false ∧ a d 1 ≠ b d 1 := by
  have n : ¬ (Visible a d ∨ Visible b d) :=
    fun v => apart_differs ha hb ⟨d,u,v⟩ eq
  have g := mt (digit_iff ha hb u.1 (fun t _ => eq t)).mpr u.2
  refine ⟨fun v => n (Or.inl v),fun v => n (Or.inr v),
          (prefix_iff ha hb (fun t _ => eq t)).mp u.1,?_⟩
  have z := eq d
  unfold gate at g
  cases h : a d 0 <;> simp_all

/-- One fixed reference suffices under the simpler hypothesis of unbounded
visible depths. No recurrence at any particular depth is required. -/
theorem one_reference (hx : IsR30 x)
    (h : ∀ n, ∃ d ≥ n, ∃ t, Departure (west (shift x t)) R d ∧ Visible (shift x t) d)
    (T P : Nat) (hp : 0 < P) : ¬ Period x T P := by
  let w (n : Nat) := Classical.choose (h n)
  have spec (n : Nat) := Classical.choose_spec (h n)
  let t (n : Nat) := Classical.choose (spec n).2
  let next (n : Nat) := w n + 1
  let idx : Nat → Nat := Nat.rec 0 (fun _ z => next z)
  have step (i : Nat) : w (idx i) < w (idx (i+1)) := by
    have a : next (idx i) ≤ w (next (idx i)) := (spec _).1
    exact a
  apply many_references hx _ T P hp
  intro n
  refine ⟨R,fun i => t (idx i),fun i => w (idx i),fun i _ =>
    Classical.choose_spec (spec (idx i)).2,?_⟩
  intro i j lt _
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i=j
    · subst i; exact step j
    exact Nat.lt_trans (ih (by omega) (by omega)) (step j)

end Families

end

section

/-!
# The centre word after an alternating west

Read K alternating cells from −1 outwards, black first. Forget the initial
centre and the entire east. When K ≥ 7m+2, the next 4m−1 western cells
select the centre word of that length after tick K by a prefix-preserving
bijection. The proof uses the moving end of the black shield.
-/
namespace Stripe

variable {x y : Film} {K h m : Nat}

private theorem moving (hx : IsR30 x) (a : Prefix x K) :
    ∀ q t : Nat, 9*q ≤ t → t < K+2*q → x t (-1+2*(q:Int)) = true := by
  intro q
  induction q with
  | zero => exact fun t _ ht => pinned hx a t ht
  | succ q ih =>
    intro t ht hu
    have s := (shield hx (-1+2*(q:Int)) (t-9)
      (fun u l r => ih u (by omega) (by omega))).2
    rwa [show t-9+9=t by omega, show -1+2*(q:Int)+2 = -1+2*(↑(q+1):Int) by omega] at s

/-- Both the diagonal bit and its OR with the bit ahead are known. -/
theorem diagonal (hx : IsR30 x) (a : Prefix x K) (wide : 7*m+2 ≤ K)
    (n : Nat) (hn : n < 2*m) :
    x (K+n) n = decide (n%2 = 1) ∧ (x (K+n) n || x (K+n) (n+1)) = true := by
  by_cases p : n%2 = 1
  · have s := moving hx a (n/2+1) (K+n) (by omega) (by omega)
    rw [show -1+2*(↑(n/2+1):Int) = n by omega] at s
    simp [p,s]
  · have s := shield hx (-1+2*(↑(n/2):Int)) (K+n-9)
      (fun u l r => moving hx a (n/2) u (by omega) (by omega))
    rw [show K+n-9+9=K+n by omega,show -1+2*(↑(n/2):Int)+1=n by omega,
        show -1+2*(↑(n/2):Int)+2=n+1 by omega,
        moving hx a (n/2) _ (by omega) (by omega)] at s
    simp [p,s.1,s.2]

/-- On the moving edge the open OR erases the still unknown input on its right. -/
theorem inside (hx : IsR30 x) (hy : IsR30 y) (a : Prefix x K) (b : Prefix y K)
    (wide : 7*m+2 ≤ K)
    (p : ∀ j : Nat, j < K+h → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int))) :
    ∀ n : Nat, ∀ i : Int, -(h:Int)+n ≤ i → i ≤ n → i+n < 4*(m:Int) →
        x (K+n) i = y (K+n) i := by
  intro n
  induction n with
  | zero =>
    intro i lo hi cap
    by_cases v : i = 0
    · subst i
      exact (diagonal hx a wide 0 (by omega)).1.trans (diagonal hy b wide 0 (by omega)).1.symm
    have u := west_same hx hy a b p (-i-1).toNat (by omega)
    rwa [show -1-(↑(-i-1).toNat:Int)=i by omega] at u
  | succ n ih =>
    intro i lo hi cap
    by_cases v : i = ↑(n+1)
    · subst i
      exact (diagonal hx a wide _ (by omega)).1.trans (diagonal hy b wide _ (by omega)).1.symm
    rw [← Nat.add_assoc,isR30_iff.1 hx,isR30_iff.1 hy,ih (i-1) (by omega) (by omega) (by omega)]
    by_cases u : i = n
    · subst i
      rw [(diagonal hx a wide n (by omega)).2,(diagonal hy b wide n (by omega)).2]
    rw [ih i (by omega) (by omega) (by omega), ih (i+1) (by omega) (by omega) (by omega)]

/-- Two extensions first differing at the next digit give opposite outputs
at precisely that step, even if the two eastern halves are unrelated. -/
theorem read_next (hx : IsR30 x) (hy : IsR30 y) (a : Prefix x K) (b : Prefix y K)
    (wide : 7*m+2 ≤ K) (short : h+1 < 4*m)
    (p : ∀ j : Nat, j < K+h → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int))) :
    (∀ n ≤ h, x (K+n) 0 = y (K+n) 0) ∧
    (x (K+h+1) 0 = y (K+h+1) 0 ↔ x 0 (-1-↑(K+h)) = y 0 (-1-↑(K+h))) := by
  have s := inside hx hy a b wide p
  refine ⟨fun n hn => s n 0 (by omega) (by omega) (by omega),?_⟩
  constructor
  · intro eq
    have move : ∀ n ≤ h, x (K+n) (-(h:Int)+n-1) = y (K+n) (-(h:Int)+n-1) →
        x K (-1-(h:Int)) = y K (-1-(h:Int)) := by
      intro n
      induction n with
      | zero => intro _; rw [show -(h:Int)+↑(0:Nat)-1 = -1-h by omega]; exact id
      | succ n ih =>
        intro hn e
        apply ih (by omega)
        rw [show -(h:Int)+↑(n+1)-1 = -(h:Int)+n by omega, ← Nat.add_assoc,isR30_iff.1 hx,isR30_iff.1 hy,
            s n (-(h:Int)+n) (by omega) (by omega) (by omega),
            s n (-(h:Int)+n+1) (by omega) (by omega) (by omega)] at e
        exact Bool.xor_left_inj.mp e
    have g : (x (K+h) 0 || x (K+h) 1) = (y (K+h) 0 || y (K+h) 1) := by
      by_cases v : h = 0
      · subst h
        exact (diagonal hx a wide 0 (by omega)).2.trans (diagonal hy b wide 0 (by omega)).2.symm
      rw [s h 0 (by omega) (by omega) (by omega),s h 1 (by omega) (by omega) (by omega)]
    rw [isR30_iff.1 hx,isR30_iff.1 hy,show (0:Int)+1=1 by decide,g] at eq
    have endpt := move h (by omega)
    rw [show -(h:Int)+h-1 = 0-1 by omega] at endpt
    exact Classical.byContradiction fun e => west_diff hx hy a b p e (endpt (Bool.xor_left_inj.mp eq))
  · intro e
    have u : ∀ j : Nat, j < K+(h+1) → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int)) := by
      intro j hj
      by_cases v : j < K+h
      · exact p j v
      rwa [show j=K+h by omega]
    rw [Nat.add_assoc]
    exact inside hx hy a b wide u (h+1) 0 (by omega) (by omega) (by omega)

/-- Every fork in the indicated interval is visible, on either side. -/
theorem read_visible (hx : IsR30 x) (a : Prefix x K) (wide : 7*m+2 ≤ K)
    (short : h+1 < 4*m) : Visibility.Visible x (K+h) := by
  intro y hy p c
  have agree : ∀ j : Nat, j < K+h → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int)) := by
    intro j hj
    rw [show -1-(j:Int) = -↑j-1 by omega]
    exact p _ hj
  have b : Prefix y K := fun j hj => (agree j (by omega)).symm.trans (a j hj)
  have z := (read_next hx hy a b wide short agree).2.mp (c _ (by omega))
  unfold Visibility.west
  rwa [show -(↑(K+h):Int)-1 = -1-↑(K+h) by omega]

def grow (r : Int → Bool) : Film
  | 0 => r
  | t+1 => fun i => grow r t (i-1) ^^ (grow r t i || grow r t (i+1))

/-- All requested output words occur for arbitrary rows. Additional bits outside
the prescribed western window, including the initial centre, can be chosen freely. -/
theorem prescribe (wide : 7*m+2 ≤ K) (short : h < 4*m)
    (r : Int → Bool) (goal : Nat → Bool) :
    ∃ x, IsR30 x ∧ Prefix x K ∧
      (∀ i : Int, i < -↑(K+h) ∨ 0 ≤ i → x 0 i = r i) ∧
      ∀ n < h, x (K+n+1) 0 = goal n := by
  induction h with
  | zero =>
    refine ⟨grow (fun i => if -↑K ≤ i ∧ i < 0 then stripe (-i-1).toNat else r i),
      fun _ _ => rfl,?_,?_,by simp⟩
    · intro j hj
      simp only [grow,ite_eq_left (show -↑K ≤ -1-(j:Int) ∧ -1-(j:Int) < 0 by omega),
        show (-(-1-(j:Int))-1).toNat = j by omega]
    · intro i hi
      simp only [grow,ite_eq_right (show ¬ (-↑K ≤ i ∧ i < 0) by omega)]
  | succ h ih =>
    obtain ⟨x,hx,a,out,u⟩ := ih (by omega)
    by_cases eq : x (K+h+1) 0 = goal h
    · refine ⟨x,hx,a,fun i hi => out i (by omega),?_⟩
      intro n hn
      by_cases e : n = h
      · exact e ▸ eq
      exact u n (by omega)
    let y := grow (fun i => if i = -1-↑(K+h) then !x 0 i else x 0 i)
    have hy : IsR30 y := fun _ _ => rfl
    have same (i : Int) (hi : i ≠ -1-↑(K+h)) : y 0 i = x 0 i := by simp only [y,grow,ite_eq_right hi]
    have b : Prefix y K := fun j hj => (same _ (by omega)).trans (a j hj)
    have test := read_next hx hy a b wide short (fun j hj => (same _ (by omega)).symm)
    refine ⟨y,hy,b,fun i hi => (same i (by omega)).trans (out i (by omega)),?_⟩
    intro n hn
    by_cases e : n = h
    · subst n
      have diff := mt test.2.mp (by simp [y,grow])
      exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → c = b) _ _ _ eq diff
    rw [Nat.add_assoc,← test.1 (n+1) (by omega),← Nat.add_assoc,u n (by omega)]

end Stripe

end

section

/-!
# The same western code returns when the alternating part grows

For h positive the code on h letters repeats after 2^h additional
alternating digits. This is an upper period, not a least period.
-/
namespace Stripe

private def Return (h p : Nat) : Prop :=
  ∀ {x : Film} {K : Nat}, IsR30 x → 2 ≤ K → Prefix x (K+p) →
    ∀ j : Nat, j < K+h → x p (-1-(j:Int)) = x 0 (-1-↑(p+j))

private theorem once : Return 1 2 := by
  intro x K hx hk a j hj
  by_cases v : j < K
  · rw [stripe_at hx a 2 j (by omega),a _ (by omega)]
    unfold stripe
    grind
  rw [show j=K by omega]
  have along (t : Nat) (ht : t < 2) :
      x (t+1) (-1-↑(K+1-t)) = !x t (-1-↑(K+2-t)) := by
    rw [isR30_iff.1 hx, show -1-↑(K+1-t)-(1:Int) = -1-↑(K+2-t) by omega,
        show -1-↑(K+1-t)+(1:Int) = -1-↑(K-t) by omega,
        stripe_at hx a t (K+1-t) (by omega),stripe_at hx a t (K-t) (by omega)]
    have u : (stripe (K+1-t) || stripe (K-t)) = true := by unfold stripe; grind
    rw [u,Bool.xor_true]
  have s := along 1 (by decide)
  have v0 := along 0 (by decide)
  rw [show K+2-1=K+1-0 by omega,show (1:Nat)=0+1 by omega,v0] at s
  simpa [Nat.add_comm 2 K] using s

/-- A repeat of the inner digits gives the same flip on the next digit.
Two copies of that flip cancel. -/
private theorem twice {h p : Nat} (e : p%2 = 0) (r : Return h p) : Return (h+1) (p+p) := by
  intro x K hx hk a j hj
  rw [← Nat.add_assoc] at a
  let u : Film := fun t i => x t (i-p)
  let v : Film := fun t i => x (p+t) i
  have hu : IsR30 u := by
    intro t i
    unfold u
    rw [hx,show i-p-1=i-1-p by omega, show i-p+1=i+1-p by omega]
  have hv : IsR30 v := fun t i => hx (p+t) i
  have b : Prefix u p := by
    intro i hi
    unfold u
    rw [show -1-(i:Int)-↑p = -1-↑(p+i) by omega,a _ (by omega)]
    unfold stripe
    grind
  have c : Prefix v p := by
    intro i hi
    exact stripe_at hx a p i (by omega)
  have f := r hx (K:=K+p) (by omega) a
  have g : ∀ i : Nat, i < p+j → u 0 (-1-(i:Int)) = v 0 (-1-(i:Int)) := by
    intro i hi
    unfold u v
    rw [show -1-(i:Int)-↑p = -1-↑(p+i) by omega, Nat.add_zero, f i (by omega)]
  have iff : u p (-1-(j:Int)) = v p (-1-(j:Int)) ↔
      u 0 (-1-↑(p+j)) = v 0 (-1-↑(p+j)) := by
    constructor
    · exact fun w => Classical.byContradiction fun n => west_diff hu hv b c g n w
    · intro same
      have t : ∀ i : Nat, i < p+(j+1) → u 0 (-1-(i:Int)) = v 0 (-1-(i:Int)) := by
        intro i hi
        by_cases z : i < p+j
        · exact g i z
        rwa [show i=p+j by omega]
      exact west_same hu hv b c t j (by omega)
  unfold u v at iff
  rw [show -1-(j:Int)-↑p = -1-↑(p+j) by omega,
      show -1-↑(p+j)-(p:Int) = -1-↑(p+p+j) by omega,Nat.add_zero] at iff
  exact (by decide : ∀ a b c : Bool, (a=b ↔ c=a) → b=c) _ _ _ iff

private theorem returns (h : Nat) : Return (h+1) (2^(h+1)) := by
  induction h with
  | zero => exact once
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    exact twice (by rw [Nat.pow_succ]; omega) ih

/-- The output code at length K repeats at length K+2^h for h letters.
No relation between the two right halves, pins or farther west is needed. -/
theorem code_repeats {x y : Film} {K m h : Nat} (hx : IsR30 x) (hy : IsR30 y)
    (a : Prefix x K) (b : Prefix y (K+2^h)) (wide : 7*m+2 ≤ K) (short : h < 4*m)
    (same : ∀ j : Nat, j < h → x 0 (-1-↑(K+j)) = y 0 (-1-↑(K+2^h+j))) :
    ∀ j : Nat, j < h → x (K+j+1) 0 = y (K+2^h+j+1) 0 := by
  cases h with
  | zero => simp
  | succ n =>
    let p := 2^(n+1)
    let z : Film := fun t i => y (p+t) i
    have hz : IsR30 z := fun t i => hy (p+t) i
    have c : Prefix z K := fun i hi => stripe_at hy b p i (by omega)
    have r : Return (n+1) p := returns n
    have near : ∀ i : Nat, i < K+(n+1) → x 0 (-1-(i:Int)) = z 0 (-1-(i:Int)) := by
      intro i hi
      by_cases l : i < K
      · exact (a i l).trans (c i l).symm
      have s := same (i-K) (by omega)
      rw [show K+(i-K)=i by omega, show K+2^(n+1)+(i-K)=p+i by unfold p; omega] at s
      exact s.trans (r hy (K:=K) (by omega) b i hi).symm
    intro j hj
    have eq := inside hx hz a c wide near (j+1) 0 (by omega) (by omega) (by omega)
    unfold z at eq
    rwa [← Nat.add_assoc,show p+(K+j+1)=K+2^(n+1)+j+1 by unfold p; omega] at eq

/-- A representative row for each of the eight extensions. -/
private def sample (a b c : Bool) : Film :=
  grow fun i => if -9 ≤ i ∧ i < 0 then stripe (-i-1).toNat else
    if i = -10 then a else if i = -11 then b else if i = -12 then c else false

private theorem eight_codes : ∀ a b c : Bool,
    sample a b c 10 0 = a ∧ sample a b c 11 0 = (a == b) ∧ sample a b c 12 0 = (a ^^ c) := by
  decide +kernel

/-- At K=9 the three-letter permutation is affine over the two-element field. -/
theorem three_bits {x : Film} (hx : IsR30 x) (p : Prefix x 9) :
    x 10 0 = x 0 (-10) ∧ x 11 0 = (x 0 (-10) == x 0 (-11)) ∧
      x 12 0 = (x 0 (-10) ^^ x 0 (-12)) := by
  let y := sample (x 0 (-10)) (x 0 (-11)) (x 0 (-12))
  have hy : IsR30 y := fun _ _ => rfl
  have q : Prefix y 9 := by
    intro j hj
    simp only [y,sample,grow,ite_eq_left (show -9 ≤ -1-(j:Int) ∧ -1-(j:Int) < 0 by omega),
      show (-(-1-(j:Int))-1).toNat = j by omega]
  have w : ∀ j : Nat, j < 9+3 → x 0 (-1-(j:Int)) = y 0 (-1-(j:Int)) := by
    intro j hj
    by_cases l : j < 9
    · exact (p _ l).trans (q _ l).symm
    obtain rfl | rfl | rfl : j=9 ∨ j=10 ∨ j=11 := by omega
    all_goals rfl
  have f (n : Nat) (hn : n ≤ 3) : x (9+n) 0 = y (9+n) 0 :=
    inside (m:=1) hx hy p q (by decide) w n 0 (by omega) (by omega) (by omega)
  have r := eight_codes (x 0 (-10)) (x 0 (-11)) (x 0 (-12))
  exact ⟨(f 1 (by decide)).trans r.1,(f 2 (by decide)).trans r.2.1,
    (f 3 (by decide)).trans r.2.2⟩

end Stripe

end

section

/-!
# Splits along one western word beside an alternating pin

Depth d denotes site −(d+1). Given an alternating pin, a first difference at
depth d must coincide with a first difference of the eastern gate at a white
tick d. A prefix tree of possible western words therefore inherits the
branching restrictions of the nine-pair kick grammar.

The input Legal is the gap constraint of Rule30PeriodTwoWidth13, allowing
an arbitrary starting phase. See Rule30UniformEntry.gate_words and nine_pairs
for the external justification from white sample 35. No kit import is needed
for the conditional result below.
-/

namespace GapBudget

/-- First coordinate 0 before the first kick, 1 after the first kick and
otherwise the previous gap. Second coordinate counts trailing non-kicks. -/
abbrev State := Fin 6 × Fin 5

def allowed (q : State) (b : Bool) : Bool :=
  if !b then q.2.val < 4
  else
    let gap := q.2.val + 1
    if q.1.val = 0 then true
    else if q.1.val = 1 then 2 ≤ gap
    else [(2,2),(2,4),(2,5),(3,3),(3,5),(4,5),(5,2),(5,3),(5,5)].contains
      (q.1.val, gap)

def move (q : State) (b : Bool) : State :=
  if b then (if q.1.val = 0 then 1 else ⟨q.2.val+1, by omega⟩, 0)
  else (q.1, ⟨(q.2.val+1)%5, by omega⟩)

def walk (g : Row) : Nat → State
  | 0 => (0,0)
  | i+1 => move (walk g i) (g i)

def Legal (g : Row) := ∀ i, allowed (walk g i) (g i) = true

def choice (q : State) := allowed q false && allowed q true
def twoBack (q : State) := q.1.val != 0 && q.2.val == 1

/-- Rows indexed by previous gap, columns by trailing non-kicks. -/
def credit (q : State) : Nat :=
  [[17,15,13,11,9], [8,10,7,5,3], [4,6,3,5,3], [0,2,3,1,3],
    [2,4,5,7,9], [4,6,3,1,3]][q.1.val]![q.2.val]!

private theorem local_bound : ∀ p : Fin 6, ∀ d : Fin 5, ∀ b : Bool,
    allowed (p,d) b = true →
    4 * (choice (p,d)).toNat + (twoBack (p,d) ^^ b).toNat +
      credit (move (p,d) b) ≤ 2 + credit (p,d) := by decide +kernel

private theorem history : ∀ p : Fin 6, ∀ d : Fin 5, ∀ a b : Bool,
    allowed (p,d) a = true → allowed (move (p,d) a) b = true →
      twoBack (move (move (p,d) a) b) = a := by decide +kernel

def count (b : Row) (n : Nat) := ((List.range n).filter b).length

private theorem add_one (b : Row) (n : Nat) :
    count b (n+1) = count b n + (b n).toNat := by
  unfold count
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : b n <;> simp [h]

def defects (g : Row) (m : Nat) := count (fun j => g j ^^ g (j+2)) (m-2)

/-- Each possible split spends four units. Each lag-two mismatch spends one.
There are two units per sample, plus the credit at the first sample. -/
theorem gate_block (g : Row) (hg : Legal g) (a m : Nat) :
    4 * count (fun i => choice (walk g (a+i))) m + defects (fun i => g (a+i)) m +
      credit (walk g (a+m)) ≤ 2*m + credit (walk g a) := by
  induction m with
  | zero => simp [count,defects]
  | succ m ih =>
    have h := local_bound (walk g (a+m)).1 (walk g (a+m)).2 (g (a+m)) (hg (a+m))
    have d : defects (fun i => g (a+i)) (m+1) ≤ defects (fun i => g (a+i)) m +
        (twoBack (walk g (a+m)) ^^ g (a+m)).toNat := by
      unfold defects
      by_cases lo : m < 2
      · rw [show m+1-2=0 by omega, show m-2=0 by omega]
        omega
      obtain ⟨j,rfl⟩ : ∃ j, m=j+2 := ⟨m-2,by omega⟩
      rw [show j+2+1-2=j+1 by omega,show j+2-2=j by omega,add_one]
      have past : twoBack (walk g (a+(j+2))) = g (a+j) :=
        history (walk g (a+j)).1 (walk g (a+j)).2 (g (a+j)) (g (a+j+1)) (hg _) (hg _)
      rw [past]
      exact Nat.le_refl _
    rw [add_one, ← Nat.add_assoc,walk]
    change 4 * (choice (walk g (a+m))).toNat +
      (twoBack (walk g (a+m)) ^^ g (a+m)).toNat +
      credit (move (walk g (a+m)) (g (a+m))) ≤ 2 + credit (walk g (a+m)) at h
    omega

theorem gate_budget (g : Row) (hg : Legal g) (m : Nat) :
    4 * count (fun i => choice (walk g i)) m + defects g m + credit (walk g m)
      ≤ 2*m + 17 := by
  have h := gate_block g hg 0 m
  rw [show credit (walk g 0) = 17 by rfl] at h
  simpa using h

private theorem walk_agrees (g h : Row) (m : Nat)
    (eq : ∀ i < m, g i = h i) : walk g m = walk h m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [walk,walk,ih (fun i hi => eq i (by omega)),eq m (by omega)]

theorem gate_split {g h : Row} {i : Nat} (ag : Legal g) (ah : Legal h)
    (eq : ∀ j < i, g j = h j) (ne : g i ≠ h i) : choice (walk g i) = true := by
  have a := ag i
  have b := ah i
  rw [← walk_agrees g h i eq] at b
  unfold choice
  cases u : g i <;> cases v : h i <;> simp_all

/-- The first difference of the two western words occurs at site −(d+1). -/
def FirstWest (x y : Film) (d : Nat) : Prop :=
  (∀ j : Nat, j < d → x 0 (-(j:Int)-1) = y 0 (-(j:Int)-1)) ∧
  x 0 (-(d:Int)-1) ≠ y 0 (-(d:Int)-1)

private theorem xor_eq (a b c : Bool) : ((a ^^ c) = (b ^^ c)) ↔ a = b := by
  cases c <;> simp

private theorem west_ray {x y : Film} {d : Nat} (rx : IsR30 x) (ry : IsR30 y)
    (pin : ∀ t, x t 0 = y t 0) (w : FirstWest x y d) :
    ∀ t j : Nat, t+j ≤ d →
    (x t (-(j:Int)-1) = y t (-(j:Int)-1) ↔ t+j < d) := by
  intro t
  induction t with
  | zero =>
    intro j hj
    by_cases ht : j < d
    · exact ⟨fun _ => by omega, fun _ => w.1 j ht⟩
    · have hjd : j = d := by omega
      subst j
      simp [w.2]
  | succ t ih =>
    intro j hj
    have right : x t (-(j:Int)-1+1) = y t (-(j:Int)-1+1) := by
      by_cases h : j = 0
      · subst j; exact pin t
      rw [show -(j:Int)-1+1 = -((↑(j-1)):Int)-1 by omega]
      exact (ih _ (by omega)).mpr (by omega)
    rw [isR30_iff.1 rx, isR30_iff.1 ry, right, (ih j (by omega)).mpr (by omega), xor_eq,
        show -(j:Int)-1-1 = -((↑(j+1)):Int)-1 by omega, ih (j+1) (by omega)]
    omega

/-- Phase e gives the offset of the first white tick. -/
def Alt (x : Film) (e : Fin 2) :=
  ∀ t : Nat, x t 0 = decide (t % 2 ≠ e.val)

def gate (x : Film) (e : Fin 2) (i : Nat) := x (2*i+e.val) 1

def Admissible (x : Film) (e : Fin 2) := IsR30 x ∧ Alt x e ∧ Legal (gate x e)

def Fork (x : Film) (e : Fin 2) (d : Nat) :=
  ∃ y : Film, Admissible y e ∧ FirstWest x y d

private theorem masks (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) :
    a = c ↔ b = d := by cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- A fork at western depth d is possible only on a white tick where both
continuations of the eastern gate are legal under the nine-pair grammar. -/
theorem fork_implies_choice {x : Film} {e : Fin 2} {d : Nat}
    (ax : Admissible x e) (f : Fork x e d) :
    d % 2 = e.val ∧ choice (walk (gate x e) (d/2)) = true := by
  obtain ⟨y,ay,w⟩ := f
  have pin (t : Nat) : x t 0 = y t 0 := by rw [ax.2.1, ay.2.1]
  have atPin (t : Nat) (ht : t ≤ d) :
      ((x t 0 || x t 1) = (y t 0 || y t 1)) ↔ t < d := by
    have a := pin (t+1)
    rw [ax.1 t 0, ay.1 t 0] at a
    exact (masks _ _ _ _ a).symm.trans (west_ray ax.1 ay.1 pin w t 0 ht)
  have ph : d % 2 = e.val := by
    by_cases h : d % 2 = e.val
    · exact h
    have u := atPin d (by omega)
    simp [ax.2.1 d,ay.2.1 d,h] at u
  have gateTest (i : Nat) (hi : 2*i+e.val ≤ d) :
      (gate x e i = gate y e i) ↔ 2*i + e.val < d := by
    have r : (2*i + e.val)%2=e.val := by omega
    have a := atPin (2*i+e.val) hi
    simpa [gate,ax.2.1 (2*i+e.val),ay.2.1 (2*i+e.val),r] using a
  refine ⟨ph,gate_split ax.2.2 ay.2.2 (fun i hi =>
    (gateTest i (by omega)).mpr (by omega)) ?_⟩
  rw [Ne,gateTest (d/2) (by omega)]
  omega

/-- B can record any subset of witnessed branch depths. The count is the
length of the finite list of distinct flagged depths below the horizon. -/
theorem west_block {x : Film} {e : Fin 2} (ax : Admissible x e)
    (B : Row) (s m : Nat) (hb : ∀ d < 2*m, B d = true → Fork x e (2*s+d)) :
    4 * count B (2*m) + defects (fun i => gate x e (s+i)) m ≤ 2*m + credit (walk (gate x e) s) := by
  have sub : count B (2*m) ≤ count (fun i => choice (walk (gate x e) (s+i))) m := by
    induction m with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
      have before := ih (fun d hd => hb d (by omega))
      have single : (B (2*m)).toNat + (B (2*m+1)).toNat ≤
          (choice (walk (gate x e) (s+m))).toNat := by
        have a (j : Nat) (h : j<2) (on : B (2*m+j)=true) :
            j = e.val ∧ choice (walk (gate x e) (s+m)) = true := by
          have z := fork_implies_choice ax (hb _ (by omega) on)
          rwa [show (2*s+(2*m+j))%2=j by omega, show (2*s+(2*m+j))/2=s+m by omega] at z
        cases he : B (2*m) <;> cases ho : B (2*m+1)
        · simp
        · simp [(a 1 (by decide) ho).2]
        · simp [(a 0 (by decide) he).2]
        · have := (a 0 (by decide) he).1
          have := (a 1 (by decide) ho).1
          omega
      rw [show 2*(m+1)=2*m+1+1 by omega,add_one,add_one,add_one]
      omega
  have h := gate_block (gate x e) ax.2.2 s m
  omega

theorem west_budget {x : Film} {e : Fin 2} (ax : Admissible x e)
    (B : Row) (m : Nat) (hb : ∀ d < 2*m, B d = true → Fork x e d) :
    4 * count B (2*m) + defects (gate x e) m ≤ 2*m + 17 := by
  have h := west_block ax B 0 m (by simpa using hb)
  rw [show credit (walk (gate x e) 0) = 17 by rfl] at h
  simpa using h

private theorem at_black {x : Film} {e : Fin 2} (ax : Admissible x e)
    (t : Nat) (h : t%2 ≠ e.val) : x t (-1) = true := by
  have hit := ax.1 t 0
  rw [ax.2.1 (t+1), ax.2.1 t, decide_eq_true h,
    decide_eq_false (show ¬(t+1)%2 ≠ e.val by omega)] at hit
  change false = (x t (-1) ^^ (true || x t 1)) at hit
  cases q : x t (-1) <;> simp_all

private theorem at_white {x : Film} {e : Fin 2} (ax : Admissible x e)
    (t : Nat) (h : t%2 = e.val) (a : x t (-1) = true) : x t 1 = false := by
  have hit := ax.1 t 0
  rw [ax.2.1 (t+1), ax.2.1 t, decide_eq_false (show ¬t%2 ≠ e.val by omega),
    decide_eq_true (show (t+1)%2 ≠ e.val by omega)] at hit
  change true = (x t (-1) ^^ (false || x t 1)) at hit
  rw [a] at hit
  simpa using hit

private theorem pinch {x : Film} {e : Fin 2} (ax : Admissible x e) (t : Nat) :
    (x t (-1) || x t 0) = x t (-1) := by
  rw [ax.2.1 t]
  by_cases h : t%2=e.val
  · simp [h]
  simp [at_black ax t h]

private theorem early_gate {g : Row} (l : Legal g)
    (a : ∀ i < 5, g i = false) : False := by
  have h := l 4
  rw [walk_agrees g (fun _ => false) 4 (fun i hi => a i (by omega)), a 4 (by decide)] at h
  contradiction

private theorem pulse {x : Film} {e : Fin 2} (ax : Admissible x e)
    (z : e.val = 0) (a : ∀ t < 9, x t (-1) = true) : False := by
  refine early_gate ax.2.2 ?_
  intro i h
  exact at_white ax _ (by omega) (a _ (by omega))

/-- Nine western digits already determine the phase among admissible rows. -/
theorem phase_of_nine {x y : Film} {e f : Fin 2} (ax : Admissible x e) (ay : Admissible y f)
    (west : ∀ j : Nat, j < 9 → x 0 (-(j:Int)-1) = y 0 (-(j:Int)-1)) : e = f := by
  have common : ∀ t j : Nat, t+j < 9 → x t (-(j:Int)-1) = y t (-(j:Int)-1) := by
    intro t
    induction t with
    | zero => simpa using west
    | succ t ih =>
      intro j hj
      rw [ax.1,ay.1,show -(j:Int)-1-1 = -((↑(j+1)):Int)-1 by omega,
        ih (j+1) (by omega)]
      by_cases zero : j=0
      · subst j
        change (_ ^^ (x t (-1) || x t 0)) = (_ ^^ (y t (-1) || y t 0))
        rw [pinch ax,pinch ay]
        have a : x t (-1) = y t (-1) := ih 0 (by omega)
        rw [a]
      rw [ih j (by omega),show -(j:Int)-1+1 = -((↑(j-1)):Int)-1 by omega,
        ih (j-1) (by omega)]
  by_cases h : e.val=f.val
  · exact Fin.ext h
  have both (t : Nat) (ht : t<9) : x t (-1) = true ∧ y t (-1) = true := by
    have a : x t (-1) = y t (-1) := common t 0 (by omega)
    by_cases he : t%2=e.val
    · have b := at_black ay t (by omega)
      exact ⟨a.trans b,b⟩
    have b := at_black ax t he
    exact ⟨b,a.symm.trans b⟩
  by_cases hz : e.val = 0
  · exact False.elim (pulse ax hz (fun t ht => (both t ht).1))
  exact False.elim (pulse ay (by omega) (fun t ht => (both t ht).2))

/-- A reference need not be an initial state of a film. -/
def Matches (r : Row) (x : Film) (n : Nat) :=
  ∀ j : Nat, j < n → r j = x 0 (-(j:Int)-1)

def Leaves (r : Row) (d : Nat) :=
  ∃ (x : Film) (e : Fin 2), Admissible x e ∧ Matches r x d ∧ r d ≠ x 0 (-(d:Int)-1)

private theorem trim (B : Row) (n : Nat) :
    count B n ≤ count (fun d => decide (9 ≤ d) && B d) n + min 9 n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [add_one,add_one]
    by_cases h : 9 ≤ n
    · simp only [decide_eq_true h,Bool.true_and]; omega
    simp only [decide_eq_false h,Bool.false_and]
    cases B n <;> simp <;> omega

private theorem seen_kick {g : Row} (hg : Legal g) (a : Nat) (ha : 5 ≤ a) :
    (walk g a).1.val ≠ 0 := by
  have wait (i : Nat) (p : (walk g i).1.val = 0) : (walk g i).2.val = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have ok := hg i
      rw [walk] at p ⊢
      cases h : g i
      · simp [move,h] at p ⊢
        simp [allowed,h] at ok
        have := ih (by simp [p])
        omega
      simp only [move,h,↓reduceIte] at p
      split at p <;> simp at p <;> omega
  exact fun p => by have := wait a p; omega

private theorem after_kick {g : Row} (hg : Legal g) (a : Nat) (ha : 5 ≤ a) :
    credit (walk g a) ≤ 10 := by
  have bound : ∀ p : Fin 6, ∀ j : Fin 5, p.val ≠ 0 → credit (p,j) ≤ 10 := by decide +kernel
  exact bound _ _ (seen_kick hg a ha)

private theorem to_fork {x : Film} {e : Fin 2} {r : Row} {d n : Nat}
    (ax : Admissible x e) (ext : Matches r x n) (nine : 9 ≤ d) (hd : d < n)
    (leaves : Leaves r d) : Fork x e d := by
  obtain ⟨y,f,ay,p,v⟩ := leaves
  have pref (j : Nat) (hj : j < d) :
      x 0 (-(j:Int)-1) = y 0 (-(j:Int)-1) :=
    (ext j (by omega)).symm.trans (p j hj)
  have := phase_of_nine ax ay (fun j hj => pref j (by omega))
  subst f
  exact ⟨y,ay,pref,by rw [← ext d hd]; exact v⟩

/-- A kick has occurred. If there was only one, at least two zeros followed it. -/
private def pastStart (q : State) :=
  q.1.val ≠ 0 ∧ (q.1.val = 1 → 2 ≤ q.2.val)

private theorem late_state : ∀ p : Fin 6, ∀ j : Fin 5, ∀ b c : Bool,
    p.val ≠ 0 → allowed (p,j) b = true → allowed (move (p,j) b) c = true →
    pastStart (move (move (p,j) b) c) := by
  unfold pastStart
  decide +kernel

private theorem no_three_choices : ∀ p : Fin 6, ∀ j : Fin 5, ∀ b c : Bool,
    pastStart (p,j) → choice (p,j) = true → choice (move (p,j) b) = true →
    choice (move (move (p,j) b) c) = true → False := by
  unfold pastStart
  decide +kernel

theorem no_three_samples {g : Row} (hg : Legal g) {i : Nat} (hi : 7 ≤ i)
    (u : choice (walk g i) = true) (v : choice (walk g (i+1)) = true)
    (w : choice (walk g (i+2)) = true) : False := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
  have state : pastStart (walk g (j+2)) :=
    late_state (walk g j).1 (walk g j).2 (g j) (g (j+1)) (seen_kick hg j (by omega))
      (hg j) (hg (j+1))
  exact no_three_choices (walk g (j+2)).1 (walk g (j+2)).2 (g (j+2)) (g (j+3))
    state u v w

/-- Three departures and one matching row suffice. No prior choice of centre
phase is needed. Depth 14 corresponds to the earliest excluded sample, seven. -/
theorem no_three_departures {x : Film} {e : Fin 2} {r : Row} {d : Nat}
    (ax : Admissible x e) (hd : 14 ≤ d) (ext : Matches r x (d+5))
    (f0 : Leaves r d) (f1 : Leaves r (d+2)) (f2 : Leaves r (d+4)) : False := by
  have u := (fork_implies_choice ax (to_fork ax ext (by omega) (by omega) f0)).2
  have v := (fork_implies_choice ax (to_fork ax ext (by omega) (by omega) f1)).2
  have w := (fork_implies_choice ax (to_fork ax ext (by omega) (by omega) f2)).2
  rw [show (d+2)/2=d/2+1 by omega] at v
  rw [show (d+4)/2=d/2+2 by omega] at w
  exact no_three_samples ax.2.2 (by omega) u v w

/-- Local bound on [2a,2a+2m) from depth 10 onwards. B flags offsets in
the block. One deeper witness suffices, however far out the block lies. -/
theorem reference_block {x : Film} {e : Fin 2} {r : Row}
    (ax : Admissible x e) (B : Row) (a m : Nat) (ha : 5 ≤ a)
    (ext : Matches r x (2*a+2*m))
    (hb : ∀ d < 2*m, B d = true → Leaves r (2*a+d)) :
    4 * count B (2*m) + defects (fun i => gate x e (a+i)) m ≤ 2*m + 10 := by
  have h := west_block ax B a m (fun d hd on =>
    to_fork ax ext (by omega) (by omega) (hb d hd on))
  have := after_kick ax.2.2 a ha
  omega

/-- No common initial centre colour is assumed. One admissible extension at
this horizon suffices. All depths from nine on have to share its phase. -/
theorem reference_budget {x : Film} {e : Fin 2} {r : Row}
    (ax : Admissible x e) (B : Row) (m : Nat) (ext : Matches r x (2*m))
    (hb : ∀ d < 2*m, B d = true → Leaves r d) :
    4 * count B (2*m) + defects (gate x e) m ≤ 2*m + 53 := by
  have deep := west_budget ax (fun d => decide (9 ≤ d) && B d) m
  have hit : 4 * count (fun d => decide (9 ≤ d) && B d) (2*m) +
      defects (gate x e) m ≤ 2*m + 17 := by
    apply deep
    intro d hd on
    simp at on
    obtain ⟨nine,hb'⟩ := on
    exact to_fork ax ext nine hd (hb d hd hb')
  have := trim B (2*m)
  omega

/-- Uniform bound for any one reference with departures at unbounded depths.
The deeper witness supplies an extension crossing the current horizon. -/
theorem unbounded_budget {r : Row} (deep : ∀ n, ∃ d ≥ n, Leaves r d)
    (B : Row) (m : Nat) (hb : ∀ d < 2*m, B d = true → Leaves r d) :
    4 * count B (2*m) ≤ 2*m + 53 := by
  obtain ⟨d,hd,x,e,ax,p,_⟩ := deep (2*m)
  have h := reference_budget (r := r) ax B m (fun j hj => p j (by omega)) hb
  omega

end GapBudget

end

section

/-! Bridge from successive kick distances to the finite state test. -/
namespace GapBudget

def Next (g : Row) (k a : Nat) :=
  1 ≤ a ∧ g (k+a) = true ∧ ∀ i, 0 < i → i < a → g (k+i) = false

/-- Record the last kick and, when available, the previous return.
The trailing zeros start immediately after the last kick. -/
private def History (g : Row) (n : Nat) (q : State) :=
  q.2.val ≤ n ∧
  (∀ i, i < n → n ≤ i+q.2.val → g i = false) ∧
  (q.1.val ≠ 0 → ∃ k, n = k+1+q.2.val ∧ g k = true ∧
    (q.1.val ≠ 1 → ∃ j, k = j+q.1.val ∧ g j = true ∧ Next g j q.1.val))

private theorem advance {g : Row} {n : Nat} {q : State} (p : History g n q)
    (v : allowed q (g n) = true) : History g (n+1) (move q (g n)) := by
  obtain ⟨a,b,c⟩ := p
  cases eq : g n with
  | false =>
    simp [eq,allowed] at v
    simp only [History,move,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt (show q.2.val+1 < 5 by omega)]
    refine ⟨by omega,fun i hi hu => ?_,fun pos => ?_⟩
    · by_cases h : i=n
      · exact h ▸ eq
      exact b i (by omega) (by omega)
    obtain ⟨k,h,u,w⟩ := c pos
    exact ⟨k,by omega,u,w⟩
  | true =>
    simp only [History,move,ite_true]
    refine ⟨by omega,fun i hi hu => by omega,fun _ => ⟨n,by omega,eq,fun r => ?_⟩⟩
    by_cases z : q.1.val = 0
    · simp [z] at r
    simp only [ite_eq_right z]
    obtain ⟨k,h,u,_⟩ := c z
    refine ⟨k,by omega,u,by omega,?_,fun i hi hu => b _ (by omega) (by omega)⟩
    rwa [show k+(q.2.val+1) = n by omega]

theorem legal_of_pairs {g : Row}
    (quiet : ∀ i, ¬ ∀ j < 5, g (i+j) = false)
    (pairs : ∀ j a b, g j = true → Next g j a → Next g (j+a) b →
        [(2,2),(2,4),(2,5),(3,3),(3,5),(4,5),(5,2),(5,3),(5,5)].contains (a,b) = true)
    (returns : ∀ j a, g j = true → Next g j a → 2 ≤ a) : Legal g := by
  have valid (n : Nat) (q : State) (p : History g n q) : allowed q (g n) = true := by
    obtain ⟨a,b,c⟩ := p
    cases eq : g n with
    | false =>
      simp [allowed]
      apply Classical.byContradiction
      intro v
      apply quiet (n-4)
      intro j hj
      by_cases h : n-4+j=n
      · rwa [h]
      exact b _ (by omega) (by omega)
    | true =>
      by_cases z : q.1.val = 0
      · simp [allowed,z]
      obtain ⟨k,h,u,r⟩ := c z
      have nx : Next g k (q.2.val+1) := by
        refine ⟨by omega,?_,fun i hi hu => b _ (by omega) (by omega)⟩
        rwa [show k+(q.2.val+1) = n by omega]
      by_cases w : q.1.val = 1
      · simpa [allowed,w] using returns k _ u nx
      obtain ⟨j,hj,v,s⟩ := r w
      rw [hj] at nx
      simpa [allowed,z,w] using pairs j _ _ v s nx
  intro n
  apply valid
  induction n with
  | zero => simp [walk,History]
  | succ n ih => exact advance ih (valid n _ ih)

end GapBudget

end

section

/-!
# A recurrent branch is an accumulation of recurrent words

All limits are spatial. Each finite prefix occurs after every age cutoff,
possibly on a different row for each width. No topology library is needed.
-/
namespace Recurrent

def Limit (W : Nat → Word) (P : Nat → Prop) (R : Word) : Prop :=
  ∀ n A, ∃ t ≥ A, P t ∧ Prefix (W t) R n

def Often (P : Nat → Prop) := ∀ A, ∃ t ≥ A, P t

variable {W : Nat → Word} {P Q : Nat → Prop} {R : Word} {d : Nat}

theorem limit_of_often (W : Nat → Word) (h : Often P) : ∃ R, Limit W P R := by
  let U := {p : Nat → Prop // Often p}
  have pick (i : Nat) (u : U) : ∃ b : Bool, Often (fun t => u.val t ∧ W t i = b) := by
    by_cases hit : Often (fun t => u.val t ∧ W t i = true)
    · exact ⟨true,hit⟩
    unfold Often at hit
    obtain ⟨B,hb⟩ := Classical.not_forall.mp hit
    refine ⟨false,fun A => ?_⟩
    obtain ⟨t,ht,p⟩ := u.property (max A B)
    exact ⟨t,by omega,p,Bool.eq_false_iff.mpr (fun e => hb ⟨t,by omega,p,e⟩)⟩
  let b := fun i u => Classical.choose (pick i u)
  let step := fun i (u : U) =>
    (⟨fun t => u.val t ∧ W t i = b i u, Classical.choose_spec (pick i u)⟩ : U)
  let chain := Nat.rec (motive := fun _ => U) ⟨P,h⟩ step
  let r : Word := fun i => b i (chain i)
  have pre (n t : Nat) : (chain n).val t → P t ∧ Prefix (W t) r n := by
    induction n with
    | zero => exact fun p => ⟨p,fun i hi => by omega⟩
    | succ n ih =>
      intro p
      change (chain n).val t ∧ W t n = r n at p
      obtain ⟨a,v⟩ := ih p.1
      refine ⟨a,fun i hi => ?_⟩
      by_cases e : i=n
      · exact e ▸ p.2
      exact v i (by omega)
  refine ⟨r,fun n A => ?_⟩
  obtain ⟨t,ht,u⟩ := (chain n).property A
  exact ⟨t,ht,pre n t u⟩

theorem small_iff_finite_limits :
    Small W P ↔ ∃ S : List Word, ∀ R, Limit W P R → R ∈ S := by
  constructor
  · rintro ⟨S,h⟩
    refine ⟨S,fun R l => ?_⟩
    obtain ⟨n,sep⟩ := separate (R::S)
    obtain ⟨A,u⟩ := h n
    obtain ⟨t,ht,p,w⟩ := l n A
    obtain ⟨Y,y,v⟩ := u t ht p
    have eq := sep R (by simp) Y (by simp [y]) (fun j hj => (w j hj).symm.trans (v j hj))
    rwa [eq]
  rintro ⟨S,h⟩
  refine ⟨S,fun n => ?_⟩
  apply Classical.byContradiction
  intro fail
  have late : Often (fun t => P t ∧ ¬ ∃ Y ∈ S, Prefix (W t) Y n) := by
    intro A
    apply Classical.byContradiction
    intro none
    exact fail ⟨A,fun t ht p => Classical.byContradiction fun f => none ⟨t,ht,p,f⟩⟩
  obtain ⟨Y,l⟩ := limit_of_often W late
  have lim : Limit W P Y := by
    intro m A
    obtain ⟨t,ht,⟨p,_⟩,w⟩ := l m A
    exact ⟨t,ht,p,w⟩
  obtain ⟨_,_,⟨_,out⟩,w⟩ := l n 0
  exact out ⟨Y,h Y lim,w⟩

/-- An actual recurring first difference can be completed to an entire
second limit word. This does not require the reference itself to recur. -/
theorem sibling_iff :
    Often (fun t => P t ∧ Departure (W t) R d) ↔
      ∃ S, Limit W P S ∧ Departure S R d := by
  constructor
  · intro h
    obtain ⟨S,l⟩ := limit_of_often W h
    obtain ⟨t,_,⟨_,v⟩,p⟩ := l (d+1) 0
    refine ⟨S,?_,fun j hj => (p j (by omega)).symm.trans (v.1 j hj),
      fun eq => v.2 ((p d (by omega)).trans eq)⟩
    intro n A
    obtain ⟨u,hu,⟨q,_⟩,a⟩ := l n A
    exact ⟨u,hu,q,a⟩
  rintro ⟨S,l,v⟩ A
  obtain ⟨u,hu,q,a⟩ := l (d+1) A
  exact ⟨u,hu,q,fun j hj => (a j (by omega)).trans (v.1 j hj),
    fun eq => v.2 ((a d (by omega)).symm.trans eq)⟩

/-- The qualification on tags matters. Here they carry no information. -/
theorem branch_iff_limits :
    Branch W (fun _ _ => 0) R (fun _ => 0) P ↔
      ∀ n, ∃ d ≥ n, ∃ S, Limit W P S ∧ Departure S R d := by
  constructor
  · intro h n
    obtain ⟨d,hd,a⟩ := h n
    refine ⟨d,hd,sibling_iff.mp (fun A => ?_)⟩
    obtain ⟨t,ht,p,b,_⟩ := a A
    exact ⟨t,ht,p,b⟩
  intro h n
  obtain ⟨d,hd,a⟩ := h n
  refine ⟨d,hd,fun A => ?_⟩
  obtain ⟨t,ht,p,b⟩ := sibling_iff.mpr a A
  exact ⟨t,ht,p,b,fun _ _ => rfl⟩

theorem splits_of_no_cover (h : ¬ Small W (fun _ => True)) : LateSplits W := by
  obtain ⟨R,_,v⟩ := branch_of_no_cover h (fun _ _ => 0) (fun _ => ⟨1,fun _ => by decide⟩)
  intro n
  obtain ⟨d,hd,l⟩ := v n
  obtain ⟨e,he,q⟩ := v (d+1)
  refine ⟨d,hd,fun A => ?_⟩
  obtain ⟨t,ht,_,p,_⟩ := l A
  obtain ⟨u,hu,_,b,_⟩ := q A
  exact ⟨t,ht,u,hu,fun j hj => (p.1 j hj).trans (b.1 j (by omega)).symm,
    fun eq => p.2 (eq.trans (b.1 d (by omega)))⟩

end Recurrent

end

section

/-!
# Finite covers and a common period away from the boundary

Kopra’s Theorem 4.7 (published version, compare Rule30Equivalents.LimitPoints) uses finitely
many limit points to find eventually periodic windows, then apply Jen.
Here we work directly with a finite list covering all late prefixes,
on either side of a boundary. One period, at most the size of the list,
works for every sufficiently deep column. The onset may depend on the
column. This also gives the converse. For the seed, the qualitative
non-cover conclusion also follows from Kurtuluş's Rule30LateForks.
-/
namespace Recurrent
open Ruliology.CellularAutomata Rule30Jen

/-- A fixed local update at each interior site. The update may vary with
the site. Site zero is unrestricted. -/
def Interior (W : Nat → Word) : Prop :=
  ∀ s t j : Nat, 0 < j →
    W s (j-1) = W t (j-1) → W s j = W t j → W s (j+1) = W t (j+1) →
    W (s+1) j = W (t+1) j

/-- Pick a cut after all last differences of pairs with equal tails. -/
private theorem tail_cut (S : List Word) :
    ∃ d, ∀ X ∈ S, ∀ Y ∈ S, (∀ j, d < j → X j = Y j) → X d = Y d := by
  have pair (p : Word × Word) :
      ∃ d, ∀ i ≥ d, (∀ j, i < j → p.1 j = p.2 j) → p.1 i = p.2 i := by
    by_cases h : ∃ d, ∀ i ≥ d, p.1 i = p.2 i
    · obtain ⟨d,u⟩ := h
      exact ⟨d,fun i hi _ => u i hi⟩
    exact ⟨0,fun i _ u => False.elim (h ⟨i+1,fun j hj => u j (by omega)⟩)⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice pair
  obtain ⟨d,hd⟩ := finite_bound (S.flatMap fun X => S.map (fun Y => (X,Y))) f
  refine ⟨d,fun X hx Y hy => hf (X,Y) d (hd _ ?_)⟩
  exact List.mem_flatMap.mpr ⟨X,hx,List.mem_map.mpr ⟨Y,hy,rfl⟩⟩

variable {W : Nat → Word}

/-- On any sufficiently late row, a fixed finite interior window selects
the whole tail of its covering word. Equality of these windows propagates
one tick. A repeated window gives the same period at every deep site. -/
theorem common_tail_period (locality : Interior W) (S : List Word)
    (cover : ∀ n, ∃ T, ∀ t ≥ T, ∃ Y ∈ S, Prefix (W t) Y n) :
    ∃ d p : Nat, 0 < p ∧ p ≤ S.length ∧
      ∀ j ≥ d, ∃ A, ∀ t ≥ A, W (t+p) j = W t j := by
  obtain ⟨d,cut⟩ := tail_cut S
  let tail := fun X : Word => fun i : Nat => X (d+1+i)
  obtain ⟨n,sep⟩ := separate (S.map tail)
  let win := fun X : Word => (List.range (n+1)).map (tail X)
  have eqWin {X Y : Word} (h : win X = win Y) :
      ∀ j, d < j → j ≤ d+n+1 → X j = Y j := by
    intro j l u
    have e := List.map_inj_left.mp h (j-(d+1)) (List.mem_range.mpr (by omega))
    simpa only [tail,show d+1+(j-(d+1))=j by omega] using e
  have readWin {X Y : Word} (h : ∀ j, d < j → j ≤ d+n+1 → X j = Y j) : win X = win Y := by
    apply List.map_inj_left.mpr
    intro i hi
    have := List.mem_range.mp hi
    exact h _ (by omega) (by omega)
  have lift (m : Nat) (hm : d+n+1 < m) {s t : Nat}
      (hs : ∃ X ∈ S, Prefix (W s) X m) (ht : ∃ Y ∈ S, Prefix (W t) Y m)
      (e : win (W s) = win (W t)) : ∀ j, d ≤ j → j < m → W s j = W t j := by
    obtain ⟨X,hX,px⟩ := hs
    obtain ⟨Y,hY,py⟩ := ht
    have same : tail X = tail Y := by
      apply sep _ (List.mem_map_of_mem hX) _ (List.mem_map_of_mem hY)
      intro i hi
      exact (px (d+1+i) (by omega)).symm.trans
        ((eqWin e _ (by omega) (by omega)).trans (py _ (by omega)))
    have more (j : Nat) (hj : d < j) : X j = Y j := by
      have z := congrFun same (j-(d+1))
      simpa only [tail,show d+1+(j-(d+1))=j by omega] using z
    intro j l u
    rw [px j u,py j u]
    by_cases h : d < j
    · exact more j h
    rw [show j=d by omega]
    exact cut X hX Y hY more
  obtain ⟨T,cov⟩ := cover (d+n+3)
  let b := fun k => win (W (T+k))
  have repeatWin : ∃ s t, s < t ∧ t ≤ S.length ∧ b s = b t := by
    apply Classical.byContradiction
    intro bad
    have nd := nodup_map_of_inj b (show (List.range (S.length+1)).Nodup from List.nodup_range) (by
      intro i hi j hj eq
      have := List.mem_range.mp hi
      have := List.mem_range.mp hj
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact False.elim (bad ⟨i,j,h,by omega,eq⟩)
      · exact h
      exact False.elim (bad ⟨j,i,h,by omega,eq.symm⟩))
    have sz := length_le_of_subset (l₂:=S.map win) nd (by
      intro w hw
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hw
      obtain ⟨X,hX,px⟩ := cov (T+k) (by omega)
      exact List.mem_map.mpr ⟨X,hX,(readWin (fun j _ u => px j (by omega))).symm⟩)
    simp only [List.length_map,List.length_range] at sz
    omega
  obtain ⟨s,t,lt,bound,eq⟩ := repeatWin
  have rep (k : Nat) : win (W (T+s+k)) = win (W (T+t+k)) := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      have r := lift _ (by omega) (cov _ (by omega)) (cov _ (by omega)) ih
      apply readWin
      intro j l u
      exact locality _ _ j (by omega) (r _ (by omega) (by omega)) (r _ (by omega) (by omega))
        (r _ (by omega) (by omega))
  refine ⟨d,t-s,by omega,by omega,fun j hj => ?_⟩
  obtain ⟨U,hU⟩ := cover (d+n+3+j)
  refine ⟨max U (T+s),fun a ha => ?_⟩
  have h := rep (a-(T+s))
  rw [show T+t+(a-(T+s)) = a+(t-s) by omega,show T+s+(a-(T+s)) = a by omega] at h
  exact lift _ (by omega) (hU _ (by omega)) (hU _ (by omega)) h.symm j hj (by omega)

/-- Conversely, put the periodic parts together according to time modulo p.
Allow every possible prefix of length d. No local rule is needed. -/
theorem small_of_tail_period {d p : Nat} (hp : 0 < p)
    (per : ∀ j ≥ d, ∃ A, ∀ t ≥ A, W (t+p) j = W t j) :
    Small W (fun _ => True) := by
  have allSites (j : Nat) : ∃ A, ∀ t ≥ A, d ≤ j → W (t+p) j = W t j := by
    by_cases h : d ≤ j
    · obtain ⟨A,b⟩ := per j h
      exact ⟨A,fun t ht _ => b t ht⟩
    exact ⟨0,fun _ _ l => False.elim (h l)⟩
  obtain ⟨A,a⟩ := Classical.axiomOfChoice allSites
  have reps (j : Nat) (hj : d ≤ j) (t : Nat) (ht : A j ≤ t) (k : Nat) :
      W (t+p*k) j = W t j := by
    induction k with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,a j _ (by omega) hj,ih]
  let pick := fun i (u : List Bool) (j : Nat) =>
    if j < d then u.getD j false else W (i+p*A j) j
  refine ⟨(List.range p).flatMap (fun i => (allLists d).map (pick i)),fun n => ?_⟩
  obtain ⟨T,hT⟩ := finite_bound (List.range n) A
  refine ⟨T,?_⟩
  intro t ht _
  let u := (List.range d).map (W t)
  have hu : u ∈ allLists d := by simpa [u] using mem_allLists u
  refine ⟨pick (t%p) u,List.mem_flatMap.mpr ⟨t%p,List.mem_range.mpr (Nat.mod_lt _ hp),
    List.mem_map.mpr ⟨u,hu,rfl⟩⟩,fun j hj => ?_⟩
  by_cases e : j < d
  · simp [pick,e,u,List.getD_eq_getElem?_getD]
  have b : A j ≤ p*A j := Nat.le_mul_of_pos_left _ hp
  have h := Nat.mod_add_div t p
  simp only [pick,ite_eq_right e]
  rw [← reps j (by omega) t (Nat.le_trans (hT j (List.mem_range.mpr hj)) ht) (A j),
      ← reps j (by omega) (t%p+p*A j) (by omega) (t/p)]
  congr 1
  omega

/-- The same period eventually works at every depth beyond some cut, with
possibly different starting times, exactly when there is a finite cover. -/
theorem small_iff_tail_period (locality : Interior W) :
    Small W (fun _ => True) ↔
      ∃ d p : Nat, 0 < p ∧ ∀ j ≥ d, ∃ A, ∀ t ≥ A, W (t+p) j = W t j := by
  constructor
  · rintro ⟨S,h⟩
    obtain ⟨d,p,hp,_,v⟩ := common_tail_period locality S (fun n => by simpa using h n)
    exact ⟨d,p,hp,v⟩
  rintro ⟨_,_,hp,v⟩
  exact small_of_tail_period hp v

/-- Any interior evolution that forbids two adjacent periodic columns
has no finite late prefix cover. -/
theorem no_cover_of_adjacent (locality : Interior W)
    (adj : ∀ j, EventuallyPeriodic (fun t => W t (j+1)) →
      EventuallyPeriodic (fun t => W t j) → False) :
    ¬ Small W (fun _ => True) := by
  intro h
  obtain ⟨d,p,hp,v⟩ := (small_iff_tail_period locality).mp h
  have periodic (j : Nat) (hj : d ≤ j) : EventuallyPeriodic (fun t => W t j) := by
    obtain ⟨A,f⟩ := v j hj
    exact ⟨A,p,hp,f⟩
  exact adj d (periodic _ (by omega)) (periodic _ (by omega))

/-- The singleton's strict west, numbered outwards from site −1. -/
theorem seed_no_cover : ¬ Small (fun t j => cell t (-(j:Int)-1)) (fun _ => True) := by
  apply no_cover_of_adjacent
  · intro s t j hj a b c
    dsimp only at a b c ⊢
    rw [cell,cell,show -(j:Int)-1-1 = -↑(j+1)-1 by omega,
        show -(j:Int)-1+1 = -↑(j-1)-1 by omega,a,b,c]
  intro j n m
  apply not_adjacent _ n
  rw [show -(↑(j+1):Int)-1+1 = -↑j-1 by omega]
  exact m

end Recurrent

end

section

/-!
# Recurrent departures for the single seed

Kurtuluş's late forks imply the input, as in the original argument.
Here we derive its qualitative part directly from Jen. The west excludes the pin. Only
ages in a set with bounded waits are needed, e.g. any one prescribed
residue class, and progressively more finite colours can be held fixed.
-/

namespace Recurrent
open Ruliology.CellularAutomata Rule30Jen

def west (t : Nat) : Word := fun j => cell t (-(j:Int)-1)

/-- Qualitative part of Rule30LateForks, here obtained via finite covers. -/
theorem west_splits : LateSplits west := splits_of_no_cover seed_no_cover

private def step (pin : Bool) (X : Word) : Word := fun j =>
  X (j+1) ^^ (X j || (if j = 0 then pin else X (j-1)))

private theorem advance (t : Nat) : west (t+1) = step (cell t 0) (west t) := by
  funext j
  unfold west step
  rw [cell, show -(j:Int)-1-1 = -(↑(j+1):Int)-1 by omega]
  by_cases e : j = 0
  · subst j; rfl
  rw [ite_eq_right e]
  have v : -(j:Int)-1+1 = -(↑(j-1):Int)-1 := by omega
  rw [v]
  rfl

private theorem step_prefix (b : Bool) {X Y : Word} {n : Nat} (h : Prefix X Y (n+1)) :
    Prefix (step b X) (step b Y) n := by
  intro j hj
  unfold step
  rw [h j (by omega),h (j+1) (by omega),h (j-1) (by omega)]

variable {P : Nat → Prop}

private theorem next_small (s : Small west P) :
    Small west (fun t => ∃ a, t = a+1 ∧ P a) := by
  obtain ⟨S,p⟩ := s
  refine ⟨S.map (step false) ++ S.map (step true),fun n => ?_⟩
  obtain ⟨T,h⟩ := p (n+1)
  refine ⟨T+1,fun t ht ⟨a,e,g⟩ => ?_⟩
  obtain ⟨X,hx,v⟩ := h a (by omega) g
  subst t
  rw [advance]
  refine ⟨step (cell a 0) X,?_,step_prefix _ v⟩
  cases cell a 0
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨X,hx,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨X,hx,rfl⟩)

private theorem small_interval (s : Small west P) (k : Nat) :
    Small west (fun t => ∃ a, P a ∧ a ≤ t ∧ t ≤ a+k) := by
  induction k with
  | zero =>
    obtain ⟨S,c⟩ := s
    refine ⟨S,fun n => ?_⟩
    obtain ⟨T,h⟩ := c n
    refine ⟨T,fun t ht ⟨a,p,v,w⟩ => h t ht ?_⟩
    rwa [show t = a by omega]
  | succ k ih =>
    apply small_union _ s (next_small ih)
    rintro t ⟨a,p,v,w⟩
    by_cases e : t = a
    · exact Or.inl (e.symm ▸ p)
    exact Or.inr ⟨t-1,by omega,a,p,by omega,by omega⟩

def BoundedWait (P : Nat → Prop) : Prop :=
  ∃ k A, ∀ t ≥ A, ∃ a, P a ∧ a ≤ t ∧ t ≤ a+k

theorem no_west_cover (wait : BoundedWait P) : ¬ Small west P := by
  intro h
  obtain ⟨k,A,u⟩ := wait
  obtain ⟨S,c⟩ := small_interval h k
  apply no_cover west_splits
  refine ⟨S,fun n => ?_⟩
  obtain ⟨T,v⟩ := c n
  exact ⟨max A T,fun t ht _ => v t (by omega) (u t (by omega))⟩

theorem west_branch (wait : BoundedWait P) (tag : Nat → Nat → Nat)
    (bounded : ∀ n, ∃ b, ∀ t, tag n t < b) :
    ∃ R q, Branch west tag R q P :=
  branch_of_no_cover (no_west_cover wait) tag bounded

theorem seed_branch :
    ∃ R b, ∀ n, ∃ d ≥ n, ∀ T, ∃ t ≥ T, Departure (west t) R d ∧ cell (t+d) 0 = b := by
  obtain ⟨R,q,h⟩ := recurrent_branch west_splits (fun _ _ => 0) (fun _ => ⟨1,fun _ => by decide⟩)
  obtain ⟨b,hb⟩ := branch_colour h (fun d t => cell (t+d) 0)
  refine ⟨R,b,fun n => ?_⟩
  obtain ⟨d,hd,u⟩ := hb n
  refine ⟨d,hd,fun T => ?_⟩
  obtain ⟨t,ht,_,v,_,c⟩ := u T
  exact ⟨t,ht,v,c⟩

theorem wait_mod {r m : Nat} (hr : r < m) :
    BoundedWait (fun a => a % m = r) := by
  refine ⟨m,r,fun t ht => ?_⟩
  let a := r + m * ((t-r)/m)
  have ha : a % m = r := by
    unfold a
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  have e := Nat.mod_add_div (t-r) m
  have l := Nat.mod_lt (t-r) (show 0 < m by omega)
  exact ⟨a,ha,by unfold a; omega,by unfold a; omega⟩

/-- The residue class is prescribed. R, the coherent finite observation
choices and the common colour b at the arrival are selected once.
Every requested prefix of future centre bits and every finite list of
modular conditions can then be kept along cofinally recurring departures. -/
theorem recurrent_residue {r m : Nat} (hr : r < m) :
    ∃ (R : Word) (u : Nat → Nat) (c : Word) (b : Bool), ∀ n, ∃ d ≥ n, ∀ T, ∃ t ≥ T,
      t % m = r ∧ Departure (west t) R d ∧ cell (t+d) 0 = b ∧
        ∀ j < n, t % (j+1) = u j ∧ cell (t+j) 0 = c j := by
  let tag := fun j t => 2*(t%(j+1)) + (cell (t+j) 0).toNat
  have cap : ∀ j, ∃ b, ∀ t, tag j t < b := by
    intro j
    refine ⟨2*(j+1),fun t => ?_⟩
    unfold tag
    have h := Nat.mod_lt t (show 0 < j+1 by omega)
    cases cell (t+j) 0 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  obtain ⟨R,q,h⟩ := west_branch (wait_mod hr) tag cap
  obtain ⟨b,f⟩ := branch_colour h (fun d t => cell (t+d) 0)
  refine ⟨R,fun j => q j / 2,fun j => decide (q j % 2 = 1),b,fun n => ?_⟩
  obtain ⟨d,hd,g⟩ := f n
  refine ⟨d,hd,fun T => ?_⟩
  obtain ⟨t,ht,p,v,s,k⟩ := g T
  refine ⟨t,ht,p,v,k,fun j hj => ?_⟩
  dsimp only
  rw [← s j hj]
  unfold tag
  cases cell (t+j) 0 <;> simp only [Bool.toNat_false,Bool.toNat_true]
  · exact ⟨by omega,(decide_eq_false (by omega)).symm⟩
  · exact ⟨by omega,(decide_eq_true (by omega)).symm⟩

end Recurrent

end

section

/-!
# What is unconditional at the named centre?

A period would require a single recurrent branch of genuine gate
ambiguities in *each* phase. Both rows of each split are real singleton
ages. No arbitrary alternative row is used in that assertion.
-/
namespace SeedFamilies
open Ruliology.CellularAutomata Rule30Jen
open Recurrent Families

theorem physical : IsR30 cell := by intro t i; rfl

theorem problem1_of_batches
    (many : ∀ n, ∃ ages, n < ages.length ∧ Batch cell ages) :
    Rule30Prize.Problem1 := by
  rintro ⟨T,P,hp,per⟩
  exact many_batches physical many T P hp per

theorem problem1_of_visible {R : Word}
    (h : ∀ n, ∃ d ≥ n, ∃ t, Departure (west t) R d ∧ Visibility.Visible (shift cell t) d) :
    Rule30Prize.Problem1 := by
  rintro ⟨T,P,hp,per⟩
  exact one_reference (R:=R) physical h T P hp per

theorem problem1_of_black {R : Word}
    (h : ∀ n, ∃ d ≥ n, ∃ t, Departure (west t) R d ∧ cell (t+d) 0 = true) :
    Rule30Prize.Problem1 := by
  apply problem1_of_visible (R:=R)
  intro n
  obtain ⟨d,hd,t,v,a⟩ := h n
  exact ⟨d,hd,t,v,Visibility.visible_of_forced (shift_rule physical t) (Visibility.black a)⟩

/-- The phase is prescribed, the reference is fixed once, and at each
selected depth the two sorts of encounters recur after every cutoff. -/
theorem hidden_in_every_phase {T P r : Nat} (hr : r < P) (per : Period cell T P) :
    ∃ R, ∀ n, ∃ d ≥ n, ∀ A, ∃ t ≥ A, ∃ u ≥ A,
      t%P = r ∧ u%P = r ∧ Departure (west t) R d ∧ Prefix (west u) R (d+1) ∧
      (∀ k, cell (t+k) 0 = cell (u+k) 0) ∧
      (∀ k < d, Visibility.gate (shift cell t) k = Visibility.gate (shift cell u) k) ∧
      cell (t+d) 0 = false ∧ cell (u+d) 0 = false ∧ cell (t+d) 1 ≠ cell (u+d) 1 ∧
      ¬ Visibility.Visible (shift cell t) d ∧ ¬ Visibility.Visible (shift cell u) d := by
  obtain ⟨R,_,_,_,h⟩ := recurrent_residue hr
  refine ⟨R,fun n => ?_⟩
  obtain ⟨d,hd,q⟩ := h n
  obtain ⟨e,he,z⟩ := h (d+1)
  refine ⟨d,hd,fun A => ?_⟩
  obtain ⟨t,ht,p,v,_⟩ := q (A+T)
  obtain ⟨u,hu,p',v',_⟩ := z (A+T)
  have g : Prefix (west u) R (d+1) := fun j hj => v'.1 j (by omega)
  have eq := equal_mod per (s:=t) (t:=u) (by omega) (by omega) (p.trans p'.symm)
  have a := earlier (a:=shift cell t) (b:=shift cell u) v g
  obtain ⟨a,b,c,f,i,l⟩ :=
    hidden_split (shift_rule physical t) (shift_rule physical u) eq a
  exact ⟨t,by omega,u,by omega,p,p',v,g,eq,c,f,i,l,a,b⟩

end SeedFamilies

end

section

/-!
# A test for the actual singleton, using only four western prefixes

The reference, depth and four ages may all change with the requested cutoff.
No visibility, arrival colour or bound on the lag between witnesses is needed.
-/
namespace SeedBudget
open Ruliology.CellularAutomata Rule30Jen Rule30Ether Rule30AlternatingArrivals
open Rule30UniformEntry
open GapBudget (Legal Next Admissible Matches Leaves)
open Recurrent (west Departure Prefix)

private theorem unique {F T k a b} (h : NextKick F T k a) (v : NextKick F T k b) : a=b := by
  by_cases l : a < b
  · exact False.elim (by have := v.2.2 a h.1 l; rw [h.2.1] at this; contradiction)
  by_cases r : b < a
  · exact False.elim (by have := h.2.2 b v.1 r; rw [v.2.1] at this; contradiction)
  omega

private theorem legal {T k : Nat} (h : AltCenter T) (age : 35 ≤ k) :
    Legal (fun i => gate trueRight T (k+i)) := by
  have step {j a : Nat} (v : Next (fun i => gate trueRight T (k+i)) j a) :
      NextKick trueRight T (k+j) a := by
    simpa only [Next,NextKick,Nat.add_assoc] using v
  apply GapBudget.legal_of_pairs
  · intro i quiet
    apply gate_words trueRight_isR30 h.alt [false,false,false,false,false]
      (by decide) (k+i-35)
    intro j hj
    change j < 5 at hj
    have zero : [false,false,false,false,false].getD j false = false := by
      match j with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | _+5 => omega
    dsimp only
    rw [zero, show 35+(k+i-35+j) = k+(i+j) by omega]
    exact quiet _ hj
  · intro j a b pulse u v
    obtain ⟨p,q,p1,p2,pair⟩ := nine_pairs trueRight_isR30 h.alt (k:=k+j) (by omega) pulse
    obtain rfl := unique (step u) p1
    have w := step v
    rw [← Nat.add_assoc] at w
    obtain rfl := unique w p2
    simpa [gapPairs] using pair
  · intro j a pulse u
    obtain ⟨p,lb,_,nx⟩ := next_kick trueRight_isR30 h.alt
      (uniform_entry trueRight_isR30 h.alt (k:=k+j) (by omega)) pulse
    rwa [unique (step u) nx]

theorem late {T s : Nat} (h : AltCenter T) (age : T+70 ≤ s) :
    ∃ e, Admissible (shift cell s) e := by
  let e : Fin 2 := ⟨(s-T+1)%2, by omega⟩
  let k := (s-T)/2
  have phase : s+e.val = T+2*k+1 := by unfold e k; simp only; omega
  refine ⟨e,shift_rule SeedFamilies.physical s,?_,?_⟩
  · intro t
    unfold shift
    by_cases q : t%2 = e.val
    · rw [decide_eq_false (by omega : ¬t%2 ≠ e.val),
          show s+t=T+2*((s+t-T)/2)+1 by omega]
      exact (h _).2
    rw [decide_eq_true q, show s+t=T+2*((s+t-T)/2) by omega]
    exact (h _).1
  · have eq : GapBudget.gate (shift cell s) e = fun i => gate trueRight T (k+i) := by
      funext i
      unfold GapBudget.gate shift gate trueRight
      rw [show s+(2*i+e.val)=T+2*(k+i)+1 by omega]
      rfl
    rw [eq]
    exact legal h (by omega)

theorem leaves {T s d : Nat} {r : Row} (h : AltCenter T) (age : T+70 ≤ s)
    (p : Departure (west s) r d) : Leaves r d := by
  obtain ⟨e,a⟩ := late h age
  exact ⟨shift cell s,e,a,fun j hj => (p.1 j hj).symm,Ne.symm p.2⟩

/-- Four rows after the uniform entry deadline cannot have these four shapes. -/
theorem exclude {T s t u v d : Nat} {r : Row} (h : AltCenter T) (hd : 14 ≤ d)
    (hs : T+70 ≤ s) (ht : T+70 ≤ t) (hu : T+70 ≤ u) (hv : T+70 ≤ v)
    (p : Departure (west s) r d) (q : Departure (west t) r (d+2))
    (a : Departure (west u) r (d+4)) (b : Prefix (west v) r (d+5)) : False := by
  obtain ⟨e,f⟩ := late h hv
  have m : Matches r (shift cell v) (d+5) := fun j hj => (b j hj).symm
  exact GapBudget.no_three_departures f hd m (leaves h hs p) (leaves h ht q) (leaves h hu a)

/-- Unboundedly late batches suffice. The four ages need not be simultaneous. -/
theorem no_alternation
    (many : ∀ A, ∃ r d, 14 ≤ d ∧ ∃ s ≥ A, ∃ t ≥ A, ∃ u ≥ A, ∃ v ≥ A,
      Departure (west s) r d ∧ Departure (west t) r (d+2) ∧
      Departure (west u) r (d+4) ∧ Prefix (west v) r (d+5)) :
    ¬ ∃ T, AltCenter T := by
  rintro ⟨T,h⟩
  obtain ⟨_,_,hd,_,hs,_,ht,_,hu,_,hv,p,q,a,b⟩ := many (T+70)
  exact exclude h hd hs ht hu hv p q a b

end SeedBudget

end

section

/-!
# Recurring words and a common arrival phase

Every prescribed residue class has a limit word approached by other
limit words with a fixed arrival colour. Under a hypothetical period,
there is one arrival residue allowing actual hidden splits at every
depth. Different depths may use different western prefixes.
-/
namespace SeedLimits
open Ruliology.CellularAutomata Rule30Jen
open Recurrent Families SeedFamilies

theorem infinite_limits {P : Nat → Prop} (wait : BoundedWait P) :
    ¬ ∃ S : List Word, ∀ R, Limit west P R → R ∈ S :=
  fun h => no_west_cover wait (small_iff_finite_limits.mpr h)

/-- Each sibling can itself be followed arbitrarily far, arbitrarily late,
with the same arrival colour. One fixed reference serves all depths. -/
theorem recurring_siblings {r m : Nat} (hr : r < m) :
    ∃ R b, Limit west (fun t => t%m = r) R ∧
      ∀ n, ∃ d ≥ n, ∃ S, Departure S R d ∧
        Limit west (fun t => t%m = r ∧ cell (t+d) 0 = b) S := by
  obtain ⟨R,_,_,b,h⟩ := recurrent_residue hr
  refine ⟨R,b,?_,?_⟩
  · intro n A
    obtain ⟨d,hd,u⟩ := h n
    obtain ⟨t,ht,p,w,_⟩ := u A
    exact ⟨t,ht,p,fun j hj => w.1 j (by omega)⟩
  intro n
  obtain ⟨d,hd,u⟩ := h n
  have late : Often (fun t => (t%m = r ∧ cell (t+d) 0 = b) ∧ Departure (west t) R d) := by
    intro A
    obtain ⟨t,ht,p,w,c,_⟩ := u A
    exact ⟨t,ht,⟨p,c⟩,w⟩
  obtain ⟨S,l,v⟩ := sibling_iff.mp late
  exact ⟨d,hd,S,v,l⟩

private theorem frequent_residue {p : Nat} (hp : 0 < p) (D : Nat → Prop)
    (h : ∀ n, ∃ d ≥ n, D d) :
    ∃ b < p, ∀ n, ∃ d ≥ n, D d ∧ d%p=b := by
  apply Classical.byContradiction
  intro absent
  have bound (b : Nat) : ∃ n, b<p → ∀ d ≥ n, D d → d%p ≠ b := by
    by_cases lb : b<p
    · obtain ⟨k,hk⟩ := Classical.not_forall.mp
        (show ¬∀ n, ∃ d ≥ n, D d ∧ d%p=b from fun u => absent ⟨b,lb,u⟩)
      exact ⟨k,fun _ d hd v e => hk ⟨d,hd,v,e⟩⟩
    exact ⟨0,fun h' => False.elim (lb h')⟩
  obtain ⟨f,s⟩ := Classical.axiomOfChoice bound
  obtain ⟨n,u⟩ := finite_bound (List.range p) f
  obtain ⟨d,hd,v⟩ := h n
  have l := Nat.mod_lt d hp
  exact s _ l d (Nat.le_trans (u _ (List.mem_range.mpr l)) hd) v rfl

/-- Moving two rows forward together shortens a split without changing
its arrival time. The intervening centre readings must agree. -/
theorem shorten {s t d k : Nat} (v : Departure (west s) (west t) (k+d))
    (c : ∀ j, cell (s+j) 0 = cell (t+j) 0) :
    Departure (west (s+k)) (west (t+k)) d := by
  have f := Visibility.front (shift_rule physical s) (shift_rule physical t) v.1
    (fun j _ => c j) k (by omega)
  constructor
  · intro i hi
    exact f.1 (-(i:Int)-1) (by omega) (by omega)
  have e := mt f.2.mp v.2
  rw [show -(↑(k+d):Int)+k-1 = -↑d-1 by omega] at e
  exact e

/-- Fix the phase of the *arrival*, not the launch. All depths occur,
with both ages in the corresponding launch phase, beyond every cutoff. -/
theorem one_arrival_phase {T p : Nat} (hp : 0 < p) (per : Period cell T p) :
    ∃ b < p, ∀ d A, ∃ s ≥ A, ∃ t ≥ A,
      (s+d)%p = b ∧ (t+d)%p = b ∧ Departure (west s) (west t) d ∧
      (∀ j, cell (s+j) 0 = cell (t+j) 0) ∧
      cell (s+d) 0 = false ∧ cell (t+d) 0 = false ∧ cell (s+d) 1 ≠ cell (t+d) 1 ∧
      ¬ Visibility.Visible (shift cell s) d ∧ ¬ Visibility.Visible (shift cell t) d := by
  obtain ⟨R,h⟩ := hidden_in_every_phase hp per
  let D := fun i => ∀ A, ∃ s ≥ A, ∃ t ≥ A,
    s%p=0 ∧ t%p=0 ∧ Departure (west s) (west t) i ∧
      ∀ j, cell (s+j) 0 = cell (t+j) 0
  have deep (n : Nat) : ∃ i ≥ n, D i := by
    obtain ⟨i,hi,u⟩ := h n
    refine ⟨i,hi,fun A => ?_⟩
    obtain ⟨s,hs,t,ht,l,r,q,v,c,_⟩ := u A
    exact ⟨s,hs,t,ht,l,r,earlier (a:=shift cell s) (b:=shift cell t) q v,c⟩
  obtain ⟨b,hb,g⟩ := frequent_residue hp D deep
  refine ⟨b,hb,fun d A => ?_⟩
  obtain ⟨i,hi,l,e⟩ := g d
  obtain ⟨s,hs,t,ht,ps,pt,v,c⟩ := l A
  let k := i-d
  have split := shorten (k:=k) (d:=d) (by rwa [show k+d=i by omega]) (s:=s) (t:=t) c
  have eq (j : Nat) : cell (s+k+j) 0 = cell (t+k+j) 0 := by
    rw [Nat.add_assoc,Nat.add_assoc,c]
  obtain ⟨a,z,_,w,y,u⟩ :=
    hidden_split (shift_rule physical (s+k)) (shift_rule physical (t+k)) eq split
  have phase (s : Nat) (r : s%p=0) : (s+k+d)%p=b := by
    rw [Nat.add_assoc,show k+d=i by omega,Nat.add_mod,r,e,Nat.zero_add,Nat.mod_eq_of_lt hb]
  exact ⟨s+k,by omega,t+k,by omega,phase s ps,phase t pt,split,eq,w,y,u,a,z⟩

end SeedLimits

end

section

/-!
# Exact periods of the western code

F(K,h) maps the h western digits after the length-K stripe to the h
centre readings after tick K. For h positive in the shielded range we
characterise F(K,h) = F(K+p,h), including the converse, at any single K.
This uses the OR specialisation of the kit's Rule30GateClocks and its
record-charge bound. The odd-edge initial exponents are the elementary
identity in Rule30OddEdgePeriods.initial_exponents.

Compare Söderman's moving tower in Rule30ThirdDeparture and
Rule30DepartureClock, read in double steps beyond a first odd defect.
Here a virtual pair embeds the entire suffix, even when it continues
the stripe, in the ordinary single-step right-edge clock.
-/
namespace CodeClock
open Stripe
open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30GateClocks (orbit col PrefixPer prefixExp prefix_period_iff)

def gates (_ : Nat) (b c : Bool) := b || c

def suffix (x : Film) (K : Nat) : Row := fun j => x 0 (-1-↑(K+j))

/-- Two stripe lengths induce the same h-digit permutation. -/
def Repeats (K h p : Nat) : Prop :=
  ∀ (x y : Film), IsR30 x → IsR30 y → Prefix x K → Prefix y (K+p) →
    (∀ j < h, suffix x K j = suffix y (K+p) j) →
    ∀ j < h, x (K+j+1) 0 = y (K+p+j+1) 0

def phase (K : Nat) := decide (K%2 = 1)

/-- Bit zero is permanently black and bit one alternates. -/
def edge (x : Film) (K : Nat) : Row
  | 0 => true
  | 1 => phase K
  | j+2 => suffix x K j

variable {x y : Film} {z : Row} {K h m p : Nat}

private theorem tip (a : z 0 = true) (t : Nat) : orbit gates z t 0 = true := by
  induction t with
  | zero => exact a
  | succ t ih => simp [orbit,Rule30GateClocks.step,gates,ih]

private theorem toggles (a : z 0 = true) (t : Nat) :
    orbit gates z t 1 = (z 1 ^^ phase t) ∧ orbit gates z t 2 = (z 2 ^^ phase t) := by
  induction t with
  | zero => simp [orbit,phase]
  | succ t ih =>
    have f : phase (t+1) = !phase t := by unfold phase; grind
    simp [orbit,Rule30GateClocks.step,gates,tip a,ih.1,ih.2,f]

private theorem near (hx : IsR30 x) (a : Prefix x K) (t : Nat) (ht : t < K) :
    x t (-1-↑(K-t-1)) = orbit gates (edge x K) t 1 := by
  rw [stripe_at hx a _ _ (by omega),(toggles (z:=edge x K) rfl t).1]
  unfold stripe
  change _ = (phase K ^^ phase t)
  unfold phase
  grind

private theorem shielded (hx : IsR30 x) (a : Prefix x K) (t : Nat) (ht : t < K) :
    (x t (-1-↑(K-t-1)) || x t (-1-↑(K-t-1)+1)) = true := by
  rw [stripe_at hx a _ _ (by omega)]
  by_cases e : K-t = 1
  · simp [e,stripe]
  rw [show -1-↑(K-t-1)+(1:Int) = -1-↑(K-t-2) by omega, stripe_at hx a _ _ (by omega)]
  unfold stripe
  grind

/-- The suffix in a frame moving east at unit speed. -/
theorem moving (hx : IsR30 x) (a : Prefix x K) :
    ∀ t ≤ K, ∀ j : Nat, x t (-1-↑(K-t+j)) = orbit gates (edge x K) t (j+2) := by
  intro t
  induction t with
  | zero => intro _ j; rfl
  | succ t ih =>
    intro ht j
    have prev := ih (by omega)
    rw [isR30_iff.1 hx,show -1-↑(K-(t+1)+j)-(1:Int) = -1-↑(K-t+j) by omega,prev,
      orbit,Rule30GateClocks.step,gates]
    match j with
    | 0 =>
      rw [show K-(t+1)+0 = K-t-1 by omega,shielded hx a t ht,tip (z:=edge x K) rfl]
      simp
    | 1 =>
      rw [show -1-(↑(K-(t+1)+1):Int)+1 = -1-↑(K-t-1) by omega,
        show K-(t+1)+1=K-t+0 by omega,prev,near hx a t ht]
    | j+2 =>
      rw [show -1-(↑(K-(t+1)+(j+2)):Int)+1 = -1-↑(K-t+j) by omega,
        show K-(t+1)+(j+2)=K-t+(j+1) by omega,prev,prev]

/-- In the shielded range, equality of outputs is exactly equality of inputs. -/
private theorem compare (hx : IsR30 x) (hy : IsR30 y) (a : Prefix x K) (b : Prefix y K)
    (wide : 7*m+2 ≤ K) (short : h < 4*m) :
    (∀ j < h, x (K+j+1) 0 = y (K+j+1) 0) ↔
      ∀ j < h, suffix x K j = suffix y K j := by
  induction h with
  | zero => simp
  | succ h ih =>
    have step (q : ∀ j < h, suffix x K j = suffix y K j) :
        x (K+h+1) 0 = y (K+h+1) 0 ↔ suffix x K h = suffix y K h := by
      apply (read_next hx hy a b wide short _).2
      intro j hj
      by_cases l : j < K
      · exact (a j l).trans (b j l).symm
      have eq := q (j-K) (by omega)
      unfold suffix at eq
      rwa [show K+(j-K)=j by omega] at eq
    rw [Nat.forall_lt_succ_right,Nat.forall_lt_succ_right,ih (by omega)]
    exact and_congr_right step

private theorem realise (K : Nat) (z : Row) :
    ∃ x, IsR30 x ∧ Prefix x K ∧ ∀ j : Nat, suffix x K j = z (j+2) := by
  let r (i : Int) := if -↑K ≤ i then stripe (-i-1).toNat else z ((-i-1).toNat-K+2)
  refine ⟨grow r,fun _ _ => rfl,?_,?_⟩
  · intro j hj
    simp only [grow,r,ite_eq_left (show -↑K ≤ -1-(j:Int) by omega),
      show (-(-1-(j:Int))-1).toNat = j by omega]
  · intro j
    simp only [suffix,grow,r,ite_eq_right (show ¬ -↑K ≤ -1-(↑(K+j):Int) by omega),
      show (-(-1-(↑(K+j):Int))-1).toNat-K=j by omega]

/-- After p ticks of the longer stripe, read the same length-K code
with the transported suffix. -/
private theorem shift_iff (hx : IsR30 x) (hy : IsR30 y) (a : Prefix x K) (b : Prefix y (K+p))
    (wide : 7*m+2 ≤ K) (short : h < 4*m)
    (same : ∀ j < h, suffix x K j = suffix y (K+p) j) :
    (∀ j < h, x (K+j+1) 0 = y (K+p+j+1) 0) ↔
    ∀ j < h, orbit gates (edge y (K+p)) p (j+2) = edge y (K+p) (j+2) := by
  let u : Film := fun t i => y (p+t) i
  have hu : IsR30 u := fun t i => hy (p+t) i
  have c : Prefix u K := fun i hi => stripe_at hy b p i (by omega)
  have eq (j : Nat) : u (K+j+1) 0 = y (K+p+j+1) 0 := by
    unfold u
    rw [show p+(K+j+1) = K+p+j+1 by omega]
  simp only [← eq]
  rw [compare hx hu a c wide short]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have q := moving hy b p (by omega) j
  rw [show K+p-p=K by omega] at q
  change suffix u K j = _ at q
  rw [same j hj,q,edge]
  exact eq_comm

private def PhaseReturn (b : Bool) (h p : Nat) :=
  ∀ z : Row, z 0 = true → z 1 = b → ∀ j < h, orbit gates z p (j+2) = z (j+2)

private theorem at_phase (wide : 7*m+2 ≤ K) (short : h < 4*m) :
    Repeats K h p ↔ PhaseReturn (phase (K+p)) h p := by
  constructor
  · intro rep z hz hb
    obtain ⟨x,hx,a,xs⟩ := realise K z
    obtain ⟨y,hy,b,ys⟩ := realise (K+p) z
    have eq : edge y (K+p) = z := by
      funext j
      match j with
      | 0 => exact hz.symm
      | 1 => exact hb.symm
      | j+2 => exact ys j
    have s (j : Nat) (_ : j < h) := (xs j).trans (ys j).symm
    have ret := (shift_iff hx hy a b wide short s).mp (rep x y hx hy a b s)
    rwa [eq] at ret
  · intro ret x y hx hy a b s
    exact (shift_iff hx hy a b wide short s).mpr (ret (edge y (K+p)) rfl rfl)

private theorem add (z : Row) (s t : Nat) :
    orbit gates z (s+t) = orbit gates (orbit gates z s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc,orbit,ih]; rfl

private theorem cancel {u v : Row} (a : u 0 = v 0) (b : u 1 = v 1)
    (eq : ∀ j < h, orbit gates u 1 (j+2) = orbit gates v 1 (j+2)) :
    ∀ i < h+2, u i = v i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    match i with
    | 0 => exact a
    | 1 => exact b
    | j+2 =>
      have p := eq j (by omega)
      change (u (j+2) ^^ (u (j+1) || u j)) = (v (j+2) ^^ (v (j+1) || v j)) at p
      rw [ih j (by omega) (by omega), ih (j+1) (by omega) (by omega)] at p
      exact Bool.xor_left_inj.mp p

private theorem all_phases {b : Bool} (hh : 0 < h) (r : PhaseReturn b h p) (hz : z 0 = true) :
    ∀ i < h+2, orbit gates z p i = z i := by
  let u : Row := fun i => if i=0 then true else b
  have even : phase p = false := by
    have f := r u rfl rfl 0 hh
    rw [(toggles (z:=u) rfl p).2] at f
    cases c : u 2 <;> simpa [c] using f
  have a : orbit gates z p 0 = z 0 := (tip hz _).trans hz.symm
  have d : orbit gates z p 1 = z 1 := by rw [(toggles hz p).1,even,Bool.xor_false]
  by_cases q : z 1 = b
  · intro i hi
    match i with
    | 0 => exact a
    | 1 => exact d
    | j+2 => exact r z hz q j (by omega)
  have w : orbit gates z 1 1 = b := by
    change (z 1 ^^ (z 0 || false)) = b
    rw [hz]
    exact (by decide : ∀ u v : Bool, u ≠ v → (u ^^ (true || false)) = v) _ _ q
  apply cancel a d
  intro j hj
  rw [← add,Nat.add_comm p 1,add]
  exact r _ (tip hz _) w _ hj

/-- Even at just one shield length K the code repeats exactly at the
common return times of all odd (h+2)-digit OR edge words. -/
theorem repeats_iff (wide : 7*m+2 ≤ K) (short : h < 4*m) (hh : 0 < h) :
    Repeats K h p ↔ ∀ z : Row, z 0 = true → PrefixPer gates z (h+2) p := by
  rw [at_phase wide short]
  constructor
  · intro r z hz i hi t
    cases i with
    | zero => rfl
    | succ j =>
      change orbit gates z (t+p) j = orbit gates z t j
      rw [add]
      exact all_phases hh r (tip hz _) j (by omega)
  · intro all z hz _ j hj
    have e := all z hz (j+3) (by omega) 0
    rw [Nat.zero_add] at e
    exact e

theorem divides_iff (wide : 7*m+2 ≤ K) (short : h < 4*m) (hh : 0 < h) :
    Repeats K h p ↔ ∀ z : Row, z 0 = true → 2 ^ prefixExp gates z (h+2) ∣ p := by
  simp only [repeats_iff wide short hh,prefix_period_iff]

private theorem initial (z : Row) (hz : z 0 = true) :
    prefixExp gates z 2 = 1 ∧ prefixExp gates z 3 = 1 := by
  cases u : z 1 <;>
    simp [prefixExp,Rule30GateClocks.force,Rule30GateClocks.xsum,col,orbit,
      Rule30GateClocks.step,gates,hz,u]

/-- The first two or three bits cost one exponent. Apply the gate-clock
window bound to the remaining even number of bits. -/
theorem upper (z : Row) (hz : z 0 = true) (h : Nat) :
    prefixExp gates z (h+2) ≤ 1 + h/2 + Rule30RecordCharge.Q 1 (h/2) := by
  have f : prefixExp gates z (2+h%2) = 1 := by
    rcases Nat.mod_two_eq_zero_or_one h with p|p
    · rw [p]; exact (initial z hz).1
    · rw [p]; exact (initial z hz).2
  have u := (Rule30GateClocks.prefix_window_bound gates z (2+h%2) (h/2)).1
  rw [f, show 2+h%2+2*(h/2)=h+2 by omega] at u
  omega

theorem half_rate (wide : 7*m+2 ≤ K) (short : h < 4*m) (hh : 0 < h) :
    Repeats K h (2 ^ (1 + h/2 + Rule30RecordCharge.Q 1 (h/2))) := by
  exact (divides_iff wide short hh).mpr fun z hz => Nat.pow_dvd_pow 2 (upper z hz h)

private def unit : Row := fun i => decide (i=0)

/-- The unit input has outermost one at position 2t in these coordinates. -/
private theorem reach (t : Nat) :
    orbit gates unit t (2*t) = true ∧ ∀ i > 2*t, orbit gates unit t i = false := by
  induction t with
  | zero =>
    refine ⟨rfl,fun i hi => ?_⟩
    exact decide_eq_false (by omega : ¬ i=0)
  | succ t ih =>
    constructor
    · rw [show 2*(t+1)=2*t+2 by omega,orbit,Rule30GateClocks.step,gates,ih.1,
          ih.2 _ (by omega)]
      simp
    · intro i hi
      obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
      rw [orbit,Rule30GateClocks.step,gates,ih.2 _ (by omega),ih.2 _ (by omega),
          ih.2 _ (by omega)]
      rfl

/-- Code periods grow without bound. This uses the same two outermost
black cells as the edge period lower bound in Rule30RightPeriods. -/
theorem lower (wide : 7*m+2 ≤ K) (short : h < 4*m) (hh : 0 < h)
    (hp : 0 < p) (r : Repeats K h p) : h+2 < 2*p := by
  have f := (repeats_iff wide short hh).mp r unit rfl
  apply Classical.byContradiction
  intro n
  obtain ⟨k,rfl⟩ : ∃ k, p = k+1 := ⟨p-1,by omega⟩
  have last : orbit gates unit (k+1) (2*k+1) = true := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,orbit,Rule30GateClocks.step,gates,
        (reach (k+1)).2 _ (by omega),show 2*k+1+1=2*(k+1) by omega,(reach _).1]
      rfl
  have e := f (2*k+1+1) (by omega) 0
  rw [Nat.zero_add] at e
  change orbit gates unit (k+1) (2*k+1) = unit (2*k+1) at e
  rw [last] at e
  simp [unit] at e

private theorem maximiser (h n : Nat)
    (bound : ∀ z : Row, z 0 = true → prefixExp gates z (h+2) ≤ n) :
    ∃ z : Row, z 0 = true ∧
      ∀ u : Row, u 0 = true → prefixExp gates u (h+2) ≤ prefixExp gates z (h+2) := by
  induction n with
  | zero =>
    exact ⟨unit,rfl,fun u hu => Nat.le_trans (bound u hu) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases hit : ∃ z : Row, z 0 = true ∧ prefixExp gates z (h+2) = n+1
    · obtain ⟨z,hz,eq⟩ := hit
      exact ⟨z,hz,by rw [eq]; exact bound⟩
    apply ih
    intro u hu
    have ne : prefixExp gates u (h+2) ≠ n+1 := fun e => hit ⟨u,hu,e⟩
    exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (bound _ hu) ne)

/-- One odd edge input attains the least period of the whole h-letter
code. Its choice is independent of the admissible starting length K. -/
theorem least_period (h : Nat) (hh : 0 < h) :
    ∃ z : Row, z 0 = true ∧
      (∀ u : Row, u 0 = true → prefixExp gates u (h+2) ≤ prefixExp gates z (h+2)) ∧
      ∀ K m : Nat, 7*m+2 ≤ K → h < 4*m →
        ∀ p, Repeats K h p ↔ 2 ^ prefixExp gates z (h+2) ∣ p := by
  obtain ⟨z,hz,b⟩ := maximiser h _ (fun u hu => upper u hu h)
  refine ⟨z,hz,b,fun K m wide short p => ?_⟩
  rw [divides_iff wide short hh]
  exact ⟨fun all => all z hz,fun d u hu => Nat.dvd_trans (Nat.pow_dvd_pow 2 (b u hu)) d⟩

end CodeClock

end

section

/-!
# Least code periods through seven extra letters

These are the prefix maxima of the opening right-diagonal periods from
Rule30UniversalStart. We check the small values directly here. The general
upper bound handles five of the seven widths. At width four we check the
six-bit odd edge at eight ticks. The single odd unit attains all seven maxima.
-/
namespace CodeClock
open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30GateClocks (orbit col prefixExp prefix_period_iff)

private def bits6 (a b c d e : Bool) : Row
  | 0 => true
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | _ => e

private theorem check6 : ∀ a b c d e : Bool, prefixExp gates (bits6 a b c d e) 6 ≤ 3 := by
  decide +kernel

private theorem width4 (z : Row) (hz : z 0 = true) : prefixExp gates z 6 ≤ 3 := by
  let u := bits6 (z 1) (z 2) (z 3) (z 4) (z 5)
  have eq (t : Nat) : ∀ i < 6, orbit gates z t i = orbit gates u t i := by
    induction t with
    | zero =>
      intro i hi
      match i with
      | 0 => exact hz
      | 1 | 2 | 3 | 4 | 5 => rfl
      | _+6 => omega
    | succ t ih =>
      intro i hi
      match i with
      | 0 => simp only [orbit,Rule30GateClocks.step,ih 0 (by decide)]
      | 1 => simp only [orbit,Rule30GateClocks.step,ih 0 (by decide),ih 1 (by decide)]
      | j+2 =>
        simp only [orbit,Rule30GateClocks.step,ih (j+2) hi,ih (j+1) (by omega),ih j (by omega)]
  have v := (prefix_period_iff gates u 6 (2^3)).mpr
    (Nat.pow_dvd_pow 2 (check6 _ _ _ _ _))
  have div : 2 ^ prefixExp gates z 6 ∣ 2^3 := by
    apply (prefix_period_iff _ _ _ _).mp
    intro i hi t
    cases i with
    | zero => rfl
    | succ j =>
      change orbit gates z (t+2^3) j = orbit gates z t j
      rw [eq _ _ (by omega),eq _ _ (by omega)]
      exact v _ hi _
  by_cases small : prefixExp gates z 6 ≤ 3
  · exact small
  have l : 2^4 ∣ 2^3 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 4 ≤ prefixExp gates z 6 by omega)) div
  exact False.elim ((by decide : ¬ (2:Nat)^4 ∣ 2^3) l)

def startExp : Nat → Nat
  | 1 => 1
  | 2 => 2
  | 3 | 4 => 3
  | 5 => 4
  | _ => 5

private theorem example_start : ∀ i : Fin 7,
    prefixExp gates (fun j => decide (j=0)) (i.val+1+2) = startExp (i.val+1) := by
  decide +kernel

private theorem short_upper (z : Row) (hz : z 0 = true) (h : Nat) (lo : 1 ≤ h) (hi : h ≤ 7) :
    prefixExp gates z (h+2) ≤ startExp h := by
  by_cases four : h = 4
  · subst h; exact width4 z hz
  by_cases two : h = 2
  · subst h
    have u := upper z hz 1
    have v := Rule30GateClocks.prefixExp_succ_cases gates z 3
    change prefixExp gates z 3 ≤ 1 at u
    change prefixExp gates z (3+1) ≤ 2
    omega
  apply Nat.le_trans (upper z hz h)
  obtain rfl | rfl | rfl | rfl | rfl : h=1 ∨ h=3 ∨ h=5 ∨ h=6 ∨ h=7 := by omega
  all_goals decide +kernel

/-- Least positive periods in the length of the stripe, for h from one
through seven, are 2, 4, 8, 8, 16, 32, 32 respectively. -/
theorem short_periods {K m h p : Nat} (wide : 7*m+2 ≤ K) (short : h < 4*m)
    (lo : 1 ≤ h) (hi : h ≤ 7) : Repeats K h p ↔ 2 ^ startExp h ∣ p := by
  rw [divides_iff wide short lo]
  constructor
  · intro u
    have w := u (fun j => decide (j=0)) rfl
    have r := example_start ⟨h-1,by omega⟩
    simp only [Nat.sub_add_cancel lo] at r
    rwa [r] at w
  intro v z hz
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (short_upper z hz h lo hi)) v

end CodeClock

end

end Rule30Submission.WesternReferences

/-!
A finite prefix-tree consequence of the forbidden western quartet in
Gareth Herbert's Rule30Submission.WesternReferences (#719), SeedBudget.no_alternation.
A binary language with at least 17 six-bit extensions of one prefix
contains a reference and three first departures at depths d,d+2,d+4
for d equal to the prefix depth or one greater.
-/

namespace Rule30Submission.WesternForkBudget

inductive Trie
  | dead
  | leaf
  | node (l r : Trie)
deriving DecidableEq

def mass : Trie → Nat
  | .dead => 0
  | .leaf => 1
  | .node l r => mass l + mass r

def fork (l r : Trie) : Bool := decide (0 < mass l ∧ 0 < mass r)

abbrev Trace := List Bool × List Bool

def traces : Trie → List Trace
  | .dead => []
  | .leaf => [([],[])]
  | .node l r =>
    ((traces l).map (fun p => (false::p.1, fork l r::p.2))) ++
    ((traces r).map (fun p => (true::p.1, fork l r::p.2)))

theorem mass_traces (t : Trie) : mass t = (traces t).length := by
  induction t <;> simp_all [mass,traces]

def cost : List Bool → Nat
  | [] => 0
  | b::w => (if b then 1 else 0)+cost w

/-- A binary tree with at most k genuine decisions on each root-to-leaf
path has no more than 2^k leaves, regardless of unary nodes. -/
theorem mass_le (t : Trie) (k : Nat)
    (h : ∀ p ∈ traces t, cost p.2 ≤ k) : mass t ≤ 2^k := by
  induction t generalizing k with
  | dead => simp [mass]
  | leaf => exact Nat.two_pow_pos k
  | node l r ihl ihr =>
    have hl (p : Trace) (hp : p ∈ traces l) :
        cost (fork l r::p.2) ≤ k :=
      h (false::p.1,fork l r::p.2) (by simp only [traces,List.mem_append,List.mem_map]; exact Or.inl ⟨p,hp,rfl⟩)
    have hr (p : Trace) (hp : p ∈ traces r) :
        cost (fork l r::p.2) ≤ k :=
      h (true::p.1,fork l r::p.2) (by simp only [traces,List.mem_append,List.mem_map]; exact Or.inr ⟨p,hp,rfl⟩)
    by_cases hz : mass l = 0
    · simpa [mass,hz] using ihr k (fun p hp => by simpa [cost,fork,hz] using hr p hp)
    by_cases hw : mass r = 0
    · simpa [mass,hw] using ihl k (fun p hp => by simpa [cost,fork,hw] using hl p hp)
    have F : fork l r = true := by simp [fork,show 0<mass l by omega,show 0<mass r by omega]
    have hn : k>0 := by
      cases eq : traces l with
      | nil =>
        have e := mass_traces l
        simp [eq] at e
        contradiction
      | cons p ps =>
        have e := hl p (by simp [eq])
        simp [F,cost] at e
        omega
    have L := ihl (k-1) (fun p hp => by have e := hl p hp; simp [F,cost] at e; omega)
    have R := ihr (k-1) (fun p hp => by have e := hr p hp; simp [F,cost] at e; omega)
    change mass l+mass r ≤ 2^k
    rw [show k=k-1+1 by omega,Nat.pow_succ]
    omega

def build (p : List Bool → Bool) : Nat → Trie
  | 0 => if p [] then .leaf else .dead
  | n+1 => .node (build (fun w => p (false::w)) n) (build (fun w => p (true::w)) n)

theorem sound (p : List Bool → Bool) (n : Nat) (w flags : List Bool)
    (h : (w,flags) ∈ traces (build p n)) :
    p w = true ∧ w.length=n ∧ flags.length=n := by
  induction n generalizing p w flags with
  | zero =>
    cases h0 : p [] <;> simp [build,h0,traces] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨h0,rfl,rfl⟩
  | succ n ih =>
    simp only [build,traces,List.mem_append,List.mem_map] at h
    rcases h with ⟨⟨w',f'⟩,hp,he⟩ | ⟨⟨w',f'⟩,hp,he⟩ <;>
      injection he with ew ef <;> subst w <;> subst flags
    · obtain ⟨a,b,c⟩ := ih _ _ _ hp
      exact ⟨a,by simp [b],by simp [c]⟩
    · obtain ⟨a,b,c⟩ := ih _ _ _ hp
      exact ⟨a,by simp [b],by simp [c]⟩

theorem complete (p : List Bool → Bool) (n : Nat) (w : List Bool)
    (hl : w.length=n) (h : p w=true) : ∃ f, (w,f)∈traces (build p n) := by
  induction n generalizing p w with
  | zero =>
    have e : w=[] := List.length_eq_zero_iff.mp hl
    subst w
    exact ⟨[],by simp [build,h,traces]⟩
  | succ n ih =>
    cases w with
    | nil => simp at hl
    | cons b w =>
      have W : w.length=n := by simpa using hl
      cases b
      · obtain ⟨f,hf⟩ := ih (fun w => p (false::w)) w W h
        refine ⟨fork (build (fun w => p (false::w)) n) (build (fun w => p (true::w)) n)::f,?_⟩
        simp only [build,traces,List.mem_append,List.mem_map]
        exact Or.inl ⟨(w,f),hf,rfl⟩
      · obtain ⟨f,hf⟩ := ih (fun w => p (true::w)) w W h
        refine ⟨fork (build (fun w => p (false::w)) n) (build (fun w => p (true::w)) n)::f,?_⟩
        simp only [build,traces,List.mem_append,List.mem_map]
        exact Or.inr ⟨(w,f),hf,rfl⟩

def Departure (u v : List Bool) (d : Nat) : Prop :=
  (∀ i < d, u[i]? = v[i]?) ∧ u[d]? ≠ v[d]?

theorem fork_gives_departure (p : List Bool → Bool) (n : Nat) (w flags : List Bool)
    (h : (w,flags) ∈ traces (build p n)) (d : Nat) (hd : flags[d]? = some true) :
    ∃ v, p v=true ∧ v.length=n ∧ Departure v w d := by
  induction n generalizing p w flags d with
  | zero =>
    have e := (sound p 0 w flags h).2.2
    have ef : flags=[] := List.length_eq_zero_iff.mp e
    simp [ef] at hd
  | succ n ih =>
    simp only [build,traces,List.mem_append,List.mem_map] at h
    rcases h with ⟨⟨w',f'⟩,hp,he⟩ | ⟨⟨w',f'⟩,hp,he⟩ <;>
      injection he with ew ef <;> subst w <;> subst flags
    · cases d with
      | zero =>
        change some (fork (build (fun w => p (false::w)) n) (build (fun w => p (true::w)) n)) = _ at hd
        have E := Option.some.inj hd
        have H := (of_decide_eq_true E).2
        rw [mass_traces] at H
        cases hh : traces (build (fun w => p (true::w)) n) with
        | nil => simp [hh] at H
        | cons a rest =>
          have ha : a ∈ traces (build (fun w => p (true::w)) n) := by simp [hh]
          obtain ⟨a1,a2,_⟩ := sound _ _ _ _ ha
          exact ⟨true::a.1,a1,by simp [a2],by simp [Departure]⟩
      | succ d =>
        obtain ⟨v,hv,hl,eq,ne⟩ := ih (fun w => p (false::w)) w' f' hp d (by simpa using hd)
        refine ⟨false::v,hv,by simp [hl],?_,by simpa using ne⟩
        intro i hi
        cases i with
        | zero => rfl
        | succ i => exact eq i (by omega)
    · cases d with
      | zero =>
        change some (fork (build (fun w => p (false::w)) n) (build (fun w => p (true::w)) n)) = _ at hd
        have E := Option.some.inj hd
        have H := (of_decide_eq_true E).1
        rw [mass_traces] at H
        cases hh : traces (build (fun w => p (false::w)) n) with
        | nil => simp [hh] at H
        | cons a rest =>
          have ha : a ∈ traces (build (fun w => p (false::w)) n) := by simp [hh]
          obtain ⟨a1,a2,_⟩ := sound _ _ _ _ ha
          exact ⟨false::a.1,a1,by simp [a2],by simp [Departure]⟩
      | succ d =>
        obtain ⟨v,hv,hl,eq,ne⟩ := ih (fun w => p (true::w)) w' f' hp d (by simpa using hd)
        refine ⟨true::v,hv,by simp [hl],?_,by simpa using ne⟩
        intro i hi
        cases i with
        | zero => rfl
        | succ i => exact eq i (by omega)

theorem six_flags (f : List Bool) (h : f.length=6) (z : 4<cost f) :
    ∃ d ≤ 1, f[d]? = some true ∧ f[d+2]? = some true ∧ f[d+4]? = some true := by
  have E : ∀ a b c d e f : Bool, 4<cost [a,b,c,d,e,f] →
      (a=true ∧ c=true ∧ e=true) ∨ (b=true ∧ d=true ∧ f=true) := by decide +kernel
  rcases f with _ | ⟨a,f⟩
  · simp at h
  rcases f with _ | ⟨b,f⟩
  · simp at h
  rcases f with _ | ⟨c,f⟩
  · simp at h
  rcases f with _ | ⟨d,f⟩
  · simp at h
  rcases f with _ | ⟨e,f⟩
  · simp at h
  rcases f with _ | ⟨g,f⟩
  · simp at h
  have H : f=[] := List.length_eq_zero_iff.mp (by simpa using h)
  subst f
  rcases E _ _ _ _ _ _ z with ⟨a,c,e⟩ | ⟨b,d,g⟩
  · exact ⟨0,by decide,by simpa using a,by simpa using c,by simpa using e⟩
  · exact ⟨1,by decide,by simpa using b,by simpa using d,by simpa using g⟩

/-- More than sixteen six-bit continuations force three same-parity
first departures from a single realized reference. -/
theorem quartet_of_seventeen (p : List Bool → Bool) (h : 16 < mass (build p 6)) :
    ∃ w d, d≤1 ∧ p w=true ∧ w.length=6 ∧
      ∃ a b c, p a=true ∧ p b=true ∧ p c=true ∧
        a.length=6 ∧ b.length=6 ∧ c.length=6 ∧
        Departure a w d ∧ Departure b w (d+2) ∧ Departure c w (d+4) := by
  classical
  have H : ∃ w f, (w,f) ∈ traces (build p 6) ∧ 4 < cost f := by
    apply Classical.byContradiction
    intro hn
    have e := mass_le (build p 6) 4 (fun v hv => by
      apply Nat.le_of_not_gt
      intro hk
      exact hn ⟨v.1,v.2,hv,hk⟩)
    exact (Nat.not_lt_of_ge e) h
  obtain ⟨w,f,hm,hf⟩ := H
  obtain ⟨hw,hl,fl⟩ := sound p 6 w f hm
  obtain ⟨d,hd,h0,h1,h2⟩ := six_flags f fl hf
  obtain ⟨a,ap,al,ad⟩ := fork_gives_departure p 6 w f hm d h0
  obtain ⟨b,bp,bl,bd⟩ := fork_gives_departure p 6 w f hm (d+2) h1
  obtain ⟨c,cp,cl,cd⟩ := fork_gives_departure p 6 w f hm (d+4) h2
  exact ⟨w,d,hd,hw,hl,a,b,c,ap,bp,cp,al,bl,cl,ad,bd,cd⟩

theorem words_nodup (t : Trie) : ((traces t).map Prod.fst).Nodup := by
  induction t with
  | dead => simp [traces]
  | leaf => simp [traces]
  | node l r ihl ihr =>
    simp only [traces,List.map_append,List.map_map,Function.comp_def,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · have h := List.pairwise_map.mp ihl
      apply List.pairwise_map.mpr
      exact h.imp (fun ne eq => ne (List.cons.inj eq).2)
    · have h := List.pairwise_map.mp ihr
      apply List.pairwise_map.mpr
      exact h.imp (fun ne eq => ne (List.cons.inj eq).2)
    · intro a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      simp

theorem words_exact (p : List Bool → Bool) (n : Nat) (w : List Bool) :
    w ∈ (traces (build p n)).map Prod.fst ↔ p w=true ∧ w.length=n := by
  constructor
  · intro h
    obtain ⟨⟨v,f⟩,hv,rfl⟩ := List.mem_map.mp h
    exact ⟨(sound p n v f hv).1,(sound p n v f hv).2.1⟩
  · rintro ⟨hp,hl⟩
    obtain ⟨f,hf⟩ := complete p n w hl hp
    exact List.mem_map.mpr ⟨(w,f),hf,rfl⟩

/-- The bound sixteen is sharp as a statement about binary prefix trees:
fix the last two bits, and leave the first four unconstrained. -/
theorem sharp_binary_example :
    mass (build (fun w => (w[4]? == some false) && (w[5]? == some false)) 6) = 16 := by
  decide +kernel

open Rule30Submission.WesternReferences
open Recurrent (west Prefix Word)

def sixAt (age depth : Nat) : List Bool :=
  (List.range 6).map (fun n => west age (depth+n))

/-- The suffixes of length six realized at late ages after a given prefix. -/
noncomputable def continuations (A D : Nat) (r : Word) (w : List Bool) : Bool := by
  classical
  exact decide (∃ t ≥ A, Prefix (west t) r D ∧ sixAt t D = w)

theorem continuation_iff {A D : Nat} {r : Word} {w : List Bool} :
    continuations A D r w = true ↔ ∃ t ≥ A, Prefix (west t) r D ∧ sixAt t D = w := by
  classical
  simp [continuations]

theorem sixAt_bit (s D j : Nat) (hj : j<6) :
    (sixAt s D)[j]? = some (west s (D+j)) := by
  simp [sixAt,hj]

private theorem lift_departure {D s t e : Nat} {r : Word}
    (hs : Prefix (west s) r D) (ht : Prefix (west t) r D) (he : e<6)
    (h : Departure (sixAt s D) (sixAt t D) e) :
    Recurrent.Departure (west s) (west t) (D+e) := by
  constructor
  · intro j hj
    by_cases H : j < D
    · exact (hs j H).trans (ht j H).symm
    · have E := h.1 (j-D) (by omega)
      rw [sixAt_bit _ _ _ (by omega),sixAt_bit _ _ _ (by omega),
        show D+(j-D)=j by omega] at E
      exact Option.some.inj E
  · intro E
    apply h.2
    rw [sixAt_bit _ _ _ he,sixAt_bit _ _ _ he,E]

theorem seed_quartet {A D : Nat} (hD : 14≤D) {r : Word}
    (h : 16 < mass (build (continuations A D r) 6)) :
    ∃ d ≥ 14, ∃ s ≥ A, ∃ t ≥ A, ∃ u ≥ A, ∃ v ≥ A,
      Recurrent.Departure (west s) (west v) d ∧
      Recurrent.Departure (west t) (west v) (d+2) ∧
      Recurrent.Departure (west u) (west v) (d+4) := by
  obtain ⟨w,e,he,hw,_,a,b,c,ha,hb,hc,_,_,_,da,db,dc⟩ :=
    quartet_of_seventeen (continuations A D r) h
  obtain ⟨s,hs,sp,rfl⟩ := continuation_iff.mp ha
  obtain ⟨t,ht,tp,rfl⟩ := continuation_iff.mp hb
  obtain ⟨u,hu,up,rfl⟩ := continuation_iff.mp hc
  obtain ⟨v,hv,vp,rfl⟩ := continuation_iff.mp hw
  refine ⟨D+e,by omega,s,hs,t,ht,u,hu,v,hv, lift_departure sp vp (by omega) da, ?_, ?_⟩
  · simpa only [Nat.add_assoc] using lift_departure tp vp (show e+2<6 by omega) db
  · simpa only [Nat.add_assoc] using lift_departure up vp (show e+4<6 by omega) dc

/-- At every depth at least fourteen, any given late western prefix
of a singleton with eventually alternating centre has at most sixteen
distinct six-bit extensions. -/
theorem late_extension_budget {T A D : Nat} (alt : Rule30AlternatingArrivals.AltCenter T)
    (hA : T+70≤A) (hD : 14≤D) (r : Word) :
    mass (build (continuations A D r) 6) ≤ 16 := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨d,hd,s,hs,t,ht,u,hu,v,hv,da,db,dc⟩ := seed_quartet hD h
  exact SeedBudget.exclude alt hd (by omega) (by omega) (by omega) (by omega)
    da db dc (fun _ _ => rfl)

/-- To rule out eventual alternation, it suffices to find seventeen
six-bit continuations of a single late prefix after every age cutoff. -/
theorem no_alternation_of_late_seventeen
    (h : ∀ A, ∃ D ≥ 14, ∃ r : Word, 16 < mass (build (continuations A D r) 6)) :
    ¬ ∃ T, Rule30AlternatingArrivals.AltCenter T := by
  rintro ⟨T,alt⟩
  obtain ⟨D,hD,r,hr⟩ := h (T+70)
  exact (Nat.not_lt_of_ge (late_extension_budget alt (by omega) hD r)) hr

end Rule30Submission.WesternForkBudget

/-!
# Rule 30: western growth budget under eventual alternation

Two consequences of the forbidden western quartet (`Rule30Submission.WesternReferences.SeedBudget.exclude`)
and of its counting form (`Rule30Submission.WesternForkBudget.late_extension_budget`).

* `no_alternation_of_limit_quartet`: the quartet may be taken among *limit words*. If one limit
  word `R` of the late western words has three limit siblings departing from it at depths `d`,
  `d+2` and `d+4`, `d ≥ 14`, the centre does not eventually alternate. No age cutoff appears:
  limit words are approached after every cutoff.
* `growth_step`, `growth_bound`, `late_count_le`: let `lateCount A n` be the number of distinct
  words of length `n` that are prefixes of `west t` for some age `t ≥ A`. Under eventual
  alternation, from the uniform-entry deadline on, `lateCount A (D+6) ≤ 16 * lateCount A D` for
  `D ≥ 14`, hence `lateCount A (14+6k) ≤ 2^(14+4k)`: the late western words grow at rate at most
  `2^(2/3)` per cell, against `2` for all words.
* `no_alternation_of_growth`: more than `2^(14+4k)` late western words of length `14+6k`, for some
  `k` after every age cutoff, exclude an eventually alternating centre.

None of these statements settles a prize problem: the hypotheses of the criteria are not proved here.
-/

namespace Rule30Submission.WesternGrowthBudget

open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.WesternForkBudget
open Rule30Submission.WesternReferences

local notation "west" => Rule30Submission.WesternReferences.Recurrent.west
local notation "Word" => Rule30Submission.WesternReferences.Recurrent.Word
local notation "Departure" => Rule30Submission.WesternReferences.Recurrent.Departure
local notation "Limit" => Rule30Submission.WesternReferences.Recurrent.Limit

/-! ## Limit words -/

private theorem late_departure {S R : Word} {d n A : Nat} (hn : d+1 ≤ n)
    (l : Limit west (fun _ => True) S) (p : Departure S R d) :
    ∃ s ≥ A, Departure (west s) R d := by
  obtain ⟨s,hs,_,v⟩ := l n A
  exact ⟨s,hs,fun j hj => (v j (by omega)).trans (p.1 j hj),
    fun e => p.2 ((v d (by omega)).symm.trans e)⟩

/-- A limit word with three limit siblings at depths `d`, `d+2`, `d+4` rules out an eventually
alternating centre. -/
theorem no_alternation_of_limit_quartet {R S₁ S₂ S₃ : Word} {d : Nat} (hd : 14 ≤ d)
    (lR : Limit west (fun _ => True) R) (l₁ : Limit west (fun _ => True) S₁)
    (l₂ : Limit west (fun _ => True) S₂) (l₃ : Limit west (fun _ => True) S₃)
    (p₁ : Departure S₁ R d) (p₂ : Departure S₂ R (d+2)) (p₃ : Departure S₃ R (d+4)) :
    ¬ ∃ T, Rule30AlternatingArrivals.AltCenter T := by
  rintro ⟨T,alt⟩
  obtain ⟨v,hv,_,pv⟩ := lR (d+5) (T+70)
  obtain ⟨s,hs,ps⟩ := late_departure (A := T+70) (Nat.le_refl _) l₁ p₁
  obtain ⟨t,ht,pt⟩ := late_departure (A := T+70) (Nat.le_refl _) l₂ p₂
  obtain ⟨u,hu,pu⟩ := late_departure (A := T+70) (Nat.le_refl _) l₃ p₃
  exact SeedBudget.exclude alt hd hs ht hu hv ps pt pu pv

/-! ## Counting late western words -/

/-- `w` is the prefix of some western word at age at least `A`. -/
noncomputable def late (A : Nat) (w : List Bool) : Bool := by
  classical
  exact decide (∃ t ≥ A, ∀ j < w.length, w[j]? = some (west t j))

theorem late_iff {A : Nat} {w : List Bool} :
    late A w = true ↔ ∃ t ≥ A, ∀ j < w.length, w[j]? = some (west t j) := by
  classical
  simp [late]

/-- The number of distinct late western words of length `n`. -/
noncomputable def lateCount (A n : Nat) : Nat := mass (build (late A) n)

/-- `lateCount` counts exactly the late western words of length `n`, each once. -/
theorem lateCount_spec (A n : Nat) :
    ∃ L : List (List Bool), L.Nodup ∧ L.length = lateCount A n ∧
      ∀ w, w ∈ L ↔ late A w = true ∧ w.length = n :=
  ⟨(traces (build (late A) n)).map Prod.fst, words_nodup _,
    by simp [lateCount, mass_traces], words_exact (late A) n⟩

theorem mass_build_le_pow (p : List Bool → Bool) (n : Nat) : mass (build p n) ≤ 2^n := by
  induction n generalizing p with
  | zero => cases h : p [] <;> simp [build, h, mass]
  | succ n ih =>
    have a := ih (fun w => p (false::w))
    have b := ih (fun w => p (true::w))
    simp only [build, mass, Nat.pow_succ]
    omega

theorem mass_build_mono {p q : List Bool → Bool} (n : Nat)
    (h : ∀ w, w.length = n → p w = true → q w = true) :
    mass (build p n) ≤ mass (build q n) := by
  induction n generalizing p q with
  | zero =>
    cases hp : p [] with
    | false => simp [build, hp, mass]
    | true => simp [build, hp, h [] rfl hp, mass]
  | succ n ih =>
    have a := ih (p := fun w => p (false::w)) (q := fun w => q (false::w))
      (fun w hw => h (false::w) (by simp [hw]))
    have b := ih (p := fun w => p (true::w)) (q := fun w => q (true::w))
      (fun w hw => h (true::w) (by simp [hw]))
    simp only [build, mass]
    omega

/-- Splitting a prefix tree at depth `m`: if every subtree below a word of length `m` has at most
`c` leaves, and is empty unless the word satisfies `q`, the whole tree has at most `c` times as
many leaves as the tree of `q`. -/
theorem mass_build_split (c k : Nat) : ∀ (m : Nat) (p q : List Bool → Bool),
    (∀ u, u.length = m → mass (build (fun w => p (u ++ w)) k) ≤ c) →
    (∀ u, u.length = m → q u = false → mass (build (fun w => p (u ++ w)) k) = 0) →
    mass (build p (m + k)) ≤ c * mass (build q m)
  | 0, p, q, hc, hz => by
    have e : build p (0 + k) = build (fun w => p ([] ++ w)) k := by simp
    rw [e]
    cases hq : q [] with
    | false =>
      have z := hz [] rfl hq
      simp only [List.nil_append] at z ⊢
      simp [z]
    | true => simpa [build, hq, mass] using hc [] rfl
  | m+1, p, q, hc, hz => by
    have a := mass_build_split c k m (fun w => p (false::w)) (fun w => q (false::w))
      (fun u hu => by simpa using hc (false::u) (by simp [hu]))
      (fun u hu hq => by simpa using hz (false::u) (by simp [hu]) hq)
    have b := mass_build_split c k m (fun w => p (true::w)) (fun w => q (true::w))
      (fun u hu => by simpa using hc (true::u) (by simp [hu]))
      (fun u hu hq => by simpa using hz (true::u) (by simp [hu]) hq)
    rw [show m + 1 + k = (m + k) + 1 by omega]
    simp only [build, mass, Nat.mul_add]
    omega

theorem mass_build_eq_zero {p : List Bool → Bool} {n : Nat}
    (h : ∀ w, w.length = n → p w = false) : mass (build p n) = 0 := by
  have e := mass_build_mono (p := p) (q := fun _ => false) n
    (fun w hw hp => by rw [h w hw] at hp; exact hp)
  have z : ∀ m, mass (build (fun _ => false) m) = 0 := by
    intro m
    induction m with
    | zero => simp [build, mass]
    | succ m ih => simp only [build, mass]; omega
  have := z n
  omega

private theorem late_prefix {A : Nat} {u w : List Bool} (h : late A (u ++ w) = true) :
    late A u = true := by
  obtain ⟨t,ht,v⟩ := late_iff.mp h
  refine late_iff.mpr ⟨t,ht,fun j hj => ?_⟩
  rw [← List.getElem?_append_left hj]
  exact v j (by simp; omega)

private theorem late_continuation {A D : Nat} {u w : List Bool} (hu : u.length = D)
    (hw : w.length = 6) (h : late A (u ++ w) = true) :
    continuations A D (fun j => u.getD j false) w = true := by
  obtain ⟨t,ht,v⟩ := late_iff.mp h
  refine continuation_iff.mpr ⟨t,ht,fun j hj => ?_,?_⟩
  · have e := v j (by simp; omega)
    rw [List.getElem?_append_left (by omega)] at e
    simp [List.getD_eq_getElem?_getD, e]
  · apply List.ext_getElem?
    intro i
    by_cases hi : i < 6
    · rw [sixAt_bit _ _ _ hi]
      have e := v (D+i) (by simp; omega)
      rw [List.getElem?_append_right (by omega), show D+i-u.length = i by omega] at e
      exact e.symm
    · have l : (sixAt t D).length = 6 := by simp [sixAt]
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Six more cells multiply the number of late western words by at most sixteen. -/
theorem growth_step {T A D : Nat} (alt : Rule30AlternatingArrivals.AltCenter T)
    (hA : T+70 ≤ A) (hD : 14 ≤ D) :
    lateCount A (D+6) ≤ 16 * lateCount A D := by
  apply mass_build_split 16 6 D (late A) (late A)
  · intro u hu
    calc mass (build (fun w => late A (u ++ w)) 6)
        ≤ mass (build (continuations A D (fun j => u.getD j false)) 6) :=
          mass_build_mono 6 (fun w hw h => late_continuation hu hw h)
      _ ≤ 16 := late_extension_budget alt hA hD _
  · intro u _ hq
    apply mass_build_eq_zero
    intro w _
    cases h : late A (u ++ w) with
    | false => rfl
    | true => rw [late_prefix h] at hq; exact hq

theorem growth_bound {T A D : Nat} (alt : Rule30AlternatingArrivals.AltCenter T)
    (hA : T+70 ≤ A) (hD : 14 ≤ D) (k : Nat) :
    lateCount A (D+6*k) ≤ 16^k * lateCount A D := by
  induction k with
  | zero => simp
  | succ k ih =>
    have s := growth_step alt hA (show 14 ≤ D+6*k by omega)
    rw [show D+6*(k+1) = D+6*k+6 by omega, Nat.pow_succ]
    calc lateCount A (D+6*k+6) ≤ 16 * lateCount A (D+6*k) := s
      _ ≤ 16 * (16^k * lateCount A D) := Nat.mul_le_mul_left 16 ih
      _ = 16^k * 16 * lateCount A D := by
        rw [← Nat.mul_assoc, Nat.mul_comm 16 (16^k)]

/-- Under eventual alternation the late western words of length `14+6k` number at most
`2^(14+4k)`: growth rate at most `2^(2/3)` per cell. -/
theorem late_count_le {T A : Nat} (alt : Rule30AlternatingArrivals.AltCenter T)
    (hA : T+70 ≤ A) (k : Nat) :
    lateCount A (14+6*k) ≤ 2^(14+4*k) := by
  have g := growth_bound alt hA (Nat.le_refl 14) k
  have b := mass_build_le_pow (late A) 14
  have e : 2^(14+4*k) = 16^k * 2^14 := by
    rw [Nat.pow_add, Nat.mul_comm, Nat.pow_mul]
  rw [e]
  exact Nat.le_trans g (Nat.mul_le_mul_left _ b)

/-- To rule out eventual alternation, it suffices that after every age cutoff, for some `k`, more
than `2^(14+4k)` distinct western words of length `14+6k` occur. -/
theorem no_alternation_of_growth
    (h : ∀ A, ∃ k, 2^(14+4*k) < lateCount A (14+6*k)) :
    ¬ ∃ T, Rule30AlternatingArrivals.AltCenter T := by
  rintro ⟨T,alt⟩
  obtain ⟨k,hk⟩ := h (T+70)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hk (late_count_le alt (Nat.le_refl _) k))

end Rule30Submission.WesternGrowthBudget

/-!
# Rule 30: under eventual alternation the west is read from the gate at white ticks

Assume the singleton's centre alternates from tick `T` on, black first
(`Rule30AlternatingArrivals.AltCenter T`).

* `centre_of_alt`, `west_cell_black`, `west_cell_white`: from `T` on, the cell at site `−1` is black at
  every black tick, and is the complement of the cell at site `1` at every white tick.
* `west_prefix_of_gates`: two ages `s, t ≥ T` of the same parity whose site-`1` cells agree at the
  white ticks of the next `n` ticks have the same `n` western cells. This is
  `Rule30Submission.WesternReferences.Visibility.prefix_iff`, with the gate `centre || site 1` equal to `1` at
  every black tick.
* `late_count_le_gate`: hence at most `2^(1 + (n+1)/2)` distinct western words of length `n` occur at
  ages `≥ T`: one parity bit and `(n+1)/2` gate bits. The growth rate is at most `√2` per cell. This
  supersedes `Rule30Submission.WesternGrowthBudget.late_count_le` (rate `2^(2/3)`), with no deadline.
* `no_alternation_of_dense_west`: more than `2^(1 + (n+1)/2)` distinct late western words of some
  length `n`, after every age cutoff, exclude an eventually alternating centre.

The hypothesis of the criterion is not proved here. By `Visibility.prefix_iff` it asks for the joint
complexity of the gate sequence and the centre to exceed `2^(n/2+1)`; for the singleton this is
expected (the late western words of length 20 at ages 1000 to 600000 are 456371, against the bound
2048) but no proof is known. None of these statements settles a prize problem.
-/

namespace Rule30Submission.WesternGateBudget

open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.WesternForkBudget Rule30Submission.WesternGrowthBudget
open Rule30Submission.WesternReferences

local notation "west" => Rule30Submission.WesternReferences.Recurrent.west
local notation "AltCenter" => Ruliology.CellularAutomata.Rule30AlternatingArrivals.AltCenter

/-! ## The two columns beside the centre -/

theorem centre_of_alt {T s : Nat} (alt : AltCenter T) (hs : T ≤ s) :
    cell s 0 = decide ((s-T)%2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one (s-T) with h | h
  · have a := (alt ((s-T)/2)).1
    rw [show T+2*((s-T)/2) = s by omega] at a
    simp [a, h]
  · have a := (alt ((s-T)/2)).2
    rw [show T+2*((s-T)/2)+1 = s by omega] at a
    simp [a, h]

private theorem centre_step (s : Nat) :
    cell (s+1) 0 = (cell s (-1) ^^ (cell s 0 || cell s 1)) := rfl

/-- At a black tick, site `−1` is black. -/
theorem west_cell_black {T s : Nat} (alt : AltCenter T) (hs : T ≤ s) (h : (s-T)%2 = 0) :
    cell s (-1) = true := by
  have a := centre_step s
  rw [centre_of_alt alt hs, centre_of_alt alt (s := s+1) (by omega)] at a
  have b : (s+1-T)%2 = 1 := by omega
  simp [h, b] at a
  exact a

/-- At a white tick, site `−1` is the complement of site `1`. -/
theorem west_cell_white {T s : Nat} (alt : AltCenter T) (hs : T ≤ s) (h : (s-T)%2 = 1) :
    cell s (-1) = !cell s 1 := by
  have a := centre_step s
  rw [centre_of_alt alt hs, centre_of_alt alt (s := s+1) (by omega)] at a
  have b : (s+1-T)%2 = 0 := by omega
  simp [h, b] at a
  cases e : cell s 1 <;> cases f : cell s (-1) <;> simp_all

/-- Same parity and the same site-`1` cells at the white ticks give the same western prefix. -/
theorem west_prefix_of_gates {T s t n : Nat} (alt : AltCenter T) (hs : T ≤ s) (ht : T ≤ t)
    (par : (s-T)%2 = (t-T)%2)
    (g : ∀ k < n, (s+k-T)%2 = 1 → cell (s+k) 1 = cell (t+k) 1) :
    ∀ j < n, west s j = west t j := by
  have cen (k : Nat) : cell (s+k) 0 = cell (t+k) 0 := by
    rw [centre_of_alt alt (by omega), centre_of_alt alt (by omega),
      show (s+k-T)%2 = (t+k-T)%2 by omega]
  have c : Visibility.Agree (shift cell s) (shift cell t) n := fun k _ => cen k
  have p := (Visibility.prefix_iff (shift_rule SeedFamilies.physical s)
    (shift_rule SeedFamilies.physical t) c).mpr (by
      intro k hk
      unfold Visibility.gate shift
      rw [cen k]
      rcases Nat.mod_two_eq_zero_or_one (s+k-T) with h | h
      · rw [centre_of_alt alt (show T ≤ t+k by omega), show (t+k-T)%2 = 0 by omega]
        simp
      · rw [g k hk h])
  intro j hj
  exact p j hj

/-! ## Counting -/

theorem length_le_of_inj {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) :
    ∀ (L : List α) (K : List β), L.Nodup →
      (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (∀ x ∈ L, f x ∈ K) → L.length ≤ K.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: L, K, nd, inj, mem => by
    obtain ⟨na, nd'⟩ := List.nodup_cons.mp nd
    have ka := mem a (by simp)
    have ih := length_le_of_inj f L (K.erase (f a)) nd'
      (fun x hx y hy e => inj x (by simp [hx]) y (by simp [hy]) e)
      (fun x hx => (List.mem_erase_of_ne (fun e => na (by
        rw [← inj x (by simp [hx]) a (by simp) e]; exact hx))).mpr (mem x (by simp [hx])))
    rw [List.length_erase_of_mem ka] at ih
    have := List.length_pos_of_mem ka
    simp only [List.length_cons]
    omega

/-- The offset of the first white tick from age `t`. -/
def offset (T t : Nat) : Nat := if (t-T)%2 = 0 then 1 else 0

/-- One parity bit, then site `1` at the white ticks from age `t` on. -/
def code (T n t : Nat) : List Bool :=
  decide ((t-T)%2 = 0) :: (List.range ((n+1)/2)).map (fun i => cell (t + offset T t + 2*i) 1)

theorem code_length (T n t : Nat) : (code T n t).length = 1 + (n+1)/2 := by
  simp [code, Nat.add_comm]

theorem west_of_code {T n s t : Nat} (alt : AltCenter T) (hs : T ≤ s) (ht : T ≤ t)
    (e : code T n s = code T n t) : ∀ j < n, west s j = west t j := by
  obtain ⟨e1, e2⟩ := List.cons.inj e
  have par : (s-T)%2 = (t-T)%2 := by
    rcases Nat.mod_two_eq_zero_or_one (s-T) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (t-T) with h' | h' <;> simp_all
  have off : offset T s = offset T t := by simp [offset, par]
  apply west_prefix_of_gates alt hs ht par
  intro k hk w
  let i := (k - offset T s)/2
  have hi : i < (n+1)/2 := by
    unfold i offset; split <;> omega
  have hk' : k = offset T s + 2*i := by
    unfold i offset; split <;> omega
  have q := congrArg (fun l => l[i]?) e2
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at q
  rw [hk', ← Nat.add_assoc, ← Nat.add_assoc, q, off]

/-- Under eventual alternation, at most `2^(1 + (n+1)/2)` western words of length `n` occur at ages
`≥ T`. -/
theorem late_count_le_gate {T A : Nat} (alt : AltCenter T) (hA : T ≤ A) (n : Nat) :
    lateCount A n ≤ 2^(1 + (n+1)/2) := by
  classical
  obtain ⟨L, nd, len, mem⟩ := lateCount_spec A n
  rw [← len]
  let age : List Bool → Nat := fun w =>
    if h : late A w = true then Classical.choose (late_iff.mp h) else 0
  have age_spec (w : List Bool) (h : late A w = true) :
      age w ≥ A ∧ ∀ j < w.length, w[j]? = some (west (age w) j) := by
    have := Classical.choose_spec (late_iff.mp h)
    simp only [age, h, ↓reduceDIte]
    exact this
  let K := (traces (build (fun _ => true) (1 + (n+1)/2))).map Prod.fst
  have hK : K.length ≤ 2^(1 + (n+1)/2) := by
    have := mass_build_le_pow (fun _ => true) (1 + (n+1)/2)
    simp only [K, List.length_map, ← mass_traces]
    exact this
  refine Nat.le_trans (length_le_of_inj (fun w => code T n (age w)) L K nd ?_ ?_) hK
  · intro x hx y hy e
    obtain ⟨lx, nx⟩ := mem x |>.mp hx
    obtain ⟨ly, ny⟩ := mem y |>.mp hy
    obtain ⟨ax, sx⟩ := age_spec x lx
    obtain ⟨ay, sy⟩ := age_spec y ly
    have w := west_of_code alt (by omega) (by omega) e
    apply List.ext_getElem?
    intro j
    by_cases hj : j < n
    · rw [sx j (by omega), sy j (by omega), w j hj]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · intro x _
    exact (words_exact _ _ _).mpr ⟨rfl, code_length T n _⟩

/-- Enough distinct late western words, after every cutoff, exclude an eventually alternating
centre. -/
theorem no_alternation_of_dense_west
    (h : ∀ A, ∃ n, 2^(1 + (n+1)/2) < lateCount A n) :
    ¬ ∃ T, AltCenter T := by
  rintro ⟨T, alt⟩
  obtain ⟨n, hn⟩ := h T
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hn (late_count_le_gate alt (Nat.le_refl T) n))

end Rule30Submission.WesternGateBudget

/-!
# Rule 30: the legal gate language caps the late west at rate `√1.303 ≈ 1.1415` per cell

`Rule30Submission.WesternGateBudget` reads the late western words of an eventually alternating singleton from one
parity bit and the site-`1` cells at white ticks. After the uniform-entry deadline those cells form a
word of `Rule30Submission.WesternReferences.GapBudget.Legal`, read from the automaton's start state
(`SeedBudget.late`). This file counts the legal words.

* `legalFrom`, `legal_prefix`: the finite words accepted by the `GapBudget` automaton from a state; every
  prefix of a `Legal` row is accepted from the start state.
* `weight`, `weight_check`: integer weights `v ≥ 27918` on the thirty states with
  `1000 * (A v) ≤ 1303 * v` componentwise, `A` the transition matrix, checked by the kernel. Hence
  `legal_count_le`: at most `v q / 27918 * 1.303^m` words of length `m` are accepted from `q`; from the
  start state the constant is `277332 / 27918 < 10`. (The spectral radius of `A`, computed numerically
  and not proved here, is `1.30297…`, so the rate `1.303` is close to optimal.)
* `late_count_le_legal`: under eventual alternation, from the deadline `T + 70` on, at most
  `(2 * 277332 / 27918) * 1.303^((n+1)/2) < 20 * 1.303^((n+1)/2)` distinct western words of length `n` occur, rate `√1.303 ≈ 1.1415` per
  cell, against `√2` in `Rule30Submission.WesternGateBudget.late_count_le_gate` and `2` for all words.
* `no_alternation_of_legal_dense`: exceeding this bound for some `n` after every age cutoff excludes an
  eventually alternating centre.

The hypothesis of the criterion is not proved here. None of these statements settles a prize problem.
-/

namespace Rule30Submission.WesternLegalBudget

open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.WesternForkBudget Rule30Submission.WesternGrowthBudget Rule30Submission.WesternGateBudget
open Rule30Submission.WesternReferences

local notation "west" => Rule30Submission.WesternReferences.Recurrent.west
local notation "AltCenter" => Ruliology.CellularAutomata.Rule30AlternatingArrivals.AltCenter
local notation "State" => Rule30Submission.WesternReferences.GapBudget.State
local notation "allowed" => Rule30Submission.WesternReferences.GapBudget.allowed
local notation "move" => Rule30Submission.WesternReferences.GapBudget.move

/-! ## Words accepted by the gap automaton -/

/-- The word is accepted by the `GapBudget` automaton started at `q`. -/
def legalFrom : State → List Bool → Bool
  | _, [] => true
  | q, b :: w => allowed q b && legalFrom (move q b) w

theorem legal_prefix (g : Nat → Bool) (h : GapBudget.Legal g) :
    ∀ m i, legalFrom (GapBudget.walk g i) ((List.range m).map (fun j => g (i+j))) = true := by
  intro m
  induction m with
  | zero => intro i; rfl
  | succ m ih =>
    intro i
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have e : ((fun j => g (i+j)) ∘ Nat.succ) = fun j => g (i+1+j) := by
      funext j; simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega
    rw [e]
    simp only [legalFrom, Nat.add_zero, h i, Bool.true_and]
    exact ih (i+1)

/-- The number of words of length `m` accepted from `q`. -/
noncomputable def count (q : State) (m : Nat) : Nat := mass (build (legalFrom q) m)

theorem mass_build_and (c : Bool) (p : List Bool → Bool) (m : Nat) :
    mass (build (fun w => c && p w) m) = if c then mass (build p m) else 0 := by
  cases c with
  | true => simp
  | false => simpa using mass_build_eq_zero (p := fun _ => false) (n := m) (fun _ _ => rfl)

theorem count_zero (q : State) : count q 0 = 1 := by
  simp [count, build, legalFrom, mass]

theorem count_succ (q : State) (m : Nat) :
    count q (m+1) = (if allowed q false then count (move q false) m else 0) +
      (if allowed q true then count (move q true) m else 0) := by
  unfold count
  simp only [build, mass]
  rw [← mass_build_and, ← mass_build_and]
  rfl

/-! ## Kernel-checked weights -/

def weights : List Nat :=
  [277332, 246841, 207112, 155344, 87892, 114520, 149217, 102937, 83177, 80459,
   91490, 119209, 63837, 83177, 80459, 50948, 66382, 86494, 61751, 80459,
   27918, 36375, 47393, 61751, 80459, 104835, 136597, 86494, 61751, 80459]

def index (q : State) : Nat := q.1.val * 5 + q.2.val

def weight (q : State) : Nat := weights.getD (index q) 0

def state (i : Nat) : State := (⟨i / 5 % 6, Nat.mod_lt _ (by decide)⟩, ⟨i % 5, Nat.mod_lt _ (by decide)⟩)

theorem state_index (q : State) : state (index q) = q := by
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := q
  simp only [state, index, Prod.mk.injEq, Fin.mk.injEq]
  constructor <;> omega

/-- One step of the transition matrix, weighted. -/
def push (q : State) : Nat :=
  (if allowed q false then weight (move q false) else 0) +
    (if allowed q true then weight (move q true) else 0)

def check : Bool :=
  (List.range 30).all (fun i => decide (27918 ≤ weight (state i)) &&
    decide (1000 * push (state i) ≤ 1303 * weight (state i)))

theorem check_true : check = true := by decide +kernel

theorem weight_check (q : State) : 27918 ≤ weight q ∧ 1000 * push q ≤ 1303 * weight q := by
  have h := List.all_eq_true.mp check_true (index q) (List.mem_range.mpr (by
    obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := q; simp only [index]; omega))
  rw [state_index] at h
  simpa using h

/-- At most `weight q / 27918 * 1.303^m` words of length `m` are accepted from `q`. -/
theorem legal_count_le (m : Nat) : ∀ q, 27918 * 1000^m * count q m ≤ weight q * 1303^m := by
  induction m with
  | zero => intro q; simpa [count_zero] using (weight_check q).1
  | succ m ih =>
    intro q
    have bound (b : Bool) :
        27918 * 1000^m * (if allowed q b then count (move q b) m else 0) ≤
          (if allowed q b then weight (move q b) else 0) * 1303^m := by
      cases allowed q b
      · simp
      · simpa using ih (move q b)
    have h0 := bound false
    have h1 := bound true
    have w := (weight_check q).2
    unfold push at w
    rw [count_succ, Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc 27918]
    generalize (if allowed q false then count (move q false) m else 0) = s0 at h0 ⊢
    generalize (if allowed q true then count (move q true) m else 0) = s1 at h1 ⊢
    generalize (if allowed q false then weight (move q false) else 0) = w0 at h0 w
    generalize (if allowed q true then weight (move q true) else 0) = w1 at h1 w
    generalize 27918 * 1000^m = X at h0 h1 ⊢
    generalize 1303^m = Y at h0 h1 ⊢
    calc X * 1000 * (s0 + s1) = 1000 * (X * s0 + X * s1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm X 1000, Nat.mul_assoc, Nat.mul_assoc]
      _ ≤ 1000 * (w0 * Y + w1 * Y) := Nat.mul_le_mul_left _ (Nat.add_le_add h0 h1)
      _ = (1000 * (w0 + w1)) * Y := by rw [Nat.mul_assoc, Nat.add_mul]
      _ ≤ (1303 * weight q) * Y := Nat.mul_le_mul_right _ w
      _ = weight q * (Y * 1303) := by rw [Nat.mul_comm 1303, Nat.mul_assoc, Nat.mul_comm 1303]

/-! ## The seed -/

/-- Accepted codes: any parity bit, then a word accepted from the start state. -/
def legalCode : List Bool → Bool
  | [] => false
  | _ :: w => legalFrom (0, 0) w

theorem code_legal {T t n : Nat} (alt : AltCenter T) (ht : T+70 ≤ t) :
    legalCode (code T n t) = true := by
  obtain ⟨e, _, alte, leg⟩ := SeedBudget.late alt ht
  have off : e.val = offset T t := by
    have a := alte e.val
    simp only [shift, Nat.mod_eq_of_lt e.isLt, ne_eq, not_true_eq_false, decide_false] at a
    rw [centre_of_alt alt (by omega)] at a
    have b : (t + e.val - T) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (t + e.val - T) with h | h
      · simp [h] at a
      · exact h
    have := e.isLt
    unfold offset; split <;> omega
  have p := legal_prefix _ leg ((n+1)/2) 0
  have e2 : (fun j => GapBudget.gate (shift cell t) e (0+j)) =
      fun i => cell (t + offset T t + 2*i) 1 := by
    funext j
    simp only [GapBudget.gate, shift]
    congr 1
    omega
  rw [e2] at p
  exact p

/-- Under eventual alternation, from the deadline on, at most `(2 * 277332 / 27918) * 1.303^((n+1)/2)`
western words of length `n` occur: rate `√1.303 ≈ 1.1415` per cell. -/
theorem late_count_le_legal {T A : Nat} (alt : AltCenter T) (hA : T+70 ≤ A) (n : Nat) :
    27918 * 1000^((n+1)/2) * lateCount A n ≤ 2 * 277332 * 1303^((n+1)/2) := by
  classical
  obtain ⟨L, nd, len, mem⟩ := lateCount_spec A n
  rw [← len]
  let age : List Bool → Nat := fun w =>
    if h : late A w = true then Classical.choose (late_iff.mp h) else 0
  have age_spec (w : List Bool) (h : late A w = true) :
      age w ≥ A ∧ ∀ j < w.length, w[j]? = some (west (age w) j) := by
    have := Classical.choose_spec (late_iff.mp h)
    simp only [age, h, ↓reduceDIte]
    exact this
  let m := (n+1)/2
  let K := (traces (build legalCode (m+1))).map Prod.fst
  have hK : K.length = count (0, 0) m + count (0, 0) m := by
    simp only [K, List.length_map, ← mass_traces, build, mass]
    rfl
  have inj : L.length ≤ K.length := by
    refine length_le_of_inj (fun w => code T n (age w)) L K nd ?_ ?_
    · intro x hx y hy e
      obtain ⟨lx, nx⟩ := mem x |>.mp hx
      obtain ⟨ly, ny⟩ := mem y |>.mp hy
      obtain ⟨ax, sx⟩ := age_spec x lx
      obtain ⟨ay, sy⟩ := age_spec y ly
      have w := west_of_code alt (by omega) (by omega) e
      apply List.ext_getElem?
      intro j
      by_cases hj : j < n
      · rw [sx j (by omega), sy j (by omega), w j hj]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · intro x hx
      obtain ⟨lx, _⟩ := mem x |>.mp hx
      obtain ⟨ax, _⟩ := age_spec x lx
      refine (words_exact _ _ _).mpr ⟨code_legal alt (by omega), ?_⟩
      rw [code_length, Nat.add_comm]
  have c := legal_count_le m (0, 0)
  have w0 : weight (0, 0) = 277332 := by decide
  rw [w0] at c
  calc 27918 * 1000^m * L.length ≤ 27918 * 1000^m * K.length := Nat.mul_le_mul_left _ inj
    _ = 2 * (27918 * 1000^m * count (0, 0) m) := by rw [hK, Nat.mul_add, Nat.two_mul]
    _ ≤ 2 * (277332 * 1303^m) := Nat.mul_le_mul_left _ c
    _ = 2 * 277332 * 1303^m := by rw [Nat.mul_assoc]

/-- More than `(2 * 277332 / 27918) * 1.303^((n+1)/2)` late western words of length `n`, for some `n` after
every age cutoff, exclude an eventually alternating centre. -/
theorem no_alternation_of_legal_dense
    (h : ∀ A, ∃ n, 2 * 277332 * 1303^((n+1)/2) < 27918 * 1000^((n+1)/2) * lateCount A n) :
    ¬ ∃ T, AltCenter T := by
  rintro ⟨T, alt⟩
  obtain ⟨n, hn⟩ := h (T+70)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hn (late_count_le_legal alt (Nat.le_refl _) n))

end Rule30Submission.WesternLegalBudget

/-!
# Uniform escape of sparse zero-wall seeds

For any trace test inspecting at most 2m bits at horizon m, absence of an
infinite finite-seed survivor is equivalent to an unbounded minimum weight
on finite searches. No linear growth rate or monotonicity of the test is
required. The proof uses gaps between occupied bits instead of an infinite
tree. In particular P may be the union of the 185 strip exclusions with GE2.
-/
namespace Rule30Submission.SparseEscape
open Rule30PeriodTwoMass

abbrev Test := (Nat → Bool) → Nat → Prop
def LocalTest (P : Test) : Prop :=
  ∀ b b' m, (∀ t, t < 2*m → b t = b' t) → P b m → P b' m

def Through (P : Test) (n X : Nat) : Prop := ∀ j, j ≤ n → P (tr X) j

def Uniform (P : Test) : Prop :=
  ∀ b : Nat, ∃ n : Nat, ∀ X < 2^(2*n), Through P n X → b ≤ wt (2*n) X

private theorem truncate {P : Test} (loc : LocalTest P) {n X : Nat}
    (h : Through P n X) : Through P n (X % 2^(2*n)) :=
  fun j hj => loc _ _ j (fun t ht => (tr_mod X (2*n) t (by omega)).symm) (h j hj)

private theorem kill {P : Test} (h : ∀ X, ¬ ∀ m, P (tr X) m) (K : Nat) :
    ∃ n, ∀ X < K, ¬ Through P n X := by
  induction K with
  | zero => exact ⟨0, fun X hx => by omega⟩
  | succ K ih =>
    obtain ⟨n,hn⟩ := ih
    have ex : ∃ j, ¬ P (tr K) j :=
      Classical.byContradiction fun he => h K fun j =>
        Classical.byContradiction fun hf => he ⟨j,hf⟩
    obtain ⟨j,hj⟩ := ex
    refine ⟨max n j, ?_⟩
    intro X hx hx'
    by_cases e : X = K
    · subst X; exact hj (hx' j (by omega))
    · exact hn X (by omega) (fun i hi => hx' i (by omega))

private theorem same_bits {a n X : Nat} (le : a ≤ n) (w : wt n X ≤ wt a X) :
    X % 2^a = X % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases ha : i < a
  · simp [ha, Nat.lt_of_lt_of_le ha le]
  by_cases hn : i < n
  · have hi : X.testBit i = false := by
      cases he : X.testBit i with
      | false => rfl
      | true =>
        have step : wt (i+1) X = wt i X + 1 := by simp [wt,cnt,he]
        have := wt_mono X (show a ≤ i by omega)
        have := wt_mono X (show i+1 ≤ n by omega)
        omega
    simp [ha,hi]
  · simp [ha,hn]

/-- Every starting cutoff admits a later cutoff forcing a fresh occupied bit. -/
theorem fresh {P : Test} (loc : LocalTest P) (h : ∀ X, ¬ ∀ m, P (tr X) m)
    (m : Nat) : ∃ n, m < n ∧ ∀ X, Through P n X → wt (2*m) X < wt (2*n) X := by
  obtain ⟨r,hr⟩ := kill h (2^(2*m))
  let n := max r (m+1)
  have hn : m < n := by dsimp [n]; omega
  refine ⟨n,hn,?_⟩
  intro X hx
  apply Nat.lt_of_not_ge
  intro hw
  have ht := truncate loc hx
  rw [← same_bits (show 2*m ≤ 2*n by omega) hw] at ht
  exact hr _ (Nat.mod_lt _ (Nat.two_pow_pos _)) (fun j hj => ht j (by dsimp [n]; omega))

theorem noSeed_iff_uniform (P : Test) (loc : LocalTest P) :
    (∀ X, ¬ ∀ m, P (tr X) m) ↔ Uniform P := by
  constructor
  · intro h b
    have aux : ∃ n, ∀ X, Through P n X → b ≤ wt (2*n) X := by
      induction b with
      | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
      | succ b ih =>
        obtain ⟨m,hm⟩ := ih
        obtain ⟨n,hn,hw⟩ := fresh loc h m
        refine ⟨n,?_⟩
        intro X hx
        exact Nat.lt_of_le_of_lt (hm X (fun j hj => hx j (by omega))) (hw X hx)
    obtain ⟨n,hn⟩ := aux
    exact ⟨n,fun X _ => hn X⟩
  · intro h X hall
    obtain ⟨n,hn⟩ := h (wt X X + 1)
    have hw := hn _ (Nat.mod_lt X (Nat.two_pow_pos _))
      (truncate loc (fun j _ => hall j))
    rw [wt_mod] at hw
    exact Nat.not_lt_of_ge (wt_le_total X (2*n)) hw

open Rule30PeriodTwoWidth13 (wtH Zc MassBoundFunP GValid GE2 NoSeedGE2
  prefixDet_GE2 no_finite_seed_fun)

/-- The two catalog modules count the same bits. -/
theorem weight_eq (n X : Nat) : wt n X = wtH n X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change wt n X + _ = _
    rw [ih,wtH]

/-- A bound on the entire lifetime as a function of seed weight suffices.
The forward implication derives it from pointwise escape. -/
theorem noSeed_iff_lifetime (P : Test) (loc : LocalTest P)
    (down : ∀ b m j, j ≤ m → P b m → P b j) :
    (∀ X, ¬ ∀ m, P (tr X) m) ↔
    ∃ g : Nat → Nat, ∀ m X, P (tr X) m → m < g (wtH (2*m) X) := by
  constructor
  · intro h
    have hu := (noSeed_iff_uniform P loc).mp h
    let g (w : Nat) := Classical.choose (hu (w+1))
    refine ⟨g,?_⟩
    intro m X hm
    let w := wtH (2*m) X
    apply Nat.lt_of_not_ge
    intro he
    change g w ≤ m at he
    have ht : Through P (g w) X := fun j hj => down _ m j (by omega) hm
    have hs : ∀ Y < 2^(2*g w), Through P (g w) Y → w+1 ≤ wt (2*g w) Y :=
      Classical.choose_spec (hu (w+1))
    have hw := hs _ (Nat.mod_lt X (Nat.two_pow_pos _)) (truncate loc ht)
    rw [wt_mod] at hw
    have hle := wt_mono X (show 2*g w ≤ 2*m by omega)
    rw [weight_eq (2*m)] at hle
    omega
  · rintro ⟨g,hg⟩ X hx
    let m := X + g (wt X X)
    have he : wtH (2*m) X = wt X X := by
      rw [← weight_eq]
      exact Nat.le_antisymm (wt_le_total X _) (wt_mono X (by dsimp [m]; omega))
    have hh := hg m X (hx m)
    rw [he] at hh
    dsimp [m] at hh
    omega

theorem noSeed_iff_mass (P : Test) (loc : LocalTest P)
    (down : ∀ b m j, j ≤ m → P b m → P b j)
    (valid : ∀ b m, P b m → GValid b m) :
    (∀ X, ¬ ∀ m, P (tr X) m) ↔ ∃ g, MassBoundFunP P g := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := (noSeed_iff_lifetime P loc down).mp h
    refine ⟨g,?_⟩
    intro m Y _ hy
    have hz : ∀ n, Zc (tr Y) n ≤ n := by
      intro n
      induction n with
      | zero => exact Nat.le_refl 0
      | succ n ih => rw [Zc]; split <;> omega
    exact Nat.le_trans (hz m) (Nat.le_of_lt (hg m Y hy))
  · rintro ⟨g,hg⟩
    exact no_finite_seed_fun P loc valid g hg

/-- Completes the converse mentioned in the Width13 module introduction. -/
theorem GE2_iff_mass : NoSeedGE2 ↔ ∃ g, MassBoundFunP GE2 g := by
  refine noSeed_iff_mass GE2 prefixDet_GE2 ?_ (fun _ _ h => h.1)
  intro b m j hj h
  exact ⟨⟨fun hp => h.1.1 (by omega), fun i hi => h.1.2.1 i (by omega),
    fun i hi => h.1.2.2 i (by omega)⟩, fun i hi => h.2 i (by omega)⟩

end Rule30Submission.SparseEscape

/-!
# Overlapping dyadic windows and the western trace

A single fixed family of power-of-two samples gives a sufficient rank test.
Allowing small shifts of the starting time and overlapping successive windows
makes row separation *equivalent* to Problem 1. The proof uses a common
multiple of all candidate local periods. No assumption on their compatibility
between successive windows is needed.
-/
namespace Rule30Submission.DyadicSeparation
open Rule30Jen Rule30Prize

/-- All B+1 starts have distinct words of length 2H. -/
def Separated (f : Nat → Bool) (H B : Nat) : Prop :=
  ∀ i j : Nat, i < j → j ≤ B → ∃ u < 2*H, f (H+i+u) ≠ f (H+j+u)

private theorem multiple (B : Nat) : ∃ M : Nat, 0 < M ∧ ∀ p, 0 < p → p ≤ B → p ∣ M := by
  induction B with
  | zero => exact ⟨1, by decide, fun p hp hb => by omega⟩
  | succ B ih =>
    obtain ⟨M, hM, hm⟩ := ih
    refine ⟨M * (B+1), Nat.mul_pos hM (by omega), ?_⟩
    intro p hp hb
    by_cases e : p = B+1
    · subst p; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_mul_right_of_dvd (hm p hp (by omega)) _

/-- One mismatch at the common multiple separates *all* short shifts. -/
theorem separated_of_mismatch {f : Nat → Bool} {B H M t : Nat}
    (hm : ∀ p, 0 < p → p ≤ B → p ∣ M)
    (lo : H+B ≤ t) (hi : t+M < H+2*H) (hne : f (t+M) ≠ f t) :
    Separated f H B := by
  intro i j hij hj
  apply Classical.byContradiction
  intro hn
  let p := j-i
  have step (s : Nat) (hs : t ≤ s) (hu : s ≤ t+M) : f (s+p) = f s := by
    have e : f (H+i+(s-(H+i))) = f (H+j+(s-(H+i))) :=
      Classical.byContradiction fun he => hn ⟨s-(H+i), by omega, he⟩
    rw [show H+i+(s-(H+i)) = s by omega,
        show H+j+(s-(H+i)) = s+p by dsimp [p]; omega] at e
    exact e.symm
  have go : ∀ a : Nat, p*a ≤ M → f (t+p*a) = f t := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      intro h
      exact (step _ (by omega) (by omega)).trans (ih (by omega))
  obtain ⟨a, ha⟩ := hm p (by dsimp [p]; omega) (by dsimp [p]; omega)
  exact hne (ha.symm ▸ go a (by omega) : f (t+M) = f t)

theorem separation_iff (f : Nat → Bool) :
    (¬ EventuallyPeriodic f) ↔
    ∀ B N : Nat, ∃ k : Nat, N ≤ 2^k ∧ Separated f (2^k) B := by
  constructor
  · intro hn B N
    obtain ⟨M, hM, hm⟩ := multiple B
    have ex : ∃ t, 2*(N+B+M)+B ≤ t ∧ f (t+M) ≠ f t := by
      apply Classical.byContradiction
      intro h
      exact hn ⟨_, M, hM, fun t ht => Classical.byContradiction fun he => h ⟨t, ht, he⟩⟩
    obtain ⟨t, ht, he⟩ := ex
    let k := (t-B).log2
    have hl : 2^k ≤ t-B := Nat.log2_self_le (by omega)
    have hu : t-B < 2^(k+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at hu
    exact ⟨k, by omega, separated_of_mismatch hm (by omega) (by omega) he⟩
  · rintro h ⟨T, P, hp, per⟩
    obtain ⟨k, hk, hs⟩ := h P T
    obtain ⟨u, _, hu⟩ := hs 0 P hp (Nat.le_refl _)
    apply hu
    rw [show 2^k+P+u = 2^k+0+u+P by omega]
    exact (per _ (by omega)).symm

/-- Accumulated OR terms on the characteristic from position x-u to x. -/
def forcing (t : Nat) : Nat → Int → Bool
  | 0, _ => false
  | u+1, x => forcing t u (x-1) ^^ (cell (t+u) x || cell (t+u) (x+1))

theorem transport (t u : Nat) (x : Int) :
    cell (t+u) x = (cell t (x-u) ^^ forcing t u x) := by
  induction u generalizing x with
  | zero => simp [forcing]
  | succ u ih =>
    rw [← Nat.add_assoc, cell, rule, ih (x-1), forcing,
      show x-1-(u : Int) = x-↑(u+1 : Nat) by omega]
    simp

/-- Observable obtained by combining the western row and the forcing. -/
def readout (t u : Nat) : Bool := cell t (-(u : Int)) ^^ forcing t u 0

theorem readout_eq (t u : Nat) : readout t u = center (t+u) := by
  simpa [readout, center] using (transport t u 0).symm

theorem problem1_iff :
    Problem1 ↔ ∀ B N : Nat, ∃ k : Nat, N ≤ 2^k ∧
      ∀ i j : Nat, i < j → j ≤ B → ∃ u < 2*2^k,
        readout (2^k+i) u ≠ readout (2^k+j) u := by
  simpa only [Problem1, Separated, readout_eq] using separation_iff center

/-- Any common binary code, even with arbitrary decoding, must distinguish the starts. -/
theorem no_short_code {H w : Nat} (hs : Separated center H (2^w))
    (code : Nat → List Bool) (len : ∀ i, (code i).length = w)
    (decode : List Bool → Nat → Bool)
    (correct : ∀ i, i ≤ 2^w → ∀ u, u < 2*H → decode (code i) u = readout (H+i) u) :
    False := by
  obtain ⟨i,j,hij,hj,e⟩ := pigeonhole w code len
  obtain ⟨u,hu,ne⟩ := hs i j hij hj
  apply ne
  rw [← readout_eq, ← readout_eq, ← correct i (by omega) u hu, ← correct j hj u hu, e]

private theorem mirror {s t : Nat} (e : center s = center t)
    (e' : center (s+1) = center (t+1)) (h : cell s (-1) ≠ cell t (-1)) :
    center s = false ∧ cell s 1 ≠ cell t 1 := by
  change rule (cell s (-1)) (center s) (cell s 1) =
    rule (cell t (-1)) (center t) (cell t 1) at e'
  rw [← e] at e'
  cases hs : cell s (-1) <;> cases ht : cell t (-1) <;>
    cases hc : center s <;> cases ha : cell s 1 <;> cases hb : cell t 1 <;>
    simp_all [rule]

/-- Under a putative period P, arbitrarily many starts of the same phase
are distinguished in one common dyadic window. Each pair has a white
witness where both neighbours flip. The witness may depend on the pair. -/
theorem mirrored_windows {T P : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → center (t+P) = center t) (B N : Nat) :
    ∃ k : Nat, max N T ≤ 2^k ∧ ∀ i j : Nat, i < j → j ≤ B →
      ∃ u < 2*2^k, let s := 2^k+i*P+u
                   let t := 2^k+j*P+u
                   center s = false ∧ center t = false ∧
                   cell s (-1) ≠ cell t (-1) ∧ cell s 1 ≠ cell t 1 := by
  have hn : ¬ EventuallyPeriodic (fun t => cell t (-1)) := by
    intro h
    have e := periodic_column_unique (-1) 0 h ⟨T,P,hp,per⟩
    contradiction
  obtain ⟨k,hk,hs⟩ := (separation_iff _).mp hn (B*P) (max N T)
  refine ⟨k,hk,?_⟩
  intro i j hij hj
  obtain ⟨u,hu,hw⟩ := hs (i*P) (j*P) (Nat.mul_lt_mul_of_pos_right hij hp)
    (Nat.mul_le_mul_right P hj)
  have eq (v : Nat) : center (2^k+i*P+v) = center (2^k+j*P+v) := by
    rw [Nat.add_right_comm, Nat.add_right_comm (2^k) (j*P),
        periodic_mul per i _ (by omega), periodic_mul per j _ (by omega)]
  have en := eq (u+1)
  rw [← Nat.add_assoc, ← Nat.add_assoc (2^k+j*P)] at en
  obtain ⟨hc,he⟩ := mirror (eq u) en hw
  exact ⟨u,hu,hc,(eq u).symm.trans hc,hw,he⟩

/-- Binary linear combination of rows indexed from r. -/
def combine (rows : Nat → Nat → Bool) (u : Nat) : Nat → List Bool → Bool
  | _, [] => false
  | r, a::as => (a && rows r u) ^^ combine rows u (r+1) as

/-- A rank-at-most-w factorization over F₂ of the shifted readout matrix.
There are 2^w + 1 rows, each of length 2H. -/
def RankLE (H w : Nat) : Prop :=
  ∃ (rows : Nat → Nat → Bool) (code : Nat → List Bool),
    (∀ i, (code i).length = w) ∧
    ∀ i, i ≤ 2^w → ∀ u, u < 2*H → combine rows u 0 (code i) = readout (H+i) u

private def unitRow : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, 0 => true :: List.replicate n false
  | n+1, i+1 => false :: unitRow n i

private theorem unit_length (n i : Nat) : (unitRow n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i <;> simp [unitRow, ih]

private theorem select_row (rows : Nat → Nat → Bool) (u n i r : Nat) (hi : i < n) :
    combine rows u r (unitRow n i) = rows (r+i) u := by
  have zero (a b : Nat) : combine rows u b (List.replicate a false) = false := by
    induction a generalizing b with
    | zero => rfl
    | succ a ih => simp [List.replicate_succ, combine, ih]
  induction n generalizing i r with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [unitRow, combine, zero]
    | succ i =>
      simp only [unitRow, combine, Bool.false_and, Bool.false_xor]
      rw [ih i (r+1) (by omega), show r+1+i = r+(i+1) by omega]

/-- Unbounded rank on overlapping dyadic windows is necessary and sufficient.
For the periodic direction the P phase rows themselves span every late matrix. -/
theorem problem1_iff_rank :
    Problem1 ↔ ∀ w N : Nat, ∃ k : Nat, N ≤ 2^k ∧ ¬ RankLE (2^k) w := by
  constructor
  · intro hn w N
    obtain ⟨k,hk,hs⟩ := (separation_iff center).mp hn (2^w) N
    refine ⟨k,hk,?_⟩
    rintro ⟨rows,code,len,correct⟩
    exact no_short_code hs code len (fun c u => combine rows u 0 c) correct
  · rintro h ⟨T,P,hp,per⟩
    obtain ⟨k,hk,hr⟩ := h P T
    let rows := fun r u : Nat => center (2^k+r+u)
    apply hr
    refine ⟨rows,fun i => unitRow P (i%P),fun i => unit_length _ _,?_⟩
    intro i _ u _
    rw [select_row _ _ _ _ _ (Nat.mod_lt i hp), Nat.zero_add, readout_eq]
    have e := periodic_mul per (i/P) (2^k+i%P+u) (by omega)
    rw [Nat.mul_comm (i/P) P, show 2^k+i%P+u+P*(i/P) = 2^k+i+u by
      have := Nat.mod_add_div i P
      omega] at e
    exact e.symm

end Rule30Submission.DyadicSeparation
