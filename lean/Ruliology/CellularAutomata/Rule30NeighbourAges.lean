module
public import Ruliology.CellularAutomata.Rule30NewtonEscape

/-! Neighbouring black ages for the singleton period-two target.

`Rule30SingletonPeriodTwoTarget` compares, at a black age `A`, the true left row with the
candidate `Psi (right A)` rebuilt from the right half under an imposed alternation.
Here the comparisons at different ages are tied together.

* Alternation from a black age through relative tick `D` is the same as agreement of the
  candidate with the true row through depth `D` (`agree_of_alternates`,
  `alternates_of_agree`).
* Two alternating ticks shift the eastern readings by one (`east_step`, `east_shift`).
* A failed dyadic test at scale `H = 2^k` from a passing age `A`, that is a white candidate on
  the depths `A < d ≤ A + 4H`, keeps the comparison at the `H` following black ages, which read
  shifts of one eastern sequence `w = east A` (`failed_test_propagates`). At each of those ages
  the Newton coefficients of `w` equal the even sources and the odd sources vanish on an
  explicit band (`failed_test_equations`).

Nothing here decides period two. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30NeighbourAges
open Rule30Jen Rule30Ether Rule30Realization Rule30ZeroBoundary Rule30PeriodTwoSideways
open Rule30SingletonPeriodTwoTarget Rule30NewtonEscape
open Rule30PeriodTwoCoupled (altCol)

theorem altCol_add_even (j i : Nat) : altCol (2*j+i) = altCol i := by
  unfold altCol
  rw [show (2*j+i) % 2 = i % 2 by omega]

/-- While the center alternates, the right half driven by `altCol` is the orbit. -/
theorem drv_upto {A n : Nat} (alt : ∀ j, j ≤ n → cell (A+j) 0 = altCol j)
    (j : Nat) (hj : j ≤ n) (q : Nat) :
    cell (A+j) q = drv altCol (fun p => cell A p) j q := by
  induction j generalizing q with
  | zero =>
    cases q with
    | zero => exact alt 0 (by omega)
    | succ q => rfl
  | succ j ih =>
    cases q with
    | zero => rw [drv_col0]; exact alt _ hj
    | succ q =>
      rw [← Nat.add_assoc,cell,drv,← ih (by omega),← ih (by omega),← ih (by omega)]
      simp [rule,Int.add_assoc]

/-- Agreement of the candidate with the true row through depth `D` makes the center
alternate through relative tick `D`. -/
theorem alternates_of_agree {A D : Nat} (black : cell A 0 = true)
    (agree : ∀ i, 1 ≤ i → i ≤ D → leftRow A i = candidate A i) :
    ∀ j, j ≤ D → cell (A+j) 0 = altCol j := by
  have meets : ∀ t, t < D → Meets (right A) (leftRow A) t := by
    intro t ht
    show zrow (leftRow A) t 1 = _
    rw [zrow_light_cone (L':=candidate A) t 1 (fun i h1 h2 => agree i h1 (by omega))]
    exact Psi_col _ _
  intro j hj
  rw [← restart black j 0]
  exact (alternates_iff_meets _ _ D).mpr meets j hj

/-- Conversely, alternation through relative tick `D` gives agreement through depth `D`. -/
theorem agree_of_alternates {B D : Nat} (alt : ∀ j, j ≤ D → cell (B+j) 0 = altCol j) :
    ∀ i, 1 ≤ i → i ≤ D → leftRow B i = candidate B i := by
  have black : cell B 0 = true := alt 0 (by omega)
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi hiD
    apply Classical.byContradiction
    intro ne
    obtain ⟨_,stop⟩ := exact_death_center (L:=leftRow B) (R:=right B) hi
      (fun k hk hki => ih k hki hk (by omega)) ne
    exact stop ((restart black i 0).trans (alt i hiD))

theorem passed_of_alternates {B : Nat} (alt : ∀ j, j ≤ B → cell (B+j) 0 = altCol j) :
    Passed B :=
  ⟨alt 0 (by omega), fun i hi hiB => agree_of_alternates alt i hi hiB⟩

/-- A passing age with a white candidate through depth `A+M` alternates through
relative tick `A+M`. -/
theorem alternates_of_white {A M : Nat} (pass : Passed A)
    (white : ∀ d, A < d → d ≤ A+M → candidate A d = false) :
    ∀ j, j ≤ A+M → cell (A+j) 0 = altCol j :=
  alternates_of_agree pass.1 (fun i hi le => by
    by_cases h : i ≤ A
    · exact pass.2 i hi h
    · rw [leftRow_fin A i (by omega),white i (by omega) le])

/-- Two alternating ticks shift the eastern readings by one. -/
theorem east_step {A : Nat} (alt : ∀ j, j ≤ 2 → cell (A+j) 0 = altCol j) (s : Nat) :
    east (A+2) s = east A (s+1) := by
  have h : ∀ p, 1 ≤ p → right (A+2) p = R2 (right A) p :=
    fun p _ => drv_upto alt 2 (Nat.le_refl _) p
  unfold east
  rw [← u_R2]
  exact drv_congr h _ _

theorem east_shift {A n : Nat} (alt : ∀ j, j ≤ n → cell (A+j) 0 = altCol j) :
    ∀ j, 2*j ≤ n → ∀ s, east (A+2*j) s = east A (s+j) := by
  intro j
  induction j with
  | zero => intro _ s; rfl
  | succ j ih =>
    intro hj s
    have step := east_step (A:=A+2*j) (by
      intro i hi
      rw [Nat.add_assoc,alt (2*j+i) (by omega),altCol_add_even]) s
    rw [show A+2*(j+1) = A+2*j+2 by omega,step,ih (by omega),show s+1+j = s+(j+1) by omega]

/-- Newton coefficients of a shifted sequence are a column of the difference table. -/
theorem newton_shift (f : Nat → Bool) (j n : Nat) :
    newton (fun s => f (s+j)) n = D f n j := by
  have h : ∀ n t, D (fun s => f (s+j)) n t = D f n (t+j) := by
    intro n
    induction n with
    | zero => intro t; rfl
    | succ n ih => intro t; rw [D,D,ih,ih,show t+1+j = t+j+1 by omega]
  simpa [newton] using h n 0

/-- **A failed dyadic test propagates.** If the age `A` passes the comparison and its
candidate is white on the depths `A < d ≤ A + 4H`, the `H` following black ages pass too
and read shifts of the same eastern sequence. -/
theorem failed_test_propagates {A H : Nat} (pass : Passed A)
    (white : ∀ d, A < d → d ≤ A + 4*H → candidate A d = false) :
    ∀ j, j ≤ H → Passed (A+2*j) ∧ ∀ s, east (A+2*j) s = east A (s+j) := by
  have alt := alternates_of_white pass white
  intro j hj
  refine ⟨passed_of_alternates (fun i hi => ?_),east_shift alt j (by omega)⟩
  rw [Nat.add_assoc,alt (2*j+i) (by omega),altCol_add_even]

/-- **The equations forced by a failed test.** Under the same hypotheses, at the black age
`A + 2j` (`j ≤ H`) the candidate is white through depth `A + 4H - 2j`. With `w = east A`:
the Newton coefficient `D w n j` equals the even source of the shifted readings, and the odd
source vanishes, on the band of depths beyond the edge `A + 2j`. -/
theorem failed_test_equations {A H : Nat} (pass : Passed A)
    (white : ∀ d, A < d → d ≤ A + 4*H → candidate A d = false) (j : Nat) (hj : j ≤ H) :
    (∀ n, A + 2*j < 2*n+2 → 2*n+2 + 2*j ≤ A + 4*H →
      D (east A) n j = evenSource (fun s => east A (s+j)) n) ∧
    (∀ n, A + 2*j < 2*n+3 → 2*n+3 + 2*j ≤ A + 4*H →
      oddSource (fun s => east A (s+j)) n = false) := by
  have alt := alternates_of_white pass white
  have altj : ∀ i, i ≤ A + 4*H - 2*j → cell (A+2*j+i) 0 = altCol i := by
    intro i hi
    rw [Nat.add_assoc,alt (2*j+i) (by omega),altCol_add_even]
  have agree := agree_of_alternates altj
  have shift : east (A+2*j) = fun s => east A (s+j) :=
    funext (east_shift alt j (by omega))
  have blank (d : Nat) (lo : A + 2*j < d) (hi : d + 2*j ≤ A + 4*H) :
      candidate (A+2*j) d = false := by
    rw [← agree d (by omega) (by omega),leftRow_fin _ d lo]
  constructor
  · intro n lo hi
    have b := blank (2*n+2) lo hi
    rw [even_candidate,shift,newton_shift] at b
    cases x : D (east A) n j <;> cases y : evenSource (fun s => east A (s+j)) n <;>
      simp_all
  · intro n lo hi
    have b := blank (2*n+3) lo hi
    rwa [odd_candidate,shift] at b

end Ruliology.CellularAutomata.Rule30NeighbourAges
#print axioms Ruliology.CellularAutomata.Rule30NeighbourAges.failed_test_equations
#print axioms Ruliology.CellularAutomata.Rule30NeighbourAges.failed_test_propagates
