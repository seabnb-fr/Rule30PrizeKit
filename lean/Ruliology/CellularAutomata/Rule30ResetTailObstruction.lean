module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-! West tails of rule 30 rows: an all-black tail is white one step later, and a tail of the
five-periodic stripe `00111` stays a shifted stripe at every later time, so it never turns white.

A row is read westward: `r t j` is the cell `j` sites west of a fixed site at time `t`, and
`IsWestRun r` is the rule 30 step for these cells. It holds for the orbit of every bi-infinite
configuration (`evol_isWestRun`). Two rows have the same tail when they agree beyond some depth
(`TailEq`). `stripe s` is `00111` repeated with phase `s`, and one step maps it to `stripe (s + 3)`
(`stripe_step`). So a stripe tail persists (`stripe_future`, `evol_stripe_never_white`) and is
never white (`stripe_not_white`); an all-black tail is white one step later (`black_next_white`).
Hence a tail that is white at a later time `E`, and not white at times `t` and `t + 1`, is neither
white, black nor a stripe at time `t` (`no_classified_tail_before_bleaching`).

These three kinds are the possible tails in Mateo Molina's `Rule30RayEntropyAndDryCollapse`
(`three_reset_free_tails_exact`: three consecutive rows without the reset words `0 1^(3k+1) 0` on a
tail have a first row whose tail is `0^∞`, `1^∞` or `(00111)^∞`). The bridge to that module is not
formalized here. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ResetTailObstruction

def TailEq (x y : Nat → Bool) : Prop := ∃ B, ∀ j ≥ B, x j = y j
def white : Nat → Bool := fun _ => false
def black : Nat → Bool := fun _ => true
def stripe (s j : Nat) : Bool := decide (2 ≤ (j+s)%5)
def IsWestRun (r : Nat → Nat → Bool) : Prop :=
  ∀ t j, r (t+1) (j+1) = (r t (j+2) ^^ (r t (j+1) || r t j))

theorem stripe_step (s j : Nat) :
    (stripe s (j+2) ^^ (stripe s (j+1) || stripe s j)) =
      stripe (s+3) (j+1) := by
  let a := (j+s)%5
  have ha : a<5 := Nat.mod_lt _ (by decide)
  have h0 : (j+s)%5 = a := rfl
  have h1 : (j+1+s)%5 = (a+1)%5 := by omega
  have h2 : (j+2+s)%5 = (a+2)%5 := by omega
  have h4 : (j+1+(s+3))%5 = (a+4)%5 := by omega
  unfold stripe
  rw [h2,h1,h0,h4]
  have hcases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases hcases with h | h | h | h | h <;> simp [h]

theorem stripe_next {r : Nat → Nat → Bool} (hr : IsWestRun r) {t s : Nat}
    (h : TailEq (r t) (stripe s)) : TailEq (r (t+1)) (stripe (s+3)) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B+1, fun j hj => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1, by omega⟩
  rw [hr, hB _ (by omega), hB _ (by omega), hB _ (by omega), stripe_step]

theorem stripe_future {r : Nat → Nat → Bool} (hr : IsWestRun r) {t s : Nat}
    (h : TailEq (r t) (stripe s)) (n : Nat) :
    TailEq (r (t+n)) (stripe (s+3*n)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have e := stripe_next hr ih
    simpa [Nat.add_assoc,Nat.mul_succ] using e

theorem stripe_not_white {u : Nat → Bool} {s : Nat}
    (h : TailEq u (stripe s)) : ¬ TailEq u white := by
  rintro ⟨C,hC⟩
  obtain ⟨B,hB⟩ := h
  let k := 5*(B+C+s+1)+2-s
  have hb : B ≤ k := by dsimp [k]; omega
  have hc : C ≤ k := by dsimp [k]; omega
  have hv : stripe s k = true := by
    unfold stripe
    have hm : (k+s)%5=2 := by dsimp [k]; omega
    rw [hm]; decide
  have e := (hB _ hb).symm.trans (hC _ hc)
  rw [hv] at e
  contradiction

theorem black_next_white {r : Nat → Nat → Bool} (hr : IsWestRun r) {t : Nat}
    (h : TailEq (r t) black) : TailEq (r (t+1)) white := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B+1,fun j hj => ?_⟩
  obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1, by omega⟩
  rw [hr, hB _ (by omega), hB _ (by omega), hB _ (by omega)]
  rfl

theorem no_classified_tail_before_bleaching {r : Nat → Nat → Bool} (hr : IsWestRun r)
    {t E : Nat} (hte : t ≤ E) (endWhite : TailEq (r E) white)
    (nowNonwhite : ¬ TailEq (r t) white)
    (nextNonwhite : ¬ TailEq (r (t+1)) white) :
    ¬ (TailEq (r t) white ∨ TailEq (r t) black ∨ ∃ s, TailEq (r t) (stripe s)) := by
  rintro (hw | hb | ⟨s,hs⟩)
  · exact nowNonwhite hw
  · exact nextNonwhite (black_next_white hr hb)
  · have h := stripe_future hr hs (E-t)
    rw [show t+(E-t)=E by omega] at h
    exact stripe_not_white h endWhite

/-- The orbit of every configuration, read westward from any site, is a west run. -/
theorem evol_isWestRun (x : Int → Bool) (j0 : Int) :
    IsWestRun (fun t j => Rule30Realization.evol x t (j0 - (j : Int))) := by
  intro t j
  show Rule30Jen.rule (Rule30Realization.evol x t (j0 - ((j + 1 : Nat) : Int) - 1))
      (Rule30Realization.evol x t (j0 - ((j + 1 : Nat) : Int)))
      (Rule30Realization.evol x t (j0 - ((j + 1 : Nat) : Int) + 1)) = _
  have h1 : j0 - ((j + 1 : Nat) : Int) - 1 = j0 - ((j + 2 : Nat) : Int) := by omega
  have h2 : j0 - ((j + 1 : Nat) : Int) + 1 = j0 - (j : Int) := by omega
  rw [h1, h2]
  rfl

/-- In the orbit of any configuration, a stripe tail west of `j0` never turns white. -/
theorem evol_stripe_never_white (x : Int → Bool) (j0 : Int) {t s : Nat}
    (h : TailEq (fun j => Rule30Realization.evol x t (j0 - (j : Int))) (stripe s)) (n : Nat) :
    ¬ TailEq (fun j => Rule30Realization.evol x (t + n) (j0 - (j : Int))) white :=
  stripe_not_white (stripe_future (evol_isWestRun x j0) h n)

end Ruliology.CellularAutomata.Rule30ResetTailObstruction
