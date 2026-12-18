module
public import Ruliology.CellularAutomata.Rule30DrivenPrefix

/-! Prefix covers for a driven Rule 30 strip, and their soundness for arbitrary, possibly
infinite, driven right halves.

A cover is a list of pairs `(k, x)`; a pair stands for the `k` low bits `x` with any
continuation. Three extra bits determine `k + 1` bits after two ticks (`two`). `valid t C D`
says that every pair of `C` either disagrees with the reading `want t` or is carried by all
eight choices of three extra bits into `D`. If the low bits of a driven strip lie in `C` and
its reading agrees with `want t`, they lie in `D` two ticks later (`move`). `want` is the
reading pattern of the 98-tick swap blocks, of period 49 in pairs of ticks; `2` marks a free
reading. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SwapCoverSound
abbrev Cover := List (Nat × Nat)

def want (t : Nat) : Nat :=
  let i := t % 49
  if i == 3 || i == 5 then 2
  else if [0,8,11,16,21,26,31,34,39,44].contains i then 1 else 0

def hit (C : Cover) (w y : Nat) : Bool :=
  C.any fun p => Nat.ble p.1 w && Nat.beq (Nat.mod y (Nat.shiftLeft 1 p.1)) p.2

def tick (b x : Nat) : Nat :=
  Nat.xor (Nat.lor (Nat.shiftLeft x 1) b) (Nat.lor x (Nat.shiftRight x 1))

def advance (x : Nat) := tick 1 (tick 0 x)

def valid (t : Nat) (C D : Cover) : Bool :=
  C.all fun p => (0 < p.1) &&
    ((want t != 2 && p.2 % 2 != want t) ||
      (List.range 8).all fun a =>
        hit D (p.1+1) (advance (p.2 + a * 2^p.1)))

open Rule30DrivenPrefix (step step_bit)
open Rule30Ether (drv drv_col0)
open Rule30PeriodTwoSideways (u altCol_even altCol_odd)
open Rule30PeriodTwoCoupled (altCol)

def Fits (R : Nat → Bool) (t w x : Nat) : Prop :=
  ∀ i < w, x.testBit i = drv altCol R t (i+1)

def InCover (R : Nat → Bool) (s : Nat) (C : Cover) : Prop :=
  ∃ p ∈ C, p.2 < 2^p.1 ∧ Fits R (2*s+1) p.1 p.2

theorem packed (R : Nat → Bool) (t w : Nat) : ∃ x < 2^w, Fits R t w x := by
  induction w with
  | zero => exact ⟨0,by decide,fun _ h => by omega⟩
  | succ w ih =>
    obtain ⟨x,hx,f⟩ := ih
    rw [Nat.pow_succ]
    cases h : drv altCol R t (w+1) with
    | false =>
      refine ⟨x,by omega,?_⟩
      intro i hi
      by_cases e : i=w
      · subst i; rw [h]; exact Nat.testBit_lt_two_pow hx
      exact f i (by omega)
    | true =>
      refine ⟨2^w+x,by omega,?_⟩
      intro i hi
      by_cases e : i=w
      · subst i; rw [h,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hx]; rfl
      rw [Nat.testBit_two_pow_add_gt (by omega : i<w)]
      exact f i (by omega)

theorem one {R : Nat → Bool} {t w x : Nat} (h : Fits R t (w+1) x) :
    Fits R (t+1) w (step (altCol t) x) := by
  intro i hi
  rw [step_bit]
  cases i with
  | zero => simp [drv,Rule30Jen.rule,drv_col0,h 0 (by omega),h 1 (by omega)]
  | succ i =>
    simp [drv,Rule30Jen.rule,h i (by omega),h (i+1) (by omega),h (i+2) (by omega),
      Nat.add_assoc]

theorem two {R : Nat → Bool} {s k x : Nat} (h : Fits R (2*s+1) (k+3) x) :
    Fits R (2*(s+1)+1) (k+1) (advance x) := by
  have a := one (one h)
  rw [altCol_odd,show 2*s+1+1=2*(s+1) by omega,altCol_even] at a
  exact a

theorem hit_sound {R : Nat → Bool} {s w y : Nat} {C : Cover}
    (f : Fits R (2*s+1) w y) (ok : hit C w y = true) : InCover R s C := by
  obtain ⟨⟨k,x⟩,mem,e⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at e
  have eq : y % 2^k = x := by
    have e2 : y % (1 <<< k) = x := e.2
    simpa [Nat.shiftLeft_eq] using e2
  refine ⟨(k,x),mem,by exact eq ▸ Nat.mod_lt y (Nat.two_pow_pos k),?_⟩
  change Fits R (2*s+1) k x
  intro i hi
  rw [← eq,Nat.testBit_mod_two_pow]
  simp [hi,f i (by omega)]

theorem move {R : Nat → Bool} {s t : Nat} {C D : Cover}
    (check : valid t C D = true)
    (obs : want t = 2 ∨ (u R s).toNat = want t)
    (h : InCover R s C) : InCover R (s+1) D := by
  obtain ⟨⟨k,x⟩,mem,bound,f⟩ := h
  change Fits R (2*s+1) k x at f
  have a := List.all_eq_true.mp check _ mem
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne] at a
  have hk : 0<k := a.1
  have bit : (u R s).toNat = x%2 := by
    have e : x.testBit 0 = u R s := f 0 hk
    rw [← e,Nat.testBit_zero]
    by_cases b : x%2=1
    · simp [b]
    · simp [show x%2=0 by omega]
  rcases a.2 with bad|good
  · rcases obs with e|e
    · exact False.elim (bad.1 e)
    · exact False.elim (bad.2 (bit.symm.trans e))
  obtain ⟨y,hy,fy⟩ := packed R (2*s+1) (k+3)
  have ex : y % 2^k = x := by
    change x < 2^k at bound
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i<k
    · simp [hi,f i hi,fy i (by omega)]
    · simp [hi,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))]
  rw [Nat.pow_add] at hy
  have lt : y/2^k < 8 := Nat.div_lt_of_lt_mul hy
  have b := List.all_eq_true.mp good _ (List.mem_range.mpr lt)
  have eq : x + y/2^k * 2^k = y := by
    rw [← ex,Nat.mul_comm, Nat.mod_add_div]
  rw [eq] at b
  exact hit_sound (two fy) b
end Ruliology.CellularAutomata.Rule30SwapCoverSound
