module
public import Ruliology.CellularAutomata.Rule30PeriodTwoWidth13
/-! A weight floor for finite left seeds under GE2. `dead n t y q k` searches the readings of
the zero-wall automaton of `Rule30PeriodTwoWidth13` bit by bit, and drops a prefix when the
automaton rejects it or when it already holds more than `k` black bits. `sound` says that the
true seed never makes the search answer `true`. The kernel evaluates `check20`, so GE2 on 34
pairs needs at least 21 black bits among the first 67 (`floor67`), and no seed of weight at
most 20 satisfies it (`exclude20`). The seed `21058199426242086` of weight 20 satisfies GE2 on
33 pairs (`sharp`). `schedule` reduces `NoSeedGE2` to a successful search at every budget
`k ≥ 21`. -/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30GE2Budget
open Rule30PeriodTwoWidth13

def step (t y q : Nat) : Option Nat :=
  let b := tr y t
  if t % 2 == 0 || b then delta 1 q (t % 2 == 0 && !b) else none

def dead : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_ => false
  | n+1,t,y,q,k =>
    let branch := fun z b => match step t z q with
      | none => true
      | some r => dead n (t+1) z r b
    branch y k && (k == 0 || branch (y+2^t) (k-1))

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem check20 : dead 66 1 0 10 20 = true := by decide +kernel
def state (x : Nat) := run 1 (fun s => s % 2 == 0 && !tr x s) 10

private theorem next {x t q m : Nat} (h : GE2 (tr x) m) (ht : t < 2*m)
    (hq : state x (t-1) = some q) (pos : 0 < t) :
    ∃ r, step t (x % 2^(t+1)) q = some r ∧ state x t = some r := by
  have a : (state x t).isSome = true := h.2 _ ht
  have b : state x t = delta 1 q (t % 2 == 0 && !tr x t) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    unfold state at *
    simp only [Nat.succ_sub_one] at hq
    rw [run_succ,hq]; rfl
  have c : (t % 2 == 0 || tr x t) = true := by
    by_cases e : t % 2 = 0
    · simp [e]
    have w := h.1.2.1 (t/2) (by omega)
    rw [show 2*(t/2)+1=t by omega] at w
    simp [w]
  unfold step
  rw [tr_mod _ _ _ (by omega)]
  cases e : state x t with
  | none => simp [e] at a
  | some r => exact ⟨r,by simp [c,← b,e],rfl⟩

theorem sound {x m : Nat} (h : GE2 (tr x) m) (n t q k : Nat) (pos : 0 < t)
    (ht : t+n ≤ 2*m) (hq : state x (t-1) = some q)
    (hk : wtH (t+n) x ≤ wtH t x + k) :
    dead n t (x % 2^t) q k = false := by
  induction n generalizing t q k with
  | zero => rfl
  | succ n ih =>
    obtain ⟨r,e,s⟩ := next h (by omega : t < 2*m) hq pos
    rw [show t+(n+1)=t+1+n by omega] at hk
    have recu (b : Nat) (hb : wtH (t+1+n) x ≤ wtH (t+1) x + b) :=
      ih (t+1) r b (by omega) (by omega) s hb
    have w := wtH_mono x (show t+1 ≤ t+1+n by omega)
    rw [wtH,Nat.testBit_eq_decide_div_mod_eq] at w
    by_cases bit : x / 2^t % 2 = 1
    · simp [bit] at w
      have u := recu (k-1) (by simp [wtH,Nat.testBit_eq_decide_div_mod_eq,bit]; omega)
      rw [Nat.mod_pow_succ,bit,Nat.mul_one] at e u
      simp [dead,e,u,show k ≠ 0 by omega]
    · have u := recu k (by simp [wtH,Nat.testBit_eq_decide_div_mod_eq,bit]; omega)
      rw [Nat.mod_pow_succ,show x / 2^t % 2 = 0 by omega,Nat.mul_zero,Nat.add_zero] at e u
      simp only [Nat.add_zero] at u
      simp [dead,e,u]

theorem floor_of_check {x m n k : Nat} (h : GE2 (tr x) m) (ht : 1+n ≤ 2*m)
    (cert : dead n 1 0 10 k = true) : k < wtH (1+n) x := by
  have a : x.testBit 0 = false := h.1.1 (by omega)
  have b : x % 2 = 0 := by
    simp [Nat.testBit_eq_decide_div_mod_eq] at a
    omega
  apply Nat.lt_of_not_ge
  intro hk
  have u := sound h n 1 10 k (by decide) ht rfl (by omega)
  simp [b,cert] at u

theorem valid_of_bool {x m : Nat} (h : ge2B m x = true) : GE2 (tr x) m := by
  simp only [ge2B,gvalidB,e2runB,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
    List.mem_range] at h
  exact ⟨⟨fun _ => h.1.1.1, h.1.1.2, fun j hj => h.1.2 j (by omega)⟩, h.2⟩

theorem sharp : ∃ x, x < 2^66 ∧ wtH 66 x = 20 ∧ GE2 (tr x) 33 := by
  exact ⟨21058199426242086, by decide +kernel, by decide +kernel,
    valid_of_bool (by decide +kernel)⟩

theorem floor67 {x : Nat} (h : GE2 (tr x) 34) : 21 ≤ wtH 67 x :=
  floor_of_check h (by decide : 1+66 ≤ 2*34) check20

theorem exclude20 {x : Nat} (small : wtH x x ≤ 20) : ¬ GE2 (tr x) 34 := by
  intro h
  have a := floor67 h
  have b := wtH_mono x (by decide : 67 ≤ 2*34)
  have c := wtH_le_total x 34
  omega

theorem schedule (h : ∀ k, 21 ≤ k → ∃ n, dead n 1 0 10 k = true) :
    NoSeedGE2 := by
  intro x surv
  by_cases small : wtH x x ≤ 20
  · exact exclude20 small (surv 34)
  obtain ⟨n,cert⟩ := h (wtH x x) (by omega)
  have a := floor_of_check (surv (n+1)) (by omega : 1+n ≤ 2*(n+1)) cert
  have b := wtH_mono x (show 1+n ≤ 2*(n+1) by omega)
  have c := wtH_le_total x (n+1)
  omega

end Ruliology.CellularAutomata.Rule30GE2Budget
