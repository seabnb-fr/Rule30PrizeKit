module
public import Ruliology.CellularAutomata.Rule30ThreeSwapTapes
public import Ruliology.CellularAutomata.Rule30SwapLanguage

/-! Adding a single masked forbidden factor gives a strict refinement.
The previous constraints accepted the constant-A tape at every horizon. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ThreeBlockLanguage
open Rule30SwapCover (want)
open Rule30SwapStrip (wa wb)
open Rule30SwapLanguage (Refined)
open Rule30SwapCollapse (mark)
open Rule30SingletonSwapExclusion (mark_tape)
open Rule30PeriodTwoSwapBlocks (tape tape_GE2FamilyWords)
open Rule30PeriodTwoExclusions (kickOfLeft cellRight)
open Rule30PeriodTwoWidth13 (AltFrom tr rowNat tr_rowNat alt_guard)
open Rule30Jen (cell)

/-- Every window fully observed through index 132 must miss a fixed bit. -/
def Strong (b : Nat → Bool) (m : Nat) : Prop :=
  Refined b m ∧ ∀ j, j+133 ≤ m → ∃ i, 6 ≤ i ∧ i ≤ 132 ∧ want i ≠ 2 ∧
    (kickOfLeft b (j+i)).toNat ≠ want i

theorem necessary (T : Nat) (alt : AltFrom T) :
    ∃ K, ∀ k ≥ K, cell (T+2*k+1) (-1) = false →
      ∀ m, Strong (fun t => cell (T+2*k+1+t) (-1)) m := by
  obtain ⟨K,hK⟩ := Rule30SwapLanguage.necessary T alt
  refine ⟨K,?_⟩
  intro k hk hw m
  refine ⟨hK k hk hw m,?_⟩
  intro j _
  obtain ⟨i,lo,hi,act,ne⟩ := Rule30ThreeBlock.mismatch (cellRight T) (k+j)
  refine ⟨i,lo,hi,act,?_⟩
  dsimp only [kickOfLeft]
  rw [show T+2*k+1+2*(j+i)=T+2*(k+j+i)+1 by omega,Rule30PeriodTwoGapFamilies.kick_eq_u alt]
  exact ne

private theorem fixedBits : ∀ b : Bool, ∀ i : Fin 49,
    want i.val ≠ 2 → (mark b i.val).toNat = want i.val := by decide +kernel

theorem all_tapes_out (c : Nat → Bool) : ¬ Strong (tape c) 133 := by
  intro h
  obtain ⟨i,_,_,act,ne⟩ := h.2 0 (by decide)
  apply ne
  dsimp only [kickOfLeft]
  rw [Nat.zero_add,show 2*i=98*(i/49)+2*(i%49) by omega,mark_tape _ _ _ (by omega)]
  have eq : want (i%49) = want i := by unfold want; rw [Nat.mod_mod]
  rw [← eq] at act ⊢
  exact fixedBits _ ⟨i%49,by omega⟩ act

private def allA := tape (fun _ => false)
private theorem value (j : Nat) : kickOfLeft allA j = mark false (j%49) := by
  unfold allA kickOfLeft
  rw [show 2*j=98*(j/49)+2*(j%49) by omega,mark_tape _ _ _ (by omega)]

private theorem apart : ∀ i : Fin 49, mark false i.val = true →
    mark false ((i.val+3)%49) = true → mark false ((i.val+6)%49) ≠ true := by decide +kernel

private theorem no33 (j : Nat) : kickOfLeft allA j = true →
    kickOfLeft allA (j+3) = true → kickOfLeft allA (j+6) ≠ true := by
  rw [value,value,value,show (j+3)%49=(j%49+3)%49 by omega,
    show (j+6)%49=(j%49+6)%49 by omega]
  exact apart ⟨j%49,by omega⟩

theorem strict : ∃ b, (∀ m, Refined b m) ∧ ¬ Strong b 133 := by
  refine ⟨allA,?_,all_tapes_out _⟩
  intro m
  refine ⟨tape_GE2FamilyWords _ _,?_,?_⟩
  · intro j _ hr
    exact no33 (j+59) (hr 59 (by decide)) (hr 62 (by decide)) (hr 65 (by decide))
  · intro j _ hr
    exact no33 (j+64) (hr 64 (by decide)) (hr 67 (by decide)) (hr 70 (by decide))

def NoSeed : Prop := ∀ X, ¬ ∀ m, Strong (tr X) m

theorem exclude_of_noSeed (h : NoSeed) :
    ¬ ∃ T0, ∀ t ≥ T0, Rule30Prize.center (t+2) = Rule30Prize.center t := by
  rintro ⟨_,per⟩
  obtain ⟨T,alt⟩ := Rule30PeriodTwo.normalize per
  obtain ⟨K,hK⟩ := necessary T alt
  obtain ⟨k,hk,hw⟩ := Rule30PeriodTwoGE6Exclusions.exists_white_m1_after T alt K
  apply h (rowNat (T+2*k+1))
  rw [show tr (rowNat (T+2*k+1)) = fun t => cell (T+2*k+1+t) (-1) from
    funext (tr_rowNat _ (alt_guard alt k))]
  exact hK k hk hw

end Ruliology.CellularAutomata.Rule30ThreeBlockLanguage
#print axioms Ruliology.CellularAutomata.Rule30ThreeBlockLanguage.strict
#print axioms Ruliology.CellularAutomata.Rule30ThreeBlockLanguage.exclude_of_noSeed
