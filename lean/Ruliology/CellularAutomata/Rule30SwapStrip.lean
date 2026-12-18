module
public import Ruliology.CellularAutomata.Rule30PeriodTwoGE6Exclusions

/-! Two eastern obstructions for the 98-tick blocks of
Rule30PeriodTwoSwapBlocks. The checker and its soundness lemmas come
from Rule30PeriodTwoGE6Exclusions. No bound on the right seed is used. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SwapStrip
open Rule30PeriodTwoGE6Exclusions
open Rule30GateTrapWords (Reads gapWord)
open Rule30PeriodTwoSideways (u)
open Rule30PeriodTwoExclusions (encOddW)
open Rule30PeriodTwoCoupled (altCol)
open Rule30Ether (drv)
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

def wa := gapWord [5,3,5,3,5,5,5,5,3,5,5,5,5,3,3]
def wb := gapWord [5,5,5,3,3,5,5,5,5,3,5,5,5,5,3,3]

private def a14 (S : Nat) : Nat := runStep4Opt 14 S (wa.tail.take 27)
private def a16 (S : Nat) : Nat := runStep4Opt 16 (widen2Fast 14 (a14 S)) (wa.tail.drop 27)
private def b15 (S : Nat) : Nat := runStep4Opt 15 S (wb.tail.take 4)
private def b17 (S : Nat) : Nat := runStep4Opt 17 (widen2Fast 15 (b15 S)) ((wb.tail.drop 4).take 1)
private def b19 (S : Nat) : Nat := runStep4Opt 19 (widen2Fast 17 (b17 S)) (wb.tail.drop 5)

private theorem auxA (S : Nat) (certA : Nat.beq (a16 S) 0 = true) (R : Nat → Bool) {s : Nat} (hw : S.testBit (keyW 14 (encOddW 14 (drv altCol R (2*s+1)))) = true) : ¬ Reads (u R) s wa := by
  intro hr
  have h14 : (a14 S).testBit (keyW 14 (encOddW 14 (drv altCol R (2*(s+27)+1)))) = true :=
    runStep4Opt_hits 14 (by decide) R (wa.tail.take 27) s _ hw (reads_slice (a:=1) hr rfl)
  have last := runStep4Opt_hits 16 (by decide) R (wa.tail.drop 27) (s+27) _
    (widen2Fast_hits (W:=14) (by decide) h14) (reads_slice_off (a:=28) hr (by omega) rfl)
  exact false_of_beq_zero last certA

private theorem auxB (S : Nat) (certB : Nat.beq (b19 S) 0 = true) (R : Nat → Bool) {s : Nat} (hw : S.testBit (keyW 15 (encOddW 15 (drv altCol R (2*s+1)))) = true) : ¬ Reads (u R) s wb := by
  intro hr
  have h15 : (b15 S).testBit (keyW 15 (encOddW 15 (drv altCol R (2*(s+4)+1)))) = true :=
    runStep4Opt_hits 15 (by decide) R (wb.tail.take 4) s _ hw (reads_slice (a:=1) hr rfl)
  have h17 : (b17 S).testBit (keyW 17 (encOddW 17 (drv altCol R (2*(s+5)+1)))) = true :=
    runStep4Opt_hits 17 (by decide) R ((wb.tail.drop 4).take 1) (s+4) _
      (widen2Fast_hits (W:=15) (by decide) h15) (reads_slice_off (a:=5) hr (by omega) rfl)
  have last := runStep4Opt_hits 19 (by decide) R (wb.tail.drop 5) (s+5) _
    (widen2Fast_hits (W:=17) (by decide) h17) (reads_slice_off (a:=6) hr (by omega) rfl)
  exact false_of_beq_zero last certB

private theorem certA : Nat.beq (a16 (warm4G5 14)) 0 = true := by decide +kernel
private theorem certB : Nat.beq (b19 (warm4G5 15)) 0 = true := by decide +kernel

theorem noA (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) : ¬ Reads (u R) s wa := by
  intro hr
  exact auxA (warm4G5 14) certA R (s:=s)
    (warm4G5_hits (W:=14) (by decide) hs R (wa.tail.drop 5) hr) hr

theorem noB (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) : ¬ Reads (u R) s wb := by
  intro hr
  exact auxB (warm4G5 15) certB R (s:=s)
    (warm4G5_hits (W:=15) (by decide) hs R (wb.tail.drop 5) hr) hr

end Ruliology.CellularAutomata.Rule30SwapStrip
