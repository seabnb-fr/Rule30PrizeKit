module
public import Ruliology.CellularAutomata.Rule30GE2Cover

/-! A sufficient condition expressed solely in terms of spatial words of
the original orbit. The sampled times need not be consecutive. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30GE2Budget
open Rule30PeriodTwoWidth13 Rule30Prize
open Rule30ZeroBoundary.IntegerForm (F iter)

def Many (f : Nat → Nat) (B N limit : Nat) : Prop :=
  ∃ words : List Nat, words.Nodup ∧ limit < words.length ∧
    ∀ w ∈ words, ∃ t ≥ B, f t % 2^N = w

theorem bound {f : Nat → Nat} {B N : Nat}
    (h : ∀ t ≥ B, f t % 2^N ∈ cover N) : ¬ Many f B N (total N) := by
  rintro ⟨words,nd,large,seen⟩
  have sub : words ⊆ cover N := by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := seen w hw
    exact h t ht
  have le := nd.length_le_of_subset sub
  rw [length_cover] at le
  exact Nat.not_lt_of_ge le large

theorem exclude_by_variety
    (h : ∀ B, ∃ N, Many rowNat B N (total N)) :
    ¬ ∃ T₀, ∀ t ≥ T₀, center (t+2) = center t := by
  intro per
  obtain ⟨B,hB⟩ := late_cover per
  obtain ⟨N,e⟩ := h B
  exact bound (fun t ht => hB t ht N) e

theorem exclude_by_76 (h : ∀ B, Many rowNat B 76 158280) :
    ¬ ∃ T₀, ∀ t ≥ T₀, center (t+2) = center t := by
  apply exclude_by_variety
  intro B
  exact ⟨76,by rw [total76]; exact h B⟩

/-- A GE2-specific alternative which only tests finite seeds above the
certified weight floor. Unlike the singleton test it needs no late cutoff. -/
theorem ge2_of_variety
    (h : ∀ y, 21 ≤ wtH 67 y → GE2 (tr y) 34 →
      ∃ N, Many (fun t => iter F t y) 0 N (total N)) : NoSeedGE2 := by
  intro y surv
  obtain ⟨N,e⟩ := h y (floor67 (surv 34)) (surv 34)
  exact bound (fun t _ => cover_orbit surv t N) e

end Ruliology.CellularAutomata.Rule30GE2Budget
#print axioms Ruliology.CellularAutomata.Rule30GE2Budget.exclude_by_76
#print axioms Ruliology.CellularAutomata.Rule30GE2Budget.ge2_of_variety
