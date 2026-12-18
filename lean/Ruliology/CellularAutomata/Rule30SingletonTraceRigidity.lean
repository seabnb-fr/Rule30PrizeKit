module

public import Ruliology.CellularAutomata.Rule30GE2TraceInverse
public import Ruliology.CellularAutomata.Rule30PeriodTwoMass

/-!
Edited west traces of the singleton under eventual alternation.

`edited_tail_syndetic` concerns any finite row `X` with top bit `W`. Let a trace `v` agree
with the trace of `X` before time `d > W`, differ at `d` and agree again from time `E`. Then
`initial v j`, bit `j` of the canonical row for the first `j + 1` readings, is black for some
`j` in every window `[K, K + 2E)`. So no finite row has the trace `v` (`canonical` and
`uniqueWord` from `Rule30GE2TraceInverse`).

For the singleton orbit, assuming the center alternates from time `T`, any edit to the
west-neighbour trace that first disagrees at or past the age of the row and then rejoins it
cannot be lifted to a finite west row (`edited_singleton_west_no_finite_seed`). The edit need
not be a GE2 swap. This concerns edited traces, not exclusion of the actual alternation.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SingletonTraceRigidity
open Rule30GE2Returns Rule30GE2TraceInverse
open Rule30ZeroBoundary.IntegerForm (F iter)

noncomputable def initial (v : Nat → Bool) (j : Nat) : Bool :=
  (canonical v (j+1)).testBit j

theorem initial_of_canonical (v : Nat → Bool) {N j : Nat} (h : j<N) :
    initial v j = (canonical v N).testBit j := by
  have e := congrArg (fun x : Nat => x.testBit j)
    (canonical_compatible v (M:=j+1) (N:=N) (by omega))
  simpa [initial, Nat.testBit_mod_two_pow] using e.symm

/-- An edit agrees with a given finite trace after time E, but
changes a bit at time d beyond the original initial support. -/
theorem edited_tail_syndetic {X W d E : Nat} {v : Nat → Bool}
    (hTop : Top X W) (hd : W<d)
    (early : ∀ t<d, v t = trace X t)
    (changed : v d ≠ trace X d)
    (suffix : ∀ t≥E, v t = trace X t)
    (K : Nat) :
    ∃ j, K ≤ j ∧ j < K+2*E ∧ initial v j = true := by
  have dE : d<E := by
    by_cases H : d<E
    · exact H
    · exact False.elim (changed (suffix d (by omega)))
  let N := K+2*E
  let Y := canonical v N
  have hN : d<N := by omega
  have spec (t : Nat) (ht : t<N) : trace Y t=v t := (canonical_spec _ _).2 t ht
  have p := (modEq_iff_traceEq X Y d).mpr
    (fun t ht => (early t ht).symm.trans (spec t (by omega)).symm)
  have pbits (i : Nat) (hi : i<0+d) : X.testBit i = Y.testBit i := by
    have e := congrArg (fun z : Nat => z.testBit i) p
    simpa [Nat.testBit_mod_two_pow,show i<d by omega] using e
  have different : X.testBit d ≠ Y.testBit d := by
    intro eq
    have tr := (edgeEq (X:=X) (Y:=Y) d 0 pbits).mpr (by simpa using eq)
    change trace X d = trace Y d at tr
    rw [spec d hN] at tr
    exact changed tr.symm
  have Yd : Y.testBit d=true := by
    rw [hTop.2 d hd] at different
    cases b : Y.testBit d
    · exact False.elim (different b.symm)
    · rfl
  have Yne : Y≠0 := by
    intro eq
    simp [eq] at Yd
  let w := Y.log2
  have TopY : Top Y w := by
    constructor
    · exact Nat.testBit_log2 (by omega)
    · intro i hi
      apply Nat.testBit_lt_two_pow
      exact (Nat.log2_lt Yne).mp (by exact hi)
  have dw : d≤w := by
    by_cases H : d≤w
    · exact H
    · have e := TopY.2 d (by omega)
      rw [Yd] at e
      contradiction
  have wN : w<N := by
    have h := (canonical_spec v N).1
    exact (Nat.log2_lt Yne).mpr h
  have same : (iter F E X) % 2^(N-E) = (iter F E Y) % 2^(N-E) := by
    apply (modEq_iff_traceEq _ _ _).mpr
    intro t ht
    unfold trace
    rw [← iterAdd,← iterAdd,← trace,← trace,spec (E+t) (by omega)]
    exact (suffix _ (by omega)).symm
  have Kw : K≤w := by
    by_cases H : K≤w
    · exact H
    · have hw : w+E<N-E := by omega
      have hb := congrArg (fun z : Nat => z.testBit (w+E)) same
      have e : (iter F E X).testBit (w+E) = (iter F E Y).testBit (w+E) := by
        simpa [Nat.testBit_mod_two_pow,hw] using hb
      rw [(topIter hTop E).2 _ (by omega), (topIter TopY E).1] at e
      contradiction
  exact ⟨w,Kw,wN,(initial_of_canonical v wN).trans TopY.1⟩

open Rule30Jen Rule30PeriodTwoMass

theorem singleton_west_top {A : Nat} (hA : 0 < A) : Top (rowNat A) (A-1) := by
  constructor
  · rw [testBit_rowNat, show (-1 : Int) - ((A-1 : Nat) : Int) = -(A : Int) by omega]
    exact cell_left_edge A
  · intro j hj
    rw [testBit_rowNat]
    exact cell_eq_false_of_lt A _ (by omega)

theorem edited_singleton_west_syndetic {T k d E : Nat} {v : Nat → Bool}
    (hAlt : Rule30PeriodTwoMass.AltFrom T)
    (late : T+2*k+1 ≤ d)
    (early : ∀ t<d, v t = cell (T+2*k+1+t) (-1))
    (different : v d ≠ cell (T+2*k+1+d) (-1))
    (suffix : ∀ t≥E, v t = cell (T+2*k+1+t) (-1))
    (K : Nat) :
    ∃ j, K ≤ j ∧ j < K+2*E ∧ initial v j = true := by
  let A := T+2*k+1
  have hv : ∀ t, trace (rowNat A) t = cell (A+t) (-1) :=
    tr_rowNat A (alt_guard hAlt k)
  apply edited_tail_syndetic (singleton_west_top (show 0<A by dsimp [A]; omega))
    (show A-1<d by dsimp [A]; omega) _ _ _ K
  · intro t ht
    rw [hv]
    exact early t ht
  · rw [hv]
    exact different
  · intro t ht
    rw [hv]
    exact suffix t ht

theorem edited_singleton_west_no_finite_seed {T k d E : Nat} {v : Nat → Bool}
    (hAlt : Rule30PeriodTwoMass.AltFrom T)
    (late : T+2*k+1 ≤ d)
    (early : ∀ t<d, v t = cell (T+2*k+1+t) (-1))
    (different : v d ≠ cell (T+2*k+1+d) (-1))
    (suffix : ∀ t≥E, v t = cell (T+2*k+1+t) (-1)) :
    ¬ ∃ X, ∀ t, trace X t = v t := by
  rintro ⟨X,hX⟩
  obtain ⟨j,hj,_,hjBlack⟩ :=
    edited_singleton_west_syndetic hAlt late early different suffix (X+1)
  have hlt : X < 2 ^ j :=
    Nat.lt_trans (by omega : X < j) Nat.lt_two_pow_self
  have eq : canonical v (j+1) = X := by
    apply uniqueWord (canonical_spec v (j+1)).1 _ (canonical_spec v (j+1)).2
    · intro t _
      exact hX t
    · exact Nat.lt_trans (by omega : X < j+1) Nat.lt_two_pow_self
  simp [initial, eq, Nat.testBit_lt_two_pow hlt] at hjBlack

end Ruliology.CellularAutomata.Rule30SingletonTraceRigidity
