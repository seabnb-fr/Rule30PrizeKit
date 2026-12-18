module
public import Ruliology.CellularAutomata.Rule30GE2Returns
/-! Inversion of the trace map of the zero-wall dynamics `F` of `Rule30GE2Returns`.
`Top X w` says that bit `w` is the highest black bit of `X`; it moves one site per step
(`topStep`, `topIter`), so a trace of a finite seed cannot repeat with lag `p` over more than
`w + T + 2p` steps (`homogeneousRunBound`). Every prefix of length `N` of any Boolean stream is the
trace of exactly one residue below `2^N` (`existsWord`, `uniqueWord`); `canonical w N` is that
residue, and the residues are compatible (`canonical_compatible`). A stream is the trace of a
finite seed exactly when the residues stabilize (`finiteSeed_iff_stabilizes`). -/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30GE2TraceInverse
open Rule30GE2Returns
open Rule30ZeroBoundary.IntegerForm (F iter)
/-- The highest black bit is exactly at index w. -/
def Top (X w : Nat) : Prop :=
  X.testBit w = true ∧ ∀ i > w, X.testBit i = false

/-- The moving outer edge advances exactly one site per step. -/
theorem topStep {X w : Nat} (h : Top X w) : Top (F X) (w+1) := by
  constructor
  · rw [bitF, h.2 _ (by omega), h.2 _ (by omega), show w+1-1=w by omega, h.1]
    simp
  · intro i hi
    rw [bitF, h.2 _ (by omega), h.2 _ (by omega), h.2 _ (by omega)]
    simp

theorem topIter {X w : Nat} (h : Top X w) (t : Nat) :
    Top (iter F t X) (w+t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact topStep ih

/-- A boundary reset of a finite nonzero seed breaks any proposed lag within
w+1+T+p samples, where w+1 is the seed width. -/
theorem lagWitness {X w : Nat} (h : Top X w) (T p : Nat) (hp : 0 < p) :
    ∃ j < w+T+p+1, trace X (T+j+p) ≠ trace X (T+j) := by
  classical
  apply Classical.byContradiction
  intro hn
  let U := iter F T X
  let V := iter F (T+p) X
  have ht : ∀ j < w+T+p+1, trace U j = trace V j := by
    intro j hj
    unfold trace U V
    rw [← iterAdd, ← iterAdd, show T+p+j=T+j+p by omega]
    apply Classical.byContradiction
    intro hne
    exact hn ⟨j, hj, Ne.symm hne⟩
  have em := (modEq_iff_traceEq U V (w+T+p+1)).mpr ht
  have e := congrArg (fun z : Nat => z.testBit (w+T+p)) em
  have hb : U.testBit (w+T+p) = V.testBit (w+T+p) := by
    simpa [Nat.testBit_mod_two_pow] using e
  have hu := (topIter h T).2 (w+T+p) (by omega)
  have hv := (topIter h (T+p)).1
  change V.testBit (w+(T+p)) = true at hv
  rw [show w+(T+p)=w+T+p by omega] at hv
  change U.testBit (w+T+p) = false at hu
  rw [hu,hv] at hb
  contradiction

/-- A block of n successive identical gaps of p ticks has bounded length.
The assumptions express p-periodicity of the resulting block (including its last kick). -/
theorem homogeneousRunBound {X w : Nat} (h : Top X w) (T p n : Nat)
    (hp : 0 < p)
    (periodicBlock : ∀ j, j+p ≤ p*n → trace X (T+j+p) = trace X (T+j)) :
    p*n < w+T+2*p := by
  obtain ⟨j,hj,hne⟩ := lagWitness h T p hp
  apply Classical.byContradiction
  intro hlong
  exact hne (periodicBlock j (by omega))

/-- Every length-N trace has a canonical initial residue. The next trace bit can be
chosen by setting just one new initial bit. -/
theorem existsWord (w : Nat → Bool) : ∀ N, ∃ X < 2^N, Word N X w
  | 0 => ⟨0, by decide, fun t ht => by omega⟩
  | n+1 => by
    obtain ⟨X,hX,hword⟩ := existsWord w n
    by_cases h : trace X n = w n
    · refine ⟨X, by rw [Nat.pow_succ]; omega, fun t ht => ?_⟩
      by_cases hl : t < n
      · exact hword t hl
      · rw [show t=n by omega]; exact h
    · let Y := 2^n + X
      have hy : Y < 2^(n+1) := by unfold Y; rw [Nat.pow_succ]; omega
      have bits : ∀ i < n, X.testBit i = Y.testBit i := by
        intro i hi
        unfold Y
        rw [Nat.testBit_two_pow_add_gt hi]
      have different : X.testBit n ≠ Y.testBit n := by
        unfold Y
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hX]
        decide
      have traceDifferent : trace X n ≠ trace Y n := by
        intro he
        have edge := edgeEq (X := X) (Y := Y) n 0 (by simpa using bits)
        exact different (by simpa using edge.mp he)
      have last : trace Y n = w n := by
        cases hx : trace X n <;> cases hy' : trace Y n <;> cases hw : w n <;>
          simp_all
      refine ⟨Y,hy,fun t ht => ?_⟩
      by_cases hl : t < n
      · exact (iterAgree t n bits 0 (by omega)).symm.trans (hword t hl)
      · rw [show t=n by omega]; exact last

/-- Equality of finite words determines the representative uniquely. -/
theorem uniqueWord {N X Y : Nat} {w : Nat → Bool}
    (hx : X < 2^N) (hy : Y < 2^N) (wx : Word N X w) (wy : Word N Y w) : X = Y := by
  have he := (modEq_iff_traceEq X Y N).mpr (fun t ht => (wx t ht).trans (wy t ht).symm)
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at he

/-- Canonical residue of length N, characterized constructively by existsWord. -/
noncomputable def canonical (w : Nat → Bool) (N : Nat) : Nat :=
  Classical.choose (existsWord w N)

theorem canonical_spec (w : Nat → Bool) (N : Nat) :
    canonical w N < 2^N ∧ Word N (canonical w N) w :=
  Classical.choose_spec (existsWord w N)

/-- Successive reconstructions have compatible low bits. -/
theorem canonical_compatible (w : Nat → Bool) {M N : Nat} (h : M ≤ N) :
    canonical w N % 2^M = canonical w M := by
  apply (word_iff_mod M _ _ w (canonical_spec w M).2 (canonical_spec w M).1).mp
  intro t ht
  exact (canonical_spec w N).2 t (by omega)

/-- A finite seed realizes a complete word exactly when its canonical
reconstructions stop acquiring new black bits. -/
theorem finiteSeed_iff_stabilizes (w : Nat → Bool) :
    (∃ X, ∀ t, trace X t = w t) ↔
      ∃ N, ∀ n ≥ N, canonical w n = canonical w N := by
  constructor
  · rintro ⟨X,hX⟩
    refine ⟨X+1, fun n hn => ?_⟩
    have e (j : Nat) (hj : X+1 ≤ j) : canonical w j = X := by
      apply uniqueWord (canonical_spec w j).1 _ (canonical_spec w j).2 (fun t _ => hX t)
      exact Nat.lt_trans (by omega : X < j) Nat.lt_two_pow_self
    rw [e n hn, e (X+1) (by omega)]
  · rintro ⟨N,hs⟩
    refine ⟨canonical w N,fun t => ?_⟩
    have e := (canonical_spec w (N+t+1)).2 t (by omega)
    rw [hs (N+t+1) (by omega)] at e
    exact e

end Ruliology.CellularAutomata.Rule30GE2TraceInverse
