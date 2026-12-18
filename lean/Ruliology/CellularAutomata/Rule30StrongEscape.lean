module

public import Ruliology.CellularAutomata.Rule30PeriodTwoSynthesis
public import Ruliology.CellularAutomata.Rule30SparseEscape
public import Ruliology.CellularAutomata.Rule30PeriodTwoQuintupleExclusions

/-! Toward `Rule30ThreeBlockLanguage.NoSeed`, the weakest `NoSeed` hypothesis of
`Rule30PeriodTwoSynthesis.noSeed_chain`.

* `Strong` only reads the first `2m` trace bits at horizon `m` and is closed under shorter
  horizons (`strong_local`, `strong_down`). So `Rule30SparseEscape` applies: `NoSeed` is
  equivalent to uniform escape at each bounded weight (`noSeed_iff_uniform`), to a lifetime
  bound as a function of the weight (`noSeed_iff_lifetime`), and to a mass function
  (`noSeed_iff_mass`).
* `NoSeedGE2` implies `NoSeed` through the chain (`noSeed_of_ge2`). So does any positive linear
  mass floor on GE2 (`noSeed_of_massFloorGE2`), in particular the open slope-4 hypothesis
  `ConjS4GE2` of `Rule30PeriodTwoQuintupleExclusions`: every finite GE2 trace of length
  `2m ≥ 2` has `2m + 2 ≤ 4 · weight` (`noSeed_of_conjS4GE2`).
* `ConjS4GE2` holds for every seed with at most `K = 24` black cells among its first `2m`
  bits (`conjS4GE2_upto`). The kernel runs the search `Rule30GE2Budget.dead` once for each
  weight `k ≤ K`, at a depth `n` with `n + 2 ≤ 4k` up to parity (`table_dead`,
  `table_slope`). This extends `Rule30GE2Budget.floor67` from weight 20 to weight 24.
* Hence the first `K + 1` cases of uniform escape for `Strong` (`escape_upto`). What is left of
  `NoSeed` is that the same search closes at some depth for each weight above `K`
  (`noSeed_of_dead`).

`NoSeed` itself and `ConjS4GE2` for unbounded weight are not proved.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30StrongEscape
open Rule30PeriodTwoWidth13 (GE2 tr wtH prefixDet_GE2 NoSeedGE2 wtH_mono)
open Rule30PeriodTwoExclusions (AvoidsWordBefore kickOfLeft)
open Rule30ThreeBlockLanguage (Strong NoSeed)
open Rule30SparseEscape (LocalTest Uniform Through weight_eq)
open Rule30PeriodTwoQuintupleExclusions (ConjS4GE2)

/-- Avoiding a word before `m` reads only the first `2m` trace bits. -/
theorem avoids_local {b b' : Nat → Bool} {m : Nat} (w : List Bool)
    (h : ∀ t, t < 2 * m → b t = b' t) (a : AvoidsWordBefore b m w) :
    AvoidsWordBefore b' m w := by
  intro j hj hr
  apply a j hj
  intro i hi
  have e := hr i hi
  simp only [kickOfLeft] at e ⊢
  rw [h _ (by omega)]
  exact e

/-- Avoiding a word is closed under shorter horizons. -/
theorem avoids_down {b : Nat → Bool} {m j : Nat} {w : List Bool} (hj : j ≤ m)
    (a : AvoidsWordBefore b m w) : AvoidsWordBefore b j w :=
  fun i hi => a i (by omega)

/-- `GE2` is closed under shorter horizons. -/
theorem ge2_down {b : Nat → Bool} {m j : Nat} (hj : j ≤ m) (h : GE2 b m) : GE2 b j :=
  ⟨⟨fun hp => h.1.1 (by omega), fun i hi => h.1.2.1 i (by omega),
    fun i hi => h.1.2.2 i (by omega)⟩, fun i hi => h.2 i (by omega)⟩

/-- `Strong` at horizon `m` reads only the first `2m` trace bits. -/
theorem strong_local : LocalTest Strong := by
  intro b b' m h s
  obtain ⟨⟨⟨⟨g, thirty⟩, fam⟩, wa, wb⟩, blocks⟩ := s
  refine ⟨⟨⟨⟨prefixDet_GE2 b b' m h g, fun w hw => avoids_local w h (thirty w hw)⟩,
    fun w hw => avoids_local w h (fam w hw)⟩, avoids_local _ h wa, avoids_local _ h wb⟩, ?_⟩
  intro j hj
  obtain ⟨i, h6, h132, hw, hne⟩ := blocks j hj
  refine ⟨i, h6, h132, hw, ?_⟩
  simp only [kickOfLeft] at hne ⊢
  rw [← h _ (by omega)]
  exact hne

/-- `Strong` is closed under shorter horizons. -/
theorem strong_down : ∀ b m j, j ≤ m → Strong b m → Strong b j := by
  intro b m j hj s
  obtain ⟨⟨⟨⟨g, thirty⟩, fam⟩, wa, wb⟩, blocks⟩ := s
  exact ⟨⟨⟨⟨ge2_down hj g, fun w hw => avoids_down hj (thirty w hw)⟩,
    fun w hw => avoids_down hj (fam w hw)⟩, avoids_down hj wa, avoids_down hj wb⟩,
    fun i hi => blocks i (by omega)⟩

/-- `NoSeed` is uniform escape at each bounded weight. -/
theorem noSeed_iff_uniform : NoSeed ↔ Uniform Strong :=
  Rule30SparseEscape.noSeed_iff_uniform Strong strong_local

/-- `NoSeed` is a lifetime bounded by a function of the weight. -/
theorem noSeed_iff_lifetime :
    NoSeed ↔ ∃ g : Nat → Nat, ∀ m X, Strong (tr X) m → m < g (wtH (2 * m) X) :=
  Rule30SparseEscape.noSeed_iff_lifetime Strong strong_local strong_down

/-- `NoSeed` is the existence of a mass function for `Strong`. -/
theorem noSeed_iff_mass :
    NoSeed ↔ ∃ g, Rule30PeriodTwoWidth13.MassBoundFunP Strong g :=
  Rule30SparseEscape.noSeed_iff_mass Strong strong_local strong_down
    (fun _ _ h => h.1.1.1.1.1)

/-- `NoSeedGE2` gives the weakest `NoSeed`, through the chain of languages. -/
theorem noSeed_of_ge2 (h : NoSeedGE2) : NoSeed := by
  obtain ⟨a, b, c, d, _⟩ := Rule30PeriodTwoSynthesis.noSeed_chain
  exact d (c (b (a h)))

/-- Any positive linear mass floor on GE2 implies `NoSeed`. -/
theorem noSeed_of_massFloorGE2 {q d : Nat} (hq : 0 < q)
    (h : Rule30PeriodTwoQuintupleExclusions.MassFloorGE2 q d) : NoSeed :=
  noSeed_of_ge2 (Rule30PeriodTwoQuintupleExclusions.noSeed_GE2_of_massFloorGE2 hq h)

/-- The open slope-4 hypothesis on GE2 implies the weakest `NoSeed`. -/
theorem noSeed_of_conjS4GE2 (h : ConjS4GE2) : NoSeed :=
  noSeed_of_massFloorGE2 (q := 4) (d := 0) (by decide)
    (fun m Y hm hY hg => by have := h m Y hm hY hg; omega)

/-! ### The kernel-checked part -/

/-- For each weight `k`, a depth `n` with `dead n 1 0 10 k = true`. It is the smallest one found by
evaluation; the kernel checks only that the search closes there (`table_dead`). -/
def table : List (Nat × Nat) :=
  [(0,1),(1,2),(2,5),(3,9),(4,14),(5,17),(6,18),(7,22),(8,23),(9,34),(10,36),(11,40),
   (12,43),(13,44),(14,45),(15,47),(16,55),(17,58),(18,63),(19,64),(20,66),(21,72),(22,76),
   (23,79),(24,80)]

/-- The largest weight in `table`. -/
def K : Nat := 24

/-- `table` lists the weights `0, …, K` in order. -/
theorem table_weights : table.map Prod.fst = List.range (K + 1) := by decide

/-- Each depth is within the slope-4 bound. -/
theorem table_slope : table.all (fun p => p.2 < 2 || p.2 / 2 * 2 + 2 ≤ 4 * p.1) = true := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The kernel runs the search at each pair of `table`. -/
theorem table_dead : table.all (fun p => Rule30GE2Budget.dead p.2 1 0 10 p.1) = true := by
  decide +kernel

/-- A closing depth within the slope-4 bound, for each weight `k ≤ K`. -/
theorem entry {k : Nat} (hk : k ≤ K) :
    ∃ n, Rule30GE2Budget.dead n 1 0 10 k = true ∧ (n < 2 ∨ n / 2 * 2 + 2 ≤ 4 * k) := by
  have mem : k ∈ table.map Prod.fst := by
    rw [table_weights]; exact List.mem_range.mpr (by omega)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  have d := List.all_eq_true.mp table_dead p hp
  have s := List.all_eq_true.mp table_slope p hp
  refine ⟨p.2, d, ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq] at s
  exact s

/-- `ConjS4GE2` for every seed with at most `K` black cells among its first `2m` bits. -/
theorem conjS4GE2_upto (m Y : Nat) (hm : 1 ≤ m) (_hY : Y < 2 ^ (2 * m))
    (hg : GE2 (tr Y) m) (light : Rule30PeriodTwoMass.wt (2 * m) Y ≤ K) :
    2 * m + 2 ≤ 4 * Rule30PeriodTwoMass.wt (2 * m) Y := by
  obtain ⟨n, dn, bound⟩ := entry light
  have short : 2 * m ≤ n := by
    apply Nat.le_of_not_lt
    intro lt
    have f := Rule30GE2Budget.floor_of_check hg (show 1 + n ≤ 2 * m by omega) dn
    have mono := wtH_mono Y (show 1 + n ≤ 2 * m by omega)
    have hw := weight_eq (2 * m) Y
    omega
  omega

/-- If the search closes at some depth for every weight above `K`, then `NoSeed` holds. The
weights up to `K` are already closed by `table_dead`. -/
theorem noSeed_of_dead (h : ∀ k, K < k → ∃ n, Rule30GE2Budget.dead n 1 0 10 k = true) :
    NoSeed :=
  noSeed_of_ge2 (Rule30GE2Budget.schedule fun k _ => by
    by_cases hk : k ≤ K
    · obtain ⟨n, dn, _⟩ := entry hk
      exact ⟨n, dn⟩
    · exact h k (by omega))

/-- The first `K + 1` cases of uniform escape for `Strong`. -/
theorem escape_upto (b : Nat) (hb : b ≤ K + 1) :
    ∃ n, ∀ X < 2 ^ (2 * n), Through Strong n X → b ≤ Rule30PeriodTwoMass.wt (2 * n) X := by
  by_cases b0 : b = 0
  · exact ⟨0, fun _ _ _ => by omega⟩
  obtain ⟨n, dn, _⟩ := entry (k := b - 1) (by omega)
  refine ⟨n + 1, fun X _ th => ?_⟩
  have hg : GE2 (tr X) (n + 1) := (th (n + 1) (Nat.le_refl _)).1.1.1.1
  have f := Rule30GE2Budget.floor_of_check hg (by omega) dn
  have mono := wtH_mono X (show 1 + n ≤ 2 * (n + 1) by omega)
  have hw := weight_eq (2 * (n + 1)) X
  omega

end Ruliology.CellularAutomata.Rule30StrongEscape
