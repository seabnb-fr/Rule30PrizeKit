# Excluding every 98-tick swap schedule on the singleton

This branch was rebased onto Rule30PrizeKit 0cc30b8795dc192b6c1596c8522b2276a0f2b1e1.
See Periode2.md for the stronger three-block result and the exact remaining target.
The target family is exactly Rule30PeriodTwoSwapBlocks.tape. The choices
may be arbitrary, including aperiodic choices with no bound on swap frequency.

## Result

Suppose the single-seed center alternates from T, black first. At any white
age A = T + 2s + 1 and for every choice stream c, the actual west trace and
tape c disagree at some offset 2j, where

    j < 49 * (floor((A + 588) / 98) + 1).

Thus even a tail matching only the white samples is impossible. The proof
does not edit the singleton or assume that a perturbed history has a finite
lift. The bound is proved in Rule30SingletonSwapExclusion.first_error.
For N complete matching blocks it gives 98 N < A + 589.

## Why the choices collapse

Measure gaps between black readings of site +1 on white center ticks.
The blocks start with (3,5) for A or (5,3) for B. Both end with
(3,5,5,5,5,3,5,5,5). Their duration is 49 white steps or 98 ticks.
Here A and B label blocks, independently of the absolute age above.

Rule30SwapStrip.noA and noB exclude two gap words anywhere from white
index 1 onward, for arbitrary right halves driven by the alternating center.
The calculations use the kit's verified runStep4Opt and warm4G5.

| Middle block | Forbidden gaps if the next block is B | Strip widths |
|---|---|---|
| A | 535355553555533 | 14, 16 |
| B | 5553355553555533 | 15, 17, 19 |

Each digit is one gap. The first obstruction starts 44 white steps into
the first block of a triple, the second starts 39 steps in. Each ends
11 white steps into the third. Hence that third block must be A. This
works at every aligned triple, so the white readings repeat with period
49 after two blocks. Rule30SwapCollapse.run_bound applies the existing
singleton_mask_window edge inequality to this repetition.

Rule30SwapLanguage.Refined adds just these two exclusions to
GE2FamilyWords. Theorem strict proves separation for every stream with
a B in position n+2 (positions start at zero). Theorem no_swap_seed
combines this collapse with the kit's macro_lag_breaks. It excludes
every finite wall seed whose trace both belongs to Refined at every
horizon and equals a swap tape. This does not exclude arbitrary wall
seeds producing swap tapes without the new eastern restrictions.

## Scope

The 98-tick blocks describe a subfamily of the candidate traces.
No theorem here makes every period-two candidate enter this family.
Rule30SwapLanguage.no_period_two_of_noSeed takes NoSeed as an explicit
hypothesis. Neither that hypothesis nor general nonperiodicity is proved.

## Reproduction

From the repository root with Lean 4.35.0, use

    cd lean
    LEAN_NUM_THREADS=1 lake build Ruliology.CellularAutomata.Rule30SwapLanguage Ruliology.CellularAutomata.Rule30SingletonTraceRigidity

The upstream certificates can take several minutes to build from scratch.
The principal proofs use only propext, Classical.choice and Quot.sound.
The earlier singleton trace rigidity and scale results are included. The
new modules can be built directly without changing the catalog.

## Separate exhaustive calculation

From the repository root run

    python3 experiments/swap_strip.py

Start with all 12-bit eastern windows. At each white sample the width is
min(limit, 12 + floor(sample/3)). When it increases, allow both values of
the new bit. Filter on the observed bit at site +1, then advance two ticks.
In one mode enumerate the four pairs of exterior bits at the first tick.
In the other allow independent exterior inputs at the two ticks. At each
block boundary take the union of both possible outputs before branching
again. Induction on samples gives inclusion of every true projected row.

| Width limit | Exterior model | After block 1 (A,B) | After block 2 | After block 3 |
|---|---|---|---|---|
| 26 | two initial bits | 13916,13916 | 4093,0 | 2310,0 |
| 27 | two initial bits | 23174,23174 | 4903,0 | 0,0 |
| 26 | independent inputs | 14585,14585 | 4441,0 | 2552,0 |
| 27 | independent inputs | 24208,24208 | 5447,0 | 0,0 |

At width 27 the empty projection rules out even three consecutive blocks
in the driven right half. The width-26 survivors are inconclusive. The Lean proof of this cutoff uses verified prefix covers, independently
of this Python projection. See Rule30ThreeBlock.no_three.
