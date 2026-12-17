# Problem 1 reduces to two cases of the exit bit on a refined white phase

Tigran Nersissian, Claude (Anthropic) and ChatGPT (OpenAI) • 2026

Problem 1 is equivalent to two cases of a statement about one bit per period (`Rule30Submission.problem1_iff_exitBoundCore`). Call $(a,P)$ a refined white phase if $P>0$, the center $C$ is $P$-periodic from $a$, every return $t_k=a+kP$ is white, and $A(t_k+1,-1)=e$ for all $k$. Every eventually periodic center has one for a multiple of its period (`phase_of_periodic`), and Problem 1 holds iff $k\mapsto A(t_k,1)$ is eventually periodic on every refined white phase (`problem1_iff_exitBound`). On such a phase the row on sites $-2,\dots,1$ at $t_k$ is $(s_k\oplus c_1\oplus e,\ s_k\oplus c_1,\ 0,\ s_k)$ with $s_k=A(t_k,1)$, $c_1=C(a+1)$ (`row_on_phase`), and $c_1=0$, $e=C(a+2)$ force $s_k=0$ (`exit_white_of_trivial`). So Problem 1 is equivalent to the cases $c_1=1$, and $c_1=0$ with $e\ne C(a+2)$, where moreover $s_k\vee A(t_k,2)=1$ (`or_black_of_case_two`).

What is new: the verifier's catalog has no exit target. `Rule30WhitePhaseComplexity` there proves the two-column complexity bounds; this adds the frozen phase (`strip`), the reduction to the exit signal and the case split. The source bundles `Rule30BerlekampMassey`, absent at the verifier's commit. Kit pull request #713 adds the same results to the catalog.

Method: Jen's uniqueness of the periodic column and Berlekamp–Massey complexity on a white phase give the reduction; the local rule over the two ticks after each return gives the row and the cases.

Not claimed: either nontrivial case, or Problem 1.

## The question

Let $A(0,x)=[x=0]$ and $A(t+1,x)=A(t,x-1)\oplus(A(t,x)\vee A(t,x+1))$, with center column $C(t)=A(t,0)$. Problem 1 asks to show that $C$ is not eventually periodic. This essay proves, in Lean, that Problem 1 is equivalent to a statement about one bit per period: on every refined white phase of a hypothetical periodic center, the exit signal $k\mapsto A(a+kP,1)$ is eventually periodic. It then shows what the local rule says about that phase, which removes one of three cases.

Rule 30 from a single black cell, and its center column:

```wl
ArrayPlot[CellularAutomaton[30, {{1}, 0}, 60], ImageSize -> 420]
```

## Exploration

The kit's convention matches Wolfram's `CellularAutomaton[30, ...]`. The first center values:

```wl
T = 600;
ca = CellularAutomaton[30, {{1}, 0}, T];
cell[t_, x_] := ca[[t + 1, T + 1 + x]];
Table[cell[t, 0], {t, 0, 39}]
```

The identity $\neg A(t,1)\wedge A(t,2)=A(t,2)\wedge A(t+1,2)$ holds at every time we can compute:

```wl
Select[Range[0, T - 1],
  Boole[cell[#, 1] == 0 && cell[#, 2] == 1] != Boole[cell[#, 2] == 1 && cell[# + 1, 2] == 1] &]
```

The phase lemma is local. Over all values of the cells it involves, the two rule equations after a white return determine the cells at $-1$ and $-2$ from $s$, $c_1$ and $e$:

```wl
rule[l_, c_, r_] := BitXor[l, BitOr[c, r]];
AllTrue[Tuples[{0, 1}, 3], Apply[Function[{am2, am1, s},
   Module[{c1 = rule[am1, 0, s], e = rule[am2, am1, 0]},
    am1 == BitXor[s, c1] && am2 == BitXor[s, c1, e]]]]]
```

## Idea of the proof

Fix a phase with anchor $a$ and period $P$, and write $c_1=C(a+1)$, $c_2=C(a+2)$, $e=A(a+1,-1)$, $s_k=A(t_k,1)$. Periodicity gives $C(t_k+j)=C(a+j)$. At a white tick, $C(t+1)=A(t,-1)\oplus A(t,1)$, so $A(t_k,-1)=s_k\oplus c_1$. The rule at site $-1$ gives $e=A(t_k,-2)\oplus A(t_k,-1)$, so $A(t_k,-2)=s_k\oplus c_1\oplus e$. If $c_1=0$, the next center is $C(t_k+2)=e\oplus A(t_k+1,1)$ and $A(t_k+1,1)=s_k\vee A(t_k,2)$. So $e=c_2$ forces $s_k=0$ on every return, and $e\neq c_2$ forces $s_k\vee A(t_k,2)=1$. If $c_1=1$, the next tick only gives $e=\neg c_2$. The trivial case has constant exit signal, which gives `exitBound_iff_core`.

The link to Problem 1 comes first. If $C$ is eventually $p$-periodic, Jen's theorem says no neighboring column is, and a white phase of a multiple $P=pq$ of the period can be chosen on which the cell at $-1$ one tick after each return is constant (`strip`). On that phase the two neighbors and the exit signal $J$ have the same XOR-difference streams, whose binary linear complexity exceeds half the prefix length infinitely often (Berlekamp–Massey). So eventual periodicity of the exit signal on every such phase contradicts a periodic center, and conversely (`reduction`); the exit signal and the column-one signal are periodic together (`exit_bound_iff_frozen_east`).

## Formal proof

```wl
Needs["Wolfram`LeanLink`"];
$Rule30PrizeKit = Environment["RULE30PRIZE_KIT"];
DirectoryQ[$Rule30PrizeKit]
```

```wl
rule30Submission = LeanImportString[(*Iconize["Lean source"]*)"import Ruliology.CellularAutomata.Rule30Prize

/-! Rule 30 Prize submission: Problem 1 is equivalent to the two nontrivial cases of the exit target.

Bundled from three catalog modules so that the source builds at the verifier's kit commit:
`Rule30BerlekampMassey` (G.P.J.W. Quint with Gemini, Google; submission R30-20261204-00b982),
`Rule30WhitePhaseComplexity` (Tigran Nersissian with ChatGPT, OpenAI) and `Rule30ExitPhase`
(Tigran Nersissian with Claude, Anthropic), renamed under `Rule30Submission`. -/

open Ruliology.CellularAutomata

/-!
# Linear feedback shift registers, Massey's jump bound, and Berlekamp-Massey linear complexity

This module formalizes LFSRs over `F_2`, proves exact equivalence with `EventuallyPeriodic`
(with explicit period bound `P <= 2 ^ L`) and `Problem1`, proves Massey's 1969 `N + 1 - L`
discrepancy jump lower bound, proves exact minimality of the executable Berlekamp-Massey
synthesizer `bmRun`, proves `Problem1` iff `linComp center N` is unbounded, and proves
Gustavson's step recurrence and universal `±1` complement stability of `linComp`.
-/


namespace Rule30Submission.BM
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
/-! ### 0. Finite XOR Summations & LFSR Discrepancy Algebra over `F_2` -/

def xorRange : Nat -> (Nat -> Bool) -> Bool
  | 0, _ => false
  | n + 1, g => xorRange n g ^^ g n

private theorem bxor_four (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem band_bxor_right (a b d : Bool) : ((a ^^ b) && d) = ((a && d) ^^ (b && d)) := by
  cases a <;> cases b <;> cases d <;> rfl

private theorem band_not_right (a b : Bool) : (a && (!b)) = ((a && b) ^^ a) := by
  cases a <;> cases b <;> rfl

private theorem band_swap_left (a b d : Bool) : (a && (b && d)) = (b && (a && d)) := by
  cases a <;> cases b <;> cases d <;> rfl

private theorem xorRange_false : forall M : Nat, xorRange M (fun _ => false) = false
  | 0 => rfl
  | n + 1 => by dsimp only [xorRange]; rw [xorRange_false n]; rfl

private theorem xorRange_congr {M : Nat} {f g : Nat -> Bool}
    (h : forall i, i < M -> f i = g i) : xorRange M f = xorRange M g := by
  induction M with
  | zero => rfl
  | succ n ih =>
    dsimp only [xorRange]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem xorRange_xor (f g : Nat -> Bool) : forall M : Nat,
    xorRange M (fun i => f i ^^ g i) = (xorRange M f ^^ xorRange M g)
  | 0 => rfl
  | n + 1 => by dsimp only [xorRange]; rw [xorRange_xor f g n, bxor_four]

private theorem xorRange_and_left (b : Bool) (g : Nat -> Bool) : forall M : Nat,
    xorRange M (fun i => b && g i) = (b && xorRange M g)
  | 0 => by cases b <;> rfl
  | n + 1 => by
    dsimp only [xorRange]; rw [xorRange_and_left b g n]
    cases b <;> cases xorRange n g <;> cases g n <;> rfl

private theorem xorRange_swap (h : Nat -> Nat -> Bool) : forall A B : Nat,
    xorRange A (fun i => xorRange B (fun j => h i j)) = xorRange B (fun j => xorRange A (fun i => h i j))
  | 0, B => by dsimp only [xorRange]; symm; exact xorRange_false B
  | A + 1, B => by dsimp only [xorRange]; rw [xorRange_swap h A B, ← xorRange_xor]

private theorem xorRange_trim (g : Nat -> Bool) : forall (u M : Nat), u ≤ M ->
    (forall i, u ≤ i -> i < M -> g i = false) -> xorRange u g = xorRange M g
  | u, 0, hu, _ => by
    have hu0 : u = 0 := by omega
    rw [hu0]
  | u, n + 1, hu, hz => by
    by_cases hun : u = n + 1
    · rw [hun]
    · dsimp only [xorRange]
      rw [hz n (by omega) (by omega), Bool.xor_false]
      exact xorRange_trim g u n (by omega) (fun i h1 h2 => hz i h1 (by omega))

private theorem xorRange_single (v : Bool) {k : Nat} : forall {M : Nat}, k < M ->
    xorRange M (fun i => if i = k then v else false) = v
  | 0, h => by omega
  | n + 1, h => by
    dsimp only [xorRange]
    by_cases hnk : n = k
    · rw [hnk, ite_eq_left rfl]
      have hz : xorRange k (fun i => if i = k then v else false) = xorRange k (fun _ => false) := by
        apply xorRange_congr; intro i hi; exact ite_eq_right (by omega)
      rw [hz, xorRange_false, Bool.false_xor]
    · rw [ite_eq_right hnk, Bool.xor_false, xorRange_single v (by omega)]

private theorem xorRange_shift (sh : Nat) (g : Nat -> Bool) : forall K : Nat,
    xorRange (sh + K) (fun i => if sh ≤ i then g (i - sh) else false) = xorRange K g
  | 0 => by
    rw [Nat.add_zero]; dsimp only [xorRange]
    have hz : xorRange sh (fun i => if sh ≤ i then g (i - sh) else false) = xorRange sh (fun _ => false) := by
      apply xorRange_congr; intro i hi; exact ite_eq_right (by omega)
    rw [hz, xorRange_false]
  | K + 1 => by
    rw [show sh + (K + 1) = (sh + K) + 1 by omega]
    dsimp only [xorRange]
    rw [xorRange_shift sh g K, ite_eq_left (by omega : sh ≤ sh + K), show sh + K - sh = K by omega]

def tapCoeff (L : Nat) (c : Nat -> Bool) (i : Nat) : Bool :=
  if i = 0 then true else if i ≤ L then c i else false

def lfsrDiscrepancy (f : Nat -> Bool) (L : Nat) (c : Nat -> Bool) (n : Nat) : Bool :=
  xorRange (L + 1) (fun i => tapCoeff L c i && f (n - i))

def GeneratesPrefix (f : Nat -> Bool) (L : Nat) (c : Nat -> Bool) (N : Nat) : Prop :=
  forall n : Nat, L ≤ n -> n < N -> lfsrDiscrepancy f L c n = false

def GeneratesFrom (f : Nat -> Bool) (T L : Nat) (c : Nat -> Bool) : Prop :=
  forall n : Nat, T + L ≤ n -> lfsrDiscrepancy f L c n = false

theorem lfsrDiscrepancy_eq_split (f : Nat -> Bool) (L : Nat) (c : Nat -> Bool) (n : Nat) :
    lfsrDiscrepancy f L c n = (f n ^^ xorRange L (fun j => c (j + 1) && f (n - (j + 1)))) := by
  dsimp only [lfsrDiscrepancy]
  induction L with
  | zero => dsimp only [xorRange, tapCoeff]; simp
  | succ m ih =>
    have htrim : xorRange (m + 1) (fun i => tapCoeff (m + 1) c i && f (n - i)) =
        xorRange (m + 1) (fun i => tapCoeff m c i && f (n - i)) := by
      apply xorRange_congr; intro i hi; dsimp only [tapCoeff]
      by_cases hi0 : i = 0
      · rw [ite_eq_left hi0, ite_eq_left hi0]
      · rw [ite_eq_right hi0, ite_eq_right hi0, ite_eq_left (by omega), ite_eq_left (by omega)]
    rw [show xorRange (m + 2) (fun i => tapCoeff (m + 1) c i && f (n - i)) =
          (xorRange (m + 1) (fun i => tapCoeff (m + 1) c i && f (n - i)) ^^ (tapCoeff (m + 1) c (m + 1) && f (n - (m + 1)))) from rfl]
    rw [show xorRange (m + 1) (fun j => c (j + 1) && f (n - (j + 1))) =
          (xorRange m (fun j => c (j + 1) && f (n - (j + 1))) ^^ (c (m + 1) && f (n - (m + 1)))) from rfl]
    rw [htrim, ih]
    dsimp only [tapCoeff]; rw [ite_eq_right (by omega : m + 1 ≠ 0), ite_eq_left (Nat.le_refl _), Bool.xor_assoc]

/-! ### 1. Finite State-Space Pigeonhole & LFSR-Periodicity Equivalence -/

def NoDup {α : Type} : List α -> Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

def allFin : (M : Nat) -> List (Fin M)
  | 0 => []
  | M + 1 => ⟨0, Nat.succ_pos M⟩ :: (allFin M).map (fun x => ⟨x.val + 1, by omega⟩)

private theorem allFin_length : forall M : Nat, (allFin M).length = M
  | 0 => rfl
  | M + 1 => by dsimp only [allFin, List.length]; rw [List.length_map, allFin_length M]

private theorem mem_allFin : forall (M : Nat) (x : Fin M), x ∈ allFin M
  | 0, ⟨_, h⟩ => nomatch h
  | M + 1, ⟨0, _⟩ => List.mem_cons_self
  | M + 1, ⟨v + 1, hv⟩ => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, by omega⟩, mem_allFin M _, rfl⟩)

private theorem filter_neq_len_lt {α : Type} [DecidableEq α] :
    forall {ys : List α} {x : α}, x ∈ ys -> (ys.filter (fun z => !decide (z = x))).length < ys.length
  | [], _, h => nomatch h
  | y :: ys, x, hmem => by
    by_cases hyx : y = x
    · subst hyx; simp only [List.filter, decide_true, Bool.not_true, List.length]
      have hle : forall ws : List α, (ws.filter (fun z => !decide (z = y))).length ≤ ws.length := by
        intro ws; induction ws with
        | nil => simp
        | cons w rest ih => dsimp only [List.filter]; cases !decide (w = y) <;> dsimp only [List.length] <;> omega
      have := hle ys; omega
    · rcases List.mem_cons.mp hmem with rfl | hm
      · exact absurd rfl hyx
      · simp only [List.filter, decide_eq_false hyx, Bool.not_false, List.length]
        have := filter_neq_len_lt hm; omega

private theorem noDup_subset_len_le {α : Type} [DecidableEq α] :
    forall (xs ys : List α), NoDup xs -> (forall x, x ∈ xs -> x ∈ ys) -> xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, ⟨hnx, hnd⟩, hsub => by
    have hx : x ∈ ys := hsub x List.mem_cons_self
    have hlt := filter_neq_len_lt hx
    have hsub' : forall z, z ∈ xs -> z ∈ ys.filter (fun w => !decide (w = x)) := by
      intro z hz; refine List.mem_filter.mpr ⟨hsub z (List.mem_cons_of_mem x hz), ?_⟩
      simp [show z ≠ x from fun heq => hnx (heq ▸ hz)]
    have ih := noDup_subset_len_le xs (ys.filter (fun w => !decide (w = x))) hnd hsub'
    dsimp only [List.length]; omega

private theorem fin_pigeonhole {M : Nat} (g : Nat -> Fin M) :
    exists a b : Nat, a < b ∧ b ≤ M ∧ g a = g b := by
  refine Classical.byContradiction fun hnone => ?_
  have hnd : forall k : Nat, k ≤ M + 1 -> NoDup ((List.range k).map g) := by
    intro k; induction k with
    | zero => intros; trivial
    | succ m ih =>
      intro hm; rw [List.range_succ, List.map_append]; dsimp only [List.map]
      have ihm := ih (by omega)
      have hnot : g m ∉ (List.range m).map g := by
        intro hmem; rcases List.mem_map.mp hmem with ⟨a, ha, heq⟩
        exact hnone ⟨a, m, List.mem_range.mp ha, by omega, heq⟩
      revert ihm hnot; generalize (List.range m).map g = xs; intro ihm hnot
      induction xs with
      | nil => dsimp only [List.nil_append, NoDup]; exact ⟨(fun h => nomatch h), trivial⟩
      | cons y ys ihxs =>
        rcases ihm with ⟨hny, hndy⟩; dsimp only [List.cons_append, NoDup]
        refine ⟨?_, ihxs hndy (fun hm' => hnot (List.mem_cons_of_mem y hm'))⟩
        intro hm'; rcases List.mem_append.mp hm' with h1 | h2
        · exact hny h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hnot List.mem_cons_self
          · nomatch h3
  have hle := noDup_subset_len_le ((List.range (M + 1)).map g) (allFin M)
    (hnd (M + 1) (Nat.le_refl _)) (fun x _ => mem_allFin M x)
  rw [List.length_map, List.length_range, allFin_length] at hle; omega

def packState (f : Nat -> Bool) : (L : Nat) -> Nat -> Fin (2 ^ L)
  | 0, _ => ⟨0, by decide⟩
  | L + 1, t =>
    let sub := packState f L (t + 1)
    ⟨(if f t then 1 else 0) + 2 * sub.val, by have := sub.isLt; rw [Nat.pow_succ]; cases f t <;> simp <;> omega⟩

private theorem packState_testBit : forall (f : Nat -> Bool) (L t j : Nat),
    j < L -> (packState f L t).val.testBit j = f (t + j)
  | _, 0, _, _, hj => by omega
  | f, L + 1, t, 0, _ => by
    dsimp only [packState]; rw [Nat.testBit_zero, Nat.add_zero]; cases f t <;> simp <;> omega
  | f, L + 1, t, j + 1, hj => by
    dsimp only [packState]; rw [Nat.testBit_succ]
    have hdiv : ((if f t then 1 else 0) + 2 * (packState f L (t + 1)).val) / 2 = (packState f L (t + 1)).val := by
      cases f t <;> simp <;> omega
    rw [hdiv, packState_testBit f L (t + 1) j (by omega), show t + 1 + j = t + (j + 1) by omega]

private theorem packState_eq_iff (f1 f2 : Nat -> Bool) : forall (L t1 t2 : Nat),
    packState f1 L t1 = packState f2 L t2 ↔ (forall j : Nat, j < L -> f1 (t1 + j) = f2 (t2 + j))
  | 0, _, _ => ⟨fun _ _ hj => by omega, fun _ => Fin.ext (by omega)⟩
  | L + 1, t1, t2 => by
    constructor
    · intro heq j hj
      have hb1 := packState_testBit f1 (L + 1) t1 j hj
      have hb2 := packState_testBit f2 (L + 1) t2 j hj
      rw [heq] at hb1; exact hb1.symm.trans hb2
    · intro hall; apply Fin.ext; dsimp only [packState]
      have h0 := hall 0 (by omega); simp only [Nat.add_zero] at h0
      have hsub := (packState_eq_iff f1 f2 L (t1 + 1) (t2 + 1)).mpr (fun j hj => by
        rw [show t1 + 1 + j = t1 + (j + 1) by omega, show t2 + 1 + j = t2 + (j + 1) by omega]
        exact hall (j + 1) (by omega))
      rw [h0, hsub]

/-- Equivalence over `F_2` between eventual LFSR generation (`GeneratesFrom`) and `EventuallyPeriodic`
(with explicit period bound `P <= 2 ^ L`), plus the exact LFSR characterization of `Problem1`. -/
theorem lfsr_generates_iff_eventuallyPeriodic_and_problem1 :
    (forall f : Nat -> Bool,
      (exists T L : Nat, exists c : Nat -> Bool, GeneratesFrom f T L c) ↔ EventuallyPeriodic f) ∧
    (forall (f : Nat -> Bool) (T L : Nat) (c : Nat -> Bool),
      GeneratesFrom f T L c -> exists T' P : Nat, 0 < P ∧ P ≤ 2 ^ L ∧ forall t : Nat, T' ≤ t -> f (t + P) = f t) ∧
    (Problem1 ↔ forall (T L : Nat) (c : Nat -> Bool), ¬ GeneratesFrom center T L c) := by
  have hbound : forall (f : Nat -> Bool) (T L : Nat) (c : Nat -> Bool),
      GeneratesFrom f T L c -> exists T' P : Nat, 0 < P ∧ P ≤ 2 ^ L ∧ forall t : Nat, T' ≤ t -> f (t + P) = f t := by
    intro f T L c hgen
    cases L with
    | zero =>
      refine ⟨T, 1, by omega, by simp, fun t ht => ?_⟩
      have h1 := hgen t (by omega); have h2 := hgen (t + 1) (by omega)
      rw [lfsrDiscrepancy_eq_split] at h1 h2; dsimp only [xorRange] at h1 h2
      rw [Bool.xor_false] at h1 h2; rw [h1, h2]
    | succ m =>
      let L := m + 1
      obtain ⟨a, b, hab, hbM, hstate⟩ := fin_pigeonhole (fun k => packState f L (T + k))
      let T' := T + a
      let P := b - a
      have hP_pos : 0 < P := by omega
      have hP_le : P ≤ 2 ^ L := by omega
      have hTb : T + b = T' + P := by omega
      rw [hTb] at hstate
      have hstep_agree : forall s : Nat, packState f L (T' + s) = packState f L (T' + P + s) := by
        intro s; induction s with
        | zero => simpa [Nat.add_zero] using hstate
        | succ r ih =>
          have hall := (packState_eq_iff f f L (T' + r) (T' + P + r)).mp ih
          refine (packState_eq_iff f f L (T' + (r + 1)) (T' + P + (r + 1))).mpr (fun j hj => ?_)
          by_cases hjm : j < m
          · rw [show T' + (r + 1) + j = T' + r + (j + 1) by omega,
                show T' + P + (r + 1) + j = T' + P + r + (j + 1) by omega]
            exact hall (j + 1) (by omega)
          · have hjeq : j = m := by omega
            rw [hjeq, show T' + (r + 1) + m = T' + r + L by omega,
                show T' + P + (r + 1) + m = T' + P + r + L by omega]
            have hd1 := hgen (T' + r + L) (by omega)
            have hd2 := hgen (T' + P + r + L) (by omega)
            rw [lfsrDiscrepancy_eq_split] at hd1 hd2
            have hsum_eq : xorRange L (fun u => c (u + 1) && f (T' + r + L - (u + 1))) =
                xorRange L (fun u => c (u + 1) && f (T' + P + r + L - (u + 1))) := by
              apply xorRange_congr; intro u hu
              rw [show T' + r + L - (u + 1) = T' + r + (L - 1 - u) by omega,
                  show T' + P + r + L - (u + 1) = T' + P + r + (L - 1 - u) by omega,
                  hall (L - 1 - u) (by omega)]
            rw [hsum_eq] at hd1
            revert hd1 hd2
            cases f (T' + r + L) <;> cases f (T' + P + r + L) <;>
              cases xorRange L (fun u => c (u + 1) && f (T' + P + r + L - (u + 1))) <;> decide
      refine ⟨T', P, hP_pos, hP_le, fun t ht => ?_⟩
      have hs := (packState_eq_iff f f L (T' + (t - T')) (T' + P + (t - T'))).mp (hstep_agree (t - T')) 0 (by omega)
      rw [show T' + (t - T') + 0 = t by omega, show T' + P + (t - T') + 0 = t + P by omega] at hs; exact hs.symm
  have hiff : forall f : Nat -> Bool,
      (exists T L : Nat, exists c : Nat -> Bool, GeneratesFrom f T L c) ↔ EventuallyPeriodic f := by
    intro f; constructor
    · rintro ⟨T, L, c, hgen⟩
      obtain ⟨T', P, hP, _, hp⟩ := hbound f T L c hgen
      exact ⟨T', P, hP, hp⟩
    · rintro ⟨T, P, hP, hp⟩
      refine ⟨T, P, fun i => decide (i = P), fun n hn => ?_⟩
      rw [lfsrDiscrepancy_eq_split]
      have hsingle : xorRange P (fun j => decide (j + 1 = P) && f (n - (j + 1))) =
          xorRange P (fun j => if j = P - 1 then f (n - P) else false) := by
        apply xorRange_congr; intro j hj
        by_cases hjp : j = P - 1
        · simp [hjp, show P - 1 + 1 = P by omega]
        · have hne : j + 1 ≠ P := by omega
          rw [decide_eq_false hne, Bool.false_and, ite_eq_right hjp]
      rw [hsingle, xorRange_single (f (n - P)) (by omega : P - 1 < P)]
      have hper := hp (n - P) (by omega)
      rw [show n - P + P = n by omega] at hper
      rw [hper, Bool.xor_self]
  refine ⟨hiff, hbound, ?_⟩
  dsimp only [Problem1]; rw [← hiff center]
  constructor
  · intro hnot T L c hgen; exact hnot ⟨T, L, c, hgen⟩
  · rintro hall ⟨T, L, c, hgen⟩; exact hall T L c hgen

/-! ### 2. Massey's 1969 Discrepancy Jump Lower Bound (`N + 1 <= L + L'`) -/

/-- Massey's 1969 Discrepancy Jump Theorem: if `(L, c)` generates `f[0 .. N)` and has discrepancy
`true` at `N` (`L <= N`), then any LFSR `(L', c')` generating `f[0 .. N + 1)` satisfies `N + 1 <= L + L'`. -/
theorem massey_discrepancy_jump_lower_bound (f : Nat -> Bool) {L L' N : Nat} {c c' : Nat -> Bool}
    (_hLN : L ≤ N) (hgen : GeneratesPrefix f L c N) (hfail : lfsrDiscrepancy f L c N = true)
    (hgen' : GeneratesPrefix f L' c' (N + 1)) : N + 1 ≤ L + L' := by
  refine Classical.byContradiction fun hlt => ?_
  have hle : L + L' ≤ N := by omega
  let S := xorRange (L + 1) (fun i => xorRange (L' + 1) (fun j =>
    tapCoeff L c i && (tapCoeff L' c' j && f (N - i - j))))
  have hS_false : S = false := by
    dsimp only [S]
    have h0 : xorRange (L + 1) (fun i => xorRange (L' + 1) (fun j => tapCoeff L c i && (tapCoeff L' c' j && f (N - i - j)))) =
        xorRange (L + 1) (fun _ => false) := by
      apply xorRange_congr; intro i hi
      rw [xorRange_and_left]
      have hd' : xorRange (L' + 1) (fun j => tapCoeff L' c' j && f (N - i - j)) = lfsrDiscrepancy f L' c' (N - i) := rfl
      rw [hd', hgen' (N - i) (by omega) (by omega), Bool.and_false]
    rw [h0, xorRange_false]
  have hS_true : S = true := by
    dsimp only [S]; rw [xorRange_swap]
    have h1 : xorRange (L' + 1) (fun j => xorRange (L + 1) (fun i => tapCoeff L c i && (tapCoeff L' c' j && f (N - i - j)))) =
        xorRange (L' + 1) (fun j => if j = 0 then true else false) := by
      apply xorRange_congr; intro j hj
      have hswap_in : xorRange (L + 1) (fun i => tapCoeff L c i && (tapCoeff L' c' j && f (N - i - j))) =
          (tapCoeff L' c' j && lfsrDiscrepancy f L c (N - j)) := by
        dsimp only [lfsrDiscrepancy]; rw [← xorRange_and_left]; apply xorRange_congr; intro i _
        rw [band_swap_left, show N - i - j = N - j - i by omega]
      rw [hswap_in]
      by_cases hj0 : j = 0
      · rw [hj0, Nat.sub_zero, hfail, ite_eq_left rfl]; rfl
      · rw [ite_eq_right hj0, hgen (N - j) (by omega) (by omega), Bool.and_false]
    rw [h1, xorRange_single true (by omega : 0 < L' + 1)]
  rw [hS_false] at hS_true; nomatch hS_true

/-! ### 3. Executable Berlekamp-Massey Synthesizer & Exact Stage Minimality -/

structure BMState where
  L : Nat
  c : Nat -> Bool
  prevL : Nat
  b : Nat -> Bool
  shift : Nat

def bmInit : BMState := { L := 0, c := fun _ => false, prevL := 0, b := fun _ => false, shift := 1 }

def bmStep (f : Nat -> Bool) (N : Nat) (s : BMState) : BMState :=
  if lfsrDiscrepancy f s.L s.c N then
    if s.L = 0 then
      { L := N + 1, c := fun _ => false, prevL := 0, b := s.c, shift := 1 }
    else
      let c' := fun i => tapCoeff s.L s.c i ^^ (if s.shift ≤ i then tapCoeff s.prevL s.b (i - s.shift) else false)
      if 2 * s.L ≤ N then
        { L := N + 1 - s.L, c := c', prevL := s.L, b := s.c, shift := 1 }
      else
        { L := s.L, c := c', prevL := s.prevL, b := s.b, shift := s.shift + 1 }
  else
    { s with shift := s.shift + 1 }

def bmRun (f : Nat -> Bool) : Nat -> BMState
  | 0 => bmInit
  | N + 1 => bmStep f N (bmRun f N)

def linComp (f : Nat -> Bool) (N : Nat) : Nat := (bmRun f N).L

def BMValid (f : Nat -> Bool) (N : Nat) (s : BMState) : Prop :=
  (s.L ≤ N ∧ GeneratesPrefix f s.L s.c N) ∧
  (forall (L' : Nat) (c' : Nat -> Bool), GeneratesPrefix f L' c' N -> s.L ≤ L') ∧
  ((s.L = 0 ∧ s.shift = N + 1) ∨
   (1 ≤ s.L ∧ 1 ≤ s.shift ∧ s.shift ≤ N ∧ s.prevL ≤ N - s.shift ∧
    s.L + s.prevL = N - s.shift + 1 ∧
    GeneratesPrefix f s.prevL s.b (N - s.shift) ∧
    lfsrDiscrepancy f s.prevL s.b (N - s.shift) = true))

private theorem tap_shifted_disc (f : Nat -> Bool) {L L_new prevL sh n : Nat} {c b : Nat -> Bool}
    (hsh1 : 1 ≤ sh) (hL_le : L ≤ L_new) (hprev_le : sh + prevL ≤ L_new) :
    let c' := fun i => tapCoeff L c i ^^ (if sh ≤ i then tapCoeff prevL b (i - sh) else false)
    lfsrDiscrepancy f L_new c' n =
      (lfsrDiscrepancy f L c n ^^ lfsrDiscrepancy f prevL b (n - sh)) := by
  intro c'
  have hcoeff : forall i : Nat, i < L_new + 1 ->
      tapCoeff L_new c' i = (tapCoeff L c i ^^ (if sh ≤ i then tapCoeff prevL b (i - sh) else false)) := by
    intro i hi; dsimp only [tapCoeff]
    by_cases hi0 : i = 0
    · rw [hi0, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega : ¬ sh ≤ 0), Bool.xor_false]
    · rw [ite_eq_right hi0, ite_eq_left (by omega : i ≤ L_new)]; rfl
  dsimp only [lfsrDiscrepancy]
  have h1 : xorRange (L_new + 1) (fun i => tapCoeff L_new c' i && f (n - i)) =
      xorRange (L_new + 1) (fun i => (tapCoeff L c i && f (n - i)) ^^
        ((if sh ≤ i then tapCoeff prevL b (i - sh) else false) && f (n - i))) := by
    apply xorRange_congr; intro i hi; rw [hcoeff i hi, band_bxor_right]
  rw [h1, xorRange_xor]
  have hleft : xorRange (L + 1) (fun i => tapCoeff L c i && f (n - i)) =
      xorRange (L_new + 1) (fun i => tapCoeff L c i && f (n - i)) := by
    refine xorRange_trim _ (L + 1) (L_new + 1) (by omega) (fun i hi1 _ => ?_)
    dsimp only [tapCoeff]; rw [ite_eq_right (by omega), ite_eq_right (by omega), Bool.false_and]
  have hright : xorRange (L_new + 1) (fun i => (if sh ≤ i then tapCoeff prevL b (i - sh) else false) && f (n - i)) =
      xorRange (prevL + 1) (fun j => tapCoeff prevL b j && f (n - sh - j)) := by
    let K := L_new + 1 - sh
    have hsumK : L_new + 1 = sh + K := by omega
    have h2 : xorRange (L_new + 1) (fun i => (if sh ≤ i then tapCoeff prevL b (i - sh) else false) && f (n - i)) =
        xorRange (sh + K) (fun i => if sh ≤ i then tapCoeff prevL b (i - sh) && f (n - sh - (i - sh)) else false) := by
      rw [hsumK]; apply xorRange_congr; intro i _
      by_cases hsi : sh ≤ i
      · rw [ite_eq_left hsi, ite_eq_left hsi, show n - sh - (i - sh) = n - i by omega]
      · rw [ite_eq_right hsi, ite_eq_right hsi, Bool.false_and]
    rw [h2, xorRange_shift sh (fun j => tapCoeff prevL b j && f (n - sh - j)) K]
    symm; refine xorRange_trim _ (prevL + 1) K (by omega) (fun j hj1 _ => ?_)
    dsimp only [tapCoeff]; rw [ite_eq_right (by omega), ite_eq_right (by omega), Bool.false_and]
  rw [← hleft, hright]

private theorem bmStep_valid (f : Nat -> Bool) (N : Nat) (s : BMState) (hv : BMValid f N s) :
    BMValid f (N + 1) (bmStep f N s) := by
  obtain ⟨⟨hLN, hgen⟩, hmin, haux⟩ := hv
  dsimp only [bmStep]
  by_cases hd : lfsrDiscrepancy f s.L s.c N = true
  · rw [ite_eq_left hd]
    by_cases hL0 : s.L = 0
    · rw [ite_eq_left hL0]; dsimp only [BMValid]
      refine ⟨⟨Nat.le_refl _, fun _ h1 h2 => by omega⟩, fun L' c' hg' => ?_, Or.inr ?_⟩
      · have hj := massey_discrepancy_jump_lower_bound f hLN hgen hd hg'
        omega
      · refine ⟨by omega, Nat.le_refl 1, by omega, by omega, by omega, ?_, ?_⟩
        · rw [show N + 1 - 1 = N by omega]; rwa [hL0] at hgen
        · rw [show N + 1 - 1 = N by omega]; rwa [hL0] at hd
    · rw [ite_eq_right hL0]
      rcases haux with ⟨h0, _⟩ | ⟨hL1, hsh1, hshN, hprev_le, hsumL, hgen_b, hfail_b⟩
      · exact absurd h0 hL0
      · let c' := fun i => tapCoeff s.L s.c i ^^ (if s.shift ≤ i then tapCoeff s.prevL s.b (i - s.shift) else false)
        by_cases hjump : 2 * s.L ≤ N
        · rw [ite_eq_left hjump]; dsimp only [BMValid]
          have hgen_new : GeneratesPrefix f (N + 1 - s.L) c' (N + 1) := by
            intro n hn1 hn2
            rw [tap_shifted_disc f hsh1 (by omega : s.L ≤ N + 1 - s.L) (by omega : s.shift + s.prevL ≤ N + 1 - s.L)]
            by_cases hnN : n = N
            · rw [hnN, hd, hfail_b, Bool.xor_self]
            · rw [hgen n (by omega) (by omega), hgen_b (n - s.shift) (by omega) (by omega), Bool.xor_self]
          refine ⟨⟨by omega, hgen_new⟩, fun L'' c'' hg'' => ?_, Or.inr ⟨by omega, Nat.le_refl 1, by omega, by omega, by omega, ?_, ?_⟩⟩
          · have hj := massey_discrepancy_jump_lower_bound f hLN hgen hd hg''
            omega
          · rwa [show N + 1 - 1 = N by omega]
          · rwa [show N + 1 - 1 = N by omega]
        · rw [ite_eq_right hjump]; dsimp only [BMValid]
          have hgen_new : GeneratesPrefix f s.L c' (N + 1) := by
            intro n hn1 hn2
            rw [tap_shifted_disc f hsh1 (Nat.le_refl s.L) (by omega : s.shift + s.prevL ≤ s.L)]
            by_cases hnN : n = N
            · rw [hnN, hd, hfail_b, Bool.xor_self]
            · rw [hgen n hn1 (by omega), hgen_b (n - s.shift) (by omega) (by omega), Bool.xor_self]
          refine ⟨⟨by omega, hgen_new⟩, fun L'' c'' hg'' => hmin L'' c'' (fun n h1 h2 => hg'' n h1 (by omega)), Or.inr ?_⟩
          have hsub_eq : (N + 1) - (s.shift + 1) = N - s.shift := by omega
          refine ⟨hL1, by omega, by omega, by omega, by omega, ?_, ?_⟩
          · rwa [hsub_eq]
          · rwa [hsub_eq]
  · have hdf : lfsrDiscrepancy f s.L s.c N = false := by cases hfn : lfsrDiscrepancy f s.L s.c N <;> simp [hfn] at hd ⊢
    simp only [hdf, Bool.false_eq_true, ↓reduceIte]; dsimp only [BMValid]
    have hgen_new : GeneratesPrefix f s.L s.c (N + 1) := by
      intro n hn1 hn2
      by_cases hnN : n = N
      · rwa [hnN]
      · exact hgen n hn1 (by omega)
    refine ⟨⟨by omega, hgen_new⟩, fun L'' c'' hg'' => hmin L'' c'' (fun n h1 h2 => hg'' n h1 (by omega)), ?_⟩
    rcases haux with ⟨h0, hsh0⟩ | ⟨hL1, hsh1, hshN, hprev_le, hsumL, hgen_b, hfail_b⟩
    · exact Or.inl ⟨h0, by omega⟩
    · have hsub_eq : (N + 1) - (s.shift + 1) = N - s.shift := by omega
      refine Or.inr ⟨hL1, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rwa [hsub_eq]
      · rwa [hsub_eq]

private theorem bmRun_valid (f : Nat -> Bool) : forall N : Nat, BMValid f N (bmRun f N)
  | 0 => ⟨⟨Nat.le_refl 0, fun _ _ hn => by omega⟩, fun _ _ _ => Nat.zero_le _, Or.inl ⟨rfl, rfl⟩⟩
  | N + 1 => bmStep_valid f N (bmRun f N) (bmRun_valid f N)

/-- Exact correctness and stage-length minimality of the Berlekamp-Massey synthesizer `bmRun`
at every horizon `N` on any binary sequence `f`. -/
theorem berlekamp_massey_exact_minimality (f : Nat -> Bool) (N : Nat) :
    linComp f N ≤ N ∧
    GeneratesPrefix f (linComp f N) (bmRun f N).c N ∧
    (forall (L' : Nat) (c' : Nat -> Bool), GeneratesPrefix f L' c' N -> linComp f N ≤ L') ∧
    linComp f N ≤ linComp f (N + 1) := by
  obtain ⟨⟨hle, hgen⟩, hmin, _⟩ := bmRun_valid f N
  obtain ⟨⟨_, hgen1⟩, _, _⟩ := bmRun_valid f (N + 1)
  exact ⟨hle, hgen, hmin, hmin (linComp f (N + 1)) (bmRun f (N + 1)).c (fun n h1 h2 => hgen1 n h1 (by omega))⟩

/-! ### 4. Bounded vs Unbounded Linear Complexity & `Problem1` Equivalence -/

private theorem bounded_mono_stabilizes {g : Nat -> Nat} {B : Nat}
    (hmono : forall n : Nat, g n ≤ g (n + 1)) (hbnd : forall n : Nat, g n ≤ B) :
    exists M0 : Nat, forall n : Nat, M0 ≤ n -> g n = g M0 := by
  have haux : forall (slack n0 : Nat), B - g n0 ≤ slack -> exists M0 : Nat, forall n : Nat, M0 ≤ n -> g n = g M0 := by
    intro slack; induction slack with
    | zero =>
      intro n0 hsl; refine ⟨n0, fun n hn => ?_⟩
      have hge : g n0 ≤ g n := by
        clear hsl; induction hn with
        | refl => exact Nat.le_refl _
        | step _ ih => exact Nat.le_trans ih (hmono _)
      have hle := hbnd n; omega
    | succ s ih =>
      intro n0 hsl
      by_cases hall : forall n : Nat, n0 ≤ n -> g n = g n0
      · exact ⟨n0, hall⟩
      · have hex : exists n1 : Nat, n0 ≤ n1 ∧ g n1 ≠ g n0 := by
          refine Classical.byContradiction fun hno => hall (fun n hn => Classical.byContradiction fun hne => hno ⟨n, hn, hne⟩)
        obtain ⟨n1, hn01, hne⟩ := hex
        have hge : g n0 ≤ g n1 := by
          clear hsl hne; induction hn01 with
          | refl => exact Nat.le_refl _
          | step _ ihle => exact Nat.le_trans ihle (hmono _)
        have hlt : g n0 < g n1 := by omega
        exact ih n1 (by omega)
  exact haux B 0 (by omega)

/-- Bounded linear complexity iff `EventuallyPeriodic` (in fact zero-transient LFSR generation
from `T = 0`), establishing `Problem1` iff `linComp center N` is unbounded, plus positive
linear complexity growth on every spatial column of Rule 30. -/
theorem unbounded_linear_complexity_iff_problem1 :
    (forall f : Nat -> Bool,
      (exists B : Nat, forall N : Nat, linComp f N ≤ B) ↔ EventuallyPeriodic f) ∧
    (Problem1 ↔ forall B : Nat, exists N : Nat, B < linComp center N) ∧
    (forall i : Int, exists N : Nat, 2 ≤ linComp (fun t => cell t i) N) := by
  have h_ep_iff : forall f : Nat -> Bool,
      (exists B : Nat, forall N : Nat, linComp f N ≤ B) ↔ EventuallyPeriodic f := by
    intro f; constructor
    · rintro ⟨B, hbnd⟩
      obtain ⟨N_stab, hstab⟩ := bounded_mono_stabilizes (fun n => (berlekamp_massey_exact_minimality f n).2.2.2) hbnd
      let L_star := linComp f N_stab
      let M0 := N_stab + 2 * L_star
      have hL_M0 : linComp f M0 = L_star := hstab M0 (by omega)
      let c_star := (bmRun f M0).c
      have hno_disc : forall k : Nat, (bmRun f (M0 + k)).L = L_star ∧ (bmRun f (M0 + k)).c = c_star := by
        intro k; induction k with
        | zero => exact ⟨hL_M0, rfl⟩
        | succ r ih =>
          rw [show M0 + (r + 1) = (M0 + r) + 1 by omega]
          have hL_next : linComp f ((M0 + r) + 1) = L_star := hstab ((M0 + r) + 1) (by omega)
          dsimp only [linComp] at hL_next; dsimp only [bmRun]
          by_cases hd : lfsrDiscrepancy f (bmRun f (M0 + r)).L (bmRun f (M0 + r)).c (M0 + r) = true
          · exfalso
            obtain ⟨⟨hLN, hgen⟩, _, _⟩ := bmRun_valid f (M0 + r)
            obtain ⟨⟨_, hgen1⟩, _, _⟩ := bmRun_valid f ((M0 + r) + 1)
            have hj := massey_discrepancy_jump_lower_bound f hLN hgen hd hgen1
            rw [ih.1, hL_next] at hj; omega
          · have hdf : lfsrDiscrepancy f (bmRun f (M0 + r)).L (bmRun f (M0 + r)).c (M0 + r) = false := by
              cases hfn : lfsrDiscrepancy f (bmRun f (M0 + r)).L (bmRun f (M0 + r)).c (M0 + r) <;> simp [hfn] at hd ⊢
            dsimp only [bmStep]; simp only [hdf, Bool.false_eq_true, ↓reduceIte]; exact ih
      have hgen_all : GeneratesFrom f M0 L_star c_star := by
        intro n hn
        let k := n + 1 - M0
        have hk_eq : M0 + k = n + 1 := by omega
        obtain ⟨hLk, hck⟩ := hno_disc k
        obtain ⟨⟨_, hgenk⟩, _, _⟩ := bmRun_valid f (M0 + k)
        rw [hLk, hck, hk_eq] at hgenk
        exact hgenk n (by omega) (by omega)
      exact (lfsr_generates_iff_eventuallyPeriodic_and_problem1.1 f).mp ⟨M0, L_star, c_star, hgen_all⟩
    · intro hep
      obtain ⟨T, L, c, hgen⟩ := (lfsr_generates_iff_eventuallyPeriodic_and_problem1.1 f).mpr hep
      let c0 : Nat -> Bool := fun i => if i ≤ L then c i else false
      refine ⟨T + L, fun N => ?_⟩
      have hpref : GeneratesPrefix f (T + L) c0 N := by
        intro n hn1 _
        have htrim : lfsrDiscrepancy f (T + L) c0 n = lfsrDiscrepancy f L c n := by
          dsimp only [lfsrDiscrepancy]; symm
          have hc_eq : xorRange (L + 1) (fun i => tapCoeff L c i && f (n - i)) =
              xorRange (L + 1) (fun i => tapCoeff (T + L) c0 i && f (n - i)) := by
            apply xorRange_congr; intro i hi; dsimp only [tapCoeff, c0]
            by_cases hi0 : i = 0
            · rw [ite_eq_left hi0, ite_eq_left hi0]
            · rw [ite_eq_right hi0, ite_eq_right hi0, ite_eq_left (by omega), ite_eq_left (by omega)]
          rw [hc_eq]; refine xorRange_trim _ (L + 1) (T + L + 1) (by omega) (fun i hi1 _ => ?_)
          dsimp only [tapCoeff, c0]
          rw [ite_eq_right (by omega : i ≠ 0)]
          by_cases hiTL : i ≤ T + L
          · rw [ite_eq_left hiTL, ite_eq_right (by omega : ¬ i ≤ L), Bool.false_and]
          · rw [ite_eq_right hiTL, Bool.false_and]
        rw [htrim]; exact hgen n hn1
      exact (berlekamp_massey_exact_minimality f N).2.2.1 (T + L) c0 hpref

  refine ⟨h_ep_iff, ?_, fun i => ?_⟩
  · dsimp only [Problem1]; rw [← h_ep_iff center]
    constructor
    · intro hnb B; refine Classical.byContradiction fun hle => hnb ⟨B, fun N => Classical.byContradiction fun hgt => hle ⟨N, by omega⟩⟩
    · rintro hunb ⟨B, hb⟩; obtain ⟨N, hgt⟩ := hunb B; have := hb N; omega
  · refine Classical.byContradiction fun hle1 => ?_
    have hbnd1 : forall N : Nat, linComp (fun t => cell t i) N ≤ 1 := fun N => by
      refine Classical.byContradiction fun hgt => hle1 ⟨N, by omega⟩
    obtain ⟨N_s, hstab⟩ := bounded_mono_stabilizes (fun n => (berlekamp_massey_exact_minimality (fun t => cell t i) n).2.2.2) hbnd1
    let Ls := linComp (fun t => cell t i) N_s
    let M0 := N_s + 2 * Ls
    have hL_M0 : linComp (fun t => cell t i) M0 = Ls := hstab M0 (by omega)
    have hLs_le : Ls ≤ 1 := hbnd1 N_s
    let cs := (bmRun (fun t => cell t i) M0).c
    have hno_disc : forall k : Nat, (bmRun (fun t => cell t i) (M0 + k)).L = Ls ∧ (bmRun (fun t => cell t i) (M0 + k)).c = cs := by
      intro k; induction k with
      | zero => exact ⟨hL_M0, rfl⟩
      | succ r ih =>
        rw [show M0 + (r + 1) = (M0 + r) + 1 by omega]
        have hL_next : linComp (fun t => cell t i) ((M0 + r) + 1) = Ls := hstab ((M0 + r) + 1) (by omega)
        dsimp only [linComp] at hL_next; dsimp only [bmRun]
        by_cases hd : lfsrDiscrepancy (fun t => cell t i) (bmRun (fun t => cell t i) (M0 + r)).L (bmRun (fun t => cell t i) (M0 + r)).c (M0 + r) = true
        · exfalso
          obtain ⟨⟨hLN, hgen⟩, _, _⟩ := bmRun_valid (fun t => cell t i) (M0 + r)
          obtain ⟨⟨_, hgen1⟩, _, _⟩ := bmRun_valid (fun t => cell t i) ((M0 + r) + 1)
          have hj := massey_discrepancy_jump_lower_bound (fun t => cell t i) hLN hgen hd hgen1
          rw [ih.1, hL_next] at hj; omega
        · have hdf : lfsrDiscrepancy (fun t => cell t i) (bmRun (fun t => cell t i) (M0 + r)).L (bmRun (fun t => cell t i) (M0 + r)).c (M0 + r) = false := by
            cases hfn : lfsrDiscrepancy (fun t => cell t i) (bmRun (fun t => cell t i) (M0 + r)).L (bmRun (fun t => cell t i) (M0 + r)).c (M0 + r) <;> simp [hfn] at hd ⊢
          dsimp only [bmStep]; simp only [hdf, Bool.false_eq_true, ↓reduceIte]; exact ih
    have hgen_col : GeneratesFrom (fun t => cell t i) M0 Ls cs := by
      intro n hn
      let k := n + 1 - M0
      have hk_eq : M0 + k = n + 1 := by omega
      obtain ⟨hLk, hck⟩ := hno_disc k
      obtain ⟨⟨_, hgenk⟩, _, _⟩ := bmRun_valid (fun t => cell t i) (M0 + k)
      rw [hLk, hck, hk_eq] at hgenk; exact hgenk n (by omega) (by omega)
    rcases (by omega : Ls = 0 ∨ Ls = 1) with h0 | h1
    · rw [h0] at hgen_col
      refine no_column_eventually_constant i ⟨M0, false, fun t ht => ?_⟩
      have hd := hgen_col t (by omega); rw [lfsrDiscrepancy_eq_split] at hd; dsimp only [xorRange] at hd
      rwa [Bool.xor_false] at hd
    · rw [h1] at hgen_col
      cases hc1 : cs 1
      · refine no_column_eventually_constant i ⟨M0 + 1, false, fun t ht => ?_⟩
        have hd := hgen_col t (by omega); rw [lfsrDiscrepancy_eq_split] at hd
        dsimp only [xorRange] at hd; rw [hc1] at hd; simpa using hd
      · have hconst : forall k : Nat, cell (M0 + k) i = cell M0 i := by
          intro k; induction k with
          | zero => rfl
          | succ m ihm =>
            have hd := hgen_col (M0 + m + 1) (by omega); rw [lfsrDiscrepancy_eq_split] at hd
            dsimp only [xorRange] at hd; rw [hc1, Bool.false_xor, Bool.true_and, show M0 + m + 1 - 1 = M0 + m by omega, ihm] at hd
            revert hd; cases cell (M0 + (m + 1)) i <;> cases cell M0 i <;> decide
        refine no_column_eventually_constant i ⟨M0, cell M0 i, fun t ht => ?_⟩
        have hs := hconst (t - M0); rwa [show M0 + (t - M0) = t by omega] at hs

/-! ### 5. Gustavson's Exact Step Law & Bitwise-Complement Stability (`<= 1`) -/

private theorem linComp_not_le_succ (f : Nat -> Bool) (N : Nat) :
    linComp (fun t => !f t) N ≤ linComp f N + 1 := by
  let L := linComp f N
  let c := (bmRun f N).c
  have hgen := (berlekamp_massey_exact_minimality f N).2.1
  let cDiff := fun i => tapCoeff L c i ^^ tapCoeff L c (i - 1)
  have hpref : GeneratesPrefix (fun t => !f t) (L + 1) cDiff N := by
    intro n hn1 hn2
    have hnot_disc : forall m : Nat, lfsrDiscrepancy (fun t => !f t) L c m =
        (lfsrDiscrepancy f L c m ^^ xorRange (L + 1) (tapCoeff L c)) := by
      intro m; dsimp only [lfsrDiscrepancy]; rw [← xorRange_xor]
      apply xorRange_congr; intro i _; exact band_not_right _ _
    have hdiff_disc : lfsrDiscrepancy (fun t => !f t) (L + 1) cDiff n =
        (lfsrDiscrepancy (fun t => !f t) L c n ^^ lfsrDiscrepancy (fun t => !f t) L c (n - 1)) := by
      have hsh := tap_shifted_disc (fun t => !f t) (L := L) (L_new := L + 1) (prevL := L) (sh := 1) (n := n) (c := c) (b := c)
        (Nat.le_refl 1) (by omega) (by omega)
      dsimp only at hsh
      have heq_c : lfsrDiscrepancy (fun t => !f t) (L + 1) cDiff n =
          lfsrDiscrepancy (fun t => !f t) (L + 1) (fun i => tapCoeff L c i ^^ (if 1 ≤ i then tapCoeff L c (i - 1) else false)) n := by
        dsimp only [lfsrDiscrepancy]; apply xorRange_congr; intro i hi
        by_cases hi0 : i = 0
        · rw [hi0]; rfl
        · have hc1 : tapCoeff (L + 1) cDiff i = (tapCoeff L c i ^^ tapCoeff L c (i - 1)) := by
            dsimp only [tapCoeff]; rw [ite_eq_right hi0, ite_eq_left (by omega : i ≤ L + 1)]; rfl
          have hc2 : tapCoeff (L + 1) (fun j => tapCoeff L c j ^^ (if 1 ≤ j then tapCoeff L c (j - 1) else false)) i =
              (tapCoeff L c i ^^ tapCoeff L c (i - 1)) := by
            dsimp only [tapCoeff]; rw [ite_eq_right hi0, ite_eq_left (by omega : i ≤ L + 1), ite_eq_left (by omega : 1 ≤ i)]
          rw [hc1, hc2]
      rw [heq_c, hsh]
    rw [hdiff_disc, hnot_disc n, hnot_disc (n - 1), hgen n (by omega) hn2, hgen (n - 1) (by omega) (by omega)]
    rw [bxor_four, Bool.xor_self, Bool.xor_self]; rfl
  exact (berlekamp_massey_exact_minimality (fun t => !f t) N).2.2.1 (L + 1) cDiff hpref

/-- Gustavson's exact Berlekamp-Massey step recurrence, exact jump-sum conservation
`linComp f (N + 1) + linComp f N = N + 1` at every strict jump, and universal `±1`
bitwise-complement stability `|linComp (!f) N - linComp f N| <= 1`. -/
theorem gustavson_jump_sum_and_complement_stability (f : Nat -> Bool) (N : Nat) :
    (linComp f (N + 1) =
      if lfsrDiscrepancy f (linComp f N) (bmRun f N).c N then
        max (linComp f N) (N + 1 - linComp f N)
      else linComp f N) ∧
    (linComp f (N + 1) ≠ linComp f N -> linComp f (N + 1) + linComp f N = N + 1) ∧
    (((linComp (fun t => !f t) N : Int) - (linComp f N : Int)).natAbs ≤ 1) := by
  have hstep : linComp f (N + 1) =
      if lfsrDiscrepancy f (linComp f N) (bmRun f N).c N then
        max (linComp f N) (N + 1 - linComp f N)
      else linComp f N := by
    rw [show linComp f (N + 1) = (bmStep f N (bmRun f N)).L from rfl,
        show linComp f N = (bmRun f N).L from rfl, Nat.max_def]
    dsimp only [bmStep]
    by_cases hd : lfsrDiscrepancy f (bmRun f N).L (bmRun f N).c N = true
    · rw [ite_eq_left hd, ite_eq_left hd]
      by_cases hL0 : (bmRun f N).L = 0
      · rw [ite_eq_left hL0, hL0]; simp
      · rw [ite_eq_right hL0]
        by_cases hj : 2 * (bmRun f N).L ≤ N
        · rw [ite_eq_left hj, ite_eq_left (by omega : (bmRun f N).L ≤ N + 1 - (bmRun f N).L)]
        · rw [ite_eq_right hj]; dsimp only; by_cases hle2 : (bmRun f N).L ≤ N + 1 - (bmRun f N).L <;> simp [hle2] <;> omega
    · have hdf : lfsrDiscrepancy f (bmRun f N).L (bmRun f N).c N = false := by
        cases hfn : lfsrDiscrepancy f (bmRun f N).L (bmRun f N).c N <;> simp [hfn] at hd ⊢
      simp [hdf]
  refine ⟨hstep, fun hne => ?_, ?_⟩
  · rw [hstep] at hne ⊢; simp only [Nat.max_def] at hne ⊢
    by_cases hd : lfsrDiscrepancy f (linComp f N) (bmRun f N).c N = true
    · rw [ite_eq_left hd] at hne ⊢
      by_cases hle : linComp f N ≤ N + 1 - linComp f N
      · rw [ite_eq_left hle]; omega
      · rw [ite_eq_right hle] at hne; exact absurd rfl hne
    · rw [ite_eq_right hd] at hne; exact absurd rfl hne
  · have h1 := linComp_not_le_succ f N
    have h2 := linComp_not_le_succ (fun t => !f t) N
    have hid : (fun t => !(!f t)) = f := by funext t; cases f t <;> rfl
    rw [hid] at h2; omega

end Rule30Submission.BM

/-!
# Simultaneous linear complexity on a white phase

Of any two distinct columns, one has complexity strictly above half the
prefix length infinitely often after each finite chain of XOR differences
with arbitrary positive lags. The choice of column is uniform in the chain.

For any eventually periodic column in the singleton Rule 30 orbit, a single
white phase forces both adjacent columns to attain linear complexity at least
floor(N/2) at the same arbitrarily large prefix lengths N. The phase
works after every finite deletion of samples. The result applies separately
to every positive multiple of a proposed period.

The proof uses Rule30Jen.periodic_column_unique and Rule30Jen.cell_left,
then the jump law and complement estimate from Rule30Submission.BM.
-/

namespace Rule30Submission.WPC
open Rule30Jen Rule30Submission.BM

/-- Sample a stream at times T + r + p*k, with phase r relative to T. -/
def phase (f : Nat → Bool) (T p r : Nat) := fun k => f (T+r+p*k)

/-- A finite collection of eventually periodic phases has a common onset and period. -/
private theorem merge (f : Nat → Bool) (T p n : Nat) (h : ∀ r < n, EventuallyPeriodic (phase f T p r)) :
    ∃ q, 0 < q ∧ ∃ K, ∀ r < n, ∀ k ≥ K, phase f T p r (k+q) = phase f T p r k := by
  induction n with
  | zero => exact ⟨1,by decide,0,fun r hr => by omega⟩
  | succ n ih =>
    obtain ⟨q,hq,K,u⟩ := ih (fun r hr => h r (by omega))
    obtain ⟨V,d,hd,v⟩ := h n (by omega)
    refine ⟨q*d,Nat.mul_pos hq hd,K+V,fun r hr k hk => ?_⟩
    by_cases a : r=n
    · subst r
      have g (i : Nat) : phase f T p n (k+d*i) = phase f T p n k := by
        induction i with
        | zero => simp
        | succ i e => rw [Nat.mul_succ,← Nat.add_assoc,v _ (by omega),e]
      rw [Nat.mul_comm q d]; exact g q
    · have g (i : Nat) : phase f T p r (k+q*i) = phase f T p r k := by
        induction i with
        | zero => simp
        | succ i e => rw [Nat.mul_succ,← Nat.add_assoc,u r (by omega) _ (by omega),e]
      exact g d

/-- A nonperiodic tail has an aperiodic phase for every positive sampling stride. -/
private theorem split_phase (f : Nat → Bool) (T p : Nat) (hp : 0 < p) (h : ¬ EventuallyPeriodic f) :
    ∃ r < p, ¬ EventuallyPeriodic (phase f T p r) := by
  apply Classical.byContradiction
  intro hn
  have g (r : Nat) (hr : r < p) : EventuallyPeriodic (phase f T p r) :=
    Classical.byContradiction (fun u => hn ⟨r,hr,u⟩)
  obtain ⟨q,hq,K,e⟩ := merge f T p p g
  apply h
  refine ⟨T+p*K,p*q,Nat.mul_pos hp hq,fun t ht => ?_⟩
  let r := (t-T)%p
  let k := (t-T)/p
  have eq : T+r+p*k = t := by
    unfold r k
    rw [Nat.add_assoc,Nat.mod_add_div]; omega
  have hk : K ≤ k := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; omega)
  have z := e r (Nat.mod_lt _ hp) k hk
  unfold phase at z
  rwa [Nat.mul_add,← Nat.add_assoc,eq] at z


/-- Gustavson's jump identity forces complexity strictly above N/2 at
arbitrarily large lengths on every aperiodic stream. -/
private theorem high (f : Nat → Bool) (h : ¬ EventuallyPeriodic f) (M : Nat) :
    ∃ n ≥ M, n < 2 * linComp f n := by
  apply Classical.byContradiction
  intro hn
  have stable (n : Nat) (a : M ≤ n) : linComp f n = linComp f M := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
    clear a
    induction k with
    | zero => rfl
    | succ k ih =>
      let i := M+k
      have mono := (berlekamp_massey_exact_minimality f i).2.2.2
      by_cases e : linComp f (i+1) = linComp f i
      · exact e.trans ih
      have j := (gustavson_jump_sum_and_complement_stability f i).2.1 e
      exact False.elim (hn ⟨i+1,by omega,by omega⟩)
  apply h
  apply (unbounded_linear_complexity_iff_problem1.1 f).mp
  refine ⟨linComp f M,fun n => ?_⟩
  rcases Nat.le_total M n with a|a
  · exact Nat.le_of_eq (stable n a)
  · have mono (k : Nat) : linComp f n ≤ linComp f (n+k) := by
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih => exact Nat.le_trans ih (berlekamp_massey_exact_minimality f (n+k)).2.2.2
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le a
    rw [hk]
    exact mono k

/-- Apply successive binary differences. An entry d represents lag d+1, so
zero entries give ordinary Newton differences. Each step XORs two translates,
giving the parity of the subset sums of the lags, with multiplicity. -/
def differences : List Nat → (Nat → Bool) → Nat → Bool
  | [], f => f
  | d :: ds, f => fun t => differences ds f t ^^ differences ds f (t + (d+1))

/-- If a lag difference repeats with period q, the q-difference repeats with
the lag as period. Summing over twice the lag cancels it in characteristic two.
Uses Rule30Jen.periodic_mul. -/
private theorem undo (f : Nat → Bool) (d : Nat)
    (h : EventuallyPeriodic (fun t => f t ^^ f (t+(d+1)))) : EventuallyPeriodic f := by
  obtain ⟨T,q,hq,u⟩ := h
  let g := fun t => f t ^^ f (t+q)
  have v (t : Nat) (ht : T ≤ t) : g (t+(d+1)) = g t := by
    have e := u t ht
    dsimp at e
    unfold g
    rw [show t+(d+1)+q = t+q+(d+1) by omega]
    revert e
    generalize f t = a, f (t+q) = b, f (t+(d+1)) = c, f (t+q+(d+1)) = z
    revert a b c z; decide
  let L := q*(d+1)
  have pair (i t : Nat) (ht : T ≤ t) :
      (f (t+i*q) ^^ f (t+L+i*q)) = (f t ^^ f (t+L)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e := periodic_mul (f := g) v q (t+i*q) (by omega)
      change g (t+i*q+L) = g (t+i*q) at e
      rw [show t+i*q+L = t+L+i*q by omega] at e
      unfold g at e
      rw [Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc,← ih]
      revert e
      generalize f (t+i*q) = a, f (t+i*q+q) = b, f (t+L+i*q) = c, f (t+L+i*q+q) = z
      revert a b c z; decide
  have pos : 0 < L := Nat.mul_pos hq (by omega)
  refine ⟨T,L+L,by omega,fun t ht => ?_⟩
  have e := pair (d+1) t ht
  rw [Nat.mul_comm (d+1) q] at e
  change (f (t+L) ^^ f (t+L+L)) = (f t ^^ f (t+L)) at e
  rw [← Nat.add_assoc]
  revert e
  generalize f t = a, f (t+L) = b, f (t+L+L) = c
  decide +revert

/-- No finite chain of positive-lag XOR differences can turn an aperiodic
stream into an eventually periodic stream, by repeated application of undo. -/
private theorem preserve (f : Nat → Bool) (h : ¬ EventuallyPeriodic f) (ds : List Nat) :
    ¬ EventuallyPeriodic (differences ds f) := by
  induction ds with
  | nil => exact h
  | cons d ds ih => exact fun e => ih (undo _ d e)

/-- For any two distinct columns of the singleton Rule 30 orbit, one fixed
column works for every finite list of positive lags. Its iterated differences
have linear complexity above half the length infinitely often. This combines
Rule30Jen.periodic_column_unique with the jump identity in
Rule30Submission.BM.gustavson_jump_sum_and_complement_stability. -/
theorem two_columns (x y : Int) (hne : x ≠ y) :
    ∃ z, (z = x ∨ z = y) ∧ ∀ ds : List Nat, ∀ M : Nat, ∃ n ≥ M,
      n < 2 * linComp (differences ds (fun t => cell t z)) n := by
  by_cases a : EventuallyPeriodic (fun t => cell t x)
  · have b : ¬ EventuallyPeriodic (fun t => cell t y) :=
      fun h => hne (periodic_column_unique x y a h)
    exact ⟨y,Or.inr rfl,fun ds => high _ (preserve _ b ds)⟩
  exact ⟨x,Or.inl rfl,fun ds => high _ (preserve _ a ds)⟩

/-- One positive-lag difference removes a constant XOR offset. Further
differences therefore coincide term by term. -/
private theorem cancel (f g : Nat → Bool) (b : Bool) (h : ∀ t, f t = (b ^^ g t))
    (d : Nat) (ds : List Nat) : differences (d::ds) f = differences (d::ds) g := by
  induction ds generalizing d with
  | nil =>
    funext t
    simp only [differences,h]
    cases b <;> simp
  | cons a ds ih =>
    funext t
    exact congrArg (fun u : Nat → Bool => u t ^^ u (t+(d+1))) (ih a)

/-- If column x repeats with positive period p from T, there is a fixed
white phase r where the two neighbors, sampled every p steps, agree up to
a constant XOR. After any shift s of this phase, arbitrarily long common
prefix lengths n satisfy n < 2L on the west and n ≤ 2L+1 on the east.
Every nonempty chain of differences gives identical streams with complexity
strictly above half the length infinitely often, on this same phase.
Uses Rule30Jen.periodic_column_unique, Rule30Jen.cell_left and
Rule30Submission.BM.gustavson_jump_sum_and_complement_stability. -/
theorem simultaneous (x : Int) (T p : Nat) (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) x = cell t x) :
    ∃ r < p, (∀ k, cell (T+r+p*k) x = false) ∧
      (∀ k, cell (T+r+p*k) (x-1) = (cell (T+r+1) x ^^ cell (T+r+p*k) (x+1))) ∧
      ∀ s : Nat,
        (∀ d ds, let W := differences (d::ds) (fun k => cell (T+r+p*(s+k)) (x-1))
                 let E := differences (d::ds) (fun k => cell (T+r+p*(s+k)) (x+1))
                 W = E ∧ ∀ M : Nat, ∃ n ≥ M, n < 2 * linComp W n) ∧
        ∀ M : Nat, ∃ n ≥ M,
        n < 2 * linComp (fun k => cell (T+r+p*(s+k)) (x-1)) n ∧
        n ≤ 2 * linComp (fun k => cell (T+r+p*(s+k)) (x+1)) n + 1 := by
  have w : ¬ EventuallyPeriodic (fun t => cell t (x-1)) := by
    intro h
    have := periodic_column_unique x (x-1) ⟨T,p,hp,per⟩ h
    omega
  obtain ⟨r,hr,h⟩ := split_phase _ T p hp w
  have fixed (k : Nat) : cell (T+r+p*k) x = cell (T+r) x ∧
      cell (T+r+p*k+1) x = cell (T+r+1) x := by
    rw [Nat.mul_comm p k, show T+r+k*p+1=T+r+1+k*p by omega]
    exact ⟨periodic_mul (f := fun t => cell t x) per k _ (by omega),
      periodic_mul (f := fun t => cell t x) per k _ (by omega)⟩
  have white : cell (T+r) x = false := by
    cases e : cell (T+r) x with
    | false => rfl
    | true =>
      exfalso
      apply h
      refine ⟨0,1,by decide,fun t _ => ?_⟩
      simp only [phase,cell_left (T+r+p*(t+1)) x,cell_left (T+r+p*t) x,
        (fixed _).1,(fixed _).2,e,Bool.true_or]
  have link (k : Nat) : cell (T+r+p*k) (x-1) =
      (cell (T+r+1) x ^^ cell (T+r+p*k) (x+1)) := by
    rw [cell_left _ x,(fixed k).1,(fixed k).2,white,Bool.false_or]
  refine ⟨r,hr,fun k => (fixed k).1.trans white,link,?_⟩
  intro s
  let W := fun k => cell (T+r+p*(s+k)) (x-1)
  let E := fun k => cell (T+r+p*(s+k)) (x+1)
  have hw : ¬ EventuallyPeriodic W := by
    rintro ⟨a,q,hq,u⟩
    apply h
    refine ⟨s+a,q,hq,fun t ht => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
    rw [Nat.add_assoc]
    exact u k (by omega)
  constructor
  · intro d ds
    exact ⟨cancel W E _ (fun k => link (s+k)) d ds, high _ (preserve W hw (d::ds))⟩
  intro M
  obtain ⟨n,hn,hw'⟩ := high W hw M
  refine ⟨n,hn,hw',?_⟩
  change n ≤ 2 * linComp E n + 1
  cases e : cell (T+r+1) x with
  | false =>
    have eq : W = E := by funext k; simp [W,E,link,e]
    rw [eq] at hw'
    omega
  | true =>
    have eq : W = (fun k => !E k) := by funext k; simp [W,E,link,e]
    rw [eq] at hw'
    have v := (gustavson_jump_sum_and_complement_stability E n).2.2
    omega

end Rule30Submission.WPC


/-! ## The exit target

The white phase of a periodic center reduces Problem 1 to the exit signal on a frozen
phase (`strip`, `reduction`), which is equivalent to the column-one signal on that phase
(`exit_bound_iff_frozen_east`). These results reuse the private stream lemmas above. -/
namespace Rule30Submission.WPC
open Rule30Jen Rule30Submission.BM Rule30Prize

/-- Last tick with white eastern neighbor in a white run, if there is one.
Only evaluated at white center ticks in the results below. -/
def exitBit (t : Nat) : Bool := !cell t 1 && (cell (t+1) 0 || cell t 2)

theorem exit_identity (t : Nat) (h : cell t 0 = false) :
    cell t (-2) = ((cell (t+1) 0 ^^ cell (t+2) 0) ^^ exitBit t) := by
  have a : cell t (-2) = (cell (t+1) (-1) ^^ (cell t (-1) || cell t 0)) :=
    by simpa using cell_left t (-1)
  have b : cell (t+1) (-1) = (cell (t+2) 0 ^^ (cell (t+1) 0 || cell (t+1) 1)) :=
    cell_left (t+1) 0
  have c : cell t (-1) = (cell (t+1) 0 ^^ (cell t 0 || cell t 1)) := cell_left t 0
  have d : cell (t+1) 1 = (cell t 0 ^^ (cell t 1 || cell t 2)) := rfl
  unfold exitBit
  rw [a,b,c,d,h]
  cases cell (t+1) 0 <;> cases cell (t+2) 0 <;> cases cell t 1 <;> cases cell t 2 <;> rfl

abbrev sampleAt (A p : Nat) (f : Nat → Bool) := fun k => f (A+p*k)
abbrev west (A p : Nat) := sampleAt A p (fun t => cell t (-1))

private theorem boundary (p a n : Nat) (h : ¬ EventuallyPeriodic (west a p))
    (e : EventuallyPeriodic (west (a+n) p)) :
    ∃ b ≥ a, ¬ EventuallyPeriodic (west b p) ∧ EventuallyPeriodic (west (b+1) p) := by
  induction n generalizing a with
  | zero => exact (h e).elim
  | succ n ih =>
    by_cases v : EventuallyPeriodic (west (a+1) p)
    · exact ⟨a,by omega,h,v⟩
    rw [show a+n.succ = a+1+n by omega] at e
    obtain ⟨b,hb,u,w⟩ := ih (a+1) v e
    exact ⟨b,by omega,u,w⟩

private theorem fixedAt {T p : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    {A : Nat} (ha : T ≤ A) (k i : Nat) :
    cell (A+p*k+i) 0 = cell (A+i) 0 := by
  rw [Nat.mul_comm p k, show A+k*p+i=A+i+k*p by omega]
  exact periodic_mul (f := center) per k _ (by omega)

private theorem blackWest {T p : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    {A : Nat} (ha : T ≤ A) (h : cell A 0 = true) : EventuallyPeriodic (west A p) := by
  have u (k : Nat) : west A p k = (cell (A+1) 0 ^^ true) := by
    change cell (A+p*k) (0-1) = _
    have z : cell (A+p*k) 0 = true := (fixedAt per ha k 0).trans h
    rw [cell_left _ 0,fixedAt per ha k 1,z,Bool.true_or]
  exact ⟨0,1,by decide,fun t _ => (u _).trans (u _).symm⟩

private theorem selectBoundary {T p : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) :
    ∃ b ≥ T, ¬ EventuallyPeriodic (west b p) ∧ EventuallyPeriodic (west (b+1) p) := by
  obtain ⟨B,hB,black⟩ : ∃ B ≥ T, cell B 0 = true := by
    apply Classical.byContradiction
    intro hn
    apply no_column_eventually_constant 0
    refine ⟨T,false,fun t ht => ?_⟩
    cases u : cell t 0 with
    | false => rfl
    | true => exact (hn ⟨t,ht,u⟩).elim
  obtain ⟨r,hr,_,_,all⟩ := simultaneous 0 B p hp (fun t ht => per t (by omega))
  have h : ¬ EventuallyPeriodic (west (B+r) p) := by
    intro he
    obtain ⟨D,u⟩ := (unbounded_linear_complexity_iff_problem1.1 _).mpr he
    obtain ⟨n,hn,g,_⟩ := (all 0).2 (2*D)
    simp only [Nat.zero_add] at g
    change n < 2 * linComp (west (B+r) p) n at g
    have := u n
    omega
  have e := blackWest per (A := B+p) (by omega) ((per B hB).trans black)
  rw [show B+p=B+r+(p-r) by omega] at e
  obtain ⟨b,hb,v,w⟩ := boundary p (B+r) (p-r) h e
  exact ⟨b,by omega,v,w⟩

/-- Keep the original stride until the next western sample is periodic.
Refine by its period and select a surviving aperiodic residue. -/
theorem refineBoundary {T p : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) :
    ∃ A ≥ T, ∃ q > 0, cell A 0 = false ∧ ¬ EventuallyPeriodic (west A (p*q)) ∧
      ∀ k, west (A+1) (p*q) k = west (A+1) (p*q) 0 := by
  obtain ⟨b,hb,h,K,q,hq,u⟩ := selectBoundary hp per
  obtain ⟨r,_,v⟩ := split_phase _ K q hq h
  let A := b+p*(K+r)
  have ha : T ≤ A := by unfold A; omega
  have white : cell b 0 = false := by
    cases z : cell b 0 with
    | false => rfl
    | true => exact (h (blackWest per hb z)).elim
  have e : phase (west b p) K q r = west A (p*q) := by
    funext k
    simp only [phase,west,sampleAt,A,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [e] at v
  refine ⟨A,ha,q,hq,(fixedAt per hb (K+r) 0).trans white,v,?_⟩
  intro k
  have z := periodic_mul (f := west (b+1) p) u k (K+r) (by omega)
  rw [Nat.mul_comm k q] at z
  simp only [west,sampleAt,A,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_assoc] at z ⊢
  simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at z ⊢
  exact z

def dropSamples (s : Nat) (f : Nat → Bool) := fun k => f (s+k)

/-- A phase with a frozen successor. -/
def Frozen (A P : Nat) : Prop :=
  (∀ k, cell (A+P*k) 0 = false) ∧
  (∀ k, cell (A+P*k+1) (-1) = cell (A+1) (-1))

theorem strip {T p : Nat} (hp : 0 < p)
    (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0) :
    ∃ A ≥ T, ∃ q > 0, let P := p*q
                      Frozen A P ∧
                      ∀ s d ds,
                        let D := fun f => differences (d::ds) (dropSamples s (sampleAt A P f))
                        let W := D (fun t => cell t (-1))
                        W = D (fun t => cell t 1) ∧ W = D (fun t => cell t (-2)) ∧
                        W = D exitBit ∧ ∀ M, ∃ n ≥ M, n < 2 * linComp W n := by
  obtain ⟨A,ha,q,hq,hw,h,u⟩ := refineBoundary hp per
  let P := p*q
  have fix (k i : Nat) : cell (A+P*k+i) 0 = cell (A+i) 0 := by
    unfold P
    rw [Nat.mul_assoc]
    exact fixedAt per ha _ _
  have white (k : Nat) : cell (A+P*k) 0 = false := (fix k 0).trans hw
  have frozen (k : Nat) : cell (A+P*k+1) (-1) = cell (A+1) (-1) := by
    rw [show A+P*k+1=A+1+P*k by omega]
    simpa only [west,sampleAt,Nat.mul_zero,Nat.add_zero] using u k
  have east (k : Nat) : west A P k = (cell (A+1) 0 ^^ cell (A+P*k) 1) := by
    change cell (A+P*k) (0-1) = _
    rw [cell_left _ 0,fix k 1,white,Bool.false_or]
    rfl
  have outer (k : Nat) : cell (A+P*k) (-2) = (cell (A+1) (-1) ^^ west A P k) := by
    have e := cell_left (A+P*k) (-1)
    rw [show (-1:Int)+1=0 by decide,white,Bool.or_false,frozen] at e
    simpa only [show (-1:Int)-1= -2 by decide] using e
  have event (k : Nat) : cell (A+P*k) (-2) =
      ((cell (A+1) 0 ^^ cell (A+2) 0) ^^ exitBit (A+P*k)) := by
    rw [exit_identity _ (white k),fix k 1,fix k 2]
  refine ⟨A,ha,q,hq,⟨white,frozen⟩,?_⟩
  intro s d ds
  have v : ¬ EventuallyPeriodic (dropSamples s (west A P)) := by
    rintro ⟨a,l,hl,z⟩
    apply h
    refine ⟨s+a,l,hl,fun t ht => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
    rw [Nat.add_assoc]
    exact z k (by omega)
  let D := fun f => differences (d::ds) (dropSamples s (sampleAt A P f))
  have o : D (fun t => cell t (-2)) = D (fun t => cell t (-1)) :=
    cancel _ _ _ (fun k => outer (s+k)) d ds
  exact ⟨cancel _ _ _ (fun k => east (s+k)) d ds,o.symm,
    o.symm.trans (cancel _ _ _ (fun k => event (s+k)) d ds),
    high _ (preserve _ v (d::ds))⟩

/-- The proposed eventual half bound, even allowing a discarded prefix. -/
def Low (f : Nat → Bool) : Prop :=
  ∃ (s d : Nat) (ds : List Nat) (M : Nat), ∀ n ≥ M,
    2 * linComp (differences (d::ds) (dropSamples s f)) n ≤ n

theorem low_iff (f : Nat → Bool) : Low f ↔ EventuallyPeriodic f := by
  constructor
  · rintro ⟨s,d,ds,M,h⟩
    apply Classical.byContradiction
    intro hn
    have v : ¬ EventuallyPeriodic (dropSamples s f) := by
      rintro ⟨a,l,hl,z⟩
      apply hn
      refine ⟨s+a,l,hl,fun t ht => ?_⟩
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
      rw [Nat.add_assoc]
      exact z k (by omega)
    obtain ⟨n,hu,hv⟩ := high _ (preserve _ v (d::ds)) M
    exact (Nat.not_lt_of_ge (h n hu)) hv
  · rintro ⟨a,l,hl,z⟩
    let g := differences [0] (dropSamples 0 f)
    have e : EventuallyPeriodic g := by
      refine ⟨a,l,hl,fun t ht => ?_⟩
      simp only [g,differences,dropSamples,Nat.zero_add]
      rw [z t ht,show t+l+1=t+1+l by omega,z (t+1) (by omega)]
    obtain ⟨B,h⟩ := (unbounded_linear_complexity_iff_problem1.1 g).mpr e
    refine ⟨0,0,[],2*B,fun n hn => ?_⟩
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (h n)) hn

/-- On a frozen white phase the event is exactly the complement of the east
bit unless the east neighbor is permanently white on this phase. -/
theorem exit_or_constant {A P : Nat} (per : ∀ t ≥ A, cell (t+P) 0 = cell t 0)
    (fr : Frozen A P) :
    (∀ k, cell (A+P*k) 1 = false) ∨
    (∀ k, exitBit (A+P*k) = !cell (A+P*k) 1) := by
  by_cases b : cell (A+1) 0 = true
  · right
    intro k
    simp [exitBit,fixedAt per (Nat.le_refl A) k 1,b]
  have w : cell (A+1) 0 = false := by cases h : cell (A+1) 0 <;> simp_all
  have u (k : Nat) : (cell (A+P*k) 1 || cell (A+P*k) 2) =
      (cell (A+2) 0 ^^ cell (A+1) (-1)) := by
    have z := fr.2 k
    have c := cell_left (A+P*k+1) 0
    change cell (A+P*k+1) (-1) =
      (cell (A+P*k+2) 0 ^^ (cell (A+P*k+1) 0 || cell (A+P*k+1) 1)) at c
    have e : cell (A+P*k+1) 1 =
        (cell (A+P*k) 0 ^^ (cell (A+P*k) 1 || cell (A+P*k) 2)) := rfl
    rw [z,fixedAt per (Nat.le_refl A) k 2,fixedAt per (Nat.le_refl A) k 1,w,e,fr.1 k] at c
    rw [c]
    simp
  cases h : (cell (A+2) 0 ^^ cell (A+1) (-1)) with
  | false =>
    left
    intro k
    have z := (u k).trans h
    simp at z
    exact z.1
  | true =>
    right
    intro k
    have z := (u k).trans h
    unfold exitBit
    cases e : cell (A+P*k) 1 <;> simp_all

/-- The remaining local assertion. Only phases whose next western bit
is fixed need to be controlled. -/
def ExitBound : Prop :=
  ∀ A P : Nat, 0 < P → (∀ t ≥ A, cell (t+P) 0 = cell t 0) →
    Frozen A P → Low (sampleAt A P exitBit)

theorem reduction : Problem1 ↔ ExitBound := by
  constructor
  · intro hn A P hp per _
    exact (hn ⟨A,P,hp,per⟩).elim
  intro bound
  rintro ⟨T,p,hp,per⟩
  obtain ⟨A,ha,q,hq,fr,h⟩ := strip hp per
  have v : ∀ t ≥ A, cell (t+p*q) 0 = cell t 0 := by
    intro t ht
    rw [Nat.mul_comm p q]
    exact periodic_mul (f := center) per q t (by omega)
  obtain ⟨s,d,ds,M,u⟩ := bound A (p*q) (Nat.mul_pos hp hq) v fr
  obtain ⟨_,_,e,w⟩ := h s d ds
  obtain ⟨n,hn,z⟩ := w M
  rw [e] at z
  exact (Nat.not_lt_of_ge (u n hn)) z

end Rule30Submission.WPC

namespace Rule30Submission.WPC
open Rule30Jen

/-- On a white phase followed by white, a frozen western successor fixes the
OR of the first two eastern bits. If the event is aperiodic, that OR is one. -/
theorem frozen_east_or {A P : Nat}
    (per : ∀ t ≥ A, cell (t + P) 0 = cell t 0) (fr : Frozen A P)
    (white : cell (A + 1) 0 = false)
    (nonper : ¬ EventuallyPeriodic (sampleAt A P exitBit)) :
    ∀ k, (cell (A + P*k) 1 || cell (A + P*k) 2) = true := by
  let v := cell (A+2) 0 ^^ cell (A+1) (-1)
  have constant (k : Nat) : (cell (A+P*k) 1 || cell (A+P*k) 2) = v := by
    have z := fr.2 k
    have c := cell_left (A+P*k+1) 0
    change cell (A+P*k+1) (-1) =
      (cell (A+P*k+2) 0 ^^ (cell (A+P*k+1) 0 || cell (A+P*k+1) 1)) at c
    have e : cell (A+P*k+1) 1 =
        (cell (A+P*k) 0 ^^ (cell (A+P*k) 1 || cell (A+P*k) 2)) := rfl
    rw [z, fixedAt per (Nat.le_refl A) k 2, fixedAt per (Nat.le_refl A) k 1,
      white, e, fr.1 k] at c
    change _ = (cell (A+2) 0 ^^ cell (A+1) (-1))
    rw [c]
    simp
  cases hv : v with
  | true => intro k; exact (constant k).trans hv
  | false =>
    exfalso
    apply nonper
    have zero (k : Nat) : sampleAt A P exitBit k = false := by
      have o := (constant k).trans hv
      have z := fixedAt per (Nat.le_refl A) k 1
      unfold sampleAt exitBit
      rw [z, white]
      have bits : cell (A + P*k) 1 = false ∧ cell (A + P*k) 2 = false := by
        simpa using o
      simp [bits.2]
    exact ⟨0, 1, by decide, fun k _ => (zero _).trans (zero k).symm⟩

/-- On the surviving white-to-white phase, the first eastern bit has already
switched on at the next tick. The second then equals zero only when the
exit event is zero at the current tick. -/
theorem frozen_east_successor {A P : Nat}
    (per : ∀ t ≥ A, cell (t + P) 0 = cell t 0) (fr : Frozen A P)
    (white : cell (A + 1) 0 = false)
    (nonper : ¬ EventuallyPeriodic (sampleAt A P exitBit)) (k : Nat) :
    let t := A + P*k
    cell (t+1) 1 = true ∧
      (cell (t+1) 2 = false → exitBit t = false) ∧
      (cell (t+1) 2 = true →
        cell t 2 = !cell t 1 ∧ (cell t 1 = true → cell t 3 = false)) := by
  dsimp only
  have one := frozen_east_or per fr white nonper k
  have wc := fixedAt per (Nat.le_refl A) k 1
  have a : cell (A+P*k+1) 1 =
      (cell (A+P*k) 0 ^^ (cell (A+P*k) 1 || cell (A+P*k) 2)) := rfl
  have b : cell (A+P*k+1) 2 =
      (cell (A+P*k) 1 ^^ (cell (A+P*k) 2 || cell (A+P*k) 3)) := rfl
  rw [a, fr.1 k, one, b]
  unfold exitBit
  rw [wc, white]
  revert one
  cases cell (A+P*k) 1 <;> cases cell (A+P*k) 2 <;>
    cases cell (A+P*k) 3 <;> decide

/-- A periodic second eastern bit at successor ticks cannot simply absorb
an aperiodic exit signal. On a refined residue with this signal still
aperiodic it is black, and the two earlier eastern bits are complementary. -/
theorem aperiodic_exit_refines_to_complement {A P : Nat}
    (per : ∀ t ≥ A, cell (t + P) 0 = cell t 0) (fr : Frozen A P)
    (white : cell (A + 1) 0 = false)
    (nonper : ¬ EventuallyPeriodic (sampleAt A P exitBit))
    (east2 : EventuallyPeriodic (fun k => cell (A+P*k+1) 2)) :
    ∃ K q r, 0 < q ∧ r < q ∧
      ¬ EventuallyPeriodic (phase (sampleAt A P exitBit) K q r) ∧
      ∀ k, let t := A+P*(K+r+q*k)
        cell (t+1) 2 = true ∧ cell t 2 = !cell t 1 ∧
          (cell t 1 = true → cell t 3 = false) := by
  obtain ⟨K,q,hq,h⟩ := east2
  obtain ⟨r,hr,bad⟩ := split_phase _ K q hq nonper
  have fixed (k : Nat) :
      cell (A+P*(K+r+q*k)+1) 2 = cell (A+P*(K+r)+1) 2 := by
    rw [Nat.mul_comm q k]
    exact periodic_mul (f := fun i => cell (A+P*i+1) 2) h k (K+r) (by omega)
  have black : cell (A+P*(K+r)+1) 2 = true := by
    cases b : cell (A+P*(K+r)+1) 2 with
    | true => rfl
    | false =>
      exfalso
      apply bad
      have zero (k : Nat) : phase (sampleAt A P exitBit) K q r k = false :=
        (frozen_east_successor per fr white nonper (K+r+q*k)).2.1 ((fixed k).trans b)
      exact ⟨0, 1, by decide, fun k _ => (zero _).trans (zero k).symm⟩
  refine ⟨K,q,r,hq,hr,bad,fun k => ?_⟩
  have b := (fixed k).trans black
  exact ⟨b, (frozen_east_successor per fr white nonper (K+r+q*k)).2.2 b⟩

end Rule30Submission.WPC

namespace Rule30Submission.WPC
open Rule30Jen

private theorem phase_of_periodic {f : Nat → Bool} (T q r : Nat) (hq : 0 < q)
    (periodic : EventuallyPeriodic f) : EventuallyPeriodic (phase f T q r) := by
  obtain ⟨K,p,hp,h⟩ := periodic
  refine ⟨K,p,hp,fun k hk => ?_⟩
  have le : k ≤ q*k := by simpa using Nat.mul_le_mul_right k hq
  unfold phase
  rw [Nat.mul_add, ← Nat.add_assoc]
  exact periodic_mul h q (T + r + q*k) (by omega)

/-- On a frozen white-to-white phase, eventual periodicity of the second
east column at both ticks suffices to bound the exit signal. Thus an
aperiodic exit signal must also be visible at distance two, at one of
these two times; it cannot be confined to the first eastern cell. -/
theorem exit_bound_of_east_two {A P : Nat}
    (per : ∀ t ≥ A, cell (t + P) 0 = cell t 0) (fr : Frozen A P)
    (white : cell (A + 1) 0 = false)
    (east2_now : EventuallyPeriodic (fun k => cell (A+P*k) 2))
    (east2_next : EventuallyPeriodic (fun k => cell (A+P*k+1) 2)) :
    Low (sampleAt A P exitBit) := by
  apply (low_iff _).2
  apply Classical.byContradiction
  intro bad
  obtain ⟨K,q,r,hq,_,hbad,h⟩ :=
    aperiodic_exit_refines_to_complement per fr white bad east2_next
  apply hbad
  have v := phase_of_periodic K q r hq east2_now
  have eq : phase (sampleAt A P exitBit) K q r =
      phase (fun k => cell (A+P*k) 2) K q r := by
    funext k
    unfold phase sampleAt exitBit
    have same := fixedAt per (Nat.le_refl A) (K+r+q*k) 1
    rw [same, white]
    have complement := (h k).2.1
    exact (show ∀ x y : Bool, y = !x → (!x && (false || y)) = y from by decide)
      _ _ complement
  rwa [eq]
end Rule30Submission.WPC

namespace Rule30Submission.WPC
open Rule30Jen

/-- At a white center, the exit event can be read using the second eastern
cell before and after the update, the first eastern cell after it, and
the next center. In particular, if the next center is white then it is
exactly the logical AND of the second eastern cell at the two ticks. -/
theorem exit_readout_two (t : Nat) (white : cell t 0 = false) :
    exitBit t = (if cell t 2 then cell (t+1) 2
      else !cell (t+1) 1 && cell (t+1) 0) := by
  have a : cell (t+1) 1 = (cell t 0 ^^ (cell t 1 || cell t 2)) := rfl
  have b : cell (t+1) 2 = (cell t 1 ^^ (cell t 2 || cell t 3)) := rfl
  unfold exitBit
  rw [a, b, white]
  exact (show ∀ x y z c : Bool, (!x && (c || y)) =
    (if y then (x ^^ (y || z)) else (!(false ^^ (x || y)) && c)) from by decide) _ _ _ _

private theorem ep_zip (op : Bool → Bool → Bool) {f g : Nat → Bool}
    (ef : EventuallyPeriodic f) (eg : EventuallyPeriodic g) :
    EventuallyPeriodic (fun k => op (f k) (g k)) := by
  obtain ⟨A,p,hp,hf⟩ := ef
  obtain ⟨B,q,hq,hg⟩ := eg
  refine ⟨A+B,p*q,Nat.mul_pos hp hq,fun k hk => ?_⟩
  have x : f (k+p*q) = f k := by
    simpa [Nat.mul_comm] using periodic_mul hf q k (by omega)
  have y : g (k+p*q) = g k := periodic_mul hg p k (by omega)
  simp only [x,y]

/-- A sufficient one-sided condition for the exit bound, including at the
last white tick before a black center. Separate near-east observations may
have different periods and different onsets. -/
theorem exit_bound_of_east_signals {A P : Nat}
    (per : ∀ t ≥ A, cell (t + P) 0 = cell t 0)
    (white : ∀ k, cell (A+P*k) 0 = false)
    (east2_now : EventuallyPeriodic (fun k => cell (A+P*k) 2))
    (east2_next : EventuallyPeriodic (fun k => cell (A+P*k+1) 2))
    (east1_next : EventuallyPeriodic (fun k => cell (A+P*k+1) 1)) :
    Low (sampleAt A P exitBit) := by
  apply (low_iff _).2
  let c := cell (A+1) 0
  have active := ep_zip (fun x y => x && y) east2_now east2_next
  have masked := ep_zip (fun x y => !x && (!y && c)) east2_now east1_next
  have result := ep_zip (fun x y => x || y) active masked
  have eq : sampleAt A P exitBit = (fun k =>
      (cell (A+P*k) 2 && cell (A+P*k+1) 2) ||
      (!cell (A+P*k) 2 && (!cell (A+P*k+1) 1 && c))) := by
    funext k
    unfold sampleAt
    rw [exit_readout_two _ (white k), fixedAt per (Nat.le_refl A) k 1]
    cases cell (A+P*k) 2 <;> simp [c]
  rw [eq]
  exact result

end Rule30Submission.WPC

namespace Rule30Submission.WPC
open Rule30Jen

/-- All sampled temporal traces in the stated time band of one column
have eventual periods; they need not have the same period. -/
def PeriodicBand (A P : Nat) (x : Int) (w : Nat) : Prop :=
  ∀ i ≤ w, EventuallyPeriodic (fun k => cell (A + P*k + i) x)

/-- Two neighboring columns propagate eventual periodicity one cell
westward, at the cost of one time offset in the nearer column. -/
theorem periodicBand_step {A P w : Nat} {x : Int}
    (here : PeriodicBand A P x (w+1))
    (east : PeriodicBand A P (x+1) w) : PeriodicBand A P (x-1) w := by
  intro i hi
  have p := ep_zip (fun a b => a || b) (here i (by omega)) (east i hi)
  have z := ep_zip (fun a b => a ^^ b) (here (i+1) (by omega)) p
  have e : (fun k => cell (A+P*k+i) (x-1)) =
      (fun k => cell (A+P*k+(i+1)) x ^^
        (cell (A+P*k+i) x || cell (A+P*k+i) (x+1))) := by
    funext k
    simpa [Nat.add_assoc] using cell_left (A+P*k+i) x
  rwa [e]

/-- A pair of bands can be transported any distance westward. Only one
time offset is consumed per cell; the sampling stride does not change. -/
theorem periodicBands_back {A P : Nat} (d w : Nat) (x : Int)
    (left : PeriodicBand A P (x+(d:Int)) (w+d))
    (right : PeriodicBand A P (x+(d:Int)+1) (w+d)) :
    PeriodicBand A P x w ∧ PeriodicBand A P (x+1) w := by
  induction d with
  | zero => simpa using And.intro left right
  | succ d ih =>
    have hpos : x+((d+1:Nat):Int) = x+(d:Int)+1 := by omega
    rw [hpos] at left right
    have l := periodicBand_step (A := A) (P := P) (w := w+d)
      left (fun i hi => right i (by omega))
    rw [show x+(d:Int)+1-1 = x+(d:Int) by omega] at l
    exact ih l (fun i hi => left i (by omega))

/-- The exit bound on a white phase follows from periodic bands at any
two adjacent columns east of the center, with explicit bandwidth. -/
theorem exit_bound_of_east_bands {A P : Nat} (d : Nat)
    (per : ∀ t ≥ A, cell (t + P) 0 = cell t 0)
    (white : ∀ k, cell (A+P*k) 0 = false)
    (left : PeriodicBand A P (1+(d:Int)) (1+d))
    (right : PeriodicBand A P (1+(d:Int)+1) (1+d)) :
    Low (sampleAt A P exitBit) := by
  obtain ⟨h1,h2⟩ := periodicBands_back d 1 1 left right
  exact exit_bound_of_east_signals per white (h2 0 (by decide)) (h2 1 (by decide))
    (h1 1 (by decide))

end Rule30Submission.WPC

/-! Exact geometric form of the exit pulse: on a white central run, the
empty prefix to the east retracts one cell per tick. The exit observable
is determined by the capped gap in the right half at the start of the run.
No assumption of temporal periodicity or finite verification is used. -/
namespace Rule30Submission.WhiteGapExit
open Ruliology.CellularAutomata Rule30Jen

def EmptyEast (t r : Nat) : Prop :=
  ∀ j : Nat, 1 ≤ j → j ≤ r → cell t (j : Int) = false

theorem empty_step {t r : Nat} (hr : 1 ≤ r) (white : cell t 0 = false) :
    EmptyEast (t+1) r ↔ EmptyEast t (r+1) := by
  constructor
  · intro hn j hj hjr
    have initial : cell t 1 = false ∧ cell t 2 = false := by
      have o := hn 1 (by decide) hr
      change (cell t 0 ^^ (cell t 1 || cell t 2)) = false at o
      rw [white] at o
      simpa using o
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases sh : j ≤ 2
      · rcases (show j = 1 ∨ j = 2 by omega) with z|z
        · simpa [z] using initial.1
        · simpa [z] using initial.2
      · have a := ih (j-2) (by omega) (by omega) (by omega)
        have b := ih (j-1) (by omega) (by omega) (by omega)
        have o := hn (j-1) (by omega) (by omega)
        change (cell t (((j-1:Nat):Int)-1) ^^
          (cell t ((j-1:Nat):Int) || cell t (((j-1:Nat):Int)+1))) = false at o
        rw [show (((j-1:Nat):Int)-1) = ((j-2:Nat):Int) by omega,
          show (((j-1:Nat):Int)+1) = (j:Int) by omega, a, b] at o
        simpa using o
  · intro ho j hj hjr
    have a : cell t ((j:Int)-1) = false := by
      by_cases z : j=1
      · subst j; exact white
      · rw [show (j:Int)-1 = ((j-1:Nat):Int) by omega]
        exact ho (j-1) (by omega) (by omega)
    have b := ho j hj (by omega)
    have e := ho (j+1) (by omega) (by omega)
    change (cell t ((j:Int)-1) ^^ (cell t (j:Int) || cell t ((j:Int)+1))) = false
    rw [show (j:Int)+1 = ((j+1:Nat):Int) by omega, a,b,e]
    rfl

theorem empty_after_white (s i r : Nat) (hr : 1 ≤ r)
    (white : ∀ j < i, cell (s+j) 0 = false) :
    EmptyEast (s+i) r ↔ EmptyEast s (r+i) := by
  induction i generalizing r with
  | zero => simp
  | succ i ih =>
    rw [show s+(i+1) = (s+i)+1 by omega, empty_step hr (white i (by omega))]
    have h := ih (r+1) (by omega) (fun j hj => white j (by omega))
    simpa [show r+1+i = r+(i+1) by omega] using h

theorem east_zero_after_white (s i : Nat)
    (white : ∀ j < i, cell (s+j) 0 = false) :
    cell (s+i) 1 = false ↔ EmptyEast s (i+1) := by
  have one (t : Nat) : EmptyEast t 1 ↔ cell t 1 = false := by
    constructor
    · intro h; exact h 1 (by decide) (by decide)
    · intro h j hj h1
      have e : j = 1 := by omega
      simpa [e] using h
  exact (one _).symm.trans (by
    simpa [Nat.add_comm] using empty_after_white s i 1 (by decide) white)

def exitBit (t : Nat) : Bool := !cell t 1 && (cell (t+1) 0 || cell t 2)

/-- Interior white-phase pulses detect the exact moment when the initial
empty right prefix is exhausted. This uses all lengths symbolically. -/
theorem exit_before_white_iff_gap {s i : Nat}
    (white : ∀ j < i+1, cell (s+j) 0 = false)
    (next : cell (s+i+1) 0 = false) :
    exitBit (s+i) = true ↔ EmptyEast s (i+1) ∧ ¬EmptyEast s (i+2) := by
  have a := east_zero_after_white s i (fun j hj => white j (by omega))
  have b := east_zero_after_white s (i+1) white
  have current := white i (by omega)
  have read : cell (s+i+1) 1 = (cell (s+i) 0 ^^ (cell (s+i) 1 || cell (s+i) 2)) := rfl
  rw [current] at read
  rw [← a, ← b, show s+(i+1) = s+i+1 by omega, read]
  unfold exitBit
  rw [next]
  cases cell (s+i) 1 <;> cases cell (s+i) 2 <;> decide

/-- At the last white tick the unactivated right prefix produces the pulse. -/
theorem exit_before_black_iff_gap {s i : Nat}
    (white : ∀ j < i, cell (s+j) 0 = false)
    (next : cell (s+i+1) 0 = true) :
    exitBit (s+i) = true ↔ EmptyEast s (i+1) := by
  rw [← east_zero_after_white s i white]
  unfold exitBit
  rw [next]
  cases cell (s+i) 1 <;> simp

end Rule30Submission.WhiteGapExit

namespace Rule30Submission.WPC
open Rule30Jen

/-- Boolean observation of whether the initial eastern gap reaches width r. -/
noncomputable def gapEmpty (t r : Nat) : Bool := by
  classical
  exact decide (Rule30Submission.WhiteGapExit.EmptyEast t r)

/-- Structural research target: under a proposed periodic center, the
capped eastern gap on a recurring white-run-start phase is eventually
periodic. We allow any recurring white suffix of a run as its start. -/
def RunGapTarget : Prop :=
  ∀ A P r : Nat, 0 < P → 0 < r →
    (∀ t ≥ A, cell (t + P) 0 = cell t 0) →
    (∀ j < r, cell (A+j) 0 = false) →
    EventuallyPeriodic (sampleAt A P (fun t => gapEmpty t r))

theorem exit_bound_of_run_gap (h : RunGapTarget) : ExitBound := by
  intro A P pos per fr
  apply (low_iff _).2
  have white0 : cell A 0 = false := by simpa using fr.1 0
  have p1 := h A P 1 pos (by decide) per (fun j hj => by
    have e : j = 0 := by omega
    simpa [e] using white0)
  by_cases next : cell (A+1) 0 = true
  · have eq : sampleAt A P exitBit = sampleAt A P (fun t => gapEmpty t 1) := by
      funext k
      have nc := (fixedAt per (Nat.le_refl A) k 1).trans next
      have s := Rule30Submission.WhiteGapExit.exit_before_black_iff_gap (s := A+P*k) (i := 0)
        (fun j hj => False.elim (by omega)) (by simpa using nc)
      change exitBit (A+P*k) = gapEmpty (A+P*k) 1
      unfold gapEmpty
      have e : exitBit (A+P*k) = true ↔ Rule30Submission.WhiteGapExit.EmptyEast (A+P*k) 1 := by
        simpa [exitBit, Rule30Submission.WhiteGapExit.exitBit] using s
      cases z : exitBit (A+P*k) <;> simp_all
    rwa [eq]
  · have nextWhite : cell (A+1) 0 = false := by
      cases z : cell (A+1) 0 <;> simp_all
    have p2 := h A P 2 pos (by decide) per (fun j hj => by
      rcases (show j = 0 ∨ j = 1 by omega) with z|z
      · simpa [z] using white0
      · simpa [z] using nextWhite)
    have pair := ep_zip (fun a b => a && !b) p1 p2
    have eq : sampleAt A P exitBit =
        (fun k => gapEmpty (A+P*k) 1 && !gapEmpty (A+P*k) 2) := by
      funext k
      have nc := (fixedAt per (Nat.le_refl A) k 1).trans nextWhite
      have s := Rule30Submission.WhiteGapExit.exit_before_white_iff_gap (s := A+P*k) (i := 0)
        (fun j hj => by
          have z : j = 0 := by omega
          simpa [z] using fr.1 k)
        (by simpa using nc)
      change exitBit (A+P*k) = _
      unfold gapEmpty
      have e : exitBit (A+P*k) = true ↔ Rule30Submission.WhiteGapExit.EmptyEast (A+P*k) 1 ∧
          ¬Rule30Submission.WhiteGapExit.EmptyEast (A+P*k) 2 := by
        simpa [exitBit, Rule30Submission.WhiteGapExit.exitBit] using s
      cases z : exitBit (A+P*k) <;> simp_all
    rw [eq]
    exact pair

theorem problem1_of_run_gap (h : RunGapTarget) : Rule30Prize.Problem1 :=
  reduction.2 (exit_bound_of_run_gap h)

end Rule30Submission.WPC

namespace Rule30Submission.WPC
open Rule30Jen

private theorem complementary_ep {f g : Nat → Bool} (h : ∀ k, f k = !g k) :
    EventuallyPeriodic f ↔ EventuallyPeriodic g := by
  constructor
  · rintro ⟨T,P,hP,p⟩
    exact ⟨T,P,hP,fun k hk => by
      have e := congrArg Bool.not (p k hk)
      simpa only [h, Bool.not_not] using e⟩
  · rintro ⟨T,P,hP,p⟩
    exact ⟨T,P,hP,fun k hk => by rw [h, h, p k hk]⟩

/-- Exact, narrower target: periodicity of the first eastern column on
the selected frozen white phase, not periodicity of the whole column. -/
theorem frozen_exit_iff_east {A P : Nat}
    (per : ∀ t ≥ A, cell (t+P) 0 = cell t 0) (fr : Frozen A P) :
    Low (sampleAt A P exitBit) ↔
      EventuallyPeriodic (sampleAt A P (fun t => cell t 1)) := by
  rw [low_iff]
  constructor
  · intro h
    rcases exit_or_constant per fr with white | comp
    · exact ⟨0,1,by decide,fun k _ => (white _).trans (white k).symm⟩
    · exact (complementary_ep (f := sampleAt A P exitBit)
        (g := sampleAt A P (fun t => cell t 1)) comp).1 h
  · intro p
    apply Classical.byContradiction
    intro bad
    have comp (k : Nat) :
        sampleAt A P exitBit k = !sampleAt A P (fun t => cell t 1) k := by
      change exitBit (A+P*k) = !cell (A+P*k) 1
      unfold exitBit
      rw [fixedAt per (Nat.le_refl A) k 1]
      cases nc : cell (A+1) 0 with
      | true => simp
      | false =>
        have one := frozen_east_or per fr nc bad k
        cases e : cell (A+P*k) 1 <;> cases g : cell (A+P*k) 2 <;> simp_all
    exact bad ((complementary_ep comp).2 p)

def FrozenEastTarget : Prop :=
  ∀ A P : Nat, 0 < P → (∀ t ≥ A, cell (t+P) 0 = cell t 0) →
    Frozen A P → EventuallyPeriodic (sampleAt A P (fun t => cell t 1))

theorem exit_bound_iff_frozen_east : ExitBound ↔ FrozenEastTarget := by
  constructor
  · exact fun h A P pos per fr => (frozen_exit_iff_east per fr).1 (h A P pos per fr)
  · exact fun h A P pos per fr => (frozen_exit_iff_east per fr).2 (h A P pos per fr)

end Rule30Submission.WPC

/-!
# The row on a refined white phase of a periodic center

Assume that the center column is `P`-periodic from an anchor `a`, that every
return `t_k = a + k*P` is a white tick, and that the cell at site `-1` one tick
after each return is the same. This is the hypothesis `Phase a P` of the target
`ExitBound`, which asks that `k ↦ cell (t_k) 1` be eventually periodic.

The module proves three facts about this hypothesis. On every return, the
row on sites `-2, -1, 0, 1` is `(s ⊕ c₁ ⊕ e, s ⊕ c₁, 0, s)` with
`s = cell (t_k) 1`, `c₁ = center (a+1)` and `e = cell (a+1) (-1)`
(`row_on_phase`): one bit per return is free. If `c₁` is white and
`e = center (a+2)`, that bit is white on every return (`exit_white_of_trivial`).
So `ExitBound` reduces to two cases: a black tick after the return, or a white
tick after it with `e ≠ center (a+2)` (`exitBound_iff_core`). In the second case
`cell (t_k) 1 || cell (t_k) 2` is black on every return (`or_black_of_case_two`).
In the first case the next equation only gives `e = !center (a+2)`
(`consistency_of_black_after`).

The method is the local rule at sites `-1`, `0` and `1` across the two ticks
after each return, with the periodicity of the center. The module also records
that the closing signal `J t = !cell t 1 && (center (t+1) || cell t 2)` equals
`cell t 2 && cell (t+1) 2` whenever `center (t+1)` is white, using the
unconditional identity `not_one_and_two`.

The target is linked to Problem 1. An eventually periodic center has such a phase for a
multiple of its period (`phase_of_periodic`), and `ExitBound` is equivalent to Problem 1
(`problem1_iff_exitBound`), through `Rule30Submission.WPC.reduction` and
`Rule30Submission.WPC.exit_bound_iff_frozen_east`. Hence Problem 1 is equivalent to the
two nontrivial cases (`problem1_iff_exitBoundCore`).

None of this proves `ExitBound` or Problem 1: it is a reduction of the target.
-/


namespace Rule30Submission
open Rule30Jen Rule30Prize

/-! ### Local equations near the center -/

theorem center_succ (t : Nat) :
    center (t + 1) = rule (cell t (-1)) (center t) (cell t 1) := rfl

theorem cell_succ_neg_one (t : Nat) :
    cell (t + 1) (-1) = rule (cell t (-2)) (cell t (-1)) (center t) := rfl

theorem cell_succ_one (t : Nat) :
    cell (t + 1) 1 = rule (center t) (cell t 1) (cell t 2) := rfl

theorem cell_succ_two (t : Nat) :
    cell (t + 1) 2 = rule (cell t 1) (cell t 2) (cell t 3) := rfl

/-- On a black tick, the cell at site `-1` is the complement of the next center. -/
theorem neg_one_of_black {t : Nat} (h : center t = true) :
    cell t (-1) = !center (t + 1) := by
  rw [center_succ, h]
  cases cell t (-1) <;> cases cell t 1 <;> rfl

/-- On a white tick, the next center is the XOR of the two neighbors. -/
theorem center_succ_of_white {t : Nat} (h : center t = false) :
    center (t + 1) = (cell t (-1) ^^ cell t 1) := by
  rw [center_succ, h]
  cases cell t (-1) <;> cases cell t 1 <;> rfl

/-! ### The closing signal -/

/-- The signal that the initial eastern white gap closes. -/
def J (t : Nat) : Bool := !cell t 1 && (center (t + 1) || cell t 2)

/-- `!cell t 1 && cell t 2` equals `cell t 2 && cell (t+1) 2` at every tick. -/
theorem not_one_and_two (t : Nat) :
    (!cell t 1 && cell t 2) = (cell t 2 && cell (t + 1) 2) := by
  rw [cell_succ_two]
  cases cell t 1 <;> cases cell t 2 <;> cases cell t 3 <;> rfl

/-- When the next center is white, `J t = cell t 2 && cell (t+1) 2`. -/
theorem J_of_next_white {t : Nat} (h : center (t + 1) = false) :
    J t = (cell t 2 && cell (t + 1) 2) := by
  rw [J, h, ← not_one_and_two]
  cases cell t 1 <;> cases cell t 2 <;> rfl

/-! ### The refined white phase -/

/-- The hypotheses of `ExitBound` at anchor `a` with period `P`. -/
structure Phase (a P : Nat) : Prop where
  pos : 0 < P
  periodic : ∀ t, a ≤ t → center (t + P) = center t
  white : ∀ k : Nat, center (a + k * P) = false
  left : ∀ k : Nat, cell (a + k * P + 1) (-1) = cell (a + 1) (-1)

/-- The target `ExitBound`: on the refined phase, the exit signal at site `1` is
eventually periodic. -/
def ExitBound : Prop :=
  ∀ a P : Nat, Phase a P → EventuallyPeriodic fun k => cell (a + k * P) 1

/-- `ExitBound` restricted to the two nontrivial cases. -/
def ExitBoundCore : Prop :=
  ∀ a P : Nat, Phase a P → (center (a + 1) = true ∨ cell (a + 1) (-1) ≠ center (a + 2)) →
    EventuallyPeriodic fun k => cell (a + k * P) 1

/-- The center repeats at every return. -/
theorem center_return {a P : Nat} (h : ∀ t, a ≤ t → center (t + P) = center t) :
    ∀ k j : Nat, center (a + k * P + j) = center (a + j)
  | 0, j => by rw [Nat.zero_mul, Nat.add_zero]
  | k + 1, j => by
    rw [show a + (k + 1) * P + j = a + k * P + j + P by rw [Nat.succ_mul]; omega,
      h _ (by omega)]
    exact center_return h k j

/-- On every return the row on sites `-2, -1, 0, 1` is
`(s ⊕ c₁ ⊕ e, s ⊕ c₁, 0, s)`. -/
theorem row_on_phase {a P : Nat} (hp : Phase a P) (k : Nat) :
    cell (a + k * P) (-1) = (cell (a + k * P) 1 ^^ center (a + 1)) ∧
    cell (a + k * P) (-2) =
      (cell (a + k * P) 1 ^^ center (a + 1) ^^ cell (a + 1) (-1)) := by
  have hw := hp.white k
  have h1 : center (a + k * P + 1) = center (a + 1) := center_return hp.periodic k 1
  have hl := hp.left k
  rw [center_succ, hw] at h1
  rw [cell_succ_neg_one, hw] at hl
  rw [← h1, ← hl]
  cases cell (a + k * P) (-2) <;> cases cell (a + k * P) (-1) <;>
    cases cell (a + k * P) 1 <;> decide

/-- Trivial case: a white tick after the return and `e = center (a+2)` force a
white exit signal on every return. -/
theorem exit_white_of_trivial {a P : Nat} (hp : Phase a P)
    (h1 : center (a + 1) = false) (he : cell (a + 1) (-1) = center (a + 2)) (k : Nat) :
    cell (a + k * P) 1 = false := by
  have hw := hp.white k
  have hc1 : center (a + k * P + 1) = false := by rw [center_return hp.periodic k 1, h1]
  have hc2 : center (a + k * P + 1 + 1) = center (a + 2) := by
    rw [show a + k * P + 1 + 1 = a + k * P + 2 by omega]; exact center_return hp.periodic k 2
  have hl := hp.left k
  rw [center_succ, hc1, hl, he, cell_succ_one, hw] at hc2
  revert hc2
  cases center (a + 2) <;> cases cell (a + k * P) 1 <;> cases cell (a + k * P) 2 <;> decide

/-- Case two: a white tick after the return and `e ≠ center (a+2)` make
`cell (t_k) 1 || cell (t_k) 2` black on every return. -/
theorem or_black_of_case_two {a P : Nat} (hp : Phase a P)
    (h1 : center (a + 1) = false) (he : cell (a + 1) (-1) ≠ center (a + 2)) (k : Nat) :
    (cell (a + k * P) 1 || cell (a + k * P) 2) = true := by
  have hw := hp.white k
  have hc1 : center (a + k * P + 1) = false := by rw [center_return hp.periodic k 1, h1]
  have hc2 : center (a + k * P + 1 + 1) = center (a + 2) := by
    rw [show a + k * P + 1 + 1 = a + k * P + 2 by omega]; exact center_return hp.periodic k 2
  have hl := hp.left k
  rw [center_succ, hc1, hl, cell_succ_one, hw] at hc2
  revert hc2 he
  cases cell (a + 1) (-1) <;> cases center (a + 2) <;> cases cell (a + k * P) 1 <;>
    cases cell (a + k * P) 2 <;> decide

/-- Case one: a black tick after the return only gives `e = !center (a+2)`. -/
theorem consistency_of_black_after {a : Nat} (h1 : center (a + 1) = true) :
    cell (a + 1) (-1) = !center (a + 2) :=
  neg_one_of_black h1

/-- `ExitBound` is equivalent to its restriction to the two nontrivial cases. -/
theorem exitBound_iff_core : ExitBound ↔ ExitBoundCore := by
  constructor
  · intro h a P hp _
    exact h a P hp
  · intro h a P hp
    by_cases hc : center (a + 1) = true ∨ cell (a + 1) (-1) ≠ center (a + 2)
    · exact h a P hp hc
    · have h1 : center (a + 1) = false := by
        cases hx : center (a + 1)
        · rfl
        · exact absurd (Or.inl hx) hc
      have he : cell (a + 1) (-1) = center (a + 2) :=
        Classical.byContradiction fun hne => hc (Or.inr hne)
      refine ⟨0, 1, Nat.one_pos, fun k _ => ?_⟩
      show cell (a + (k + 1) * P) 1 = cell (a + k * P) 1
      rw [exit_white_of_trivial hp h1 he (k + 1), exit_white_of_trivial hp h1 he k]

/-! ### The link to Problem 1 -/

/-- An eventually periodic center has a refined white phase for a multiple of its period. -/
theorem phase_of_periodic {T p : Nat} (hp : 0 < p)
    (per : ∀ t, T ≤ t → center (t + p) = center t) :
    ∃ a, T ≤ a ∧ ∃ q, 0 < q ∧ Phase a (p * q) := by
  obtain ⟨A, hA, q, hq, fr, -⟩ :=
    Rule30Submission.WPC.strip (T := T) (p := p) hp (fun t ht => per t ht)
  refine ⟨A, hA, q, hq, Nat.mul_pos hp hq, ?_, ?_, ?_⟩
  · intro t ht
    have h := periodic_mul (f := center) (fun t ht => per t ht) q t (by omega)
    simpa [Nat.mul_comm] using h
  · intro k
    simpa [center, Nat.mul_comm] using fr.1 k
  · intro k
    simpa [Nat.mul_comm] using fr.2 k

/-- `ExitBound` is the frozen-east target of `Rule30Submission.WPC`. -/
theorem exitBound_iff_frozenEast :
    ExitBound ↔ Rule30Submission.WPC.FrozenEastTarget := by
  constructor
  · intro h A P pos per fr
    have key := h A P ⟨pos, fun t ht => per t ht,
      fun k => by simpa [Nat.mul_comm, center] using fr.1 k,
      fun k => by simpa [Nat.mul_comm] using fr.2 k⟩
    simpa [Rule30Submission.WPC.sampleAt, Nat.mul_comm] using key
  · intro h a P hp
    have key := h a P hp.pos (fun t ht => hp.periodic t ht)
      ⟨fun k => by simpa [Nat.mul_comm, center] using hp.white k,
       fun k => by simpa [Nat.mul_comm] using hp.left k⟩
    simpa [Rule30Submission.WPC.sampleAt, Nat.mul_comm] using key

/-- Problem 1 is equivalent to `ExitBound`. -/
theorem problem1_iff_exitBound : Problem1 ↔ ExitBound :=
  Rule30Submission.WPC.reduction.trans
    (Rule30Submission.WPC.exit_bound_iff_frozen_east.trans exitBound_iff_frozenEast.symm)

/-- Problem 1 is equivalent to the two nontrivial cases of the exit target. -/
theorem problem1_iff_exitBoundCore : Problem1 ↔ ExitBoundCore :=
  problem1_iff_exitBound.trans exitBound_iff_core

end Rule30Submission
", "ProjectDir" -> $Rule30PrizeKit]
```

## Formal checks with LeanLink

```wl
headlines = {"Rule30Submission.problem1_iff_exitBoundCore", "Rule30Submission.problem1_iff_exitBound",
   "Rule30Submission.phase_of_periodic", "Rule30Submission.exitBound_iff_core",
   "Rule30Submission.row_on_phase", "Rule30Submission.exit_white_of_trivial",
   "Rule30Submission.or_black_of_case_two", "Rule30Submission.not_one_and_two"};
Dataset[AssociationMap[
  Function[n, With[{thm = rule30Submission[n]},
    <|"Kernel" -> thm["KernelCheck"], "Axioms" -> thm["Axioms"]|>]], headlines]]
```

The headline, with the official statement of Problem 1 on the left:

```wl
thm = rule30Submission["Rule30Submission.problem1_iff_exitBoundCore"];
thm["TypeForm"]
```

```wl
thm["Axioms"]
```

Every eventually periodic center has a refined white phase:

```wl
rule30Submission["Rule30Submission.phase_of_periodic"]["TypeForm"]
```

The row on the phase, in Lean's own words:

```wl
rule30Submission["Rule30Submission.row_on_phase"]["TypeForm"]
```

The trivial case, which makes the exit signal constant:

```wl
rule30Submission["Rule30Submission.exit_white_of_trivial"]["TypeForm"]
```

The reduction of the exit target to its two nontrivial cases:

```wl
rule30Submission["Rule30Submission.exitBound_iff_core"]["TypeForm"]
```

```wl
rule30Submission["Rule30Submission.problem1_iff_exitBoundCore"]["CallGraph"]
```

## What is not proved

Neither nontrivial case is proved: when $c_1=1$, and when $c_1=0$ with $e\neq C(a+2)$, eventual periodicity of $k\mapsto A(a+kP,1)$ remains open, so Problem 1 remains open. A local model with alternating center and arbitrary exit signal satisfies the rule on sites $-2,\dots,2$ at every time, so these cases need information beyond the first two ticks after a return, from the single seed.

## References

- Rule 30 Prize, https://www.rule30prize.org/
- Wolfram Institute, Rule30PrizeKit, https://github.com/WolframInstitute/Rule30PrizeKit
- T. Nersissian, The Support-Set Calculus and the Algebra of Dyadic Blocks; Diagonal Periods and Newton Supports of Rules 30, 86 and 135; Graded Layers and Pair Sources in Rule 30; Binomial Decimation and State Bounds for Rule 30 (manuscripts, 2026).
- G.P.J.W. Quint and Gemini (Google), `Rule30BerlekampMassey`, Rule 30 Prize submission R30-20261204-00b982, bundled in the Lean source.
- Kit pull request adding these results to the catalog: https://github.com/WolframInstitute/Rule30PrizeKit/pull/713
