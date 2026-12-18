# Consolidation de la recherche du fork seabnb-fr/Rule30PrizeKit

Date : 2026-12-18. Ce document décrit la fusion de toutes les branches du fork dans `main`, à la seule exception de `agent-submission`, laissée intacte.

Dépôt officiel de référence : https://github.com/WolframInstitute/Rule30PrizeKit

Fork : https://github.com/seabnb-fr/Rule30PrizeKit

## 0. Résumé

- **Fusion.** Les 35 branches de recherche, ainsi que `claude/loving-dirac-9zwt88`, sont des ancêtres de `main`. Il y a 32 fusions `--no-ff` et 3 branches qui étaient déjà des ancêtres. Aucune branche n'a été supprimée, aucun historique réécrit, aucun force push.
- **Ajouts sur `main`.** 1 010 déclarations qualifiées s'ajoutent sur `main`. Elles viennent de 9 fichiers Lean.
  - Ces 9 fichiers sont 7 modules de catalogue et 2 fichiers de certificat.
  - Tout le reste du travail des branches était déjà sur `main`, sous d'autres SHA. L'historique officiel a été écrasé en un seul commit le 2026-12-17, et le fork l'a fusionné via les PR internes #1 et #3.
- **Retraits.** Aucune déclaration de l'ancien `main` n'a disparu. Seules 9 déclarations des branches sont absentes de l'arbre final, toutes retirées volontairement (voir §6).
- **Vérification.**
  - `bash build_all.sh -k` réussit (`all built`, catalogue de 885 modules), ainsi que `lake build` et `sh tests/run.sh`.
  - Le vérificateur officiel `Check.lean` passe sur les 9 nouveaux fichiers : rejeu noyau de 3 130 constantes.
  - Les 659 théorèmes publics des nouveaux modules n'utilisent pas d'autres axiomes que `propext`, `Classical.choice` et `Quot.sound`.
  - Aucun `sorry`, `admit`, `native_decide` ni `axiom` n'a été ajouté.
  - Détails au §7.
- **Problème 1.** Il n'est **pas** résolu. Aucun fichier de ce dépôt ne le prétend. Le §10 liste les obstacles restants.

## 1. Méthode

1. Sauvegarde avant toute modification.
   - La branche `backup/main-pre-consolidation-ce813a6` a été poussée sur le fork, au SHA `ce813a6`, l'ancien `main`.
   - Le tag local `backup-main-ce813a6` existe, mais son push a été coupé par le proxy réseau de la session. La branche de sauvegarde le remplace.
2. Inventaire par contenu et non par SHA.
   - Pour chaque branche : liste des fichiers propres, des déclarations qualifiées (avec suivi des `namespace`) et du texte normalisé de chaque énoncé.
   - Comparaison avec `main` : une contribution est « déjà intégrée » si chaque énoncé existe à l'identique sur `main`.
3. Les fusions ont lieu sur la branche d'intégration `claude/loving-dirac-9zwt88`, une branche à la fois, avec `git merge --no-ff --no-commit`.
4. Chaque conflit est résolu **fichier par fichier**, jamais avec `--ours` ou `--theirs` global.
   - Un script de garde compare les déclarations du fichier de la branche à celles de `HEAD`.
   - Une déclaration absente de `HEAD` bloque la résolution et oblige à intégrer le fichier.
   - Chaque message de fusion liste la décision prise pour chaque chemin.
5. Après chaque fusion qui apporte un module, le module est enregistré dans `lean/Ruliology.lean` et `lean/README.md`, puis compilé seul.

## 2. Inventaire exhaustif des branches

Légende :

- **Statut.** « Nouveau » : la branche apporte du contenu absent de `main`. « Déjà sur main » : tout son contenu y était, avec des énoncés identiques.
- **Fusion.** Le commit de fusion dans la chaîne de premier parent de `main`.

| Branche | Tip | Date | Contenu Lean propre | Statut | Fusion |
|---|---|---|---|---|---|
| `main` (avant) | `ce813a6` | 12-18 | catalogue complet, 876 modules | base | — |
| `claude/loving-dirac-9zwt88` | `ce813a6` → branche d'intégration | 12-18 | — | branche de travail | — |
| `agent-submission` | `48e1dad` | 12-18 | essais de soumission | **non touchée** (consigne) | — |
| `rule30-research-roadmap` | `3cbadbb` | 12-18 | synthèse période 2 (Rule30PeriodTwoSynthesis), lemmes d'inversion west-tail | déjà ancêtre (PR interne #1) | — |
| `rule30-singleton-trace-rigidity` | `4dd4286` | 12-18 | modules période 2 avec namespaces propres, réduction du NoSeed à trois blocs, obstruction west-tail | déjà ancêtre | — |
| `period-two-synthesis-v2` | `3094ebb` | 12-18 | modules période 2 du germe unique, obstruction west-tail | déjà ancêtre (PR interne #3) | — |
| `rule30-soderman-departure-clock` | `e6582b5` | 12-17 | Rule30DepartureClock (+ base) | déjà sur main | `91500c2` |
| `exit-phase-link` | `172e321` | 12-17 | Rule30ExitPhase (`problem1_iff_exitBoundCore`) | déjà sur main | `4be57bc` |
| `exit-phase` | `0b7993d` | 12-17 | Rule30ExitPhase | déjà sur main | `ee3b116` |
| `rule30-soderman-third-departure` | `e30f5de` | 12-17 | Rule30ThirdDeparture | déjà sur main | `60057a7` |
| `rule30-append-chain-pair-density` | `b383566` | 12-17 | Rule30AppendPairDensity | déjà sur main | `35c2dff` |
| `rule30-phase-newton-decimation` | `1bbe1c2` | 12-17 | Rule30PhaseNewton | déjà sur main | `608da51` |
| `rule30-truncation-reset` | `2827001` | 12-17 | Rule30TruncationReset | déjà sur main | `06aa9e6` |
| `rule30-gate-trap-branching-18` | `c58479e` | 12-16 | Rule30GateTrapBranching | déjà sur main | `aecdaaa` |
| `rule30-ge2-return-congruences` | `be12a85` | 12-16 | Rule30GE2Returns | déjà sur main | `14b8adc` |
| `rule30-append-pair-transport` | `70b6c99` | 12-16 | Rule30AppendPairTransport | doublon de AppendPairDensity, non ajouté | `f6193e5` |
| `rule30-sparse-order-adaptive-queries` | `fb85717` | 12-16 | **Rule30SparseOrderQueries** | **nouveau** | `2e5052d` |
| `record-truncations-flank-periods` | `5c25dd6` | 12-16 | Rule30RecordTruncations, WhitePhaseComplexity | déjà sur main | `88d45b2` |
| `rule30-deep-pair-collision` | `10765e8` | 12-16 | Rule30DeepPairProjection | déjà sur main | `d5d3154` |
| `rule30-effective-dyadic-record-truncations` | `828e9c5` | 12-16 | Rule30RecordTruncationDyadicOnset | déjà sur main | `48ff331` |
| `rule30-graded-center-top-parity` | `dd31711` | 12-16 | Rule30GradedRightEdge | déjà sur main | `20d7727` |
| `rule30-late-right-diagonal-rank` | `981feea` | 12-16 | Rule30LateDiagonalRank | déjà sur main | `d54f4f0` |
| `rule30-newton-coprime-moduli` | `a77f9bf` | 12-16 | Rule30NewtonCoprime | déjà sur main | `ddb5e69` |
| `rule30-pair-window-nonautonomy` | `d719ff6` | 12-16 | Rule30PairProjection | déjà sur main | `70b2f6d` |
| `rule30-right-fibonacci-periods` | `806ab64` | 12-16 | Rule30RightFibonacci | déjà sur main | `250926f` |
| `rule30-right-record-mask-newton-order` | `b36d8cd` | 12-16 | Rule30RightRecordMaskOrder | déjà sur main | `df8b248` |
| `rule30-second-eastern-arrival` | `cdbc9c2` | 12-16 | Rule30SecondArrival | déjà sur main | `d061b25` |
| `rule30-interior-pair-window-collision` | `74aa1b8` | 12-16 | **Rule30InteriorPairProjection** | **nouveau** | `d69796d` |
| `rule30-right-diagonal-pair-rank` | `f69a4b3` | 12-16 | **Rule30RightDiagonalPairRank** | **nouveau** | `d31dd56` |
| `white-phase-complexity` | `cd0e23a` | 12-16 | Rule30WhitePhaseComplexity | déjà sur main | `bd2176f` |
| `nersissian-partial-lifting` | `fc1d86c` | 12-16 | Rule30PartialLifting (supprimé au tip), RecordTruncations | **nouveau** : la version 9dc9108 a été restaurée | `b7981f7` + `fe7fec9` |
| `two-sided-diagonal-periods` | `a9e22d2` | 12-16 | **Rule30TwoSidedDiagonalPeriods** | **nouveau** (dédoublonné) | `6f4234b` |
| `nersissian-prefix-65542` | `6af67a4` | 12-16 | **Rule30Nersissian**, **Rule30Prefix65542**, 2 certificats | **nouveau** | `4277b32` |
| `claude/lucid-gates-hmpmrq` | `b6228e6` | 12-18 | **verification-axes/** (C + Python, 1 560 fichiers) | **nouveau** | `8b55ad7` |
| `claude/happy-clarke-xhkoyg` | `2c45cc6` | 12-18 | 6 modules de budgets western | déjà sur main | `7468594` |
| `gap-families` | `afa37a8` | 12-18 | GapFamilies, SwapBlocks, GE6Exclusions | déjà sur main | `5731204` |
| `period-two-western-errors` | `3522aac` | 12-18 | Rule30PeriodTwoWesternErrors | déjà sur main | `7b8503e` |
| `period-two-synthesis` | `6824251` | 12-18 | Rule30PeriodTwoSynthesis + précédents | déjà sur main | `7c6736d` |

Commits ajoutés hors fusions :

- `a42f8a5` corrige deux lignes du catalogue mal écrites par mon script d'enregistrement ;
- `fe7fec9` restaure Rule30PartialLifting ;
- `4e43933` passe le compte à 885 modules.

Vérification : pour chaque branche distante sauf `agent-submission`, `git merge-base --is-ancestor origin/<branche> main` réussit.

## 3. Contribution scientifique par thème

Auteur des branches de recherche : Tigran Nersissian (commits « seabnb-fr »), avec des formalisations faites avec ChatGPT ou Claude, comme l'indiquent les docstrings et les commits. Les crédits d'origine sont conservés dans chaque fichier.

| Thème | Modules (fichiers dans `lean/Ruliology/CellularAutomata/`) | Résultats clés |
|---|---|---|
| U1–U6, cadre Binomial–Lucas | **Rule30Nersissian** | `U1.complexity`, `U2.infinitely_many_doublings`, `U3.classification`, `U4.tower`, `U5.newton`, `U6.rigidity`, `kitLeastLeft` |
| Périodes diagonales, troncatures dyadiques | Rule30RecordTruncations, Rule30RecordTruncationDyadicOnset, Rule30TruncationReset, **Rule30TwoSidedDiagonalPeriods**, Rule30RightFibonacci | `record`, `binomial_center`, `arbitrarily_deep_large_periods`, `white_precedes_large_periods`, `effective_record_truncation`, `matching_period_profiles`, `rightPeriodOfBudget` |
| Coefficients de Newton, décimations, masques | Rule30PhaseNewton, Rule30NewtonCoprime, Rule30RightRecordMaskOrder, Rule30GradedRightEdge | `down_iff`, `pow_period_of_finite_support`, `exact_monomial_order`, `center_grade_exact` |
| Rang, complexité linéaire | Rule30LateDiagonalRank, **Rule30RightDiagonalPairRank**, **Rule30Prefix65542**, Rule30WhitePhaseComplexity | `independentAtPairs`, `realizeAtPairs`, `BMBridge.exact`, `Suffix.bound`, `Suffix.sharp` |
| Contraintes de phase blanche | Rule30WhitePhaseComplexity, Rule30ExitPhase | `empty_after_white`, `exit_before_white_iff_gap`, `exitBound_iff_core` |
| Retours GE2, obstructions de période 2 | Rule30GE2Returns, Rule30PeriodTwo*, Rule30Western*Budget, Rule30DyadicSeparation, Rule30SparseEscape | `modEq_iff_traceEq`, `lang_GE2`, `not_eventually_period_two_of_noSeed_GE2` |
| ExitBound | Rule30ExitPhase | `phase_of_periodic`, `problem1_iff_exitBound`, `problem1_iff_exitBoundCore` |
| Rigidité de l'orbite à une cellule noire | Rule30SingletonTraceRigidity, Rule30Nersissian (U6) | `edited_singleton_west_syndetic`, `U6.rigidity` |
| Extensions de Söderman | Rule30ThirdDeparture, Rule30DepartureClock | `first_even_departure`, `actual_phase_persists` |
| Projections de paires | Rule30PairProjection, Rule30DeepPairProjection, **Rule30InteriorPairProjection**, Rule30AppendPairDensity | `late_pair_window_collision`, `late_adjacent_interior_pair_collision`, `orbit_pair_transport` |
| Requêtes adaptatives (lien avec #693) | **Rule30SparseOrderQueries** | `adaptive_query_lower` |
| Relèvements entiers | **Rule30PartialLifting** | `fourLifts`, `binomialParity`, `Rates.golden`, `Tri.tribonacci`, `Poly.noPoly` |
| Expériences numériques | `verification-axes/`, `experiments/period2/`, `experiments/west-tail/` | voir §7 |

Les modules en gras sont nouveaux sur `main` grâce à cette consolidation.

## 4. Nouveaux théorèmes sur main

Les énoncés ci-dessous sont copiés des fichiers Lean, sans hypothèse retirée. Tous compilent et passent l'audit d'axiomes (§7).

| Fichier | Décl. | Théorèmes |
|---|---|---|
| `Rule30SparseOrderQueries.lean` | 18 | 10 |
| `Rule30InteriorPairProjection.lean` | 2 | 2 |
| `Rule30RightDiagonalPairRank.lean` | 9 | 7 |
| `Rule30TwoSidedDiagonalPeriods.lean` | 15 | 13 |
| `Rule30Nersissian.lean` | 485 | 333 |
| `Rule30Prefix65542.lean` | 24 | 22 |
| `Rule30Certificates/Prefix65542Core.lean` | 36 | 21 |
| `Rule30Certificates/Prefix65542Data.lean` | 104 | 35 |
| `Rule30PartialLifting.lean` | 317 | 226 |
| **Total** | **1 010** | **669** |

L'audit d'axiomes porte sur les 659 théorèmes publics (les 10 autres sont `private`).

### Rule30SparseOrderQueries (branche `rule30-sparse-order-adaptive-queries`)

```lean
theorem adaptive_query_lower (Q L ell : Nat) (tree : QueryTree)
    (correct : ∀ x, (∀ j ≥ 2*L, x j = false) → (tree.run x = true ↔ suffixNonzero Q L ell x)) :
    2*(L-Q) ≤ tree.zeroPath.length
theorem finite_suffix_suffices (Q L ell : Nat) (x y : Stream) (hx : ∀ j ≥ 2*L, x j = false)
    (hy : ∀ j ≥ 2*L, y j = false) (h : ∀ j, 2*Q ≤ j → j < 2*L → x j = y j) :
    suffixNonzero Q L ell x ↔ suffixNonzero Q L ell y
```

Un test adaptatif qui décide si le suffixe de discordance est non nul doit lire au moins `2(L−Q)` positions. C'est une borne inférieure pour le test creux de la PR officielle #693.

### Rule30InteriorPairProjection (branche `rule30-interior-pair-window-collision`)

```lean
theorem late_adjacent_interior_pair_collision (r T : Nat) : ∃ (t : Nat) (a b : Int), T ≤ t ∧
    -(t:Int) < b ∧ b+1 = a ∧ a < t ∧
    (∀ j : Int, -(r:Int) ≤ j → j ≤ r → pair t (a+j) = pair t (b+j)) ∧
    pair (t+1) a = true ∧ pair (t+1) b = false
theorem no_tail_uniform_pair_update_interior (r T : Nat) (update : Nat → (Int → Bool) → Bool) ... :
    ¬ ∀ t, T ≤ t → ∀ x : Int, -(t:Int) < x → x < t → pair (t+1) x = update t (fun j => pair t (x+j))
```

Ce module renforce Rule30PairProjection : la collision existe entre deux sites **adjacents strictement intérieurs** au cône.

### Rule30RightDiagonalPairRank (branche `rule30-right-diagonal-pair-rank`)

```lean
theorem independentAtPairs (ds : List Nat) (ord : ds.Pairwise (· < ·)) (good : ∀ d ∈ ds, 2 ≤ d ∧ d % 2 = 0)
    (a b : Nat → Bool) (zeros : ∀ d ∈ ds, superposition ds a b d = false ∧ superposition ds a b (d+1) = false) :
    ∀ d ∈ ds, a d = false ∧ b d = false
theorem realizeAtPairs (ds : List Nat) (ord : ds.Pairwise (· < ·)) (good : ∀ d ∈ ds, 2 ≤ d ∧ d % 2 = 0)
    (y : Nat → Bool) : ∃ a b : Nat → Bool, ∀ d ∈ ds,
    superposition ds a b d = y d ∧ superposition ds a b (d+1) = y (d+1)
theorem pairPivot (d : Nat) (hd : 2 ≤ d) (he : d%2 = 0) :
    R (2*d) d = true ∧ R (2*d-1) d = true ∧ R (2*d) (d+1) = false ∧ R (2*d-1) (d+1) = true
```

Les diagonales droites paires sont indépendantes, avec rang plein, aux paires de positions `(d, d+1)`.

### Rule30TwoSidedDiagonalPeriods (branche `two-sided-diagonal-periods`)

```lean
theorem matching_period_profiles (cutoff : Nat) : ∃ a : Nat → Nat → Bool,
    (∀ j t, t < cutoff ∨ t < j → a j t = R j t) ∧ (∀ j p, PerF (a j) p ↔ PerF (R j) p) ∧
    (∀ j p, EvPer (a j) p ↔ EvPer (R j) p) ∧ (∀ j t, j < t → a (2*t-j) t = D j t) ∧
    (∀ t, max 2 cutoff ≤ t → a t t = false) ∧ (∀ start, ∃ t ≥ start, a t t ≠ Rule30Prize.center t)
```

Il existe un tableau qui a les mêmes profils de périodes que Rule 30 sur les deux flancs mais dont le centre diffère infiniment souvent. Les profils de périodes diagonales ne suffisent donc pas à décider le problème 1.

Ce module garde aussi deux théorèmes, `arbitrarily_deep_large_periods` et `white_precedes_large_periods`. Leurs preuves renvoient désormais à Rule30RecordTruncations, qui a les mêmes énoncés (§6).

### Rule30Nersissian (branche `nersissian-prefix-65542`)

Tigran Nersissian, U1–U6 et lemmes de support. Formalisation avec ChatGPT. 3 299 lignes.

```lean
theorem U1.complexity (f : F) (k n : Nat) : cover f k n ↔ cover (zeta f) k n
theorem U2.infinitely_many_doublings (N : Nat) : ∃ m ≥ N, Q m < Q (m+1) ∧ Q (m+1) = Q m * 2
theorem U3.classification (g : Rule) :
    univ g ↔ tri g ∧ g false true false = true ∧ (g false true true = true ∨ g true false false = false)
theorem U4.tower (K : Nat) (r : Row) (t : Nat) :
    agree K (run step r t) (run (fun s => cut K (step s)) (cut K r) t)
theorem U5.newton (u : Seq) (n j : Nat) : eval (fun k => diff u k j) n = u (j+n)
theorem U6.rigidity (hn : 0 < n) (g : Bool → V n → Bool) : conditions g ↔ g = family
theorem kitLeastLeft (m : Nat) : Least (Rule30Diagonals.D m) (2^exponent (m+2))
```

`kitLeastLeft` relie l'orbite locale `U2.orbit` aux diagonales du kit.

### Rule30Prefix65542 et ses certificats (branche `nersissian-prefix-65542`)

```lean
theorem BMBridge.exact : linComp center 65542 = 32771
theorem Replay.rank32771 : InjectiveHankel C 32771
theorem Suffix.bound (T p : Nat) (hp : 0 < p)
    (h : ∀ t ≥ T, Rule30Prize.center (t+p) = Rule30Prize.center t) : 65518 ≤ T+p
theorem Suffix.sharp (t : Nat) (ht : 39973 ≤ t) (u : t+25545 < 65542) :
    Rule30Prize.center (t+25545) = Rule30Prize.center t
```

Sur les 65 542 premiers bits du centre, la complexité linéaire vaut exactement 32 771. Ce n'est pas un énoncé du type « pour tout n ».

`Suffix.bound` borne tout couple (début, période) d'une périodicité finale : `T+p ≥ 65518`. `Suffix.sharp` montre que l'argument par préfixe ne donne pas mieux.

Le calcul est certifié par `decide +kernel`. Il n'utilise ni `native_decide` ni `ofReduceBool`.

### Rule30PartialLifting (branche `nersissian-partial-lifting`, version `9dc9108`)

Tigran Nersissian, formalisation avec ChatGPT. Le module avait été supprimé au tip de la branche (commit `aee5d37`) et n'existait plus sur aucune branche. Il a été restauré mot pour mot.

```lean
theorem fourLifts (t : Nat) (x : Int) : bit (run pas t x) = Rule30Jen.cell t x ∧
    bit (run side t x) = Rule30Jen.cell t x ∧ bit (run tri t x) = Rule30Jen.cell t x ∧
    bit (run full t x) = Rule30Jen.cell t x
theorem binomialParity (t : Nat) : bit (IntegralSlices.allSlices 0 t) = Rule30Prize.center t
theorem Rates.golden (s : Nat) (h : s≤1) (K : Nat) :
    ∃ N, ∀ n ≥ N, K*(defect (D s (n+1)) (D s (n+2))).natAbs ≤ D s (n+1)^2
theorem Tri.tribonacci (K : Nat) : ∃ N, ∀ n ≥ N, K*(residual n).natAbs ≤ w n ^ 3
theorem Scale.logEquivalent (k : Nat) : ∃ N, ∀ n ≥ N,
    n^(k*fib (n+2)) ≤ (X n+1)^(k+1) ∧ (X n+1)^k ≤ n^((k+1)*fib (n+2))
theorem Poly.noPoly (p : List Int) (ps : List (List Int)) (T : Nat) (nz : ∃ a ∈ p, a ≠ 0) :
    ¬ ∀ n ≥ T, eval n p * (X (n+ps.length) : Int) = dot n (ps.map (eval n))
theorem ControlRate.sameGrowth (k : Nat) : ∃ N, ∀ n ≥ N,
    n^(k*fib (n+2)) ≤ (Xalt n+1)^(k+1) ∧ (Xalt n+1)^k ≤ n^((k+1)*fib (n+2)) ∧ bit (Xalt n) = true
theorem Smooth.orientedRatio : Near (fun n => run side n 0) 0
```

Les sections Newton, Source, Slices et IntegralSlices sont les premières versions, en coordonnées locales, des preuves de Rule30RecordTruncations. Elles restent dans ce module parce que les sections de croissance en dépendent.

## 5. Dépendances entre résultats

```text
Rule30Prize ── Rule30SparseOrderQueries
            └─ Rule30Nersissian (+ Rule30Diagonals, Std)
            └─ Rule30PartialLifting (+ Rule30Diagonals, Std)
Rule30BerlekampMassey ── Certificates/Prefix65542Core ── Prefix65542Data ── Rule30Prefix65542
Rule30PairProjection ── Rule30InteriorPairProjection
Rule30WhiteSpacing ── Rule30RightDiagonalPairRank
Rule30RecordTruncations ┬─ Rule30TwoSidedDiagonalPeriods (+ RightPeriods, LeftUnbounded, CenterRuns)
                        ├─ Rule30RecordTruncationDyadicOnset
                        └─ Rule30TruncationPeriods (PR #693)
Rule30WhitePhaseComplexity ── Rule30ExitPhase (problem1_iff_exitBoundCore)
Rule30SingletonPeriodTwoTarget (escape_iff), Rule30DyadicStarts (dyadic_iff), Rule30NewtonEscape
    ── cibles exactes de la période 2 (voir §10)
```

Recouvrements gardés volontairement :

- Rule30Nersissian contient une vingtaine de lemmes auxiliaires qui ont des équivalents dans Rule30RecordTruncations. Le module travaille sur sa propre orbite `U2.orbit`, reliée au kit par `kitLeastLeft`. Les fusionner demanderait de réécrire U1–U6.
- Les sections locales de Rule30PartialLifting recouvrent Rule30RecordTruncations, pour la raison donnée au §4.

## 6. Conflits et résolution

- La plupart des conflits viennent de l'écrasement de l'historique officiel le 2026-12-17.
  - Les branches de recherche partent de l'ancienne lignée (bases `0ae9fd4`, `0d63a41`, `84fcad7`, `7a2d322`, `e6158d4`). Elles paraissent donc « en avance de 84 à 133 commits ».
  - Leur contenu était déjà sur `main`, souvent dans une version ultérieure.
- Résolution, pour chaque chemin en conflit :
  - le contenu propre à la branche est comparé déclaration par déclaration ;
  - la version de `main` est gardée seulement si elle contient chaque énoncé de la branche ;
  - un nouveau fichier de la branche est ajouté ;
  - `lean/README.md` et `lean/Ruliology.lean` sont toujours repris de `main`, puis complétés à la main.
- Cas particuliers :

| Fichier | Décision |
|---|---|
| `RowlandMismatch.lean`, `Rule30PairReadings.lean` (fusion departure-clock) | Écarts limités à des `private` et à des généralisations postérieures du dépôt officiel, par ex. `clock`. La version de `main`, plus générale, est gardée. |
| `Rule30AppendPairTransport.lean` | Non ajouté. Ses 8 déclarations existent dans Rule30AppendPairDensity, 7 avec une preuve identique. |
| `Rule30TwoSidedDiagonalPeriods.lean` | Ajouté. `arbitrarily_deep_large_periods` et `white_precedes_large_periods` gardent leur nom et leur énoncé, mais leurs preuves appellent Rule30RecordTruncations. Le lemme privé `firstFailure`, devenu inutile, est retiré. |
| `Rule30PartialLifting.lean` | Restauré depuis `9dc9108`, avec un paragraphe de docstring. |
| Catalogue (`lean/README.md`) | Les lignes de InteriorPairProjection et RightDiagonalPairRank, mal écrites par mon script, sont corrigées par `a42f8a5`. L'historique n'a pas été réécrit. |

Déclarations des branches absentes de l'arbre final, exactement 9 :

- les 8 déclarations `Rule30AppendPairTransport.*`, doublons retirés ;
- le lemme privé `Rule30TwoSidedDiagonalPeriods.firstFailure`.

Fichiers supprimés au fil de l'historique des branches :

- Rule30SwapCover et Rule30ResetTailObstruction ont été réorganisés. Leurs déclarations sont présentes.
- Les notes de recherche ont été retirées par l'auteur dans `4dd4286`. Elles ne sont pas restaurées et se relisent avec `git show` :

| Note | Commande pour la relire |
|---|---|
| REPRISE-LLM.md | `git show 15446da:REPRISE-LLM.md` |
| Periode2.md | `git show 7d30673:Periode2.md` |
| GE2-Periode2.md | `git show 13aaa15:GE2-Periode2.md` |
| NewtonEtape4.md | `git show a16bd18:NewtonEtape4.md` |
| SingletonSwap.md | `git show 35e80ff:SingletonSwap.md` |

## 7. Compilation et vérification

Environnement : Lean 4.35.0, Lake 5.0, Mathlib `56a005855e` (cache officiel), 4 cœurs, 15 Go de RAM.

### Résultats

Toutes les commandes ont été lancées sur le commit de consolidation, sur cette machine.

| Vérification | Commande | Résultat |
|---|---|---|
| Build officiel complet | `bash build_all.sh -k` | `all built`, exit 0 : 110 cibles séquentielles OK, puis `lake build Ruliology` (888 jobs), 0 échec |
| Cible par défaut (kit, Mathlib, équivalents) | `lake build` | exit 0, 4 302 jobs |
| Vérificateur officiel sur le modèle | `lake env lean --run Check.lean Rule30Submission --claim partial --headline Rule30Submission.no_period_one` | `"verdict":"pass"`, replay OK, aucun nouvel axiome |
| Contrôles du vérificateur | `sh tests/run.sh` | 10 exécutions sur 7 fichiers, « all checks behaved as expected » |
| Vérificateur officiel sur les nouveaux modules | `Check.lean <module> --claim partial --headline …` | 9 fichiers `pass`, voir le tableau suivant |
| Audit période 2 | `python3 experiments/period2/verify.py --report …` | 30 modules, 301 théorèmes publics, axiomes `propext`, `Classical.choice`, `Quot.sound` ; signatures identiques à `experiments/period2/signatures.txt` (2 132 lignes) |
| `sorry` dans le build | recherche de ``declaration uses `sorry` `` dans les journaux | uniquement `comparator/Rule30Challenge.lean`, qui énonce les cibles officielles avec `sorry` par conception, inchangé |
| Avertissements | journaux de build | aucun dans les 9 nouveaux fichiers ; ceux qui restent (linter, dépréciations) viennent de modules officiels inchangés |

`Check.lean` sur les nouveaux modules : rejeu noyau de chaque constante du module, contrôle de type et audit d'axiomes des théorèmes principaux.

| Module | Constantes rejouées | Théorèmes principaux vérifiés | Axiomes |
|---|---|---|---|
| Rule30SparseOrderQueries | 91 | `adaptive_query_lower` | propext, Classical.choice, Quot.sound |
| Rule30InteriorPairProjection | 31 | `late_adjacent_interior_pair_collision` | propext, Quot.sound |
| Rule30RightDiagonalPairRank | 41 | `independentAtPairs`, `realizeAtPairs` | propext, Quot.sound |
| Rule30TwoSidedDiagonalPeriods | 39 | `matching_period_profiles`, `arbitrarily_deep_large_periods`, `white_precedes_large_periods` | propext, Classical.choice, Quot.sound |
| Rule30Nersissian | 1 480 | `U1.complexity`, `U2.infinitely_many_doublings`, `U3.classification`, `U4.tower`, `U5.newton`, `U6.rigidity`, `kitLeastLeft` | propext, Classical.choice, Quot.sound |
| Rule30Prefix65542 | 83 | `BMBridge.exact`, `Suffix.bound`, `Suffix.sharp` | propext, Classical.choice, Quot.sound |
| Rule30Certificates.Prefix65542Core | 121 | `Replay.both` | propext, Quot.sound |
| Rule30Certificates.Prefix65542Data | 139 | `Replay.second` | propext |
| Rule30PartialLifting | 1 105 | `fourLifts`, `binomialParity`, `Rates.golden`, `Tri.tribonacci`, `Scale.logEquivalent`, `Poly.noPoly`, `ControlRate.sameGrowth`, `Smooth.orientedRatio` | propext, Classical.choice, Quot.sound |

Total : 3 130 constantes rejouées par le noyau, 27 théorèmes principaux, aucun nouvel axiome.

**Incident mémoire, documenté.** Au premier passage, trois modules officiels **non modifiés** ont été tués par le noyau Linux faute de mémoire (code 137) :

- `Rule30Certificates.ZeroBoundaryWidth52Chunks2` : un `Check.lean` tournait en parallèle ;
- `Rule30RestartVisibility` : pendant la phase parallèle de `lake build Ruliology` ;
- `Rule30PeriodTwoPure35Exclusions` (#554, Krzysztof Woś) : il dépasse seul environ 13,7 Go de RSS, même avec `lean -j1`, pour une limite d'environ 15 Go dans cette session.

Les deux premiers ont compilé seuls, sans changement. Pour le troisième, un fichier d'échange temporaire de 12 Go a été ajouté à la machine de build, hors dépôt. Le module a alors compilé par `lake build` en 117 s, sans modification. Le second passage complet de `build_all.sh -k` est ensuite propre. Une machine de build pour ce catalogue a besoin de plus de 15 Go de mémoire, swap compris.

### Vérifications terminées

- **Compilation seule de chaque nouveau module**, sans avertissement.
  - Les certificats Prefix65542 compilent en 27 s, Rule30Nersissian en 15 s, Rule30PartialLifting en 10–12 s.
  - Rule30TwoSidedDiagonalPeriods, une fois dédoublonné, compile en 0,7 s.
- **Audit d'axiomes** (`#print axioms` sur les 659 théorèmes publics des 9 nouveaux fichiers).
  - 635 théorèmes n'utilisent que des axiomes parmi `propext`, `Classical.choice` et `Quot.sound` :
    - 247 utilisent les trois ;
    - 343 utilisent `propext` et `Quot.sound` ;
    - 37 utilisent seulement `propext` ;
    - 8 utilisent seulement `Quot.sound`.
  - Les 24 autres n'utilisent aucun axiome.
  - Aucun `sorryAx`, aucun `Lean.ofReduceBool`.
- **Recherche de constructions interdites** dans tous les fichiers Lean modifiés par rapport à `ce813a6` : aucun `sorry`, `admit`, `native_decide`, `decide +native`, `bv_decide`, `implemented_by`, `extern` ni `axiom`.
- **`verification-axes/`**, reproduction dans un dossier séparé :

| Calcul | Résultat |
|---|---|
| `diag 30 R 46 27` | identique à `out/r30R.txt` |
| `dump 30 R 40 4096` et `dump 45 R 38 4096` | identiques aux fichiers de `out/` |
| `census.sh` aux fenêtres 14 et T700 | 512 fichiers sur 512 identiques |
| `classify.py` (`window_exceeded`) | droite [30, 45, 75, 135], gauche [86, 89, 101, 149] |
| `intlift.py`, `lambda_lift.py`, `newton.py` | sortie 0 |
| `wsri_census.py` | `window_exceeded` = [30, 45, 75, 135] mod 2 et mod 3. Aucun fichier de référence n'est versionné, donc pas de comparaison possible. |

- **Expériences période 2 :**
  - `experiments/period2/reproduce.py` : « Verified 120 weights, reset weight 289 », longueurs 66 et 72 ;
  - `swap_strip.py` : largeurs 26 et 27 indépendantes ;
  - `GE2Variety.py`, avec `--start 10000` puis `--start 200000` : 158 281 motifs distincts dans chaque cas ;
  - `swap_cover.py`, régénéré dans un worktree propre : aucune différence ;
  - `experiments/west-tail/verify.sh` : axiomes standard uniquement.

## 8. Correspondance avec les PR officielles

Les numéros viennent des essais de la branche `agent-submission`, lue sans être modifiée. L'API GitHub du dépôt officiel n'est pas accessible depuis cette session. Je n'ai donc pas pu revérifier l'état de chaque PR officielle.

| PR officielle | Module(s) du fork |
|---|---|
| #676 | Rule30RecordTruncations |
| #679 | Rule30WhitePhaseComplexity (probable, non vérifié) |
| #681 | Rule30PairProjection |
| #682 | Rule30GradedRightEdge |
| #684 | Rule30RightFibonacci |
| #686 | Rule30SecondArrival |
| #687 | Rule30LateDiagonalRank |
| #689 | Rule30NewtonCoprime |
| #690 | Rule30RightRecordMaskOrder |
| #691 | Rule30RecordTruncationDyadicOnset |
| #692 | Rule30DeepPairProjection |
| #698 | Rule30GateTrapBranching |
| #699 | Rule30GE2Returns |
| #704 | Rule30AppendPairDensity |
| #705 | Rule30TruncationReset |
| #706 | Rule30PhaseNewton |
| #707 | Rule30ThirdDeparture (Söderman, première sortie) |
| #708 | Rule30DepartureClock |
| #713 | clarification d'ExitBound (Rule30ExitPhase) |
| #725 | budgets western (6 modules de `claude/happy-clarke-xhkoyg`) |
| #727 | Rule30PeriodTwoGapFamilies, Rule30PeriodTwoSwapBlocks |
| #728 | Molina, RayEntropyAndDryCollapse |
| **#693** (Trevor Cappallo) | Rule30TruncationPeriods, construit sur Rule30RecordTruncations du fork, déjà sur `main`. Rule30SparseOrderQueries donne la borne inférieure adaptative de son test creux. |
| **#743** (Trevor Cappallo) | Rule30FiniteStateTime, décalages 2-adiques à états finis. Fusionnée dans le dépôt officiel (`ffa7f7b`), **absente du fork**. Lien thématique avec le bord droit 2-adique, ThirdDeparture, GE2Returns et PhaseNewton. |

Le `main` officiel a 7 commits de plus que le fork (tip `319ab7f`). Ils n'ont pas été fusionnés, car ce n'était pas demandé.

## 9. Contributions inédites, candidates à de nouvelles PR

Aucune PR n'a été ouverte sur le dépôt officiel : il faut l'autorisation du propriétaire du fork.

| Candidat | Intérêt | Point faible à connaître |
|---|---|---|
| Rule30SparseOrderQueries | borne inférieure exacte pour le test de #693 | résultat de complexité de requêtes, pas d'avancée directe sur le problème 1 |
| Rule30InteriorPairProjection | collision adjacente intérieure, plus forte que #681 | petit module (2 théorèmes) ; à proposer comme complément de #681 |
| Rule30RightDiagonalPairRank | rang plein aux paires `(d, d+1)` | à situer par rapport à #687 (rang des diagonales tardives) |
| Rule30TwoSidedDiagonalPeriods (`matching_period_profiles`) | montre que les profils de périodes ne suffisent pas | résultat négatif : il ferme une piste, il n'en ouvre pas |
| Rule30Nersissian (U1–U6) | cadre complet Binomial–Lucas, classification U3, rigidité U6 | 3 299 lignes, une vingtaine de lemmes en double avec #676 ; à découper avant soumission |
| Rule30Prefix65542 | complexité linéaire exacte du préfixe 65 542, borne `T+p ≥ 65518`, optimale pour l'argument par préfixe | borne finie ; des résultats numériques de ce type existent peut-être déjà ailleurs, à vérifier avant soumission |
| Rule30PartialLifting (croissance) | relèvements entiers, taux du nombre d'or et de tribonacci, absence de récurrence polynomiale | les sections locales recoupent #676 ; ne proposer que les sections de croissance |
| `verification-axes/` | recensement reproductible des 256 ECA | code C et Python, hors du vérificateur Lean |

## 10. Obstacles mathématiques restants pour le problème 1

Problème 1 : le centre de Rule 30 n'est jamais périodique à partir d'un certain rang. Il reste **ouvert**.

1. **Équivalences démontrées.**
   - `Rule30ExitPhase.problem1_iff_exitBoundCore` : le problème 1 équivaut à `ExitBoundCore`, c'est-à-dire à la périodicité finale du signal d'exit dans les deux cas non triviaux.
   - Sur la phase construite par `strip`, ces signaux ne sont pas finalement périodiques. Il faut donc une contradiction dans chaque cas.
2. **Période 2**, la première période non exclue en général :
   - `Rule30SingletonPeriodTwoTarget.escape_iff` : `Escape ↔ ¬ ∃ T0, ∀ t ≥ T0, center (t+2) = center t` ;
   - `Rule30DyadicStarts.dyadic_iff` : il suffit de `∀ M, ∃ k, M ≤ 2^k ∧ Test (2^k)`. Pour H = 2^k, il faut traiter les âges A = H et A = H+1. Il faut soit un désaccord pair `N(n) ≠ E(n)`, soit un `O(n) = 1` impair dans la fenêtre `]A, A+4H]` (`Rule30NewtonEscape`).
   - `collision` ne donne qu'une paire `N(n) = E(n) = 1`, qui s'annule. `dyadic_no_collision` et `escape_of_low` restent ouverts.
3. **Voie GE2.**
   - `not_eventually_period_two_of_noSeed_GE2` demande `NoSeedGE2`, qui n'est pas démontré.
   - `exclude_by_76` demande 158 281 motifs distincts de largeur 76 **à position fixe**, après un âge B arbitraire. Les expériences trouvent ces motifs sur deux intervalles, mais cela ne prouve rien pour tout B.
   - Le `NoSeed` du modèle à trois blocs est ouvert.
   - Le budget 20 est prouvé en Lean. Le budget 21 ne l'est pas : un préfixe survit à 72 lectures, et aucun à 73, mais seulement en Python.
4. **Ce que les nouveaux résultats ne donnent pas.**
   - `matching_period_profiles` montre que les seules périodes diagonales ne peuvent pas conclure.
   - `Suffix.bound` est une borne finie.
   - La grande complexité linéaire d'une suite ne donne pas la diversité de motifs à position fixe dont GE2 a besoin.

## 11. Instructions de reprise pour un autre LLM

```sh
git clone https://github.com/seabnb-fr/Rule30PrizeKit && cd Rule30PrizeKit/lean
# toolchain : lean-toolchain (Lean 4.35.0) ; Mathlib via `lake exe cache get`
bash build_all.sh -k          # modules lourds un par un, puis `lake build Ruliology`
lake build Ruliology.CellularAutomata.<Module>   # un seul module
cd .. && lake env lean --run Check.lean Rule30Submission --claim partial --headline Rule30Submission.no_period_one
bash tests/run.sh             # tests du vérificateur
```

1. Lire d'abord §10, puis les notes retirées : `git show 15446da:REPRISE-LLM.md` et `git show a16bd18:NewtonEtape4.md`.
2. Points d'entrée Lean :
   - `#check Rule30SingletonPeriodTwoTarget.escape_iff`
   - `#check Rule30DyadicStarts.dyadic_iff`
   - `#check Rule30NewtonEscape.predictor_iff`
   - `#check Rule30ExitPhase.problem1_iff_exitBoundCore`
3. Écrire chaque nouveau résultat dans un module séparé de `lean/Ruliology/CellularAutomata/`, puis l'enregistrer :
   - une ligne dans la table « Added in the kit » de `lean/README.md` ;
   - un `import` dans `lean/Ruliology.lean` ;
   - mettre à jour le compte de modules dans `Rule30PrizeKit.lean`.
4. Interdits : `sorry`, `axiom`, `native_decide` et les hypothèses masquées. Vérifier avec `#print axioms`. Seuls `propext`, `Classical.choice` et `Quot.sound` sont admis.
5. Ne pas toucher `agent-submission`. Ne rien soumettre au dépôt officiel sans l'accord du propriétaire du fork.
6. Pistes concrètes, de la plus directe à la plus large :
   - utiliser le fait que les deux moitiés viennent de la même rangée pour forcer un `N(n) ≠ E(n)` à des échelles 2^k non bornées ;
   - certifier le budget 21 en Lean ;
   - trouver un argument de diversité à position fixe pour `exclude_by_76` ;
   - fusionner #743 (Rule30FiniteStateTime) après synchronisation avec le dépôt officiel.

## 12. Limites

- Le tag de sauvegarde n'a pas pu être poussé à cause du proxy. La branche de sauvegarde le remplace.
- `Rule30PeriodTwoPure35Exclusions` ne compile pas avec moins d'environ 15 Go de mémoire, swap compris (§7). Ce n'est pas une erreur de preuve.
- L'état des PR officielles vient des essais de `agent-submission`, sans vérification sur l'API GitHub du dépôt officiel.
- Les 7 commits officiels postérieurs et #743 ne sont pas intégrés.
