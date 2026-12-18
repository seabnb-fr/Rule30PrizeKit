# Reprise de la preuve Lean de la règle 30, période 2

**Dernière revue le 18 décembre 2026.** Branche `rule30-singleton-trace-rigidity` du fork `seabnb-fr/Rule30PrizeKit`, base du kit `0cc30b8795dc192b6c1596c8522b2276a0f2b1e1` (main amont, qui contient déjà les PR #725 et #727). La section [Reprise du 18 décembre](#reprise-du-18-décembre) décrit les deux modules ajoutés après `15446da`, la mise aux conventions du kit, le module de synthèse `Rule30PeriodTwoSynthesis` et le module `Rule30StrongEscape` sur l’hypothèse `Rule30ThreeBlockLanguage.NoSeed`. Ce document synthétise la discussion et les résultats techniques. Les noms et les hypothèses du code Lean font foi.

**La période 2 reste ouverte.** Aucun résultat de cette branche ne résout le problème 1 général. Les réductions, les exclusions de familles et les certificats finis sont démontrés. Le passage à des témoins arbitrairement tardifs pour la vraie graine manque encore.

## Commencer ici

1. Lire ce fichier, puis [la reconstruction de Newton](NewtonEtape4.md). Pour une piste fondée sur GE2, lire aussi [les bornes spatiales](GE2-Periode2.md). L’[inventaire des signatures](experiments/period2/signatures.txt) contient les sorties de Lean avec les hypothèses et axiomes. Rechercher un nom dans cet inventaire avant de réutiliser un résultat.
2. Exécuter les contrôles ci-dessous. La branche ne modifie pas le catalogue officiel. Un simple build des cibles par défaut ne suffit pas pour vérifier ces ajouts.
3. Choisir une seule des deux équivalences exactes ci-dessous. Énoncer le lemme intermédiaire en Lean avant de chercher à le prouver. Une piste suffisante plus forte peut être fausse même si le but est vrai.
4. Travailler dans un module séparé de `lean/Ruliology/CellularAutomata/`. Ajouter son nom sans extension dans [modules.txt](experiments/period2/modules.txt), puis régénérer les signatures et actualiser cette note. Conserver les quantificateurs, la phase et les conventions d’indices. Ne pas remplacer un problème ouvert par un axiome, un `sorry`, un calcul non certifié ou une prémisse passée sous silence.
5. Committer sur cette branche du fork. La branche `period-two-synthesis-v2` du fork regroupe les 29 fichiers Lean (28 modules et `Rule30Certificates/SwapCoverData`) en deux commits sur main 0cc30b8 (7164641, puis f84455d qui ajoute Rule30SwapStrip, environ 6,7 Go, et Rule30StrongEscape, environ 4,6 Go, à la liste séquentielle de `build_all.sh`), intégrés au catalogue : imports de `lean/Ruliology.lean`, lignes de `lean/README.md`, compte 875 dans `Rule30PrizeKit.lean`. Chaque module y passe `Check.lean --claim partial`. Elle ne contient ni ce document ni `experiments/`. Après chaque nouveau module, l’y reporter de la même façon. L’ancienne branche `period-two-synthesis` (base 2f87d37, avant la fusion de #725 et #727) est périmée. L’utilisatrice a levé la règle « rien avant une résolution complète » pour les résultats partiels : la branche est finalisée pour publication. Ne pas ouvrir de PR amont ni faire de soumission sans son instruction explicite.

### But exact et point d’entrée Lean

Dans le fichier suivant, les commandes sont des vérifications de types. Elles ne constituent pas une preuve du but.

```lean
import Ruliology.CellularAutomata.Rule30StrongEscape
open Ruliology.CellularAutomata
open Rule30SingletonPeriodTwoTarget Rule30NewtonEscape Rule30DyadicStarts
#check escape_iff
#check dyadic_iff
#check predictor_iff
#check collision
#check Rule30GE2Growth.west_growth_limit
#check Rule30GE2Variety.exclude_by_76
#check Rule30PeriodTwoWidth13.not_eventually_period_two_of_noSeed_GE2
#check Rule30PeriodTwoSynthesis.noSeed_chain
#check Rule30PeriodTwoSynthesis.sufficient
#check Rule30PeriodTwoSynthesis.consequences
#check Rule30StrongEscape.noSeed_iff_lifetime
#check Rule30StrongEscape.noSeed_of_dead
```

La cible est `¬ ∃ T₀, ∀ t ≥ T₀, Rule30Prize.center (t+2) = Rule30Prize.center t`. Elle exclut tout décalage 2 éventuel, constants compris. Le kit fournit `Rule30PeriodTwo.normalize` pour passer de l’hypothèse à une alternance commençant par une cellule noire. N’en déduire aucune exclusion des périodes supérieures.

### Conventions

- Une cellule noire vaut `true`. La graine originale est noire seulement au site 0. Le temps absolu est distinct des décalages relatifs. La cellule immédiatement à gauche a la position −1, la profondeur 1 dans la reconstruction et le bit 0 dans `rowNat`.
- Une lecture blanche désigne ici un instant où le **centre** est blanc. La valeur lue à droite peut être noire. Deux lectures successives sont distantes de deux ticks. Un zéro du voisin gauche à ces instants correspond à un 1 à droite sous alternance.
- `right A` provient de la vraie rangée à l’âge A. La suite `east A` de Rule30NewtonEscape est calculée en imposant ensuite l’alternance au centre. Après une rupture elle peut diverger des mesures réelles. `Rule30SwapCollapse.east` désigne quant à elle des mesures de l’orbite réelle.
- Sous les hypothèses de bord du kit, la moitié gauche évolue par `F X = (X >>> 1) ^^^ (X ||| (X <<< 1))`. La graine entière de départ est un singleton. La graine de cette demi-droite, extraite beaucoup plus tard, est finie mais son poids est inconnu.

## Deux équivalences démontrées

**Profondeurs.** [Rule30SingletonPeriodTwoTarget.lean](lean/Ruliology/CellularAutomata/Rule30SingletonPeriodTwoTarget.lean) définit `candidate A = Psi (right A)`. `Passed A` exige le centre noir et l’accord de la reconstruction avec la vraie moitié gauche aux profondeurs 1 à A incluses. Au-delà du bord A, toutes les vraies cellules sont blanches. Par `escape_iff`, le but équivaut exactement à

```text
∀ A, Passed A → ∃ d > A, candidate A d = true
```

`match_iff` traite l’accord complet. `first_escape` exige que toutes les profondeurs intermédiaires soient blanches et situe alors la première rupture au tick absolu A+d. Si A = 0, prendre d = 1.

**Échelles.** [Rule30DyadicStarts.lean](lean/Ruliology/CellularAutomata/Rule30DyadicStarts.lean) donne `dyadic_iff`. Le but équivaut à `∀ M : Nat, ∃ k : Nat, M ≤ 2^k ∧ Test (2^k)`. Pour H = 2^k, traiter **les deux** âges A = H et A = H+1. Pour chacun, soit `Passed A` échoue, soit il existe d avec A < d ≤ A+4H et `candidate A d = true`. Si le test échoue à toutes les grandes échelles, les intervalles H < t ≤ 2H assurent la périodicité sur une queue entière. Le succès à un nombre fini d’échelles reste insuffisant.

### Piste de recherche prioritaire

Pour un âge passant la comparaison, poser v = east A, Δf(t) = f(t) XOR f(t+1), N(n) = Δⁿv(0), E = evenSource v et O = oddSource v.

- [Rule30NewtonEscape.lean](lean/Ruliology/CellularAutomata/Rule30NewtonEscape.lean) démontre `candidate A (2*n+2) = N(n) XOR E(n)` et `candidate A (2*n+3) = O(n)`. La source locale est une cellule blanche avec voisin oriental noir. `causal` établit que E(n) ne dépend que des lectures d’indice < n. `prediction` transforme le bit pair en erreur d’une prédiction calculée sur le passé. `predictor_iff` inclut les deux parités.
- Pour A > 0 et A < 2H+2, `collision` donne soit une sortie dans la fenêtre du test, soit un n dans H ≤ n < 2H + ⌊A/2⌋ tel que N(n) = E(n) = 1. Les deux alternatives peuvent coexister. La preuve utilise `band`, `gap`, Δᴴv(t) = v(t) XOR v(t+H) et `jen_clock`. Une paire de 1 s’annule.
- [Rule30NewtonObstruction.lean](lean/Ruliology/CellularAutomata/Rule30NewtonObstruction.lean) prouve l’involution de Newton et la préservation dans les deux sens de la périodicité éventuelle. Si Psi R est à support fini, `cost` impose à E une complexité linéaire strictement supérieure à n/2 pour des longueurs n arbitrairement grandes après tout retrait de préfixe et toute chaîne finie **non vide** de différences à retards positifs. Le pont est `Rule30WhitePhaseComplexity.low_iff`. Deux suites complexes peuvent coïncider.

**Travail à tenter.** Exploiter que les moitiés droite et gauche viennent de la même rangée réelle. Sous échec du test, les égalités N = E et O = 0 sont imposées dans les plages dont les profondeurs sont dans ]A, A+4H]. Étudier leur compatibilité avec les transitions de l’orbite réelle aux âges voisins. Pour chaque âge retenu, un seul désaccord pair ou un seul 1 impair dans la fenêtre suffit. `dyadic_no_collision` exclurait toutes les paires de 1 dans la bande et `escape_of_low` demanderait une borne de complexité. Ces hypothèses plus fortes restent ouvertes. Ne pas les imposer à la recherche principale.

## GE2, seconde voie

Le kit fournit `Rule30PeriodTwoWidth13.lang_GE2` et `not_eventually_period_two_of_noSeed_GE2`. `NoSeedGE2` signifie `∀ X : Nat, ¬ ∀ m, GE2 (tr X) m`. C’est une condition suffisante. Les écarts de GE2 sont 2, 3, 4, 5 en paires de ticks. Les couples admissibles sont 22, 24, 25, 33, 35, 45, 52, 53 et 55. La piste des retours de 6 et 10 ticks ne couvre que les écarts 3 et 5 sans réduction supplémentaire. Aucune borne uniforme sur les basculements de préfixes arbitrairement longs à front identique n’a été obtenue dans cette discussion.

Chaque fichier ci-dessous a son propre namespace, `Ruliology.CellularAutomata.<module>`. Dans toutes ces bornes, la position spatiale est fixe, immédiatement à gauche du centre.

| Module | Résultat et portée |
|---|---|
| Rule30GE2Budget | `floor67` exige au moins 21 bits noirs sur les 67 premiers pour 34 paires GE2. `exclude20` vaut à toute largeur. `sharp` donne la graine 21058199426242086 de poids 20 pour 33 paires. `schedule` demanderait encore un certificat de profondeur finie pour chaque budget ≥ 21. |
| Rule30GE2Window | `nearby` garantit un zéro en moins de 10 ticks. `late_orbit` produit un âge B d’où part une vraie trajectoire de F satisfaisant GE2 à tout horizon. `late_windows` impose à chaque âge ultérieur un test sur 76 bits. Après d < 10 itérations, il faut un des 26 résidus du kit sur 24 bits et au moins 21 noirs sur 67 bits. |
| Rule30GE2Cover | `late_cover` produit un même B pour toutes les largeurs. Pour t ≥ B, rowNat(t) modulo 2^N appartient à `cover N`. `cover76` donne une **liste** de longueur 158 280. Des doublons éventuels ou des mots non réalisables ne gênent pas cette majoration. `exclude_of_escape` demande un mot absent à des âges non bornés, la largeur pouvant varier. |
| Rule30GE2Variety | `exclude_by_76` demande, pour chaque B, 158 281 motifs différents après B. `exclude_by_variety` autorise une largeur variable. `ge2_of_variety` vise toutes les graines pertinentes de GE2, avec une hypothèse distincte. |
| Rule30GE2Growth | `west_growth_limit` donne, sous période 2 éventuelle, un même B tel que pour toute largeur N et toute liste sans répétitions de motifs tardifs, 7^N × longueur ≤ 2890 × 8^N. Le taux logarithmique en base 2 correspondant est au plus log₂(8/7). Lean prouve l’inégalité entière. |

**Attention aux implications.** La condition sur 158 281 mots est suffisante, sans réciproque prouvée. La grande complexité linéaire d’une suite, la diversité des mots dans une même rangée à des positions variables et les périodes non bornées des diagonales ne fournissent pas directement cette diversité à position fixe. L’âge B du théorème peut être postérieur au début de la périodicité supposée. Les tests ne donnent donc aucune limite directe sur ce début.

## Résultats antérieurs conservés

Les modules de cette section sont dans [lean/Ruliology/CellularAutomata](lean/Ruliology/CellularAutomata). Voir [SingletonTraceRigidity.md](SingletonTraceRigidity.md), [SingletonSwap.md](SingletonSwap.md) et [Periode2.md](Periode2.md) pour les détails historiques. Le présent document fait foi pour l’état courant.

- **Inversion et rigidité.** Rule30GE2TraceInverse prolonge Rule30GE2Returns dans son propre namespace. `modEq_iff_traceEq` du kit relie un préfixe de trace à un résidu. `canonical_spec`, `canonical_compatible`, `finiteSeed_iff_stabilizes`, `lagWitness` et `homogeneousRunBound` donnent reconstruction, compatibilité, critère de stabilisation et bornes de répétition. Rule30SingletonTraceRigidity regroupe ses résultats dans un seul namespace. Sous alternance depuis T, à l’âge blanc A = T+2k+1, une première modification au tick relatif d ≥ A suivie d’un accord à partir de E impose un 1 reconstruit dans chaque intervalle [K,K+2E[. Aucune graine finie ne réalise cette modification. La trace d’origine ne satisfait pas l’hypothèse de différence.
- **Échelles ternaires.** Rule30SingletonScales donne `every_scale`, `fixed_phase`, `alternating`, `prediction_error`, `error_deadline`, `exceptional_blocks` et `no_tripling`. Pour une alternance et une borne m fixée, chaque intervalle [3^k,3^(k+1)[ assez tardif contient sur la phase blanche une rupture simultanée des deux voisins pour chaque retard 2d, 1 ≤ d ≤ m. L’instant témoin peut dépendre de d. Pour une période générale, `fixed_phase` a des quantificateurs plus faibles, à relire avant emploi.
- **Blocs de 98 ticks.** Rule30SwapStrip exclut deux mots d’écarts. Rule30SwapCollapse force le troisième choix à A dans la première réduction. Rule30SingletonSwapExclusion interdit toute queue faite des bandes A/B sous alternance. Rule30SwapLanguage donne une condition nécessaire `Refined`, strictement plus forte que GE2FamilyWords. Son `NoSeed` reste une hypothèse.
- **Trois blocs.** Rule30SwapCoverSound (définitions des couvertures et correction), Rule30Certificates/SwapCoverData et Rule30SwapCoverRun certifient 127 transitions, 3 149 couples de préfixes et une largeur conservée maximale de 27, avec jusqu’à trois bits supplémentaires lus. Rule30ThreeBlock et Rule30ThreeSwapTapes excluent les huit triplets A/B pour toute moitié droite pilotée. Seuls 123 bits sont imposés aux indices 6 à 132 inclus, les indices 52, 54, 101 et 103 restant libres. Rule30ThreeBlockFinite suppose l’alternance du tick relatif 0 noir au tick 266 inclus et impose une erreur au plus tard au tick 265. Rule30ThreeBlockLanguage démontre la nécessité de `Strong` et sa séparation stricte de `Refined`. `exclude_of_noSeed` suppose encore le `NoSeed` de ce module. Rien ne force tous les candidats à être des bandes A/B.
- **[PR #728 de Mateo Molina](https://github.com/WolframInstitute/Rule30PrizeKit/pull/728).** La base contient déjà Rule30RayEntropyAndDryCollapse. Rule30ResetBeforeWhite utilise `three_reset_free_tails_exact` sur trois rangées spatiales successives et traite les 32 cycles possibles de longueur 5. Rule30EditedTraceResets donne `singleton_edited_resets` en partant cette fois d’un âge **noir** A et sous A+2(t+1) ≤ d. Au moins une des rangées t, t+1, t+2 de l’inverse modifié contient arbitrairement loin les motifs de réinitialisation 0 suivi de 3k+1 uns puis de 0. Pour la vraie graine la queue est déjà blanche à tout âge fini. Le lemme indépendant [Rule30ResetTailObstruction.lean](experiments/Rule30ResetTailObstruction.lean) vérifie le cas des constantes et du motif 00111 décalé. Il reste séparé du pont général.

## Reprise du 18 décembre

Deux modules ajoutés, listés dans [modules.txt](experiments/period2/modules.txt). Aucun ne décide la période 2.

| Module | Résultat et portée |
|---|---|
| Rule30PeriodTwoWesternErrors | Repris de la branche `period-two-western-errors` (déjà vérifié, absent de main). Sous un centre de période 2 à partir de T, toute fenêtre de 10 ticks tardive contient une erreur de retard 2 dans la colonne −1 (`west_error_within_ten`). Donc `LongReturns 2` échoue (`not_longReturns_two`) et aucune limite tardive n’a de dernière erreur (`no_lastError_two`), cas p = 2 de `returns_iff_last_error` (Rule30ClockEntry, Trevor Cappallo). `kick_within_ten` est le même fait que `Rule30GE2Window.nearby`, lu sur la vraie colonne au lieu d’une graine. |
| Rule30NeighbourAges | Relie les comparaisons à des âges noirs voisins, comme le suggérait « Travail à tenter ». `agree_of_alternates` et `alternates_of_agree` : l’alternance jusqu’au tick relatif D équivaut à l’accord de `candidate` avec la vraie rangée jusqu’à la profondeur D. `east_step`, `east_shift` : deux ticks alternés décalent `east` d’un cran. `failed_test_propagates` : si A passe et `candidate A` est blanc sur ]A, A+4H], les âges A+2j, j ≤ H, passent et lisent les décalés de w = east A. `failed_test_equations` : à chacun de ces âges, `D w n j = evenSource (w décalé de j) n` et `oddSource … n = false` pour A+2j < 2n+2 et 2n+2+2j ≤ A+4H. |

**Lecture.** Sous échec du test à l’échelle H, on obtient un système d’équations en (n, j) sur une seule suite w. Ce sont des égalités de prédiction : `D w n j` contient w(j+n) avec le coefficient 1, et `evenSource` ne dépend que de w(j), …, w(j+n−1) (`causal`). Pour la vraie orbite ces équations sont cohérentes par construction. Une contradiction doit donc venir d’une propriété de w liée à la graine, par exemple au bord gauche, et pas de la seule compatibilité entre âges.

**Pistes testées sans succès, hors Lean.** À ne pas refaire sans idée nouvelle.

- *Moitié droite pilotée.* La vraie moitié droite à T = 50, 100, 200, 400, pilotée par un centre alterné pendant 20 000 ticks, garde une colonne 1 non périodique (densité ≈ 0,41). Le théorème de Jen ne s’applique donc pas par ce côté.
- *Contrainte poussée vers la gauche.* Sous la demi-ligne à mur nul, la contrainte « trace noire aux ticks impairs » se transporte exactement : colonnes 0 et 1 jamais blanches ensemble, colonne 2 constante par paires, colonne 3 avec c3(2i) = c3(2i−3) ∧ c3(2i−1). La fenêtre de la contrainte grossit ensuite (environ 9 cellules à la colonne 7, au moins 24 à la colonne 12). Aucun certificat de largeur bornée n’apparaît.
- *Bord du motif réel.* Près du bord gauche de la graine réelle, les diagonales sont périodiques (observé jusqu’au temps 1 500 : périodes 1, 1, 1, 2, 1, 2, 2, 1, 4, puis 4 et 2, puis 8 vers la profondeur 29 ; non démontré au-delà du kit). Elles ne servent pas : la cellule (t, −t+i), à distance i du bord, ne voit le centre qu’aux temps s ≤ i (cône de lumière). Elle ignore donc si le centre alterne plus tard. Avec `Rule30Realization.seed_perturbation` (le bord lointain n’agit que par la blancheur au-delà du bord) et `Rule30Realization.barrier` (permutativité à gauche, bord et théorème de Jen ne suffisent pas pour les règles 90, 150 et 210), une preuve pour la graine réelle doit porter sur la région centrale, avec le `or` propre à la règle 30 et la finitude des deux moitiés. Raisonnement non formalisé.
- *Pilote cohérent.* La colonne centrale réelle est l’unique suite c telle que les deux demi-lignes vides pilotées par c restent cohérentes avec c (`Rule30Realization.column_realizable_unique`). Exclure la période 2 revient à montrer qu’aucun pilote p·(10)^∞ n’est cohérent à tout temps ; quantifier sur tous les préfixes p ne perd rien, la cohérence sur [0, |p|[ forçant p à être le vrai préfixe. C’est équivalent au but, pas plus facile. Non formalisé.
- *Survie des graines.* Recherche exhaustive en C (GE2 et les 30 mots) : aucune graine de largeur W ≤ 160 ne survit, et toutes meurent avant le tick ≈ 1,15·W (W = 160 : 4 961 675 candidates au tick W, dernière mort au tick 184). Calcul non certifié.

### Mise aux conventions du kit

Le guide du kit (« Contributing a partial result ») demande un namespace `Ruliology.CellularAutomata.Rule30<Nom>` par module, la forme `module` et les données de certificat dans `Rule30Certificates/`. Les énoncés et les preuves sont inchangés. Seuls les noms complets ont changé :

| Module | Ancien namespace | Nouveau namespace |
|---|---|---|
| Rule30DyadicStarts, Rule30NewtonObstruction | Rule30NewtonEscape | le nom du module |
| Rule30GE2Window, Rule30GE2Cover, Rule30GE2Variety, Rule30GE2Growth | Rule30GE2Budget | le nom du module |
| Rule30GE2TraceInverse | Rule30GE2Returns | Rule30GE2TraceInverse |
| Rule30SwapCoverSound, Rule30SwapCoverRun | Rule30SwapCover | le nom du module |
| Rule30SwapCoverData | Rule30SwapCover | fichier déplacé en `Rule30Certificates/SwapCoverData.lean`, namespace Rule30SwapCoverData |
| Rule30SwapCover | Rule30SwapCover | module supprimé, fusionné dans Rule30SwapCoverSound : `Cover`, `want`, `hit`, `tick`, `advance` et `valid` deviennent `Rule30SwapCoverSound.*`. `Check.lean` refusait ce module de définitions seules, qui n’importe pas `Rule30Prize` |
| Rule30SingletonTraceRigidity | `Rule30FiniteEditSyndetic` et `Rule30SingletonTraceRigidity`, hors du kit, fichier non `module` | un seul namespace Ruliology.CellularAutomata.Rule30SingletonTraceRigidity, forme `module` |

Les lignes `#print axioms` en fin de fichier sont retirées : `verify.py` fait l’audit. Docstrings ajoutées à Rule30GE2Budget, Rule30GE2Cover et Rule30GE2TraceInverse. `experiments/swap_cover.py` écrit les nouveaux chemins ; il reproduit à l’identique les deux fichiers générés. Après régénération, les 553 blocs de `signatures.txt` (énoncés et axiomes) sont identiques aux précédents, aux noms de namespace et aux retours à la ligne près.

### Synthèse en un module

[Rule30PeriodTwoSynthesis](lean/Ruliology/CellularAutomata/Rule30PeriodTwoSynthesis.lean) combine les résultats sans rien redémontrer. `PeriodTwo` désigne `∃ T₀, ∀ t ≥ T₀, center (t+2) = center t`.

| Théorème | Contenu |
|---|---|
| `equivalent_forms` | `¬ PeriodTwo` ⇔ `Escape` ⇔ test dyadique ⇔ condition du prédicteur de Newton. |
| `language_chain` | `Strong ⊂ Refined ⊂ GE2FamilyWords ⊂ GE2ThirtyWords`, chaque inclusion stricte. |
| `noSeed_chain` | `NoSeedGE2 → NoSeedGE2ThirtyWords → NoSeedGE2FamilyWords → SwapLanguage.NoSeed → ThreeBlockLanguage.NoSeed → ¬ PeriodTwo`. L’hypothèse la plus faible du catalogue est donc `Rule30ThreeBlockLanguage.NoSeed`. |
| `sufficient` | Sept conditions suffisantes : NoSeed à trois blocs, recherche GE2 à chaque budget, un mot tardif hors de `cover`, un échec de `Window`, 158 281 mots de largeur 76, faible complexité des sources paires, absence de collision dyadique. |
| `consequences` | Sous `PeriodTwo`, simultanément : `late_cover`, `late_windows`, `west_growth_limit`, `¬ LongReturns 2`, et pour un âge d’alternance T : erreur de retard 2 dans toute fenêtre tardive de 10 ticks, pas de queue en blocs de 98 ticks, langage `Strong` aux départs blancs tardifs, échecs aux échelles ternaires, pas de triplement 98-périodique, rigidité des traces éditées, reset parmi trois rangées pour une édition depuis un âge noir. |

Pour attaquer la période 2, viser une des sept conditions de `sufficient`. La plus faible côté langages est `Rule30ThreeBlockLanguage.NoSeed`.

### Vers `NoSeed` à trois blocs

[Rule30StrongEscape](lean/Ruliology/CellularAutomata/Rule30StrongEscape.lean) attaque l’hypothèse la plus faible de `noSeed_chain`, `Rule30ThreeBlockLanguage.NoSeed`, c’est-à-dire `∀ X, ¬ ∀ m, Strong (tr X) m`. Elle n’est pas démontrée. Sa force est celle du cœur ouvert de la période 2.

| Théorème | Contenu |
|---|---|
| `strong_local`, `strong_down` | `Strong` à l’horizon m ne lit que les 2m premiers bits de la trace et passe aux horizons plus courts. |
| `noSeed_iff_uniform`, `noSeed_iff_lifetime`, `noSeed_iff_mass` | Par `Rule30SparseEscape` : `NoSeed` ⇔ fuite uniforme à chaque poids borné ⇔ durée de vie bornée par une fonction du poids ⇔ fonction de masse. |
| `noSeed_of_ge2`, `noSeed_of_massFloorGE2`, `noSeed_of_conjS4GE2` | `NoSeedGE2` donne `NoSeed`, donc aussi tout plancher de masse linéaire de pente positive sur GE2, en particulier `ConjS4GE2` (ouvert) : 2m + 2 ≤ 4 · poids. |
| `table_dead`, `table_slope`, `conjS4GE2_upto` | Le noyau exécute `Rule30GE2Budget.dead n 1 0 10 k` pour chaque poids k ≤ K = 24 à la première profondeur n qui ferme. D’où `ConjS4GE2` pour toute graine d’au plus 24 cellules noires parmi ses 2m premiers bits. `Rule30GE2Budget.floor67` s’arrêtait au poids 20. |
| `escape_upto` | Les 25 premiers cas de la fuite uniforme pour `Strong`. |
| `noSeed_of_dead` | Il reste exactement à montrer que la même recherche ferme à une profondeur finie pour chaque poids k > 24. |

**Loi de survie mesurée.** Première profondeur n_k telle que `dead n_k 1 0 10 k = true`. Une graine de poids k au plus survit à GE2 sur au plus n_k lectures.

| k | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| n_k | 1 | 2 | 5 | 9 | 14 | 17 | 18 | 22 | 23 | 34 | 36 | 40 | 43 | 44 | 45 | 47 | 55 | 58 |

| k | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| n_k | 63 | 64 | 66 | 72 | 76 | 79 | 80 | 85 | 89 | 93 | 97 | 100 | 101 | 105 | 111 | 113 | 118 | 121 |

Les valeurs k ≤ 24 sont certifiées par le noyau (`table_dead`). Les valeurs 25 à 35 viennent de l’interpréteur Lean (`#eval`) et ne sont pas certifiées. `ConjS4GE2` tient sur toute la plage. Elle est atteinte aux poids 1, 4 et 9. Entre k = 20 et k = 35, la pente vaut (121 − 66)/15 ≈ 3,67 lectures par cellule noire, sous la pente 4 demandée.

**Coût.** Le temps de l’interpréteur croît d’environ 1,4 fois par poids (40 s pour k = 35). La mémoire du noyau croît d’environ 1 Go par poids : 2,6 Go pour k = 22, 3,4 Go pour 23, 4,4 Go pour 24. Le build du module culmine à 4,6 Go et `Check.lean` à 5,4 Go. Ne rien lancer de lourd en parallèle : deux builds du catalogue ont perdu des modules par manque de mémoire. Cette méthode, poids par poids, ne peut pas atteindre tous les poids. Il faut un argument uniforme en k : soit une pente linéaire (`noSeed_of_massFloorGE2`), soit une terminaison de `dead` à chaque budget.

## Reproduire et vérifier

Depuis la racine, avec Python ≥ 3.10, Lean et Lake 4.35.0 dans le PATH. La liste explicite de modules permet de travailler même depuis une archive sans historique Git.

```sh
git status -sb
python3 experiments/period2/verify.py --report /tmp/period2-signatures.txt
diff -u experiments/period2/signatures.txt /tmp/period2-signatures.txt
python3 experiments/period2/reproduce.py
python3 experiments/swap_strip.py
python3 GE2Variety.py --start 10000
python3 GE2Variety.py --start 200000
```

Ajouter `--fresh` à verify.py pour réélaborer chaque source après le build. Le script s’appuie sur les déclarations publiques écrites en début de ligne dans les modules listés, et lit les namespaces imbriqués. En cas de changement de style, adapter son extraction. Pour régénérer la table des trois blocs, utiliser `python3 experiments/swap_cover.py` dans une copie propre, puis vérifier le diff des deux fichiers générés. Cette commande les réécrit.

**Revue effectuée.** Après Rule30StrongEscape et la fusion de Rule30SwapCover : 29 cibles, audit de 293 théorèmes publics dans les modules et de 6 dans le fichier autonome, axiomes standards seulement. Les blocs précédents de `signatures.txt` sont inchangés au renommage `Rule30SwapCover.` → `Rule30SwapCoverSound.` près, et 18 blocs sont nouveaux. `experiments/swap_cover.py` reproduit toujours à l’identique les deux fichiers générés. `Check.lean --claim partial` passe sur chacun des 28 modules de `period-two-synthesis-v2`, avec les titres de leur ligne du README. Après le module de synthèse : 29 cibles, audit de 275 théorèmes publics dans les modules et de 6 dans le fichier autonome ; les 553 blocs précédents de `signatures.txt` sont inchangés, 10 blocs nouveaux. `Check.lean --claim partial` sur Rule30PeriodTwoSynthesis : verdict pass, 5 titres. Après la reprise du 18 décembre : 28 cibles, audit de 270 théorèmes publics dans les modules et de 6 dans le fichier autonome, signatures régénérées. `verify.py` lit désormais les namespaces imbriqués (cas de Rule30PeriodTwoWesternErrors). Revue précédente : 67 tâches Lake pour les 26 cibles ajoutées et leurs dépendances. Réélaboration séparée des 26 sources et du fichier autonome. L’audit de 249 théorèmes publics dans les modules et de 6 dans le fichier autonome ne rencontre que propext, Classical.choice et Quot.sound, ou aucun axiome. Les 249 incluent les vérifications répétitives du certificat. Il ne s’agit pas de 249 découvertes indépendantes ni d’une validation officielle du prix. Les tables régénérées des trois blocs sont identiques. Les projections à 26 et 27 colonnes reproduisent [le tableau historique](SingletonSwap.md). Les 76 lignes de comptage GE2 et les 120 poids ont été recalculés séparément.

**Expériences Python uniquement.** Les intervalles inclusifs [10 000,168 280] et [200 000,358 280] donnent chacun 158 281 motifs distincts de largeur 76. Pour le budget 20, les deux derniers préfixes à 66 lectures valent 21058199426242086 et 27994564405653553430. Pour 21, un préfixe survit à 72 lectures, 11538894074052755734, et aucun à 73. Pour 20, la borne d’exclusion et un témoin ont aussi une preuve Lean. Les bornes d’exclusion jusqu’au poids 24 sont désormais certifiées (`Rule30StrongEscape.table_dead`). Le témoin à 72 lectures et le dénombrement exact des survivants à 66 ne sont pas certifiés ici.

### Historique à conserver

| Révision | Contenu |
|---|---|
| 27fc5a0 | Patch initial sur gap-families. Le fichier de rigidité est identique. Le contenu mathématique de l’ancien GE2TraceInverse est réparti entre GE2Returns du kit et le module complémentaire. Ce hash historique ne fait pas partie de la nouvelle ascendance. |
| d4d5344 | Portage sur 0cc30b8 et échelles. Les trois sources sont identiques au patch historique e1b2ea9. |
| de251fd | Exclusion des suites de blocs de 98 ticks. |
| 89448c7 | Trois blocs, lien #728 et cible exacte. |
| 44ab4eb | Newton, complexité et critère dyadique. |
| 72e0eb8 | Budget GE2, fenêtres, listes et croissance. |
| 15446da | Documentation et audit. Mêmes contenus que 8273e37, auteur réécrit. |
| 1d11366 | WesternErrors et NeighbourAges, voir la reprise du 18 décembre. |
| 3da8040 | Conventions du catalogue, voir « Mise aux conventions du kit ». |
| 13e286f | Module de synthèse Rule30PeriodTwoSynthesis. |
| 0149e47 | Docstring autonome de SwapCoverData et branche `period-two-synthesis-v2`. |
| 530301b | Rule30StrongEscape : réductions de `NoSeed` et `ConjS4GE2` certifiée jusqu’au poids 24. Rule30SwapCover fusionné dans Rule30SwapCoverSound. Branche `period-two-synthesis-v2` refaite (7164641). |
| 9c5913d | Voie de la graine réelle : bord gelé et pilote cohérent, notes sans résultat Lean. |
| suivant | Docstring de `Rule30StrongEscape.table` précisée ; branche de synthèse finalisée (f84455d). |

Les anciens patchs cumulatifs se recouvrent. Ne pas les appliquer sur cette branche. Pour reprendre, utiliser directement le dépôt fourni ou appliquer le dernier patch cumulatif une seule fois à la base indiquée. La documentation et les scripts de reprise sont dans le commit suivant 72e0eb8.
