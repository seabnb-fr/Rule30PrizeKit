# Règle 30 · Comment fermer le cas de la période 2

**État du 18 décembre 2026.** La graine est une seule cellule noire. On cherche à exclure tout âge à partir duquel le centre se répète avec un décalage de deux ticks. Lean vérifie l’exclusion de trois blocs et la réduction exacte ci-dessous. Le lemme `Escape` reste ouvert.

## 1. Le résultat fini est uniforme

Un bloc contient 49 lectures du voisin droit aux instants où le centre est blanc, soit 98 ticks. A commence par les écarts 3 et 5, B par 5 et 3. La suite commune des écarts est 3, 5, 5, 5, 5, 3, 5, 5, 5. Les écarts mesurent le temps entre deux lectures noires, en unités de deux ticks.

Les huit triplets de AAA à BBB sont impossibles. Le théorème `Rule30ThreeBlock.no_three` accepte même des valeurs indépendantes aux indices 3 et 5 de chaque bloc. Il vaut pour toute demi-rangée droite, finie ou infinie, pilotée par un centre alternant. Le certificat vérifie seulement les indices 6 à 132 inclus en comptant depuis zéro. Les indices 52, 54, 101 et 103 y sont libres. Il reste 123 lectures imposées sur les 147 du triplet.

Pour la vraie graine, `finite_mismatch` suppose seulement une alternance du tick relatif 0, noir, au tick 266 inclus. La règle locale donne le complément du voisin gauche aux instants blancs. Un désaccord avec le motif commun survient au plus tard au tick relatif 265. La suite ultérieure du centre est libre.

Le théorème `Rule30ThreeBlockLanguage.strict` donne un exemple qui sépare les deux critères. La suite entièrement composée de blocs A satisfait `Refined` à tout horizon. Le nouveau critère `Strong` exclut tous les choix dès l’horizon de 133 lectures. Un énoncé `NoSeed` pour ce critère suffirait à exclure la période 2. Il reste à démontrer et pourrait être plus difficile que la cible exacte ci-dessous.

### Comment vérifier le calcul

Un couple (k,x) désigne toutes les rangées dont les k premières cellules à droite sont les bits de x. Le premier ensemble couvre les 1 024 possibilités de largeur 10. Quand une lecture est compatible, le vérificateur teste les huit prolongements par trois bits. Deux applications de la règle suffisent alors à déterminer les k+1 premiers bits suivants. Chaque résultat doit appartenir à l’ensemble suivant. Le dernier ensemble est vide.

Les 127 transitions utilisent 3 149 couples au total. Les préfixes conservés atteignent 27 bits. Le vérificateur peut lire trois bits supplémentaires pour valider un prolongement. Python choisit les ensembles et le noyau Lean vérifie chaque inclusion par `decide +kernel`. Le résultat ne dépend pas de la correction du générateur.

## 2. La cible exacte pour la graine originale

Le module `Rule30SingletonPeriodTwoTarget` démontre `escape_iff`. Voici son contenu.

1. Prendre un âge T avec centre noir. Toute période 2 éventuelle permet de choisir cette phase grâce à `Rule30PeriodTwo.normalize`.
2. Garder la moitié droite réelle R_T à cet âge. Lui imposer un centre alternant et lire les valeurs u aux instants blancs. La règle force le voisin gauche à être noir aux instants noirs et égal au complément de u aux instants blancs. L’inversion vers la gauche reconstruit alors une unique demi-rangée candidate C_T = Ψ(R_T), aux profondeurs strictement positives.
3. Comparer C_T à la vraie rangée aux profondeurs 1 à T incluses. Un désaccord suffit à écarter T. Le prédicat `Passed T` retient exactement les âges noirs qui passent ce test.
4. **Lemme manquant.** Pour tout T qui passe le test, démontrer qu’il existe une profondeur d strictement supérieure à T telle que C_T(d) soit noire. Un seul bit suffit. Il n’est pas nécessaire de prouver que C_T possède une infinité de bits noirs pour toute demi-rangée droite arbitraire.
5. Le vrai bord gauche est à la profondeur T. Au-delà, tout est blanc. Si d est la première profondeur noire après T, `first_escape` prouve que le centre suit l’alternance jusqu’au tick T+d−1 et la rompt au tick T+d. En l’absence d’un tel d, la rangée candidate coïnciderait partout avec la vraie moitié gauche et l’alternance serait éternelle.

### Prochaine recherche

Travailler sur les seuls âges qui passent le test. La formulation `reconstruction_iff` exprime le bit recherché à partir de la reconstruction de la trace forcée. À profondeur d, les d premières valeurs de cette trace suffisent par `recon_local`. Une piste consiste à supposer tous les bits au-delà de T blancs puis à utiliser les contraintes de la moitié droite sur ces préfixes pour obtenir une contradiction. Le certificat des trois blocs traite une seule famille. Il faudrait prouver que tout candidat restant viole une contrainte vérifiée, ou trouver un invariant qui force directement le bit noir. Une borne finie uniforme sur d n’est pas fournie.

## 3. Ce que la PR #728 ajoute

Le module de [Mateo Molina, PR #728](https://github.com/WolframInstitute/Rule30PrizeKit/pull/728) est présent dans la base utilisée. Son théorème porte sur trois rangées spatiales successives. Si, suffisamment loin à gauche, elles évitent les mots 0 suivi de 3k+1 uns puis de 0, la première queue est finalement constante ou de période 5.

Le module `Rule30ResetBeforeWhite` utilise directement cette conclusion. Sur les 32 mots cycliques de longueur 5, si la deuxième image est blanche, la première l’est déjà. Ainsi, si la queue est encore non blanche à t+1 mais devient blanche à un âge ultérieur E, au moins une des rangées t, t+1, t+2 contient de tels mots arbitrairement loin à gauche.

`singleton_edited_resets` en déduit une contrainte pour une trace modifiée. À partir d’un âge noir A sous alternance, si la première modification a lieu au tick relatif d et si la trace rejoint ensuite la vraie trace, la conclusion vaut pour tout t avec A+2(t+1) ≤ d. Elle porte sur la reconstruction modifiée. Pour la vraie graine, à tout âge fini la queue est déjà blanche. La condition de non-blancheur ne peut donc pas servir directement à exclure la vraie orbite.

## 4. Reproduction

Base du kit `0cc30b8795dc192b6c1596c8522b2276a0f2b1e1`, Lean 4.35.0. Appliquer le patch cumulatif sur cette base sans les deux anciens patchs. Les fichiers de certificat sont inclus. Leur régénération par `python3 experiments/swap_cover.py` est facultative.

```sh
cd lean
LEAN_NUM_THREADS=1 lake build \
  Ruliology.CellularAutomata.Rule30ThreeBlockLanguage \
  Ruliology.CellularAutomata.Rule30EditedTraceResets \
  Ruliology.CellularAutomata.Rule30SingletonPeriodTwoTarget \
  Ruliology.CellularAutomata.Rule30SingletonTraceRigidity
```

Le contrôle central indépendant du reste de la branche se lance avec `lake build Ruliology.CellularAutomata.Rule30ThreeBlockFinite` dans le même répertoire. Les résultats utilisent les axiomes standard de Lean. Aucune soumission publique n’a été effectuée.
