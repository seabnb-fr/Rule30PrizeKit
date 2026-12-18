# Règle 30 : dossier de recherche, GE2 et période 2

**État du 18 décembre 2026.** Les quatre nouveaux fichiers Lean de ce
dossier formalisent la reconstruction des queues occidentales. La branche
reprend les preuves déjà présentes au commit de base
[4dd4286](https://github.com/seabnb-fr/Rule30PrizeKit/commit/4dd4286b408b400a1898976f8e932be6838600a0).
Ce n’est ni une preuve de l’exclusion de la période 2, ni une solution du
problème 1. Les pistes ouvertes ci-dessous sont de la documentation, pas des
hypothèses ajoutées à Lean.

## Prochain verrou : contraindre la trace originale

Le test le plus direct part de la vraie rangée à un âge noir A. Reconstruire
la gauche en pilotant la droite avec l’alternance supposée. Si les A premiers
bits reconstruits coïncident avec la gauche réelle, il faut trouver **un
noir à profondeur strictement supérieure à A**. Tous les bits réels y sont
blancs. C’est le critère exact `escape_iff` de
[Rule30SingletonPeriodTwoTarget.lean](../../lean/Ruliology/CellularAutomata/Rule30SingletonPeriodTwoTarget.lean).
Un bit noir produit uniquement en retouchant la trace ne constitue pas un
témoin pour la trace originale.

## 1. Nouvelles preuves Lean : l’inverse tout à gauche

Ici les indices croissent vers l’ouest. Un « reset » est un mot
`0 1^(3k+1) 0` pour k ≥ 0. Un « antécédent unique comme queue » signifie
que deux reconstructions quelconques d’un même suffixe finissent par
coïncider, sans exiger d’égalité près du point de départ.

| Fichier | Théorème ou mécanisme |
| --- | --- |
| [Rule30WestPeriodLift.lean](Rule30WestPeriodLift.lean) | Un mot mixte périodique contient 01. Le passage par 01 ramène les quatre états inverses à deux ; une étape arrière peut donc au plus doubler une période disponible. |
| [Rule30WestPeriodThree.lean](Rule30WestPeriodThree.lean) | Si la queue blanchit pour la première fois au temps E+2, elle était noire un pas avant et non constante de période 3 deux pas avant. Le facteur 3 est obligatoire dans toute période spatiale de la queue initiale. |
| [Rule30WestPeriodSpacing.lean](Rule30WestPeriodSpacing.lean) | Un doublement contraint un motif 010 et empêche le doublement suivant. La plus petite période spatiale p vérifie 3 ∣ p ∣ 3·2^⌊E/2⌋. |
| [Rule30WestResetUnique.lean](Rule30WestResetUnique.lean) | Un reset et un bit supplémentaire synchronisent l’inverse. Pour une sortie qui a des zéros arbitrairement loin, `reset_unique_iff` caractérise exactement l’unicité comme queue par les resets arbitrairement loin. Sans eux, les deux branches explicites ne fusionnent jamais. |

Les modules contrôlent des **périodes spatiales**, et non la période
temporelle du centre ni celle d’une bande suivie dans le repère du front.

### Lien vérifié avec la PR #728

[La PR #728 de Mateo Molina](https://github.com/WolframInstitute/Rule30PrizeKit/pull/728)
classifie les queues sans resets de trois rangées successives. La branche de
base contient déjà le raccord
[`singleton_edited_resets`](../../lean/Ruliology/CellularAutomata/Rule30EditedTraceResets.lean) :
dans sa plage d’âges, au moins une des trois rangées d’une reconstruction
**éditée** a des resets arbitrairement loin. Le théorème d’unicité dit ce
qu’un tel reset apporte lors de la remontée. Il ne garantit pas de noir hors
du support pour l’orbite originale. Une contrainte sur les choix d’inversion
d’une trace retouchée est utile, mais secondaire tant qu’elle reste
conditionnée à une retouche.

## 2. Ce que la branche de base fournit déjà

- **Échanges de 98 ticks et certificat à 27 colonnes.**
  Un échange remplace `(3,5) ++ S` par `(5,3) ++ S`, ou l’inverse,
  avec `S = (3,5,5,5,5,3,5,5,5)`. Un écart g code un zéro et
  2g−1 uns. Les deux blocs ont même durée et diffèrent aux offsets 6 et
  10 (origine zéro). Les exclusions de mots de la version historique de
  [#725](https://github.com/WolframInstitute/Rule30PrizeKit/pull/725)
  ne forçaient pas à elles seules la disparition de ces échanges. Les
  témoins de [#727](https://github.com/WolframInstitute/Rule30PrizeKit/pull/727)
  montrent qu’un échange initial peut s’effacer et que deux états peuvent
  coalescer au tick 11. Le nouveau certificat de la branche de base
  [exclut les huit triplets A/B](../../lean/Ruliology/CellularAutomata/Rule30ThreeBlock.lean)
  en exploitant la droite pilotée. Il ne dit pas que tous les mots GE2
  contiennent un tel triplet. Voir aussi
  [le test fini](../../lean/Ruliology/CellularAutomata/Rule30ThreeBlockFinite.lean)
  et [le langage raffiné](../../lean/Ruliology/CellularAutomata/Rule30ThreeBlockLanguage.lean).
- **GE2, contraintes complètes vs sous-cas.** Les écarts sont 2, 3, 4, 5
  en paires de ticks ; les retours de 6 et 10 ne couvrent que 3 et 5.
  [Le pont du kit](../../lean/Ruliology/CellularAutomata/Rule30PeriodTwoWidth13.lean)
  réduit la période 2 à la non-réalisabilité d’une trace GE2 infinie par une
  graine finie. [L’inverse](../../lean/Ruliology/CellularAutomata/Rule30GE2TraceInverse.lean)
  ramène cette non-réalisabilité à la non-stabilisation des graines
  reconstruites ; il donne aussi des bornes sur les répétitions. Une borne
  qui dépend de l’âge n’exclut pas les suites infinies apériodiques.
  Quand les durées divergent après un accord de préfixe, il faut expliquer
  le basculement des bits intérieurs, pas supposer que le front le prédit :
  une bande de largeur fixe peut masquer l’écart.
- **Édition tardive.**
  [La rigidité singleton](../../lean/Ruliology/CellularAutomata/Rule30SingletonTraceRigidity.lean)
  impose des noirs arbitrairement loin si une première modification est
  faite assez tard et que les traces se rejoignent ensuite. Une édition
  tardive peut donc s’effacer localement sans pouvoir être remontée à une
  graine finie. Cela ne contredit pas l’effacement d’un échange **initial**.
- **Variété occidentale.** [La borne GE2](../../lean/Ruliology/CellularAutomata/Rule30GE2Growth.lean)
  donne un même seuil B sous alternance, avec au plus 158 280 mots de
  longueur 76 lus immédiatement à gauche du centre après B, et une
  majoration générale `7^N · P(B,N) ≤ 2890 · 8^N`. Trouver 158 281
  mots différents de largeur 76 après **tout** seuil donnerait une
  contradiction. Les comptages finis ne fournissent pas ce quantificateur.
  Autre cible, issue de [#719 de Gareth Herbert](https://github.com/WolframInstitute/Rule30PrizeKit/pull/719)
  et du [budget de prolongations](../../lean/Ruliology/CellularAutomata/Rule30WesternForkBudget.lean) :
  au-delà de tout seuil, trouver un même préfixe admissible avec 17
  prolongations distinctes de six bits. La diversité le long d’une rangée
  n’est pas la variété temporelle à position fixée.
- **Newton et horloges.** [Rule30NewtonEscape.lean](../../lean/Ruliology/CellularAutomata/Rule30NewtonEscape.lean)
  sépare les bits pairs en différence de Newton XOR source causale, et les
  bits impairs en une seconde source. Un désaccord pair ou un 1 impair hors
  du bord suffit. Deux 1 pairs peuvent s’annuler : on ne peut pas traiter
  le terme de Newton seul. [Le test dyadique](../../lean/Ruliology/CellularAutomata/Rule30DyadicStarts.lean)
  demande des échelles H = 2^k non bornées, en traitant les deux départs H
  et H+1. Söderman ([article](https://doi.org/10.5281/zenodo.25199385))
  et la décimation par classes de phase donnent des outils, mais une phase
  imposée peut masquer un témoin. Il faut relier les deux sources à la
  **même rangée réelle** et conserver les phases autorisées.

## 3. Pistes qui méritent un lemme, dans l’ordre

1. **Raccorder Newton au singleton aux deux âges voisins.** Sur les
   profondeurs hors du bord exigées par le test dyadique, déduire une
   incompatibilité entre égalité des deux contributions paires et
   annulation des sources impaires. Comparer les sources pour A et A+1
   par la vraie transition, et non par deux droites indépendantes.
2. **Alternative GE2 : joindre le front à l’intérieur.** Utiliser les bits
   et impulsions transmis à la coupure dans l’inverse, puis chercher une
   obstruction qui dépende de la largeur de la graine mais pas de l’âge.
   Tester toute borne contre la coalescence du premier échange et les
   chemins apériodiques qui passent les seuls tests de langage. Ne pas
   généraliser le certificat A/B à tous les écarts.
3. **Si la période 2 tombe, traiter le problème 1 séparément.** Reprendre
   [la complexité sur phase blanche](../../lean/Ruliology/CellularAutomata/Rule30WhitePhaseComplexity.lean)
   à période candidate P quelconque. Il faut un témoin sur une phase
   compatible avec la dynamique réelle, ou une contradiction avec la
   complexité imposée aux deux voisins. Ni l’apériodicité des diagonales,
   ni l’argument de soliton sur fond blanc ne forcent seuls un désaccord au
   centre. Côté propagation, une différence au bord gauche du cône atteint
   le centre si le reste du cône coïncide ; l’existence de ce couple de
   rangées est à démontrer. La question de fréquence du problème 2 est
   distincte.

## Vérification

Depuis la racine, avec **Lean 4.35.0** dans le PATH :

```sh
sh experiments/west-tail/verify.sh
```

Le script compile les quatre sources et affiche les axiomes des énoncés
principaux. Les résultats hérités ne sont pas recompilés par ce script ;
leur inventaire est [ici](../period2/modules.txt), avec le
[vérificateur dédié](../period2/verify.py). Ce dossier est autonome et ne
modifie pas le catalogue officiel.
