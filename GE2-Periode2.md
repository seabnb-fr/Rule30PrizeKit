# Règle 30 · GE2 et période 2

**État du 18 décembre 2026.** Les bornes et les implications sont démontrées dans Lean 4.35.0. La non-périodicité de décalage 2 reste ouverte. Les preuves portent sur les quatre écarts de GE2 et les neuf couples permis. Elles ne supposent aucune réduction aux seuls retours à 6 et 10 ticks.

## Une contrainte sur la vraie graine

Pour chaque âge t, lire les N cellules immédiatement à gauche du centre, en commençant par la cellule −1. L’entier qui les code est rowNat(t) modulo 2^N, bit de poids faible en premier. Noter P(B,N) le nombre de mots différents observés à cette position fixe pour t ≥ B.

Sous l’hypothèse d’une période 2 éventuelle, il existe **un même B pour toutes les largeurs** tel que

- P(B,76) ≤ 158 280.
- Pour chaque N, 7^N P(B,N) ≤ 2 890 × 8^N.

Dans Lean, ces inégalités portent sur toute liste sans répétitions de motifs effectivement observés après B. Il suffit de prendre la liste de tous les motifs observés, qui est finie pour N fixé. Les constantes proviennent d'une liste de couverture. Leur optimalité n'est pas affirmée.

### Pourquoi

1. La normalisation du kit donne une alternance. Le théorème lang_GE2 et la non-constance du voisin gauche fournissent un âge B où commence une trace GE2 infinie. La moitié gauche réelle évolue alors par F, la règle à bord blanc. Voir late_orbit.
2. À chaque âge ultérieur, la première lecture blanche du voisin gauche arrive après d ticks avec 0 ≤ d < 10. On repart de cette lecture, ce qui conserve GE2. Les d premières lectures sont noires.
3. En partant du blanc, le programme énumère les suites autorisées par les transitions de l’automate et la contrainte des instants impairs. La bijection trace–résidu du kit reconstruit les N bits de départ. Le théorème late_cover donne une seule liste par largeur valable pour toutes les rangées tardives.
4. Le noyau vérifie les deux phases et les 60 états de chaque ligne de la table de dénombrement. Pour N = 76, les dix contributions sont 25 090, 25 090, 19 235, 19 235, 14 780, 14 780, 11 329, 11 329, 8 706 et 8 706. Leur somme vaut 158 280.
5. Pour traiter toutes les largeurs, un poids entier positif W est attribué à chaque état et phase. Sept fois la somme des poids des successeurs admissibles est au plus huit fois le poids courant. Le noyau vérifie chaque inégalité. Par induction, le nombre de continuations de longueur n à partir de la réinitialisation est au plus 289 × (8/7)^n. Les dix départs donnent la borne globale.

Le taux de croissance logarithmique en base 2 des motifs tardifs est donc au plus log₂(8/7), soit environ 0,19265 bit par cellule, sous l’hypothèse de période 2. Cette interprétation asymptotique découle de la borne entière. La formalisation utilise uniquement des entiers.

## Résultat pour les graines de faible poids

Le théorème floor67 dit que GE2 sur 34 paires exige au moins 21 bits noirs parmi les 67 premiers bits de la graine gauche, quelle que soit sa largeur. Le certificat vérifie les lectures 0 à 66. Les deux branches de recherche ajoutent un bit à la fois et abandonnent les préfixes refusés par l’automate ou dépassant le budget. La graine 21058199426242086 de poids 20 satisfait GE2 sur 33 paires, ce qui prouve que 33 paires ne suffisent pas. Voir sharp et exclude20.

La graine gauche à l’âge B peut être très grande, même si la rangée initiale de l’automate entier ne comportait qu’une cellule noire. On ne peut pas appliquer exclude20 à cette rangée tardive sans une nouvelle borne. Le théorème late_windows impose cependant un test local à chaque âge tardif. À partir des seuls 76 bits de gauche, en au plus neuf itérations de F, il faut retrouver un des 26 résidus du kit sur 24 bits et au moins 21 bits noirs sur 67.

## Expérience et étape manquante

GE2Variety.py calcule la vraie orbite à partir de la cellule noire. Les ensembles Python contiennent les mots entiers, sans approximation par empreinte. Les intervalles sont inclusifs.

| Premier âge | Dernier âge | Mots distincts de largeur 76 |
|---:|---:|---:|
| 10 000 | 168 280 | 158 281 |
| 200 000 | 358 280 | 158 281 |

Ces expériences sont séparées de la preuve Lean. Elles ne bornent pas le début d’une éventuelle période car B peut dépasser le début de l’alternance.

Pour conclure, **une seule** des propositions suivantes suffirait.

- Pour chaque B, trouver 158 281 mots distincts à la position fixée après B. Appliquer exclude_by_76.
- Pour chaque B, trouver une largeur N, éventuellement dépendante de B, et une seule rangée d’âge t ≥ B dont le mot est absent de cover N. Appliquer exclude_of_escape.
- Pour chaque budget k ≥ 21, démontrer qu’il existe une profondeur n où dead n 1 0 10 k vaut true. Appliquer schedule puis not_eventually_period_two_of_noSeed_GE2.

Le dernier objectif concerne toutes les graines GE2. Les deux premiers ciblent seulement l’orbite originale. Un résultat sur les facteurs situés ailleurs dans la rangée ou sur les diagonales du bord ne fournit pas directement la diversité requise au voisinage immédiat du centre.

## Reproduction

Le patch incrémental part de 44ab4eb. Le patch cumulatif part de 0cc30b8. Choisir celui qui correspond à la base locale et utiliser git am une seule fois.

Depuis la racine du dépôt, lancer les commandes suivantes.

```sh
python3 GE2Variety.py --start 10000
python3 GE2Variety.py --start 200000
cd lean
LEAN_NUM_THREADS=1 lake build \
  Ruliology.CellularAutomata.Rule30GE2Growth \
  Ruliology.CellularAutomata.Rule30DyadicStarts \
  Ruliology.CellularAutomata.Rule30ThreeBlockLanguage \
  Ruliology.CellularAutomata.Rule30EditedTraceResets \
  Ruliology.CellularAutomata.Rule30SingletonTraceRigidity
```

Les cinq nouveaux modules sont Rule30GE2Budget, Rule30GE2Window, Rule30GE2Cover, Rule30GE2Variety et Rule30GE2Growth. Le dernier importe les quatre autres. Chaque module a son propre espace de noms, Ruliology.CellularAutomata.<nom du module>. Les contrôles #print axioms ne rapportent que les axiomes standard de Lean.
