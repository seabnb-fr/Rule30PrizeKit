# Règle 30 · Étape 4 · Reconstruction de Newton et âges dyadiques

Le cas de la période 2 reste ouvert. Les résultats ci-dessous sont démontrés dans Lean pour la graine originale. Les trois modules utilisent le même espace de noms `Ruliology.CellularAutomata.Rule30NewtonEscape`.

## Le critère exact à viser

Poser H = 2^k. Examiner A = H et A = H+1. Pour chacun de ces deux âges, partir de la vraie moitié droite à A et imposer au centre la suite noir, blanc, noir, blanc… La reconstruction vers la gauche donne C_A = Ψ(right A). Le test à cet âge réussit si l’un des faits suivants se produit.

1. Le vrai centre est blanc à A.
2. C_A diffère de la vraie rangée à une profondeur de 1 à A inclus.
3. C_A possède un bit noir à une profondeur d avec A < d ≤ A+4H.

Les deux premiers cas correspondent à la négation de `Passed A`. La conjonction des réussites aux deux âges est `Test H`. Le théorème **dyadic_iff** de Rule30DyadicStarts donne exactement

> Le centre ne devient jamais périodique de période 2 si et seulement si, pour tout M, il existe une puissance H de deux au moins égale à M telle que Test H réussisse.

Si le test échoue à une échelle, un des deux départs impose l’alternance sur toute la fenêtre nécessaire pour obtenir c(t+2) = c(t) dès que H < t ≤ 2H. Si tous les tests échouent à partir d’une échelle, ces intervalles recouvrent une queue entière. Réciproquement, sous périodicité éventuelle, la normalisation du kit donne une alternance. Un des deux âges est alors noir et reconstruit exactement la vraie rangée. Aucune hypothèse de phase fixe n’est requise.

## L’invariant calculable

Dans Rule30NewtonEscape, v(n) est la lecture du voisin droit au tick relatif 2n+1 sous le pilotage imposé. On pose Δf(t) = f(t) XOR f(t+1) et N(n) = Δⁿv(0). À la profondeur j, X(j,t) est la cellule reconstruite. La source locale S(j,t) vaut 1 lorsque X(j,t) est blanche et X(j−1,t) noire. Avec B(0,t) = 0, on a

    B(j+1,t) = Δ B(j,·)(t) XOR S(j+1,t)
    E(n) = B(2n+1,0)         O(n) = B(2n+2,0)
    C_A(2n+2) = N(n) XOR E(n)
    C_A(2n+3) = O(n)

`causal` démontre que E(n) dépend seulement des lectures d’indice strictement inférieur à n. En remplaçant v à partir de n par des zéros puis en évaluant N(n) XOR E(n), on obtient la prédiction du prochain bit. Par `prediction`, une erreur donne exactement un bit noir pair. Les profondeurs impaires restent à examiner séparément. `predictor_iff` traite aussi A = 0, où la profondeur 1 suffit.

## Ce que coûterait une annulation permanente

Pour A positif passant la comparaison, H = 2^k et A < 2H+2, `collision` donne une alternative. Soit on trouve le bit noir avant ou à A+4H au-delà du bord, soit il existe un entier

    H ≤ n < 2H + ⌊A/2⌋    avec    N(n) = E(n) = 1.

La borne vient de Δᴴv(t) = v(t) XOR v(t+H). Une bande entière de coefficients nuls imposerait une répétition initiale des lectures. Le théorème `jen_clock` appliqué à la vraie moitié gauche exclut cette répétition si la reconstruction reste blanche assez longtemps. Deux 1 au même indice s’annulent. Les deux branches de l’alternative peuvent donc être vraies simultanément.

Dans Rule30NewtonObstruction, `periodic_iff` établit que la transformée de Newton préserve et reflète la périodicité éventuelle. Si Ψ(R) est à support fini, E coïncide finalement avec N. Par `cost`, après tout retrait de préfixe et toute chaîne finie non vide de différences à retards positifs, la complexité linéaire de E dépasse n/2 pour des longueurs n arbitrairement grandes. Cela utilise `low_iff` de Rule30WhitePhaseComplexity. Deux suites de forte complexité peuvent être identiques.

## Étape suivante

1. Cibler une suite non bornée de puissances H. Pour les deux âges qui passent encore la comparaison, chercher un seul désaccord N(n) ≠ E(n) ou un O(n) noir dans la fenêtre de profondeurs du test.
2. Exploiter la contrainte propre à la graine, à savoir que les deux moitiés viennent de la même rangée réelle. Une voie suffisante plus forte serait d’exclure toutes les coïncidences de deux 1 dans la bande aux âges restants (`dyadic_no_collision`). Cette hypothèse demeure à démontrer. Il suffit en pratique d’un seul désaccord, même si d’autres indices ont des coïncidences.
3. Appliquer `dyadic_iff`. Un nombre fini de tests réussis ne suffit pas. Le résultat de la PR #728 déjà intégré à la branche concerne une queue modifiée et ne donne pas cette infinité pour la vraie trace.

## Vérification

Le patch cumulatif part de 0cc30b8 et inclut les travaux des trois blocs. Depuis la racine du dépôt à cette révision, appliquer une seule fois le patch avec git am. Si la branche est déjà à 89448c7, appliquer seulement le dernier message du patch au moyen de git mailsplit puis git am sur le dernier fichier numéroté.

```sh
cd lean
LEAN_NUM_THREADS=1 lake build \
  Ruliology.CellularAutomata.Rule30DyadicStarts \
  Ruliology.CellularAutomata.Rule30ThreeBlockLanguage \
  Ruliology.CellularAutomata.Rule30EditedTraceResets \
  Ruliology.CellularAutomata.Rule30SingletonPeriodTwoTarget \
  Ruliology.CellularAutomata.Rule30SingletonTraceRigidity
```

Lean 4.35.0. Les contrôles #print axioms des trois nouveaux modules ne font intervenir que les axiomes standard de Lean.
