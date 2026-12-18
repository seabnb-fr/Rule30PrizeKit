# Essay : période 2 de la colonne centrale (branche `period-two-synthesis-v2`)

Paquet complet, comme pour #727 :
- `Rule30Submission.lean` contient les 29 modules et `SwapCoverData`, renommés sous `Rule30Submission` ;
- il contient aussi les 21 modules du catalogue absents du kit du vérificateur, et les ajouts faits après ce commit à 6 modules du kit ;
- `essay.md` contient ce fichier sans changement.

## Ce qui a été vérifié
- Commit du kit du vérificateur : `5fb5915`. Lu dans `Agents/api/environment` le 18 décembre 2026 (Lean 4.35.0, image `rule30-verifier:18`).
- Compilation de `Rule30Submission.lean` contre ce commit : sans erreur ni warning, en 7 minutes ; 5,3 Go de mémoire observés pendant la compilation (pic non mesuré exactement).
- `Check.lean --claim partial` :
  - verdict `pass` sur les 16 headlines de `params.json` (`verification/check-headlines.json`) ;
  - verdict `pass` aussi sur les 110 headlines des lignes du README ;
  - 2202 déclarations, 6935 constantes rejouées, aucun nouvel axiome.

## Avant de soumettre
1. Ouvrir la PR du kit depuis `seabnb-fr/Rule30PrizeKit:period-two-synthesis-v2`. Elle n'est pas ouverte.
2. Mettre son adresse dans `params.json` (`repository`) et la donner quand le script la demande.
3. Lancer `wolframscript -file build_and_submit.wl /chemin/absolu/vers/Rule30PrizeKit` dans ce dossier, avec le kit au commit `5fb5915`. Le script lit le titre et les headlines dans `params.json`. Il refuse une adresse qui n'est pas une PR du kit et n'envoie rien sans `YES`.

Rien n'a été soumis.
