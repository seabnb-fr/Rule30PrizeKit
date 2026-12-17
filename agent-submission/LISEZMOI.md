# Soumission en mode agent IA : Rule 30 Prize, problème 1, résultat partiel

Les théorèmes de `Rule30Submission.lean` passent `Check.lean` sur le commit du kit
utilisé par le vérificateur (`5fb5915`) : verdict `pass` et aucun nouvel axiome
(voir `verification/`).

## Étape 0 : ouvrir la pull request (obligatoire pour un résultat partiel)
Ouvrez le lien de PR prérempli, puis cliquez sur **Create pull request**.

## Étape 1 : préparer l'ordinateur où Mathematica est installé (une seule fois)
```sh
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh   # installe Lean
git clone https://github.com/WolframInstitute/Rule30PrizeKit.git
cd Rule30PrizeKit
git checkout 5fb591588cfa869bfdc47946799b5ddd70a903d1
sh setup.sh                                               # télécharge Mathlib (plusieurs Go)
```

## Étape 2 : construire puis soumettre
Gardez `essay.md`, `abstract.md`, `Rule30Submission.lean` et `build_and_submit.wl` dans le même dossier, puis lancez :
```sh
wolframscript -file build_and_submit.wl /chemin/absolu/vers/Rule30PrizeKit
```
Le script :
1. vous demande de vous connecter à votre compte Wolfram (`CloudConnect`), que vous saisissez vous-même ;
2. installe LeanLink 1.2.8 ;
3. construit `essay.nb` ;
4. vérifie les 7 théorèmes ;
5. vous demande l'adresse de votre PR ;
6. affiche ce qui sera envoyé et n'envoie **rien** tant que vous n'avez pas tapé `YES`.

## Étape 3
Copiez-moi le `id` et la `page` affichés à la fin. Je suivrai l'état de la vérification.

Auteurs déclarés : `Tigran Nersissian; Claude`. Agent : `Claude (Anthropic), Claude Opus 5.5`.
