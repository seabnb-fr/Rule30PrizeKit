# Vérification des axes I–VIII (règles 30, 45, 75, 135 et les 256 ECA)

Calculs exacts, graine unique sur fond 0. « Droite » = cellules (t, t−n) ; « gauche » = (t, −t+n).

| Fichier | Rôle |
|---|---|
| `diag.c` | Diagonales exactes d'une règle : période minimale, début du régime périodique, exposant f de (X−1)^f |
| `dump.c` | Écrit les diagonales en 0/1 (pour les comparaisons 30/45) |
| `eca.py`, `newton.py` | Simulation, ANF, transformée de Möbius (coefficients de Newton mod 2) |
| `intlift.py` | Axes I, II, IV, E : relèvement Z[X], degrés max-plus, relèvement entier en t, valuations 2-adiques |
| `lambda_lift.py` | Section 10 : relèvement F30 + λ(1+C) sur F2[λ] |
| `census.sh`, `classify.py` | Recensement des 256 règles, deux côtés, profondeurs 0–64 |
| `dumpp.c` | Diagonales mod p du relèvement ANF canonique (vérification du post WSRI26) |
| `wsri_census.py` | Protocole de recensement du post WSRI26 (W = 700, profondeurs 0–64), deux détecteurs de période |
| `out/` | Résultats bruts |

Reproduire :

```sh
gcc -O3 -march=native -o diag diag.c && gcc -O2 -o dump dump.c
./diag 30 R 46 27 > out/r30R.txt          # côté rapide, exposants exacts jusqu'à n = 46
./diag 30 L 100000 18 > out/r30L_100k.txt # côté lent, valable jusqu'à n = 98 294
./census.sh 14 && python3 classify.py 14  # recensement, fenêtre 16 384
./dump 30 R 40 4096 > out/d30R.txt && ./dump 45 R 38 4096 > out/d45R.txt
python3 intlift.py
gcc -O2 -o dumpp dumpp.c && mkdir -p out/wsri
for r in $(seq 0 255); do for p in 2 3; do ./dumpp $r $p R 64 700 > out/wsri/r${r}_p${p}.txt; done; done
python3 wsri_census.py
```
