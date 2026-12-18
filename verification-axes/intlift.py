"""Axes I, II, IV, E: integer lifts.
 (a) seed-marker lift P_{t,i}(X) in Z[X]  (Axes I-II)
 (b) time lift of the right-diagonal recurrence of Rule 30 in the Newton basis (Axes IV, E)"""
import sys; sys.path.insert(0, '.')
import numpy as np
from eca import anf, simulate
from newton import mobius

# ---------- (a) Z[X] lift ----------
def padd(p, q):
    n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
def pmul(p, q):
    if not p or not q: return []
    r = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q): r[i+j] += a*b
    return r
def trim(p):
    while p and p[-1] == 0: p = p[:-1]
    return p
def deg(p): p = trim(p); return len(p)-1 if p else float('-inf')
def lift_rule(rule):
    a = anf(rule)
    mons = [m for m, v in a.items() if v]
    def Ft(L, C, R):
        env = {'L': L, 'C': C, 'R': R}; out = []
        for m in mons:
            term = [1]
            for v in m.replace('1', ''): term = pmul(term, env[v])
            out = padd(out, term)
        return trim(out)
    def Fdeg(dL, dC, dR):
        env = {'L': dL, 'C': dC, 'R': dR}
        return max(sum(env[v] for v in m.replace('1', '')) for m in mons)  # empty sum = 0
    return Ft, Fdeg
def check_seed_lift(rule, T=11):
    Ft, Fdeg = lift_rule(rule)
    W = 2*T + 3
    row = [[] for _ in range(W)]; row[W//2] = [0, 1]          # seed = X
    bg = []                                                    # background polynomial
    cells = simulate(rule, T)
    ok_eval = ok_deg = True
    degs_center = []
    for t in range(1, T):
        newbg = Ft(bg, bg, bg)
        new = []
        for i in range(W):
            L = row[i-1] if i > 0 else bg; C = row[i]; R = row[i+1] if i < W-1 else bg
            p = Ft(L, C, R)
            if deg(p) != Fdeg(deg(L), deg(C), deg(R)): ok_deg = False
            new.append(p)
        row, bg = new, newbg
        for i in range(W):
            x = i - W//2
            if abs(x) <= t:
                if (sum(row[i]) % 2) != cells[t, x + cells.shape[1]//2]: ok_eval = False
        degs_center.append(deg(row[W//2]))
    return ok_eval, ok_deg, degs_center

for r in (30, 45, 90, 110, 150):
    e, d, dc = check_seed_lift(r)
    print(f'rule {r}: P(1) mod 2 == CA: {e};  X-degree == max-plus formula: {d};  X-degree at centre t=1..10: {dc}')

# ---------- (b) time lift, Rule 30 right diagonals ----------
fib = [0, 1]
for _ in range(100): fib.append(fib[-1] + fib[-2])
M = 400
D2 = [0]*(M+1); D1 = [0]*(M+1)                     # D_{-2}, D_{-1}
lifts = []
for n in range(0, 12):
    h = [D1[t] + D2[t] + D1[t]*D2[t] for t in range(M+1)]
    D = [1 if n == 0 else 0]
    for t in range(M): D.append(D[-1] + h[t])
    lifts.append(D); D2, D1 = D1, D
rows = [np.frombuffer(l.strip().encode(), dtype=np.uint8) - 48 for l in open('out/d30R.txt')]
def newton_int(vals):
    c = []; v = list(vals)
    while v:
        c.append(v[0]); v = [v[i+1]-v[i] for i in range(len(v)-1)]
    return c
def v2(x):
    x = abs(x); k = 0
    while x % 2 == 0: x //= 2; k += 1
    return k
print('\n n | integer degree d_n | F_{n+2}-1 | v2(leading coeff) | F2 exponent from odd coeffs | F2 exponent from exact CA')
for n, D in enumerate(lifts):
    c = newton_int(D)
    dZ = max(j for j, x in enumerate(c) if x != 0)
    fodd = 1 + max(j for j, x in enumerate(c) if x % 2)
    fca = 1 + int(np.nonzero(mobius(rows[n][:4096]))[0].max())
    print(f'{n:2d} | {dZ:5d} | {fib[n+2]-1:5d} | {v2(c[dZ]):3d} | {fodd:4d} | {fca:4d}')

# ---------- Kummer recursion for the 2-adic valuation of the leading coefficient (n >= 3) ----------
def carries(a, b):
    c = 0; k = 0
    while a or b or c:
        s = (a & 1) + (b & 1) + c; c = s >> 1; k += c; a >>= 1; b >>= 1
    return k
vals = {}
c_lead = [newton_int(D)[max(j for j, x in enumerate(newton_int(D)) if x)] for D in lifts[:3]]
v = [v2(x) for x in c_lead]
for n in range(3, 46):
    dnm1, dnm2 = fib[n+1]-1, fib[n]-1
    v.append(v[n-1] + v[n-2] + carries(dnm1, dnm2))
print('\nv2 of leading integer Newton coefficient, n=0..45:', v)
