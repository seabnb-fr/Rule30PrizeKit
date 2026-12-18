import numpy as np, sys, collections
W = sys.argv[1]
def load(r, s):
    return np.loadtxt(f'out/census_{W}/{r}{s}.txt', dtype=np.int64).reshape(-1,5)
def cls(P):
    if (P == 0).any(): return 'window_exceeded'
    if P.max() == 1: return 'constant'
    if P[33:].max() > P[:33].max(): return 'growing'
    return 'low'
res = {}
nonpow2 = []
for r in range(256):
    cs = {}
    for s in 'LR':
        d = load(r, s); P = d[:,1]
        bad = d[(P > 0) & (d[:,4] == 0)]
        if len(bad): nonpow2.append((r, s, bad[:3].tolist()))
        cs[s] = cls(P)
    res[r] = cs
order = ['window_exceeded', 'growing', 'low', 'constant']
def worst(a, b): return a if order.index(a) < order.index(b) else b
for label, key in [('right side only', lambda c: c['R']), ('left side only', lambda c: c['L']), ('both sides (worst)', lambda c: worst(c['L'], c['R']))]:
    cnt = collections.Counter(key(c) for c in res.values())
    print(label, dict(cnt))
    print('   window_exceeded:', [r for r, c in res.items() if key(c) == 'window_exceeded'])
print('non-power-of-two detected periods:', nonpow2[:10], len(nonpow2))
