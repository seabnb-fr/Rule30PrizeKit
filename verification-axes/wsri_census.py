"""Replicates the census protocol of the WSRI26 post: seed {1}, window 700, depths 0..64,
FindTransientRepeat[seq,3] + strict criterion (transient <= W/2), five classes."""
import sys, collections
W = 700
def ftr_strict(x):
    """smallest P whose last 3 copies repeat at the tail; transient = earliest start of P-periodicity;
       confirmed iff transient <= W/2 (FindTransientRepeat-like)."""
    n = len(x)
    for P in range(1, n//3 + 1):
        if x[n-3*P:n-2*P] == x[n-2*P:n-P] == x[n-P:]:
            s = n - 3*P
            while s > 0 and x[s-1] == x[s-1+P]: s -= 1
            return P if s <= n//2 else None
    return None
def any_strict(x):
    """smallest P periodic from some s <= W/2 with at least 3 full repeats"""
    n = len(x)
    for P in range(1, n//3 + 1):
        s = n - P
        while s > 0 and x[s-1] == x[s-1+P]: s -= 1
        if s <= n//2 and n - s >= 3*P: return P
    return None
def is_pow(P, p):
    while P % p == 0: P //= p
    return P == 1
def classify(periods, p):
    conf = [q for q in periods if q is not None]
    if len(periods) - len(conf) >= (len(periods)+1)//2: return 'window_exceeded'
    if any(not is_pow(q, p) for q in conf): return 'mixed'
    if all(q == 1 for q in conf): return 'constant'
    return 'growing' if max(conf) >= p**3 else 'bounded'
for p in (2, 3):
    for name, det in (('FindTransientRepeat-like', ftr_strict), ('any-period', any_strict)):
        cls = {}
        for r in range(256):
            rows = [l.strip() for l in open(f'out/wsri/r{r}_p{p}.txt')]
            cls[r] = classify([det(x) for x in rows], p)
        c = collections.Counter(cls.values())
        print(f'mod {p}, detector {name}:', dict(c))
        for k in ('growing', 'window_exceeded'):
            print('   ', k, [r for r in range(256) if cls[r] == k])
        if p == 3: print('    mixed count', c['mixed'], ' e.g.', [r for r in range(256) if cls[r]=='mixed'][:20])
