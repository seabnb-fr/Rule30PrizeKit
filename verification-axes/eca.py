"""Shared helpers: elementary CA with a single seed, diagonals, periods, ANF."""
import numpy as np

def anf(rule):
    """ANF coefficients a_S over F2 for S in subsets of {L,C,R}; keys as strings."""
    tab = {(l,c,r): (rule >> (4*l+2*c+r)) & 1 for l in (0,1) for c in (0,1) for r in (0,1)}
    mons = ['1','L','C','R','LC','LR','CR','LCR']
    out = {}
    for m in mons:
        # Moebius: a_S = XOR_{T subset S} f(T)
        vars_ = [v for v in 'LCR' if v in m]
        s = 0
        for mask in range(1 << len(vars_)):
            pt = {'L':0,'C':0,'R':0}
            for k,v in enumerate(vars_):
                if mask >> k & 1: pt[v] = 1
            s ^= tab[(pt['L'],pt['C'],pt['R'])]
        out[m] = s
    return out

def simulate(rule, T):
    """cells[t, x] for t<T, position p = x - T in [-T, T]; single seed at 0, background 0 at t=0."""
    W = 2*T + 1
    lut = np.array([(rule >> k) & 1 for k in range(8)], dtype=np.uint8)
    cells = np.zeros((T, W), dtype=np.uint8)
    cells[0, T] = 1
    b = 0
    for t in range(1, T):
        prev = cells[t-1]
        Lf = np.empty(W, np.uint8); Rf = np.empty(W, np.uint8)
        Lf[1:] = prev[:-1]; Lf[0] = b
        Rf[:-1] = prev[1:]; Rf[-1] = b
        cells[t] = lut[4*Lf + 2*prev + Rf]
        b = int(lut[7*b])
    return cells

def diag(cells, side, n):
    T = cells.shape[0]
    t = np.arange(T)
    pos = (-t + n) if side == 'L' else (t - n)
    x = pos + T
    ok = (x >= 0) & (x < cells.shape[1])
    out = np.zeros(T, np.uint8)
    out[ok] = cells[t[ok], x[ok]]
    return out

def min_period_tail(x, start):
    """Least P with x[t+P]==x[t] for all t in [start, len-P); None if P > (len-start)/3."""
    T = len(x)
    seg = x[start:]
    L = len(seg)
    for P in range(1, L//3 + 1):
        if np.array_equal(seg[P:], seg[:-P]):
            return P
    return None
