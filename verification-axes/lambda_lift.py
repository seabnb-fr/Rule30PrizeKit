"""Section 10: F_lambda = F30 + lambda*(1 + C) over F2[lambda]; lambda=0 -> Rule 30, lambda=1 -> Rule 45.
Cells are F2[lambda] polynomials stored as Python ints (bit k = coefficient of lambda^k)."""
import sys; sys.path.insert(0, '.')
from eca import simulate
def clmul(a, b):
    r = 0
    while b:
        low = b & -b; r ^= a * low; b ^= low   # a*low is a shift since low is a power of two
    return r
T = 22
W = 2*T + 3; c0 = W//2
row = [0]*W; row[c0] = 1
LAM = 0b10
def F(L, C, R):  # L + C + R + C R + lambda (1 + C)
    return L ^ C ^ R ^ clmul(C, R) ^ clmul(LAM, 1 ^ C)
c30 = simulate(30, T); c45 = simulate(45, T)
bg = 0
first_order_ok = []
for t in range(1, T):
    nb = F(bg, bg, bg)
    row = [F(row[i-1] if i else bg, row[i], row[i+1] if i < W-1 else bg) for i in range(W)]
    bg = nb
    maxdeg = max(x.bit_length() - 1 for x in row)
    ev0 = all((row[i] & 1) == c30[t, i - c0 + T] for i in range(c0 - t, c0 + t + 1))
    ev1 = all((bin(row[i]).count('1') & 1) == c45[t, i - c0 + T] for i in range(c0 - t, c0 + t + 1))
    # first-order truncation: orders 0 and 1 only
    trunc = sum(((row[i] & 1) ^ ((row[i] >> 1) & 1)) != c45[t, i - c0 + T] for i in range(c0 - t, c0 + t + 1))
    print(f't={t:2d}  lambda=0 gives Rule30: {ev0}  lambda=1 gives Rule45: {ev1}  max lambda-degree: {maxdeg:6d}  first-order errors: {trunc}/{2*t+1}')
