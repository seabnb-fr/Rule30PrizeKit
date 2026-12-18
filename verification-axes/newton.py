import numpy as np
def mobius(x):
    """Newton (binomial) coefficients over F2 of a sequence given on [0,2^K): c_j = XOR_{i subset j} x_i."""
    c = np.array(x, dtype=np.uint8).copy(); n = len(c); h = 1
    while h < n:
        c = c.reshape(-1, 2*h); c[:, h:] ^= c[:, :h]; c = c.reshape(-1); h *= 2
    return c
def support(x):
    return set(np.nonzero(mobius(x))[0].tolist())
