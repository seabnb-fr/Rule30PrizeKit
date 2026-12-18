"""Exhaustive projection for the 98-tick swap language (Python 3).

The set at each white time contains every possible true window.
We start with no initial restriction. Widening admits all higher bits.
Each observation filters only site 1. Both exterior odd-time bits
are free, so every continuation is included even for infinite right rows.
The second mode frees the boundary separately at each of the two ticks.
An empty set is conclusive. Surviving states need not be realizable.
"""
from itertools import product

GAPS = ((3, 5), (5, 3))
TAIL = (3, 5, 5, 5, 5, 3, 5, 5, 5)


def readings(b):
    for gap in GAPS[b] + TAIL:
        yield 1
        yield from [0] * (gap - 1)


def tick(x, center):
    # Bit zero is site +1. The input supplied by the center is on the left.
    return (2*x + center) ^ (x | (x >> 1))


def children(x, w, independent):
    mask = (1 << w) - 1
    if independent:
        for a, b in product(range(2), repeat=2):
            y = tick(x + (a << w), 0) & mask
            yield tick(y + (b << w), 1) & mask
    else:
        for pair in range(4):
            y = tick(x + (pair << w), 0) & (2*mask + 1)
            yield tick(y, 1) & mask


def project(limit, independent):
    w = 12
    states = set(range(1 << w))
    history = []
    for n in range(3):
        targets = set()
        sizes = []
        for b in (0, 1):
            v, width = states, w
            for i, wanted in enumerate(readings(b)):
                if width < min(limit, 12 + (49*n+i)//3):
                    v = v | {x + (1 << width) for x in v}
                    width += 1
                v = {z for x in v if x % 2 == wanted
                     for z in children(x, width, independent)}
            targets.update(v)
            sizes.append(len(v))
        history.append(tuple(sizes))
        states, w = targets, width
    return history


if __name__ == '__main__':
    for independent in (False, True):
        for limit in (26, 27):
            result = project(limit, independent)
            print('independent =', independent, 'width =', limit, result)
            if (result[-1] == (0, 0)) != (limit == 27):
                raise RuntimeError('Unexpected terminal projection')
