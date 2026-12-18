"""Recompute the GE2 tables and finite searches. Does not write Lean sources."""
from pathlib import Path
import ast
import re

SRC = Path(__file__).resolve().parents[2] / "lean/Ruliology/CellularAutomata"
PAIRS = {22, 24, 25, 33, 35, 45, 52, 53, 55}


def require(condition, label):
    if not condition:
        raise RuntimeError(label)


def advance(values):
    out = []
    for q in range(60):
        for even in range(2):
            # A black wall reading increments the elapsed time.
            total = values[2*(q+1)+1-even] if q % 10 < 9 else 0
            if even:
                gap = (q % 10 + 1) // 2
                if q < 10:
                    total += values[20]
                elif q % 10 in (3, 5, 7, 9) and (q < 20 or (q//10)*10+gap in PAIRS):
                    total += values[20*gap]
            out.append(total)
    return out


def tables():
    cover = (SRC / "Rule30GE2Cover.lean").read_text()
    packed = re.findall(r"^  \| (\d+) => (0x[0-9a-f]+)$", cover, re.M)
    require(len(packed) == 76, "count rows")
    values, counts = [1]*120, []
    for n, (index, row) in enumerate(packed):
        require(n == int(index) and max(values) < 2**24, "invalid slot")
        require(sum(x << (24*i) for i, x in enumerate(values)) == int(row, 16), index)
        counts.append(values[20])
        values = advance(values)
    terms = counts[66:76][::-1]
    require(sum(terms) == 158280, "size")
    print("Cover", terms, sum(terms))
    values = [1]*120
    for _ in range(3000):
        updated = [max(1, (7*x+7)//8) for x in advance(values)]
        if values == updated:
            break
        values = updated
    else:
        raise RuntimeError("no fixed point")
    growth = (SRC / "Rule30GE2Growth.lean").read_text()
    expected = ast.literal_eval(growth.split("private def weights : List Nat :=")[1].splitlines()[1].strip())
    require(values == expected and values[20] == 289, "weight vector")
    print("Verified 120 weights, reset weight", values[20])


def sparse(budget, horizon):
    states = [(0, 0, 0)]
    for t in range(horizon):
        children = []
        for x, last, prev in states:
            y = x
            for _ in range(t):
                y = (y >> 1) ^ (y | (y << 1))
            for bit in (0, 1):
                # The last input bit toggles exactly the newest trace bit.
                black = (y ^ bit) & 1
                if t == 0 and black or t % 2 and not black or black and t-last >= 10:
                    continue
                gap = (t-last)//2
                if not black and t and (gap not in (2, 3, 4, 5) or prev and 10*prev+gap not in PAIRS):
                    continue
                z = x + (bit << t)
                if z.bit_count() <= budget:
                    children.append((z, last if black else t, prev if black else gap))
        states = children
        if not states:
            return t, []
    return horizon, sorted(x for x, _, _ in states)


if __name__ == "__main__":
    tables()
    require(sparse(20, 66) == (66, [21058199426242086, 27994564405653553430]), "66")
    require(sparse(20, 67) == (66, []), "67")
    require(sparse(21, 72) == (72, [11538894074052755734]), "72")
    require(sparse(21, 73) == (72, []), "73")
    print("Python only: last nonempty lengths 66 (budget 20) and 72 (budget 21)")
