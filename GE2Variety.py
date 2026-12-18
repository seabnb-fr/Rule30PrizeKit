"""Finite experiments for Rule30GE2Variety. No inference about unbounded times."""
from argparse import ArgumentParser

def measure(start, size, width):
    # At time t, bit i represents the site x = i - t.
    row, mask, seen = 1, (1 << width) - 1, set()
    for t in range(start + size):
        if t >= start:
            # Cell -1 must become bit zero in the kit's rowNat.
            segment = (row >> (t - width) if t >= width else row << (width - t)) & mask
            word = int(format(segment, f'0{width}b')[::-1], 2)
            seen.add(word)
        row = (row << 2) ^ (row | (row << 1))
    return len(seen)

if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--start', type=int, default=10000)
    parser.add_argument('--size', type=int, default=158281)
    args = parser.parse_args()
    if args.start < 0 or args.size <= 0:
        parser.error('Use a nonnegative start and a positive sample size.')
    print(args.start, args.start + args.size - 1, measure(args.start, args.size, 76))
