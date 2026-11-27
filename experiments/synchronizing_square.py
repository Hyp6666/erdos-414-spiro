"""Verify a common vertex of every positive trajectory starting at or below 2**64."""
from bisect import bisect_right
from math import prod
import sys

from square_window import divisor_data, first_crossings, remove_small_primes

ROOT = 2**32 + 65
SQUARE = ROOT**2
START = SQUARE - 32768
WIDTH = 8192
CUT = SQUARE + 65536


def incoming_bound(start):
    fees = {2: 41, 3: 10, 5: 4, 7: 3, 11: 2, 13: 2}
    assert 7**4 <= 2 * 6**4
    assert all((e+1)**4 <= fee * p**e for p, fee in fees.items() for e in range(6))
    assert prod(fees.values()) <= 16**4 and start < 65537**4
    bound = 16 * 65537
    first = start - bound
    rest, partial, _ = remove_small_primes(first, start-1, 4096)
    powers = []
    power = 4097
    while power < start:
        powers.append(power)
        power *= 4097
    return max(i-bound+(d << bisect_right(powers, r))
               for i, (d, r) in enumerate(zip(partial, rest)))


if __name__ == "__main__":
    cap = incoming_bound(START)
    assert cap < WIDTH and 2**64 + 69418 < START
    tau, _ = divisor_data(START, CUT-1)
    at_cut = first_crossings(tau, CUT-START)
    offsets = {START + v - SQUARE for v in at_cut[:WIDTH]}
    assert offsets == {65817}
    at_square = first_crossings(tau, SQUARE-START)
    odd_hits = sum(at_square[i] == SQUARE-START for i in range(0, WIDTH, 2))
    assert START % 2 == 1 and odd_hits == WIDTH//2
    before = first_crossings(tau, SQUARE-64-START)
    assert all(before[i] == SQUARE-64-START for i in range(0, WIDTH, 2))
    assert tau[SQUARE-64-START] == 64
    even_entrance = first_crossings(tau, SQUARE-211-START)
    assert all(even_entrance[i] == SQUARE-211-START for i in range(1, WIDTH, 2))
    # Count the original seeds flowing into each node. The earliest node
    # with the full weight is the first common point for this entire band.
    flow = [int(i < WIDTH) for i in range(CUT-START)]
    for i, weight in enumerate(flow):
        if weight == WIDTH:
            break
        j = i + tau[i]
        if j < len(flow):
            flow[j] += weight
    assert weight == WIDTH
    print("upper bound on entry offset:", cap)
    print("odd seeds reaching the odd square:", odd_hits)
    print("earliest common value for every seed:", START+i, "square offset:", START+i-SQUARE)
    print("common first crossing of the upper cut:", SQUARE + offsets.pop())

    if "--first-meeting" in sys.argv:
        # The two starts immediately below 2**64 have already jumped
        # over that square and still have opposite parities.
        maximum = 0
        for root in range(2**32+1, ROOT):
            square = root**2
            start = square-32768
            cap = incoming_bound(start)
            maximum = max(maximum, cap)
            assert cap < WIDTH
            steps, _ = divisor_data(start, square-1)
            crossings = first_crossings(steps, square-start)
            assert square-start not in crossings[:WIDTH]
        def arm(offset):
            n = SQUARE+offset
            values = set()
            while n < SQUARE+1265:
                values.add(n)
                n += tau[n-START]
            assert n == SQUARE+1265
            return values
        assert arm(-64).isdisjoint(arm(-211))
        print("previous consecutive squares missed:", ROOT-2**32-1)
        print("maximum entrance bound across these squares:", maximum)
        print("first common value of 2**64-2 and 2**64-1:", SQUARE+1265)
