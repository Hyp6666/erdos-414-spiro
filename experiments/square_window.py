"""Trace the prescribed window immediately below 2**64, and certify its two surviving orbits."""
from bisect import bisect_right
from math import isqrt, prod

SQUARE = 2**64
WIDTH = 2**16
FIRST = SQUARE - WIDTH + 1
CUT = SQUARE + WIDTH
LAST = SQUARE + 70000


def residual_is_prime(n):
    # Residuals passed here have no prime divisor below 2,700,000.
    # The first twelve prime bases are deterministic throughout this interval.
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for base in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(base, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x*x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def remove_small_primes(first, last, limit):
    sieve = bytearray([1]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p + 1)
    rest = list(range(first, last + 1))
    tau = [1] * len(rest)
    singles = [0] * len(rest)
    for p in range(2, limit + 1):
        if not sieve[p]:
            continue
        for i in range((-first) % p, len(rest), p):
            e = 0
            while rest[i] % p == 0:
                e += 1
                rest[i] //= p
            tau[i] *= e + 1
            singles[i] += e == 1
    return rest, tau, singles


def divisor_data(first, last):
    limit = 2700000
    assert limit**3 > last and last < 318665857834031151167461
    rest, tau, singles = remove_small_primes(first, last, limit)
    for i, n in enumerate(rest):
        if n == 1:
            continue
        if isqrt(n)**2 == n:
            tau[i] *= 3
        elif residual_is_prime(n):
            tau[i] *= 2
            singles[i] += 1
        else:
            tau[i] *= 4
            singles[i] += 2
    return tau, singles


def first_crossings(tau, cut):
    labels = list(range(cut + 1))
    for i in range(cut - 1, -1, -1):
        j = i + tau[i]
        labels[i] = labels[j] if j < cut else j
    return labels


def check_all_incoming_edges():
    # For e>=5, (e+2)^4 <= 2*(e+1)^4. The base cases below therefore
    # give (e+1)^4 <= fee*p^e for all e. For p>=16 use e+1<=2^e.
    fees = {2: 41, 3: 10, 5: 4, 7: 3, 11: 2, 13: 2}
    assert 7**4 < 2 * 6**4
    assert all((e+1)**4 <= cost*p**e for p, cost in fees.items() for e in range(6))
    assert prod(fees.values()) <= 16**4 and WIDTH**4 == SQUARE
    # Thus tau(n)<=16*WIDTH throughout [1,SQUARE].
    first = SQUARE - 16*WIDTH + 1
    last = FIRST - 1
    rest, partial, _ = remove_small_primes(first, last, 4096)
    powers = []
    base = 4097
    while base <= last:
        powers.append(base)
        base *= 4097
    # If r has at most j prime factors counted with multiplicity, tau(r)<=2^j.
    upper_offset = max(first+i+(count << bisect_right(powers,r))-SQUARE
                       for i,(count,r) in enumerate(zip(partial,rest)))
    assert upper_offset <= 0
    return upper_offset


if __name__ == "__main__":
    incoming = check_all_incoming_edges()
    tau, singles = divisor_data(FIRST, LAST)
    square_i = SQUARE - FIRST
    at_square = first_crossings(tau, square_i)
    after = first_crossings(tau, CUT - FIRST)
    # (log log(2**64))/3 lies strictly between 1 and 2.
    rich = [i for i in range(WIDTH) if singles[i] >= 2]
    hits = sum(label == square_i for label in at_square[:square_i])
    joins = sum(after[i] == after[i+1] for i in rich)
    opposite = sum((after[i]-after[i+1]) % 2 for i in rich)
    endpoints = sorted({FIRST + after[i] - SQUARE for i in range(WIDTH + 1)})
    print("first crossings of all starts and neighbors, as offsets from the square:", endpoints)
    from_window = sorted({FIRST + after[i] for i in range(WIDTH)})
    odd = [n for n in from_window if n % 2]
    even = [n for n in from_window if n % 2 == 0]
    assert len(odd) == 1 and len(even) == 2
    a,b = even
    steps_a = steps_b = 0
    while a != b:
        if a < b:
            a += tau[a-FIRST]
            steps_a += 1
        else:
            b += tau[b-FIRST]
            steps_b += 1
    print("last-band maximum of h(n)-Y using upper bounds:", incoming)
    print("crossing offsets for Y-2 and Y-1:", after[square_i-2]+FIRST-SQUARE, after[square_i-1]+FIRST-SQUARE)
    print("even crossing merge offset and step counts:", a-SQUARE, steps_a, steps_b)
    print("two representatives for the whole prefix:", odd[0], a)
    print("rich adjacent pairs:", len(rich))
    print("starts below the square that hit it:", hits)
    print("rich pairs with the same first crossing at the upper cut:", joins)
    print("rich pairs with opposite parity there:", opposite)
    print("tau and singleton count at Y-2:", tau[square_i-2], singles[square_i-2])
