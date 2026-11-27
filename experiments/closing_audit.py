"""Recompute the constants and finite arithmetic used in the closing review."""

import math
import re
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def check_constants():
    with localcontext() as ctx:
        ctx.prec = 45
        n = 256
        x = Decimal(n)
        harmonic = sum(1 / Decimal(k) for k in range(1, n + 1))
        # Euler–Maclaurin, with remainder bounded by 1/(240*n**8).
        gamma = harmonic - x.ln() - 1/(2*x) + 1/(12*x**2) - 1/(120*x**4) + 1/(252*x**6)
        u = 2 * Decimal(2).ln()
        c = (-gamma).exp() * (2*u - 1 - u*u.ln())
        error = 1 / (240*x**8)
        assert Decimal("0.741001587668505") < c * (-error).exp()
        assert c * error.exp() < Decimal("0.741001587668507")
        print(f"Primorial coefficient {c:.15f}")

    for b in (1.39, 1.5, 1.8, 1.99):
        r = 1 + (b - 2*math.log(2))/2
        assert 2**r - 1 - b*(r-1) < 1 and 1 - math.log(b) > 0
        step = (b-1)/2048
        integral = sum((b/(1+(i+.5)*step)-1)*step for i in range(2048))
        assert abs(b-integral - (2*b-1-b*math.log(b))) < 2e-8
    p = 256
    assert 1.5*math.e*math.expm1(1/p+12*(p+2)*2**(-p)) < 1/60
    assert math.exp(1/p) < 1+1/250 and 6/(13*math.pi**2) > 3/65
    assert Fraction(3, 65)-Fraction(1, 60)-Fraction(1, 250) > Fraction(1, 40)
    product = math.prod(Fraction(q-1, q) for q in range(2, p+1) if is_prime(q))
    assert product > Fraction(1, 11) and Fraction(256, 40*4*11*257) > Fraction(1, 2000)
    rate = lambda t: 1-t+t*math.log(t)
    assert math.log(2)/3 < rate(1/3)
    assert rate(.131)+.131*math.log(2) > math.log(2)
    assert 2*(2**(7/5)-1)+(1/2-7/5)*73/20 < -1/200
    assert Fraction(3)-Fraction(73, 20) == -Fraction(13, 20)
    assert 2*math.sqrt(2) > 5/4 and 4**16 < 4728029188
    assert 21*(2*16+4)**2+7 <= 2**16
    assert 8**sum(is_prime(p) for p in range(8)) == 4096
    assert all((e+1)**3 <= 8*2**e for e in range(4)) and 5**3 <= 2*4**3


def check_cut_sums():
    primes = [p for p in range(2, 32) if is_prime(p)]
    for y in (3, 5, 7, 11):
        for h in (y+1, 2*y, y*y-1):
            smooth = [n for n in range(1, h+1)
                      if all(not is_prime(d) or d <= y for d in divisors(n))]
            harmonic = lambda n: sum(Fraction(1, a) for a in range(1, n+1))
            expected = harmonic(h) - sum(harmonic(h//p)/p for p in range(y+1, h+1) if is_prime(p))
            assert sum(Fraction(1, a) for a in smooth) == expected
            modulus = math.prod(p**next(j for j in range(1, h+1) if p**j > h)
                                for p in primes if p <= y)
            for d in range(1, h+1):
                g = math.gcd(modulus, d)
                assert len(divisors(g)) == sum(d % a == 0 for a in smooth)
                for sign in (-1, 1):
                    assert math.gcd((2*modulus+sign*d)//g, modulus) == 1
    tau = [0] + [len(divisors(n)) for n in range(1, 180)]
    for t in range(10, 120, 7):
        for u in (0, 1, 4):
            for h in (1, 5, 11):
                crossings = sum(n < c <= n+tau[n] for c in range(t+1, t+h+1) for n in range(1, c))
                far = sum(n+tau[n] > t for n in range(1, t-u))
                near = sum(tau[n] for n in range(t-u, t+h) if n != t)
                assert crossings <= (1+far)*h + near


def check_square_counts():
    for p in (2, 3, 5, 7):
        for j in range(1, 5):
            modulus = p**j
            counts = Counter(n*n % modulus for n in range(modulus))
            assert max(counts.values()) <= 4*p**(j//2)
        for d in (6, 12, 18, 30):
            if 2*d % p:
                roots = sum(n*n % p == d % p for n in range(p))
                simple = sum((n*n-d) % p == 0 and (n*n-d) % (p*p) != 0 for n in range(p*p))
                assert simple == roots*(p-1)
    signs = set()
    for w in range(1, 22):
        classes = defaultdict(list)
        for q in range(1, 200):
            base = math.isqrt(w*q*q)
            for s in (base, base+1):
                d = s*s-w*q*q
                if 0 < abs(d) <= 35:
                    classes[d, s % abs(d), q % abs(d)].append((s, q))
        for (d, _, _), pairs in classes.items():
            for (s, q), (t, r) in zip(pairs, pairs[1:]):
                trace = Fraction(s*t-w*q*r, d)
                assert trace.denominator == 1 and trace >= 2
                signs.add(d > 0)
    assert signs == {True, False}
    for exponent in range(1, 16):
        for factor in range(2, 12):
            for shift in range(2**(exponent-1)+1, 2**exponent+1, max(1, 2**exponent//13)):
                e = (2**exponent)*factor-shift
                assert 0 <= e.bit_length()-1-exponent <= factor.bit_length()-1


def check_local_constructions():
    assert [g for g in range(2, 65, 2) if 4*len(divisors(g)) % g == 0] == [2, 4, 8, 12, 36]
    # A private root can be raised to an exact valuation without affecting the other row.
    for p in (11, 13, 17):
        for a in (1, 3):
            u = 1-p**a
            for s in (1, 1+p**4, 1+2*p**4):
                assert (s*s-u) % p**a == 0 and (s*s-u) % p**(a+1) != 0
                assert s*s % p != 0
    for p, e, b in ((11, 5, 1), (13, 7, 2), (17, 3, 0)):
        k = p**b
        s = k+p**(e-b)
        assert (s*s-k*k) % p**e == 0 and (s*s-k*k) % p**(e+1) != 0
    for t in (1, 3, 5):
        b = 1307
        assert is_prime(b) and b+2 == 7*11*17
        gain = math.prod(Fraction(t*b+2*j, t*b+2*j-2) for j in range(1, t+1))
        assert gain == Fraction(b+2, b)
    gain = lambda e: Fraction(e+3, e+1)
    assert gain(0)/gain(3) == 2
    assert (gain(0)**2/(gain(1)*gain(3)))**2 == 9
    for s in (1, 17, 33):
        for eta, e in ((0, 3), (1, 1)):
            n = s*s+7*3**(4+eta)
            assert n % (2**(e+1)) == 2**e
    assert all(2*len(divisors(d)) <= d for d in (8, 12))
    assert 2*len(divisors(4)) == 6  # for d >= 16 use 2*tau(d) <= 4*sqrt(d).
    assert 7**4 < 2*6**4
    fees = {2: 41, 3: 10, 5: 4, 7: 3, 11: 2, 13: 2}
    assert math.prod(fees.values()) == 19680
    assert all((e+1)**4 <= c*p**e for p, c in fees.items() for e in range(6))
    forms = lambda t: (250*t+59, 6750*t+1609, 54*t+13)
    assert math.gcd(math.prod(forms(0)), math.prod(forms(3))) == 1
    assert 15093*15109 + 64 == 15101**2
    factors = (3, 983, 3389, 1000647379)
    assert all(is_prime(p) for p in factors) and len(set(factors)) == 4
    assert math.prod(factors) == 100003155**2-6

    # Check every integer power gap in the project's 30 small cuts independently.
    src = (Path(__file__).resolve().parents[1]/"Spiro/Coloring.lean").read_text()
    entries = re.search(r"private def smallCuts : List ℕ :=\s*\[([\d,\s]+)\]", src).group(1)
    cuts = [int(x) for x in entries.split(",")]
    assert len(cuts) == 30 and cuts[0] == 16 and all(a < b <= 2*a for a, b in zip(cuts, cuts[1:]))
    for cut in cuts:
        assert cut % 6 == 4
        for e in range(2, cut.bit_length()):
            if 2**e >= cut:
                continue
            lo, hi = 1, math.isqrt(cut)+1
            while hi-lo > 1:
                mid = (lo+hi)//2
                if mid**e < cut:
                    lo = mid
                else:
                    hi = mid
            assert lo**e+e+1 < cut <= hi**e


def check_capped_and_doubled_steps():
    bound = 2301
    tau = [0]*(bound+1)
    for d in range(1, bound+1):
        for n in range(d, bound+1, d):
            tau[n] += 1
    primes = [p for p in range(2, 401) if is_prime(p)]
    for cut in (2, 3, 5, 11):
        jumps = [0]
        for n in range(1, 401):
            fixed, singles = 1, 0
            for p in primes:
                m, e = n, 0
                while m % p == 0:
                    m //= p
                    e += 1
                if p > cut and e == 1:
                    singles += 1
                else:
                    fixed *= e+1
            step = fixed*2**min(1, singles)
            assert tau[n] == step*2**max(0, singles-1)
            assert step % 2 == (math.isqrt(n)**2 == n)
            if n < (cut+1)**2:
                assert step == tau[n]
            jumps.append(step)
        assert all(jumps[2*n] == 2*jumps[n] for n in range(1, 201, 2))
    assert 2**16 > 17*bound
    for a in range(1, bound+1, 2):
        for k in range(16):
            x = (a << k) + (k+1)*tau[a]
            b = x//(x & -x)
            assert not (a == bound and b < bound or b == bound and a < bound)
    assert bound+tau[bound] == 2309 and 4*1153+3*tau[1153] == 2*2309


def check_conditional_thresholds():
    bell = [1]
    for n in range(9):
        bell.append(sum(math.comb(n, k)*bell[k] for k in range(n+1)))
    partial = lambda m: sum((-1)**(k+1)*Fraction(bell[k], math.factorial(k)) for k in range(1, m+1))
    assert partial(9) == Fraction(59189, 120960) and partial(7) > Fraction(1, 2)
    coeffs = [1, -Fraction(51,56), Fraction(41,56), -Fraction(13,28), Fraction(5,28)]
    assert sum(c*Fraction(bell[k], math.factorial(k)) for k, c in enumerate(coeffs, 1)) == Fraction(109,224)
    assert 1 - Fraction(13,28)*2 + Fraction(3,28)*Fraction(22,6) == Fraction(13,28)
    assert 2.6-60*math.log(1.1) < -3.11 and 1.19-15*math.log(1.2) < -1.54
    assert 2*partial(9)+Fraction(1,100) < Fraction(989,1000)


if __name__ == "__main__":
    check_constants()
    check_cut_sums()
    check_square_counts()
    check_local_constructions()
    check_capped_and_doubled_steps()
    check_conditional_thresholds()
    print("Passed smooth-divisor sums, cut endpoints, square roots, Pell spacing,")
    print("tree gains, CRT valuations, 30 power-gap certificates and conditional thresholds.")
