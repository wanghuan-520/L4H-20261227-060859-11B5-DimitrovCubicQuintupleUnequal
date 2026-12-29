#!/usr/bin/env python3
"""Exact witness tests for the two-cube inert-prime obstruction."""

from math import gcd, isqrt, prod
from time import perf_counter


def factor(n):
    assert n >= 1
    factors = {}
    p = 2
    while p * p <= n:
        if n % p == 0:
            count = 0
            while n % p == 0:
                count += 1
                n //= p
            factors[p] = count
        p = 3 if p == 2 else p + 2
    if n > 1:
        factors[n] = 1
    return factors


def original_product(n):
    divisors = {d for i in range(1, isqrt(n) + 1) if n % i == 0 for d in (i, n // i)}
    radical_primes = factor(n)
    sigma = sum(divisors)
    psi = n * prod(p + 1 for p in radical_primes) // prod(radical_primes)
    phi = sum(gcd(n, j) == 1 for j in range(1, n + 1))
    return sigma * psi * phi**2


def multiplicative_product(n):
    return prod(
        ((p**(exponent+1) - 1)//(p - 1)) * (p + 1) * (p - 1)**2 * p**(3*(exponent-1))
        for p, exponent in factor(n).items()
    )


def all_divisors(n):
    return {d for i in range(1, isqrt(n) + 1) if n % i == 0 for d in (i, n // i)}


def check_excluded(x, y, z, expected_n, expected_factors):
    fx, fy, fz = map(original_product, (x, y, z))
    assert (fx, fy, fz) == tuple(map(multiplicative_product, (x, y, z)))
    assert 0 < x <= y <= z and x < z and fx == fy == fz
    n = fz - x**3 - y**3 - z**3
    assert n == expected_n
    assert n == prod(p**e for p, e in expected_factors.items())
    assert all(factor(p) == {p: 1} for p in expected_factors)
    assert all(all_divisors(p) == {1, p} for p in expected_factors)
    leftover = n
    for p, exponent in expected_factors.items():
        for _ in range(exponent):
            leftover, remainder = divmod(leftover, p)
            assert remainder == 0
        assert leftover % p != 0
    assert leftover == 1
    divisor = prod(p**(e - 2*(e//3)) for p, e in expected_factors.items() if p % 3 == 2)
    assert divisor**3 > 4*n
    modulus = 819
    cubes = {pow(k, 3, modulus): k for k in range(modulus)}
    t, w = next((t, cubes[(n-r) % modulus]) for r, t in cubes.items() if (n-r) % modulus in cubes)
    assert (t**3 + w**3 - n) % modulus == 0
    print(f"triple={(x,y,z)}, F={fz}, N={n}, factors={expected_factors}")
    print(f"modulo 819 witness={(t,w)}, forced divisor={divisor}, divisor^3 > 4N")


def main():
    started = perf_counter()
    completed = False
    try:
        check_excluded(5, 5, 6, 110, {2: 1, 5: 1, 11: 1})
        check_excluded(417605, 417605, 501126, 27931569718017695906990,
                       {2: 1, 5: 1, 11: 1, 2141225297: 1, 17: 9})
        for x, t, w in ((27, 54, 63), (30, 9, 63), (600, 120, 4080), (891, 1647, 8154)):
            n = original_product(x) - 3*x**3
            assert n == t**3 + w**3
            divisor = prod(p**(e - 2*(e//3)) for p, e in factor(n).items() if p % 3 == 2)
            assert (t + w) % divisor == 0 and divisor**3 <= 4*n
            print(f"source quintuple={(x,x,x,t,w)}, N={n}, forced divisor={divisor}")
        completed = True
    finally:
        print(f"elapsed={perf_counter()-started:.3f}s stop={'complete' if completed else 'failed'}")


if __name__ == "__main__":
    main()
