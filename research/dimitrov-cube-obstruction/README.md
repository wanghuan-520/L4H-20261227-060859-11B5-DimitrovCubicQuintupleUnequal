# Structural exclusion for the two remaining cubes in A394653

## Fixed source and prior search scope

S. I. Dimitrov's OEIS A394653 revision 51 defines `F(n)=σ(n)ψ(n)φ(n)²`, where `σ` sums positive divisors, `ψ` is Dedekind's psi function and `φ` is Euler's totient. The five natural inputs must satisfy `0<x≤y≤z`, `0<t≤w`, and `F(x)=F(y)=F(z)=x³+y³+z³+t³+w³`. The question is whether the first three can fail to be all equal, including cases with exactly two equal entries. The pinned OEIS source has SHA-256 `c2c32ff15b77a236d16b3cfe85e250baba96ed63e27ff97fc50db5fb7a924eca`. I independently fetched and hashed the admitted Lean target at baseline `9a1a175fbb9fcfca63ab71e669a1bf48b9abee58`. Its SHA-256 was `7b81f73b1cb25d0fe51a1a94f65bb09384e38a7f78987b06750685bdb232e3c7`, matching the catalogue. The Lean psi formula divides by the radical before multiplying, with exact division for positive inputs. I found no primitivity or arithmetic-progression restriction on the five inputs in either statement.

Issue 2 contains two bounded searches. Loning's reply groups equal products, filters positive remainders modulo 819 and tests all possible smaller roots `t` with exact cube arithmetic when `z≤20000`. It reports 10,937 nonconstant sorted triples, 6,875 surviving positive remainders after filtering, 174,187,038 exact cube tests, and no witness. Ryanhumesg's reply searches through `z≤100000`, reports 9,626 collision classes and 63,316 nonconstant triples with positive remainder, and also gives no witness. Its exact divisor parametrization uses `s=t+w`, `d=w−t`, `s∣N`, `N<s³≤4N`, `d<s`, equal parity, and `4N=s(s²+3d²)`. The written reduction below adds factorization constraints on the possible sums and works for arbitrary positive inputs, including nonprimitive pairs. It does not give an exhaustion for any wider interval of source inputs.

- https://oeis.org/A394653
- https://github.com/lean4human/L4H-20261227-060859-11B5-DimitrovCubicQuintupleUnequal/blob/9a1a175fbb9fcfca63ab71e669a1bf48b9abee58/lean/targets/proposition/Target.lean
- https://github.com/lean4human/L4H-20261227-060859-11B5-DimitrovCubicQuintupleUnequal/issues/2#issuecomment-8129632393
- https://github.com/lean4human/L4H-20261227-060859-11B5-DimitrovCubicQuintupleUnequal/issues/2#issuecomment-8197567649

## Prime-factor restrictions

Write `N=t³+w³>0`, `g=gcd(t,w)`, `u=t/g`, `v=w/g`, `N₀=N/g³`, `s₀=u+v`, and `Q₀=u²−uv+v²=s₀²−3uv`. Then `g³∣N`, the positive integers `u,v` are coprime, and `N₀=s₀Q₀`. Any prime dividing both `s₀` and `Q₀` divides `3uv`. It cannot divide either `u` or `v`, because then it also divides the other via `s₀`. The only possible common prime is 3. If `3∣s₀`, then `3∤uv` and `Q₀≡−3uv≢0 (mod 9)`, so `v₃(Q₀)=1`. Conversely, `3∣N₀` forces `u+v≡0 (mod 3)` since cubing preserves residues modulo 3. In particular, `v₃(N₀)=1` is impossible and for any positive `v₃(N₀)` the 3-part of `s₀` is exactly `3^(v₃(N₀)−1)`.

Suppose now that a prime `p≡2 (mod 3)` divides `Q₀`. If `v≡0 (mod p)`, the norm equation forces `u≡0`, contradicting coprimality. Otherwise `a=−u/v` in `Fₚ` satisfies `a³=1` by the sum-of-cubes factorization. Since `p−1=3k+1`, Fermat gives `1=a^(p−1)=(a³)^k·a=a`. Hence `u=−v` in `Fₚ`, so the norm becomes `3v²=0`. This contradicts `v≠0` and `p≠3`. The argument includes `p=2`. Thus the full `p`-primary factor of `N₀` for every prime `p≡2 (mod 3)` belongs to `s₀`.

For an unnormalized pair and such a prime, let `e=vₚ(N)` and `a=vₚ(g)`. The previous result shows `vₚ(s₀)=e−3a` and hence `vₚ(t+w)=e−2a≥e−2⌊e/3⌋`. Therefore
$$
D(N)=\prod_{p\equiv 2\pmod 3}p^{v_p(N)-2\lfloor v_p(N)/3\rfloor}\quad\mid\quad t+w.
$$
Since `(t+w)³≤4(t³+w³)=4N`, it follows that `D(N)³≤4N` is necessary. The bound on the cube of the sum follows from `4(t³+w³)−(t+w)³=3(t+w)(t−w)²`.

The factor restrictions also compress the exact divisor criterion. For each admissible `g³∣N`, to list possible `s₀` one forces all powers of primes congruent to 2 mod 3 into `s₀` and fixes its 3-part as above. For each prime congruent to 1 mod 3, assign its full prime power either to `s₀` or to `Q₀`. This gives at most `2^{ω₁(N₀)}` possible sums, where `ω₁` counts the primes congruent to 1 mod 3 dividing `N₀`. Apply the earlier exact discriminant, parity, positivity and interval tests to these sums, retaining `gcd(u,v)=1` so the current normalization is exact. Multiplying every retained pair by `g` then gives actual roots of `N`. Every positive pair is represented since its actual gcd is among the tested cube divisors.

## Replay and independent checks

1. For the equal-product class `F(5)=F(6)=576`, the nonconstant triple `(5,5,6)` gives `N=110=2·5·11`, so `D(N)=110`. It passes the old modulo-819 filter (for example with residues 34 and 40), but fails `D³≤4N`. This is the same triple a complete exact divisor search already rejects.
2. With `k=17⁴=83521`, take `(x,y,z)=(417605,417605,501126)=(5k,5k,6k)`. The product collision follows from `F(5)=F(6)` and multiplicativity for coprime factors, and the replay independently computes `F(x)=F(y)=F(z)=27931841219980244975616` both from the literal definitions and from prime powers. The remainder is
   `N=27931569718017695906990=2·5·11·17⁹·2141225297`.
   This exact prime factorization was tested by repeated integer division and by the reconstructed product. Trial division of the large prime candidate by all positive divisors up to its integer square root verifies primality. The remainder passes the modulo-819 filter, for example with the unordered residue pair `{799,793}`. Nevertheless `D(N)=1157182387257710` and `D(N)³>4N`. This proves no choice of the last two positive roots works for the specified first triple, with `z=501126` outside both published bounded ranges.
3. The four known equal-entry source quintuples independently pass these necessary tests. The script computes their product values from the definitions and directly checks the forced divisor of each actual sum `t+w`.


For the large remainder, the single divisor 2141225297 also gives a shorter certificate. In characteristic p congruent to 2 modulo 3, the norm obstruction shows that p dividing a sum of two cubes forces p to divide the sum of the roots. This prime divides the remainder and its cube is greater than four times the remainder. Lean verifies the primality, divisibility, bound and resulting exclusion in [LargeRemainder.lean](LargeRemainder.lean). The arithmetic-function values for the three inputs are computed by the independent Python replay. The unbounded existential question remains open.

## Reproduce the checks

Run `python3 replay.py` to check both selected unequal triples and the four positive examples in A394653. This replays direct divisor and totient evaluations, multiplicative evaluations, prime trial division, both modulo-819 checks and the divisor bounds.

The Lean code was checked in Lean 4.35.0 with Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. With the compiled Mathlib libraries on `LEAN_PATH`, run from this directory:

```sh
export LEAN_PATH=".:$LEAN_PATH"
lean --trust=0 -DwarningAsError=true -o NormExclusion.olean NormExclusion.lean
lean --trust=0 -DwarningAsError=true -o LargeRemainder.olean LargeRemainder.lean
leanchecker NormExclusion
leanchecker LargeRemainder
```

A collaborating Codex agent developed the valuation analysis, finite-field proof and exact Python replay. The coordinating agent added the Lean certificate of the larger remainder and independently replayed both Lean modules. These original files are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
