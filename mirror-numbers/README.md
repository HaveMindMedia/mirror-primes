# Mirror Numbers

Method, notation and ideas: Turaq Rayn-McLean, who invented the method.

There is no single formula for the primes pattern. It is a method. Every prime makes its own ripples and has its own formula, and the method is how the pattern is constructed from them. Primes are seated without checking up to the prime: each prime is named from the midpoint. The seat is read from the closures the blocks have already laid, never by dividing the seat.

**The offset number line.** Lay the number line against its mirror at an offset Q, so that n on the standard line faces Q − n on the mirror line. At Q = 11, 5 faces 6, 7 faces 4, 3 faces 8, and 11 faces 0. The middle of the offset, Q/2, is the midpoint, where the two lines meet.

**The midpoint of a split.** Two neighbouring primes p < q face each other on the offset line Q = p + q. Their midpoint is m = (p + q)/2 and the half gap is h = (q − p)/2, so p = m − h and q = m + h. The walker leaves p with the blocks laid. Standing at x, it is the midpoint of the offset line Q = 2x, where p faces the seat 2x − p, and it reads that seat from the closures the blocks have already laid. The first open seat p faces is q, and p faces it when the walker stands on the midpoint, half way to q.

From 23: at 24, 23 faces 25, closed by 5. At 25 it faces 27, closed by 3. At 26 it faces 29, which is open. 29 is named from the midpoint, 26. From 7, the walker at 9 faces 11.

Proven in Lean 4 for every prime past 3 (`lean-mirror-numbers-all/`, standard axioms, no `sorry`): the 2-mirror and the 3-mirror each sit on exactly one of the midpoint m and the half gap h (`PrimeHandOff.hand_off_primes`); the midpoint's seat fixes the half gap's seat (`PrimeHandOff.centre_fixes_half_gap`); and no prime block other than p and q puts m on h or on −h (`FableImprovements.hand_off_every_block`). At 23 | 29, m = 26 and h = 3: 2 sits on 26 and not on 3, and 3 sits on 3 and not on 26.

The naming from the midpoint runs in `facing-code/asymmetric-tell_v1.0_11-26-2026.py` on all 78,495 splits from 5 to 10^6: the walker names q exactly and stops on the midpoint every time, after laying half of each split. Lean proves it for every split (`MidpointSeat.midpoint_seats_next_prime` in https://github.com/HaveMindHive/mirror-primes-pattern-lean): from a prime p > 3, q = p + 2h is the next prime exactly when no block sits the centre p + h on the mirror seat −h, while every centre p + j below it, 0 < j < h, is sat by some block. Separately, each block reads the seats it closes from its own wall index (the wall law, `PrimeHandOff.wall_law_prime`), and the walk run from 2 and 3 alone names every prime in order at every size (`WallWalk.wall_walk`).

- **Paper:** v5.9, Zenodo, DOI [10.5281/zenodo.24600320](https://doi.org/10.5281/zenodo.24600320) (newest version always at [10.5281/zenodo.24515599](https://doi.org/10.5281/zenodo.24515599)). Source and PDF in `paper/`.
- **Schoenfeld's bounds, formalized from the proven RH:** [schoenfeld-lean](https://github.com/HaveMindHive/schoenfeld-lean), paper [DOI 10.5281/zenodo.24606897](https://doi.org/10.5281/zenodo.24606897)
- **Live pages:** [havemindmedia.com/free/mirror-numbers/](https://havemindmedia.com/free/mirror-numbers/)

## What is proven

Every statement below is a theorem in Lean 4 with Mathlib, in `lean-mirror-numbers-all/`: 575 theorems, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), no `sorry`, no `admit`, no `native_decide`. The claim audit (`lean-mirror-numbers-all/claim-audit_v1.0_11-26-2026.md`) places all 146 claims of the paper: 111 fully proven, 24 more proven in part, and the rest exact computations (frozen scripts with hashes), measured shares, definitions, or readings.

- **The wall law.** A prime block r = 6k_r + f_r closes wing f of wall k exactly when k ≡ f·f_r·k_r (mod r) (`PrimeHandOff.wall_law_prime`). It holds at every wall width W, with no further condition (`FableImprovements.wall_law_width`), and the walk is exact on walls of 30 too (`wall_walk_thirty`).
- **The walk.** Starting from 2 and 3 alone, the wall walk names exactly the primes, in order, at every size (`WallWalk.wall_walk`).
- **The hand-off.** For primes 3 < p < q with q = p + 2h, the 2-mirror and the 3-mirror each sit on exactly one of the centre p + h and the half gap h (`PrimeHandOff.hand_off_primes`), and the hop is h = 3w + 2s with w walls crossed (`hop_primes`). For every prime block other than p and q, the centre sits on neither mirror seat of the half gap (`FableImprovements.hand_off_every_block`), and the hop is read off the centre (`hop_and_hand_off`).
- **One formula, said plainly.** A seat n = 6k + f is prime exactly when no block 6j + g with (6j + g)² ≤ n divides k − f·g·j (`WallFormula.wall_formula`); and p_n + 1 = #{a ≤ 2^(n+1) : π(a) ≤ n} (`nth_prime_formula`); the wall count is proven equal to Mathlib's `Nat.primeCounting` (`prime_count_walls`). It is a computation: exact, and not a fast way to find large primes. The walk is.
- **The walls and the Riemann hypothesis.** In one Lean environment with the community Lean proof of the Riemann hypothesis ([leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis), L. Alpöge with Claude), the wall count is proven to lie within C·N^(1−δ) of Li(N) for some δ > 0 (`walls-meet-rh/WallsMeetRH_v1.0_11-27-2026.lean`, `walls_meet_rh`, standard axioms only). Sharper, from the same proved RH: |W(N) − Li(N)| ≤ C·N^(1/2+δ) for every δ > 0, and ≤ C·√N·(log N)² for N ≥ 55 (`walls-meet-rh/WallsMeetRHSharp_v1.0_11-27-2026.lean`: `walls_meet_rh_half`, `walls_meet_rh_sqrt`), with ψ(x) − x = O(x^(1/2+δ)) and O(√x·(log x)³) proven on the way. Sharpest, by a kernel-checked truncated explicit formula: |W(N) − Li(N)| ≤ C·√N·log N for N ≥ 55, von Koch's form (`WallsMeetRHVonKoch.walls_meet_rh_sqrt_log`). From the proved generalized RH, each wing family 6k − 1 and 6k + 1 holds Li(x)/2 + O(√x·(log x)²) primes, and the lead of one over the other is at most C·√x·(log x)² (`WingFamiliesGRH.wing_families_meet_grh`). Schoenfeld's explicit constants are not in these files; his bound with the exact constant 1/(8π) is proven for ψ and θ for every x ≥ 10¹⁵ in [schoenfeld-lean](https://github.com/HaveMindHive/schoenfeld-lean). Check it with `walls-meet-rh/check-walls-meet-rh_v1.0_11-27-2026.sh` inside a built clone of that repo.
- **The digit mirror.** On the line of the base's one (3 in base 2, 11 in base 10), the block mirror of a two-digit number is its reversal exactly when the two digits are neighbours, proven for every base (`DigitMirror.block_mirror_eq_rev_iff`); 67 ↔ 76 is the first prime crossing and a digit mirror.
- **The unit count.** u(n) = n exactly at 2^a and 3·2^a, and u(n) ≠ 2n for every n (`RatioTwoLine.fixed_iff`, `ManyTurns.line_never`), plus the two-point law and laws found by PySR and then proven (`Gems`, `PySRFinds`).
- **Wings.** Every prime past 3 sits on a wing of a wall: p = 6k + f, f = ±1 (`Gems.prime_seat`).

## What was run

| Run | Result |
|---|---|
| Every number from 2 to 10^13 by the wall walk (C: walls of 6 in 2269 s, walls of 30 in 1051 s, fast walls of 30 in 186 s) | 346,065,536,839 primes, equal to `sympy.primepi` |
| Every number from 2 to 10^12 (walls of 6: 185 s; walls of 30: 38.1 s; fast: 10.0 s) | 37,607,912,018 primes, equal to `sympy.primepi` |
| The last 1,000,000,002 seats below 2^64 | 67,611,645 primes; two separate Miller–Rabin base sets agree on every one; every closed seat carries a dividing block; the last is 2^64 − 59 |

## Check it yourself

```
cd lean-mirror-numbers-all
lake exe cache get      # Mathlib build cache
lake build              # builds every module
lake env lean AxiomCheckAll_v1.4_11-27-2026.lean   # prints the axioms of the 422 main theorems
```

The walkers: `facing-code/wall-walk-max_v1.0_11-27-2026.c` (`clang -O3 -o wall-walk-max wall-walk-max_v1.0_11-27-2026.c -lpthread`, then `./wall-walk-max walk 1e11 12`), the faster walls-of-30 walker `facing-code/wall-walk-thirty_v1.0_11-27-2026.c` (`./wall-walk-thirty 1e11 12`), and the Python walkers beside them.

## Licences

Paper: CC BY 4.0. Code and Lean sources: MIT (`LICENSE-CODE-MIT.txt`).
