# The Wall Walk

Method and code: Turaq Rayn-McLean.

There is no single formula for the primes pattern. It is a method. Every prime makes its own ripples and has its own formula, and the method is how the pattern is constructed from them. Primes are seated without checking up to the prime: each prime is named from the midpoint. The seat is read from the closures the blocks have already laid, never by dividing the seat.

**The offset number line.** Lay the number line against its mirror at an offset Q, so that n on the standard line faces Q − n on the mirror line. At Q = 11, 5 faces 6, 7 faces 4, 3 faces 8, and 11 faces 0. The middle of the offset, Q/2, is the midpoint, where the two lines meet.

**The midpoint of a split.** Two neighbouring primes p < q face each other on the offset line Q = p + q, with midpoint m = (p + q)/2. The walker leaves p with the blocks laid. Standing at x, it is the midpoint of the offset line Q = 2x, where p faces the seat 2x − p, read from the closures already laid. The first open seat p faces is q, and p faces it when the walker stands on the midpoint. From 23: 25 is closed by 5, 27 by 3, and at 26 the walker faces 29, open. 29 is named from the midpoint, 26. The midpoint run is in https://github.com/HaveMindHive/mirror-numbers, and its proof for every split, `MidpointSeat.midpoint_seats_next_prime`, is in https://github.com/HaveMindHive/mirror-primes-pattern-lean with the two theorems this finder runs on.

**This finder** counts every prime up to a top with the same blocks. Each block, a prime the walk has already named, reads the seats it closes from its own wall index by the wall law, and every prime the walk names becomes a block for the seats further out. The disqualifier closes seats in bulk and never tests one. The laser reads what survives and touches 1.00 seat per prime found. Every closure comes from the wall law and the block turns, with no division in the walk. On an Apple M4 with 16 cores it counts the 346,065,536,839 primes up to 10^13 in 110.6 s (primesieve 12.18: 120.2 s), exact.

## The code

The disqualifier closes seats in bulk and never tests one: small blocks are laid as patterns by the wall law, middle blocks walk strands, and large blocks walk their plain turn. The laser reads only what survives, 64 seats at a time, and jumps straight to each survivor. For speed the code lays seats in groups of 30, at 30k + f with f in {1, 7, 11, 13, 17, 19, 23, 29}; block r = 30k_r + f_r closes seat f of group k exactly when k ≡ k_r + 30⁻¹(f_r − f) (mod r). This form is exact for every block from 7 up. The shorter k ≡ f · f_r⁻¹ · k_r agrees wherever k_r is nonzero, but is undefined at wall 0, where a block below 30 sits inside the first wall and f_r = r has no inverse.

Proven in Lean 4 for every size: `wall_law_thirty` and `wall_walk_thirty` in https://github.com/HaveMindHive/mirror-primes-pattern-lean (checked by leanprover/comparator and by the Palomar preflight on every push). Paper: https://doi.org/10.5281/zenodo.24515599

## Results
Apple M4 with 16 cores, all cores used, alternating runs, counts checked against the known values:

| count every prime up to | wall walk | primesieve 12.18 | count |
|---|---|---|---|
| 10^11 | 0.55 s | 0.69 s | 4,118,054,813 |
| 10^12 | 6.95 s (avg of 3) | 8.28 s (avg of 3) | 37,607,912,018 |
| 10^13 | 110.6 s | 120.2 s | 346,065,536,839 |

Tries per prime up to 10^10: 9.23 landings plus 1.00 seat touched.

Run the race yourself:
```
clang -O3 -mcpu=native -o wall-walk wall-walk.c -lpthread
brew install primesieve
python3 bench.py          # races 10^10, 10^11, 10^12
python3 bench.py --1e13   # adds the 10^13 race from the table
```
Usage: `./wall-walk TOP THREADS` prints the count of primes up to each power of ten and up to TOP.

## Notes
- Borrowed layout, credited: cache-sized pieces, pre-laid patterns and popcount counting are standard in segmented prime counters such as primesieve. No outside code is used.
- Exact at every top tested, up to 10^13. Above about 1.1·10^12 its stretches grow; tuning for higher ranges is next.
- primesieve is a superb, mature tool. This is day one of the wall walk.

Method and code: Turaq Rayn-McLean. License: MIT.
