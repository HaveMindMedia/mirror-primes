# The Mirror Primes Pattern

An original method by Turaq Rayn-McLean for the pattern of the primes, machine-checked in Lean 4 with Mathlib. No `sorry`; only the three standard axioms.

## The idea

This method does not stand on a number and ask about it. It builds the primes from the seats. Starting from 2 and 3 alone, the wall walk names each prime in order and lays it down as a block. By the wall law, a block knows every seat it will land on further out the moment it is laid. So every seat is decided by blocks the walk laid long before it, all at or below the seat's square root, and the next prime is read from the centre and half gap of the last one.

The same construction, written in the seam long hand, carries the structure of the pattern:
- the hands each split forces;
- how those hands change from seat to seat;
- the period the blocks lay down, with its two unlike centres;
- how each new block nests into that period;
- the hand words written by the digits of a fraction.

Every prime makes its own ripples, and the method shows how the pattern is built from them.

## How it works

**1. Seat by seat, from 2 and 3.** Write every seat past 3 as 6k + f, with facing f = +1 or -1. A block r = 6k_r + f_r lands on seat 6k + f exactly when

    k = f · f_r · k_r  (mod r)          (wall_law)

The landing phase is the block's own signed wall index, so once a prime is named, every seat it will ever land on is known. The walk reads only its own blocks and this law. It names exactly the primes, in order (`walk_names_the_primes`, `walk_count`). The same law holds for walls of any width W, including walls of 30 and 210.

**2. The next prime, read from the centre, with the walk's own blocks.** From a prime p > 3 and a half gap h > 0, q = p + 2h is the next prime exactly when:
- no block the walk has laid that reaches q (r·r <= q) sits the centre p + h on the mirror seat -h;
- for every odd seat p + 2j in between, some block the walk has laid that reaches it sits the centre p + j on the mirror seat -j.

This is `walk_seats_next_prime`. Every block it reads is laid before the walk reaches q: the walk up to √q is the opening stretch of the walk up to q - 1 (`laid_before_reached`). The centre's own seat also fixes the shape of the half gap (`centre_fixes_half_gap`, `hop_and_hand_off`).

**3. The seam long hand and its hands.** N in k parts is written as part, seam, part, ... (2k - 1 terms). The leftover sits one member per seam. A split forces a hand when none of its forms is its own mirror. The hands obey exact laws, below, that tie every seat to its neighbours.

**4. The period.** The open seats of the blocks up to R repeat with period P_R. Under the mirror N to P_R - N, the open seats read the same both ways and the hand word turns over. Each new block nests the period as r copies, with exactly one strike per open seat.

**5. Reading far seats.** A far seat's hands are read from three split counts on the halving ladder, with no walk and no blocks.

## First presented and proven here

These laws come from the author's construction and are stated and proven for the first time in this library. Hypotheses are given in full.

- **Hand law** (`hand_law`): for k >= 1, N in k parts forces a hand exactly when k is odd and the leftover is odd.
- **Step law** (`step_law`): for odd N >= 5, H(N) - H(N - 2) = (clean splits of the even seat N - 1) - (clean splits of N). At a prime seat N has no clean split, so H never falls there.
- **Pair law** (`pair_law`): for every N, H(N) + H(N - 1) = ceil(N/2) minus the odd divisor count of N.
- **Hand balance and neighbours** (`hand_balance`, `neighbour_law`, `hand_transport`): how the signed hands pass between neighbouring seats and between primes.
- **Mirror point** (`mirror_point`): for odd N and k >= 1, N splits clean into k parts exactly when N mod 2k = k.
- **Ladder hand word** (`halving_ladder_hands`): for odd k, the hands of floor(N/2^i) in k parts are the binary digits of N XOR floor(N/k). One operation writes the whole ladder.
- **Digits as hands** (`doubling_ladder_digit`): for even base b, odd k and j >= 1, the hand of b^j N in k parts is the parity of the j-th base-b digit of N/k after the point.
- **Period and flip of the hand word, in every base** (`base_hands_period`, `base_hands_flip`): for odd k and any base b,
  - the hands of the ladder b^j N repeat after d steps whenever b^d leaves 1 on k;
  - when k >= 3, k does not cut N clean, and b^h leaves k - 1 on k (the 1 = -1 point), every hand turns over after h steps. At that point the base and the block share nothing (`coprime_of_one_eq_neg_one`).
  The base-2 forms are `doubling_hands_period`, `doubling_hands_flip`.
- **Turned hand word** (`Periodicity`): the hands of P - N are the turned hands of N across the period.
- **Nesting** (`PeriodicityNesting`): each new block lays r copies of the period, one strike per open seat. The strike phase is the wall law read at width P.
- **Ladder law** (`ladder_law`): for odd N, H(N) = (N+1)/2 - (S(N) - 3 S(N/2) + 2 S(N/4)), where S(x) counts the split points (k, m) with k·m <= x.
- **Rung mean** (`rung_mean`): on rung v >= 1 of the ladder (the seats N_t = 2^(v+1) t + 2^v - 1, ending in exactly v binary ones), the wave E(N) = H(N) - N(1 - ln 2)/2 steps from N_t to N_t + 2 by (ln 2 / 2)(2 - v) on average: |sum_{t<=T} [E(N_t + 2) - E(N_t)] - (T + 1)(ln 2 / 2)(2 - v)| <= 12 sqrt(2^v (T + 1)) + 3 · 2^v.
- **Hand line** (`hand_line_sharp`): for every odd N, |H(N) - N(1 - ln 2)/2| <= sqrt(N) + 3/2. Past the split, the falling part counts and the smooth N/(2(m + 1)) are two alternating totals of the same sign, so they differ by at most the larger first term. (`hand_line` is the earlier bound (3/2) sqrt(N) + 3/2.)
- **Half hand** (`half_hand`): for odd N >= 3, 2 H(N) + c(N) + 1 + B(N) + B(N - 1) = N, where c counts the clean splits and B the odd parts. Measured from the midpoint (B(N) + B(N - 1))/2, each clean split costs exactly half a hand.
- **Doubling a seat** (`cleanCount_double`): for odd n >= 3 and v >= 1, the seat 2^v n has exactly one more clean split than n.
- **The long hand read from the other end** (`seam_mirror_sum`): for a form S of N in k parts and a filled seam i, the term of seam i in S and the term of the mirror seam k - i in the mirror form add to N + 1.
- **The hand-off share at every stack** (`stack_share`, `stack_share_ratio`): for any finite set S of blocks >= 5 and a block r >= 5 not in S, over one full turn of 6 (prod S) r, the off classes whose hand-off seat is on no block of S number 2 (r - 1) prod (p - 2), and block r takes exactly 2 prod (p - 2) of them: the share 1/(r - 1). The turns of 210 and 2310 are the cases S = {5}, r = 7 and S = {5, 7}, r = 11.
- **Hand-off** (`longhand_hand_off`): for any two primes p > 3 and q = p + 2h, the centre p + h splits clean into halves exactly when h does not, and into thirds exactly when h does not.

## Full list of proven results

**The walk** (`WallWalkSix`, `MidpointSeat`, `WalkSeating`): `wall_law`, `walk_names_the_primes`, `walk_count`, `walk_seats_next_prime`, `laid_before_reached`, `walk_prefix`, `midpoint_seats_next_prime`, `longhand_next_prime`, `longhand_prime`.

**The long hand and its hands:** `hand_law`, `step_law`, `pair_law`, `hand_balance`, `neighbour_law`, `hand_transport`, `mirror_point`, `longhand_hand_off`, `centre_fixes_half_gap`, `hop_and_hand_off`.

**The period** (`Periodicity`, `PeriodicityNesting`, `PeriodicityGaps`): the period and its two unlike centres, nesting, the equal share of every hand word, and the gap law at every reach (`gap_law_every_reach`): with r the next block, the gaps of size g at reach r number (r - 1) times the gaps of size g before when r divides g and (r - 2) times them otherwise, plus the joined gaps of size g. A struck seat joins its gap to the far gap from its end: the distance to the first later open seat not at a multiple of r. When no old gap is a multiple of r the joined gaps are the neighbouring pairs and the law reads (r - 2)(gaps of size g) + (pairs adding to g) (`gap_law`, `joinCount_eq_pairCount`).

**Hands from the digits** (`HandDigits`): `hand_in_part`, `hand_wing_even_row`, `halving_ladder_hands`, `doubling_ladder_digit`, `doubling_hands_period`, `doubling_hands_flip`, `base_hands_period`, `base_hands_flip`, `coprime_of_one_eq_neg_one`.

**The seat read as its own block** (`SelfProvingSeat`): `seat_proves_itself`. Take F dividing N - 1 with N < F^2. For each prime q dividing F, suppose some base's ripple comes round at N - 1 but not at (N - 1)/q. Then N is prime. In the method, F is the part of N - 1 laid by the walk's blocks, and this is the walk's step past its laid reach.

**The split points and the hand line** (`SplitLattice`, `HandLine`, `HandWave`, `HandLadderMean`): `ladder_law`, `prime_iff_two_new_points` (N is prime exactly when S(N) - S(N - 1) = 2), `hand_line`, `hand_line_sharp`, `half_hand`, `oddParts_alt`, `cleanCount_double`, `ladder_step_rung`, the mean step on the first rung (`ladder_one_mean`), and the mean step on every rung (`rung_mean`).

**The gap** (`GapLaw`): for a prime p >= 5 with next prime q = p + 2h, three readings each give the half gap h exactly.
- **G3, the blocks** (`gap_law_blocks`): h is the least j >= 1 that no block in reach lands on. Block k (odd, k >= 3) lands its mirror on the half gap at -p(k + 1)/2 read at k. It is in reach of j when 3k <= p + 2j, so the reach grows by ratio with the seat.
- **G1, the clean splits** (`gap_law_clean_splits`): h is the least j >= 1 with c(p + 2j) = 0, where c(N) = S(N) - S(N - 1) - 2 counts the split points.
- **G2, the pair climb** (`gap_law_pair_climb`): with P(N) = H(N) + H(N - 1), the climb P(p + 2j) - P(p) never passes j, and h is the first j where it reaches j.

**The comb layers** (`CombLayer`): for a drum set P of distinct primes (the pins), over one full turn of the drum:
- `k_seat_layer`: the seats x with x + h open for every offset h in H number prod over q of (q - nu_q(H)), where nu_q(H) counts the distinct landings of H on pin q.
- `pair_layer`: the seats n with n and n + g both open number prod over q of (q - w_q(g)), with w_q(g) = 1 when q divides g and 2 otherwise.
- `gap_layer`: the gap reading of size g over one turn is an exact alternating stack of these layers.

**Mirror clocks** (`MirrorClocks`): the mirror of x in base b is x with its digits read the other way round.
- `mirror_digit_law`, `mirror_reads_at_inverse`: the number reads its digits at b, and the mirror reads the same digits at 1/b. Modulo any q where b has an inverse b', the mirror is b^(n-1) times the digits read at b'.
- `mirror_clock_minus`, `mirror_clock_plus`, `clock_dvd_mirror_iff`: the first layer of clocks. When q divides b - 1 the mirror is x on the clock; when q divides b + 1 it is (-1)^(n-1) x. Either way q divides the mirror exactly when q divides x.
- `offset_shield`: for a first-layer clock q of base b, a prime p > q, and an offset c < p that q divides, q never divides the mirror of p - c.
- `opposite_classes_three`: on the clock of 3 (base 10, and every base with 3 dividing b - 1 or b + 1), offsets 1 and 2 mod 3 never give two mirrors that are both primes above 3.
- `mirror_two_ends`, `two_ends_clock`: the bottom digit a goes to the top place with weight w = b^m, so the clock reads the mirror of a + b y as a w + mirror(y).

**The wall law at any width** (`WallAnyWidth`): `wall_law_width`, `wall_law_inverse`, `walk_width`, `wall_walk_width`, `prime_count_walls`; on walls of thirty, `wall_law_thirty` and `wall_walk_thirty`.

## Open, not yet in Lean

- The hand line at (1/2) sqrt(N). Over odd N up to 10^8 the error never exceeds (1/2) sqrt(N); the largest ratio, 0.4928, falls at N = 65. Proven: sqrt(N) + 3/2.

## Checking it

- Toolchain `leanprover/lean4:v4.36.0-rc2`, Mathlib `v4.36.0-rc2`.
- `Challenge.lean` states the thirteen compared theorems (including `wall_law_thirty` and `wall_walk_thirty`, the two laws the wall walk finder runs on); `Solution.lean` proves them from the library; `comparator.json` selects them. Checked by [leanprover/comparator](https://github.com/leanprover/comparator) on the Lean kernel and nanoda (`comparator-log_v1.1_11-29-2026.txt`).
- Plain-language statements of every compared theorem: `formalization.yaml`.
- Build: `lake exe cache get && lake build`.

## Papers

- *Seams, Hands and the Compound Skew*, https://doi.org/10.5281/zenodo.24642414
- *1 x 1 = 2 and 0/0 = 1: A Counting System in Which No Unit Is Lost, with a Fold Notation for Numbers*, https://doi.org/10.5281/zenodo.24515599

## Credits

The method, the construction, the notation and the results are Turaq Rayn-McLean's own. The Lean proofs were written and machine-checked with Claude (Anthropic) under his direction.

Licence: MIT (`LICENSE`).
