module
/-
Solution.lean (UNTRUSTED): the statements of Challenge.lean, verbatim, each proved by the MirrorPrimesPattern
library (PrimeHandOff, WallAnyWidth, WallWalkSix). The walk's definitions come from WallWalkSix.
-/
public import Mathlib
public import MirrorPrimesPattern.PrimeHandOff
public import MirrorPrimesPattern.WallAnyWidth
public import MirrorPrimesPattern.WallWalkSix
public import MirrorPrimesPattern.MidpointSeat
public import MirrorPrimesPattern.LongHand
public import MirrorPrimesPattern.SeamHands

@[expose] public section

/-- THE STEP LAW: for odd N >= 5, H(N) - H(N - 2) = (clean splits of the even seat N - 1) - (clean
splits of N). -/
theorem step_law (N : ℕ) (h5 : 5 ≤ N) (hodd : N % 2 = 1) :
    (handCount N : ℤ) - handCount (N - 2) = cleanCount (N - 1) - cleanCount N :=
  SeamHands.step_law N h5 hodd

/-- THE HAND LAW: N in k parts forces a hand exactly when k is odd and the leftover is odd. -/
theorem hand_law (N k : ℕ) (hk : 1 ≤ k) :
    ForcedHand N k ↔ (k % 2 = 1 ∧ leftover N k % 2 = 1) :=
  SeamHands.hand_law N k hk

/-- THE HAND-OFF IN LONG HAND: for primes p > 3 and q = p + 2h (any two such primes, consecutive or not;
h = 0 allowed), the centre p + h splits clean into halves
exactly when the half gap h does not, and splits clean into thirds exactly when the half gap does not. -/
theorem longhand_hand_off (p q h : ℕ) (hp : p.Prime) (hq : q.Prime) (h3 : 3 < p) (hh : q = p + 2 * h) :
    (CleanSplit (p + h) 2 ↔ ¬ CleanSplit h 2) ∧ (CleanSplit (p + h) 3 ↔ ¬ CleanSplit h 3) :=
  LongHand.longhand_hand_off p q h hp hq h3 hh

/-- SEATING THE NEXT PRIME IN LONG HAND: from a prime p > 3, q = p + 2h is the next prime exactly when q
has no clean split into r parts for any prime block r with r * r <= q, and every odd seat p + 2j with
0 < j < h has a clean split into r parts for some prime block r with r * r <= p + 2j. -/
theorem longhand_next_prime (p h : ℕ) (hp : p.Prime) (h3 : 3 < p) (hh : 0 < h) :
    ((p + 2 * h).Prime ∧ ∀ n, p < n → n < p + 2 * h → ¬ n.Prime) ↔
      ((∀ r : ℕ, r.Prime → r * r ≤ p + 2 * h → ¬ CleanSplit (p + 2 * h) r) ∧
        ∀ j, 0 < j → j < h → ∃ r : ℕ, r.Prime ∧ r * r ≤ p + 2 * j ∧ CleanSplit (p + 2 * j) r) :=
  LongHand.longhand_next_prime p h hp h3 hh

/-- A NUMBER WITH NO EQUAL SPLIT IS A PRIME: N >= 2 is prime exactly when it has no clean split into
k parts for 1 < k < N. -/
theorem longhand_prime (N : ℕ) (h2 : 2 ≤ N) :
    N.Prime ↔ ∀ k, 1 < k → k < N → ¬ CleanSplit N k :=
  LongHand.longhand_prime N h2

/-- SEATING AT THE MIDPOINT: from a prime p > 3, q = p + 2h is the next prime exactly when no prime
block r with r * r <= q sits the centre p + h on the mirror seat -h, and for every 0 < j < h some prime
block r with r * r <= p + 2j sits the centre p + j on the mirror seat -j. -/
theorem midpoint_seats_next_prime (p h : ℕ) (hp : p.Prime) (h3 : 3 < p) (hh : 0 < h) :
    ((p + 2 * h).Prime ∧ ∀ n, p < n → n < p + 2 * h → ¬ n.Prime) ↔
      ((∀ r : ℕ, r.Prime → r * r ≤ p + 2 * h → ¬ (((p + h : ℕ) : ℤ) ≡ -(h : ℤ) [ZMOD r])) ∧
        ∀ j, 0 < j → j < h → ∃ r : ℕ, r.Prime ∧ r * r ≤ p + 2 * j ∧
          (((p + j : ℕ) : ℤ) ≡ -(j : ℤ) [ZMOD r])) :=
  MidpointSeat.midpoint_seats_next_prime p h hp h3 hh

/-- THE CENTRE FIXES THE HALF GAP: for primes p > 3 and q = p + 2h (any two such primes, consecutive or not;
h = 0 allowed) with centre m = p + h, the seat of the
centre on the 2- and 3-mirrors fixes the seat of the half gap. -/
theorem centre_fixes_half_gap (p q h m : ℕ) (hp : p.Prime) (hq : q.Prime) (h3 : 3 < p)
    (hh : q = p + 2 * h) (hm : m = p + h) :
    (m % 6 = 0 → h % 2 = 1 ∧ h % 3 ≠ 0) ∧
    (m % 2 = 1 ∧ m % 3 = 0 → h % 2 = 0 ∧ h % 3 ≠ 0) ∧
    (m % 2 = 0 ∧ m % 3 ≠ 0 → h % 2 = 1 ∧ h % 3 = 0) ∧
    (m % 2 = 1 ∧ m % 3 ≠ 0 → h % 6 = 0) :=
  PrimeHandOff.centre_fixes_half_gap p q h m hp hq h3 hh hm

/-- THE HOP AND THE HAND-OFF ARE ONE: for primes 3 < p < q = p + 2h (any two such primes, consecutive or
not), the half gap is h = 3w + 2s with
s in {-1, 0, 1}; w is even exactly when the centre is odd, and s = 0 exactly when the centre is off the
3-mirror. -/
theorem hop_and_hand_off (p q h : ℕ) (hp : p.Prime) (hq : q.Prime) (h3 : 3 < p) (hpq : p < q)
    (hh : q = p + 2 * h) :
    ∃ w s : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧ (h : ℤ) = 3 * w + 2 * s ∧
      (w % 2 = 0 ↔ (p + h) % 2 = 1) ∧ (s = 0 ↔ (p + h) % 3 ≠ 0) :=
  WallAnyWidth.hop_and_hand_off p q h hp hq h3 hpq hh

/-- THE WALL LAW: a prime block r = 6 kr + fr (r >= 5, fr = +-1) closes the seat 6k + f exactly when
k = f fr kr (mod r): each block reads the seats it closes from its own wall index. -/
theorem wall_law (r : ℕ) (hr : r.Prime) (h5 : 5 ≤ r) (kr fr k f : ℤ) (hfr : fr * fr = 1)
    (hrr : (r : ℤ) = 6 * kr + fr) :
    (r : ℤ) ∣ 6 * k + f ↔ (r : ℤ) ∣ k - f * fr * kr :=
  PrimeHandOff.wall_law_prime r hr h5 kr fr k f hfr hrr

/-- THE WALK NAMES THE PRIMES: run from 2 and 3 alone, laying each seat it names as a block, the walk up
to N names exactly the primes from 5 to N, in order. -/
theorem walk_names_the_primes (N : ℕ) :
    walk N = (List.range (N + 1)).filter (fun n => decide (5 ≤ n ∧ n.Prime)) :=
  WallWalkSix.walk_names_the_primes N

/-- THE COUNT: for N >= 3, the seats the walk names up to N, plus the mirrors 2 and 3, are every prime up to N. -/
theorem walk_count (N : ℕ) (hN : 3 ≤ N) : (walk N).length + 2 = Nat.primeCounting N :=
  WallWalkSix.walk_count N hN

/-- THE WALL LAW ON WALLS OF THIRTY: a block r = 30 kr + fr closes the seat 30 k + f exactly when
k = f gr kr (mod r), where gr is the inverse of fr modulo r (r divides fr gr - 1). -/
theorem wall_law_thirty (k f kr fr gr : ℤ) (hg : (30 * kr + fr) ∣ fr * gr - 1) :
    (30 * kr + fr) ∣ 30 * k + f ↔ (30 * kr + fr) ∣ k - f * gr * kr :=
  WallAnyWidth.wall_law_thirty k f kr fr gr hg

/-- THE WALK ON WALLS OF THIRTY: a wing n = 30 k + f (n >= 7, n on one of the eight wings) is prime exactly
when no prime block r prime to 30 with r * r <= n has k = -f m (mod r), m the inverse of 30 modulo r. -/
theorem wall_walk_thirty (k f : ℤ) (n : ℕ) (hn : (n : ℤ) = 30 * k + f) (h7 : 7 ≤ n)
    (hw : n % 30 = 1 ∨ n % 30 = 7 ∨ n % 30 = 11 ∨ n % 30 = 13 ∨
          n % 30 = 17 ∨ n % 30 = 19 ∨ n % 30 = 23 ∨ n % 30 = 29) :
    n.Prime ↔ ∀ r : ℕ, r.Prime → Nat.Coprime r 30 → r * r ≤ n →
      ∀ m : ℤ, (r : ℤ) ∣ 30 * m - 1 → ¬ (r : ℤ) ∣ k + f * m :=
  WallAnyWidth.wall_walk_thirty k f n hn h7 hw

#print axioms step_law
#print axioms hand_law
#print axioms longhand_hand_off
#print axioms longhand_next_prime
#print axioms longhand_prime
#print axioms midpoint_seats_next_prime
#print axioms centre_fixes_half_gap
#print axioms hop_and_hand_off
#print axioms wall_law
#print axioms walk_names_the_primes
#print axioms walk_count
#print axioms wall_law_thirty
#print axioms wall_walk_thirty
