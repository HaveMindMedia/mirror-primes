module
/-
Challenge.lean (TRUSTED, Mathlib-only): Turaq Rayn-McLean's laws between two primes (the hand-off,
the centre and half gap, the hop) and the walk that names the primes from 2 and 3 alone. The walk is
defined here in full (onWing, wallOf, lands, walk), with the seam long hand (leftover, seamTerm, longHand,
IsForm, CleanSplit) and its hands (SelfMirror, ForcedHand, handCount, cleanCount); the Solution must define them identically. Each
statement has proof `sorry`; Solution.lean proves them from MirrorPrimesPattern.
-/
public import Mathlib

@[expose] public section

/-- A wing of a wall of 6: n = 6k + 1 or n = 6k - 1. -/
def onWing (n : ℕ) : Bool := n % 6 == 1 || n % 6 == 5

/-- The wall and facing of a seat: n = 6k + f with f = +1 or -1. -/
def wallOf (n : ℕ) : ℤ × ℤ := if n % 6 = 1 then ((n / 6 : ℕ), 1) else ((n / 6 : ℕ) + 1, -1)

/-- The wall law: block r = 6 kr + fr lands on the seat n = 6k + f when k = f fr kr (mod r). -/
def lands (r n : ℕ) : Bool :=
  ((wallOf n).1 - (wallOf n).2 * (wallOf r).2 * (wallOf r).1) % (r : ℤ) == 0

/-- The wall walk up to N, from 2 and 3 alone: the seats it has named, in order. -/
def walk : ℕ → List ℕ
  | 0 => []
  | N + 1 =>
    if decide (5 ≤ N + 1) && onWing (N + 1) &&
        (walk N).all (fun r => !decide (r * r ≤ N + 1) || !lands r (N + 1))
    then walk N ++ [N + 1] else walk N

/-- The leftover of N in k parts. -/
def leftover (N k : ℕ) : ℕ := N - k * (N / k)

/-- The term of seam i in the form S of N in k parts: the place of its member, or 0 for a clean cut. -/
def seamTerm (N k : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  if i ∈ S then i * (N / k) + (S.filter (· < i)).card + 1 else 0

/-- The long hand of N in k parts with filled seams S: part, seam, part, ..., part (2k - 1 terms). -/
def longHand (N k : ℕ) (S : Finset ℕ) : List ℕ :=
  (List.range k).flatMap (fun i => if i + 1 < k then [N / k, seamTerm N k S (i + 1)] else [N / k])

/-- A form of N in k parts: its filled seams are seams 1 .. k - 1, as many as the leftover. -/
def IsForm (N k : ℕ) (S : Finset ℕ) : Prop := S ⊆ Finset.Ioo 0 k ∧ S.card = leftover N k

/-- A clean split of N into k parts: a form whose every seam term is 0. -/
def CleanSplit (N k : ℕ) : Prop :=
  ∃ S : Finset ℕ, IsForm N k S ∧ ∀ i ∈ Finset.Ioo 0 k, seamTerm N k S i = 0

/-- A form of N in k parts that is its own mirror: its filled seams are carried onto themselves by
seam i ↦ seam k - i. -/
def SelfMirror (N k : ℕ) : Prop :=
  ∃ S : Finset ℕ, IsForm N k S ∧ S.image (fun i => k - i) = S

/-- N in k parts forces a hand: no form of it is its own mirror. -/
def ForcedHand (N k : ℕ) : Prop := ¬ SelfMirror N k

open Classical in
/-- H(N): the number of odd k with 3 <= k < N for which N in k parts forces a hand. -/
noncomputable def handCount (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun k => 3 ≤ k ∧ k % 2 = 1 ∧ ForcedHand N k)).card

open Classical in
/-- The clean splits of n over odd k with 3 <= k < n. -/
noncomputable def cleanCount (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun k => 3 ≤ k ∧ k % 2 = 1 ∧ CleanSplit n k)).card

/-- THE STEP LAW: for odd N >= 5, H(N) - H(N - 2) = (clean splits of the even seat N - 1) - (clean
splits of N). -/
theorem step_law (N : ℕ) (h5 : 5 ≤ N) (hodd : N % 2 = 1) :
    (handCount N : ℤ) - handCount (N - 2) = cleanCount (N - 1) - cleanCount N := by
  sorry

/-- THE HAND LAW: N in k parts forces a hand exactly when k is odd and the leftover is odd. -/
theorem hand_law (N k : ℕ) (hk : 1 ≤ k) :
    ForcedHand N k ↔ (k % 2 = 1 ∧ leftover N k % 2 = 1) := by
  sorry

/-- THE HAND-OFF IN LONG HAND: for primes p > 3 and q = p + 2h (any two such primes, consecutive or not;
h = 0 allowed), the centre p + h splits clean into halves
exactly when the half gap h does not, and splits clean into thirds exactly when the half gap does not. -/
theorem longhand_hand_off (p q h : ℕ) (hp : p.Prime) (hq : q.Prime) (h3 : 3 < p) (hh : q = p + 2 * h) :
    (CleanSplit (p + h) 2 ↔ ¬ CleanSplit h 2) ∧ (CleanSplit (p + h) 3 ↔ ¬ CleanSplit h 3) := by
  sorry

/-- SEATING THE NEXT PRIME IN LONG HAND: from a prime p > 3, q = p + 2h is the next prime exactly when q
has no clean split into r parts for any prime block r with r * r <= q, and every odd seat p + 2j with
0 < j < h has a clean split into r parts for some prime block r with r * r <= p + 2j. -/
theorem longhand_next_prime (p h : ℕ) (hp : p.Prime) (h3 : 3 < p) (hh : 0 < h) :
    ((p + 2 * h).Prime ∧ ∀ n, p < n → n < p + 2 * h → ¬ n.Prime) ↔
      ((∀ r : ℕ, r.Prime → r * r ≤ p + 2 * h → ¬ CleanSplit (p + 2 * h) r) ∧
        ∀ j, 0 < j → j < h → ∃ r : ℕ, r.Prime ∧ r * r ≤ p + 2 * j ∧ CleanSplit (p + 2 * j) r) := by
  sorry

/-- A NUMBER WITH NO EQUAL SPLIT IS A PRIME: N >= 2 is prime exactly when it has no clean split into
k parts for 1 < k < N. -/
theorem longhand_prime (N : ℕ) (h2 : 2 ≤ N) :
    N.Prime ↔ ∀ k, 1 < k → k < N → ¬ CleanSplit N k := by
  sorry

/-- SEATING AT THE MIDPOINT: from a prime p > 3, q = p + 2h is the next prime exactly when no prime
block r with r * r <= q sits the centre p + h on the mirror seat -h, and for every 0 < j < h some prime
block r with r * r <= p + 2j sits the centre p + j on the mirror seat -j. -/
theorem midpoint_seats_next_prime (p h : ℕ) (hp : p.Prime) (h3 : 3 < p) (hh : 0 < h) :
    ((p + 2 * h).Prime ∧ ∀ n, p < n → n < p + 2 * h → ¬ n.Prime) ↔
      ((∀ r : ℕ, r.Prime → r * r ≤ p + 2 * h → ¬ (((p + h : ℕ) : ℤ) ≡ -(h : ℤ) [ZMOD r])) ∧
        ∀ j, 0 < j → j < h → ∃ r : ℕ, r.Prime ∧ r * r ≤ p + 2 * j ∧
          (((p + j : ℕ) : ℤ) ≡ -(j : ℤ) [ZMOD r])) := by
  sorry

/-- THE CENTRE FIXES THE HALF GAP: for primes p > 3 and q = p + 2h (any two such primes, consecutive or not;
h = 0 allowed) with centre m = p + h, the seat of the
centre on the 2- and 3-mirrors fixes the seat of the half gap. -/
theorem centre_fixes_half_gap (p q h m : ℕ) (hp : p.Prime) (hq : q.Prime) (h3 : 3 < p)
    (hh : q = p + 2 * h) (hm : m = p + h) :
    (m % 6 = 0 → h % 2 = 1 ∧ h % 3 ≠ 0) ∧
    (m % 2 = 1 ∧ m % 3 = 0 → h % 2 = 0 ∧ h % 3 ≠ 0) ∧
    (m % 2 = 0 ∧ m % 3 ≠ 0 → h % 2 = 1 ∧ h % 3 = 0) ∧
    (m % 2 = 1 ∧ m % 3 ≠ 0 → h % 6 = 0) := by
  sorry

/-- THE HOP AND THE HAND-OFF ARE ONE: for primes 3 < p < q = p + 2h (any two such primes, consecutive or
not), the half gap is h = 3w + 2s with
s in {-1, 0, 1}; w is even exactly when the centre is odd, and s = 0 exactly when the centre is off the
3-mirror. -/
theorem hop_and_hand_off (p q h : ℕ) (hp : p.Prime) (hq : q.Prime) (h3 : 3 < p) (hpq : p < q)
    (hh : q = p + 2 * h) :
    ∃ w s : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧ (h : ℤ) = 3 * w + 2 * s ∧
      (w % 2 = 0 ↔ (p + h) % 2 = 1) ∧ (s = 0 ↔ (p + h) % 3 ≠ 0) := by
  sorry

/-- THE WALL LAW: a prime block r = 6 kr + fr (r >= 5, fr = +-1) closes the seat 6k + f exactly when
k = f fr kr (mod r): each block reads the seats it closes from its own wall index. -/
theorem wall_law (r : ℕ) (hr : r.Prime) (h5 : 5 ≤ r) (kr fr k f : ℤ) (hfr : fr * fr = 1)
    (hrr : (r : ℤ) = 6 * kr + fr) :
    (r : ℤ) ∣ 6 * k + f ↔ (r : ℤ) ∣ k - f * fr * kr := by
  sorry

/-- THE WALK NAMES THE PRIMES: run from 2 and 3 alone, laying each seat it names as a block, the walk up
to N names exactly the primes from 5 to N, in order. -/
theorem walk_names_the_primes (N : ℕ) :
    walk N = (List.range (N + 1)).filter (fun n => decide (5 ≤ n ∧ n.Prime)) := by
  sorry

/-- THE COUNT: for N >= 3, the seats the walk names up to N, plus the mirrors 2 and 3, are every prime up to N. -/
theorem walk_count (N : ℕ) (hN : 3 ≤ N) : (walk N).length + 2 = Nat.primeCounting N := by
  sorry

/-- THE WALL LAW ON WALLS OF THIRTY: a block r = 30 kr + fr closes the seat 30 k + f exactly when
k = f gr kr (mod r), where gr is the inverse of fr modulo r (r divides fr gr - 1). -/
theorem wall_law_thirty (k f kr fr gr : ℤ) (hg : (30 * kr + fr) ∣ fr * gr - 1) :
    (30 * kr + fr) ∣ 30 * k + f ↔ (30 * kr + fr) ∣ k - f * gr * kr := by
  sorry

/-- THE WALK ON WALLS OF THIRTY: a wing n = 30 k + f (n >= 7, n on one of the eight wings) is prime exactly
when no prime block r prime to 30 with r * r <= n has k = -f m (mod r), m the inverse of 30 modulo r. -/
theorem wall_walk_thirty (k f : ℤ) (n : ℕ) (hn : (n : ℤ) = 30 * k + f) (h7 : 7 ≤ n)
    (hw : n % 30 = 1 ∨ n % 30 = 7 ∨ n % 30 = 11 ∨ n % 30 = 13 ∨
          n % 30 = 17 ∨ n % 30 = 19 ∨ n % 30 = 23 ∨ n % 30 = 29) :
    n.Prime ↔ ∀ r : ℕ, r.Prime → Nat.Coprime r 30 → r * r ≤ n →
      ∀ m : ℤ, (r : ℤ) ∣ 30 * m - 1 → ¬ (r : ℤ) ∣ k + f * m := by
  sorry
