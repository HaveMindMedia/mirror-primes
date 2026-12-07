module

public import Mathlib
public import MirrorPrimesPattern.HandDigits

@[expose] public section

/-!
# The split lattice (Turaq Rayn-McLean, 11-29-2026)

N in k parts with part m is the split point (k, m), k, m >= 1, k * m <= N. Up to x there are
`splitPoints x = ∑_{k=1}^{x} x / k` split points: column k holds the parts 1, ..., x / k.

* `ladder_law`          : for odd N, the hands are read off three rungs of the halving ladder,
                          H(N) = (N + 1) / 2 - (P(N) - 3 P(N / 2) + 2 P(N / 4)), P = splitPoints.
                          The bracket counts the odd k <= N whose part N / k is odd (`oddPart_count`).
* `clean_splits_points` : the clean splits of N (the k in [1, N] that cut N with no leftover) are the
                          new split points at N: P(N) - P(N - 1).
* `prime_iff_two_new_points` : N >= 2 is prime exactly when exactly two new split points land at N.
-/

/-- The number of split points (k, m) with k, m >= 1 and k * m <= x. -/
def splitPoints (x : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 x, x / k

namespace SplitLattice

/-- The split points up to y, read over any column range past y. -/
theorem splitPoints_range (y M : ℕ) (h : y < M) :
    splitPoints y = ∑ k ∈ Finset.range M, y / k := by
  unfold splitPoints
  apply Finset.sum_subset
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro k _ hk
    rw [Finset.mem_Icc] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · exact Nat.div_eq_of_lt (by omega)

/-- Columns 0, ..., 2m - 1 split into even columns 2j and odd columns 2j + 1. -/
theorem sum_range_two_mul (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- The odd columns: the parts of y over odd k = 2j + 1, j < B. -/
def oddCols (B y : ℕ) : ℕ := ∑ j ∈ Finset.range B, y / (2 * j + 1)

/-- Every split point up to y sits in an odd column or is a split point of y / 2 in an even column. -/
theorem splitPoints_halve (B y : ℕ) (hy : y < B) :
    splitPoints y = splitPoints (y / 2) + oddCols B y := by
  rw [splitPoints_range y (2 * B) (by omega), sum_range_two_mul, Finset.sum_add_distrib,
    splitPoints_range (y / 2) B (by omega), oddCols]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.div_div_eq_div_mul]

/-- The parity of each odd-column part, summed: odd columns of N minus twice the odd columns of N / 2. -/
theorem oddCols_parity (B N : ℕ) :
    oddCols B N = 2 * oddCols B (N / 2) + ∑ j ∈ Finset.range B, N / (2 * j + 1) % 2 := by
  unfold oddCols
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [show N / 2 / (2 * j + 1) = N / (2 * j + 1) / 2 by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]]
  exact (Nat.div_add_mod _ 2).symm

/-- THE BRACKET: the number of odd k <= N whose part N / k is odd is P(N) - 3 P(N / 2) + 2 P(N / 4). -/
theorem oddPart_count (N : ℕ) :
    ((∑ j ∈ Finset.range (N + 1), N / (2 * j + 1) % 2 : ℕ) : ℤ) =
      (splitPoints N : ℤ) - 3 * splitPoints (N / 2) + 2 * splitPoints (N / 4) := by
  have h1 := splitPoints_halve (N + 1) N (by omega)
  have h2 := splitPoints_halve (N + 1) (N / 2) (by omega)
  have h3 := oddCols_parity (N + 1) N
  rw [Nat.div_div_eq_div_mul, show 2 * 2 = 4 from rfl] at h2
  omega

/-- One odd column 2j + 1 at odd N: a hand (3 <= k < N, even part) or an odd part, exactly when
2j + 1 <= N. -/
theorem column_point (N j : ℕ) (hN : N % 2 = 1) :
    (if 3 ≤ 2 * j + 1 ∧ 2 * j + 1 < N ∧ N / (2 * j + 1) % 2 = 0 then 1 else 0) +
      N / (2 * j + 1) % 2 = if 2 * j + 1 ≤ N then 1 else 0 := by
  rcases (by omega : N < 2 * j + 1 ∨ N = 2 * j + 1 ∨ j = 0 ∨ (1 ≤ j ∧ 2 * j + 1 < N)) with
    h | h | h | h
  · rw [Nat.div_eq_of_lt h]; split_ifs <;> omega
  · rw [← h, Nat.div_self (by omega)]; split_ifs <;> omega
  · subst h; rw [show 2 * 0 + 1 = 1 from rfl, Nat.div_one]; split_ifs <;> omega
  · have := Nat.mod_two_eq_zero_or_one (N / (2 * j + 1))
    split_ifs <;> omega

/-- Hands plus odd parts: for odd N, H(N) + #{odd k <= N : N / k odd} = (N + 1) / 2. -/
theorem hands_add_oddParts (N : ℕ) (hN : N % 2 = 1) :
    handCount N + ∑ j ∈ Finset.range (N + 1), N / (2 * j + 1) % 2 = (N + 1) / 2 := by
  classical
  -- the hands, read over the columns 0, ..., 2N + 1
  have hH : handCount N = ∑ k ∈ Finset.range (2 * (N + 1)),
      (if 3 ≤ k ∧ k % 2 = 1 ∧ k < N ∧ N / k % 2 = 0 then 1 else 0) := by
    unfold handCount
    rw [Finset.card_filter]
    apply Finset.sum_subset_zero_on_sdiff
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_range] at hk
      rw [if_neg (by omega)]
    · intro k hk
      rw [Finset.mem_range] at hk
      by_cases hk3 : 3 ≤ k ∧ k % 2 = 1
      · simp only [hk3, true_and, hk, HandDigits.hand_in_part_odd N k hN hk3.2]
      · rw [if_neg (fun h => hk3 ⟨h.1, h.2.1⟩), if_neg (fun h => hk3 ⟨h.1, h.2.1⟩)]
  rw [hH, sum_range_two_mul, ← Finset.sum_add_distrib]
  have hcol : ∀ j ∈ Finset.range (N + 1),
      ((if 3 ≤ 2 * j ∧ 2 * j % 2 = 1 ∧ 2 * j < N ∧ N / (2 * j) % 2 = 0 then 1 else 0) +
        (if 3 ≤ 2 * j + 1 ∧ (2 * j + 1) % 2 = 1 ∧ 2 * j + 1 < N ∧ N / (2 * j + 1) % 2 = 0
          then 1 else 0) + N / (2 * j + 1) % 2) = if 2 * j + 1 ≤ N then 1 else 0 := by
    intro j _
    rw [if_neg (by omega), zero_add, ← column_point N j hN]
    congr 2
    apply propext; omega
  rw [Finset.sum_congr rfl hcol, ← Finset.card_filter]
  rw [show (Finset.range (N + 1)).filter (fun j => 2 * j + 1 ≤ N) = Finset.range ((N + 1) / 2) by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  exact Finset.card_range _

/-- THE LADDER LAW: for odd N, the hands of N are read off the split points on three rungs of the
halving ladder N, N / 2, N / 4:  H(N) = (N + 1) / 2 - (P(N) - 3 P(N / 2) + 2 P(N / 4)). -/
theorem ladder_law (N : ℕ) (hN : N % 2 = 1) :
    (handCount N : ℤ) = ((N + 1) / 2 : ℕ) -
      ((splitPoints N : ℤ) - 3 * splitPoints (N / 2) + 2 * splitPoints (N / 4)) := by
  rw [← oddPart_count, ← hands_add_oddParts N hN]
  push_cast; ring

/-- The new split points at N are the clean splits of N, as a sum: P(N) = P(N - 1) + #{k | k cuts N}. -/
theorem splitPoints_step (N : ℕ) (hN : 1 ≤ N) :
    splitPoints N = splitPoints (N - 1) + ((Finset.Icc 1 N).filter (· ∣ N)).card := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel, splitPoints_range (n + 1) (n + 2) (by omega),
    splitPoints_range n (n + 2) (by omega), Finset.card_filter]
  simp only [Nat.succ_div (a := n)]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.range_eq_Ico]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
  · intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Icc] at hk
    have hk0 : k = 0 := by omega
    subst hk0; simp
  · intros; rfl

/-- CLEAN SPLITS ARE NEW SPLIT POINTS: the k in [1, N] that cut N with no leftover number
P(N) - P(N - 1). -/
theorem clean_splits_points (N : ℕ) (hN : 1 ≤ N) :
    ((Finset.Icc 1 N).filter (· ∣ N)).card = splitPoints N - splitPoints (N - 1) := by
  rw [splitPoints_step N hN]; omega

theorem filter_eq_divisors (N : ℕ) (hN : 1 ≤ N) :
    (Finset.Icc 1 N).filter (· ∣ N) = N.divisors := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
  · rintro ⟨hd, hN0⟩
    have := Nat.le_of_dvd (by omega) hd
    have : k ≠ 0 := by rintro rfl; simp at hd; omega
    exact ⟨⟨by omega, by omega⟩, hd⟩

/-- PRIMES IN THE SPLIT LATTICE: N >= 2 is prime exactly when exactly two new split points land at N
(the splits into 1 part and into N parts). -/
theorem prime_iff_two_new_points (N : ℕ) (hN : 2 ≤ N) :
    N.Prime ↔ splitPoints N - splitPoints (N - 1) = 2 := by
  rw [← clean_splits_points N (by omega), filter_eq_divisors N (by omega)]
  constructor
  · intro hp
    rw [hp.divisors, Finset.card_pair (by omega)]
  · intro hc
    have hsub : ({1, N} : Finset ℕ) ⊆ N.divisors := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [Nat.mem_divisors] <;> omega
    have heq : ({1, N} : Finset ℕ) = N.divisors :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hc, Finset.card_pair (by omega)])
    refine Nat.prime_def.2 ⟨hN, fun m hm => ?_⟩
    have : m ∈ N.divisors := Nat.mem_divisors.2 ⟨hm, by omega⟩
    rw [← heq] at this
    simpa using this

/-! Small checks: P(11) = 29, P(5) = 10, P(2) = 3, so H(11) = 6 - (29 - 30 + 6) = 1; 13 gets two new points. -/
example : splitPoints 11 = 29 := by decide
example : splitPoints 5 = 10 := by decide
example : (handCount 11 : ℤ) = 1 := by
  rw [ladder_law 11 (by norm_num)]; decide
example : splitPoints 13 - splitPoints 12 = 2 := by decide

end SplitLattice

#print axioms SplitLattice.ladder_law
#print axioms SplitLattice.clean_splits_points
#print axioms SplitLattice.prime_iff_two_new_points
