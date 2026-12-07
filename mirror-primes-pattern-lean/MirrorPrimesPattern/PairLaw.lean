module

public import Mathlib
public import MirrorPrimesPattern.SeamHands

@[expose] public section

/-!
# The pair law for hands (Turaq Rayn-McLean, long hand, 11-29-2026)

Read N and its neighbour N - 1 together. For each odd k, exactly one of the two leftovers N mod k and
(N - 1) mod k is odd, unless N splits clean into k parts (then N mod k = 0 and (N - 1) mod k = k - 1 are
both even). So the hands of the pair count every odd k up to N, less the clean odd splits of N:

* `pair_law` : for every N, H(N) + H(N - 1) = (N + 1) / 2 - (number of odd k with a clean split of N
               into k parts).
* `oddDivCount_eq` : that count is the number of odd divisors of N.
* `step_law_from_pair` : the step law of `SeamHands`, read off from two pair laws.
-/

open Classical in
/-- The odd k (1 <= k <= n) for which n splits clean into k parts. -/
noncomputable def oddDivCount (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun k => k % 2 = 1 ∧ CleanSplit n k)).card

namespace PairLaw

theorem oddDivCount_eq (n : ℕ) : oddDivCount n = ((Nat.divisors n).filter Odd).card := by
  classical
  unfold oddDivCount
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors, LongHand.clean_iff_dvd,
    Nat.odd_iff]
  constructor
  · rintro ⟨hk, ho, hd⟩
    refine ⟨⟨hd, ?_⟩, ho⟩
    rintro rfl
    -- k < 1 forces k = 0, which is not odd
    omega
  · rintro ⟨⟨hd, hn⟩, ho⟩
    exact ⟨by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd; omega, ho, hd⟩

/-- The odd k below n number n / 2. -/
theorem odd_sum (n : ℕ) : ∑ k ∈ Finset.range n, (if k % 2 = 1 then 1 else 0 : ℕ) = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega

/-- One k, read at M and M + 1. -/
theorem point (M k : ℕ) (hk : k ≤ M + 1) :
    ((if 3 ≤ k ∧ k % 2 = 1 ∧ (M + 1) % k % 2 = 1 then 1 else 0) +
      (if 3 ≤ k ∧ k % 2 = 1 ∧ M % k % 2 = 1 then 1 else 0) +
      (if k % 2 = 1 ∧ k ∣ M + 1 then 1 else 0) : ℕ) = if k % 2 = 1 then 1 else 0 := by
  by_cases ho : k % 2 = 1
  swap
  · simp [ho]
  by_cases h1 : k = 1
  · subst h1; simp
  have h3 : 3 ≤ k := by omega
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < k ∧ M = k * q + r :=
    ⟨M / k, M % k, Nat.mod_lt _ (by omega), (Nat.div_add_mod M k).symm⟩
  simp only [Nat.dvd_iff_mod_eq_zero, h3, ho, true_and, ite_true]
  rw [SeamHands.mod_eq k q r hr]
  rcases (by omega : r + 1 < k ∨ r + 1 = k) with h | h
  · rw [show k * q + r + 1 = k * q + (r + 1) by ring, SeamHands.mod_eq k q (r + 1) h]
    rcases Nat.mod_two_eq_zero_or_one r with e | e
    · have e' : (r + 1) % 2 = 1 := by omega
      simp [e, e']
    · have e' : (r + 1) % 2 = 0 := by omega
      simp [e, e']
  · rw [show k * q + r + 1 = k * (q + 1) + 0 by rw [← h]; ring, SeamHands.mod_eq k _ 0 (by omega)]
    have e : r % 2 = 0 := by omega
    simp [e]

/-- The pair law without subtraction, at N = M + 1. -/
theorem pair_law_add (M : ℕ) :
    handCount (M + 1) + handCount M + oddDivCount (M + 1) = (M + 2) / 2 := by
  have ext : ∀ (f : ℕ → ℕ) (n m : ℕ), n ≤ m → (∀ k, n ≤ k → k < m → f k = 0) →
      ∑ k ∈ Finset.range n, f k = ∑ k ∈ Finset.range m, f k := by
    intro f n m hnm hz
    apply Finset.sum_subset (Finset.range_subset_range.2 hnm)
    intro k hk hk'
    simp only [Finset.mem_range] at hk hk'
    exact hz k (by omega) hk
  rw [SeamHands.handCount_eq, SeamHands.handCount_eq, oddDivCount]
  simp only [Finset.card_filter, LongHand.clean_iff_dvd]
  rw [ext _ (M + 1) (M + 2) (by omega) (fun k h1 h2 => by
        obtain rfl : k = M + 1 := by omega
        simp [Nat.mod_self]),
    ext _ M (M + 2) (by omega) (fun k h1 h2 => by
        obtain rfl | rfl : k = M ∨ k = M + 1 := by omega
        · simp [Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (show M < M + 1 by omega)]; split_ifs <;> omega),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← odd_sum (M + 2)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  exact point M k (by omega)

/-- THE PAIR LAW: for every N, H(N) + H(N - 1) = (N + 1) / 2 - (odd k with a clean split of N into k
parts). No range condition: it holds at every N (at N = 0 both sides are 0), and the subtraction never
truncates. -/
theorem pair_law (N : ℕ) : handCount N + handCount (N - 1) = (N + 1) / 2 - oddDivCount N := by
  rcases N with _ | M
  · rw [SeamHands.handCount_eq]; simp [oddDivCount]
  · have := pair_law_add M; rw [show M + 1 - 1 = M by omega]; omega

/-- The odd clean splits of n (n >= 2) are those of `cleanCount` (odd 3 <= k < n), plus k = 1, plus
k = n when n is odd. -/
theorem oddDivCount_clean (n : ℕ) (h2 : 2 ≤ n) :
    oddDivCount n = cleanCount n + 1 + (if n % 2 = 1 then 1 else 0) := by
  rw [oddDivCount, SeamHands.cleanCount_eq]
  simp only [Finset.card_filter, LongHand.clean_iff_dvd]
  rw [Finset.sum_range_succ]
  have hs : ∑ k ∈ Finset.range n, (if k % 2 = 1 ∧ k ∣ n then 1 else 0 : ℕ) =
      ∑ k ∈ Finset.range n, ((if 3 ≤ k ∧ k % 2 = 1 ∧ k ∣ n then 1 else 0) + if 1 = k then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro k _
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | h3
    · simp
    · simp
    · simp
    · simp [h3, show 1 ≠ k by omega]
  rw [hs, Finset.sum_add_distrib, Finset.sum_ite_eq (Finset.range n) 1 (fun _ => (1 : ℕ))]
  simp only [Finset.mem_range, show 1 < n by omega, ite_true, dvd_refl, and_true]

/-- The step law of `SeamHands`, read off from the pair laws at N and N - 1. -/
theorem step_law_from_pair (N : ℕ) (h5 : 5 ≤ N) (hodd : N % 2 = 1) :
    (handCount N : ℤ) - handCount (N - 2) = cleanCount (N - 1) - cleanCount N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have a := pair_law_add (M + 1)
  have b := pair_law_add M
  rw [show M + 1 + 1 = M + 2 from rfl] at a
  have hN := oddDivCount_clean (M + 2) (by omega)
  have hN1 := oddDivCount_clean (M + 1) (by omega)
  rw [show M + 2 - 2 = M by omega, show M + 2 - 1 = M + 1 by omega]
  split_ifs at hN hN1 <;> omega

end PairLaw

#print axioms PairLaw.pair_law
#print axioms PairLaw.oddDivCount_eq
#print axioms PairLaw.step_law_from_pair
