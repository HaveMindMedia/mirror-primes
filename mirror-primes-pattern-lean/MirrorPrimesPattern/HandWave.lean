module

public import Mathlib
public import MirrorPrimesPattern.SplitLattice

@[expose] public section

/-!
# The hand wave: each clean split costs half a hand (Turaq Rayn-McLean, 11-30-2026)

For odd N the hands H(N) and the odd parts B(N) (the odd k <= N whose part N / k is odd, read off the
split points as P(N) - 3 P(N / 2) + 2 P(N / 4)) fill the odd seats: H(N) + B(N) = (N + 1) / 2
(`SplitLattice.hands_add_oddParts`). Here the odd parts are walked seat by seat.

* `oddParts_succ`    : moving from seat n to seat n + 1, an odd column moves its part exactly when it
                       cuts n + 1 clean; the part turns odd at an odd seat and even at an even seat.
* `oddParts_jump`    : at an odd seat N >= 3, B(N) = B(N - 1) + c(N) + 2 (the clean splits of N, plus
                       the two edge columns k = 1 and k = N).
* `oddParts_alt`     : B(N) = ∑_{m=1}^{N} (-1)^(m+1) dO(m), dO(m) the clean splits of m over odd k.
* `half_hand`        : THE HALF-HAND IDENTITY, 2 H(N) + c(N) + 1 = N - B(N) - B(N - 1) for odd N >= 3.
                       Each clean split of the seat costs exactly half a hand against the midpoint wave
                       (B(N) + B(N - 1)) / 2.
* `cleanCount_double`: doubling an odd n >= 3 (any number of times) adds exactly one clean split: n itself.
* `ladder_step`      : the smallest ladder rung, H(4t+3) + c(4t+3) = H(4t+1) + c(2t+1) + 1.
-/

open Finset

/-- B(N): the odd columns k = 2j + 1 <= N whose part N / k is odd. -/
def oddParts (N : ℕ) : ℕ := ∑ j ∈ range (N + 1), N / (2 * j + 1) % 2

/-- dO(n): the clean splits of n over odd k, 1 <= k <= n. -/
def oddCuts (n : ℕ) : ℕ := ((Icc 1 n).filter (fun k => k % 2 = 1 ∧ k ∣ n)).card

namespace HandWave

/-- The odd parts read over any column range past N. -/
theorem oddParts_range (N B : ℕ) (hB : N + 1 ≤ B) :
    oddParts N = ∑ j ∈ range B, N / (2 * j + 1) % 2 := by
  unfold oddParts
  apply sum_subset
  · intro j hj; simp only [mem_range] at hj ⊢; omega
  · intro j _ hj
    simp only [mem_range] at hj
    simp [Nat.div_eq_of_lt (show N < 2 * j + 1 by omega)]

/-- dO(n) read over the odd columns 2j + 1, j <= n. -/
theorem oddCuts_cols (n : ℕ) :
    oddCuts n = ∑ j ∈ range (n + 1), if 2 * j + 1 ∣ n ∧ 2 * j + 1 ≤ n then 1 else 0 := by
  rw [← card_filter, oddCuts]
  symm
  rw [← card_image_of_injective _ (show Function.Injective (fun j : ℕ => 2 * j + 1) by
    intro a b h; simp only at h; omega)]
  congr 1
  ext k
  simp only [mem_image, mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨j, ⟨_, hd, hle⟩, rfl⟩; exact ⟨⟨by omega, hle⟩, by omega, hd⟩
  · rintro ⟨⟨h1, hle⟩, ho, hd⟩
    exact ⟨k / 2, ⟨by omega, by rw [show 2 * (k / 2) + 1 = k by omega]; exact ⟨hd, hle⟩⟩, by omega⟩

/-- One odd column read at seats n and n + 1: its part moves exactly when the column cuts n + 1 clean,
and then the part's parity flips toward the parity of the seat. -/
theorem col_step (n k : ℕ) (hk : k % 2 = 1) :
    (((n + 1) / k % 2 : ℕ) : ℤ) = ((n / k % 2 : ℕ) : ℤ) + (-1) ^ n * (if k ∣ n + 1 then 1 else 0) := by
  rw [Nat.succ_div]
  split_ifs with h
  · obtain ⟨q, hq⟩ := h
    have hkpos : 0 < k := by omega
    have hdiv : (n + 1) / k = q := by rw [hq, Nat.mul_div_cancel_left _ hkpos]
    have hpar : (n + 1) % 2 = q % 2 := by rw [hq, Nat.mul_mod, hk]; simp
    have hs := (Nat.succ_div (a := n) (b := k))
    rw [if_pos ⟨q, hq⟩] at hs
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow]; have := Nat.even_iff.1 he; push_cast; omega
    · rw [ho.neg_one_pow]; have := Nat.odd_iff.1 ho; push_cast; omega
  · simp

/-- THE SEAT STEP: B(n + 1) = B(n) + (-1)^n dO(n + 1). -/
theorem oddParts_succ (n : ℕ) :
    (oddParts (n + 1) : ℤ) = oddParts n + (-1) ^ n * oddCuts (n + 1) := by
  rw [oddParts_range (n + 1) (n + 2) le_rfl, oddParts_range n (n + 2) (by omega), oddCuts_cols]
  simp only [Nat.cast_sum]
  rw [Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [col_step n (2 * j + 1) (by omega)]
  congr 2
  by_cases hd : 2 * j + 1 ∣ n + 1
  · have := Nat.le_of_dvd (by omega) hd
    simp only [hd, this, and_self, if_true, Nat.cast_one]
  · simp [hd]

/-- dO at an odd seat N >= 3: the two edge columns k = 1, k = N, and the clean splits c(N) between. -/
theorem oddCuts_odd (N : ℕ) (hN : N % 2 = 1) (h3 : 3 ≤ N) : oddCuts N = cleanCount N + 2 := by
  classical
  rw [SeamHands.cleanCount_eq, oddCuts, card_filter, card_filter]
  rw [show Icc 1 N = insert 1 (insert N ((range N).filter (fun k => 2 ≤ k))) by
    ext k; simp only [mem_Icc, mem_insert, mem_filter, mem_range]; omega]
  rw [sum_insert (by simp; omega), sum_insert (by simp)]
  rw [sum_filter]
  rw [if_pos ⟨by omega, one_dvd N⟩, if_pos ⟨hN, dvd_refl N⟩]
  have : ∀ k ∈ range N, (if 2 ≤ k then (if k % 2 = 1 ∧ k ∣ N then 1 else 0) else 0) =
      (if 3 ≤ k ∧ k % 2 = 1 ∧ k ∣ N then 1 else 0 : ℕ) := by
    intro k _
    by_cases h : 3 ≤ k
    · simp [h, show 2 ≤ k by omega]
    · by_cases h2 : 2 ≤ k
      · obtain rfl : k = 2 := by omega
        simp
      · simp [h, h2]
  rw [sum_congr rfl this]
  ring

/-- THE JUMP AT AN ODD SEAT: B(N) = B(N - 1) + c(N) + 2 for odd N >= 3. -/
theorem oddParts_jump (N : ℕ) (hN : N % 2 = 1) (h3 : 3 ≤ N) :
    oddParts N = oddParts (N - 1) + cleanCount N + 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h := oddParts_succ n
  rw [(Nat.even_iff.2 (by omega : n % 2 = 0)).neg_one_pow, oddCuts_odd (n + 1) hN h3] at h
  rw [show n + 1 - 1 = n by omega]
  push_cast at h
  omega

/-- THE ALTERNATING FORM: B(N) = ∑_{m=1}^{N} (-1)^(m+1) dO(m). -/
theorem oddParts_alt (N : ℕ) :
    (oddParts N : ℤ) = ∑ m ∈ Icc 1 N, (-1 : ℤ) ^ (m + 1) * (oddCuts m : ℤ) := by
  induction N with
  | zero => simp [oddParts]
  | succ n ih =>
    rw [oddParts_succ, ih, sum_Icc_succ_top (by omega), pow_succ, pow_succ]
    ring

/-- THE HALF-HAND IDENTITY: for odd N >= 3, 2 H(N) + c(N) + 1 + B(N) + B(N - 1) = N.
Each clean split of the seat costs exactly half a hand; the rest is the midpoint wave. -/
theorem half_hand (N : ℕ) (hN : N % 2 = 1) (h3 : 3 ≤ N) :
    2 * handCount N + cleanCount N + 1 + oddParts N + oddParts (N - 1) = N := by
  have h1 := SplitLattice.hands_add_oddParts N hN
  have h2 := oddParts_jump N hN h3
  rw [← oddParts] at h1
  omega

/-- The half-hand identity on the split points: with B(n) = P(n) - 3 P(n / 2) + 2 P(n / 4),
2 H(N) + c(N) + 1 = N - B(N) - B(N - 1) for odd N >= 3. -/
theorem half_hand_points (N : ℕ) (hN : N % 2 = 1) (h3 : 3 ≤ N) :
    2 * (handCount N : ℤ) + cleanCount N + 1 =
      N - ((splitPoints N : ℤ) - 3 * splitPoints (N / 2) + 2 * splitPoints (N / 4))
        - ((splitPoints (N - 1) : ℤ) - 3 * splitPoints ((N - 1) / 2) + 2 * splitPoints ((N - 1) / 4)) := by
  rw [← SplitLattice.oddPart_count, ← SplitLattice.oddPart_count, ← oddParts, ← oddParts]
  have := half_hand N hN h3
  omega

/-- DOUBLING ADDS ONE CLEAN SPLIT: for odd n >= 3 and v >= 1, c(2^v n) = c(n) + 1. The odd columns that cut
2^v n are the ones that cut n; the one new clean split below the seat is k = n itself. -/
theorem cleanCount_double (n : ℕ) (hn : 3 ≤ n) (ho : n % 2 = 1) (v : ℕ) (hv : 1 ≤ v) :
    cleanCount (2 ^ v * n) = cleanCount n + 1 := by
  classical
  rw [SeamHands.cleanCount_eq, SeamHands.cleanCount_eq, card_filter, card_filter]
  have hlt : n + 1 ≤ 2 ^ v * n := by
    have : 2 ≤ 2 ^ v := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hv
    nlinarith
  have hcond : ∀ k, k % 2 = 1 → (k ∣ 2 ^ v * n ↔ k ∣ n) := by
    intro k hk
    refine ⟨fun h => Nat.Coprime.dvd_of_dvd_mul_left ?_ h, fun h => dvd_mul_of_dvd_right h _⟩
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 (Nat.odd_iff.2 hk))
  have : ∑ k ∈ range (2 ^ v * n), (if 3 ≤ k ∧ k % 2 = 1 ∧ k ∣ 2 ^ v * n then 1 else 0 : ℕ) =
      ∑ k ∈ range (n + 1), (if 3 ≤ k ∧ k % 2 = 1 ∧ k ∣ n then 1 else 0 : ℕ) := by
    symm
    apply sum_subset_zero_on_sdiff
    · intro k hk; simp only [mem_range] at hk ⊢; omega
    · intro k hk
      simp only [mem_sdiff, mem_range] at hk
      rw [if_neg]
      rintro ⟨_, hk2, hd⟩
      have := Nat.le_of_dvd (by omega) ((hcond k hk2).1 hd); omega
    · intro k _
      by_cases hk : k % 2 = 1
      · simp [hk, hcond k hk]
      · simp [hk]
  rw [this, sum_range_succ, if_pos ⟨hn, ho, dvd_refl n⟩]

/-- THE SMALLEST LADDER RUNG: H(4t + 3) + c(4t + 3) = H(4t + 1) + c(2t + 1) + 1 for t >= 1. -/
theorem ladder_step (t : ℕ) (ht : 1 ≤ t) :
    handCount (4 * t + 3) + cleanCount (4 * t + 3) =
      handCount (4 * t + 1) + cleanCount (2 * t + 1) + 1 := by
  have h := SeamHands.step_nat (4 * t + 1) (by omega) (by omega)
  have hd := cleanCount_double (2 * t + 1) (by omega) (by omega) 1 le_rfl
  rw [show 2 ^ 1 * (2 * t + 1) = 4 * t + 1 + 1 by ring] at hd
  rw [show 4 * t + 3 = 4 * t + 1 + 2 by ring]
  omega

/-- THE LADDER STEP AT ANY RUNG: if the even seat M + 1 after the odd seat M is 2^v n with n odd, n >= 3,
then H(M + 2) + c(M + 2) = H(M) + c(n) + 1. -/
theorem ladder_step_rung (M n v : ℕ) (hM : 3 ≤ M) (hMo : M % 2 = 1) (hn : 3 ≤ n) (ho : n % 2 = 1)
    (hv : 1 ≤ v) (he : M + 1 = 2 ^ v * n) :
    handCount (M + 2) + cleanCount (M + 2) = handCount M + cleanCount n + 1 := by
  have h := SeamHands.step_nat M hM hMo
  rw [he, cleanCount_double n hn ho v hv] at h
  omega

/-! Small checks: B(15) = 7, dO(15) = 4 (k = 1, 3, 5, 15), c(15) = 2. -/
example : oddParts 15 = 7 := by decide
example : oddCuts 15 = 4 := by decide

end HandWave

#print axioms HandWave.oddParts_jump
#print axioms HandWave.oddParts_alt
#print axioms HandWave.half_hand
#print axioms HandWave.half_hand_points
#print axioms HandWave.cleanCount_double
#print axioms HandWave.ladder_step
#print axioms HandWave.ladder_step_rung
