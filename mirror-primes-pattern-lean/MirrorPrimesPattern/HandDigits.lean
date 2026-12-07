module

public import Mathlib
public import MirrorPrimesPattern.SeamHands

@[expose] public section

/-!
# The hand read from the part, the ladders and the digits (Turaq Rayn-McLean, 11-29-2026)

N in k parts: the part is N / k, the leftover is N % k. For odd k the hand is read off the part alone.

* `forcedHand_iff`        : the hand law in the form used here, k odd and the leftover odd.
* `hand_in_part`          : for odd k, N in k parts forces a hand exactly when N and its part differ in parity.
* `hand_in_part_odd`      : for odd N and odd k, the hand is forced exactly when the part is even.
* `hand_wing_even_row`    : for odd N and odd k, the hand is forced exactly when N % (2k) < k.
* `halving_ladder_hands`  : down the halving ladder N / 2^i, the hand on odd block k is bit i of N xor N / k.
* `doubling_ladder_digit` : up the doubling ladder b^j * N (even b, j >= 1), the hand on odd block k is the
                            parity of the j-th base-b digit of N / k after the point.
* `doubling_hands_period` : when 2^d leaves 1 on block k, the doubling hands on k repeat with period d.
* `doubling_hands_flip`   : when 2^h leaves k - 1 on block k (the 1 = -1 point) and k does not cut N clean,
                            the doubling hands on k turn over after h steps.
-/

namespace HandDigits

/-- The hand law with the leftover written as N % k. -/
theorem forcedHand_iff (n k : ℕ) (hk : 1 ≤ k) :
    ForcedHand n k ↔ (k % 2 = 1 ∧ n % k % 2 = 1) := by
  rw [SeamHands.hand_law n k hk, LongHand.leftover_eq]

/-- A. HAND IN THE PART: for odd k, N in k parts forces a hand exactly when N and its part N / k
have different parity. -/
theorem hand_in_part (n k : ℕ) (hk : k % 2 = 1) :
    ForcedHand n k ↔ n % 2 ≠ (n / k) % 2 := by
  rw [forcedHand_iff n k (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  have h := Nat.div_add_mod n (2 * m + 1)
  generalize n / (2 * m + 1) = q at h ⊢
  generalize n % (2 * m + 1) = r at h ⊢
  have h' : n = 2 * (m * q) + q + r := by rw [← h]; ring
  generalize m * q = t at h'
  omega

/-- A, odd seat: for odd N and odd k, the hand is forced exactly when the part N / k is even. -/
theorem hand_in_part_odd (n k : ℕ) (hn : n % 2 = 1) (hk : k % 2 = 1) :
    ForcedHand n k ↔ (n / k) % 2 = 0 := by
  rw [hand_in_part n k hk]; omega

/-- A, even-row wing: for odd N and odd k, the hand is forced exactly when N % (2k) < k. -/
theorem hand_wing_even_row (n k : ℕ) (hn : n % 2 = 1) (hk : k % 2 = 1) :
    ForcedHand n k ↔ n % (2 * k) < k := by
  rw [hand_in_part_odd n k hn hk, mul_comm, Nat.mod_mul]
  have := Nat.mod_lt n (show 0 < k by omega)
  rcases Nat.mod_two_eq_zero_or_one (n / k) with h | h <;> simp [h] <;> omega

/-- B. HALVING LADDER: for odd k, the hand of N / 2^i on block k is bit i of N xor N / k. -/
theorem halving_ladder_hands (N k i : ℕ) (hk : k % 2 = 1) :
    ForcedHand (N / 2 ^ i) k ↔ Nat.testBit (N ^^^ (N / k)) i = true := by
  rw [hand_in_part _ k hk, Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul N k, mul_comm k,
    ← Nat.div_div_eq_div_mul N (2 ^ i)]
  rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ i) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ i / k) with h2 | h2 <;> simp [h1, h2]

/-- C. DOUBLING LADDER AND DIGITS: for even base b, odd k and j >= 1, the hand of b^j * N on block k is
forced exactly when the j-th base-b digit of N / k after the point, (b^j * N / k) % b, is odd. -/
theorem doubling_ladder_digit (b N k j : ℕ) (hb : b % 2 = 0) (hk : k % 2 = 1) (hj : 1 ≤ j) :
    ForcedHand (b ^ j * N) k ↔ (b ^ j * N / k) % b % 2 = 1 := by
  have h2b : 2 ∣ b := Nat.dvd_of_mod_eq_zero hb
  have heven : b ^ j * N % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (h2b.trans (dvd_pow_self b (by omega))) N)
  rw [hand_in_part _ k hk, Nat.mod_mod_of_dvd _ h2b, heven]
  omega

/-- D1. PERIOD: for odd k, when 2^d leaves 1 on block k the doubling hands repeat after d steps. -/
theorem doubling_hands_period (N k j d : ℕ) (hk : k % 2 = 1) (hd : 2 ^ d % k = 1) :
    ForcedHand (2 ^ (j + d) * N) k ↔ ForcedHand (2 ^ j * N) k := by
  rw [forcedHand_iff _ k (by omega), forcedHand_iff _ k (by omega), pow_add,
    mul_comm (2 ^ j) (2 ^ d), mul_assoc, Nat.mul_mod, hd, one_mul, Nat.mod_mod]

/-- D2. THE 1 = -1 POINT: for odd k >= 3, when 2^h leaves k - 1 on block k and k does not cut N clean,
the doubling hands turn over after h steps. Leftovers x and k - x have opposite parity since k is odd. -/
theorem doubling_hands_flip (N k j h : ℕ) (hk : k % 2 = 1) (hk3 : 3 ≤ k) (hh : 2 ^ h % k = k - 1)
    (hN : ¬ k ∣ N) :
    ForcedHand (2 ^ (j + h) * N) k ↔ ¬ ForcedHand (2 ^ j * N) k := by
  rw [forcedHand_iff _ k (by omega), forcedHand_iff _ k (by omega), pow_add,
    mul_comm (2 ^ j) (2 ^ h), mul_assoc, Nat.mul_mod, hh]
  have hcop : Nat.Coprime k (2 ^ j) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_two_right).2 (Nat.odd_iff.2 hk))
  have hx0 : 2 ^ j * N % k ≠ 0 := fun h0 => hN (hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0))
  have hxk : 2 ^ j * N % k < k := Nat.mod_lt _ (by omega)
  generalize 2 ^ j * N % k = x at hx0 hxk ⊢
  have hy : (k - 1) * x % k < k := Nat.mod_lt _ (by omega)
  have hsum : k ∣ (k - 1) * x % k + x := by
    have e : (k - 1) * x + x = k * x := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, e, Nat.mul_mod_right]
  obtain ⟨c, hc⟩ := hsum
  have hc1 : c = 1 := by
    rcases c with _ | _ | c
    · omega
    · rfl
    · nlinarith
  rw [hc1, mul_one] at hc
  omega

/-- D3. PERIOD IN EVERY BASE: for odd k and any base b, when b^d leaves 1 on block k the hands of the
ladder b^j N repeat after d steps. -/
theorem base_hands_period (b N k j d : ℕ) (hk : k % 2 = 1) (hd : b ^ d % k = 1) :
    ForcedHand (b ^ (j + d) * N) k ↔ ForcedHand (b ^ j * N) k := by
  rw [forcedHand_iff _ k (by omega), forcedHand_iff _ k (by omega), pow_add,
    mul_comm (b ^ j) (b ^ d), mul_assoc, Nat.mul_mod, hd, one_mul, Nat.mod_mod]

/-- At the 1 = -1 point the base and the block share nothing: b^h leaves k - 1 on k (k >= 3) forces
b coprime to k. -/
theorem coprime_of_one_eq_neg_one (b k h : ℕ) (hk3 : 3 ≤ k) (hh : b ^ h % k = k - 1) :
    Nat.Coprime k b := by
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [pow_zero, Nat.one_mod_eq_one.2 (by omega)] at hh
    omega
  have hdvd : k ∣ b ^ h + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hh, Nat.one_mod_eq_one.2 (by omega),
      Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hcp : Nat.Coprime k (b ^ h) := by
    rw [Nat.coprime_comm, Nat.Coprime, ← Nat.dvd_one]
    have h1 : Nat.gcd (b ^ h) k ∣ b ^ h + 1 := (Nat.gcd_dvd_right _ _).trans hdvd
    have h2 : Nat.gcd (b ^ h) k ∣ b ^ h := Nat.gcd_dvd_left _ _
    exact (Nat.dvd_add_right h2).1 h1
  exact hcp.coprime_dvd_right (dvd_pow_self b hh0)

/-- D4. THE 1 = -1 POINT IN EVERY BASE: for odd k >= 3 and any base b, when b^h leaves k - 1 on block k
and k does not cut N clean, the hands of the ladder b^j N turn over after h steps. -/
theorem base_hands_flip (b N k j h : ℕ) (hk : k % 2 = 1) (hk3 : 3 ≤ k) (hh : b ^ h % k = k - 1)
    (hN : ¬ k ∣ N) :
    ForcedHand (b ^ (j + h) * N) k ↔ ¬ ForcedHand (b ^ j * N) k := by
  have hcop : Nat.Coprime k (b ^ j) :=
    Nat.Coprime.pow_right _ (coprime_of_one_eq_neg_one b k h hk3 hh)
  rw [forcedHand_iff _ k (by omega), forcedHand_iff _ k (by omega), pow_add,
    mul_comm (b ^ j) (b ^ h), mul_assoc, Nat.mul_mod, hh]
  have hx0 : b ^ j * N % k ≠ 0 := fun h0 => hN (hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0))
  have hxk : b ^ j * N % k < k := Nat.mod_lt _ (by omega)
  generalize b ^ j * N % k = x at hx0 hxk ⊢
  have hy : (k - 1) * x % k < k := Nat.mod_lt _ (by omega)
  have hsum : k ∣ (k - 1) * x % k + x := by
    have e : (k - 1) * x + x = k * x := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, e, Nat.mul_mod_right]
  obtain ⟨c, hc⟩ := hsum
  have hc1 : c = 1 := by
    rcases c with _ | _ | c
    · omega
    · rfl
    · nlinarith
  rw [hc1, mul_one] at hc
  omega

/-! Small checks. -/
example : ForcedHand 11 5 := (forcedHand_iff 11 5 (by norm_num)).2 (by norm_num)
example : Nat.testBit (11 ^^^ (11 / 5)) 0 = true := by decide

end HandDigits

#print axioms HandDigits.hand_in_part
#print axioms HandDigits.hand_wing_even_row
#print axioms HandDigits.halving_ladder_hands
#print axioms HandDigits.doubling_ladder_digit
#print axioms HandDigits.doubling_hands_period
#print axioms HandDigits.doubling_hands_flip
#print axioms HandDigits.base_hands_period
#print axioms HandDigits.base_hands_flip
