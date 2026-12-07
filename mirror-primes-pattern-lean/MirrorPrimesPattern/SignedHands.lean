module

public import Mathlib
public import MirrorPrimesPattern.PairLaw

@[expose] public section

/-!
# Signed hands in the seam long hand (Turaq Rayn-McLean, 11-29-2026)

The signed hand of N in k parts: 0 when the cut is clean, +1 when the split forces a hand, -1 when a form
mirrors itself with a leftover. The clean cut is the mirror point between the two hand classes, so it counts
as half a hand. S(N) sums the signed hands over odd k with 3 <= k < N.

* `hand_balance`   : for every N, 2 H(N) + d_odd(N) = (N + 1) / 2 + S(N).
* `neighbour_law`  : for every N, S(N) + S(N - 1) = [N odd] + d_odd(N - 1) - d_odd(N).
* `hand_transport` : for any seats a and b = a + 2h with centre c = a + h, and odd k that cuts neither a nor
                     b clean: if k cuts the centre clean the hand turns over, s_k(b) = -s_k(a); if k cuts the
                     half gap clean the hand is carried across, s_k(b) = s_k(a).
                     `hand_transport_primes`: the same for primes p < q = p + 2h and every odd block k >= 3
                     other than p and q.
* `mirror_point`   : for odd N and k >= 1, N splits clean into k parts exactly when N % (2k) = k, that is,
                     when the reading x_k(N) = fract (N / (2k)) sits on the mirror point 1/2
                     (`mirror_point_fract`).
* `prime_iff_no_mirror_point` : odd N >= 3 is prime exactly when no reading x_k(N), 1 < k < N, sits on 1/2.
-/

open Classical in
/-- The signed hand of N in k parts: 0 for a clean cut, 1 for a forced hand, -1 for a self-mirror form
with a leftover. -/
noncomputable def signedHand (N k : ℕ) : ℤ :=
  if CleanSplit N k then 0 else if ForcedHand N k then 1 else -1

/-- S(N): the signed hands of N summed over odd k with 3 <= k < N. -/
noncomputable def signedSum (N : ℕ) : ℤ :=
  ∑ k ∈ (Finset.range N).filter (fun k => 3 ≤ k ∧ k % 2 = 1), signedHand N k

namespace SignedHands

/-- The signed hand read on the leftover, for odd k. -/
theorem signedHand_eq (N k : ℕ) (hk : k % 2 = 1) :
    signedHand N k = if k ∣ N then 0 else if N % k % 2 = 1 then 1 else -1 := by
  have hf := SeamHands.hand_law N k (by omega)
  rw [LongHand.leftover_eq] at hf
  unfold signedHand
  by_cases h1 : k ∣ N
  · simp [LongHand.clean_iff_dvd, h1]
  · by_cases h2 : N % k % 2 = 1
    · simp [LongHand.clean_iff_dvd, h1, h2, hf.2 ⟨hk, h2⟩]
    · have h3 : ¬ ForcedHand N k := fun h => h2 (hf.1 h).2
      simp [LongHand.clean_iff_dvd, h1, h2, h3]

theorem handCount_int (N : ℕ) : (handCount N : ℤ) =
    ∑ k ∈ Finset.range (N + 1), (if 3 ≤ k ∧ k % 2 = 1 ∧ N % k % 2 = 1 then 1 else 0 : ℤ) := by
  rw [SeamHands.handCount_eq, Finset.card_filter, Finset.sum_range_succ, Nat.mod_self]
  push_cast
  simp

theorem oddDivCount_int (N : ℕ) : (oddDivCount N : ℤ) =
    ∑ k ∈ Finset.range (N + 1), (if k % 2 = 1 ∧ k ∣ N then 1 else 0 : ℤ) := by
  rw [oddDivCount, Finset.card_filter]
  push_cast
  simp only [LongHand.clean_iff_dvd]

theorem signedSum_int (N : ℕ) : signedSum N = ∑ k ∈ Finset.range (N + 1),
    (if 3 ≤ k ∧ k % 2 = 1 then (if k ∣ N then 0 else if N % k % 2 = 1 then 1 else -1) else 0 : ℤ) := by
  rw [signedSum, Finset.sum_filter, Finset.sum_range_succ]
  simp only [dvd_refl, ↓reduceIte, ite_self, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : 3 ≤ k ∧ k % 2 = 1
  · simp only [h, and_self, ↓reduceIte, signedHand_eq N k h.2]
  · simp only [h, ↓reduceIte]

theorem odd_sum_int (n : ℕ) :
    ∑ k ∈ Finset.range n, (if k % 2 = 1 then 1 else 0 : ℤ) = ((n / 2 : ℕ) : ℤ) := by
  rw [← PairLaw.odd_sum n]
  push_cast
  rfl

/-- HAND BALANCE LAW: for every N, 2 H(N) + d_odd(N) = (N + 1) / 2 + S(N). A clean cut counts as half a
hand, because it sits on the mirror point between the two hand classes. -/
theorem hand_balance (N : ℕ) :
    2 * (handCount N : ℤ) + oddDivCount N = ((N + 1) / 2 : ℕ) + signedSum N := by
  rw [handCount_int, oddDivCount_int, signedSum_int, ← odd_sum_int, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases ho : k % 2 = 1
  swap
  · simp [ho]
  by_cases h1 : k = 1
  · subst h1; simp
  have h3 : 3 ≤ k := by omega
  by_cases hd : k ∣ N
  · have : N % k = 0 := Nat.mod_eq_zero_of_dvd hd
    simp [h3, ho, hd, this]
  · by_cases hp : N % k % 2 = 1
    · simp [h3, ho, hd, hp]
    · simp [h3, ho, hd, hp]

/-- NEIGHBOUR LAW: for every N, S(N) + S(N - 1) = [N odd] + d_odd(N - 1) - d_odd(N). Adjacent seats carry
opposite hand sums up to their clean-split difference. -/
theorem neighbour_law (N : ℕ) :
    signedSum N + signedSum (N - 1) =
      (if N % 2 = 1 then 1 else 0) + (oddDivCount (N - 1) : ℤ) - oddDivCount N := by
  rcases N with _ | M
  · simp [signedSum, oddDivCount]
  · rw [show M + 1 - 1 = M by omega]
    have a := hand_balance (M + 1)
    have b := hand_balance M
    have c := PairLaw.pair_law_add M
    have c' : (handCount (M + 1) : ℤ) + handCount M + oddDivCount (M + 1) = ((M + 2) / 2 : ℕ) := by
      exact_mod_cast c
    have e1 : (((M + 1 + 1) / 2 : ℕ) : ℤ) = ((M + 2) / 2 : ℕ) := rfl
    split_ifs with h
    · have e2 : ((M + 2) / 2 : ℕ) = (M + 1) / 2 + 1 := by omega
      rw [e1, e2] at a; rw [e2] at c'; push_cast at a b c'; linarith
    · have e2 : ((M + 2) / 2 : ℕ) = (M + 1) / 2 := by omega
      rw [e1, e2] at a; rw [e2] at c'; push_cast at a b c'; linarith

/-- (x + y) % k is x % k + y % k or that less k. -/
theorem add_mod_cases (x y k : ℕ) (hk : 0 < k) :
    (x + y) % k = x % k + y % k ∨ (x + y) % k + k = x % k + y % k := by
  rw [Nat.add_mod]
  have hx := Nat.mod_lt x hk; have hy := Nat.mod_lt y hk
  rcases Nat.lt_or_ge (x % k + y % k) k with h | h
  · left; exact Nat.mod_eq_of_lt h
  · right
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega

/-- HAND TRANSPORT LAW (any two seats): for a, b = a + 2h, centre c = a + h, and odd k that cuts neither
a nor b clean: a clean centre turns the hand over, a clean half gap carries it across. -/
theorem hand_transport (a h k : ℕ) (hko : k % 2 = 1)
    (ha : ¬ CleanSplit a k) (hb : ¬ CleanSplit (a + 2 * h) k) :
    (CleanSplit (a + h) k → signedHand (a + 2 * h) k = - signedHand a k) ∧
      (CleanSplit h k → signedHand (a + 2 * h) k = signedHand a k) := by
  rw [LongHand.clean_iff_dvd] at ha hb
  have hk : 0 < k := by omega
  rw [signedHand_eq _ _ hko, signedHand_eq _ _ hko, LongHand.clean_iff_dvd, LongHand.clean_iff_dvd]
  simp only [ha, hb, ↓reduceIte]
  have ha0 : a % k ≠ 0 := fun h0 => ha (Nat.dvd_of_mod_eq_zero h0)
  have hb0 : (a + 2 * h) % k ≠ 0 := fun h0 => hb (Nat.dvd_of_mod_eq_zero h0)
  have hak := Nat.mod_lt a hk; have hhk := Nat.mod_lt h hk
  constructor
  · intro hc
    have hc0 : (a + h) % k = 0 := Nat.mod_eq_zero_of_dvd hc
    have s1 := add_mod_cases a h k hk
    have hsum : a % k + h % k = k := by omega
    have hb' : (a + 2 * h) % k = h % k := by
      rw [show a + 2 * h = (a + h) + h by ring, Nat.add_mod, hc0, zero_add, Nat.mod_mod]
    rw [hb']
    rcases Nat.mod_two_eq_zero_or_one (a % k) with e | e
    · have : h % k % 2 = 1 := by omega
      simp [e, this]
    · have : h % k % 2 = 0 := by omega
      simp [e, this]
  · intro hh
    obtain ⟨t, rfl⟩ := hh
    rw [show a + 2 * (k * t) = a + k * (2 * t) by ring, Nat.add_mul_mod_self_left]

/-- HAND TRANSPORT LAW for primes: for primes p < q = p + 2h, centre c = p + h, and every odd block
k >= 3 other than p and q: a clean centre turns the hand over, a clean half gap carries it across. -/
theorem hand_transport_primes (p h k : ℕ) (hp : p.Prime) (hq : (p + 2 * h).Prime)
    (hk3 : 3 ≤ k) (hko : k % 2 = 1) (hkp : k ≠ p) (hkq : k ≠ p + 2 * h) :
    (CleanSplit (p + h) k → signedHand (p + 2 * h) k = - signedHand p k) ∧
      (CleanSplit h k → signedHand (p + 2 * h) k = signedHand p k) := by
  apply hand_transport p h k hko
  · rw [LongHand.clean_iff_dvd]; intro hd
    rcases (Nat.dvd_prime hp).1 hd with h1 | h1 <;> omega
  · rw [LongHand.clean_iff_dvd]; intro hd
    rcases (Nat.dvd_prime hq).1 hd with h1 | h1 <;> omega

/-- THE CLEAN CUT IS THE MIRROR POINT: for odd N and k >= 1, N splits clean into k parts exactly when
N % (2k) = k. -/
theorem mirror_point (N k : ℕ) (hN : N % 2 = 1) (hk : 1 ≤ k) :
    CleanSplit N k ↔ N % (2 * k) = k := by
  rw [LongHand.clean_iff_dvd, Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mul_left_mod N 2 k]
  have h2 : N % (2 * k) % 2 = 1 := by rw [Nat.mod_mul_right_mod]; exact hN
  have hlt : N % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
  set r := N % (2 * k)
  constructor
  · intro h0
    rcases Nat.lt_or_ge r k with h | h
    · rw [Nat.mod_eq_of_lt h] at h0; omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at h0; omega
  · intro h; rw [h, Nat.mod_self]

/-- The same in the reading x_k(N) = fract (N / (2k)), a point between 0 and 1: for odd N and k >= 1,
N splits clean into k parts exactly when x_k(N) sits on the mirror point 1/2. -/
theorem mirror_point_fract (N k : ℕ) (hN : N % 2 = 1) (hk : 1 ≤ k) :
    CleanSplit N k ↔ Int.fract ((N : ℚ) / ((2 * k : ℕ) : ℚ)) = 1 / 2 := by
  rw [mirror_point N k hN hk, Int.fract_div_natCast_eq_div_natCast_mod]
  have hk0 : ((2 * k : ℕ) : ℚ) ≠ 0 := by positivity
  rw [div_eq_iff hk0]
  push_cast
  constructor
  · intro h; rw [h]; ring
  · intro h; exact_mod_cast (by linarith : ((N % (2 * k) : ℕ) : ℚ) = k)

/-- PRIMES BETWEEN 1 AND 0: odd N >= 3 is prime exactly when none of its readings x_k(N), 1 < k < N,
sits on the mirror point: N % (2k) ≠ k. -/
theorem prime_iff_no_mirror_point (N : ℕ) (h3 : 3 ≤ N) (hN : N % 2 = 1) :
    N.Prime ↔ ∀ k, 1 < k → k < N → N % (2 * k) ≠ k := by
  rw [LongHand.longhand_prime N (by omega)]
  refine forall_congr' fun k => imp_congr_right fun hk => imp_congr_right fun _ => ?_
  rw [mirror_point N k hN (by omega)]

/-! Small checks. -/
example : signedHand 11 3 = -1 := by rw [signedHand_eq _ _ (by norm_num)]; decide
example : signedHand 11 5 = 1 := by rw [signedHand_eq _ _ (by norm_num)]; decide
example : signedHand 15 5 = 0 := by rw [signedHand_eq _ _ (by norm_num)]; decide

end SignedHands

#print axioms SignedHands.hand_balance
#print axioms SignedHands.neighbour_law
#print axioms SignedHands.hand_transport
#print axioms SignedHands.hand_transport_primes
#print axioms SignedHands.mirror_point
#print axioms SignedHands.mirror_point_fract
#print axioms SignedHands.prime_iff_no_mirror_point
