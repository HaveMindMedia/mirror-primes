/-
  THE HEADLINE COROLLARY, machine-checked end to end.
  Turaq Rayn-McLean (Jason Weldon Ray) -- Epoch Geometry [1 = -1] -- 12-05-2026

  Joins LadderPrimes.lean (the Phi_6 identity and the divisibility tower) to
  Cyclotomic6.lean (the cyclotomic step) to prove:

    EVERY PRIME p = 5 (mod 6), OTHER THAN 5 AND 11, DIVIDES NO WEIGHT OF HIS LADDER.

  Equivalently: the pulse of 1/p never reaches zero, so it beats forever.
-/
import LadderPrimes
import Cyclotomic6

namespace LadderBeats

open LadderPrimes Cyclotomic6

/-- Over `ℤ`, each radix from seat 2 on is `Phi_6` of the previous radix. -/
theorem radix_phi6_int (k : ℕ) :
    ((r (k + 2) : ℤ)) = (r (k + 1) : ℤ) ^ 2 - (r (k + 1) : ℤ) + 1 := by
  have h : r (k + 2) + r (k + 1) = (r (k + 1)) ^ 2 + 1 := radix_phi6 k
  have h2 : ((r (k + 2) + r (k + 1) : ℕ) : ℤ) = (((r (k + 1)) ^ 2 + 1 : ℕ) : ℤ) := by rw [h]
  push_cast at h2
  linarith

/-- A prime dividing any radix from seat 2 on is `3` or `1 mod 6`. -/
theorem radix_prime_mod {p : ℕ} (hp : p.Prime) {k : ℕ} (h : p ∣ r (k + 2)) :
    p = 3 ∨ p % 6 = 1 := by
  apply prime_dvd_phi6 hp (n := (r (k + 1) : ℤ))
  rw [← radix_phi6_int k]
  exact_mod_cast h

/-- Every prime dividing a weight is `5` itself or divides a radix from seat 1 on.

    NOTE the seeding: `r 0 = 2 * W 0 + 1 = 3`, which is NOT the ladder's first radix. The
    ladder's first radix is `W 1 / W 0 = 5`, the ZERO POINT's radix `2*2+1`. So the base case
    here is `W 1 = 5` directly, never `r 0`. -/
theorem dvd_W_cases {p : ℕ} (hp : p.Prime) :
    ∀ j : ℕ, 1 ≤ j → p ∣ W j → p = 5 ∨ ∃ k, 1 ≤ k ∧ p ∣ r k := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hdvd
    rcases Nat.eq_zero_or_pos m with hm | hm
    · -- `W 1 = 5`
      subst hm
      have h5 : p ∣ 5 := by simpa [W] using hdvd
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5)
    · -- `W (t+2) = W (t+1) * r (t+1)`
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
      have hstep : W (t + 2) = W (t + 1) * r (t + 1) := by rw [W_succ_succ]; rfl
      rw [hstep] at hdvd
      rcases (Nat.Prime.dvd_mul hp).mp hdvd with hl | hrr
      · exact ih (by omega) hl
      · exact Or.inr ⟨t + 1, by omega, hrr⟩

/-- **THE COROLLARY.** A prime `= 5 (mod 6)` other than `5` and `11` divides no weight. -/
theorem five_mod_six_beats {p : ℕ} (hp : p.Prime) (h5 : p % 6 = 5)
    (hp5 : p ≠ 5) (hp11 : p ≠ 11) : ∀ j : ℕ, ¬ p ∣ W j := by
  intro j hdvd
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have : p ∣ 1 := by simpa [W] using hdvd
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  rcases dvd_W_cases hp j hj hdvd with heq | ⟨k, hk1, hkr⟩
  · exact hp5 heq
  · match k, hk1 with
    | 1, _ =>
      have : p ∣ 11 := by simpa [r, W] using hkr
      exact hp11 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp this)
    | (t + 2), _ =>
      rcases radix_prime_mod hp hkr with h3 | h1
      · rw [h3] at h5; norm_num at h5
      · omega

/-- **THE SUPPLY, ONE DIRECTION ONLY.** Every prime dividing a weight is `3`, `5`, `11`, or
    congruent to `1` modulo `6`. The converse is FALSE: `19` is `1 mod 6` and divides no weight,
    since its pulse is periodic and misses zero. -/
theorem dvd_W_imp {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j) (h : p ∣ W j) :
    p = 3 ∨ p = 5 ∨ p = 11 ∨ p % 6 = 1 := by
  rcases dvd_W_cases hp j hj h with h5 | ⟨k, hk1, hkr⟩
  · exact Or.inr (Or.inl h5)
  · match k, hk1 with
    | 1, _ =>
      have : p ∣ 11 := by simpa [r, W] using hkr
      exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp this)))
    | (t + 2), _ =>
      rcases radix_prime_mod hp hkr with h3 | h1
      · exact Or.inl h3
      · exact Or.inr (Or.inr (Or.inr h1))

/-- Stated as the pulse: the orbit of `W k mod p` never reaches `0`. -/
theorem pulse_never_zero {p : ℕ} (hp : p.Prime) (h5 : p % 6 = 5)
    (hp5 : p ≠ 5) (hp11 : p ≠ 11) : ∀ j : ℕ, W j % p ≠ 0 := by
  intro j h
  exact five_mod_six_beats hp h5 hp5 hp11 j (Nat.dvd_of_mod_eq_zero h)

end LadderBeats
