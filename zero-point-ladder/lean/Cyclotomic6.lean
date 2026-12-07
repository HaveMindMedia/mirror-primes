/-
  THE CYCLOTOMIC STEP, machine-checked.
  Turaq Rayn-McLean (Jason Weldon Ray) -- Epoch Geometry [1 = -1] -- 12-05-2026

  The cyclotomic step of the ladder prime law:

    if a prime p divides Phi_6(n) = n^2 - n + 1, then p = 3 or p = 1 (mod 6).

  mathlib has no criterion for -3 being a square, so this is proved from scratch by the
  order argument in (ZMod p)^*, with the p = 2 case settled by parity.

  Together with LadderPrimes.lean this closes the headline corollary:
  every prime = 5 (mod 6) other than 5 and 11 has a pulse that beats his ladder forever.
-/
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

namespace Cyclotomic6

/-- `Phi_6(n) = n^2 - n + 1` is always odd, so `2` never divides it. -/
theorem two_not_dvd_phi6 (n : ℤ) : ¬ (2 : ℤ) ∣ n ^ 2 - n + 1 := by
  intro h
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have e : n ^ 2 - n + 1 = 2 * (2 * k ^ 2 - k) + 1 := by subst hk; ring
    rw [e] at h; omega
  · have e : n ^ 2 - n + 1 = 2 * (2 * k ^ 2 + k) + 1 := by subst hk; ring
    rw [e] at h; omega

/-- In `ZMod p`, a root of `Phi_6` cubes to `-1`. -/
theorem cube_eq_neg_one {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (h : x ^ 2 - x + 1 = 0) : x ^ 3 = -1 := by
  linear_combination (x + 1) * h

/-- Hence it is a sixth root of unity. -/
theorem pow_six_eq_one {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (h : x ^ 2 - x + 1 = 0) : x ^ 6 = 1 := by
  have h3 := cube_eq_neg_one h
  have e : x ^ 6 = (x ^ 3) ^ 2 := by ring
  rw [e, h3]; ring

/-- A root of `Phi_6` is nonzero. -/
theorem root_ne_zero {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (h : x ^ 2 - x + 1 = 0) : x ≠ 0 := by
  intro hx
  rw [hx] at h
  norm_num at h

/-- **THE CYCLOTOMIC STEP.** If a prime divides `Phi_6(n)` then it is `3` or `1 mod 6`. -/
theorem prime_dvd_phi6 {p : ℕ} (hp : p.Prime) {n : ℤ}
    (h : (p : ℤ) ∣ n ^ 2 - n + 1) : p = 3 ∨ p % 6 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  -- `p` is not 2, because `Phi_6` is odd
  have hp2 : p ≠ 2 := by
    intro hpe
    rw [hpe] at h
    exact two_not_dvd_phi6 n (by exact_mod_cast h)
  -- move to `ZMod p`
  have hx : ((n : ZMod p)) ^ 2 - (n : ZMod p) + 1 = 0 := by
    have hz : ((n ^ 2 - n + 1 : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h
    push_cast at hz
    exact hz
  set x : ZMod p := (n : ZMod p) with hxdef
  have hne0 : x ≠ 0 := root_ne_zero hx
  have h6 : orderOf x ∣ 6 := orderOf_dvd_of_pow_eq_one (pow_six_eq_one hx)
  -- order 1 is impossible
  have hne1 : orderOf x ≠ 1 := by
    intro h1
    rw [orderOf_eq_one_iff] at h1
    rw [h1] at hx
    norm_num at hx
  -- order 3 is impossible: it would force `p = 2`
  have hne3 : orderOf x ≠ 3 := by
    intro h3
    have hone : x ^ 3 = 1 := by rw [← h3]; exact pow_orderOf_eq_one x
    have hneg : x ^ 3 = -1 := cube_eq_neg_one hx
    have hc : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast; linear_combination hneg - hone
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp hc
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  -- so the order is 2 or 6
  have hcases : orderOf x = 2 ∨ orderOf x = 6 := by
    have hz : orderOf x ≠ 0 := by
      intro h0; rw [h0] at h6; exact absurd h6 (by decide)
    have hle : orderOf x ≤ 6 := Nat.le_of_dvd (by norm_num) h6
    interval_cases hk : (orderOf x) <;> revert h6 <;> simp_all
  rcases hcases with hord | hord
  · -- order 2: `x^2 = 1` and `x^2 = x - 1`, so `x = 2`, so `p | 3`
    left
    have hsq : x ^ 2 = 1 := by rw [← hord]; exact pow_orderOf_eq_one x
    have hx2 : x = 2 := by linear_combination hsq - hx
    rw [hx2] at hx
    have hc : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination hx
    have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff (ZMod p) p 3).mp hc
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd
  · -- order 6: `6 | p - 1`
    right
    have hdvd : orderOf x ∣ p - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne0)
    rw [hord] at hdvd
    obtain ⟨c, hc⟩ := hdvd
    have h2 := hp.two_le
    omega

/-! ### The corollary for his ladder

`LadderPrimes.lean` proves `r (k+2) + r (k+1) = r (k+1) ^ 2 + 1`, which says each radix from
seat 2 on is `Phi_6` of the previous one. Combining that with the step above: every prime
factor of a radix from seat 2 on is `3` or `1 mod 6`. Since the primes dividing the weights
are `5` itself or divide some ratio `r k` with `k >= 1`, and `r 1 = 11`, no prime `= 5 mod 6`
other than `5` and `11` divides any weight -- so its pulse never reaches zero.
(`r 0 = 3` is not a ratio of the ladder; see LadderPrimes.lean.) -/

/-- Packaged for the ladder: a prime that is `5 mod 6` and divides `Phi_6(n)` is `5` or `11`
    only by being excluded here -- it cannot divide `Phi_6(n)` at all. -/
theorem five_mod_six_not_dvd_phi6 {p : ℕ} (hp : p.Prime) (h5 : p % 6 = 5) (n : ℤ) :
    ¬ (p : ℤ) ∣ n ^ 2 - n + 1 := by
  intro h
  rcases prime_dvd_phi6 hp h with h3 | h1
  · rw [h3] at h5; norm_num at h5
  · omega

end Cyclotomic6
