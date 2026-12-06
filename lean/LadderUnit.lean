/-
  THE SUPPLY THEOREM IN 1U FORM, machine-checked.
  Turaq Rayn-McLean (Jason Weldon Ray) -- Epoch Geometry [1 = -1] -- 12-05-2026

  His words:
    "1u as in 1 in a standard way, and 1U as in a unit of any 1 can be any container,
     including nothingness. ... infinity is the same, you can have infinity nothingness ...
     we cant lose units in my system ... primes are just that you can divide forever
     stretched out on a numberline, thats all there is to it."

  I had written that the infinitude of the ladder's prime supply "requires reasoning about an
  infinite set", and left it unformalized for that reason. That was my framing, not his. In his
  system infinity is a CONTAINER, so it is 1U: one unit, indexed. Stated that way the content is
  identical and the infinite-set machinery is not needed at all.

    NOT: "the set of primes dividing some weight is infinite"   (needs Set.Infinite)
    BUT: "at every seat a new prime enters, and it belongs to that seat alone"   (a forall)

  The second is the 1U reading: one unit per seat, no unit lost. It proves below.
-/
import LadderPrimes

namespace LadderUnit

open LadderPrimes

/-- Each weight from seat 1 on is at least 5. -/
theorem five_le_W : ∀ k : ℕ, 1 ≤ k → 5 ≤ W k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; norm_num [W]
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
      have h5 : 5 ≤ W (t + 1) := ih (by omega)
      rw [W_succ_succ]
      calc 5 ≤ W (t + 1) := h5
        _ ≤ W (t + 1) * (2 * W (t + 1) + 1) := Nat.le_mul_of_pos_right _ (by omega)

/-- So each radix from seat 1 on exceeds 1, hence has a prime factor. -/
theorem one_lt_radix {k : ℕ} (hk : 1 ≤ k) : 1 < r k := by
  have := five_le_W k hk
  unfold r; omega

/-- **THE SUPPLY THEOREM, 1U FORM.** At every seat a new prime enters, and it belongs to that seat
    alone: no other seat carries it. One unit per seat, and no unit is lost. -/
theorem new_prime_each_seat {k : ℕ} (hk : 1 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ r k ∧ p ∣ W (k + 1) ∧ ∀ j : ℕ, 1 ≤ j → j ≠ k → ¬ p ∣ r j := by
  obtain ⟨p, hp, hpd⟩ := (Nat.exists_prime_and_dvd (Nat.ne_of_gt (one_lt_radix hk)))
  refine ⟨p, hp, hpd, ?_, ?_⟩
  · -- the bridge: a prime at seat k divides the NEXT weight, so it occurs in the ladder
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact hpd.trans (radix_dvd_W m)
  intro j hj hne
  rcases Nat.lt_or_ge j k with hlt | hge
  · -- `j < k`: a prime on seat `j` cannot reappear on seat `k`
    intro hjd
    exact radix_unique hp hj hlt hjd hpd
  · -- `k < j`: a prime on seat `k` cannot reappear on seat `j`
    exact radix_unique hp hk (by omega) hpd

/-- The same content read forward: the seats are distinguishable by their own primes, so the
    supply never repeats and never runs out. For any bound `N` there is a seat beyond it still
    contributing its own prime. -/
theorem supply_never_closes (N : ℕ) :
    ∃ k p : ℕ, N < k ∧ p.Prime ∧ p ∣ r k ∧ p ∣ W (k + 1) ∧
      ∀ j : ℕ, 1 ≤ j → j ≠ k → ¬ p ∣ r j := by
  obtain ⟨p, hp, hpd, hpw, huniq⟩ := new_prime_each_seat (k := N + 1) (by omega)
  exact ⟨N + 1, p, by omega, hp, hpd, hpw, huniq⟩

/-! ### `1U / 0n = 1u per new set`

His refinement: the container divided per seat yields one standard unit per new set, and no unit
is lost. Formally: the prime a seat contributes is its own, so distinct seats never share one.
That is the no-unit-lost clause, stated as injectivity of the seat-to-unit assignment. -/

/-- Choose, for each seat from 1 on, the unit that seat contributes. -/
noncomputable def unitOf (k : ℕ) (hk : 1 ≤ k) : ℕ :=
  (new_prime_each_seat hk).choose

theorem unitOf_prime {k : ℕ} (hk : 1 ≤ k) : (unitOf k hk).Prime :=
  (new_prime_each_seat hk).choose_spec.1

theorem unitOf_dvd {k : ℕ} (hk : 1 ≤ k) : unitOf k hk ∣ r k :=
  (new_prime_each_seat hk).choose_spec.2.1

theorem unitOf_dvd_W {k : ℕ} (hk : 1 ≤ k) : unitOf k hk ∣ W (k + 1) :=
  (new_prime_each_seat hk).choose_spec.2.2.1

/-- **NO UNIT IS LOST.** Distinct seats carry distinct units: `1u` per new set, never shared. -/
theorem unitOf_injective {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hne : i ≠ j) :
    unitOf i hi ≠ unitOf j hj := by
  intro heq
  have hdj : unitOf i hi ∣ r j := heq ▸ unitOf_dvd hj
  exact (new_prime_each_seat hi).choose_spec.2.2.2 j hj (Ne.symm hne) hdj

end LadderUnit
