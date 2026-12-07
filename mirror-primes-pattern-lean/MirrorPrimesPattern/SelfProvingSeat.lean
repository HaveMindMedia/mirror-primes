module

public import Mathlib

@[expose] public section

/-!
# The seat read as its own block (Turaq Rayn-McLean, 11-29-2026)

A seat N carries a laid part F of N - 1 (F divides N - 1). For each prime q in F, some base a has its ripple
come round at N - 1 (a^(N-1) leaves 1 on N) but not at (N - 1)/q (a^((N-1)/q) - 1 shares nothing with N).
When the laid part is past the square root of the seat (N < F^2), the seat is prime: it proves itself past
the laid reach.

How: every prime block p on N sees the ripple of a with length exactly q^e on the q-part of F, so F divides
p - 1 and p > F > √N. No block up to √N lands on N.

F is the part of N - 1 laid by the walk's own blocks, so this is the walk's own step past its laid
reach: the seat is read as its own block. Mathlib has no such statement in this version, so the proof is
written out below. (Credits note for referees: the same inequality was reached by a different route in
Pocklington 1914 and Lehmer 1927.)
-/

namespace SelfProvingSeat

/-- On a prime block p of N, the full power of q in the laid part F divides p - 1. -/
theorem prime_power_dvd {N F p q a : ℕ} (hN : 2 ≤ N) (hF : F ∣ N - 1) (hp : p.Prime) (hpN : p ∣ N)
    (hq : q.Prime) (hqF : q ∣ F) (ha : a ^ (N - 1) % N = 1)
    (hc : Nat.Coprime (a ^ ((N - 1) / q) - 1) N) :
    q ^ F.factorization q ∣ p - 1 := by
  have := Fact.mk hp
  have hFpos : F ≠ 0 := by rintro rfl; simp at hF; omega
  obtain ⟨e, he⟩ : ∃ e, F.factorization q = e + 1 :=
    ⟨F.factorization q - 1, by
      have := (hq.dvd_iff_one_le_factorization hFpos).1 hqF; omega⟩
  rw [he]
  have hqe : q ^ (e + 1) ∣ N - 1 := by
    rw [← he]; exact (Nat.ordProj_dvd F q).trans hF
  obtain ⟨c, hcM⟩ := hqe
  have hdiv : (N - 1) / q = q ^ e * c := by
    rw [hcM, pow_succ, mul_comm (q ^ e) q, mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
  -- the ripple of a reaches 1 at N - 1 on the block p
  have h1 : ((a : ZMod p)) ^ (N - 1) = 1 := by
    have hmod : a ^ (N - 1) ≡ 1 [MOD N] := by
      rw [Nat.ModEq, ha, Nat.mod_eq_of_lt (by omega)]
    have := (ZMod.natCast_eq_natCast_iff _ _ p).2 (hmod.of_dvd hpN)
    push_cast at this; exact this
  -- a is not 0, so a ^ m >= 1
  have ha0 : a ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega), Nat.zero_mod] at ha; exact absurd ha (by norm_num)
  -- the ripple of a does not reach 1 at (N - 1) / q on the block p
  have h2 : ((a : ZMod p)) ^ ((N - 1) / q) ≠ 1 := by
    intro h
    have hle : 1 ≤ a ^ ((N - 1) / q) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero ha0)
    have hz : (((a ^ ((N - 1) / q) - 1 : ℕ)) : ZMod p) = 0 := by
      rw [Nat.cast_sub hle]; push_cast; rw [h, sub_self]
    rw [ZMod.natCast_eq_zero_iff] at hz
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc hz hpN)
  set b : ZMod p := (a : ZMod p) ^ c
  have hb : orderOf b = q ^ (e + 1) := by
    apply orderOf_eq_prime_pow (hp := Fact.mk hq)
    · rw [← pow_mul, mul_comm, ← hdiv]; exact h2
    · rw [← pow_mul, mul_comm, ← hcM]; exact h1
  have hb0 : b ≠ 0 := by
    intro h0
    have : b ^ q ^ (e + 1) = 1 := by rw [← hb]; exact pow_orderOf_eq_one b
    rw [h0, zero_pow (pow_ne_zero _ hq.ne_zero)] at this
    exact zero_ne_one this
  rw [← hb]; exact ZMod.orderOf_dvd_card_sub_one hb0

/-- THE SEAT PROVES ITSELF: N >= 2 with a laid part F of N - 1 past √N (N < F^2), and for each prime q in F
a base a whose ripple comes round at N - 1 and not at (N - 1)/q, is prime. -/
theorem seat_proves_itself {N F : ℕ} (hN : 2 ≤ N) (hF : F ∣ N - 1) (hbig : N < F ^ 2)
    (h : ∀ q, q.Prime → q ∣ F → ∃ a, a ^ (N - 1) % N = 1 ∧ Nat.Coprime (a ^ ((N - 1) / q) - 1) N) :
    N.Prime := by
  by_contra hNp
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hNp
  have hFpos : F ≠ 0 := by rintro rfl; simp at hF; omega
  have hFp : F ∣ p - 1 := by
    rw [← Nat.factorization_prime_le_iff_dvd hFpos (by have := hp.two_le; omega)]
    intro q hq
    by_cases hqF : q ∣ F
    · obtain ⟨a, ha, hc⟩ := h q hq hqF
      exact (hq.pow_dvd_iff_le_factorization (by have := hp.two_le; omega)).1
        (prime_power_dvd hN hF hp hpN hq hqF ha hc)
    · rw [Nat.factorization_eq_zero_of_not_dvd hqF]; exact Nat.zero_le _
  have hle : F ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
  have : F ^ 2 < p ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  omega

/-- Seat 97: laid part F = 32 of 96 (97 < 32^2), the only prime in F is 2, base 5. -/
example : Nat.Prime 97 := by
  refine seat_proves_itself (F := 32) (by norm_num) (by norm_num) (by norm_num) ?_
  intro q hq hqF
  have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1
    (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 5 by norm_num; exact hqF))
  subst this
  exact ⟨5, by norm_num, by norm_num⟩

end SelfProvingSeat

#print axioms SelfProvingSeat.seat_proves_itself
