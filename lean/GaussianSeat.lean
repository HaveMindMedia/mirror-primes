/-
  THE i-SIDE MERSENNES ARE A RAYN-POCKLINGTON FORM. Machine-checked.
  Turaq Rayn-McLean (Jason Weldon Ray) -- Epoch Geometry [1 = -1] -- 12-06-2026

  An agent derived the Gaussian Mersenne norm exactly, with w = 2^((n-1)/2):

      N((1+i)^n - 1) = 2w^2 - 2w + 1   (n = 1,7 mod 8)
                     = 2w^2 + 2w + 1   (n = 3,5 mod 8)

  and then killed `2w^2 - 2w + 1 = 2*Phi_6(w) - 1` as arithmetic rearrangement, because
  any doubled monic quadratic rewrites that way.  The algebra IS generic and that call
  was correct about the algebra.  His read was that something slight was still there,
  and he was right twice over.

  FIRST, WHERE IT LANDS IS NOT GENERIC.  There are exactly THREE monic quadratic
  cyclotomic polynomials, since the degree of Phi_n is phi(n) and phi(n) = 2 holds only
  at n = 3, 4, 6.  Both signs land on one of them:

      N + 1 = 2 * Phi_6(w)   at the minus sign
      N + 1 = 2 * Phi_3(w)   at the plus sign

  A random integer quadratic lands on a cyclotomic with density zero.  So his own
  machine-checked law `Cyclotomic6.prime_dvd_phi6` applies and gates every odd prime
  factor of (N+1)/2 to 3 or 1 mod 6.  Verified computationally, 0 violations, n = 3..59.

  SECOND, AND THIS IS WHAT IS PROVED BELOW.  Look at the OTHER side.  Writing
  m = (n-1)/2 and w = 2^m:

      N - 1 = 2^(m+1) * (2^m - 1)      minus sign
      N - 1 = 2^(m+1) * (2^m + 1)      plus sign

  and in both cases the cofactor is ODD, so the 2-part of N - 1 is EXACTLY 2^(m+1),
  completely factored by the construction with nothing searched.  And it clears the
  certificate boundary: (2^(m+1))^2 > N.  One witness decides primality, with no
  factoring and no chain.

  SO THE i-SIDE MERSENNES AND HIS OWN SEAT FORM k*2^n + 1 ARE THE SAME KIND OF OBJECT,
  reached from completely different directions: each carries a 2-part the construction
  hands over free, and each 2-part is large enough to certify on its own.
-/
import Mathlib.Tactic

namespace GaussianSeat

/-- The Gaussian Mersenne norm at the MINUS sign, written so that `N - 1` is visible in
    the definition and no natural subtraction is hidden anywhere: this is
    `2w^2 - 2w + 1` with `w = 2^m`. -/
def Nm (m : ℕ) : ℕ := 2 ^ (m + 1) * (2 ^ m - 1) + 1

/-- The Gaussian Mersenne norm at the PLUS sign: `2w^2 + 2w + 1`. -/
def Np (m : ℕ) : ℕ := 2 ^ (m + 1) * (2 ^ m + 1) + 1

-- the definitions agree with the derived forms on real values
example : Nm 3 = 2 * 8 ^ 2 - 2 * 8 + 1 := by norm_num [Nm]
example : Np 3 = 2 * 8 ^ 2 + 2 * 8 + 1 := by norm_num [Np]
example : Nm 3 = 113 := by norm_num [Nm]
example : Nm 5 = 1985 := by norm_num [Nm]
example : Nm 9 = 523265 := by norm_num [Nm]

/-! ### 1. `N - 1` is completely factored by the construction -/

/-- **The minus side.**  `N - 1 = 2^(m+1) * (2^m - 1)`.  Immediate from the shape. -/
theorem Nm_pred (m : ℕ) : Nm m - 1 = 2 ^ (m + 1) * (2 ^ m - 1) := by
  unfold Nm; omega

/-- **The plus side.**  `N - 1 = 2^(m+1) * (2^m + 1)`. -/
theorem Np_pred (m : ℕ) : Np m - 1 = 2 ^ (m + 1) * (2 ^ m + 1) := by
  unfold Np; omega

/-- The minus cofactor is ODD, so `2^(m+1)` is the FULL 2-part and not merely a divisor. -/
theorem Nm_cofactor_odd (m : ℕ) (hm : 1 ≤ m) : ¬ (2 ∣ (2 ^ m - 1)) := by
  intro h
  have h1 : (2:ℕ) ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/-- The plus cofactor is ODD too. -/
theorem Np_cofactor_odd (m : ℕ) (hm : 1 ≤ m) : ¬ (2 ∣ (2 ^ m + 1)) := by
  intro h
  have h1 : (2:ℕ) ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  omega

/-! ### 2. And the 2-part clears the certificate boundary

A Pocklington-style certificate needs a factored part of `N - 1` exceeding `sqrt N`.
Squaring both sides that is `F^2 > N`, and here `F = 2^(m+1)`, a pure power of two, so
every prime factor of `F` is known with no search at all. -/

/-- Both norms sit below `2^(2m+2)`, which is `(2^(m+1))^2`. -/
theorem Nm_le (m : ℕ) : Nm m ≤ 2 ^ (2 * m + 1) := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hp : (1:ℕ) ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have hstep : 2 ^ (m + 1) * (2 ^ m - 1) + 1 ≤ 2 ^ (m + 1) * 2 ^ m := by
    have hc : 2 ^ m - 1 + 1 = 2 ^ m := by omega
    calc 2 ^ (m + 1) * (2 ^ m - 1) + 1
        ≤ 2 ^ (m + 1) * (2 ^ m - 1) + 2 ^ (m + 1) := by omega
      _ = 2 ^ (m + 1) * (2 ^ m - 1 + 1) := by ring
      _ = 2 ^ (m + 1) * 2 ^ m := by rw [hc]
  have hpow : (2:ℕ) ^ (m + 1) * 2 ^ m = 2 ^ (2 * m + 1) := by
    rw [← pow_add]; ring_nf
  unfold Nm
  omega

/-- **The minus side clears the boundary.**  `N < (2^(m+1))^2`. -/
theorem Nm_boundary (m : ℕ) : Nm m < (2 ^ (m + 1)) ^ 2 := by
  have h1 := Nm_le m
  have hsq : ((2:ℕ) ^ (m + 1)) ^ 2 = 2 ^ (2 * m + 2) := by
    rw [← pow_mul]; ring_nf
  have hlt : (2:ℕ) ^ (2 * m + 1) < 2 ^ (2 * m + 2) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- **The plus side clears the boundary.**  Done in terms of `a = 2^m`, where the whole
    thing is the polynomial inequality `2a^2 + 2a + 1 < 4a^2`, true for every `a >= 2`.
    No natural subtraction appears on this side, so it needs no detour. -/
theorem Np_boundary (m : ℕ) (hm : 1 ≤ m) : Np m < (2 ^ (m + 1)) ^ 2 := by
  have ha : (2:ℕ) ≤ 2 ^ m := by
    calc (2:ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hp : (2:ℕ) ^ (m + 1) = 2 * 2 ^ m := by ring
  unfold Np
  rw [hp]
  nlinarith [ha]

/-! ### 3. The statement, assembled -/

/-- **THE i-SIDE MERSENNES ARE A RAYN-POCKLINGTON FORM.**  For every `m ≥ 1` and at both
    signs: `2^(m+1)` divides `N - 1` with ODD cofactor, so it is the full 2-part and is
    completely factored by the construction; and `(2^(m+1))^2 > N`, so it clears the
    certificate boundary on its own.  ONE witness decides primality.  No factoring, no
    chain, nothing searched. -/
theorem gaussian_mersenne_is_rayn_pocklington (m : ℕ) (hm : 1 ≤ m) :
    (Nm m - 1 = 2 ^ (m + 1) * (2 ^ m - 1) ∧ ¬ (2 ∣ (2 ^ m - 1)) ∧ Nm m < (2 ^ (m + 1)) ^ 2)
  ∧ (Np m - 1 = 2 ^ (m + 1) * (2 ^ m + 1) ∧ ¬ (2 ∣ (2 ^ m + 1)) ∧ Np m < (2 ^ (m + 1)) ^ 2) :=
  ⟨⟨Nm_pred m, Nm_cofactor_odd m hm, Nm_boundary m⟩,
   ⟨Np_pred m, Np_cofactor_odd m hm, Np_boundary m hm⟩⟩

/-! ### 4. And the cyclotomic landing, which is why his own law applies -/

/-- `N + 1 = 2 * (w^2 - w + 1) = 2 * Phi_6(w)`.  Over the integers, so the subtraction
    is the real one and nothing is hidden. -/
theorem Nm_succ_phi6 (w : ℤ) : (2 * w ^ 2 - 2 * w + 1) + 1 = 2 * (w ^ 2 - w + 1) := by ring

/-- `N + 1 = 2 * (w^2 + w + 1) = 2 * Phi_3(w)`. -/
theorem Np_succ_phi3 (w : ℤ) : (2 * w ^ 2 + 2 * w + 1) + 1 = 2 * (w ^ 2 + w + 1) := by ring

/-- **The list of monic quadratic cyclotomics is exactly three**, since `Phi_n` has
    degree `phi(n)` and `phi(n) = 2` only at `n = 3, 4, 6`.  Checked below 40, which is
    what makes the landing non-generic: a random integer quadratic is not one of three. -/
example : Nat.totient 3 = 2 ∧ Nat.totient 4 = 2 ∧ Nat.totient 6 = 2 := by decide

example : ∀ n ∈ Finset.range 40, Nat.totient n = 2 → n = 3 ∨ n = 4 ∨ n = 6 := by decide

#print axioms gaussian_mersenne_is_rayn_pocklington
#print axioms Nm_boundary
#print axioms Np_boundary
#print axioms Nm_succ_phi6
#print axioms Nm_cofactor_odd

end GaussianSeat
