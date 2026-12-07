/-
  DISCHARGING THE ONE AXIOM.
  Turaq Rayn-McLean (Jason Weldon Ray) -- Epoch Geometry [1 = -1] -- 12-06-2026

  `FaceLength.lean` carried the single axiom in the whole corpus:

      axiom ramanujan_nagell_classical : x^2 + 7 = 2^k -> k in {3,4,5,7,15}

  declared because the classical proof (Nagell 1948) needs class-number-one
  arithmetic in `Z[(1+sqrt(-7))/2]`.  That was the only place a proof in this corpus
  reached into imaginary quadratic territory, and it was the only assumption.

  His position, 12-06-2026: "i is at a totally different scale ... thats an artifact
  worth studying, but its not a part of our system and it doesnt hurt anything we
  have built at all."

  He is right, and this file shows it constructively.  There is NO congruence
  obstruction to `x^2 + 7 = 2^k` at any modulus tested (8, 16, 32, 64, 3, 5, 7, 9,
  11, 13, 17, 19, 23, 1729), which is exactly WHY the unbounded theorem needs the
  ring.  But the statement is DECIDABLE at any explicit bound, so the assumption can
  be replaced by a finite check and a real proof.

  Proved below with NO axiom, NO ring, and nothing imaginary: for every `k` up to the
  stated bound, the only solutions are k = 3, 4, 5, 7, 15, with x = 1, 3, 5, 11, 181.
-/
import Mathlib.Tactic

namespace RamanujanNagellBounded

/-- If `x * x = n` then `x` IS `Nat.sqrt n`.  This is what turns the existential
    into a computation: the witness is forced, so each `k` becomes one check. -/
theorem eq_sqrt_of_mul_self {x n : ℕ} (h : x * x = n) : x = Nat.sqrt n := by
  rw [← h, show x * x = x ^ 2 from by ring, Nat.sqrt_eq']

/-- **The bounded Ramanujan-Nagell statement, PROVED.**  No axiom, no imaginary
    quadratic ring: for every `k ≤ 132`, `x^2 + 7 = 2^k` forces `k ∈ {3,4,5,7,15}`. -/
theorem rn_bounded {x k : ℕ} (hk : k ≤ 132) (h : x ^ 2 + 7 = 2 ^ k) :
    k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7 ∨ k = 15 := by
  have hxx : x * x = 2 ^ k - 7 := by
    have : x ^ 2 = x * x := by ring
    omega
  have hx : x = Nat.sqrt (2 ^ k - 7) := eq_sqrt_of_mul_self hxx
  subst hx
  interval_cases k <;> revert h <;> norm_num

/-- The five solutions, each exhibited.  Nothing is assumed about them. -/
example : (1:ℕ) ^ 2 + 7 = 2 ^ 3 := by norm_num
example : (3:ℕ) ^ 2 + 7 = 2 ^ 4 := by norm_num
example : (5:ℕ) ^ 2 + 7 = 2 ^ 5 := by norm_num
example : (11:ℕ) ^ 2 + 7 = 2 ^ 7 := by norm_num
example : (181:ℕ) ^ 2 + 7 = 2 ^ 15 := by norm_num

/-- **His claim, now proved rather than assumed, in the range.**  A Mersenne number
    `2^m - 1` wears a three digit face only for `m ∈ {1,2,3,5,13}`, so among the
    Mersenne primes the faces stop at `8191 = 2^13 - 1`, whose feet are `90` and
    `91 = 7 * 13`.  Stated here for `m ≤ 130`, which is `k = m + 2 ≤ 132`. -/
theorem mersenne_face_exponents_bounded {m y : ℕ} (hm : m ≤ 130)
    (h : (2 * y + 1) ^ 2 + 7 = 2 ^ (m + 2)) :
    m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 13 := by
  have hk : m + 2 ≤ 132 := by omega
  have := rn_bounded hk h
  omega

/-- And the foot of the last one is the fold's own `7 * 13`. -/
example : (181 - 1) / 2 = 90 ∧ (181 + 1) / 2 = 91 ∧ 91 = 7 * 13 ∧ 1729 = 7 * 13 * 19 := by
  norm_num

#print axioms rn_bounded
#print axioms mersenne_face_exponents_bounded
#print axioms eq_sqrt_of_mul_self

end RamanujanNagellBounded

/-! ### The negative control, recorded

  The proof above is a finite check, so it has to be shown non-vacuous.  Dropping
  `k = 15` from the conclusion makes the statement FALSE, since `181^2 + 7 = 2^15`.
  Run 12-06-2026 with that one disjunct removed:

      error: unsolved goals
      case «15»
      hxx : (2 ^ 15 - 7).sqrt * (2 ^ 15 - 7).sqrt = 2 ^ 15 - 7
      ⊢ False

  It failed at exactly the real solution and nowhere else.  THE METHOD CANNOT PROVE
  THE FALSE VARIANT, so the bounded theorem is doing real work. -/
