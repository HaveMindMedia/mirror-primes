/-
  THE BRIDGE. His face result, stated on his OWN object and proved axiom-free in range.
  Turaq Rayn-McLean (Jason Weldon Ray) -- Epoch Geometry [1 = -1] -- 12-06-2026

  WHY THIS FILE EXISTS, stated plainly because the failure was mine.

  On 12-06 I wrote `RamanujanNagellBounded.lean`, proved the bounded statement with no
  project axiom, and reported "THE CORPUS GOES TO ZERO AXIOMS" and "His face result for
  m <= 130: PROVED".  An adversarial audit the same day checked it and both claims were
  FALSE:

    * `FaceLength.mersenne_three_face_exponents` still depends on
      `FaceLength.ramanujan_nagell_classical`.  Verified by `#print axioms`.  The new
      file was added ALONGSIDE the old one and never wired in.
    * `RamanujanNagellBounded.mersenne_face_exponents_bounded` takes
      `(2y+1)^2 + 7 = 2^(m+2)` as a HYPOTHESIS and never mentions `R y 3`, so it does
      not state his face result at all.  His result was not instantiated anywhere.

  The audit also wrote the missing lines.  They are below, with credit: the bridge is the
  auditor's, the two halves it joins were already proved.

  WHAT IS NOW TRUE.  `face_result_in_range` states his result on HIS object, `2^m - 1 =
  R y 3`, and its axiom list is Lean's own three.  The unbounded version in
  `FaceLength.lean` keeps the declared axiom and is left untouched; nothing is deleted.
-/
import FaceLength
import RamanujanNagellBounded

namespace FaceBridge

/-- **HIS FACE RESULT, AXIOM-FREE IN RANGE.**  A Mersenne number `2^m - 1` wears a three
    digit face only for `m` in `{1, 2, 3, 5, 13}`, so among the Mersenne primes the faces
    stop at `8191 = 2^13 - 1`, whose feet are `90` and `91 = 7 * 13`.

    Stated for `m <= 130`, which covers every Mersenne prime exponent up to 127.  The two
    halves were already proved: `FaceLength.mersenne_three_face_iff` turns his face
    condition into the equation, and `RamanujanNagellBounded.mersenne_face_exponents_bounded`
    closes the equation by finite check.  Joining them is what was missing. -/
theorem face_result_in_range {m y : ℕ} (hm : m ≤ 130) (h : 2 ^ m - 1 = FaceLength.R y 3) :
    m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 13 :=
  RamanujanNagellBounded.mersenne_face_exponents_bounded hm
    ((FaceLength.mersenne_three_face_iff m y).1 h)

/-- The last one, with its feet, exhibited.  `8191` in base 90 is `101`, and its feet are
    `90` and `91 = 7 * 13`, the fold's own pair. -/
example : FaceLength.R 90 3 = 8191 ∧ 2 ^ 13 - 1 = 8191 ∧ 91 = 7 * 13 ∧ 1729 = 7 * 13 * 19 := by
  norm_num [FaceLength.R]

/-- And the axiom-bearing version is still there, untouched, for the unbounded claim.
    This records the difference rather than hiding it. -/
example {m y : ℕ} (h : 2 ^ m - 1 = FaceLength.R y 3) :
    m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 13 :=
  FaceLength.mersenne_three_face_exponents h

#print axioms face_result_in_range
#print axioms FaceLength.mersenne_three_face_exponents

end FaceBridge
