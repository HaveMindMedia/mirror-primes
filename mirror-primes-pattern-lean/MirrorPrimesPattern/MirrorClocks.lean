module

public import Mathlib

@[expose] public section

/-!
# Mirror clocks (Turaq Rayn-McLean, 11-30-2026)

The mirror of x in base b is x with its digits read the other way round,
`mirror b x = ofDigits b (digits b x).reverse` (leading zeros of the turned number drop off).
For a prime p and an offset c the mirror he reads is `mirror b (p - c)`.

A clock is a number q read on the digits. The number reads its digits at b, the mirror reads the
same digits at 1/b. On the first layer of clocks, q dividing b - 1 or b + 1, the base is 1 or -1
on the clock, so 1/b is b again and the mirror keeps the number's reading (up to the sign of the
length on b + 1). That is the shield.

* `mirror_digit_law`      : mirror(x) * b = b^n * (digits of x read at u), for any u with u * b = 1,
                            in any commutative ring (n the digit count). No subtraction anywhere.
* `mirror_reads_at_inverse`: for x > 0, mirror(x) = b^(n-1) * (digits of x read at u).
* `mirror_clock_minus`    : q | b - 1 gives mirror(x) = x on the clock (in ZMod q).
* `mirror_clock_plus`     : q | b + 1 gives mirror(x) = (-1)^(n-1) * x on the clock.
* `clock_dvd_mirror_iff`  : on a first-layer clock, q | mirror(x) exactly when q | x.
* `offset_shield`         : q a clock with 1 < q < p, q | c, c < p, p prime: q never divides mirror(p - c).
* `opposite_classes_three`: on the clock of 3, offsets c1 = 1 and c2 = 2 (mod 3) below a prime p > 3:
                            one of mirror(p - c1), mirror(p - c2) is a multiple of 3, so they are never
                            both primes above 3. Exact zero overlap.
* `mirror_two_ends`       : x = a + b * y with a < b: mirror(x) = a * b^m + mirror(y), m the digit count
                            of y. The bottom digit goes to the top place with weight w = b^m.
* `two_ends_clock`        : so q | mirror(x) exactly when a * w + mirror(y) = 0 on the clock.
No sorry, no admit, no native_decide.
-/

namespace MirrorClocks

/-- The mirror of x in base b: its digits read the other way round. -/
def mirror (b x : ℕ) : ℕ := Nat.ofDigits b (Nat.digits b x).reverse

/-- A first-layer clock of base b: q divides b - 1 or b + 1. -/
def Clock (b q : ℕ) : Prop := q ∣ b - 1 ∨ q ∣ b + 1

/-- Reading a digit list with one more digit on top. -/
theorem ofDigits_snoc {R : Type*} [CommSemiring R] (b : R) (L : List ℕ) (d : ℕ) :
    Nat.ofDigits b (L ++ [d]) = Nat.ofDigits b L + b ^ L.length * d := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons a L ih =>
    simp only [List.cons_append, Nat.ofDigits, ih, List.length_cons, pow_succ]
    ring

/-- Turning any digit list: read at b and shifted once, it is the list read at u (u * b = 1)
and shifted by the length. -/
theorem reverse_law {R : Type*} [CommSemiring R] (b u : R) (hu : u * b = 1) (L : List ℕ) :
    Nat.ofDigits b L.reverse * b = b ^ L.length * Nat.ofDigits u L := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons d L ih =>
    rw [List.reverse_cons, ofDigits_snoc, List.length_reverse, add_mul, ih]
    simp only [Nat.ofDigits, List.length_cons]
    calc b ^ L.length * Nat.ofDigits u L + b ^ L.length * (d : R) * b
        = b ^ L.length * ((u * b) * Nat.ofDigits u L) + b ^ L.length * (d : R) * b := by
          rw [hu, one_mul]
      _ = b ^ (L.length + 1) * ((d : R) + u * Nat.ofDigits u L) := by ring

/-- 1. THE DIGIT LAW: the number reads its digits at b, the mirror reads the same digits at 1/b.
In any commutative ring R with u * b = 1 (for R = ZMod q this is b * b' = 1 mod q), with n the
digit count of x: mirror(x) * b = b^n * (digits of x read at u). -/
theorem mirror_digit_law {R : Type*} [CommRing R] (b x : ℕ) (u : R) (hu : u * (b : R) = 1) :
    (mirror b x : R) * b = (b : R) ^ (Nat.digits b x).length * Nat.ofDigits u (Nat.digits b x) := by
  rw [mirror, Nat.coe_ofDigits]
  exact reverse_law _ u hu _

/-- 1'. The same law with the shift taken off: for x > 0,
mirror(x) = b^(n-1) * (digits of x read at u). -/
theorem mirror_reads_at_inverse {R : Type*} [CommRing R] (b x : ℕ) (hx : 0 < x) (u : R)
    (hu : u * (b : R) = 1) :
    (mirror b x : R) =
      (b : R) ^ ((Nat.digits b x).length - 1) * Nat.ofDigits u (Nat.digits b x) := by
  have hlen : (Nat.digits b x) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 (by omega)
  obtain ⟨m, hm⟩ : ∃ m, (Nat.digits b x).length = m + 1 :=
    ⟨(Nat.digits b x).length - 1, by
      have := List.length_pos_iff.2 hlen; omega⟩
  have h := mirror_digit_law b x u hu
  rw [hm, pow_succ] at h
  rw [hm, Nat.add_sub_cancel]
  calc (mirror b x : R) = (mirror b x : R) * b * u := by rw [mul_assoc, mul_comm (b : R) u, hu, mul_one]
    _ = _ := by rw [h]; linear_combination (↑b ^ m * Nat.ofDigits u (Nat.digits b x)) * hu

/-- The digits of x read at the base give x back, in any ring. -/
theorem read_at_base {R : Type*} [CommRing R] (b x : ℕ) :
    Nat.ofDigits (b : R) (Nat.digits b x) = (x : R) := by
  rw [← Nat.coe_ofDigits, Nat.ofDigits_digits]

/-- 2a. FIRST-LAYER SHIELD, b - 1: when q divides b - 1 (b ≥ 1), the mirror is x on the clock. -/
theorem mirror_clock_minus (b q x : ℕ) (hb : 1 ≤ b) (hq : q ∣ b - 1) :
    (mirror b x : ZMod q) = x := by
  have hb1 : (b : ZMod q) = 1 := by
    have h0 : ((b - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hq
    have : b = (b - 1) + 1 := by omega
    rw [this, Nat.cast_add, h0, Nat.cast_one, zero_add]
  have h := mirror_digit_law (R := ZMod q) b x 1 (by rw [hb1, one_mul])
  rw [hb1, mul_one, one_pow, one_mul] at h
  rw [h, ← read_at_base (R := ZMod q) b x, hb1]

/-- 2b. FIRST-LAYER SHIELD, b + 1: when q divides b + 1, the mirror is (-1)^(n-1) * x on the
clock, n the digit count of x. -/
theorem mirror_clock_plus (b q x : ℕ) (hq : q ∣ b + 1) :
    (mirror b x : ZMod q) = (-1) ^ ((Nat.digits b x).length - 1) * x := by
  have hbm : (b : ZMod q) = -1 := by
    have h0 : ((b + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hq
    rw [Nat.cast_add, Nat.cast_one] at h0
    linear_combination h0
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [mirror]
  · rw [mirror_reads_at_inverse (R := ZMod q) b x hx (-1) (by rw [hbm]; ring), hbm,
      ← read_at_base (R := ZMod q) b x, hbm]

/-- 2c. COROLLARY: on a first-layer clock, q divides the mirror exactly when q divides x. -/
theorem clock_dvd_mirror_iff (b q x : ℕ) (hb : 1 ≤ b) (hq : Clock b q) :
    q ∣ mirror b x ↔ q ∣ x := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  rcases hq with hq | hq
  · rw [mirror_clock_minus b q x hb hq]
  · rw [mirror_clock_plus b q x hq]
    constructor
    · intro h
      have := congrArg (fun z => (-1 : ZMod q) ^ ((Nat.digits b x).length - 1) * z) h
      simpa [← mul_assoc, ← mul_pow] using this
    · intro h; rw [h, mul_zero]

/-- 3. SHIELD OF AN OFFSET: q a first-layer clock of base b with 1 < q < p, q | c, c < p,
p prime: q never divides the mirror of p - c. -/
theorem offset_shield (b q p c : ℕ) (hb : 1 ≤ b) (hq : Clock b q) (hq1 : 1 < q)
    (hp : p.Prime) (hqp : q < p) (hqc : q ∣ c) (hcp : c < p) :
    ¬ q ∣ mirror b (p - c) := by
  rw [clock_dvd_mirror_iff b q _ hb hq]
  intro h
  have hdp : q ∣ p := by
    have := Nat.dvd_add h hqc
    rwa [Nat.sub_add_cancel hcp.le] at this
  rcases (Nat.dvd_prime hp).1 hdp with h1 | h1 <;> omega

/-- 4a. OPPOSITE CLASSES ON THE CLOCK OF 3: when 3 is a clock of base b (3 | b - 1, as in base 10,
or 3 | b + 1), for a prime p > 3 and offsets c1 = 1, c2 = 2 (mod 3) below p, one of the two mirrors
is a multiple of 3. -/
theorem three_takes_one (b p c1 c2 : ℕ) (hb : 1 ≤ b) (h3 : Clock b 3) (hp : p.Prime) (hp3 : 3 < p)
    (hc1 : c1 % 3 = 1) (hc2 : c2 % 3 = 2) (h1p : c1 < p) (h2p : c2 < p) :
    3 ∣ mirror b (p - c1) ∨ 3 ∣ mirror b (p - c2) := by
  rw [clock_dvd_mirror_iff b 3 _ hb h3, clock_dvd_mirror_iff b 3 _ hb h3]
  have hp3' : p % 3 ≠ 0 := by
    intro h0
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  omega

/-- 4. EXACT ZERO OVERLAP: on the clock of 3, the mirrors of p - c1 and p - c2 (c1 = 1, c2 = 2
mod 3) are never both primes above 3. -/
theorem opposite_classes_three (b p c1 c2 : ℕ) (hb : 1 ≤ b) (h3 : Clock b 3) (hp : p.Prime)
    (hp3 : 3 < p) (hc1 : c1 % 3 = 1) (hc2 : c2 % 3 = 2) (h1p : c1 < p) (h2p : c2 < p) :
    ¬ ((mirror b (p - c1)).Prime ∧ 3 < mirror b (p - c1) ∧
       (mirror b (p - c2)).Prime ∧ 3 < mirror b (p - c2)) := by
  rintro ⟨hq1, h31, hq2, h32⟩
  rcases three_takes_one b p c1 c2 hb h3 hp hp3 hc1 hc2 h1p h2p with h | h
  · rcases (Nat.dvd_prime hq1).1 h with h' | h' <;> omega
  · rcases (Nat.dvd_prime hq2).1 h with h' | h' <;> omega

/-- 4b. Base 10 by name: 3 is a clock of base 10. -/
theorem opposite_classes_three_base_ten (p c1 c2 : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (hc1 : c1 % 3 = 1) (hc2 : c2 % 3 = 2) (h1p : c1 < p) (h2p : c2 < p) :
    ¬ ((mirror 10 (p - c1)).Prime ∧ 3 < mirror 10 (p - c1) ∧
       (mirror 10 (p - c2)).Prime ∧ 3 < mirror 10 (p - c2)) :=
  opposite_classes_three 10 p c1 c2 (by norm_num) (Or.inl (by norm_num)) hp hp3 hc1 hc2 h1p h2p

/-- 5. THE TWO ENDS: x = a + b * y with a < b (a the bottom digit). The mirror puts a on the top
place with weight w = b^m, m the digit count of y: mirror(x) = a * b^m + mirror(y). -/
theorem mirror_two_ends (b a y : ℕ) (hb : 1 < b) (ha : a < b) :
    mirror b (a + b * y) = a * b ^ (Nat.digits b y).length + mirror b y := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · rcases Nat.eq_zero_or_pos y with rfl | hy0
    · simp [mirror]
    · rw [mirror, Nat.digits_add b hb 0 y ha (Or.inr (by omega)), List.reverse_cons,
        ofDigits_snoc]
      simp [mirror]
  · rw [mirror, Nat.digits_add b hb a y ha (Or.inl (by omega)), List.reverse_cons, ofDigits_snoc,
      List.length_reverse, mirror]
    push_cast; ring

/-- 5'. SHIELD CONDITION AT THE TWO ENDS: q divides mirror(a + b * y) exactly when
a * w + mirror(y) = 0 on the clock, with w = b^m read mod q. -/
theorem two_ends_clock (b q a y : ℕ) (hb : 1 < b) (ha : a < b) :
    q ∣ mirror b (a + b * y) ↔
      ((a : ZMod q) * (b : ZMod q) ^ (Nat.digits b y).length + (mirror b y : ZMod q) = 0) := by
  rw [← ZMod.natCast_eq_zero_iff, mirror_two_ends b a y hb ha]
  push_cast; rfl

end MirrorClocks
