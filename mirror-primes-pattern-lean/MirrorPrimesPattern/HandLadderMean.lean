module

public import Mathlib
public import MirrorPrimesPattern.HandWave
public import MirrorPrimesPattern.HandLine

@[expose] public section

/-!
# The ladder law on its first rung (Turaq Rayn-McLean, 11-30-2026)

The wave E(N) = H(N) - N (1 - ln 2) / 2 steps from seat N to seat N + 2. When N ends in exactly v binary
ones, the even seat N + 1 is 2^v times an odd seat, and the step reads the clean splits of that odd seat
(`HandWave.ladder_step_rung`). The rung mean is proven here on rung 1 (`ladder_one_mean`); the mean
(ln 2 / 2)(2 - v) on every rung v >= 1 is `RungMean.rung_mean`.

* `hand_step`         : at every odd seat N, H(N + 2) - H(N) = 1 + dO(N + 1) - dO(N + 2).
* `oddCuts_pow_mul`   : the clean splits over odd k do not see the doubling: dO(2^v n) = dO(n).
* `ladder_sum`        : THE LADDER SUM ON ANY RUNG v >= 1 (exact). Over the seats N_t = 2^(v+1) t + 2^v - 1,
                        t <= T (the seats ending in exactly v ones), the summed step plus the clean splits of
                        the landing seats N_t + 2 equals (T + 1) plus the clean splits of the odd seats 2t + 1.
* `quarterTilt`       : the odd split points (k, m), k m <= Y, counted + when k m is 1 mod 4 and - when k m is
                        3 mod 4; `quarterTilt_succ` walks it seat by seat, `quarterTilt_bound` holds it inside
                        √Y + 1 (the alternating columns fall, as on the hand line).
* `ladder_one_exact`  : THE FIRST RUNG, EXACT: 2 ∑_{t<=T} [H(4t+3) - H(4t+1)] =
                        (T + 1) + H(4T + 3) - H(2T + 1) + quarterTilt(4T + 3).
* `ladder_one_mean`   : THE FIRST RUNG, MEASURED BY THE KERNEL:
                        |∑_{t<=T} [E(4t+3) - E(4t+1)] - (T + 1) ln 2 / 2| <= 5/4 √(4T+3) + 3/4 √(2T+1) + 2.
                        Mean step (ln 2 / 2)(2 - 1) per seat, with an explicit edge.
-/

open Finset

/-- The quarter sign of a seat: +1 at 1 mod 4, -1 at 3 mod 4, 0 at the even seats. -/
def quarterSign (n : ℕ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- The quarter tilt: the odd split points (k, m), k m <= Y, read column by column (k = 2j + 1), counted
+1 when k m is 1 mod 4 and -1 when k m is 3 mod 4. In column k the odd parts m <= Y / k that are 1 mod 4
number (Y / k + 3) / 4 and those that are 3 mod 4 number (Y / k + 1) / 4. -/
def quarterTilt (Y : ℕ) : ℤ :=
  ∑ j ∈ range (Y + 1), (-1 : ℤ) ^ j *
    ((((Y / (2 * j + 1) + 3) / 4 : ℕ) : ℤ) - (((Y / (2 * j + 1) + 1) / 4 : ℕ) : ℤ))

namespace HandLadderMean

/-- The hand at an odd seat, read against its odd parts. -/
theorem hand_eq (N : ℕ) (hN : N % 2 = 1) : (handCount N : ℤ) = (N + 1) / 2 - oddParts N := by
  have h := SplitLattice.hands_add_oddParts N hN
  rw [← oddParts] at h
  omega

/-- THE HAND STEP: at every odd seat N, H(N + 2) - H(N) = 1 + dO(N + 1) - dO(N + 2). -/
theorem hand_step (N : ℕ) (hN : N % 2 = 1) :
    (handCount (N + 2) : ℤ) - handCount N = 1 + oddCuts (N + 1) - oddCuts (N + 2) := by
  rw [hand_eq N hN, hand_eq (N + 2) (by omega)]
  have h1 := HandWave.oddParts_succ N
  have h2 := HandWave.oddParts_succ (N + 1)
  rw [(Nat.odd_iff.2 hN).neg_one_pow] at h1
  rw [(Nat.even_iff.2 (by omega : (N + 1) % 2 = 0)).neg_one_pow,
    show N + 1 + 1 = N + 2 by ring] at h2
  push_cast at h1 h2 ⊢
  omega

/-- Doubling a seat keeps its clean splits over odd k: dO(2n) = dO(n). -/
theorem oddCuts_two_mul (n : ℕ) : oddCuts (2 * n) = oddCuts n := by
  unfold oddCuts
  congr 1
  ext k
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, hk, hd⟩
    have hd' : k ∣ n := Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.coprime_two_right.2 (Nat.odd_iff.2 hk)) hd
    have : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · omega
      · exact h
    exact ⟨⟨h1, Nat.le_of_dvd this hd'⟩, hk, hd'⟩
  · rintro ⟨⟨h1, h2⟩, hk, hd⟩
    exact ⟨⟨h1, by omega⟩, hk, dvd_mul_of_dvd_right hd 2⟩

/-- dO(2^v n) = dO(n): the ladder does not change the clean splits over odd k. -/
theorem oddCuts_pow_mul (v n : ℕ) : oddCuts (2 ^ v * n) = oddCuts n := by
  induction v with
  | zero => simp
  | succ v ih => rw [pow_succ, mul_comm (2 ^ v) 2, mul_assoc, oddCuts_two_mul, ih]

/-- THE LADDER SUM ON RUNG v (exact, every v >= 1, every T): over the seats N_t = 2^(v+1) t + 2^v - 1
(those ending in exactly v binary ones),
∑_{t<=T} [H(N_t + 2) - H(N_t)] + ∑_{t<=T} dO(N_t + 2) = (T + 1) + ∑_{t<=T} dO(2t + 1).
The rung's even seat N_t + 1 = 2^v (2t + 1) carries the clean splits of the odd seat 2t + 1. -/
theorem ladder_sum (v T : ℕ) (hv : 1 ≤ v) :
    ∑ t ∈ range (T + 1), ((handCount (2 ^ (v + 1) * t + 2 ^ v - 1 + 2) : ℤ) -
        handCount (2 ^ (v + 1) * t + 2 ^ v - 1)) +
      ∑ t ∈ range (T + 1), (oddCuts (2 ^ (v + 1) * t + 2 ^ v - 1 + 2) : ℤ) =
    (T + 1) + ∑ t ∈ range (T + 1), (oddCuts (2 * t + 1) : ℤ) := by
  rw [← sum_add_distrib]
  have hP : 2 ≤ 2 ^ v := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hv
  have key : ∀ t ∈ range (T + 1), ((handCount (2 ^ (v + 1) * t + 2 ^ v - 1 + 2) : ℤ) -
        handCount (2 ^ (v + 1) * t + 2 ^ v - 1)) +
      (oddCuts (2 ^ (v + 1) * t + 2 ^ v - 1 + 2) : ℤ) = 1 + (oddCuts (2 * t + 1) : ℤ) := by
    intro t _
    set P := 2 ^ v with hPdef
    have hPP : 2 ^ (v + 1) = 2 * P := by rw [pow_succ]; ring
    rw [hPP]
    have hodd : (2 * P * t + P - 1) % 2 = 1 := by
      have : P % 2 = 0 := by
        rw [hPdef]; obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
        rw [pow_succ]; simp
      have : (2 * P * t) % 2 = 0 := by rw [mul_assoc]; simp
      omega
    have h := hand_step _ hodd
    have he : 2 * P * t + P - 1 + 1 = 2 ^ v * (2 * t + 1) := by
      rw [← hPdef]; have : 1 ≤ P := by omega
      rw [Nat.sub_add_cancel (by nlinarith)]; ring
    rw [he, oddCuts_pow_mul] at h
    linarith
  rw [sum_congr rfl key, sum_add_distrib]
  simp

/-- The quarter count of one column, (q + 3) / 4 - (q + 1) / 4, jumps by the quarter sign of q. -/
theorem quarter_jump (q : ℕ) (hq : 1 ≤ q) :
    ((((q + 3) / 4 : ℕ) : ℤ) - (((q + 1) / 4 : ℕ) : ℤ)) =
      ((((q - 1 + 3) / 4 : ℕ) : ℤ) - (((q - 1 + 1) / 4 : ℕ) : ℤ)) +
        (if q % 4 = 1 then 1 else if q % 4 = 3 then -1 else 0) := by
  split_ifs <;> omega

/-- One column of the quarter tilt, read at seats n and n + 1: it moves only when the column cuts n + 1
clean, and then by the quarter sign of n + 1. -/
theorem tilt_col (n j : ℕ) :
    (-1 : ℤ) ^ j * ((((n + 1) / (2 * j + 1) + 3) / 4 : ℕ) - (((n + 1) / (2 * j + 1) + 1) / 4 : ℕ) : ℤ) =
      (-1 : ℤ) ^ j * ((((n / (2 * j + 1) + 3) / 4 : ℕ) : ℤ) - (((n / (2 * j + 1) + 1) / 4 : ℕ) : ℤ)) +
        if 2 * j + 1 ∣ n + 1 then quarterSign (n + 1) else 0 := by
  have hs := Nat.succ_div (a := n) (b := 2 * j + 1)
  by_cases h : 2 * j + 1 ∣ n + 1
  · rw [if_pos h] at hs
    rw [if_pos h]
    obtain ⟨q, hq⟩ := h
    have hdiv : (n + 1) / (2 * j + 1) = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    have hm : (n + 1) % 4 = ((2 * j + 1) % 4 * (q % 4)) % 4 := by rw [hq]; exact Nat.mul_mod _ _ _
    rw [hdiv] at hs
    have ha : n / (2 * j + 1) = q - 1 := by rw [hs]; simp
    have hq1 : 1 ≤ q := by rw [hs]; simp
    have hQS : quarterSign (n + 1) =
        (-1 : ℤ) ^ j * (if q % 4 = 1 then 1 else if q % 4 = 3 then -1 else 0) := by
      unfold quarterSign
      rcases Nat.even_or_odd j with he | ho
      · rw [he.neg_one_pow]
        have h4 : (2 * j + 1) % 4 = 1 := by obtain ⟨w, rfl⟩ := he; omega
        rw [h4] at hm
        split_ifs <;> omega
      · rw [ho.neg_one_pow]
        have h4 : (2 * j + 1) % 4 = 3 := by obtain ⟨w, rfl⟩ := ho; omega
        rw [h4] at hm
        split_ifs <;> omega
    rw [hdiv, ha, hQS, quarter_jump q hq1]
    ring
  · rw [if_neg h] at hs
    rw [if_neg h, hs]
    simp

/-- The quarter tilt read over any column range past Y. -/
theorem quarterTilt_range (Y B : ℕ) (hB : Y + 1 ≤ B) :
    quarterTilt Y = ∑ j ∈ range B, (-1 : ℤ) ^ j *
      ((((Y / (2 * j + 1) + 3) / 4 : ℕ) : ℤ) - (((Y / (2 * j + 1) + 1) / 4 : ℕ) : ℤ)) := by
  unfold quarterTilt
  apply sum_subset
  · intro j hj; simp only [mem_range] at hj ⊢; omega
  · intro j _ hj
    simp only [mem_range] at hj
    simp [Nat.div_eq_of_lt (show Y < 2 * j + 1 by omega)]

/-- THE TILT STEP: quarterTilt(n + 1) = quarterTilt(n) + quarterSign(n + 1) dO(n + 1). -/
theorem quarterTilt_succ (n : ℕ) :
    quarterTilt (n + 1) = quarterTilt n + quarterSign (n + 1) * oddCuts (n + 1) := by
  rw [quarterTilt_range (n + 1) (n + 2) le_rfl, quarterTilt_range n (n + 2) (by omega),
    HandWave.oddCuts_cols]
  rw [Nat.cast_sum, Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [tilt_col n j]
  congr 1
  by_cases hd : 2 * j + 1 ∣ n + 1
  · have := Nat.le_of_dvd (by omega) hd
    rw [if_pos hd, if_pos ⟨hd, this⟩]; simp
  · rw [if_neg hd, if_neg (fun h => hd h.1)]; simp

/-- Falling parts, alternating, over the integers: the total sits between 0 and the first part. -/
theorem alt_falling_int (f : ℕ → ℤ) (hf : Antitone f) (h0 : ∀ m, 0 ≤ f m) :
    ∀ n a, 0 ≤ ∑ i ∈ range n, (-1 : ℤ) ^ i * f (a + i) ∧
      ∑ i ∈ range n, (-1 : ℤ) ^ i * f (a + i) ≤ f a := by
  intro n
  induction n with
  | zero => intro a; simp [h0 a]
  | succ n ih =>
    intro a
    rw [sum_range_succ']
    have e : ∑ i ∈ range n, (-1 : ℤ) ^ (i + 1) * f (a + (i + 1)) =
        -∑ i ∈ range n, (-1 : ℤ) ^ i * f (a + 1 + i) := by
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro i _
      rw [pow_succ, show a + (i + 1) = a + 1 + i by ring]; ring
    rw [e]
    obtain ⟨l, u⟩ := ih (a + 1)
    have : f (a + 1) ≤ f a := hf (by omega)
    simp only [pow_zero, one_mul, add_zero]
    constructor <;> linarith

/-- THE TILT BOUND: |quarterTilt Y| <= ⌊√Y⌋ + 1. The first ⌈⌊√Y⌋ / 2⌉ columns give at most one each; past
them the 1 mod 4 parts and the 3 mod 4 parts each fall column by column, so their alternating totals are
held by their first column, which holds at most (⌊√Y⌋ + 3) / 4. -/
theorem quarterTilt_bound (Y : ℕ) : |quarterTilt Y| ≤ (Nat.sqrt Y : ℤ) + 1 := by
  set s := Nat.sqrt Y
  set R := (s + 1) / 2
  have hsY : s ≤ Y := Nat.sqrt_le_self Y
  obtain ⟨T, hT⟩ : ∃ T, Y + 1 = R + T := ⟨Y + 1 - R, by omega⟩
  set f1 : ℕ → ℤ := fun j => (((Y / (2 * j + 1) + 3) / 4 : ℕ) : ℤ)
  set f3 : ℕ → ℤ := fun j => (((Y / (2 * j + 1) + 1) / 4 : ℕ) : ℤ)
  have anti : ∀ c : ℕ, Antitone (fun j : ℕ => (((Y / (2 * j + 1) + c) / 4 : ℕ) : ℤ)) := by
    intro c a b hab
    have : Y / (2 * b + 1) ≤ Y / (2 * a + 1) := Nat.div_le_div_left (by omega) (by omega)
    have : (Y / (2 * b + 1) + c) / 4 ≤ (Y / (2 * a + 1) + c) / 4 := Nat.div_le_div_right (by omega)
    show (((Y / (2 * b + 1) + c) / 4 : ℕ) : ℤ) ≤ (((Y / (2 * a + 1) + c) / 4 : ℕ) : ℤ)
    exact_mod_cast this
  have hsplit : quarterTilt Y = ∑ j ∈ range R, (-1 : ℤ) ^ j * (f1 j - f3 j) +
      (-1 : ℤ) ^ R * (∑ i ∈ range T, (-1 : ℤ) ^ i * f1 (R + i) -
        ∑ i ∈ range T, (-1 : ℤ) ^ i * f3 (R + i)) := by
    rw [quarterTilt, hT, sum_range_add, ← sum_sub_distrib, mul_sum]
    congr 1; apply sum_congr rfl; intro i _; rw [pow_add]; ring
  have hhead : |∑ j ∈ range R, (-1 : ℤ) ^ j * (f1 j - f3 j)| ≤ R := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j ∈ range R, |(-1 : ℤ) ^ j * (f1 j - f3 j)| ≤ 1 := by
      intro j _
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      simp only [f1, f3]
      rw [abs_le]; constructor <;> omega
    refine (sum_le_sum this).trans ?_
    simp
  obtain ⟨a0, a1⟩ := alt_falling_int f1 (anti 3) (fun m => by positivity) T R
  obtain ⟨b0, b1⟩ := alt_falling_int f3 (anti 1) (fun m => by positivity) T R
  have h31 : f3 R ≤ f1 R := by simp only [f1, f3]; omega
  have htail : |(-1 : ℤ) ^ R * (∑ i ∈ range T, (-1 : ℤ) ^ i * f1 (R + i) -
        ∑ i ∈ range T, (-1 : ℤ) ^ i * f3 (R + i))| ≤ f1 R := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
    constructor <;> linarith
  have hYs : Y / (2 * R + 1) ≤ s := by
    have hlt : Y < (s + 1) * (s + 1) := Nat.lt_succ_sqrt Y
    have : Y / (2 * R + 1) ≤ Y / (s + 1) := Nat.div_le_div_left (by omega) (by omega)
    have : Y / (s + 1) < s + 1 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hlt
    omega
  have hf1 : f1 R ≤ ((s + 3) / 4 : ℕ) := by
    simp only [f1]; exact_mod_cast Nat.div_le_div_right (by omega)
  have hfin : (R : ℤ) + ((s + 3) / 4 : ℕ) ≤ s + 1 := by
    have : R + (s + 3) / 4 ≤ s + 1 := by omega
    exact_mod_cast this
  rw [hsplit]
  calc _ ≤ |∑ j ∈ range R, (-1 : ℤ) ^ j * (f1 j - f3 j)| + |(-1 : ℤ) ^ R *
        (∑ i ∈ range T, (-1 : ℤ) ^ i * f1 (R + i) - ∑ i ∈ range T, (-1 : ℤ) ^ i * f3 (R + i))| :=
          abs_add_le _ _
    _ ≤ _ := by linarith

/-- THE FIRST RUNG, EXACT: over the seats 4t + 1 (ending in exactly one binary 1), t <= T,
2 ∑ [H(4t + 3) - H(4t + 1)] = (T + 1) + H(4T + 3) - H(2T + 1) + quarterTilt(4T + 3). -/
theorem ladder_one_exact (T : ℕ) :
    2 * ∑ t ∈ range (T + 1), ((handCount (4 * t + 3) : ℤ) - handCount (4 * t + 1)) =
      (T + 1) + handCount (4 * T + 3) - handCount (2 * T + 1) + quarterTilt (4 * T + 3) := by
  have hs := fun N hN => hand_step N hN
  have ts := quarterTilt_succ
  have d2 := fun n => congrArg (Nat.cast : ℕ → ℤ) (oddCuts_two_mul n)
  have qs : ∀ n, quarterSign n = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := fun _ => rfl
  induction T with
  | zero =>
    have h1 := hs 1 rfl
    have t1 := ts 0; have t2 := ts 1; have t3 := ts 2
    have q0 : quarterTilt 0 = 0 := by decide
    have c3 : oddCuts 3 = 2 := by decide
    have c2 : oddCuts 2 = 1 := by decide
    have c1 : oddCuts 1 = 1 := by decide
    norm_num [qs, c1, c2, c3] at t1 t2 t3 h1 ⊢
    linarith
  | succ T ih =>
    rw [sum_range_succ, mul_add, ih]
    have a1 := hs (4 * T + 3) (by omega)
    have a2 := hs (4 * T + 5) (by omega)
    have a3 := hs (2 * T + 1) (by omega)
    have t1 := ts (4 * T + 3); have t2 := ts (4 * T + 4)
    have t3 := ts (4 * T + 5); have t4 := ts (4 * T + 6)
    have s1 : quarterSign (4 * T + 3 + 1) = 0 := by unfold quarterSign; split_ifs <;> omega
    have s2 : quarterSign (4 * T + 4 + 1) = 1 := by unfold quarterSign; split_ifs <;> omega
    have s3 : quarterSign (4 * T + 5 + 1) = 0 := by unfold quarterSign; split_ifs <;> omega
    have s4 : quarterSign (4 * T + 6 + 1) = -1 := by unfold quarterSign; split_ifs <;> omega
    rw [s1] at t1; rw [s2] at t2; rw [s3] at t3; rw [s4] at t4
    have e1 := d2 (2 * T + 3); have e2 := d2 (2 * T + 2)
    rw [show 2 * (2 * T + 3) = 4 * T + 5 + 1 by ring] at e1
    rw [show 2 * (2 * T + 2) = 4 * T + 3 + 1 by ring] at e2
    rw [show 4 * (T + 1) + 3 = 4 * T + 5 + 2 by ring, show 4 * (T + 1) + 1 = 4 * T + 5 by ring,
      show 2 * (T + 1) + 1 = 2 * T + 1 + 2 by ring]
    rw [show 4 * T + 3 + 2 = 4 * T + 5 by ring] at a1
    rw [show 4 * T + 3 + 1 = 4 * T + 4 by ring, show 4 * T + 4 + 1 = 4 * T + 5 by ring,
      show 4 * T + 5 + 1 = 4 * T + 6 by ring, show 4 * T + 6 + 1 = 4 * T + 5 + 2 by ring] at *
    rw [show 2 * T + 1 + 1 = 2 * T + 2 by ring, show 2 * T + 1 + 2 = 2 * T + 3 by ring] at a3
    rw [show 2 * T + 1 + 2 = 2 * T + 3 by ring]
    push_cast at *
    linarith

/-- THE FIRST RUNG, MEASURED: the wave E(N) = H(N) - N (1 - ln 2) / 2 steps from seat 4t + 1 to 4t + 3
by ln 2 / 2 = (ln 2 / 2)(2 - 1) on average, with an explicit edge:
|∑_{t<=T} [E(4t+3) - E(4t+1)] - (T + 1) ln 2 / 2| <= 5/4 √(4T+3) + 3/4 √(2T+1) + 2. -/
theorem ladder_one_mean (T : ℕ) :
    |∑ t ∈ range (T + 1), (((handCount (4 * t + 3) : ℝ) - (4 * t + 3 : ℕ) * (1 - Real.log 2) / 2) -
        ((handCount (4 * t + 1) : ℝ) - (4 * t + 1 : ℕ) * (1 - Real.log 2) / 2)) -
      (T + 1) * Real.log 2 / 2| ≤
      5 / 4 * Real.sqrt (4 * T + 3 : ℕ) + 3 / 4 * Real.sqrt (2 * T + 1 : ℕ) + 2 := by
  have hex := congrArg (Int.cast : ℤ → ℝ) (ladder_one_exact T)
  push_cast at hex
  have hsum : ∑ t ∈ range (T + 1), (((handCount (4 * t + 3) : ℝ) - (4 * t + 3 : ℕ) *
        (1 - Real.log 2) / 2) - ((handCount (4 * t + 1) : ℝ) - (4 * t + 1 : ℕ) * (1 - Real.log 2) / 2)) =
      ∑ t ∈ range (T + 1), ((handCount (4 * t + 3) : ℝ) - handCount (4 * t + 1)) -
        (T + 1) * (1 - Real.log 2) := by
    rw [show ((T : ℝ) + 1) * (1 - Real.log 2) = ∑ t ∈ range (T + 1), (1 - Real.log 2) by
      rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring,
      ← sum_sub_distrib]
    apply sum_congr rfl; intro t _; push_cast; ring
  rw [hsum]
  have hA := abs_le.1 (HandLine.hand_line (4 * T + 3) (by omega))
  have hB := abs_le.1 (HandLine.hand_line (2 * T + 1) (by omega))
  have hQ := abs_le.1 (quarterTilt_bound (4 * T + 3))
  have hQR : ((Nat.sqrt (4 * T + 3) : ℤ) : ℝ) ≤ Real.sqrt (4 * T + 3 : ℕ) := by
    rw [Int.cast_natCast]; exact Real.nat_sqrt_le_real_sqrt
  have hQ1 : ((quarterTilt (4 * T + 3) : ℤ) : ℝ) ≤ Real.sqrt (4 * T + 3 : ℕ) + 1 := by
    have := hQ.2; have : ((quarterTilt (4 * T + 3) : ℤ) : ℝ) ≤ ((Nat.sqrt (4 * T + 3) : ℤ) : ℝ) + 1 := by
      exact_mod_cast this
    linarith
  have hQ2 : -(Real.sqrt (4 * T + 3 : ℕ) + 1) ≤ ((quarterTilt (4 * T + 3) : ℤ) : ℝ) := by
    have := hQ.1; have : -(((Nat.sqrt (4 * T + 3) : ℤ) : ℝ) + 1) ≤ ((quarterTilt (4 * T + 3) : ℤ) : ℝ) := by
      exact_mod_cast this
    linarith
  push_cast at hA hB hQ1 hQ2 ⊢
  rw [abs_le]; constructor <;> nlinarith

/-! Small checks: quarterTilt 3 = -1 (1·1 counted +, 1·3 and 3·1 counted -), quarterTilt 15 = -2. -/
example : quarterTilt 3 = -1 := by decide
example : quarterTilt 15 = -2 := by decide

end HandLadderMean

#print axioms HandLadderMean.hand_step
#print axioms HandLadderMean.oddCuts_pow_mul
#print axioms HandLadderMean.ladder_sum
#print axioms HandLadderMean.quarterTilt_succ
#print axioms HandLadderMean.quarterTilt_bound
#print axioms HandLadderMean.ladder_one_exact
#print axioms HandLadderMean.ladder_one_mean
