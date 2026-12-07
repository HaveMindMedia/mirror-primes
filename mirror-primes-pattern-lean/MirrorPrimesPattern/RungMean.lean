module

public import Mathlib
public import MirrorPrimesPattern.HandLadderMean

@[expose] public section

/-!
# The rung mean on every rung (Turaq Rayn-McLean, 12-02-2026)

The ladder law of `HandLadderMean` measured on every rung v >= 1, not only the first. Over the seats
N_t = 2^(v+1) t + 2^v - 1, t <= T (the seats ending in exactly v binary ones), the wave
E(N) = H(N) - N (1 - ln 2) / 2 steps from N_t to N_t + 2 by (ln 2 / 2)(2 - v) on average:

  |∑_{t<=T} [E(N_t + 2) - E(N_t)] - (T + 1)(ln 2 / 2)(2 - v)| <= 12 √(2^v (T + 1)) + 3 · 2^v.

Route. Write Y = 2T + 1 and X = 2^v Y + 1 (the last landing seat).
1. `HandLadderMean.ladder_sum` turns the summed step into (T + 1) + D - L, D the clean splits of the odd
   seats 2t + 1 and L the clean splits of the landing seats N_t + 2 = 2^(v+1) t + (2^v + 1).
2. Both are sums over one class c mod q = 2^a: the seats n <= Z = qT + c with n % q = c (`seat_reindex`),
   each holding its divisor pairs (k, m).
3. The hyperbola at s = ⌊√Z⌋ reads the pairs through the columns k <= s (`hyperbola`); only the odd
   columns are filled (`sum_Icc_odd`).
4. In an odd column the parts m landing on the class form one class mod q (`col_residue`), so a column
   of W parts holds W / q of them within 1 (`class_close`, `col_close`). Hence the class sum is
   (2Z / q) oddH(K) - Z / (2q) within 5/2 √Z + 2, K = ⌈s/2⌉ (`seat_sum_near`).
5. D - L leaves the odd harmonic block between the two root columns times Y (`oddH_block`), which is
   (Y / 4) v ln 2 within -√Y and 3√Y + 1 / (4 · 2^v) (`root_gap`). With Y / 4 = (T + 1) / 2 - 1/4 this is
   the rung mean (`rung_mean`).
-/

open Finset

namespace RungMean

/-- At an odd seat every divisor is odd, so the divisor count is the count of clean splits. -/
theorem divisors_card_odd (n : ℕ) (hn : n % 2 = 1) : n.divisors.card = oddCuts n := by
  unfold oddCuts
  congr 1
  ext k
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hd, -⟩
    have hk : 0 < k := Nat.pos_of_dvd_of_pos hd (by omega)
    exact ⟨⟨hk, Nat.le_of_dvd (by omega) hd⟩,
      Nat.odd_iff.1 (Odd.of_dvd_nat (Nat.odd_iff.2 hn) hd), hd⟩
  · rintro ⟨-, -, hd⟩
    exact ⟨hd, by omega⟩

/-- The seats q t + c, t <= T, are the n in [1, q T + c] with n % q = c. -/
theorem seat_reindex (f : ℕ → ℕ) (q c T : ℕ) (hc1 : 1 ≤ c) (hcq : c < q) :
    ∑ t ∈ range (T + 1), f (q * t + c) =
      ∑ n ∈ (Icc 1 (q * T + c)).filter (fun n => n % q = c), f n := by
  have hq : 0 < q := by omega
  have hset : (Icc 1 (q * T + c)).filter (fun n => n % q = c) =
      (range (T + 1)).image (fun t => q * t + c) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      have hd := Nat.div_add_mod n q
      rw [h3] at hd
      refine ⟨n / q, ?_, hd⟩
      have : q * (n / q) ≤ q * T := by omega
      have := Nat.le_of_mul_le_mul_left this hq
      omega
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have := Nat.mul_le_mul_left q (show t ≤ T by omega); omega
      · rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hcq
  rw [hset, sum_image]
  intro x _ y _ h
  simp only at h
  exact Nat.eq_of_mul_eq_mul_left hq (by omega)

/-- THE HYPERBOLA AT THE ROOT. For any condition Q on the seat, the divisor pairs (k, m) of the seats
n <= Z with Q n, plus the pairs inside the square k, m <= s (s = ⌊√Z⌋), are twice the pairs in the
columns k <= s. Every pair has k <= s or m <= s, and the two strips are mirror images. -/
theorem hyperbola (Q : ℕ → Prop) [DecidablePred Q] (Z : ℕ) :
    ∑ n ∈ (Icc 1 Z).filter Q, n.divisors.card +
        ∑ k ∈ Icc 1 (Nat.sqrt Z), ((Icc 1 (Nat.sqrt Z)).filter (fun m => Q (k * m))).card =
      2 * ∑ k ∈ Icc 1 (Nat.sqrt Z), ((Icc 1 (Z / k)).filter (fun m => Q (k * m))).card := by
  classical
  set s := Nat.sqrt Z with hs
  have hsZ : s ≤ Z := Nat.sqrt_le_self Z
  have hss : s * s ≤ Z := Nat.sqrt_le Z
  have hlt : Z < (s + 1) * (s + 1) := Nat.lt_succ_sqrt Z
  -- the total
  have hA : ∑ n ∈ (Icc 1 Z).filter Q, n.divisors.card =
      ∑ k ∈ Icc 1 Z, ∑ m ∈ Icc 1 Z, if k * m ≤ Z ∧ Q (k * m) then 1 else 0 := by
    rw [← sum_product' (f := fun k m => if k * m ≤ Z ∧ Q (k * m) then 1 else 0), ← card_filter,
      card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 * p.2) (t := (Icc 1 Z).filter Q)]
    · apply sum_congr rfl
      intro n hn
      simp only [mem_filter, mem_Icc] at hn
      have h := congrArg card (Nat.map_div_right_divisors (n := n))
      rw [card_map] at h
      rw [h]
      congr 1
      ext ⟨k, m⟩
      simp only [Nat.mem_divisorsAntidiagonal, mem_filter, mem_product, mem_Icc]
      constructor
      · rintro ⟨hkm, hn0⟩
        have hk : k ≠ 0 := by rintro rfl; simp at hkm; omega
        have hm : m ≠ 0 := by rintro rfl; simp at hkm; omega
        have h1 : k ≤ k * m := Nat.le_mul_of_pos_right k (by omega)
        have h2 : m ≤ k * m := Nat.le_mul_of_pos_left m (by omega)
        refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, ?_⟩, hkm⟩
        rw [hkm]; exact hn.2
      · rintro ⟨-, hkm⟩
        exact ⟨hkm, by omega⟩
    · intro p hp
      simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hp ⊢
      refine ⟨⟨?_, hp.2.1⟩, hp.2.2⟩
      have := Nat.mul_le_mul hp.1.1.1 hp.1.2.1
      simpa using this
  -- each pair lies in a strip
  have hcover : ∀ k m, k * m ≤ Z → k ≤ s ∨ m ≤ s := by
    intro k m h
    by_contra hc
    push Not at hc
    have := Nat.mul_le_mul (show s + 1 ≤ k by omega) (show s + 1 ≤ m by omega)
    omega
  have hpt : ∀ k m, (if k * m ≤ Z ∧ Q (k * m) then 1 else 0) +
      (if (k ≤ s ∧ m ≤ s) ∧ Q (k * m) then 1 else 0) =
      (if k ≤ s ∧ k * m ≤ Z ∧ Q (k * m) then 1 else 0) +
      (if m ≤ s ∧ k * m ≤ Z ∧ Q (k * m) then 1 else 0) := by
    intro k m
    have hc := hcover k m
    have hsq : k ≤ s → m ≤ s → k * m ≤ Z := fun h1 h2 =>
      le_trans (Nat.mul_le_mul h1 h2) hss
    have hc' : ¬ k * m ≤ Z ∨ k ≤ s ∨ m ≤ s := by
      by_cases h : k * m ≤ Z
      · exact Or.inr (hc h)
      · exact Or.inl h
    have hsq' : ¬ k ≤ s ∨ ¬ m ≤ s ∨ k * m ≤ Z := by
      by_cases h1 : k ≤ s
      · by_cases h2 : m ≤ s
        · exact Or.inr (Or.inr (hsq h1 h2))
        · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
    generalize k * m = p at hc' hsq' ⊢
    by_cases h4 : Q p
    · simp only [h4, and_true]
      split_ifs <;> omega
    · simp [h4]
  -- one strip, read as columns
  have hstrip : ∀ k ∈ Icc 1 s, ∑ m ∈ Icc 1 Z, (if k ≤ s ∧ k * m ≤ Z ∧ Q (k * m) then 1 else 0) =
      ((Icc 1 (Z / k)).filter (fun m => Q (k * m))).card := by
    intro k hk
    simp only [mem_Icc] at hk
    rw [← card_filter]
    congr 1
    ext m
    have hdiv : m ≤ Z / k ↔ k * m ≤ Z := by
      rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    have : Z / k ≤ Z := Nat.div_le_self Z k
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, _, h3, h4⟩; exact ⟨⟨h1, hdiv.2 h3⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, h4⟩; exact ⟨⟨h1, by omega⟩, hk.2, hdiv.1 h2, h4⟩
  have hC : ∑ k ∈ Icc 1 Z, ∑ m ∈ Icc 1 Z, (if k ≤ s ∧ k * m ≤ Z ∧ Q (k * m) then 1 else 0) =
      ∑ k ∈ Icc 1 s, ((Icc 1 (Z / k)).filter (fun m => Q (k * m))).card := by
    rw [← sum_congr rfl hstrip]
    symm
    apply sum_subset
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk hk'
      simp only [mem_Icc] at hk hk'
      apply sum_eq_zero
      intro m _
      exact ite_eq_right_iff.2 (fun h => absurd h.1 (by omega))
  have hD : ∑ k ∈ Icc 1 Z, ∑ m ∈ Icc 1 Z, (if m ≤ s ∧ k * m ≤ Z ∧ Q (k * m) then 1 else 0) =
      ∑ k ∈ Icc 1 Z, ∑ m ∈ Icc 1 Z, (if k ≤ s ∧ k * m ≤ Z ∧ Q (k * m) then 1 else 0) := by
    rw [sum_comm]
    apply sum_congr rfl; intro k _; apply sum_congr rfl; intro m _
    rw [mul_comm]
  have hE : ∑ k ∈ Icc 1 Z, ∑ m ∈ Icc 1 Z, (if (k ≤ s ∧ m ≤ s) ∧ Q (k * m) then 1 else 0) =
      ∑ k ∈ Icc 1 s, ((Icc 1 s).filter (fun m => Q (k * m))).card := by
    symm
    apply sum_subset_zero_on_sdiff
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk
      simp only [mem_sdiff, mem_Icc] at hk
      apply sum_eq_zero
      intro m _
      exact ite_eq_right_iff.2 (fun h => absurd h.1.1 (by omega))
    · intro k hk
      simp only [mem_Icc] at hk
      rw [← card_filter]
      congr 1
      ext m
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h4⟩; exact ⟨⟨h1, by omega⟩, ⟨hk.2, h2⟩, h4⟩
      · rintro ⟨⟨h1, _⟩, ⟨_, h2⟩, h4⟩; exact ⟨⟨h1, h2⟩, h4⟩
  rw [hA, ← hE, ← hC, two_mul]
  nth_rewrite 2 [← hD]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro k _
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro m _
  exact hpt k m

/-- Columns at the even k are empty: the sum over k <= s reads only the odd columns 2j + 1, j < ⌈s/2⌉. -/
theorem sum_Icc_odd (f : ℕ → ℕ) (hf : ∀ k, k % 2 = 0 → f k = 0) (s : ℕ) :
    ∑ k ∈ Icc 1 s, f k = ∑ j ∈ range ((s + 1) / 2), f (2 * j + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    rcases Nat.mod_two_eq_zero_or_one s with h | h
    · rw [show (s + 1 + 1) / 2 = (s + 1) / 2 + 1 by omega, sum_range_succ,
        show 2 * ((s + 1) / 2) + 1 = s + 1 by omega]
    · rw [hf (s + 1) (by omega), show (s + 1 + 1) / 2 = (s + 1) / 2 by omega, add_zero]

/-- In an odd column k the parts m landing on the class c mod q (k prime to q) are one class r mod q. -/
theorem col_residue (k q c : ℕ) (hq : 1 < q) (hk : Nat.Coprime k q) (hcq : c < q) :
    ∃ r, ∀ m, k * m % q = c ↔ m ≡ r [MOD q] := by
  obtain ⟨k', -, hk'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hk hq
  refine ⟨k' * c, fun m => ?_⟩
  have h1 : k * k' ≡ 1 [MOD q] := by unfold Nat.ModEq; rw [hk', Nat.mod_eq_of_lt hq]
  have hc' : c % q = c := Nat.mod_eq_of_lt hcq
  constructor
  · intro h
    have h2 : k * m ≡ c [MOD q] := by unfold Nat.ModEq; rw [h, hc']
    calc m = 1 * m := by ring
      _ ≡ (k * k') * m [MOD q] := h1.symm.mul_right m
      _ = k' * (k * m) := by ring
      _ ≡ k' * c [MOD q] := h2.mul_left k'
  · intro h
    have h3 : k * m ≡ c [MOD q] := calc
      k * m ≡ k * (k' * c) [MOD q] := h.mul_left k
      _ = (k * k') * c := by ring
      _ ≡ 1 * c [MOD q] := h1.mul_right c
      _ = c := by ring
    unfold Nat.ModEq at h3
    rw [h3, hc']

/-- One residue class mod q among the parts 1 .. W holds W / q of them, within 1. -/
theorem class_close (q r W : ℕ) (hq : 0 < q) :
    |(((Icc 1 W).filter (fun m => m ≡ r [MOD q])).card : ℝ) - W / q| ≤ 1 := by
  have hI : Icc 1 W = Ioc 0 W := by ext; simp only [mem_Icc, mem_Ioc]; omega
  have h := Nat.Ioc_filter_modEq_card 0 W hq r
  rw [hI]
  set A := ⌊((W : ℚ) - r) / q⌋
  set B := ⌊(((0 : ℕ) : ℚ) - r) / q⌋
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have a1 : (A : ℚ) ≤ ((W : ℚ) - r) / q := Int.floor_le _
  have a2 : ((W : ℚ) - r) / q < A + 1 := Int.lt_floor_add_one _
  have b1 : (B : ℚ) ≤ (((0 : ℕ) : ℚ) - r) / q := Int.floor_le _
  have b2 : (((0 : ℕ) : ℚ) - r) / q < B + 1 := Int.lt_floor_add_one _
  have e : ((W : ℚ) - r) / q - (((0 : ℕ) : ℚ) - r) / q = W / q := by push_cast; ring
  have hW : (0 : ℚ) ≤ W / q := by positivity
  have hd1 : ((A - B : ℤ) : ℚ) > W / q - 1 := by push_cast; linarith
  have hd2 : ((A - B : ℤ) : ℚ) < W / q + 1 := by push_cast; linarith
  have hd0 : 0 ≤ A - B := by
    have : ((A - B : ℤ) : ℚ) > -1 := by linarith
    have : (-1 : ℤ) < A - B := by exact_mod_cast this
    omega
  rw [max_eq_left hd0] at h
  have hR : (((Ioc 0 W).filter (fun m => m ≡ r [MOD q])).card : ℝ) = ((A - B : ℤ) : ℝ) := by
    exact_mod_cast h
  rw [hR]
  have r1 := (Rat.cast_lt (K := ℝ)).2 hd1
  have r2 := (Rat.cast_lt (K := ℝ)).2 hd2
  push_cast at r1 r2 ⊢
  rw [abs_le]; constructor <;> linarith

/-- The landing count of one column: the parts m <= W with k m on the class c mod q. -/
def col (q c k W : ℕ) : ℕ := ((Icc 1 W).filter (fun m => k * m % q = c)).card

/-- THE SEATS OF ONE CLASS, EXACT. For q = 2^a (a >= 1) and odd c < q, the clean splits of the seats
q t + c, t <= T, read through the hyperbola at s = ⌊√Z⌋, Z = q T + c, with the odd columns 2j + 1 only. -/
theorem seat_sum_exact (a c T : ℕ) (ha : 1 ≤ a) (hc : c % 2 = 1) (hcq : c < 2 ^ a) :
    ∑ t ∈ range (T + 1), oddCuts (2 ^ a * t + c) +
        ∑ j ∈ range ((Nat.sqrt (2 ^ a * T + c) + 1) / 2),
          col (2 ^ a) c (2 * j + 1) (Nat.sqrt (2 ^ a * T + c)) =
      2 * ∑ j ∈ range ((Nat.sqrt (2 ^ a * T + c) + 1) / 2),
          col (2 ^ a) c (2 * j + 1) ((2 ^ a * T + c) / (2 * j + 1)) := by
  have h2q : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  rw [seat_reindex oddCuts (2 ^ a) c T (by omega) hcq]
  have hodd : ∀ n, n % 2 ^ a = c → n % 2 = 1 := fun n h => by
    rw [← Nat.mod_mod_of_dvd n h2q, h, hc]
  rw [← sum_congr rfl (fun n hn => divisors_card_odd n (hodd n (mem_filter.1 hn).2))]
  have hev : ∀ W k, k % 2 = 0 → col (2 ^ a) c k W = 0 := by
    intro W k hk
    rw [col, card_eq_zero, filter_eq_empty_iff]
    intro m _ h
    have : k * m % 2 ^ a % 2 = 0 := by rw [Nat.mod_mod_of_dvd _ h2q, Nat.mul_mod, hk]; simp
    omega
  rw [← sum_Icc_odd (fun k => col (2 ^ a) c k (Nat.sqrt (2 ^ a * T + c))) (hev _),
    ← sum_Icc_odd (fun k => col (2 ^ a) c k ((2 ^ a * T + c) / k)) (fun k hk => hev _ k hk)]
  exact hyperbola (fun n => n % 2 ^ a = c) (2 ^ a * T + c)

/-- An odd column holds W / q of its parts on the class, within 1. -/
theorem col_close (a c k W : ℕ) (ha : 1 ≤ a) (hk : k % 2 = 1) (hcq : c < 2 ^ a) :
    |(col (2 ^ a) c k W : ℝ) - W / 2 ^ a| ≤ 1 := by
  have hq : 1 < 2 ^ a := Nat.one_lt_two_pow (by omega)
  have hcop : Nat.Coprime k (2 ^ a) :=
    Nat.Coprime.pow_right a (Nat.coprime_two_right.2 (Nat.odd_iff.2 hk))
  obtain ⟨r, hr⟩ := col_residue k (2 ^ a) c hq hcop hcq
  have : col (2 ^ a) c k W = ((Icc 1 W).filter (fun m => m ≡ r [MOD 2 ^ a])).card := by
    rw [col]; congr 1; exact filter_congr (fun m _ => hr m)
  rw [this]
  have := class_close (2 ^ a) r W (by omega)
  push_cast at this
  exact this

/-- The odd unit fractions 1 + 1/3 + ... + 1/(2K - 1). -/
noncomputable def oddH (K : ℕ) : ℝ := ∑ j ∈ range K, 1 / (2 * (j : ℝ) + 1)

/-- The odd unit fractions are nonnegative. -/
theorem oddH_nonneg (K : ℕ) : 0 ≤ oddH K := by
  unfold oddH; apply sum_nonneg; intro j _; positivity

/-- Each odd unit fraction is at most 1, so K of them sum to at most K. -/
theorem oddH_le (K : ℕ) : oddH K ≤ K := by
  unfold oddH
  have : ∀ j ∈ range K, 1 / (2 * (j : ℝ) + 1) ≤ 1 := by
    intro j _
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := by positivity
    linarith
  refine (sum_le_sum this).trans ?_
  simp

/-- THE SEATS OF ONE CLASS, MEASURED. With Z = q T + c, s = ⌊√Z⌋ and K = ⌈s/2⌉ odd columns,
the clean splits of the seats q t + c sum to (2 Z / q) oddH(K) - Z / (2 q), within 5/2 √Z + 2. -/
theorem seat_sum_near (a c T : ℕ) (ha : 1 ≤ a) (hc : c % 2 = 1) (hcq : c < 2 ^ a) :
    |(∑ t ∈ range (T + 1), (oddCuts (2 ^ a * t + c) : ℝ)) -
        2 * ((2 ^ a * T + c : ℕ) : ℝ) / 2 ^ a * oddH ((Nat.sqrt (2 ^ a * T + c) + 1) / 2) +
        ((2 ^ a * T + c : ℕ) : ℝ) / (2 * 2 ^ a)| ≤
      5 / 2 * Real.sqrt ((2 ^ a * T + c : ℕ) : ℝ) + 2 := by
  have hex := congrArg (Nat.cast : ℕ → ℝ) (seat_sum_exact a c T ha hc hcq)
  push_cast at hex
  set Z := 2 ^ a * T + c with hZ
  set s := Nat.sqrt Z with hs
  set K := (s + 1) / 2 with hK
  set q : ℝ := 2 ^ a with hqdef
  have hq2 : (2 : ℝ) ≤ q := by
    rw [hqdef]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hq0 : (0 : ℝ) < q := by linarith
  -- each column against its smooth share
  have ha_j : ∀ j ∈ range K, |(col (2 ^ a) c (2 * j + 1) (Z / (2 * j + 1)) : ℝ) -
      (Z : ℝ) / q * (1 / (2 * (j : ℝ) + 1))| ≤ 3 / 2 := by
    intro j _
    have h1 := col_close a c (2 * j + 1) (Z / (2 * j + 1)) ha (by omega) hcq
    rw [← hqdef] at h1
    have hk0 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    have hd := Nat.div_add_mod Z (2 * j + 1)
    have hm := Nat.mod_lt Z (show 0 < 2 * j + 1 by omega)
    have hdR : ((2 * j + 1 : ℕ) : ℝ) * ((Z / (2 * j + 1) : ℕ) : ℝ) + ((Z % (2 * j + 1) : ℕ) : ℝ) = Z := by
      exact_mod_cast hd
    have hmR : ((Z % (2 * j + 1) : ℕ) : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast hm
    push_cast at hdR hmR
    set W : ℝ := ((Z / (2 * j + 1) : ℕ) : ℝ)
    set ρ : ℝ := ((Z % (2 * j + 1) : ℕ) : ℝ)
    have hρ : 0 ≤ ρ := by positivity
    have e : (Z : ℝ) / q * (1 / (2 * (j : ℝ) + 1)) = W / q + ρ / ((2 * j + 1) * q) := by
      rw [← hdR]; field_simp
    have f1 : ρ / ((2 * j + 1) * q) ≤ 1 / q := by
      rw [div_le_div_iff₀ (by positivity) hq0]; nlinarith
    have f2 : 1 / q ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith
    have f0 : 0 ≤ ρ / ((2 * j + 1) * q) := by positivity
    rw [e]
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  have hb_j : ∀ j ∈ range K, |(col (2 ^ a) c (2 * j + 1) s : ℝ) - (s : ℝ) / q| ≤ 1 := by
    intro j _
    have h1 := col_close a c (2 * j + 1) s ha (by omega) hcq
    rw [← hqdef] at h1
    exact h1
  have hA : |∑ j ∈ range K, (col (2 ^ a) c (2 * j + 1) (Z / (2 * j + 1)) : ℝ) -
      (Z : ℝ) / q * oddH K| ≤ 3 / 2 * K := by
    rw [oddH, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ha_j).trans ?_)
    simp; linarith
  have hB : |∑ j ∈ range K, (col (2 ^ a) c (2 * j + 1) s : ℝ) - K * (s / q)| ≤ K := by
    have : (K : ℝ) * (s / q) = ∑ j ∈ range K, (s : ℝ) / q := by simp
    rw [this, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb_j).trans ?_)
    simp
  -- the square against Z / (2 q)
  have hss : s * s ≤ Z := Nat.sqrt_le Z
  have hlt : Z < (s + 1) * (s + 1) := Nat.lt_succ_sqrt Z
  have hK1 : s ≤ 2 * K := by omega
  have hK2 : 2 * K ≤ s + 1 := by omega
  have r1 : (s : ℝ) * s ≤ Z := by exact_mod_cast hss
  have r2 : (Z : ℝ) + 1 ≤ (s + 1) * (s + 1) := by exact_mod_cast hlt
  have r3 : (s : ℝ) ≤ 2 * K := by exact_mod_cast hK1
  have r4 : 2 * (K : ℝ) ≤ s + 1 := by exact_mod_cast hK2
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have p1 : (s : ℝ) * s ≤ 2 * K * s := by nlinarith
  have p2 : 2 * K * (s : ℝ) ≤ (s + 1) * s := by nlinarith
  have hsq : |(K : ℝ) * (s / q) - Z / (2 * q)| ≤ s / 2 := by
    have e : (K : ℝ) * (s / q) - Z / (2 * q) = (2 * K * s - Z) / (2 * q) := by
      field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * q),
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have : |2 * (K : ℝ) * s - Z| ≤ 2 * s := by rw [abs_le]; constructor <;> nlinarith
    nlinarith [abs_nonneg (2 * (K : ℝ) * s - Z)]
  have hsR : (s : ℝ) ≤ Real.sqrt Z := Real.nat_sqrt_le_real_sqrt
  have e : (∑ t ∈ range (T + 1), (oddCuts (2 ^ a * t + c) : ℝ)) - 2 * (Z : ℝ) / q * oddH K +
      Z / (2 * q) =
      2 * (∑ j ∈ range K, (col (2 ^ a) c (2 * j + 1) (Z / (2 * j + 1)) : ℝ) - Z / q * oddH K) -
        (∑ j ∈ range K, (col (2 ^ a) c (2 * j + 1) s : ℝ) - K * (s / q)) -
        ((K : ℝ) * (s / q) - Z / (2 * q)) := by
    linear_combination hex
  rw [e]
  have := abs_le.1 hA; have := abs_le.1 hB; have := abs_le.1 hsq
  rw [abs_le]; constructor <;> linarith

/-- THE ODD HARMONIC BLOCK. For 1 <= J <= K the odd unit fractions 1/(2j + 1), J <= j < K, sit between
half the log steps of the odd seats above and below:
(ln(2K + 1) - ln(2J + 1)) / 2 <= oddH K - oddH J <= (ln(2K - 1) - ln(2J - 1)) / 2. -/
theorem oddH_block (J : ℕ) (hJ : 1 ≤ J) (K : ℕ) (hJK : J ≤ K) :
    (Real.log (2 * K + 1) - Real.log (2 * J + 1)) / 2 ≤ oddH K - oddH J ∧
      oddH K - oddH J ≤ (Real.log (2 * K - 1) - Real.log (2 * J - 1)) / 2 := by
  induction K, hJK using Nat.le_induction with
  | base => simp
  | succ K hJK ih =>
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (le_trans hJ hJK)
    rw [oddH, sum_range_succ, ← oddH]
    push_cast
    have a0 : (0 : ℝ) < 2 * K + 1 := by linarith
    have l1 : Real.log (2 * K + 3) - Real.log (2 * K + 1) ≤ 2 / (2 * K + 1) := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 * K + 3) / (2 * K + 1) by positivity)
      have e : (2 * (K : ℝ) + 3) / (2 * K + 1) - 1 = 2 / (2 * K + 1) := by field_simp; ring
      linarith
    have l2 : Real.log (2 * K - 1) - Real.log (2 * K + 1) ≤ -(2 / (2 * K + 1)) := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 * K - 1) / (2 * K + 1) by
        apply div_pos <;> linarith)
      have e : (2 * (K : ℝ) - 1) / (2 * K + 1) - 1 = -(2 / (2 * K + 1)) := by field_simp; ring
      linarith
    have e1 : 2 * ((K : ℝ) + 1) + 1 = 2 * K + 3 := by ring
    have e2 : 2 * ((K : ℝ) + 1) - 1 = 2 * K + 1 := by ring
    have e3 : 1 / (2 * (K : ℝ) + 1) = (2 / (2 * K + 1)) / 2 := by field_simp
    rw [e1, e2, e3]
    obtain ⟨i1, i2⟩ := ih
    constructor <;> linarith

/-- THE ROOT GAP. Between the root columns of the odd seats 2t + 1 and of the landing seats, the odd
harmonic block times Y = 2T + 1 is (Y / 4) v ln 2, within -√Y and 3√Y + 1 / (4 · 2^v). -/
theorem root_gap (v T : ℕ) (hv : 1 ≤ v) :
    -Real.sqrt ((2 * T + 1 : ℕ) : ℝ) ≤
        ((2 * T + 1 : ℕ) : ℝ) * (oddH ((Nat.sqrt (2 ^ (v + 1) * T + (2 ^ v + 1)) + 1) / 2) -
          oddH ((Nat.sqrt (2 * T + 1) + 1) / 2)) - ((2 * T + 1 : ℕ) : ℝ) * v * Real.log 2 / 4 ∧
      ((2 * T + 1 : ℕ) : ℝ) * (oddH ((Nat.sqrt (2 ^ (v + 1) * T + (2 ^ v + 1)) + 1) / 2) -
          oddH ((Nat.sqrt (2 * T + 1) + 1) / 2)) - ((2 * T + 1 : ℕ) : ℝ) * v * Real.log 2 / 4 ≤
        3 * Real.sqrt ((2 * T + 1 : ℕ) : ℝ) + 1 / (4 * 2 ^ v) := by
  have hP1 : 1 ≤ 2 ^ v := Nat.one_le_two_pow
  set Y := 2 * T + 1 with hYdef
  set X := 2 ^ (v + 1) * T + (2 ^ v + 1) with hXdef
  set sY := Nat.sqrt Y
  set sX := Nat.sqrt X
  set J := (sY + 1) / 2 with hJdef
  set K := (sX + 1) / 2 with hKdef
  set P : ℝ := 2 ^ v with hPdef
  have hP2 : (2 : ℝ) ≤ P := by
    rw [hPdef]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ v := pow_le_pow_right₀ (by norm_num) hv
  have hYR : (Y : ℝ) = 2 * T + 1 := by rw [hYdef]; push_cast; ring
  have hXR : (X : ℝ) = P * Y + 1 := by rw [hXdef, hYR, hPdef]; push_cast; ring
  have hY1 : (1 : ℝ) ≤ Y := by rw [hYR]; linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have hXY : (Y : ℝ) ≤ X := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ P by linarith) (show (0 : ℝ) ≤ Y by positivity)
    rw [hXR]; linarith
  -- the seats under the roots
  have hYn : 1 ≤ Y := by omega
  have hXYn : Y ≤ X := by
    have : 2 * T ≤ 2 ^ (v + 1) * T :=
      Nat.mul_le_mul_right T (by rw [pow_succ]; omega)
    omega
  have hsY1 : 1 ≤ sY := Nat.sqrt_pos.2 (by omega)
  have hsYX : sY ≤ sX := Nat.sqrt_le_sqrt hXYn
  have hJ1 : 1 ≤ J := by omega
  have hJK : J ≤ K := by omega
  have hH := oddH_block J hJ1 K hJK
  set RY := Real.sqrt Y
  set RX := Real.sqrt X
  have hRY0 : 0 < RY := Real.sqrt_pos.2 (by linarith)
  have hRYY : RY * RY = Y := Real.mul_self_sqrt (by positivity)
  have hRYX : RY ≤ RX := Real.sqrt_le_sqrt hXY
  have sy1 : (sY : ℝ) ≤ RY := Real.nat_sqrt_le_real_sqrt
  have sy2 : RY < sY + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have sx1 : (sX : ℝ) ≤ RX := Real.nat_sqrt_le_real_sqrt
  have sx2 : RX < sX + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have j1 : (sY : ℝ) ≤ 2 * J := by exact_mod_cast (show sY ≤ 2 * J by omega)
  have j2 : 2 * (J : ℝ) ≤ sY + 1 := by exact_mod_cast (show 2 * J ≤ sY + 1 by omega)
  have k1 : (sX : ℝ) ≤ 2 * K := by exact_mod_cast (show sX ≤ 2 * K by omega)
  have k2 : 2 * (K : ℝ) ≤ sX + 1 := by exact_mod_cast (show 2 * K ≤ sX + 1 by omega)
  have hJ1R : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast (le_trans hJ1 hJK)
  have lX : Real.log RX = Real.log X / 2 := Real.log_sqrt (by positivity)
  have lY : Real.log RY = Real.log Y / 2 := Real.log_sqrt (by positivity)
  have g1 : Real.log RX ≤ Real.log (2 * K + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have g2 : Real.log (2 * K - 1) ≤ Real.log RX :=
    Real.log_le_log (by linarith) (by linarith)
  have g3 : Real.log (2 * J + 1) - Real.log RY ≤ 2 / RY := by
    rw [← Real.log_div (by linarith) hRY0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < (2 * (J : ℝ) + 1) / RY by positivity)
    have e : (2 * (J : ℝ) + 1) / RY - 1 = (2 * J + 1 - RY) / RY := by field_simp
    have : (2 * (J : ℝ) + 1 - RY) / RY ≤ 2 / RY :=
      div_le_div_of_nonneg_right (by linarith) hRY0.le
    linarith
  have hJm : (0 : ℝ) < 2 * J - 1 := by linarith
  have g4 : Real.log RY - Real.log (2 * J - 1) ≤ 2 / (2 * J - 1) := by
    rw [← Real.log_div hRY0.ne' hJm.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < RY / (2 * J - 1) by positivity)
    have e : RY / (2 * J - 1) - 1 = (RY - (2 * J - 1)) / (2 * J - 1) := by field_simp
    have : (RY - (2 * J - 1)) / (2 * J - 1) ≤ 2 / (2 * J - 1) :=
      div_le_div_of_nonneg_right (by linarith) hJm.le
    linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hPY : (0 : ℝ) < P * Y := by positivity
  have g5 : (v : ℝ) * Real.log 2 + Real.log Y ≤ Real.log X := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) hY0.ne', ← hPdef]
    exact Real.log_le_log hPY (by rw [hXR]; linarith)
  have g6 : Real.log X ≤ (v : ℝ) * Real.log 2 + Real.log Y + 1 / (P * Y) := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) hY0.ne', ← hPdef]
    have := Real.log_le_sub_one_of_pos (show 0 < (X : ℝ) / (P * Y) by
      rw [hXR]; positivity)
    rw [Real.log_div (by rw [hXR]; positivity) hPY.ne'] at this
    have e : (X : ℝ) / (P * Y) - 1 = 1 / (P * Y) := by rw [hXR]; field_simp; ring
    linarith
  -- the odd harmonic block between the two roots
  set Δ := oddH K - oddH J with hΔ
  have lo : (Real.log X - Real.log Y) / 4 - 1 / RY ≤ Δ := by
    have := hH.1; have e : 2 / RY = 2 * (1 / RY) := by ring
    linarith
  have hi : Δ ≤ (Real.log X - Real.log Y) / 4 + 1 / (2 * J - 1) := by
    have := hH.2; have e : 2 / (2 * (J : ℝ) - 1) = 2 * (1 / (2 * J - 1)) := by ring
    linarith
  have m1 : (Y : ℝ) * (1 / RY) = RY := by rw [← hRYY]; field_simp
  have m2 : (Y : ℝ) * (1 / (2 * J - 1)) ≤ 3 * RY := by
    have h3 : RY / (2 * J - 1) ≤ 3 := by rw [div_le_iff₀ hJm]; linarith
    have e : (Y : ℝ) * (1 / (2 * J - 1)) = RY * (RY / (2 * J - 1)) := by rw [← hRYY]; ring
    rw [e]
    calc RY * (RY / (2 * J - 1)) ≤ RY * 3 := mul_le_mul_of_nonneg_left h3 hRY0.le
      _ = 3 * RY := by ring
  have m3 : (Y : ℝ) * (1 / (P * Y)) = 1 / P := by field_simp
  have W1lo : -RY ≤ Y * Δ - Y * (Real.log X - Real.log Y) / 4 := by
    have := mul_le_mul_of_nonneg_left lo hY0.le
    rw [mul_sub, m1] at this; linarith
  have W1hi : Y * Δ - Y * (Real.log X - Real.log Y) / 4 ≤ 3 * RY := by
    have := mul_le_mul_of_nonneg_left hi hY0.le
    rw [mul_add] at this; linarith
  have Mlo : 0 ≤ Y * (Real.log X - Real.log Y) / 4 - Y * v * Real.log 2 / 4 := by
    have := mul_le_mul_of_nonneg_left (show (v : ℝ) * Real.log 2 ≤ Real.log X - Real.log Y by
      linarith) hY0.le
    linarith
  have Mhi : Y * (Real.log X - Real.log Y) / 4 - Y * v * Real.log 2 / 4 ≤ 1 / (4 * P) := by
    have := mul_le_mul_of_nonneg_left (show Real.log X - Real.log Y ≤ (v : ℝ) * Real.log 2 +
      1 / (P * Y) by linarith) hY0.le
    rw [mul_add, m3] at this
    have e : 1 / (4 * P) = 1 / P / 4 := by field_simp
    rw [e]; linarith
  constructor <;> linarith only [W1lo, W1hi, Mlo, Mhi]

/-- THE RUNG MEAN ON EVERY RUNG v >= 1. Over the seats N_t = 2^(v+1) t + 2^v - 1 (those ending in exactly
v binary ones), t <= T, the wave E(N) = H(N) - N (1 - ln 2) / 2 steps from N_t to N_t + 2 by
(ln 2 / 2)(2 - v) on average, with an explicit edge:
|∑_{t<=T} [E(N_t + 2) - E(N_t)] - (T + 1)(ln 2 / 2)(2 - v)| <= 12 √(2^v (T + 1)) + 3 · 2^v. -/
theorem rung_mean (v T : ℕ) (hv : 1 ≤ v) :
    |∑ t ∈ range (T + 1), (((handCount (2 ^ (v + 1) * t + 2 ^ v - 1 + 2) : ℝ) -
          (2 ^ (v + 1) * t + 2 ^ v - 1 + 2 : ℕ) * (1 - Real.log 2) / 2) -
        ((handCount (2 ^ (v + 1) * t + 2 ^ v - 1) : ℝ) -
          (2 ^ (v + 1) * t + 2 ^ v - 1 : ℕ) * (1 - Real.log 2) / 2)) -
      (T + 1) * (Real.log 2 / 2) * (2 - v)| ≤
      12 * Real.sqrt (2 ^ v * (T + 1)) + 3 * 2 ^ v := by
  -- the wave step is the hand step less the line
  have hsum : ∑ t ∈ range (T + 1), (((handCount (2 ^ (v + 1) * t + 2 ^ v - 1 + 2) : ℝ) -
          (2 ^ (v + 1) * t + 2 ^ v - 1 + 2 : ℕ) * (1 - Real.log 2) / 2) -
        ((handCount (2 ^ (v + 1) * t + 2 ^ v - 1) : ℝ) -
          (2 ^ (v + 1) * t + 2 ^ v - 1 : ℕ) * (1 - Real.log 2) / 2)) =
      ∑ t ∈ range (T + 1), ((handCount (2 ^ (v + 1) * t + 2 ^ v - 1 + 2) : ℝ) -
          handCount (2 ^ (v + 1) * t + 2 ^ v - 1)) - (T + 1) * (1 - Real.log 2) := by
    rw [show ((T : ℝ) + 1) * (1 - Real.log 2) = ∑ t ∈ range (T + 1), (1 - Real.log 2) by
      rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring, ← sum_sub_distrib]
    apply sum_congr rfl; intro t _
    rw [Nat.cast_add (2 ^ (v + 1) * t + 2 ^ v - 1) 2]
    push_cast; ring
  rw [hsum]
  -- the ladder sum
  have hex := congrArg (Int.cast : ℤ → ℝ) (HandLadderMean.ladder_sum v T hv)
  push_cast at hex
  have hP1 : 1 ≤ 2 ^ v := Nat.one_le_two_pow
  have hNt : ∀ t, 2 ^ (v + 1) * t + 2 ^ v - 1 + 2 = 2 ^ (v + 1) * t + (2 ^ v + 1) := by
    intro t; omega
  have hLs : ∑ t ∈ range (T + 1), (oddCuts (2 ^ (v + 1) * t + 2 ^ v - 1 + 2) : ℝ) =
      ∑ t ∈ range (T + 1), (oddCuts (2 ^ (v + 1) * t + (2 ^ v + 1)) : ℝ) :=
    sum_congr rfl (fun t _ => by rw [hNt t])
  rw [hLs] at hex
  -- the two classes, measured, and the root gap between them
  have hcq : 2 ^ v + 1 < 2 ^ (v + 1) := by
    have : 2 ≤ 2 ^ v := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hv
    rw [pow_succ]; omega
  have hcodd : (2 ^ v + 1) % 2 = 1 := by
    have : 2 ∣ 2 ^ v := dvd_pow_self 2 (by omega)
    omega
  have hD := seat_sum_near 1 1 T le_rfl rfl (by norm_num)
  have hL := seat_sum_near (v + 1) (2 ^ v + 1) T (by omega) hcodd hcq
  simp only [pow_one] at hD
  have hG := root_gap v T hv
  set D := ∑ t ∈ range (T + 1), (oddCuts (2 * t + 1) : ℝ) with hDdef
  set L := ∑ t ∈ range (T + 1), (oddCuts (2 ^ (v + 1) * t + (2 ^ v + 1)) : ℝ) with hLdef
  set Y := 2 * T + 1 with hYdef
  set X := 2 ^ (v + 1) * T + (2 ^ v + 1) with hXdef
  set sX := Nat.sqrt X
  set J := (Nat.sqrt Y + 1) / 2 with hJdef
  set K := (sX + 1) / 2 with hKdef
  set P : ℝ := 2 ^ v with hPdef
  have hP2 : (2 : ℝ) ≤ P := by
    rw [hPdef]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ v := pow_le_pow_right₀ (by norm_num) hv
  have hYR : (Y : ℝ) = 2 * T + 1 := by rw [hYdef]; push_cast; ring
  have hXR : (X : ℝ) = P * Y + 1 := by rw [hXdef, hYR, hPdef]; push_cast; ring
  have hXY : (Y : ℝ) ≤ X := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ P by linarith) (show (0 : ℝ) ≤ Y by positivity)
    rw [hXR]; linarith
  have e1 : 2 * (X : ℝ) / 2 ^ (v + 1) = Y + 1 / P := by
    rw [pow_succ, ← hPdef, hXR]; field_simp
  have e2 : (X : ℝ) / (2 * 2 ^ (v + 1)) = Y / 4 + 1 / (4 * P) := by
    rw [pow_succ, ← hPdef, hXR]; field_simp; ring
  rw [e1, e2] at hL
  have e3 : 2 * (Y : ℝ) / 2 = Y := by ring
  have e4 : (Y : ℝ) / (2 * 2) = Y / 4 := by ring
  rw [e3, e4] at hD
  set RY := Real.sqrt Y
  set RX := Real.sqrt X
  have hRYX : RY ≤ RX := Real.sqrt_le_sqrt hXY
  have hRX0 : 0 ≤ RX := Real.sqrt_nonneg _
  have sx1 : (sX : ℝ) ≤ RX := Real.nat_sqrt_le_real_sqrt
  have k2 : 2 * (K : ℝ) ≤ sX + 1 := by exact_mod_cast (show 2 * K ≤ sX + 1 by omega)
  have hk0 : 0 ≤ oddH K / P := div_nonneg (oddH_nonneg K) (by linarith)
  have hk1 : oddH K / P ≤ (RX + 1) / 4 := by
    rw [div_le_iff₀ (by linarith)]
    calc oddH K ≤ K := oddH_le K
      _ ≤ (RX + 1) / 4 * 2 := by linarith
      _ ≤ (RX + 1) / 4 * P := mul_le_mul_of_nonneg_left hP2 (by positivity)
  have hp0 : 0 < 1 / (4 * P) := by positivity
  have hp1 : 1 / (4 * P) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hv0 : (0 : ℝ) ≤ v := by positivity
  have hvl : (v : ℝ) * Real.log 2 ≤ v := by
    calc (v : ℝ) * Real.log 2 ≤ v * 1 := mul_le_mul_of_nonneg_left hl2.le hv0
      _ = v := mul_one _
  have hvl0 : 0 ≤ (v : ℝ) * Real.log 2 := mul_nonneg hv0 (Real.log_pos (by norm_num)).le
  -- the error on the rung, in the roots
  have hcore : |D - L + (T + 1) * v * Real.log 2 / 2| ≤ 33 / 4 * RX + 9 / 2 + v / 4 := by
    have eE : D - L + (T + 1) * v * Real.log 2 / 2 =
        -(Y * (oddH K - oddH J) - Y * v * Real.log 2 / 4) - oddH K / P + 1 / (4 * P) +
        (D - Y * oddH J + Y / 4) - (L - (Y + 1 / P) * oddH K + (Y / 4 + 1 / (4 * P))) +
        v * Real.log 2 / 4 := by
      rw [hYR]; ring
    rw [eE]
    obtain ⟨hD1, hD2⟩ := abs_le.1 hD
    obtain ⟨hL1, hL2⟩ := abs_le.1 hL
    obtain ⟨hG1, hG2⟩ := hG
    rw [abs_le]; constructor <;>
      linarith only [hD1, hD2, hL1, hL2, hG1, hG2, hk0, hk1, hp0, hp1, hvl, hvl0, hRYX]
  -- back to the seats
  have eG : ∑ t ∈ range (T + 1), ((handCount (2 ^ (v + 1) * t + 2 ^ v - 1 + 2) : ℝ) -
        handCount (2 ^ (v + 1) * t + 2 ^ v - 1)) - (T + 1) * (1 - Real.log 2) -
        (T + 1) * (Real.log 2 / 2) * (2 - v) = D - L + (T + 1) * v * Real.log 2 / 2 := by
    linear_combination hex
  rw [eG]
  -- √X against √(2^v (T + 1))
  have hX2 : (X : ℝ) ≤ 2 * (P * (T + 1)) := by
    have : (X : ℝ) - 2 * (P * (T + 1)) = 1 - P := by rw [hXR, hYR]; ring
    linarith
  have hs2 : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hRX : RX ≤ 1.415 * Real.sqrt (P * (T + 1)) := by
    calc RX ≤ Real.sqrt (2 * (P * (T + 1))) := Real.sqrt_le_sqrt hX2
      _ = Real.sqrt 2 * Real.sqrt (P * (T + 1)) := Real.sqrt_mul (by norm_num) _
      _ ≤ 1.415 * Real.sqrt (P * (T + 1)) :=
          mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg _)
  have hvP : (v : ℝ) ≤ P := by
    rw [hPdef]; exact_mod_cast (Nat.lt_two_pow_self).le
  have hsq0 : 0 ≤ Real.sqrt (P * (T + 1)) := Real.sqrt_nonneg _
  have := abs_le.1 hcore
  rw [abs_le]; constructor <;> linarith only [this.1, this.2, hRX, hvP, hsq0, hP2, hRX0]

end RungMean

#print axioms RungMean.rung_mean
