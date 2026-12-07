module

public import Mathlib
public import MirrorPrimesPattern.SplitLattice

@[expose] public section

/-!
# The hand line (Turaq Rayn-McLean, 11-30-2026)

For odd N the hands ride a straight line of slope (1 - ln 2) / 2, and the wave
E(N) = H(N) - N (1 - ln 2) / 2 stays inside 3/2 √N + 3/2 for every odd N.

Road: hands plus odd parts fill the (N + 1) / 2 odd seats (`SplitLattice.hands_add_oddParts`).
The odd parts are read part by part: part m + 1 lands in the odd columns k with (m + 1) k <= N,
and the parts alternate in sign, so the odd parts are ∑_m (-1)^m ⌈(N / (m + 1)) / 2⌉ (`oddParts_by_part`).
The first √N parts give N / 2 times the alternating unit fractions, which sit within 1 / M of ln 2
(`altUnits_near_log_two`); the later parts fall, so their alternating total is held by the first of them.

* `hand_line` : for odd N, |H(N) - N (1 - ln 2) / 2| <= 3/2 √N + 3/2.
-/

namespace HandLine

open Finset

/-- Alternating unit counts: ∑_{m < t} (-1)^m is the parity of t. -/
theorem alt_count (t : ℕ) : (∑ m ∈ range t, (-1 : ℝ) ^ m) = ((t % 2 : ℕ) : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have : (t + 1) % 2 = 1 := by omega
      rw [h, this, (Nat.even_iff.2 h).neg_one_pow]; norm_num
    · have : (t + 1) % 2 = 0 := by omega
      rw [h, this, (Nat.odd_iff.2 h).neg_one_pow]; norm_num

/-- The odd seats of part m + 1: the odd columns 2j + 1 (j <= N) holding part m + 1. -/
def partSeats (N m : ℕ) : ℕ := (N / (m + 1) + 1) / 2

theorem partSeats_card (N m : ℕ) :
    ((range (N + 1)).filter (fun j => m < N / (2 * j + 1))).card = partSeats N m := by
  rw [partSeats, ← card_range ((N / (m + 1) + 1) / 2)]
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  have key : m < N / (2 * j + 1) ↔ 2 * j + 1 ≤ N / (m + 1) := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by omega),
      mul_comm]
  rw [key]
  have : N / (m + 1) ≤ N := Nat.div_le_self _ _
  omega

/-- THE ODD PARTS, READ PART BY PART: the odd columns with odd part number
∑_{m <= N} (-1)^m partSeats(N, m). -/
theorem oddParts_by_part (N : ℕ) :
    ((∑ j ∈ range (N + 1), N / (2 * j + 1) % 2 : ℕ) : ℝ) =
      ∑ m ∈ range (N + 1), (-1 : ℝ) ^ m * (partSeats N m : ℝ) := by
  push_cast
  have hcol : ∀ j ∈ range (N + 1), ((N / (2 * j + 1) % 2 : ℕ) : ℝ) =
      ∑ m ∈ range (N + 1), if m < N / (2 * j + 1) then (-1 : ℝ) ^ m else 0 := by
    intro j _
    rw [← alt_count, ← sum_filter]
    congr 1
    ext m
    simp only [mem_filter, mem_range]
    have : N / (2 * j + 1) ≤ N := Nat.div_le_self _ _
    omega
  rw [sum_congr rfl hcol, sum_comm]
  apply sum_congr rfl
  intro m _
  rw [← sum_filter, sum_const, partSeats_card, nsmul_eq_mul, mul_comm]

/-- Each part's seats sit within 1/2 of N / (2 (m + 1)). -/
theorem partSeats_close (N m : ℕ) : |(partSeats N m : ℝ) - N / (2 * (m + 1))| ≤ 1 / 2 := by
  set q := N / (m + 1)
  have h1 : (m + 1) * q ≤ N := Nat.mul_div_le N (m + 1)
  have h2 : N < (m + 1) * (q + 1) := Nat.lt_mul_div_succ N (by omega)
  have h3 : 2 * partSeats N m ≤ q + 1 := by unfold partSeats; omega
  have h4 : q ≤ 2 * partSeats N m := by unfold partSeats; omega
  have r1 : ((m : ℝ) + 1) * q ≤ N := by exact_mod_cast h1
  have r2 : (N : ℝ) < ((m : ℝ) + 1) * (q + 1) := by exact_mod_cast h2
  have r3 : 2 * (partSeats N m : ℝ) ≤ q + 1 := by exact_mod_cast h3
  have r4 : (q : ℝ) ≤ 2 * partSeats N m := by exact_mod_cast h4
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hx : (N : ℝ) / (2 * (m + 1)) = N / (m + 1) / 2 := by field_simp
  have x1 : (q : ℝ) ≤ N / (m + 1) := by rw [le_div_iff₀ hm]; linarith
  have x2 : (N : ℝ) / (m + 1) < q + 1 := by rw [div_lt_iff₀ hm]; linarith
  rw [hx, abs_le]; constructor <;> linarith

theorem partSeats_antitone (N : ℕ) : Antitone (fun m => (partSeats N m : ℝ)) := by
  intro a b hab
  have : N / (b + 1) ≤ N / (a + 1) := Nat.div_le_div_left (by omega) (by omega)
  have : partSeats N b ≤ partSeats N a := by unfold partSeats; omega
  show (partSeats N b : ℝ) ≤ partSeats N a
  exact_mod_cast this

/-- Falling parts, alternating: the total is held between 0 and the first part. -/
theorem alt_falling (f : ℕ → ℝ) (hf : Antitone f) (h0 : ∀ m, 0 ≤ f m) :
    ∀ n a, 0 ≤ ∑ i ∈ range n, (-1 : ℝ) ^ i * f (a + i) ∧
      ∑ i ∈ range n, (-1 : ℝ) ^ i * f (a + i) ≤ f a := by
  intro n
  induction n with
  | zero => intro a; simp [h0 a]
  | succ n ih =>
    intro a
    rw [sum_range_succ']
    have e : ∑ i ∈ range n, (-1 : ℝ) ^ (i + 1) * f (a + (i + 1)) =
        -∑ i ∈ range n, (-1 : ℝ) ^ i * f (a + 1 + i) := by
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro i _
      rw [pow_succ, show a + (i + 1) = a + 1 + i by ring]; ring
    rw [e]
    obtain ⟨l, u⟩ := ih (a + 1)
    have : f (a + 1) ≤ f a := hf (by omega)
    simp only [pow_zero, one_mul, add_zero]
    constructor <;> linarith

/-- The alternating unit fractions 1 - 1/2 + 1/3 - ... over m < M. -/
noncomputable def altUnits (M : ℕ) : ℝ := ∑ m ∈ range M, (-1 : ℝ) ^ m / (m + 1)

/-- The upper half of the units up to 2n: ∑_{i < n} 1 / (n + 1 + i). -/
noncomputable def upperUnits (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / ((n : ℝ) + 1 + i)

theorem altUnits_even (n : ℕ) : altUnits (2 * n) = upperUnits n := by
  induction n with
  | zero => simp [altUnits, upperUnits]
  | succ n ih =>
    have hshift : ∑ i ∈ range n, 1 / (((n + 1 : ℕ) : ℝ) + 1 + i) =
        upperUnits n + 1 / (2 * n + 1) - 1 / (n + 1) := by
      have hA := sum_range_succ (fun i : ℕ => 1 / ((n : ℝ) + 1 + i)) n
      have hB := sum_range_succ' (fun i : ℕ => 1 / ((n : ℝ) + 1 + i)) n
      rw [upperUnits]
      have : ∑ i ∈ range n, 1 / (((n + 1 : ℕ) : ℝ) + 1 + i) =
          ∑ i ∈ range n, 1 / ((n : ℝ) + 1 + ((i + 1 : ℕ) : ℝ)) := by
        apply sum_congr rfl; intro i _; push_cast; ring_nf
      rw [this]
      simp only [Nat.cast_zero, add_zero] at hA hB
      have e : (n : ℝ) + 1 + n = 2 * n + 1 := by ring
      rw [e] at hA
      linarith
    have hU : upperUnits (n + 1) =
        upperUnits n + 1 / (2 * n + 1) - 1 / (n + 1) + 1 / (2 * n + 2) := by
      rw [upperUnits, sum_range_succ, hshift]; push_cast; ring_nf
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, altUnits, sum_range_succ, sum_range_succ,
      ← altUnits, ih, hU]
    rw [pow_succ, (show Even (2 * n) from even_two_mul n).neg_one_pow]
    push_cast
    have : (0 : ℝ) < n + 1 := by positivity
    field_simp
    ring

/-- One unit fraction between two neighbouring logs: log(k+1) - log k <= 1/k. -/
theorem log_step_le (k : ℝ) (hk : 0 < k) : Real.log (k + 1) - Real.log k ≤ 1 / k := by
  rw [← Real.log_div (by linarith) hk.ne']
  have := Real.log_le_sub_one_of_pos (show 0 < (k + 1) / k by positivity)
  have e : (k + 1) / k - 1 = 1 / k := by field_simp; ring
  linarith

theorem upperUnits_le (n : ℕ) : upperUnits n ≤ Real.log 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [upperUnits, Real.log_nonneg]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have : upperUnits n ≤ ∑ i ∈ range n, (Real.log ((n : ℝ) + (i + 1 : ℕ)) - Real.log (n + i)) := by
    apply sum_le_sum; intro i _
    have hk : (0 : ℝ) < n + i := by positivity
    have := log_step_le (n + i) hk
    -- 1/(k+1) <= log(k+1) - log k, from log(k/(k+1)) <= k/(k+1) - 1
    have h2 := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + i) / (n + i + 1) by positivity)
    rw [Real.log_div hk.ne' (by positivity)] at h2
    have e : ((n : ℝ) + i) / (n + i + 1) - 1 = -(1 / (n + 1 + i)) := by field_simp; ring
    push_cast
    rw [show (n : ℝ) + (i + 1) = n + i + 1 by ring]
    rw [show (n : ℝ) + 1 + i = n + i + 1 by ring] at e ⊢
    linarith
  rw [sum_range_sub (fun i => Real.log ((n : ℝ) + i))] at this
  simp only [Nat.cast_zero, add_zero] at this
  rw [show (n : ℝ) + n = 2 * n by ring, Real.log_mul (by norm_num) hnr.ne'] at this
  linarith

theorem upperUnits_ge (n : ℕ) :
    Real.log 2 - 1 / (2 * n + 1) ≤ upperUnits n := by
  have : ∑ i ∈ range n, (Real.log ((n : ℝ) + 1 + (i + 1 : ℕ)) - Real.log (n + 1 + i)) ≤
      upperUnits n := by
    apply sum_le_sum; intro i _
    have := log_step_le ((n : ℝ) + 1 + i) (by positivity)
    push_cast; rw [show (n : ℝ) + 1 + (i + 1) = n + 1 + i + 1 by ring]; exact this
  rw [sum_range_sub (fun i => Real.log ((n : ℝ) + 1 + i))] at this
  simp only [Nat.cast_zero, add_zero] at this
  -- log 2 - log((2n+1)/(n+1)) = log((2n+2)/(2n+1)) <= 1/(2n+1)
  have h := log_step_le (2 * n + 1) (by positivity)
  have e1 : Real.log (2 * n + 1 + 1) = Real.log 2 + Real.log (n + 1) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  rw [show (n : ℝ) + 1 + n = 2 * n + 1 by ring] at this
  linarith

/-- THE ALTERNATING UNITS NEAR ln 2: |∑_{m < M} (-1)^m / (m + 1) - ln 2| <= 1 / M for M >= 1. -/
theorem altUnits_near_log_two (M : ℕ) (hM : 1 ≤ M) :
    |altUnits M - Real.log 2| ≤ 1 / M := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' M
  · rw [altUnits_even]
    have := upperUnits_le n; have := upperUnits_ge n
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have : 1 / (2 * (n : ℝ) + 1) ≤ 1 / ((2 * n : ℕ) : ℝ) := by
      push_cast; apply one_div_le_one_div_of_le (by positivity); linarith
    rw [abs_le]; constructor <;> linarith
  · rw [altUnits, sum_range_succ, ← altUnits, altUnits_even,
      (show Even (2 * n) from even_two_mul n).neg_one_pow]
    have := upperUnits_le n; have := upperUnits_ge n
    push_cast
    rw [show (2 * (n : ℝ) + 1) = 2 * n + 1 from rfl, abs_le]
    constructor <;> linarith

/-- THE HAND LINE: for odd N the hands ride the line N (1 - ln 2) / 2, and the wave
E(N) = H(N) - N (1 - ln 2) / 2 never leaves 3/2 √N + 3/2. -/
theorem hand_line : ∀ N : ℕ, N % 2 = 1 →
    |(handCount N : ℝ) - N * (1 - Real.log 2) / 2| ≤ 3 / 2 * Real.sqrt N + 3 / 2 := by
  intro N hN
  -- hands plus odd parts fill the odd seats
  have hseat := SplitLattice.hands_add_oddParts N hN
  have hseatR : (handCount N : ℝ) + ∑ m ∈ range (N + 1), (-1 : ℝ) ^ m * (partSeats N m : ℝ) =
      ((N : ℝ) + 1) / 2 := by
    rw [← oddParts_by_part]
    have h2 : 2 * ((N + 1) / 2) = N + 1 := by omega
    have : ((2 * ((N + 1) / 2) : ℕ) : ℝ) = (N : ℝ) + 1 := by exact_mod_cast h2
    push_cast at this
    have := congrArg (Nat.cast : ℕ → ℝ) hseat
    rw [Nat.cast_add] at this
    linarith
  -- split the parts at M = ⌊√N⌋ + 1
  set M := Nat.sqrt N + 1 with hMdef
  have hMN : M ≤ N + 1 := by have := Nat.sqrt_le_self N; omega
  obtain ⟨T, hT⟩ : ∃ T, N + 1 = M + T := ⟨N + 1 - M, by omega⟩
  set g : ℕ → ℝ := fun m => (partSeats N m : ℝ)
  have hsplit : ∑ m ∈ range (N + 1), (-1 : ℝ) ^ m * g m =
      ∑ m ∈ range M, (-1 : ℝ) ^ m * g m +
        (-1 : ℝ) ^ M * ∑ i ∈ range T, (-1 : ℝ) ^ i * g (M + i) := by
    rw [hT, sum_range_add, mul_sum]
    congr 1; apply sum_congr rfl; intro i _; rw [pow_add]; ring
  -- the late parts
  obtain ⟨t0, t1⟩ := alt_falling g (partSeats_antitone N) (fun m => by positivity) T M
  have htail : |(-1 : ℝ) ^ M * ∑ i ∈ range T, (-1 : ℝ) ^ i * g (M + i)| ≤ g M := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg t0]; exact t1
  have hgM : g M ≤ N / (2 * (M + 1)) + 1 / 2 := by
    have := partSeats_close N M; rw [abs_le] at this; simp only [g]; linarith
  -- the first parts
  have hhead : |∑ m ∈ range M, (-1 : ℝ) ^ m * g m - N / 2 * altUnits M| ≤ M / 2 := by
    rw [altUnits, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ m ∈ range M, |(-1 : ℝ) ^ m * g m - N / 2 * ((-1 : ℝ) ^ m / (m + 1))| ≤ 1 / 2 := by
      intro m _
      rw [show (-1 : ℝ) ^ m * g m - N / 2 * ((-1 : ℝ) ^ m / (m + 1)) =
          (-1 : ℝ) ^ m * (g m - N / (2 * (m + 1))) by field_simp,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact partSeats_close N m
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]; linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hlog := altUnits_near_log_two M (by omega)
  have hmain : |(N : ℝ) / 2 * altUnits M - N * Real.log 2 / 2| ≤ N / (2 * M) := by
    rw [show (N : ℝ) / 2 * altUnits M - N * Real.log 2 / 2 = N / 2 * (altUnits M - Real.log 2)
      by ring, abs_mul, abs_of_nonneg (by positivity)]
    calc (N : ℝ) / 2 * |altUnits M - Real.log 2| ≤ N / 2 * (1 / M) := by gcongr
      _ = N / (2 * M) := by field_simp
  -- √N between ⌊√N⌋ and M
  have hs1 : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have hs2 : Real.sqrt N < (M : ℝ) := by
    rw [hMdef]; push_cast; exact Real.real_sqrt_lt_nat_sqrt_succ
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by positivity)
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hMpos : (0 : ℝ) < M := by linarith
  have hq1 : (N : ℝ) / (2 * M) ≤ Real.sqrt N / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hq2 : (N : ℝ) / (2 * (M + 1)) ≤ Real.sqrt N / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hMs : (M : ℝ) ≤ Real.sqrt N + 1 := by rw [hMdef]; push_cast; linarith
  rw [hsplit] at hseatR
  have e : (handCount N : ℝ) - N * (1 - Real.log 2) / 2 =
      1 / 2 - ((∑ m ∈ range M, (-1 : ℝ) ^ m * g m - N / 2 * altUnits M) +
        ((N : ℝ) / 2 * altUnits M - N * Real.log 2 / 2) +
        (-1 : ℝ) ^ M * ∑ i ∈ range T, (-1 : ℝ) ^ i * g (M + i)) := by
    simp only [g] at hseatR ⊢; linarith
  rw [e]
  have := abs_le.1 hhead; have := abs_le.1 hmain; have := abs_le.1 htail
  rw [abs_le]; constructor <;> linarith

/-- THE SHARP HAND LINE: for odd N the wave E(N) = H(N) - N (1 - ln 2) / 2 never leaves √N + 3/2.
Past the split the falling part counts and the smooth N / (2 (m + 1)) are two alternating totals of the
same sign, each held between 0 and its first term, so they differ by at most the larger first term. -/
theorem hand_line_sharp : ∀ N : ℕ, N % 2 = 1 →
    |(handCount N : ℝ) - N * (1 - Real.log 2) / 2| ≤ Real.sqrt N + 3 / 2 := by
  intro N hN
  have hseat := SplitLattice.hands_add_oddParts N hN
  have hseatR : (handCount N : ℝ) + ∑ m ∈ range (N + 1), (-1 : ℝ) ^ m * (partSeats N m : ℝ) =
      ((N : ℝ) + 1) / 2 := by
    rw [← oddParts_by_part]
    have h2 : 2 * ((N + 1) / 2) = N + 1 := by omega
    have : ((2 * ((N + 1) / 2) : ℕ) : ℝ) = (N : ℝ) + 1 := by exact_mod_cast h2
    push_cast at this
    have := congrArg (Nat.cast : ℕ → ℝ) hseat
    rw [Nat.cast_add] at this
    linarith
  set M := Nat.sqrt N with hMdef
  have hMN : M ≤ N + 1 := by have := Nat.sqrt_le_self N; omega
  obtain ⟨T, hT⟩ : ∃ T, N + 1 = M + T := ⟨N + 1 - M, by omega⟩
  set g : ℕ → ℝ := fun m => (partSeats N m : ℝ)
  set h : ℕ → ℝ := fun m => (N : ℝ) / (2 * (m + 1))
  have split : ∀ f : ℕ → ℝ, ∑ m ∈ range (N + 1), (-1 : ℝ) ^ m * f m =
      ∑ m ∈ range M, (-1 : ℝ) ^ m * f m +
        (-1 : ℝ) ^ M * ∑ i ∈ range T, (-1 : ℝ) ^ i * f (M + i) := by
    intro f
    rw [hT, sum_range_add, mul_sum]
    congr 1; apply sum_congr rfl; intro i _; rw [pow_add]; ring
  have hh_anti : Antitone h := by
    intro a b hab
    simp only [h]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  -- the two late totals
  obtain ⟨g0, g1⟩ := alt_falling g (partSeats_antitone N) (fun m => by positivity) T M
  obtain ⟨h0, h1⟩ := alt_falling h hh_anti (fun m => by simp only [h]; positivity) T M
  have hgM : g M ≤ h M + 1 / 2 := by
    have := partSeats_close N M; rw [abs_le] at this; simp only [g, h]; linarith
  have htail : |(-1 : ℝ) ^ M * ∑ i ∈ range T, (-1 : ℝ) ^ i * g (M + i) -
      (-1 : ℝ) ^ M * ∑ i ∈ range T, (-1 : ℝ) ^ i * h (M + i)| ≤ h M + 1 / 2 := by
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
    constructor <;> linarith
  -- the first parts
  have hhead : |∑ m ∈ range M, (-1 : ℝ) ^ m * g m - ∑ m ∈ range M, (-1 : ℝ) ^ m * h m| ≤ M / 2 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ m ∈ range M, |(-1 : ℝ) ^ m * g m - (-1 : ℝ) ^ m * h m| ≤ 1 / 2 := by
      intro m _
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact partSeats_close N m
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]; linarith
  -- the smooth total is N / 2 times the alternating units, near N ln 2 / 2
  have hsmooth : ∑ m ∈ range (N + 1), (-1 : ℝ) ^ m * h m = N / 2 * altUnits (N + 1) := by
    rw [altUnits, mul_sum]; apply sum_congr rfl; intro m _; simp only [h]; field_simp
  have hlog := altUnits_near_log_two (N + 1) (by omega)
  have hmain : |(N : ℝ) / 2 * altUnits (N + 1) - N * Real.log 2 / 2| ≤ 1 / 2 := by
    rw [show (N : ℝ) / 2 * altUnits (N + 1) - N * Real.log 2 / 2 =
      N / 2 * (altUnits (N + 1) - Real.log 2) by ring, abs_mul, abs_of_nonneg (by positivity)]
    calc (N : ℝ) / 2 * |altUnits (N + 1) - Real.log 2| ≤ N / 2 * (1 / ((N + 1 : ℕ) : ℝ)) := by
          gcongr
      _ ≤ 1 / 2 := by
          push_cast
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          nlinarith
  -- √N against M = ⌊√N⌋
  have hs1 : (M : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have hs2 : Real.sqrt N < (M : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by positivity)
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hhM : h M ≤ Real.sqrt N / 2 := by
    simp only [h]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have e : (handCount N : ℝ) - N * (1 - Real.log 2) / 2 =
      1 / 2 - ((∑ m ∈ range M, (-1 : ℝ) ^ m * g m - ∑ m ∈ range M, (-1 : ℝ) ^ m * h m) +
        ((-1 : ℝ) ^ M * ∑ i ∈ range T, (-1 : ℝ) ^ i * g (M + i) -
          (-1 : ℝ) ^ M * ∑ i ∈ range T, (-1 : ℝ) ^ i * h (M + i)) +
        ((N : ℝ) / 2 * altUnits (N + 1) - N * Real.log 2 / 2)) := by
    have hg := split g; have hh := split h
    rw [hsmooth] at hh
    simp only [g] at hseatR hg ⊢
    linarith
  rw [e]
  have := abs_le.1 hhead; have := abs_le.1 hmain; have := abs_le.1 htail
  rw [abs_le]; constructor <;> linarith

end HandLine

#print axioms HandLine.hand_line
#print axioms HandLine.hand_line_sharp
