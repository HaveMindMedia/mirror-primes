module

public import Mathlib
public import MirrorPrimesPattern.SignedHands

@[expose] public section

/-!
# The periodicity of the open seats and their hands (Turaq Rayn-McLean, 11-29-2026)

Blocks laid to reach R: every prime up to R, with 2 the mirror. A seat N is open at reach R when no block
up to R lands on it (no clean split of N into r parts for any block r <= R). The period at reach R is the
product of the blocks, P_R = 2 * 3 * 5 * ... * R. The hand word of a seat is its signed hand on every odd
block up to R.

* `open_iff_coprime`     : an open seat at reach R is a seat with no common part with the period.
* L1 `open_periodic`, `handWord_periodic` : the open pattern and the hand word repeat with period P_R.
* L3 `open_mirror`       : the open pattern is its own mirror, N <-> P_R - N.
* L4 `hand_periodic`, `hand_mirror`, `handWord_mirror` : the hand of block r repeats every r seats and turns
                           over about every landing of r; the hand word of P_R - N is the hand word of N with
                           every hand turned. `handWord_half` : the hand word also repeats at P_R / 2.
* L5 `hand_eq_wave_odd`, `hand_eq_neg_wave_even` : hand = wave on odd seats, minus wave on even seats.
* L6 `wave_shift`, `wave_periodic`, `wave_crest_mirror` : the wave turns over at r, repeats at 2r, and is
                           symmetric about its crest.
* L7 `landing_mirror_point` : on odd seats block r lands exactly at the mirror point N % (2r) = r.
* L11 `open_is_prime`, `prime_is_open`, `first_parting` : the open seats between R and the square of the next
                           block are exactly the primes there; they part first at that square.
* L12 `block_square_wing` : every block r >= 5 first lands (at r * r) on the forced hand wing: r * r % 24 = 1.
* L13 `centre_zero`, `centre_half` : the two centres of a period, 0 and P_R / 2.
* L14 `hand_double`, `hand_odd_scale` : doubling reads the side of the leftover; odd scales carry its parity.
* L15 `wing_balance`     : the two wings 6j+1 and 6j-1 hold the same number of open seats in a period.
-/

/-- The blocks laid at reach R: every prime up to R (2, the mirror, among them). -/
def blocksTo (R : ℕ) : Finset ℕ := (Finset.range (R + 1)).filter Nat.Prime

/-- The period at reach R: the product of the blocks laid, P_R = 2 * 3 * 5 * ... * R. -/
def periodOf (R : ℕ) : ℕ := ∏ p ∈ blocksTo R, p

/-- The blocks' own period at reach R: the product of the odd blocks, 3 * 5 * ... * R. -/
def halfPeriod (R : ℕ) : ℕ := ∏ p ∈ (blocksTo R).erase 2, p

/-- Seat N is open at reach R: no block r <= R lands on it (no clean split of N into r parts). -/
def OpenSeat (R N : ℕ) : Prop := ∀ r, r.Prime → r ≤ R → ¬ CleanSplit N r

/-- The odd blocks up to R, in order: 3, 5, 7, ..., R. -/
def oddBlocks (R : ℕ) : List ℕ := (List.range (R + 1)).filter (fun r => decide (r.Prime ∧ r ≠ 2))

/-- The hand word of seat N at reach R: its signed hand on each odd block 3, 5, ..., R. -/
noncomputable def handWord (R N : ℕ) : List ℤ := (oddBlocks R).map (signedHand N)

/-- The wave of block r on seat N, whole numbers only: 0 on a landing, +1 on an even stretch, -1 on an
odd stretch. -/
def wave (N r : ℕ) : ℤ := if N % r = 0 then 0 else if N / r % 2 = 0 then 1 else -1

/-- q is the next block after reach R: the least prime above R. -/
def IsNextBlock (R q : ℕ) : Prop := q.Prime ∧ R < q ∧ ∀ p, p.Prime → R < p → q ≤ p

namespace Periodicity

theorem periodOf_eq_primorial (R : ℕ) : periodOf R = primorial R := rfl

theorem periodOf_pos (R : ℕ) : 0 < periodOf R := primorial_pos R

theorem mem_blocksTo {R p : ℕ} : p ∈ blocksTo R ↔ p.Prime ∧ p ≤ R := by
  simp [blocksTo, and_comm]

theorem mem_oddBlocks {R r : ℕ} : r ∈ oddBlocks R ↔ r.Prime ∧ r ≠ 2 ∧ r ≤ R := by
  simp [oddBlocks]; tauto

theorem dvd_periodOf {R p : ℕ} (hp : p.Prime) (h : p ≤ R) : p ∣ periodOf R :=
  Finset.dvd_prod_of_mem _ (mem_blocksTo.2 ⟨hp, h⟩)

theorem odd_of_mem_oddBlocks {R r : ℕ} (h : r ∈ oddBlocks R) : r % 2 = 1 := by
  rw [mem_oddBlocks] at h
  rcases h.1.eq_two_or_odd with h2 | h2
  · exact absurd h2 h.2.1
  · exact h2

/-- An open seat at reach R is a seat with no common part with the period P_R. -/
theorem open_iff_coprime (R N : ℕ) : OpenSeat R N ↔ Nat.Coprime N (periodOf R) := by
  rw [periodOf, Nat.coprime_prod_right_iff]
  simp only [mem_blocksTo, OpenSeat, LongHand.clean_iff_dvd]
  refine forall_congr' fun p => ?_
  constructor
  · rintro h ⟨hp, hpR⟩
    exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 (h hp hpR))
  · intro h hp hpR
    exact (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 (h ⟨hp, hpR⟩))

instance (R N : ℕ) : Decidable (OpenSeat R N) :=
  decidable_of_iff _ (open_iff_coprime R N).symm

/-! ## L1 The period -/

/-- L1 PERIOD OF THE OPEN PATTERN: seat N + P_R is open exactly when seat N is. -/
theorem open_periodic (R N : ℕ) : OpenSeat R (N + periodOf R) ↔ OpenSeat R N := by
  rw [open_iff_coprime, open_iff_coprime, Nat.coprime_add_self_left]

/-- L1, any number of periods. -/
theorem open_periodic_mul (R N k : ℕ) : OpenSeat R (N + k * periodOf R) ↔ OpenSeat R N := by
  rw [open_iff_coprime, open_iff_coprime, mul_comm k, Nat.coprime_add_mul_left_left]

/-! ## L4 The hand of one block -/

/-- The signed hand on an odd block r, read on the leftover of the seat on r. -/
theorem hand_mod (N r : ℕ) (hr : r % 2 = 1) :
    signedHand N r = if N % r = 0 then 0 else if N % r % 2 = 1 then 1 else -1 := by
  rw [SignedHands.signedHand_eq _ _ hr]; simp only [Nat.dvd_iff_mod_eq_zero]

/-- The hand of block r is read from the leftover of the seat on r. -/
theorem hand_eq_of_mod_eq {r M N : ℕ} (hr : r % 2 = 1) (h : M % r = N % r) :
    signedHand M r = signedHand N r := by
  rw [hand_mod _ _ hr, hand_mod _ _ hr, h]

/-- L4 HAND PERIOD: the hand of an odd block r repeats every r seats. -/
theorem hand_periodic (r N : ℕ) (hr : r % 2 = 1) : signedHand (N + r) r = signedHand N r :=
  hand_eq_of_mod_eq hr (Nat.add_mod_right N r)

/-- L4 HAND ANTI-SYMMETRY: about every landing M of an odd block r, the hand turns over. -/
theorem hand_mirror (r M N : ℕ) (hr : r % 2 = 1) (hM : r ∣ M) (h : N ≤ M) :
    signedHand (M - N) r = - signedHand N r := by
  rw [SignedHands.signedHand_eq _ _ hr, SignedHands.signedHand_eq _ _ hr]
  by_cases hN : r ∣ N
  · simp [hN, Nat.dvd_sub hM hN]
  · have hMN : ¬ r ∣ M - N := fun h' => hN (by
      have := Nat.dvd_sub hM h'; rwa [Nat.sub_sub_self h] at this)
    have hr0 : 0 < r := by omega
    have h1 : (M - N) % r ≠ 0 := fun h0 => hMN (Nat.dvd_of_mod_eq_zero h0)
    have h2 : N % r ≠ 0 := fun h0 => hN (Nat.dvd_of_mod_eq_zero h0)
    have h3 : ((M - N) % r + N % r) % r = 0 := by
      rw [← Nat.add_mod, Nat.sub_add_cancel h]; exact Nat.mod_eq_zero_of_dvd hM
    have h4 := Nat.mod_lt (M - N) hr0
    have h5 := Nat.mod_lt N hr0
    have hsum : (M - N) % r + N % r = r := by
      rcases Nat.lt_or_ge ((M - N) % r + N % r) r with h6 | h6
      · rw [Nat.mod_eq_of_lt h6] at h3; omega
      · rw [Nat.mod_eq_sub_mod h6, Nat.mod_eq_of_lt (by omega)] at h3; omega
    simp only [hN, hMN, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one (N % r) with e | e
    · have : (M - N) % r % 2 = 1 := by omega
      simp [e, this]
    · have : (M - N) % r % 2 = 0 := by omega
      simp [e, this]

/-- L1 HAND WORD PERIOD: the hand word repeats with period P_R. -/
theorem handWord_periodic (R N : ℕ) : handWord R (N + periodOf R) = handWord R N := by
  unfold handWord
  refine List.map_congr_left fun r hr => ?_
  have ho := odd_of_mem_oddBlocks hr
  obtain ⟨hp, -, hrR⟩ := mem_oddBlocks.1 hr
  obtain ⟨k, hk⟩ := dvd_periodOf hp hrR
  exact hand_eq_of_mod_eq ho (by rw [hk, Nat.add_mul_mod_self_left])

/-- The hand word repeats at the blocks' own period 3 * 5 * ... * R (the half period). -/
theorem handWord_half (R N : ℕ) : handWord R (N + halfPeriod R) = handWord R N := by
  unfold handWord
  refine List.map_congr_left fun r hr => ?_
  have ho := odd_of_mem_oddBlocks hr
  obtain ⟨hp, h2, hrR⟩ := mem_oddBlocks.1 hr
  obtain ⟨k, hk⟩ : r ∣ halfPeriod R :=
    Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨h2, mem_blocksTo.2 ⟨hp, hrR⟩⟩)
  exact hand_eq_of_mod_eq ho (by rw [hk, Nat.add_mul_mod_self_left])

/-- L4 HAND WORD ANTI-PALINDROME: the hand word of P_R - N is the hand word of N with every forced hand
turned to self-mirror and back. -/
theorem handWord_mirror (R N : ℕ) (h : N ≤ periodOf R) :
    handWord R (periodOf R - N) = (handWord R N).map (fun x => -x) := by
  unfold handWord
  rw [List.map_map]
  refine List.map_congr_left fun r hr => ?_
  obtain ⟨hp, -, hrR⟩ := mem_oddBlocks.1 hr
  exact hand_mirror r _ N (odd_of_mem_oddBlocks hr) (dvd_periodOf hp hrR) h

/-- The period is the mirror 2 times the blocks' own period. -/
theorem periodOf_eq_two_mul (R : ℕ) (h : 2 ≤ R) : periodOf R = 2 * halfPeriod R :=
  (Finset.mul_prod_erase _ _ (mem_blocksTo.2 ⟨Nat.prime_two, h⟩)).symm

/-- The blocks' own period is odd. -/
theorem halfPeriod_odd (R : ℕ) : halfPeriod R % 2 = 1 := by
  have : Nat.Coprime 2 (halfPeriod R) := by
    rw [halfPeriod, Nat.coprime_prod_right_iff]
    intro p hp
    rw [Finset.mem_erase, mem_blocksTo] at hp
    exact (Nat.coprime_primes Nat.prime_two hp.2.1).2 (Ne.symm hp.1)
  rw [Nat.coprime_two_left] at this
  exact Nat.odd_iff.1 this

/-! ## L3 The mirror -/

/-- L3 MIRROR SYMMETRY: seat P_R - N is open exactly when seat N is. -/
theorem open_mirror (R N : ℕ) (h : N ≤ periodOf R) :
    OpenSeat R (periodOf R - N) ↔ OpenSeat R N := by
  rw [open_iff_coprime, open_iff_coprime, Nat.coprime_self_sub_left h]

/-! ## L5, L6, L7 Hand and wave -/

/-- The parity of the leftover of N on an odd block r is the parity of N plus the parity of N / r. -/
theorem leftover_parity (r N : ℕ) (hr : r % 2 = 1) : N % r % 2 = (N + N / r) % 2 := by
  have h1 := Nat.div_add_mod N r
  have h2 : r * (N / r) % 2 = N / r % 2 := by rw [Nat.mul_mod, hr, one_mul, Nat.mod_mod]
  omega

/-- L5 HAND = WAVE on odd seats. -/
theorem hand_eq_wave_odd (r N : ℕ) (hr : r % 2 = 1) (hN : N % 2 = 1) :
    signedHand N r = wave N r := by
  rw [hand_mod _ _ hr, wave]
  have := leftover_parity r N hr
  split_ifs <;> omega

/-- L5 HAND = MINUS WAVE on even seats. -/
theorem hand_eq_neg_wave_even (r N : ℕ) (hr : r % 2 = 1) (hN : N % 2 = 0) :
    signedHand N r = - wave N r := by
  rw [hand_mod _ _ hr, wave]
  have := leftover_parity r N hr
  split_ifs <;> omega

/-- L6 TURNOVER: a shift by r turns the wave of block r over. -/
theorem wave_shift (r N : ℕ) (hr : 0 < r) : wave (N + r) r = - wave N r := by
  unfold wave
  rw [Nat.add_mod_right, Nat.add_div_right N hr]
  split_ifs <;> omega

/-- L6 WAVE PERIOD: the wave of block r repeats every 2r seats. -/
theorem wave_periodic (r N : ℕ) (hr : 0 < r) : wave (N + 2 * r) r = wave N r := by
  rw [two_mul, ← add_assoc, wave_shift r _ hr, wave_shift r _ hr, neg_neg]

/-- L6 CREST: the wave of block r is symmetric about its crest r / 2. -/
theorem wave_crest_mirror (r N : ℕ) (h : N ≤ r) : wave (r - N) r = wave N r := by
  unfold wave
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp
  rw [Nat.mod_eq_of_lt (by omega : r - N < r), Nat.mod_eq_of_lt hlt,
    Nat.div_eq_of_lt (by omega : r - N < r), Nat.div_eq_of_lt hlt]
  split_ifs <;> omega

/-- L7 THE LANDING IS AT THE MIRROR POINT: on odd seats block r lands on N exactly when
N % (2r) = r. -/
theorem landing_mirror_point (r N : ℕ) (hr : 1 ≤ r) (hN : N % 2 = 1) : r ∣ N ↔ N % (2 * r) = r := by
  rw [← LongHand.clean_iff_dvd]; exact SignedHands.mirror_point N r hN hr

/-! ## L11 The primes inherit the pattern up to the next square -/

/-- L11 An open seat at reach R below the square of the next block, and above 1, is a prime. -/
theorem open_is_prime (R q N : ℕ) (hq : IsNextBlock R q) (hN : 1 < N) (hlt : N < q * q)
    (ho : OpenSeat R N) : N.Prime := by
  by_contra hnp
  have hm := Nat.minFac_prime (show N ≠ 1 by omega)
  have hmR : R < N.minFac := by
    by_contra hle
    exact ho _ hm (by omega) ((LongHand.clean_iff_dvd _ _).2 (Nat.minFac_dvd N))
  have hqm := hq.2.2 _ hm hmR
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have : q * q ≤ N.minFac * N.minFac := Nat.mul_le_mul hqm hqm
  rw [sq] at hsq; omega

/-- L11 Every prime above R is open at reach R. -/
theorem prime_is_open (R p : ℕ) (hp : p.Prime) (h : R < p) : OpenSeat R p := by
  intro r hr hrR hc
  rw [LongHand.clean_iff_dvd] at hc
  rcases (Nat.dvd_prime hp).1 hc with h1 | h1
  · exact hr.one_lt.ne' h1
  · omega

/-- L11 FIRST PARTING: with q the next block after R, the square q * q is open and not a prime, and every
open seat N with 1 < N < q * q is a prime. -/
theorem first_parting (R q : ℕ) (hq : IsNextBlock R q) :
    OpenSeat R (q * q) ∧ ¬ (q * q).Prime ∧
      ∀ N, 1 < N → N < q * q → OpenSeat R N → N.Prime := by
  refine ⟨?_, Nat.not_prime_mul hq.1.one_lt.ne' hq.1.one_lt.ne', fun N h1 h2 h3 => open_is_prime R q N hq h1 h2 h3⟩
  intro r hr hrR hc
  rw [LongHand.clean_iff_dvd] at hc
  rcases (Nat.Prime.dvd_mul hr).1 hc with h | h <;>
  · rcases (Nat.dvd_prime hq.1).1 h with h' | h'
    · exact hr.one_lt.ne' h'
    · have := hq.2.1; omega

/-- L11 Exactly to reach: for R < N < q * q (and N > 1), seat N is open at reach R exactly when it is
a prime. -/
theorem open_iff_prime (R q N : ℕ) (hq : IsNextBlock R q) (h1 : 1 < N) (hR : R < N)
    (hlt : N < q * q) : OpenSeat R N ↔ N.Prime :=
  ⟨open_is_prime R q N hq h1 hlt, fun hp => prime_is_open R N hp hR⟩

/-! ## L12 Every block first lands on the forced hand wing -/

/-- L12 For every block r >= 5, r * r leaves 1 on 24. -/
theorem block_square_wing (r : ℕ) (hr : r.Prime) (h5 : 5 ≤ r) : r * r % 24 = 1 := by
  have h2 : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h | h
    · omega
    · exact h
  have h3 : r % 3 ≠ 0 := by
    intro h0
    rcases (Nat.dvd_prime hr).1 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  rw [Nat.mul_mod]
  have : r % 24 < 24 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : r % 24 <;> omega

/-- L12 corollary: the square of every block r >= 5 sits on the forced hand of block 3 (wing 6j+1). -/
theorem block_square_hand_three (r : ℕ) (hr : r.Prime) (h5 : 5 ≤ r) : signedHand (r * r) 3 = 1 := by
  rw [SignedHands.signedHand_eq _ _ (by norm_num)]
  have := block_square_wing r hr h5
  have h1 : r * r % 3 = 1 := by omega
  simp [Nat.dvd_iff_mod_eq_zero, h1]

/-- L12 corollary on walls of 30: the square of every block r >= 7 lands on wing 1 or wing 19. -/
theorem block_square_wall (r : ℕ) (hr : r.Prime) (h7 : 7 ≤ r) : r * r % 30 = 1 ∨ r * r % 30 = 19 := by
  have h24 := block_square_wing r hr (by omega)
  have h5 : r % 5 ≠ 0 := by
    intro h0
    rcases (Nat.dvd_prime hr).1 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have : r * r % 5 = 1 ∨ r * r % 5 = 4 := by
    rw [Nat.mul_mod]
    have : r % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : r % 5 <;> omega
  omega

/-! ## L13 The two centres of a period -/

/-- L13 Around the centre 0 the open seats sit at odd distances. -/
theorem centre_zero (Pp d : ℕ) : Nat.Coprime d (2 * Pp) ↔ d % 2 = 1 ∧ Nat.Coprime d Pp := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right, Nat.odd_iff]

/-- L13 Around the centre Pp (half the period, Pp odd) the open seats sit at even distances. -/
theorem centre_half (Pp d : ℕ) (hodd : Pp % 2 = 1) :
    Nat.Coprime (Pp + d) (2 * Pp) ↔ d % 2 = 0 ∧ Nat.Coprime d Pp := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right, Nat.odd_iff, add_comm,
    Nat.coprime_add_self_left]
  omega

/-- L13 in his terms: at reach R >= 2, seat P_R / 2 + d is open exactly when d is even and has no common
part with the blocks' own period; seat d is open exactly when d is odd and has none. -/
theorem centres_of_period (R d : ℕ) (h : 2 ≤ R) :
    (OpenSeat R d ↔ d % 2 = 1 ∧ Nat.Coprime d (halfPeriod R)) ∧
      (OpenSeat R (halfPeriod R + d) ↔ d % 2 = 0 ∧ Nat.Coprime d (halfPeriod R)) := by
  rw [open_iff_coprime, open_iff_coprime, periodOf_eq_two_mul R h]
  exact ⟨centre_zero _ d, centre_half _ d (halfPeriod_odd R)⟩

/-! ## L14 Doubling reads the side; odd scales carry the parity -/

/-- L14 The hand of 2N on an odd block r is forced exactly when the leftover of N is past the middle
of the block. -/
theorem hand_double (r N : ℕ) (hr : r % 2 = 1) (h : ¬ r ∣ N) :
    signedHand (2 * N) r = 1 ↔ r < 2 * (N % r) := by
  have hr0 : 0 < r := by omega
  have hL : N % r < r := Nat.mod_lt N hr0
  have hL0 : N % r ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  rw [hand_mod _ _ hr, ← Nat.mul_mod_mod]
  generalize N % r = L at hL hL0 ⊢
  rcases Nat.lt_or_ge (2 * L) r with h3 | h3
  · rw [Nat.mod_eq_of_lt h3]; split_ifs <;> simp <;> omega
  · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (show 2 * L - r < r by omega)]; split_ifs <;> simp <;> omega

/-- L14 For an odd scale t, the hand of t N on an odd block r is the hand of N times
(-1) ^ (the number of times t * (N % r) wraps the block). -/
theorem hand_odd_scale (r t N : ℕ) (hr : r % 2 = 1) (ht : t % 2 = 1) (h : ¬ r ∣ t * N) :
    signedHand (t * N) r = signedHand N r * (-1) ^ (t * (N % r) / r) := by
  have hr0 : 0 < r := by omega
  have hN : ¬ r ∣ N := fun h' => h (Dvd.dvd.mul_left h' t)
  have h0 : t * N % r ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  have hN0 : N % r ≠ 0 := fun h0 => hN (Nat.dvd_of_mod_eq_zero h0)
  rw [hand_mod _ _ hr, hand_mod _ _ hr]
  simp only [h0, hN0, ↓reduceIte]
  have e1 : t * N % r = t * (N % r) % r := (Nat.mul_mod_mod t N r).symm
  rw [e1]
  set L := N % r
  set q := t * L / r
  have h1 : r * q + t * L % r = t * L := Nat.div_add_mod _ _
  have h2 : t * L % 2 = L % 2 := by rw [Nat.mul_mod, ht, one_mul, Nat.mod_mod]
  have h3 : r * q % 2 = q % 2 := by rw [Nat.mul_mod, hr, one_mul, Nat.mod_mod]
  have hpar : t * L % r % 2 = (L + q) % 2 := by omega
  rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, ← two_mul, pow_mul]; norm_num
    split_ifs <;> omega
  · rw [hk, pow_succ, pow_mul]; norm_num
    split_ifs <;> omega

/-! ## L15 Wings balance in a period -/

/-- L15 For 6 ∣ P, the seats below P with no common part with P are as many on the wing 6j+1 as on
the wing 6j-1: the mirror N <-> P - N swaps them. -/
theorem wing_balance (P : ℕ) (h6 : 6 ∣ P) :
    ((Finset.range P).filter (fun N => Nat.Coprime N P ∧ N % 6 = 1)).card
      = ((Finset.range P).filter (fun N => Nat.Coprime N P ∧ N % 6 = 5)).card := by
  obtain ⟨c, rfl⟩ := h6
  have key : ∀ N, N ≤ 6 * c → (Nat.Coprime (6 * c - N) (6 * c) ↔ Nat.Coprime N (6 * c)) :=
    fun N hN => Nat.coprime_self_sub_left hN
  apply Finset.card_nbij' (fun N => 6 * c - N) (fun N => 6 * c - N)
  · intro N hN
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hN ⊢
    obtain ⟨h1, h2, h3⟩ := hN
    have hN0 : 0 < N := by omega
    exact ⟨by omega, (key N h1.le).2 h2, by omega⟩
  · intro N hN
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hN ⊢
    obtain ⟨h1, h2, h3⟩ := hN
    have hN0 : 0 < N := by omega
    exact ⟨by omega, (key N h1.le).2 h2, by omega⟩
  · intro N hN
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hN
    simp only; omega
  · intro N hN
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hN
    simp only; omega

/-- L15 in his terms: at every reach R >= 3 the two wings hold the same number of open seats in a period. -/
theorem wing_balance_open (R : ℕ) (h3 : 3 ≤ R) :
    ((Finset.range (periodOf R)).filter (fun N => OpenSeat R N ∧ N % 6 = 1)).card
      = ((Finset.range (periodOf R)).filter (fun N => OpenSeat R N ∧ N % 6 = 5)).card := by
  simp only [open_iff_coprime]
  apply wing_balance
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (dvd_periodOf Nat.prime_two (by omega))
    (dvd_periodOf Nat.prime_three h3)

/-! ## Small instances -/

example : periodOf 5 = 30 := by decide
example : periodOf 7 = 210 := by decide
example : ((Finset.range 30).filter (fun N => Nat.Coprime N 30)).card = 8 := by decide
example : (Finset.range 30).filter (fun N => Nat.Coprime N 30) = {1, 7, 11, 13, 17, 19, 23, 29} := by decide
example : ((Finset.range 210).filter (fun N => Nat.Coprime N 210)).card = 48 := by decide

end Periodicity

#print axioms Periodicity.open_iff_coprime
#print axioms Periodicity.open_periodic
#print axioms Periodicity.handWord_periodic
#print axioms Periodicity.handWord_half
#print axioms Periodicity.handWord_mirror
#print axioms Periodicity.open_mirror
#print axioms Periodicity.hand_mirror
#print axioms Periodicity.hand_eq_wave_odd
#print axioms Periodicity.hand_eq_neg_wave_even
#print axioms Periodicity.wave_shift
#print axioms Periodicity.wave_periodic
#print axioms Periodicity.wave_crest_mirror
#print axioms Periodicity.landing_mirror_point
#print axioms Periodicity.first_parting
#print axioms Periodicity.open_iff_prime
#print axioms Periodicity.block_square_wing
#print axioms Periodicity.block_square_wall
#print axioms Periodicity.centres_of_period
#print axioms Periodicity.hand_double
#print axioms Periodicity.hand_odd_scale
#print axioms Periodicity.wing_balance_open
