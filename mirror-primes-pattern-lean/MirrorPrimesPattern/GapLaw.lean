module

public import Mathlib
public import MirrorPrimesPattern.PairLaw
public import MirrorPrimesPattern.HandWave

@[expose] public section

/-!
# The gap law (Turaq Rayn-McLean, GAP THEOREM card, 11-30-2026)

His lines: "if we can seat primes, we can calculate gaps"; "if you arent seeing the midpoint
carrying it cant  be right".

For a seated (prime) p with next seat q and half gap h = (q - p) / 2, three readings each give h.

* `gap_law_blocks` (G3) : h is the least j >= 1 that no block in reach lands on. Block k (odd,
  k >= 3) lands its mirror on half gap phi_k(p) = -p (k + 1) / 2 read at k; it is in reach of j when
  3 k <= p + 2 j (a third of the seat being read: the reach grows by ratio).
  `lands_iff_far_wing` : at the centre m = p + j, block k lands on j exactly when k divides the far
  wing m + j = p + 2 j (the midpoint carrying).
* `gap_law_clean_splits` (G1) : h is the least j >= 1 with c(p + 2 j) = 0, where
  c(N) = S(N) - S(N - 1) - 2 and S(x) = sum_k floor(x / k) counts the split points.
* `pair_climb` (G2) : for every j >= 1, P(p + 2 j) - P(p) = j - c(p + 2 j), with P(N) = H(N) + H(N - 1)
  the pair sum of hands (H read off the split points as on card P04-49).
  `gap_law_pair_climb` : h is the first j >= 1 with zero shortfall j - (P(p + 2 j) - P(p)).

The next seat `nextSeat p` is the least prime above p; `nextSeat_nth` ties it to Mathlib's
`Nat.nth Nat.Prime`: the seat after the n-th prime is the (n + 1)-th prime.
-/

namespace GapLaw

/-! ## His readings -/

/-- c(N) = S(N) - S(N - 1) - 2: the clean splits of seat N (S = `splitPoints`). -/
def cleanSplits (N : ℕ) : ℤ := (splitPoints N : ℤ) - splitPoints (N - 1) - 2

/-- A(N) = S(N) - 3 S(N / 2) + 2 S(N / 4) (card P04-49). -/
def bracket (N : ℕ) : ℤ :=
  (splitPoints N : ℤ) - 3 * splitPoints (N / 2) + 2 * splitPoints (N / 4)

/-- The hand H(N) as on card P04-49: (N + 1) / 2 - A(N) at an odd seat, A(N) at an even seat. -/
def hand (N : ℕ) : ℤ := if N % 2 = 1 then (((N + 1) / 2 : ℕ) : ℤ) - bracket N else bracket N

/-- The pair sum of hands P(N) = H(N) + H(N - 1). -/
def pairSum (N : ℕ) : ℤ := hand N + hand (N - 1)

/-- The next seat after p: the least prime above p. -/
noncomputable def nextSeat (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1))

/-- phi_k(p): the reading of -p (k + 1) / 2 at k, in 0, ..., k - 1 (the landing of block k). -/
def landing (k p : ℕ) : ℤ := (-((p : ℤ) * (((k + 1) / 2 : ℕ) : ℤ))) % (k : ℤ)

/-- Block k lands its mirror on half gap j: j and phi_k(p) give the same reading at k. -/
def Lands (p k j : ℕ) : Prop := (j : ℤ) % (k : ℤ) = landing k p

/-- A block: an odd whole number k >= 3. -/
def Block (k : ℕ) : Prop := 3 ≤ k ∧ k % 2 = 1

/-- Block k is in reach of half gap j when 3 k <= p + 2 j. -/
def InReach (p k j : ℕ) : Prop := 3 * k ≤ p + 2 * j

/-- Half gap j is open: no block in reach lands on it. -/
def OpenSeat (p j : ℕ) : Prop := ∀ k, Block k → InReach p k j → ¬ Lands p k j

/-! ## The next seat -/

theorem nextSeat_spec (p : ℕ) :
    (nextSeat p).Prime ∧ p < nextSeat p ∧ ∀ n, p < n → n < nextSeat p → ¬ n.Prime := by
  have hs := Nat.find_spec (Nat.exists_infinite_primes (p + 1))
  refine ⟨hs.2, by unfold nextSeat; omega, fun n h1 h2 hn => ?_⟩
  exact Nat.find_min (Nat.exists_infinite_primes (p + 1)) h2 ⟨by omega, hn⟩

theorem nextSeat_le (p n : ℕ) (h : p < n) (hn : n.Prime) : nextSeat p ≤ n :=
  Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨by omega, hn⟩

/-- Tie to Mathlib: the next seat after the n-th prime is the (n + 1)-th prime. -/
theorem nextSeat_nth (n : ℕ) : nextSeat (Nat.nth Nat.Prime n) = Nat.nth Nat.Prime (n + 1) := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hmono := Nat.nth_strictMono hinf
  have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) := hmono (by omega)
  obtain ⟨hq, hpq, hmin⟩ := nextSeat_spec (Nat.nth Nat.Prime n)
  apply le_antisymm (nextSeat_le _ _ hlt (Nat.prime_nth_prime _))
  by_contra hcon
  push_neg at hcon
  have e := Nat.nth_count hq
  rw [← e] at hpq hcon
  have a := hmono.lt_iff_lt.1 hpq
  have b := hmono.lt_iff_lt.1 hcon
  omega

/-- For an odd prime p, the next seat is p + 2 h with h >= 1, and h is the least j >= 1 at which
p + 2 j is seated. -/
theorem half_gap_least_seated (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    IsLeast {j | 1 ≤ j ∧ (p + 2 * j).Prime} ((nextSeat p - p) / 2) ∧
      nextSeat p = p + 2 * ((nextSeat p - p) / 2) := by
  obtain ⟨hq, hpq, hmin⟩ := nextSeat_spec p
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hqo : nextSeat p % 2 = 1 := hq.eq_two_or_odd.resolve_left (by have := hp.two_le; omega)
  have heq : nextSeat p = p + 2 * ((nextSeat p - p) / 2) := by omega
  refine ⟨⟨⟨by omega, by rw [← heq]; exact hq⟩, ?_⟩, heq⟩
  rintro j ⟨hj, hjp⟩
  by_contra hlt
  push_neg at hlt
  exact hmin (p + 2 * j) (by omega) (by omega) hjp

/-! ## G3: block landings -/

/-- THE CENTRE READING: for odd k, block k lands on j exactly when k divides the far wing p + 2 j. -/
theorem lands_iff_far_wing (p k j : ℕ) (hk : k % 2 = 1) : Lands p k j ↔ k ∣ p + 2 * j := by
  have hm' : 2 * ((k + 1) / 2) = k + 1 := by omega
  unfold Lands landing
  generalize (k + 1) / 2 = n at hm' ⊢
  have hm : (2 : ℤ) * (n : ℤ) = k + 1 := by exact_mod_cast hm'
  rw [← Int.natCast_dvd_natCast, ← Int.ModEq, Int.modEq_iff_dvd]
  push_cast
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨-2 * t - p, by linear_combination (-2 : ℤ) * ht - (p : ℤ) * hm⟩
  · rintro ⟨t, ht⟩
    exact ⟨j - n * t, by linear_combination (-(n : ℤ)) * ht + (j : ℤ) * hm⟩

/-- THE REACH: an odd N >= 3 has a block k in reach (3 k <= N) dividing it exactly when N is not
seated. -/
theorem block_in_reach_iff (N : ℕ) (hN : N % 2 = 1) (h3 : 3 ≤ N) :
    (∃ k, Block k ∧ 3 * k ≤ N ∧ k ∣ N) ↔ ¬ N.Prime := by
  constructor
  · rintro ⟨k, ⟨hk3, _⟩, hr, hd⟩ hp
    rcases hp.eq_one_or_self_of_dvd k hd with h | h <;> omega
  · intro hnp
    set a := N.minFac
    have ha : a.Prime := Nat.minFac_prime (by omega)
    have had : a ∣ N := Nat.minFac_dvd N
    have hsq : a ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
    have ha2 : a ≠ 2 := by
      intro h2; rw [h2] at had; omega
    have ha3 : 3 ≤ a := by have := ha.two_le; omega
    have hN' : N = a * (N / a) := (Nat.mul_div_cancel' had).symm
    have hb : a ≤ N / a := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
    have hbd : N / a ∣ N := Nat.div_dvd_of_dvd had
    have hbo : (N / a) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (N / a) with h | h
      · exfalso
        have : 2 ∣ N := dvd_trans (Nat.dvd_of_mod_eq_zero h) hbd
        omega
      · exact h
    refine ⟨N / a, ⟨by omega, hbo⟩, ?_, hbd⟩
    calc 3 * (N / a) ≤ a * (N / a) := Nat.mul_le_mul_right _ ha3
      _ = N := hN'.symm

/-- The same reach read with k * k <= N: an odd N >= 3 has a block k with k * k <= N dividing it
exactly when N is not seated. -/
theorem block_in_square_reach_iff (N : ℕ) (hN : N % 2 = 1) (h3 : 3 ≤ N) :
    (∃ k, Block k ∧ k * k ≤ N ∧ k ∣ N) ↔ ¬ N.Prime := by
  constructor
  · rintro ⟨k, ⟨hk3, _⟩, hr, hd⟩ hp
    rcases hp.eq_one_or_self_of_dvd k hd with h | h
    · omega
    · subst h; nlinarith
  · intro hnp
    have ha : N.minFac.Prime := Nat.minFac_prime (by omega)
    have had : N.minFac ∣ N := Nat.minFac_dvd N
    have hsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
    have ha2 : N.minFac ≠ 2 := by
      intro h2; rw [h2] at had; omega
    have ha3 : 3 ≤ N.minFac := by have := ha.two_le; omega
    have hao : N.minFac % 2 = 1 := ha.eq_two_or_odd.resolve_left ha2
    exact ⟨N.minFac, ⟨ha3, hao⟩, by nlinarith, had⟩

/-- For an odd p: half gap j is open (no block in reach lands on it) exactly when p + 2 j is seated. -/
theorem open_iff_seated (p j : ℕ) (hpo : p % 2 = 1) (h3 : 3 ≤ p) :
    OpenSeat p j ↔ (p + 2 * j).Prime := by
  rw [← not_not (a := (p + 2 * j).Prime), ← block_in_reach_iff _ (by omega) (by omega)]
  unfold OpenSeat InReach
  constructor
  · rintro h ⟨k, hb, hr, hd⟩
    exact h k hb hr ((lands_iff_far_wing p k j hb.2).2 hd)
  · intro h k hb hr hl
    exact h ⟨k, hb, hr, (lands_iff_far_wing p k j hb.2).1 hl⟩

/-- G3 for every odd prime p: the next seat is p + 2 h, where h is the least j >= 1 that no block
in reach lands on. -/
theorem gap_law_blocks_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ h, IsLeast {j | 1 ≤ j ∧ OpenSeat p j} h ∧ nextSeat p = p + 2 * h := by
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨hl, he⟩ := half_gap_least_seated p hp hp2
  refine ⟨_, ?_, he⟩
  have : {j | 1 ≤ j ∧ OpenSeat p j} = {j | 1 ≤ j ∧ (p + 2 * j).Prime} := by
    ext j; simp only [Set.mem_ofPred_eq, open_iff_seated p j hpo h3]
  rw [this]; exact hl

/-- G3 (card statement, p >= 5): for a seated p >= 5 the next seat is p + 2 h, where h is the least
j >= 1 that no block in reach (3 k <= p + 2 j) lands on. -/
theorem gap_law_blocks (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ h, IsLeast {j | 1 ≤ j ∧ OpenSeat p j} h ∧ nextSeat p = p + 2 * h :=
  gap_law_blocks_odd p hp (by omega)

/-- G3 on Mathlib's numbering: for n >= 1, the (n + 1)-th prime is the n-th prime plus 2 h, h the
least j >= 1 that no block in reach lands on. -/
theorem gap_law_blocks_nth (n : ℕ) (hn : 1 ≤ n) :
    ∃ h, IsLeast {j | 1 ≤ j ∧ OpenSeat (Nat.nth Nat.Prime n) j} h ∧
      Nat.nth Nat.Prime (n + 1) = Nat.nth Nat.Prime n + 2 * h := by
  have hp := Nat.prime_nth_prime n
  have hp2 : Nat.nth Nat.Prime n ≠ 2 := by
    intro h
    have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective (h.trans h0.symm)
    omega
  rw [← nextSeat_nth]
  exact gap_law_blocks_odd _ hp hp2

/-! ## G1: clean splits -/

theorem splitPoints_mono_step (N : ℕ) (hN : 1 ≤ N) : splitPoints (N - 1) ≤ splitPoints N := by
  rw [SplitLattice.splitPoints_step N hN]; omega

/-- c(N) = 0 exactly when N >= 2 is seated. -/
theorem cleanSplits_eq_zero_iff (N : ℕ) (hN : 2 ≤ N) : cleanSplits N = 0 ↔ N.Prime := by
  rw [SplitLattice.prime_iff_two_new_points N hN]
  have := splitPoints_mono_step N (by omega)
  unfold cleanSplits
  omega

/-- G1 for every odd prime p: the next seat is p + 2 h, h the least j >= 1 with c(p + 2 j) = 0. -/
theorem gap_law_clean_splits_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ h, IsLeast {j | 1 ≤ j ∧ cleanSplits (p + 2 * j) = 0} h ∧ nextSeat p = p + 2 * h := by
  have h3 : 2 ≤ p := hp.two_le
  obtain ⟨hl, he⟩ := half_gap_least_seated p hp hp2
  refine ⟨_, ?_, he⟩
  have : {j | 1 ≤ j ∧ cleanSplits (p + 2 * j) = 0} = {j | 1 ≤ j ∧ (p + 2 * j).Prime} := by
    ext j; simp only [Set.mem_ofPred_eq, cleanSplits_eq_zero_iff (p + 2 * j) (by omega)]
  rw [this]; exact hl

/-- G1 (card statement, p >= 5): for a seated p >= 5 the next seat is p + 2 h, h the least j >= 1
with c(p + 2 j) = 0, c(N) = S(N) - S(N - 1) - 2. -/
theorem gap_law_clean_splits (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ h, IsLeast {j | 1 ≤ j ∧ cleanSplits (p + 2 * j) = 0} h ∧ nextSeat p = p + 2 * h :=
  gap_law_clean_splits_odd p hp (by omega)

/-! ## G2: the pair-sum climb -/

/-- The card's hand is the hand count of `SeamHands` at an odd seat (the ladder law). -/
theorem hand_odd (N : ℕ) (hN : N % 2 = 1) : hand N = handCount N := by
  rw [hand, if_pos hN, SplitLattice.ladder_law N hN, bracket]

/-- The card's hand is the hand count at an even seat N >= 2: H(N) = A(N). -/
theorem hand_even (N : ℕ) (hN : N % 2 = 0) (h2 : 2 ≤ N) : hand N = handCount N := by
  rw [hand, if_neg (by omega), bracket, ← SplitLattice.oddPart_count]
  have h1 := SplitLattice.hands_add_oddParts (N + 1) (by omega)
  have h2' := HandWave.oddParts_jump (N + 1) (by omega) (by omega)
  have h3 := PairLaw.pair_law_add N
  have h4 := PairLaw.oddDivCount_clean (N + 1) (by omega)
  rw [if_pos (by omega)] at h4
  rw [Nat.add_sub_cancel] at h2'
  have h5 : oddParts N = ∑ j ∈ Finset.range (N + 1), N / (2 * j + 1) % 2 := rfl
  have h6 : oddParts (N + 1) = ∑ j ∈ Finset.range (N + 1 + 1), (N + 1) / (2 * j + 1) % 2 := rfl
  rw [← h5]
  rw [← h6] at h1
  have : handCount N = oddParts N := by omega
  rw [this]

/-- For odd N, c(N) is the odd clean splits less two. -/
theorem cleanSplits_odd (N : ℕ) (hN : N % 2 = 1) :
    cleanSplits N = (oddDivCount N : ℤ) - 2 := by
  have h1 : 1 ≤ N := by omega
  have hs := SplitLattice.clean_splits_points N h1
  rw [SplitLattice.filter_eq_divisors N h1] at hs
  have hodd : (Nat.divisors N).filter Odd = Nat.divisors N := by
    apply Finset.filter_true_of_mem
    intro k hk
    have hd := Nat.dvd_of_mem_divisors hk
    rcases Nat.even_or_odd k with he | ho
    · exfalso
      have : 2 ∣ N := dvd_trans (even_iff_two_dvd.1 he) hd
      omega
    · exact ho
  rw [PairLaw.oddDivCount_eq, hodd, hs]
  have := splitPoints_mono_step N h1
  unfold cleanSplits
  omega

/-- The pair sum at an odd seat N >= 3: P(N) = (N + 1) / 2 - (odd clean splits of N). -/
theorem pairSum_odd (N : ℕ) (hN : N % 2 = 1) (h3 : 3 ≤ N) :
    pairSum N = (((N + 1) / 2 : ℕ) : ℤ) - oddDivCount N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [pairSum, hand_odd _ hN, Nat.add_sub_cancel, hand_even M (by omega) (by omega)]
  have := PairLaw.pair_law_add M
  rw [show (M + 1 + 1) / 2 = (M + 2) / 2 by omega]
  omega

/-- G2 (card statement): for a seated p >= 5 and every j >= 1,
P(p + 2 j) - P(p) = j - c(p + 2 j). -/
theorem pair_climb (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (j : ℕ) (hj : 1 ≤ j) :
    pairSum (p + 2 * j) - pairSum p = (j : ℤ) - cleanSplits (p + 2 * j) := by
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hNo : (p + 2 * j) % 2 = 1 := by omega
  rw [pairSum_odd _ hNo (by omega), pairSum_odd _ hpo (by omega), cleanSplits_odd _ hNo]
  have hdp : oddDivCount p = 2 := by
    have := cleanSplits_odd p hpo
    rw [(cleanSplits_eq_zero_iff p (by omega)).2 hp] at this
    omega
  rw [hdp]
  have : (p + 2 * j + 1) / 2 = (p + 1) / 2 + j := by omega
  rw [this]
  push_cast
  ring

/-- G2 reading: the shortfall j - (P(p + 2 j) - P(p)) is never negative, and the next seat is p + 2 h,
h the first j >= 1 with zero shortfall. -/
theorem gap_law_pair_climb (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (∀ j : ℕ, 1 ≤ j → 0 ≤ (j : ℤ) - (pairSum (p + 2 * j) - pairSum p)) ∧
    ∃ h, IsLeast {j : ℕ | 1 ≤ j ∧ (j : ℤ) - (pairSum (p + 2 * j) - pairSum p) = 0} h ∧
      nextSeat p = p + 2 * h := by
  have hNo : ∀ j, (p + 2 * j) % 2 = 1 := by
    intro j; have := hp.eq_two_or_odd.resolve_left (by omega); omega
  have hsf : ∀ j : ℕ, 1 ≤ j → (j : ℤ) - (pairSum (p + 2 * j) - pairSum p) = cleanSplits (p + 2 * j) := by
    intro j hj; rw [pair_climb p hp h5 j hj]; ring
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hsf j hj, cleanSplits_odd _ (hNo j)]
    have hd : 2 ≤ oddDivCount (p + 2 * j) := by
      rw [PairLaw.oddDivCount_clean _ (by omega), if_pos (hNo j)]; omega
    omega
  · obtain ⟨h, hl, he⟩ := gap_law_clean_splits p hp h5
    refine ⟨h, ?_, he⟩
    have : {j : ℕ | 1 ≤ j ∧ (j : ℤ) - (pairSum (p + 2 * j) - pairSum p) = 0} =
        {j | 1 ≤ j ∧ cleanSplits (p + 2 * j) = 0} := by
      ext j
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hj, h0⟩; exact ⟨hj, by rw [← hsf j hj]; exact h0⟩
      · rintro ⟨hj, h0⟩; exact ⟨hj, by rw [hsf j hj]; exact h0⟩
    rw [this]; exact hl

/-! Small checks: p = 23 walks seats 25, 27, 29 with c = 1, 2, 0, so h(23) = 3. -/
example : cleanSplits 25 = 1 := by decide
example : cleanSplits 27 = 2 := by decide
example : cleanSplits 29 = 0 := by decide

end GapLaw

#print axioms GapLaw.nextSeat_nth
#print axioms GapLaw.lands_iff_far_wing
#print axioms GapLaw.block_in_reach_iff
#print axioms GapLaw.gap_law_blocks
#print axioms GapLaw.gap_law_blocks_nth
#print axioms GapLaw.gap_law_clean_splits
#print axioms GapLaw.pair_climb
#print axioms GapLaw.gap_law_pair_climb
