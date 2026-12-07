module

public import Mathlib
public import MirrorPrimesPattern.PrimeHandOff
public import MirrorPrimesPattern.MidpointSeat

@[expose] public section

/-!
# The seam long hand (Turaq Rayn-McLean; Seams, Hands and the Compound Skew, Zenodo 24642414, section 1)

Split N into k parts of m = N / k. The leftover N - k m is at most k - 1, and there are k - 1 seams
(numbered 1 to k - 1). A form chooses the set S of seams that hold a member, one member per seam, with as
many seams as the leftover. The long hand has 2k - 1 terms: part, seam, part, ..., part. A part term is m.
A seam term is the place of the member on it, i m + (filled seams before i) + 1, or 0 for a clean cut.
A clean split is a form whose seams are all 0.

* `clean_iff_dvd`      : N splits clean into k parts exactly when k divides N.
* `longhand_prime`     : N >= 2 is prime exactly when it has no clean split into k parts, 1 < k < N.
* `longhand_hand_off`  : for any two primes p > 3 and q = p + 2h, the centre splits clean into halves exactly when the
                         half gap does not, and into thirds exactly when the half gap does not.
* `longhand_next_prime`: from a prime p > 3, q = p + 2h is the next prime exactly when q has no clean
                         split into r parts for any prime block r with r * r <= q, and every odd seat
                         p + 2j between them (0 < j < h) has a clean split into r parts for some prime
                         block r with r * r <= p + 2j.
-/

/-- The leftover of N in k parts. -/
def leftover (N k : ℕ) : ℕ := N - k * (N / k)

/-- The term of seam i in the form S of N in k parts: the place of its member, or 0 for a clean cut. -/
def seamTerm (N k : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  if i ∈ S then i * (N / k) + (S.filter (· < i)).card + 1 else 0

/-- The long hand of N in k parts with filled seams S: part, seam, part, ..., part (2k - 1 terms). -/
def longHand (N k : ℕ) (S : Finset ℕ) : List ℕ :=
  (List.range k).flatMap (fun i => if i + 1 < k then [N / k, seamTerm N k S (i + 1)] else [N / k])

/-- A form of N in k parts: its filled seams are seams 1 .. k - 1, as many as the leftover. -/
def IsForm (N k : ℕ) (S : Finset ℕ) : Prop := S ⊆ Finset.Ioo 0 k ∧ S.card = leftover N k

/-- A clean split of N into k parts: a form whose every seam term is 0. -/
def CleanSplit (N k : ℕ) : Prop :=
  ∃ S : Finset ℕ, IsForm N k S ∧ ∀ i ∈ Finset.Ioo 0 k, seamTerm N k S i = 0

namespace LongHand

/-! The worked examples of the paper, checked by Lean. -/
example : longHand 9 3 ∅ = [3, 0, 3, 0, 3] := by decide
example : longHand 10 3 {1} = [3, 4, 3, 0, 3] := by decide
example : longHand 10 3 {2} = [3, 0, 3, 7, 3] := by decide
example : longHand 5 3 {1, 2} = [1, 2, 1, 4, 1] := by decide
example : longHand 7 3 {1} = [2, 3, 2, 0, 2] := by decide
example : longHand 7 3 {2} = [2, 0, 2, 5, 2] := by decide
example : longHand 11 3 {1, 2} = [3, 4, 3, 8, 3] := by decide
example : longHand 13 3 {1} = [4, 5, 4, 0, 4] := by decide
example : longHand 19 3 {2} = [6, 0, 6, 13, 6] := by decide

theorem leftover_eq (N k : ℕ) : leftover N k = N % k := by
  unfold leftover; rw [Nat.mod_eq_sub_mul_div]

/-- A clean split into k parts happens exactly when k divides N. -/
theorem clean_iff_dvd (N k : ℕ) : CleanSplit N k ↔ k ∣ N := by
  rw [Nat.dvd_iff_mod_eq_zero, ← leftover_eq]
  constructor
  · rintro ⟨S, ⟨hsub, hcard⟩, hz⟩
    have hS : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have := hz i (hsub hi)
      unfold seamTerm at this
      simp [hi] at this
    rw [← hcard, hS, Finset.card_empty]
  · intro h0
    refine ⟨∅, ⟨Finset.empty_subset _, by rw [Finset.card_empty, h0]⟩, fun i _ => ?_⟩
    unfold seamTerm; simp

/-- A NUMBER WITH NO EQUAL SPLIT IS A PRIME: N >= 2 is prime exactly when it has no clean split into
k parts for 1 < k < N. -/
theorem longhand_prime (N : ℕ) (h2 : 2 ≤ N) :
    N.Prime ↔ ∀ k, 1 < k → k < N → ¬ CleanSplit N k := by
  simp only [clean_iff_dvd]
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨-, h⟩ k hk1 hkN hd
    have := h k hkN hd
    omega
  · intro h
    refine ⟨h2, fun m hm hd => ?_⟩
    by_contra hne
    have hm0 : m ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hd; omega
    exact h m (by omega) hm hd

/-- THE HAND-OFF IN LONG HAND: for any two primes p > 3 and q = p + 2h (consecutive or not, h = 0 allowed), the centre p + h splits clean into halves
exactly when the half gap h does not, and splits clean into thirds exactly when the half gap does not. -/
theorem longhand_hand_off (p q h : ℕ) (hp : p.Prime) (hq : q.Prime) (h3 : 3 < p) (hh : q = p + 2 * h) :
    (CleanSplit (p + h) 2 ↔ ¬ CleanSplit h 2) ∧ (CleanSplit (p + h) 3 ↔ ¬ CleanSplit h 3) := by
  simp only [clean_iff_dvd, Nat.dvd_iff_mod_eq_zero]
  exact PrimeHandOff.hand_off_primes p q h hp hq h3 hh

/-- SEATING THE NEXT PRIME IN LONG HAND: from a prime p > 3, q = p + 2h is the next prime exactly when q
has no clean split into r parts for any prime block r with r * r <= q, and every odd seat p + 2j with
0 < j < h has a clean split into r parts for some prime block r with r * r <= p + 2j. -/
theorem longhand_next_prime (p h : ℕ) (hp : p.Prime) (h3 : 3 < p) (hh : 0 < h) :
    ((p + 2 * h).Prime ∧ ∀ n, p < n → n < p + 2 * h → ¬ n.Prime) ↔
      ((∀ r : ℕ, r.Prime → r * r ≤ p + 2 * h → ¬ CleanSplit (p + 2 * h) r) ∧
        ∀ j, 0 < j → j < h → ∃ r : ℕ, r.Prime ∧ r * r ≤ p + 2 * j ∧ CleanSplit (p + 2 * j) r) := by
  rw [MidpointSeat.midpoint_seats_next_prime p h hp h3 hh]
  simp only [clean_iff_dvd, MidpointSeat.mirror_iff]

end LongHand
