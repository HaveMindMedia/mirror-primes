module

public import Mathlib
public import MirrorPrimesPattern.WallAnyWidth

@[expose] public section

/-!
# Seating the next prime at the midpoint (Turaq Rayn-McLean's method; 11-29-2026)

From a prime p, every odd seat above it is p + 2j, with centre p + j and half gap j. A block r sits the
centre on the mirror seat -j of the half gap when p + j = -j (mod r). The next prime is read at the
centres: q = p + 2h is the next prime exactly when no block r with r * r <= q sits the centre p + h on the
mirror seat -h, while for every j below h some block r with r * r <= p + 2j sits the centre p + j on the
mirror seat -j.

* `centre_seat`               : the seat p + 2j is prime exactly when no block r with r * r <= p + 2j sits
                                its centre p + j on the mirror seat -j.
* `midpoint_seats_next_prime` : the next prime above p is named exactly by the centres.
-/

namespace MidpointSeat

theorem mirror_iff (p j r : ℕ) :
    (((p + j : ℕ) : ℤ) ≡ -(j : ℤ) [ZMOD r]) ↔ r ∣ p + 2 * j := by
  rw [Int.modEq_iff_dvd]
  have e : -(j : ℤ) - ((p + j : ℕ) : ℤ) = -((p + 2 * j : ℕ) : ℤ) := by push_cast; ring
  rw [e, dvd_neg]
  exact Int.natCast_dvd_natCast

/-- The seat p + 2j is prime exactly when no prime block r with r * r <= p + 2j sits its centre p + j
on the mirror seat -j of the half gap. -/
theorem centre_seat (p j : ℕ) (h2 : 2 ≤ p + 2 * j) :
    (p + 2 * j).Prime ↔ ∀ r : ℕ, r.Prime → r * r ≤ p + 2 * j →
      ¬ (((p + j : ℕ) : ℤ) ≡ -(j : ℤ) [ZMOD r]) := by
  rw [WallAnyWidth.walk_width 1 (p + 2 * j) (Nat.coprime_one_right _) h2]
  constructor
  · intro h r hr hrr hm
    exact h r hr (Nat.coprime_one_right r) hrr ((mirror_iff p j r).1 hm)
  · intro h r hr _ hrr hd
    exact h r hr hrr ((mirror_iff p j r).2 hd)

/-- SEATING AT THE MIDPOINT: from a prime p > 3, q = p + 2h is the next prime exactly when no prime
block r with r * r <= q sits the centre p + h on the mirror seat -h, and for every 0 < j < h some prime
block r with r * r <= p + 2j sits the centre p + j on the mirror seat -j. -/
theorem midpoint_seats_next_prime (p h : ℕ) (hp : p.Prime) (h3 : 3 < p) (hh : 0 < h) :
    ((p + 2 * h).Prime ∧ ∀ n, p < n → n < p + 2 * h → ¬ n.Prime) ↔
      ((∀ r : ℕ, r.Prime → r * r ≤ p + 2 * h → ¬ (((p + h : ℕ) : ℤ) ≡ -(h : ℤ) [ZMOD r])) ∧
        ∀ j, 0 < j → j < h → ∃ r : ℕ, r.Prime ∧ r * r ≤ p + 2 * j ∧
          (((p + j : ℕ) : ℤ) ≡ -(j : ℤ) [ZMOD r])) := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  constructor
  · rintro ⟨hq, hbet⟩
    refine ⟨(centre_seat p h (by omega)).1 hq, fun j hj hjh => ?_⟩
    have hn := hbet (p + 2 * j) (by omega) (by omega)
    rw [centre_seat p j (by omega)] at hn
    push Not at hn
    exact hn
  · rintro ⟨hc, hlow⟩
    refine ⟨(centre_seat p h (by omega)).2 hc, fun n hpn hnq hn => ?_⟩
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h2n : 2 ∣ n := ⟨m, by omega⟩
      rcases (Nat.dvd_prime hn).1 h2n with h | h <;> omega
    · obtain ⟨r, hr, hrr, hm'⟩ := hlow ((n - p) / 2) (by omega) (by omega)
      have e : p + 2 * ((n - p) / 2) = n := by omega
      have := (centre_seat p ((n - p) / 2) (by omega)).1 (by rw [e]; exact hn)
      exact this r hr hrr hm'

end MidpointSeat
