module

public import Mathlib
public import MirrorPrimesPattern.PrimeHandOff
public import MirrorPrimesPattern.WallWalk
public import MirrorPrimesPattern.WallAnyWidth

@[expose] public section

/-!
# The wall walk, run from 2 and 3 alone (Turaq Rayn-McLean's method; 11-29-2026)

The paper (v5.9, section on every prime): "Starting from 2 and 3 alone, the walk names each prime by the
wall law and lays every prime it names as a block for the walls further out; no outside list of primes
is used to build anything." This module defines that walk as a process and proves what it names.

A seat is a wing of a wall of 6: n = 6k + f with facing f = +1 or -1. The walk steps through the seats
in order. At a seat it reads each block r = 6 kr + fr it has already named with r * r <= n, and the block
lands on the seat by the wall law when k = f fr kr (mod r). A seat no block lands on is named, and becomes
a block for the seats further out.

* `walk_names_the_primes` : up to any N, the walk names exactly the primes from 5 to N, in order.
* `walk_count`            : the seats it names up to N, plus the two mirrors 2 and 3, are every prime up to N.

The walk's definition reads only the walls, the facings, the blocks it has already named and the wall law.
-/

/-- A wing of a wall of 6: n = 6k + 1 or n = 6k - 1. -/
def onWing (n : ℕ) : Bool := n % 6 == 1 || n % 6 == 5

/-- The wall and facing of a seat: n = 6k + f with f = +1 or -1. -/
def wallOf (n : ℕ) : ℤ × ℤ := if n % 6 = 1 then ((n / 6 : ℕ), 1) else ((n / 6 : ℕ) + 1, -1)

/-- The wall law: block r = 6 kr + fr lands on the seat n = 6k + f when k = f fr kr (mod r). -/
def lands (r n : ℕ) : Bool :=
  ((wallOf n).1 - (wallOf n).2 * (wallOf r).2 * (wallOf r).1) % (r : ℤ) == 0

/-- The wall walk up to N, from 2 and 3 alone: the seats it has named, in order. -/
def walk : ℕ → List ℕ
  | 0 => []
  | N + 1 =>
    if decide (5 ≤ N + 1) && onWing (N + 1) &&
        (walk N).all (fun r => !decide (r * r ≤ N + 1) || !lands r (N + 1))
    then walk N ++ [N + 1] else walk N

namespace WallWalkSix

theorem wallOf_spec (n : ℕ) (hw : onWing n = true) :
    (n : ℤ) = 6 * (wallOf n).1 + (wallOf n).2 ∧ (wallOf n).2 * (wallOf n).2 = 1 := by
  unfold onWing at hw
  unfold wallOf
  simp only [Bool.or_eq_true, beq_iff_eq] at hw
  split_ifs with h
  · simp only [mul_one, and_true]; push_cast; omega
  · simp only [mul_neg, mul_one, neg_neg, and_true]; push_cast; omega

theorem prime_onWing (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : onWing p = true := by
  unfold onWing
  simp only [Bool.or_eq_true, beq_iff_eq]
  rcases Gems.prime_seat p hp h5 with h | h <;> omega

theorem onWing_coprime (n : ℕ) (hw : onWing n = true) : Nat.Coprime n 6 := by
  unfold onWing at hw
  simp only [Bool.or_eq_true, beq_iff_eq] at hw
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
  rcases hw with h | h <;> rw [h] <;> decide

/-- On the walk's own seats, a prime block r >= 5 lands on n by the wall law exactly when r divides n. -/
theorem lands_iff (r n : ℕ) (hr : r.Prime) (h5 : 5 ≤ r) (hw : onWing n = true) :
    lands r n = true ↔ r ∣ n := by
  obtain ⟨hn, hf⟩ := wallOf_spec n hw
  obtain ⟨hre, hfr⟩ := wallOf_spec r (prime_onWing r hr h5)
  unfold lands
  rw [beq_iff_eq, ← Int.dvd_iff_emod_eq_zero]
  rw [← (PrimeHandOff.wall_law_prime r hr h5 _ _ _ _ hfr hre), ← hn]
  exact Int.natCast_dvd_natCast

/-- The seat test of the walk, with the blocks being the primes from 5 below n. -/
theorem seat_test (n : ℕ) :
    (5 ≤ n ∧ onWing n = true ∧ ∀ r, r < n → 5 ≤ r → r.Prime → r * r ≤ n → lands r n = false) ↔
      (5 ≤ n ∧ n.Prime) := by
  constructor
  · rintro ⟨h5, hw, hall⟩
    refine ⟨h5, ?_⟩
    rw [WallAnyWidth.walk_width 6 n (onWing_coprime n hw) (by omega)]
    intro r hr hrW hrr hd
    have hr5 : 5 ≤ r := by
      by_contra hlt
      have h2 := hr.two_le
      interval_cases r <;> revert hrW hr <;> norm_num
    have hrn : r < n := by nlinarith [hr.two_le]
    have := hall r hrn hr5 hr hrr
    rw [(lands_iff r n hr hr5 hw).2 hd] at this
    exact Bool.noConfusion this
  · rintro ⟨h5, hp⟩
    have hw := prime_onWing n hp h5
    refine ⟨h5, hw, ?_⟩
    intro r _ hr5 hr hrr
    by_contra hl
    have hd := (lands_iff r n hr hr5 hw).1 (by simpa using hl)
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · omega
    · subst h; nlinarith

/-- THE WALK NAMES THE PRIMES: run from 2 and 3 alone, the wall walk up to N names exactly the primes
from 5 to N, in order. -/
theorem walk_names_the_primes (N : ℕ) :
    walk N = (List.range (N + 1)).filter (fun n => decide (5 ≤ n ∧ n.Prime)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, List.filter_append, ← ih]
    have key : (decide (5 ≤ N + 1) && onWing (N + 1) &&
        (walk N).all (fun r => !decide (r * r ≤ N + 1) || !lands r (N + 1))) =
        decide (5 ≤ N + 1 ∧ (N + 1).Prime) := by
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      rw [← seat_test (N + 1)]
      rw [ih]
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, not_le]
      constructor
      · rintro ⟨⟨h5, hw⟩, hall⟩
        refine ⟨h5, hw, fun r hrn hr5 hr hrr => ?_⟩
        rcases hall r ⟨by omega, hr5, hr⟩ with h | h
        · omega
        · exact h
      · rintro ⟨h5, hw, hall⟩
        refine ⟨⟨h5, hw⟩, fun r ⟨hrn, hr5, hr⟩ => ?_⟩
        by_cases hrr : r * r ≤ N + 1
        · exact Or.inr (hall r (by nlinarith [hr.two_le]) hr5 hr hrr)
        · exact Or.inl (by omega)
    show (if _ then _ else _) = _
    rw [key]
    by_cases hc : 5 ≤ N + 1 ∧ (N + 1).Prime
    · simp [hc]
    · simp only [List.filter_cons, List.filter_nil, decide_eq_false hc, Bool.false_eq_true,
        ite_false, List.append_nil]

/-- THE COUNT: for N >= 3, the seats the walk names up to N, plus the two mirrors 2 and 3, are the
number of primes up to N. -/
theorem walk_count (N : ℕ) (hN : 3 ≤ N) : (walk N).length + 2 = Nat.primeCounting N := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    have e1 : Nat.primeCounting (N + 1) =
        Nat.primeCounting N + if (N + 1).Prime then 1 else 0 := by
      simp only [Nat.primeCounting, Nat.primeCounting']
      rw [Nat.count_succ]
    rw [e1, ← ih, walk_names_the_primes, walk_names_the_primes, List.range_succ,
      List.filter_append, List.length_append]
    by_cases hp : (N + 1).Prime
    · have h5 : 5 ≤ N + 1 := by
        by_contra h
        have : N + 1 = 4 := by omega
        rw [this] at hp; norm_num at hp
      simp [hp, h5]
    · simp [hp]

end WallWalkSix
