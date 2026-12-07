module

public import Mathlib
public import MirrorPrimesPattern.MidpointSeat
public import MirrorPrimesPattern.WallWalkSix

@[expose] public section

/-!
# The walk seats the next prime with the blocks it has already laid (Turaq Rayn-McLean, 12-02-2026)

The walk is run from 2 and 3 alone. By the time it reaches the square root of a seat x it has laid
`laid x` = 2, 3 and every seat it named up to that square root. These blocks are laid long before the
walk reaches x: the walk up to √q is the opening stretch of the walk up to q - 1.

* `walk_prefix`           : the walk only ever adds seats at its far end; the walk up to M is the opening
                            stretch of the walk up to N for M <= N.
* `laid_before_reached`   : the blocks laid by √q are all laid before the walk reaches q.
* `mem_laid`              : the laid blocks of x are exactly the blocks r with r * r <= x.
* `walk_seats_next_prime` : from a prime p > 3, q = p + 2h is the next prime exactly when no block the walk
                            laid by √q sits the centre p + h on the mirror seat -h, and for every 0 < j < h
                            some block the walk laid by √(p + 2j) sits the centre p + j on the mirror seat -j.

The blocks that decide every seat are the walk's own, laid before the walk reaches it.
No sorry, no native_decide.
-/

namespace WalkSeating

/-- The blocks the walk has laid that reach the seat x (r * r <= x, the walk's own reach rule): the
mirrors 2 and 3 and the seats the walk named up to √x. -/
def laid (x : ℕ) : List ℕ := (2 :: 3 :: walk (Nat.sqrt x)).filter (fun r => decide (r * r ≤ x))

/-- The walk only ever adds seats at its far end. -/
theorem walk_prefix {M N : ℕ} (h : M ≤ N) : walk M <+: walk N := by
  induction N with
  | zero => rw [Nat.le_zero.1 h]
  | succ N ih =>
    rcases Nat.lt_or_ge M (N + 1) with hlt | hge
    · have := ih (by omega)
      simp only [walk]
      split_ifs
      · exact this.trans (List.prefix_append _ _)
      · exact this
    · rw [show M = N + 1 by omega]

/-- The blocks laid by √q are laid before the walk reaches q. -/
theorem laid_before_reached (q : ℕ) (hq : 2 ≤ q) : walk (Nat.sqrt q) <+: walk (q - 1) :=
  walk_prefix (by
    have := Nat.sqrt_lt_self (show 1 < q by omega)
    omega)

/-- The laid blocks of x are exactly the blocks r with r * r <= x. -/
theorem mem_laid (x r : ℕ) : r ∈ laid x ↔ r.Prime ∧ r * r ≤ x := by
  simp only [laid, List.mem_filter, List.mem_cons, WallWalkSix.walk_names_the_primes,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨(rfl | rfl | ⟨_, _, hp⟩), hx⟩
    · exact ⟨Nat.prime_two, hx⟩
    · exact ⟨Nat.prime_three, hx⟩
    · exact ⟨hp, hx⟩
  · rintro ⟨hp, hx⟩
    refine ⟨?_, hx⟩
    have h2 := hp.two_le
    rcases (show r = 2 ∨ r = 3 ∨ r = 4 ∨ 5 ≤ r by omega) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · subst h; exact absurd hp (by decide)
    · exact Or.inr (Or.inr ⟨Nat.lt_succ_of_le (Nat.le_sqrt.2 hx), h, hp⟩)

/-- THE WALK SEATS THE NEXT PRIME WITH ITS OWN BLOCKS: from a prime p > 3, q = p + 2h is the next prime
exactly when no block the walk has laid that reaches q sits the centre p + h on the mirror seat -h, and for
every 0 < j < h some block the walk has laid that reaches p + 2j sits the centre p + j on the mirror seat
-j. Every block read here is laid before the walk reaches q (`laid_before_reached`). -/
theorem walk_seats_next_prime (p h : ℕ) (hp : p.Prime) (h3 : 3 < p) (hh : 0 < h) :
    ((p + 2 * h).Prime ∧ ∀ n, p < n → n < p + 2 * h → ¬ n.Prime) ↔
      ((∀ r ∈ laid (p + 2 * h), ¬ (((p + h : ℕ) : ℤ) ≡ -(h : ℤ) [ZMOD r])) ∧
        ∀ j, 0 < j → j < h → ∃ r ∈ laid (p + 2 * j), (((p + j : ℕ) : ℤ) ≡ -(j : ℤ) [ZMOD r])) := by
  rw [MidpointSeat.midpoint_seats_next_prime p h hp h3 hh]
  simp only [mem_laid]
  constructor
  · rintro ⟨hc, hlow⟩
    refine ⟨fun r hr => hc r hr.1 hr.2, fun j hj hjh => ?_⟩
    obtain ⟨r, hr, hrr, hm⟩ := hlow j hj hjh
    exact ⟨r, ⟨hr, hrr⟩, hm⟩
  · rintro ⟨hc, hlow⟩
    refine ⟨fun r hr hrr => hc r ⟨hr, hrr⟩, fun j hj hjh => ?_⟩
    obtain ⟨r, ⟨hr, hrr⟩, hm⟩ := hlow j hj hjh
    exact ⟨r, hr, hrr, hm⟩

end WalkSeating
