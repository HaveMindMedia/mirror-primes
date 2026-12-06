/-
  THE LADDER PRIME LAW, machine-checked.
  Turaq Rayn-McLean (Jason Weldon Ray) -- Epoch Geometry [1 = -1] -- 12-05-2026

  His ladder:  W 0 = 1,  W 1 = 5 SEEDED,  W (k+1) = W k * (2 * W k + 1) for k >= 1.
  Its ratios: r k = 2 * W k + 1 for k >= 1, giving 11, 111, 12211, 149096311, ...
  NOTE r 0 = 2*W 0 + 1 = 3 is NOT a ratio of the ladder. The first ratio is W 1 / W 0 = 5,
  which belongs to the SEED (the zero point's 2*2+1). No proof below uses r 0.

  Formalized here: the Phi_6 identity, the divisibility tower, Law A (each prime
  divides at most one radix), the mod-3 lock, and Law B (r k = 1 mod 6 for k >= 3).
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic

namespace LadderPrimes

/-- His seeded ladder. The seed `W 1 = 5` is not the recurrence applied to `W 0 = 1`
    (that would give 3); it is the zero point's own radix `2*2+1`. -/
def W : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | (n + 2) => W (n + 1) * (2 * W (n + 1) + 1)

/-- The radix at seat `k`. -/
def r (k : ℕ) : ℕ := 2 * W k + 1

/-- The recurrence as a rewrite rule. `unfold W` leaves a stuck match on `1 + k`,
    so every proof below rewrites with this instead. -/
theorem W_succ_succ (n : ℕ) : W (n + 2) = W (n + 1) * (2 * W (n + 1) + 1) := rfl

example : W 0 = 1 := rfl
example : W 1 = 5 := rfl
example : W 2 = 55 := rfl
example : W 3 = 6105 := rfl
example : W 4 = 74548155 := rfl
example : r 1 = 11 := rfl
example : r 2 = 111 := rfl
example : r 3 = 12211 := rfl
example : r 4 = 149096311 := rfl

/-! ### The ratios generate themselves

The ladder is defined by a recurrence on its WEIGHTS. Its RATIOS were never given a recurrence and
satisfy one anyway. That polynomial is also the sixth cyclotomic polynomial, but it arose here from
the ladder's own arithmetic; the identification is used later, in Cyclotomic6, as a tool.

In `ℕ` subtraction truncates, so the identity `r (k+1) = r k ^ 2 - r k + 1` is stated
additively as `r (k+1) + r k = r k ^ 2 + 1` in `radix_phi6`, and in the subtractive form in `radix_phi6'`,
which `ratio_self_generates` aliases and which is the form the paper prints. -/

theorem radix_phi6 (k : ℕ) : r (k + 2) + r (k + 1) = (r (k + 1)) ^ 2 + 1 := by
  unfold r
  rw [W_succ_succ]
  ring

/-- The same identity with the subtraction, once we know `r k <= r k ^ 2`. -/
theorem radix_phi6' (k : ℕ) : r (k + 2) = (r (k + 1)) ^ 2 - r (k + 1) + 1 := by
  have h := radix_phi6 k
  have hle : r (k + 1) ≤ (r (k + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

/-- The ratio recurrence in the form the paper states it. Alias of `radix_phi6'`. -/
theorem ratio_self_generates (k : ℕ) : r (k + 2) = (r (k + 1)) ^ 2 - r (k + 1) + 1 :=
  radix_phi6' k

/-! ### The divisibility tower -/

/-- One step: each weight divides the next. -/
theorem W_dvd_succ (k : ℕ) : W (k + 1) ∣ W (k + 2) := ⟨2 * W (k + 1) + 1, W_succ_succ k⟩

/-- The tower: `W` is a divisibility chain from seat 1 upward. -/
theorem W_dvd_of_le {i j : ℕ} (h1 : 1 ≤ i) (hij : i ≤ j) : W i ∣ W j := by
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · have hin : i ≤ n := by omega
      rcases Nat.exists_eq_add_of_le h1 with ⟨m, hm⟩
      subst hm
      rcases n with _ | n'
      · omega
      · exact (ih hin).trans (W_dvd_succ n')
    · have : i = n + 1 := by omega
      subst this; exact dvd_rfl

/-- The radix at seat `k` divides the weight at seat `k+1`. -/
theorem radix_dvd_W (k : ℕ) : r (k + 1) ∣ W (k + 2) :=
  ⟨W (k + 1), by unfold r; rw [W_succ_succ]; ring⟩

/-! ### LAW A: every prime divides at most one radix

The engine: if `p` divides a weight, then `p` cannot divide that seat's radix, because
the radix is `2 * weight + 1` and so is `1 mod p`. -/

/-- A prime dividing a weight never divides the radix built on that same weight. -/
theorem not_dvd_radix_of_dvd_W {p k : ℕ} (hp : p.Prime) (h : p ∣ W k) : ¬ p ∣ r k := by
  intro hr
  have : p ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left h 2)).mp hr
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- **LAW A.** A prime dividing the radix at seat `i` (with `1 <= i`) divides no later
    radix. Together with symmetry in the index this says: each prime divides at most
    one radix, so the radices are pairwise coprime. -/
theorem radix_unique {p i j : ℕ} (hp : p.Prime) (h1 : 1 ≤ i) (hij : i < j)
    (hi : p ∣ r i) : ¬ p ∣ r j := by
  apply not_dvd_radix_of_dvd_W hp
  -- `p ∣ r i ∣ W (i+1) ∣ W j`
  have hstep : p ∣ W (i + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact hi.trans (radix_dvd_W m)
  exact hstep.trans (W_dvd_of_le (by omega) (by omega))

/-! ### The mod-3 lock, and LAW B -/

/-- `3` divides every weight from seat 3 on: it enters at `r 2 = 111 = 3 * 37` and the
    tower carries it forever. -/
theorem three_dvd_W {k : ℕ} (hk : 3 ≤ k) : 3 ∣ W k := by
  have h3 : (3 : ℕ) ∣ W 3 := by norm_num [W]
  exact h3.trans (W_dvd_of_le (by omega) hk)

/-- Every radix is odd. -/
theorem radix_odd (k : ℕ) : r k % 2 = 1 := by
  unfold r; omega

/-- **LAW B.** For `k >= 3` the radix is `1 mod 6`. -/
theorem radix_one_mod_six {k : ℕ} (hk : 3 ≤ k) : r k % 6 = 1 := by
  obtain ⟨c, hc⟩ := three_dvd_W hk
  have : r k = 6 * c + 1 := by unfold r; omega
  omega

/-- Consequence: for `k >= 3` the radix is never divisible by 2 or by 3. -/
theorem radix_coprime_six {k : ℕ} (hk : 3 ≤ k) : ¬ (2 ∣ r k) ∧ ¬ (3 ∣ r k) := by
  have h := radix_one_mod_six hk
  constructor <;> intro hd <;> omega

end LadderPrimes
