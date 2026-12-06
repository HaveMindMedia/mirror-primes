/-
  BEATING CERTIFICATES, machine-checked.
  Turaq Rayn-McLean (Jason Weldon Ray) -- Epoch Geometry [1 = -1] -- 12-05-2026

  The paper gives 19 as a witness that being 1 mod 6 does not force a prime into the ladder,
  and argues it by exhibiting the pulse's visited set. That argument is a CERTIFICATE: a finite
  set of residues holding the first pulse value, closed under the pulse step, and omitting zero.

  Here the certificate principle is proved once, and then discharged by decision for 19 and for
  four further primes that are 1 mod 6. This replaces the paper's computational witness with a
  machine-checked one, and gives a reusable method: to prove any q beats, exhibit its visited set.
-/
import LadderPrimes

namespace LadderWitness

open LadderPrimes

/-- The recurrence, pushed into `ZMod q`. -/
theorem W_cast_step (q : ℕ) (k : ℕ) :
    ((W (k + 2) : ℕ) : ZMod q)
      = ((W (k + 1) : ℕ) : ZMod q) * (2 * ((W (k + 1) : ℕ) : ZMod q) + 1) := by
  rw [W_succ_succ]; push_cast; ring

/-- **THE CERTIFICATE PRINCIPLE.** If a finite set of residues contains the first pulse value,
    is closed under the pulse step, and omits zero, then `q` divides no weight from seat 1 on.

    The hypotheses are decidable for any concrete `q`, so this turns "the pulse beats" into a
    finite check. -/
theorem beats_of_invariant {q : ℕ} (S : Finset (ZMod q))
    (hmem : ((W 1 : ℕ) : ZMod q) ∈ S)
    (hclosed : ∀ x ∈ S, x * (2 * x + 1) ∈ S)
    (hzero : (0 : ZMod q) ∉ S) :
    ∀ k : ℕ, 1 ≤ k → ((W k : ℕ) : ZMod q) ≠ 0 := by
  have key : ∀ k : ℕ, 1 ≤ k → ((W k : ℕ) : ZMod q) ∈ S := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; exact hmem
      · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
        rw [W_cast_step]
        exact hclosed _ (ih (by omega))
  intro k hk h0
  exact hzero (h0 ▸ key k hk)

/-- Packaged for a prime `q`: from a certificate, `q` divides no weight at all. -/
theorem no_dvd_of_invariant {q : ℕ} (hq : 1 < q) (S : Finset (ZMod q))
    (hmem : ((W 1 : ℕ) : ZMod q) ∈ S)
    (hclosed : ∀ x ∈ S, x * (2 * x + 1) ∈ S)
    (hzero : (0 : ZMod q) ∉ S) :
    ∀ k : ℕ, ¬ (q ∣ W k) := by
  intro k hdvd
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp [W] at hdvd
    omega
  · exact beats_of_invariant S hmem hclosed hzero k hk
      ((CharP.cast_eq_zero_iff (ZMod q) q (W k)).mpr hdvd)

/-! ### The witnesses

Each is discharged by `decide` on the stated visited set. Note every one of these primes is
`1 mod 6`, so each is a counterexample to the converse of the paper's supply corollary. -/

/-- `19` beats. Its visited set is `{1,2,3,5,6,10,17}`. -/
theorem nineteen_beats : ∀ k : ℕ, ¬ (19 ∣ W k) :=
  no_dvd_of_invariant (by norm_num) ({1, 2, 3, 5, 6, 10, 17} : Finset (ZMod 19))
    (by decide) (by decide) (by decide)

/-- `31` beats. Visited set `{1,3,4,5,6,16,21,24,29}`. -/
theorem thirtyone_beats : ∀ k : ℕ, ¬ (31 ∣ W k) :=
  no_dvd_of_invariant (by norm_num) ({1, 3, 4, 5, 6, 16, 21, 24, 29} : Finset (ZMod 31))
    (by decide) (by decide) (by decide)

/-- `61` beats, and its pulse is a two-cycle: `5 -> 55 -> 5`. The smallest certificate here. -/
theorem sixtyone_beats : ∀ k : ℕ, ¬ (61 ∣ W k) :=
  no_dvd_of_invariant (by norm_num) ({5, 55} : Finset (ZMod 61))
    (by decide) (by decide) (by decide)

/-- `67` beats. -/
theorem sixtyseven_beats : ∀ k : ℕ, ¬ (67 ∣ W k) :=
  no_dvd_of_invariant (by norm_num) ({2, 5, 8, 9, 10, 28, 37, 55} : Finset (ZMod 67))
    (by decide) (by decide) (by decide)

/-- `73` beats. -/
theorem seventythree_beats : ∀ k : ℕ, ¬ (73 ∣ W k) :=
  no_dvd_of_invariant (by norm_num) ({5, 8, 12, 44, 46, 47, 55, 63} : Finset (ZMod 73))
    (by decide) (by decide) (by decide)

/-- `19` is `1 mod 6` and beats, so the supply corollary's converse is false. -/
theorem converse_fails : (19 % 6 = 1) ∧ (∀ k : ℕ, ¬ (19 ∣ W k)) :=
  ⟨by norm_num, nineteen_beats⟩

end LadderWitness
