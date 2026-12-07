module

public import Mathlib
public import MirrorPrimesPattern.LongHand

@[expose] public section

/-!
# Hands in the seam long hand (Turaq Rayn-McLean; Seams, Hands and the Compound Skew, section 2)

Seat i of N in k parts mirrors seat k - i. A form mirrors itself when its filled seams are carried onto
themselves by i ↦ k - i. A split forces a hand when no form of it mirrors itself, so it can only exist as a
left and right pair.

* `hand_law`  : N in k parts forces a hand exactly when k is odd and the leftover is odd.
* `step_law`  : for odd N >= 5, H(N) - H(N - 2) = (clean splits of the even seat N - 1) - (clean splits
                of N), where H(N) counts the odd k (3 <= k < N) for which N in k parts forces a hand, and
                the clean splits of n are counted over odd k with 3 <= k < n.
-/

/-- A form of N in k parts that is its own mirror: its filled seams are carried onto themselves by
seam i ↦ seam k - i. -/
def SelfMirror (N k : ℕ) : Prop :=
  ∃ S : Finset ℕ, IsForm N k S ∧ S.image (fun i => k - i) = S

/-- N in k parts forces a hand: no form of it is its own mirror. -/
def ForcedHand (N k : ℕ) : Prop := ¬ SelfMirror N k

open Classical in
/-- H(N): the number of odd k with 3 <= k < N for which N in k parts forces a hand. -/
noncomputable def handCount (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun k => 3 ≤ k ∧ k % 2 = 1 ∧ ForcedHand N k)).card

open Classical in
/-- The clean splits of n over odd k with 3 <= k < n. -/
noncomputable def cleanCount (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun k => 3 ≤ k ∧ k % 2 = 1 ∧ CleanSplit n k)).card

namespace SeamHands

theorem image_eq_of_closed (k : ℕ) (S : Finset ℕ) (hsub : S ⊆ Finset.Ioo 0 k)
    (hcl : ∀ x ∈ S, k - x ∈ S) : S.image (fun i => k - i) = S := by
  have hlt : ∀ x ∈ S, 0 < x ∧ x < k := fun x hx => by
    have := hsub hx; rw [Finset.mem_Ioo] at this; exact this
  have h1 : S.image (fun i => k - i) ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact hcl x hx
  apply Finset.eq_of_subset_of_card_le h1
  rw [Finset.card_image_of_injOn]
  intro x hx y hy hxy
  have := hlt x hx; have := hlt y hy
  simp only at hxy; omega

/-- A self-mirror set of seams has an even number of seams when k is odd: no seam is its own mirror. -/
theorem even_card_of_closed (k : ℕ) (hk : k % 2 = 1) :
    ∀ n, ∀ S : Finset ℕ, S.card = n → S ⊆ Finset.Ioo 0 k → (∀ x ∈ S, k - x ∈ S) → n % 2 = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hc hsub hcl
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp at hc; omega
    have hik : 0 < i ∧ i < k := by have := hsub hi; rwa [Finset.mem_Ioo] at this
    have hi' : k - i ∈ S := hcl i hi
    have hne : k - i ≠ i := by omega
    have hmem : k - i ∈ S.erase i := Finset.mem_erase.2 ⟨hne, hi'⟩
    have hc1 : (S.erase i).card = n - 1 := by rw [Finset.card_erase_of_mem hi, hc]
    have hc2 : ((S.erase i).erase (k - i)).card = n - 2 := by
      rw [Finset.card_erase_of_mem hmem, hc1]; omega
    have hpos : 0 < (S.erase i).card := Finset.card_pos.2 ⟨_, hmem⟩
    have := ih (n - 2) (by omega) ((S.erase i).erase (k - i)) hc2
      (fun x hx => hsub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      (fun x hx => by
        obtain ⟨hx1, hx2⟩ := Finset.mem_erase.1 hx
        obtain ⟨hx3, hx4⟩ := Finset.mem_erase.1 hx2
        have hxk : 0 < x ∧ x < k := by have := hsub hx4; rwa [Finset.mem_Ioo] at this
        refine Finset.mem_erase.2 ⟨by omega, Finset.mem_erase.2 ⟨by omega, hcl x hx4⟩⟩)
    omega

/-- When k is even or the leftover L is even (L < k), some set of L seams is its own mirror. -/
theorem exists_closed (k L : ℕ) (hL : L < k) (h : k % 2 = 0 ∨ L % 2 = 0) :
    ∃ S : Finset ℕ, S ⊆ Finset.Ioo 0 k ∧ S.card = L ∧ ∀ x ∈ S, k - x ∈ S := by
  set t := L / 2
  have hdisj : Disjoint (Finset.Icc 1 t) (Finset.Icc (k - t) (k - 1)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    rw [Finset.mem_Icc] at hx hx'; omega
  have hcard : (Finset.Icc 1 t ∪ Finset.Icc (k - t) (k - 1)).card = 2 * t := by
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc, Nat.card_Icc]; omega
  have hsub : Finset.Icc 1 t ∪ Finset.Icc (k - t) (k - 1) ⊆ Finset.Ioo 0 k := by
    intro x hx; rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hx
    rw [Finset.mem_Ioo]; omega
  have hcl : ∀ x ∈ Finset.Icc 1 t ∪ Finset.Icc (k - t) (k - 1),
      k - x ∈ Finset.Icc 1 t ∪ Finset.Icc (k - t) (k - 1) := by
    intro x hx; rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hx ⊢; omega
  rcases Nat.even_or_odd L with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨_, hsub, by rw [hcard]; omega, hcl⟩
  · have hk : k % 2 = 0 := by omega
    have hnot : k / 2 ∉ Finset.Icc 1 t ∪ Finset.Icc (k - t) (k - 1) := by
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
    refine ⟨insert (k / 2) (Finset.Icc 1 t ∪ Finset.Icc (k - t) (k - 1)), ?_, ?_, ?_⟩
    · intro x hx; rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rw [Finset.mem_Ioo]; omega
      · exact hsub hx
    · rw [Finset.card_insert_of_notMem hnot, hcard]; omega
    · intro x hx; rw [Finset.mem_insert] at hx ⊢
      rcases hx with rfl | hx
      · left; omega
      · right; exact hcl x hx

/-- THE HAND LAW: N in k parts forces a hand exactly when k is odd and the leftover is odd. -/
theorem hand_law (N k : ℕ) (hk : 1 ≤ k) :
    ForcedHand N k ↔ (k % 2 = 1 ∧ leftover N k % 2 = 1) := by
  have hL : N % k < k := Nat.mod_lt _ (by omega)
  unfold ForcedHand SelfMirror IsForm
  rw [LongHand.leftover_eq]
  constructor
  · intro hno
    by_contra hc
    obtain ⟨S, hsub, hcard, hcl⟩ := exists_closed k (N % k) hL (by omega)
    exact hno ⟨S, ⟨hsub, hcard⟩, image_eq_of_closed k S hsub hcl⟩
  · rintro ⟨hko, hLo⟩ ⟨S, ⟨hsub, hcard⟩, himg⟩
    have hcl : ∀ x ∈ S, k - x ∈ S := fun x hx => by
      rw [← himg]; exact Finset.mem_image_of_mem _ hx
    have := even_card_of_closed k hko _ S rfl hsub hcl
    rw [hcard] at this
    omega

/-! ## The step law -/

theorem mod_eq (k q a : ℕ) (ha : a < k) : (k * q + a) % k = a := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

/-- One odd k, read at M, M + 1 and M + 2. -/
theorem point (M k : ℕ) (hk3 : 3 ≤ k) (hko : k % 2 = 1) :
    ((if (M + 2) % k % 2 = 1 then 1 else 0) + (if k ∣ M + 2 then 1 else 0) : ℕ) =
      (if M % k % 2 = 1 then 1 else 0) + (if k ∣ M + 1 then 1 else 0) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < k ∧ M = k * q + r :=
    ⟨M / k, M % k, Nat.mod_lt _ (by omega), (Nat.div_add_mod M k).symm⟩
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [mod_eq k q r hr]
  rcases (by omega : r + 3 ≤ k ∨ r + 2 = k ∨ r + 1 = k) with h | h | h
  · rw [show k * q + r + 2 = k * q + (r + 2) by ring, show k * q + r + 1 = k * q + (r + 1) by ring,
      mod_eq k q (r + 2) (by omega), mod_eq k q (r + 1) (by omega)]
    have e : (r + 2) % 2 = r % 2 := by omega
    simp only [e, show r + 2 ≠ 0 by omega, show r + 1 ≠ 0 by omega, if_false]
  · subst h
    rw [show (r + 2) * q + r + 2 = (r + 2) * (q + 1) + 0 by ring,
      show (r + 2) * q + r + 1 = (r + 2) * q + (r + 1) by ring,
      mod_eq _ _ 0 (by omega), mod_eq _ _ (r + 1) (by omega)]
    split_ifs <;> omega
  · subst h
    rw [show (r + 1) * q + r + 2 = (r + 1) * (q + 1) + 1 by ring,
      show (r + 1) * q + r + 1 = (r + 1) * (q + 1) + 0 by ring,
      mod_eq _ _ 1 (by omega), mod_eq _ _ 0 (by omega)]
    have e : r % 2 = 0 := by omega
    simp [e]

theorem handCount_eq (N : ℕ) : handCount N =
    ((Finset.range N).filter (fun k => 3 ≤ k ∧ k % 2 = 1 ∧ N % k % 2 = 1)).card := by
  classical
  unfold handCount
  congr 1
  apply Finset.filter_congr
  intro k _
  constructor
  · rintro ⟨h3, ho, hf⟩
    exact ⟨h3, ho, by have := (hand_law N k (by omega)).1 hf; rw [LongHand.leftover_eq] at this; exact this.2⟩
  · rintro ⟨h3, ho, hm⟩
    exact ⟨h3, ho, (hand_law N k (by omega)).2 ⟨ho, by rw [LongHand.leftover_eq]; exact hm⟩⟩

theorem cleanCount_eq (n : ℕ) : cleanCount n =
    ((Finset.range n).filter (fun k => 3 ≤ k ∧ k % 2 = 1 ∧ k ∣ n)).card := by
  classical
  unfold cleanCount
  congr 1
  apply Finset.filter_congr
  intro k _
  rw [LongHand.clean_iff_dvd]

/-- The step law in natural numbers, with M = N - 2. -/
theorem step_nat (M : ℕ) (h3 : 3 ≤ M) (hodd : M % 2 = 1) :
    handCount (M + 2) + cleanCount (M + 2) = handCount M + cleanCount (M + 1) := by
  rw [handCount_eq, handCount_eq, cleanCount_eq, cleanCount_eq]
  simp only [Finset.card_filter]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (n := M + 1),
    Finset.sum_range_succ (n := M), Finset.sum_range_succ (n := M)]
  have hM2 : (M + 2) % M = 2 := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hdM2 : ¬ M ∣ M + 2 := by
    intro hd; have := (Nat.dvd_add_right (dvd_refl M)).1 hd
    have := Nat.le_of_dvd (by norm_num) this; omega
  have hdM1 : ¬ M ∣ M + 1 := by
    intro hd; have := (Nat.dvd_add_right (dvd_refl M)).1 hd
    have := Nat.le_of_dvd (by norm_num) this; omega
  rw [if_neg (by rw [hM2]; omega), if_neg (by omega), if_neg (by tauto), if_neg (by omega),
    if_neg (by tauto)]
  have key : ∑ k ∈ Finset.range M,
      ((if 3 ≤ k ∧ k % 2 = 1 ∧ (M + 2) % k % 2 = 1 then 1 else 0) +
        (if 3 ≤ k ∧ k % 2 = 1 ∧ k ∣ M + 2 then 1 else 0)) =
      ∑ k ∈ Finset.range M,
      ((if 3 ≤ k ∧ k % 2 = 1 ∧ M % k % 2 = 1 then 1 else 0) +
        (if 3 ≤ k ∧ k % 2 = 1 ∧ k ∣ M + 1 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : 3 ≤ k ∧ k % 2 = 1
    · simp only [hk, true_and]
      exact point M k hk.1 hk.2
    · have h1 : ¬ (3 ≤ k ∧ k % 2 = 1 ∧ (M + 2) % k % 2 = 1) := fun h => hk ⟨h.1, h.2.1⟩
      have h2 : ¬ (3 ≤ k ∧ k % 2 = 1 ∧ k ∣ M + 2) := fun h => hk ⟨h.1, h.2.1⟩
      have h3 : ¬ (3 ≤ k ∧ k % 2 = 1 ∧ M % k % 2 = 1) := fun h => hk ⟨h.1, h.2.1⟩
      have h4 : ¬ (3 ≤ k ∧ k % 2 = 1 ∧ k ∣ M + 1) := fun h => hk ⟨h.1, h.2.1⟩
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at key
  omega

/-- THE STEP LAW: for odd N >= 5, H(N) - H(N - 2) = (clean splits of the even seat N - 1) - (clean
splits of N). -/
theorem step_law (N : ℕ) (h5 : 5 ≤ N) (hodd : N % 2 = 1) :
    (handCount N : ℤ) - handCount (N - 2) = cleanCount (N - 1) - cleanCount N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have := step_nat M (by omega) (by omega)
  rw [show M + 2 - 2 = M by omega, show M + 2 - 1 = M + 1 by omega]
  omega

/-! Small checks: H(11) = 1 (only 11 in 5 parts forces a hand), H(9) = 0, clean splits of 15 are 3, 5. -/
example : handCount 11 = 1 := by rw [handCount_eq]; decide
example : handCount 9 = 0 := by rw [handCount_eq]; decide
example : cleanCount 15 = 2 := by rw [cleanCount_eq]; decide

end SeamHands

#print axioms SeamHands.hand_law
#print axioms SeamHands.step_law
