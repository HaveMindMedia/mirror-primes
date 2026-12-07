module

public import Mathlib
public import MirrorPrimesPattern.SeamHands

@[expose] public section

/-!
# The long hand read from the other end (Turaq Rayn-McLean, 12-02-2026)

In N in k parts, the mirror seam i ↦ k - i carries a form S to the form S' = image of S. A filled seam i
and its mirror seam k - i carry terms that add to N + 1: the term of seam i is its place
i (N / k) + (filled seams before i) + 1, the term of seam k - i in S' is (k - i)(N / k) + (filled seams of S
after i) + 1, and the filled seams before and after i are the leftover less one. The mirror form is the
long hand of S read from the other end.

* `seam_mirror_sum` : for a form S of N in k parts and a filled seam i,
                      seamTerm N k S i + seamTerm N k S' (k - i) = N + 1.
-/

namespace SeamMirror

open Finset

/-- The filled seams of the mirror form below k - i are the mirrors of the filled seams of S above i. -/
theorem mirror_below (k i : ℕ) (S : Finset ℕ) (hsub : S ⊆ Ioo 0 k) (hi : i < k) :
    ((S.image (fun j => k - j)).filter (· < k - i)).card = (S.filter (i < ·)).card := by
  have hinj : Set.InjOn (fun j => k - j) (S.filter (i < ·)) := by
    intro a ha b hb hab
    have ha' := Finset.mem_Ioo.1 (hsub (Finset.mem_filter.1 ha).1)
    have hb' := Finset.mem_Ioo.1 (hsub (Finset.mem_filter.1 hb).1)
    simp only at hab; omega
  rw [← card_image_of_injOn hinj]
  congr 1
  ext x
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hlt⟩
    have := Finset.mem_Ioo.1 (hsub hj)
    exact ⟨j, ⟨hj, by omega⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hij⟩, rfl⟩
    have := Finset.mem_Ioo.1 (hsub hj)
    exact ⟨⟨j, hj, rfl⟩, by omega⟩

/-- The filled seams before i and after i are all the filled seams but i. -/
theorem before_after (S : Finset ℕ) (i : ℕ) (hi : i ∈ S) :
    (S.filter (· < i)).card + (S.filter (i < ·)).card + 1 = S.card := by
  have h1 : S.filter (· < i) ∪ S.filter (i < ·) ∪ {i} = S := by
    ext x; simp only [mem_union, mem_filter, mem_singleton]
    constructor
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | rfl) <;> assumption
    · intro hx; rcases lt_trichotomy x i with h | rfl | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨hx, h⟩)
  have hd1 : Disjoint (S.filter (· < i)) (S.filter (i < ·)) := by
    rw [disjoint_filter]; intro x _ h1 h2; omega
  have hd2 : Disjoint (S.filter (· < i) ∪ S.filter (i < ·)) {i} := by
    rw [disjoint_singleton_right]; simp
  conv_rhs => rw [← h1]
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton]

/-- THE LONG HAND READ FROM THE OTHER END: for a form S of N in k parts and a filled seam i, the term of
seam i in S and the term of the mirror seam k - i in the mirror form add to N + 1. -/
theorem seam_mirror_sum (N k : ℕ) (S : Finset ℕ) (hS : IsForm N k S) (i : ℕ) (hi : i ∈ S) :
    seamTerm N k S i + seamTerm N k (S.image (fun j => k - j)) (k - i) = N + 1 := by
  obtain ⟨hsub, hcard⟩ := hS
  have hik := Finset.mem_Ioo.1 (hsub hi)
  have hmem : k - i ∈ S.image (fun j => k - j) := mem_image_of_mem _ hi
  unfold seamTerm
  simp only [hi, hmem, ↓reduceIte]
  rw [mirror_below k i S hsub hik.2]
  have hba := before_after S i hi
  unfold leftover at hcard
  have hdm := Nat.div_add_mod N k
  have hle : k * (N / k) ≤ N := Nat.mul_div_le N k
  have hki : i * (N / k) + (k - i) * (N / k) = k * (N / k) := by
    rw [← add_mul, Nat.add_sub_cancel' hik.2.le]
  omega

/-! Example: 10 in thirds, S = {1} (form 3,4,3,0,3): mirror form {2}; seam 1 reads 4, seam 2 of the mirror
reads 7, and 4 + 7 = 11. -/
example : seamTerm 10 3 {1} 1 + seamTerm 10 3 (({1} : Finset ℕ).image (fun j => 3 - j)) 2 = 11 := by decide

end SeamMirror

#print axioms SeamMirror.seam_mirror_sum
