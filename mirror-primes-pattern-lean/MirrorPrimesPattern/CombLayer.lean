module

public import Mathlib

@[expose] public section

/-!
# The comb layers of the gap pattern (Turaq Rayn-McLean, drum layers, 11-30-2026)

His words: "lets work on naming the gaps pattern exactly, and how to make a series of formulas for that,
it wont be one".

A drum set is a finite set `P` of distinct primes (the pins). Pin `q` shuts the seats `n` with
`n = 0 (mod q)`; a seat is open when no pin shuts it. One full drum turn is `n = 0, 1, ..., M - 1`
with `M = prod_{q in P} q`. For a finite set `H` of integer offsets, `nu_q(H)` is the number of
distinct landings of `H` mod `q`.

* `k_seat_layer`  : `#{x in turn : x + h open for every h in H} = prod_q (q - nu_q(H))`.
* `pair_layer`    : `#{n in turn : n open and n + g open} = prod_q (q - w_q(g))`,
                    `w_q(g) = 1` if `q | g`, else `2`.
* `gap_layer`     : over one turn, `sum_x R_g(x) = a^2 * sum_{T subset {1..g-1}} (-a)^|T| *
                    prod_q (q - nu_q({0, g} U T))`, where
                    `R_g(x) = a open(x) * a open(x+g) * prod_{0<j<g} (1 - a open(x+j))`.

The proof reads one turn block by block: a seat of the turn is the same as its pair of landings
(landing on pin `p`, landing on the rest of the drum), so the open count of a turn is the product of
the open counts of the blocks (`block_count`).
-/

namespace CombLayer

/-- A seat `z` (any integer) is open for the drum set `P` when no pin shuts it. -/
def seatOpen (P : Finset ℕ) (z : ℤ) : Prop := ∀ q ∈ P, ¬ (q : ℤ) ∣ z

instance (P : Finset ℕ) : DecidablePred (seatOpen P) := fun z => by
  unfold seatOpen; infer_instance

/-- `nu_q(H)`: the number of distinct landings of the offsets `H` mod `q`. -/
def nu (q : ℕ) (H : Finset ℤ) : ℕ := (H.image (fun h : ℤ => ((h : ℤ) : ZMod q))).card

/-- `w_q(g)`: 1 if `q | g`, else 2. -/
def w (q : ℕ) (g : ℤ) : ℕ := if (q : ℤ) ∣ g then 1 else 2

/-- The open indicator: 1 on an open seat, 0 on a shut one. -/
def openInd (P : Finset ℕ) (z : ℤ) : ℚ := if seatOpen P z then 1 else 0

/-- A landing never has more seats than the pin: `nu_q(H) <= q` (so `q - nu_q(H)` is exact). -/
theorem nu_le (q : ℕ) [NeZero q] (H : Finset ℤ) : nu q H ≤ q := by
  unfold nu
  calc _ ≤ Fintype.card (ZMod q) := Finset.card_le_univ _
    _ = q := ZMod.card q

/-- Shifting a seat by a full block does not change whether a divisor of the block shuts it. -/
theorem dvd_shift_mod {d m : ℕ} (hd : d ∣ m) (x : ℕ) (h : ℤ) :
    (d : ℤ) ∣ (x : ℤ) + h ↔ (d : ℤ) ∣ ((x % m : ℕ) : ℤ) + h := by
  have hx : (x : ℤ) = ((x % m : ℕ) : ℤ) + (m : ℤ) * ((x / m : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div x m).symm
  rw [hx, show ((x % m : ℕ) : ℤ) + (m : ℤ) * ((x / m : ℕ) : ℤ) + h
      = (((x % m : ℕ) : ℤ) + h) + (m : ℤ) * ((x / m : ℕ) : ℤ) by ring]
  exact dvd_add_left (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hd) _)

/-- The block-by-block count: for coprime blocks `m`, `n` and readings `A` (fixed by the landing
mod `m`) and `B` (fixed by the landing mod `n`), the seats of one `m * n` turn where both hold number
exactly (seats of the `m` block where `A` holds) times (seats of the `n` block where `B` holds). -/
theorem block_count (m n : ℕ) (hmn : m.Coprime n) (A B : ℕ → Prop) [DecidablePred A]
    [DecidablePred B] (hA : ∀ x, A x ↔ A (x % m)) (hB : ∀ x, B x ↔ B (x % n)) :
    ((Finset.range (m * n)).filter (fun x => A x ∧ B x)).card
      = ((Finset.range m).filter A).card * ((Finset.range n).filter B).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => (x % m, x % n)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    have hm : m ≠ 0 := by rintro rfl; simp at hx
    have hn : n ≠ 0 := by rintro rfl; simp at hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hm), (hA x).mp hx.2.1⟩,
      ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hn), (hB x).mp hx.2.2⟩⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have hmod : x ≡ y [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp ⟨hxy.1, hxy.2⟩
    unfold Nat.ModEq at hmod
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hmod
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hab
    obtain ⟨⟨ha, hAa⟩, hb, hBb⟩ := hab
    have hm : m ≠ 0 := by omega
    have hn : n ≠ 0 := by omega
    let k := Nat.chineseRemainder hmn a b
    have hk1 : (k : ℕ) % m = a := by
      have := k.prop.1; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt ha]
    have hk2 : (k : ℕ) % n = b := by
      have := k.prop.2; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hb]
    refine ⟨k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.chineseRemainder_lt_mul hmn a b hm hn, (hA k).mpr (by rw [hk1]; exact hAa),
        (hB k).mpr (by rw [hk2]; exact hBb)⟩
    · simp only [Prod.mk.injEq]; exact ⟨hk1, hk2⟩

/-- One pin `q` on its own block: the seats `x < q` with `x + h` open for every `h in H` number
`q - nu_q(H)` (the pin shuts exactly the `nu_q(H)` landings `-h mod q`). -/
theorem one_pin_count (q : ℕ) [NeZero q] (H : Finset ℤ) :
    ((Finset.range q).filter (fun x : ℕ => ∀ h ∈ H, ¬ (q : ℤ) ∣ (x : ℤ) + h)).card = q - nu q H := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range q)
    (fun x : ℕ => ∀ h ∈ H, ¬ (q : ℤ) ∣ (x : ℤ) + h)
  rw [Finset.card_range] at hsplit
  have hbad : ((Finset.range q).filter (fun x : ℕ => ¬ ∀ h ∈ H, ¬ (q : ℤ) ∣ (x : ℤ) + h)).card
      = nu q H := by
    unfold nu
    refine Finset.card_bij (fun (x : ℕ) _ => -((x : ℕ) : ZMod q)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      push Not at hx
      obtain ⟨h, hH, hd⟩ := hx.2
      simp only [Finset.mem_image]
      refine ⟨h, hH, ?_⟩
      have : (((x : ℤ) + h : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd
      push_cast at this
      linear_combination this
    · intro x hx y hy hxy
      simp only [Finset.mem_filter, Finset.mem_range] at hx hy
      have h1 : ((x : ℕ) : ZMod q) = ((y : ℕ) : ZMod q) := neg_injective hxy
      have := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx.1,
        Nat.mod_eq_of_lt hy.1] at this
    · intro z hz
      simp only [Finset.mem_image] at hz
      obtain ⟨h, hH, rfl⟩ := hz
      refine ⟨(-(h : ZMod q)).val, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨ZMod.val_lt _, ?_⟩
        push Not
        refine ⟨h, hH, (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_⟩
        push_cast
        rw [ZMod.natCast_zmod_val]
        ring
      · simp only [ZMod.natCast_zmod_val, neg_neg]
  omega

/-- **k-seat layer.** For a drum set `P` of distinct primes with turn `M = prod q` and any finite set
`H` of integer offsets, the seats `x` of one turn with `x + h` open for every `h in H` number
`prod_{q in P} (q - nu_q(H))`. -/
theorem k_seat_layer (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (H : Finset ℤ) :
    ((Finset.range (∏ q ∈ P, q)).filter (fun x : ℕ => ∀ h ∈ H, seatOpen P ((x : ℤ) + h))).card
      = ∏ q ∈ P, (q - nu q H) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp [seatOpen]
  | @insert p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have : NeZero p := ⟨hp.ne_zero⟩
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hs q hq)).mpr (fun he => hps (he ▸ hq))
    rw [Finset.prod_insert hps, Finset.prod_insert hps, ← ih hs, ← one_pin_count p H]
    have hfilt : (Finset.range (p * ∏ q ∈ s, q)).filter
        (fun x : ℕ => ∀ h ∈ H, seatOpen (insert p s) ((x : ℤ) + h))
        = (Finset.range (p * ∏ q ∈ s, q)).filter
        (fun x : ℕ => (∀ h ∈ H, ¬ (p : ℤ) ∣ (x : ℤ) + h) ∧ (∀ h ∈ H, seatOpen s ((x : ℤ) + h))) := by
      apply Finset.filter_congr
      intro x _
      simp only [seatOpen, Finset.forall_mem_insert]
      constructor
      · intro hx; exact ⟨fun h hh => (hx h hh).1, fun h hh => (hx h hh).2⟩
      · intro hx h hh; exact ⟨hx.1 h hh, hx.2 h hh⟩
    rw [hfilt]
    apply block_count p (∏ q ∈ s, q) hcop
    · intro x
      exact forall₂_congr fun h _ => not_congr (dvd_shift_mod dvd_rfl x h)
    · intro x
      refine forall₂_congr fun h _ => forall₂_congr fun q hq => not_congr ?_
      exact dvd_shift_mod (Finset.dvd_prod_of_mem (fun i : ℕ => i) hq) x h

/-- `nu_q({0, g}) = w_q(g)`. -/
theorem nu_pair (q : ℕ) (g : ℤ) : nu q {0, g} = w q g := by
  classical
  unfold nu w
  rw [Finset.image_insert, Finset.image_singleton, Int.cast_zero]
  by_cases hg : (q : ℤ) ∣ g
  · have : ((g : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hg
    simp [this, hg]
  · have : ((g : ℤ) : ZMod q) ≠ 0 := fun h0 => hg ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0)
    rw [Finset.card_insert_of_notMem (by simpa [eq_comm] using this)]
    simp [hg]

/-- **Pair layer.** For every drum set `P` of distinct primes and every integer gap `g`, the seats
`n` of one turn with `n` open and `n + g` open number `prod_{q in P} (q - w_q(g))`. -/
theorem pair_layer (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (g : ℤ) :
    ((Finset.range (∏ q ∈ P, q)).filter
      (fun n : ℕ => seatOpen P (n : ℤ) ∧ seatOpen P ((n : ℤ) + g))).card
      = ∏ q ∈ P, (q - w q g) := by
  classical
  have := k_seat_layer P hP {0, g}
  simp only [nu_pair] at this
  rw [← this]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp

/-- The gap reading at seat `x`: `x` marked, `x + g` marked, every seat strictly between unmarked,
each open seat marked at rate `a`. -/
def gapReading (P : Finset ℕ) (a : ℚ) (g : ℤ) (x : ℤ) : ℚ :=
  a * openInd P x * (a * openInd P (x + g)) * ∏ j ∈ Finset.Ioo (0 : ℤ) g, (1 - a * openInd P (x + j))

/-- **Gap layer (between-stretch layer).** For every drum set `P` of distinct primes, every gap `g`
and every rate `a`, the gap reading summed over one turn is
`a^2 * sum_{T subset {1..g-1}} (-a)^|T| * prod_{q in P} (q - nu_q({0, g} U T))`. -/
theorem gap_layer (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (g : ℤ) (a : ℚ) :
    ∑ x ∈ Finset.range (∏ q ∈ P, q), gapReading P a g (x : ℤ)
      = a ^ 2 * ∑ T ∈ (Finset.Ioo (0 : ℤ) g).powerset,
          (-a) ^ T.card * ∏ q ∈ P, ((q : ℚ) - (nu q (insert 0 (insert g T)) : ℚ)) := by
  classical
  -- each layer count, read in ℚ
  have hlayer : ∀ T : Finset ℤ,
      (∑ x ∈ Finset.range (∏ q ∈ P, q),
        (if ∀ h ∈ insert 0 (insert g T), seatOpen P ((x : ℤ) + h) then (1 : ℚ) else 0))
      = ∏ q ∈ P, ((q : ℚ) - (nu q (insert 0 (insert g T)) : ℚ)) := by
    intro T
    rw [Finset.sum_boole, k_seat_layer P hP, Nat.cast_prod]
    refine Finset.prod_congr rfl fun q hq => ?_
    have : NeZero q := ⟨(hP q hq).ne_zero⟩
    rw [Nat.cast_sub (nu_le q _)]
  -- open out the between-stretch product over the subsets T
  have hexp : ∀ x : ℤ, gapReading P a g x
      = a ^ 2 * ∑ T ∈ (Finset.Ioo (0 : ℤ) g).powerset,
          (-a) ^ T.card * (if ∀ h ∈ insert 0 (insert g T), seatOpen P (x + h) then 1 else 0) := by
    intro x
    unfold gapReading
    have hprod : ∏ j ∈ Finset.Ioo (0 : ℤ) g, (1 - a * openInd P (x + j))
        = ∑ T ∈ (Finset.Ioo (0 : ℤ) g).powerset,
            (-a) ^ T.card * (if ∀ j ∈ T, seatOpen P (x + j) then 1 else 0) := by
      have := Finset.prod_add (fun j => -a * openInd P (x + j)) (fun _ => (1 : ℚ))
        (Finset.Ioo (0 : ℤ) g)
      rw [show (∏ j ∈ Finset.Ioo (0 : ℤ) g, (1 - a * openInd P (x + j)))
          = ∏ j ∈ Finset.Ioo (0 : ℤ) g, (-a * openInd P (x + j) + 1) from
          Finset.prod_congr rfl fun j _ => by ring, this]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
      unfold openInd
      rw [Finset.prod_boole]
    rw [hprod, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold openInd
    have hiff : (∀ h ∈ insert 0 (insert g T), seatOpen P (x + h))
        ↔ seatOpen P x ∧ seatOpen P (x + g) ∧ ∀ j ∈ T, seatOpen P (x + j) := by
      simp
    rw [if_congr hiff rfl rfl]
    split_ifs <;> first | ring1 | (exfalso; tauto)
  simp_rw [hexp]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.mul_sum, hlayer T]

end CombLayer

#print axioms CombLayer.block_count
#print axioms CombLayer.k_seat_layer
#print axioms CombLayer.pair_layer
#print axioms CombLayer.gap_layer
