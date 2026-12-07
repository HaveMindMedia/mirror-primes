module

public import Mathlib
public import MirrorPrimesPattern.CombLayer
public import MirrorPrimesPattern.RuleHierarchy

@[expose] public section

/-!
# The hand-off share over every stack (Turaq Rayn-McLean, 12-02-2026)

A stack is a finite set `S` of primes `p >= 5` together with one further prime `r >= 5` outside `S`.
Its full turn is `6 * M * r` with `M = prod_{p in S} p`. An off class of the turn is a seat `c` of the
turn coprime to `6 * M * r`; its facing is `c mod 6`, which is `1` or `5`. The hand-off moves `c` to
`handOff c = c + 4` on facing `1` and to `c + 2` on facing `5`.

* `stack_share` : over one full turn, the off classes whose hand-off seat is shut by no pin of `S`
  number `2 (r - 1) prod_{p in S} (p - 2)`, and those among them whose hand-off seat is an `r`-seat
  number `2 prod_{p in S} (p - 2)`.
* `stack_share_ratio` : the `r` rule therefore takes exactly `1 / (r - 1)` of what the stack `S`
  leaves open.

The proof reads the turn block by block (`CombLayer.block_count`): the block `6` fixes the facing,
the block `M` is a two-seat layer with offsets `{0, d}` (`CombLayer.k_seat_layer`, `CombLayer.nu_pair`),
and the block `r` leaves `r - 1` seats off `r`, of which exactly one hands off onto an `r`-seat.
The instances `ExactLaws.stack_seven` (turn 210) and `ExactLaws.stack_eleven` (turn 2310) are
recovered as `stack_seven_general` and `stack_eleven_general`.
-/

namespace HandOffShare

open CombLayer RuleHierarchy

/-- A pin dividing the block reads a seat and its landing in the block alike. -/
theorem dvd_shift_nat {q m : ℕ} (hq : q ∣ m) (x d : ℕ) : q ∣ x + d ↔ q ∣ x % m + d := by
  have e : x + d = m * (x / m) + (x % m + d) := by have := Nat.div_add_mod x m; omega
  rw [e, Nat.dvd_add_right (dvd_mul_of_dvd_left hq _)]

/-- The off classes of a stacked turn: off 2 and 3 (facing 1 or 5), off every pin of `S`, off `r`. -/
theorem coprime_stack_iff (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (r : ℕ) (hr : r.Prime)
    (c : ℕ) :
    Nat.Coprime c (6 * (∏ p ∈ S, p) * r) ↔
      (c % 6 = 1 ∨ c % 6 = 5) ∧ (∀ p ∈ S, ¬ p ∣ c) ∧ ¬ r ∣ c := by
  have hp : ∀ p, p.Prime → (Nat.Coprime c p ↔ ¬ p ∣ c) :=
    fun p hp => Nat.coprime_comm.trans hp.coprime_iff_not_dvd
  have h6 : Nat.Coprime c 6 ↔ c % 6 = 1 ∨ c % 6 = 5 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.coprime_mul_iff_right, hp 2 Nat.prime_two,
      hp 3 Nat.prime_three, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    omega
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_prod_right_iff, h6,
    hp r hr]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun p hp' => (hp p (hS p hp').1).mp (h2 p hp'), h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, fun p hp' => (hp p (hS p hp').1).mpr (h2 p hp')⟩, h3⟩

/-- The `r` block: `r - 1` seats are off `r`. -/
theorem r_off_count (r : ℕ) (hr : 0 < r) :
    ((Finset.range r).filter (fun x => ¬ r ∣ x)).card = r - 1 := by
  have : (Finset.range r).filter (fun x => ¬ r ∣ x) = (Finset.range r).filter (fun x => x ≠ 0) := by
    refine Finset.filter_congr fun x hx => ?_
    rw [Finset.mem_range] at hx
    constructor
    · rintro h rfl; exact h (dvd_zero r)
    · intro h hd; exact h (Nat.eq_zero_of_dvd_of_lt hd hx)
  rw [this, Finset.filter_ne', Finset.card_erase_of_mem (by simp [hr]), Finset.card_range]

/-- The `r` block: exactly one seat off `r` hands off by `d` (with `0 < d < r`) onto an `r`-seat. -/
theorem r_onto_count (r d : ℕ) (hd0 : 0 < d) (hdr : d < r) :
    ((Finset.range r).filter (fun x => ¬ r ∣ x ∧ r ∣ x + d)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨r - d, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, -, k, hk⟩
    rcases k with _ | _ | k
    · omega
    · omega
    · nlinarith
  · rintro rfl
    refine ⟨by omega, Nat.not_dvd_of_pos_of_lt (by omega) (by omega), ?_⟩
    rw [show r - d + d = r by omega]

/-- One facing of a stacked turn: the seats with facing `f`, whose seat and hand-off seat (`d` on)
are shut by no pin of `S`, and whose `r` reading `B` holds, number `prod (p - 2)` times the seats of
the `r` block where `B` holds. -/
theorem facing_count (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (r : ℕ) (hr : r.Prime)
    (h5 : 5 ≤ r) (hrS : r ∉ S) (f d : ℕ) (hf : f < 6) (hd : d = 2 ∨ d = 4)
    (B : ℕ → Prop) [DecidablePred B] (hB : ∀ x, B x ↔ B (x % r)) :
    ((Finset.range (6 * (∏ p ∈ S, p) * r)).filter
        (fun c => c % 6 = f ∧ (∀ p ∈ S, ¬ p ∣ c ∧ ¬ p ∣ c + d) ∧ B c)).card
      = (∏ p ∈ S, (p - 2)) * ((Finset.range r).filter B).card := by
  set M := ∏ p ∈ S, p with hMdef
  have hcopM : ∀ q, q.Prime → 5 ≤ q → Nat.Coprime 6 q := fun q hq hq5 => by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.coprime_mul_iff_left,
      Nat.coprime_primes Nat.prime_two hq, Nat.coprime_primes Nat.prime_three hq]
    omega
  have h6 : Nat.Coprime 6 (M * r) :=
    Nat.Coprime.mul_right (Nat.Coprime.prod_right fun p hp => hcopM p (hS p hp).1 (hS p hp).2)
      (hcopM r hr h5)
  have hMr : Nat.Coprime M r := Nat.Coprime.prod_left fun p hp =>
    (Nat.coprime_primes (hS p hp).1 hr).mpr (fun e => hrS (e ▸ hp))
  have hpin : ∀ m, M ∣ m → ∀ x, (∀ p ∈ S, ¬ p ∣ x ∧ ¬ p ∣ x + d) ↔
      (∀ p ∈ S, ¬ p ∣ x % m ∧ ¬ p ∣ x % m + d) := fun m hm x => by
    refine forall₂_congr fun p hp => ?_
    have hpm : p ∣ m := (Finset.dvd_prod_of_mem (fun i : ℕ => i) hp).trans hm
    have h0 := dvd_shift_nat hpm x 0
    simp only [add_zero] at h0
    rw [h0, dvd_shift_nat hpm x d]
  rw [mul_assoc, block_count 6 (M * r) h6 (fun c => c % 6 = f)
    (fun c => (∀ p ∈ S, ¬ p ∣ c ∧ ¬ p ∣ c + d) ∧ B c) (fun x => by simp only [Nat.mod_mod])
    (fun x => and_congr (hpin (M * r) (dvd_mul_right M r) x)
      (by rw [hB x, hB (x % (M * r)), Nat.mod_mod_of_dvd x (dvd_mul_left r M)]))]
  rw [block_count M r hMr (fun c => ∀ p ∈ S, ¬ p ∣ c ∧ ¬ p ∣ c + d) B
    (hpin M dvd_rfl) hB]
  have hsix : ((Finset.range 6).filter (fun c => c % 6 = f)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨f, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  have hlayer : ((Finset.range M).filter (fun c => ∀ p ∈ S, ¬ p ∣ c ∧ ¬ p ∣ c + d)).card
      = ∏ p ∈ S, (p - 2) := by
    have hk := k_seat_layer S (fun p hp => (hS p hp).1) {0, (d : ℤ)}
    have hfil : (Finset.range M).filter (fun c => ∀ p ∈ S, ¬ p ∣ c ∧ ¬ p ∣ c + d)
        = (Finset.range M).filter
          (fun x : ℕ => ∀ h ∈ ({0, (d : ℤ)} : Finset ℤ), seatOpen S ((x : ℤ) + h)) := by
      refine Finset.filter_congr fun x _ => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, seatOpen, add_zero]
      norm_cast
      exact ⟨fun h => ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩,
        fun h p hp => ⟨h.1 p hp, h.2 p hp⟩⟩
    rw [hfil, hk]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [nu_pair]
    unfold w
    split_ifs with hqd
    · have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hqd)
      have := (hS q hq).2
      omega
    · rfl
  rw [hsix, hlayer, one_mul]

/-- The two facings split a turn: a reading that holds on facing 1 or facing 5 counts as the sum. -/
theorem split_facings (s : Finset ℕ) (P F1 F5 : ℕ → Prop) [DecidablePred P] [DecidablePred F1]
    [DecidablePred F5] (h : ∀ c, P c ↔ F1 c ∨ F5 c) (h1 : ∀ c, F1 c → c % 6 = 1)
    (h5 : ∀ c, F5 c → c % 6 = 5) :
    (s.filter P).card = (s.filter F1).card + (s.filter F5).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun c _ a b => by
    have := h1 c a; have := h5 c b; omega), ← Finset.filter_or]
  exact congrArg Finset.card (Finset.filter_congr fun c _ => h c)

/-- One off class read at its hand-off seat, split by facing, for any reading `R` of that seat. -/
theorem facing_iff (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (r : ℕ) (hr : r.Prime)
    (R : ℕ → Prop) (c : ℕ) :
    (Nat.Coprime c (6 * (∏ p ∈ S, p) * r) ∧ (∀ p ∈ S, ¬ p ∣ handOff c) ∧ R (handOff c)) ↔
      (c % 6 = 1 ∧ (∀ p ∈ S, ¬ p ∣ c ∧ ¬ p ∣ c + 4) ∧ (¬ r ∣ c ∧ R (c + 4))) ∨
      (c % 6 = 5 ∧ (∀ p ∈ S, ¬ p ∣ c ∧ ¬ p ∣ c + 2) ∧ (¬ r ∣ c ∧ R (c + 2))) := by
  rw [coprime_stack_iff S hS r hr c]
  unfold handOff
  by_cases h : c % 6 = 1
  · rw [show (if c % 6 = 1 then c + 4 else c + 2) = c + 4 from by simp [h]]
    constructor
    · rintro ⟨⟨-, h2, h3⟩, h4, h5⟩
      exact Or.inl ⟨h, fun p hp => ⟨h2 p hp, h4 p hp⟩, h3, h5⟩
    · rintro (⟨-, h2, h3, h4⟩ | ⟨h1, -⟩)
      · exact ⟨⟨Or.inl h, fun p hp => (h2 p hp).1, h3⟩, fun p hp => (h2 p hp).2, h4⟩
      · omega
  · rw [show (if c % 6 = 1 then c + 4 else c + 2) = c + 2 from by simp [h]]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      exact Or.inr ⟨by omega, fun p hp => ⟨h2 p hp, h4 p hp⟩, h3, h5⟩
    · rintro (⟨h1, -⟩ | ⟨h1, h2, h3, h4⟩)
      · exact absurd h1 h
      · exact ⟨⟨Or.inr h1, fun p hp => (h2 p hp).1, h3⟩, fun p hp => (h2 p hp).2, h4⟩

/-- **The hand-off share over every stack.** For a finite set `S` of primes `p >= 5` and a prime
`r >= 5` outside `S`, over one full turn `6 * prod S * r`: the off classes whose hand-off seat is
shut by no pin of `S` and is an `r`-seat number `2 prod_{p in S} (p - 2)`, and the off classes whose
hand-off seat is shut by no pin of `S` number `2 (r - 1) prod_{p in S} (p - 2)`. -/
theorem stack_share (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (r : ℕ) (hr : r.Prime) (h5 : 5 ≤ r)
    (hrS : r ∉ S) :
    ((Finset.range (6 * (∏ p ∈ S, p) * r)).filter (fun c => Nat.Coprime c (6 * (∏ p ∈ S, p) * r) ∧
        (∀ p ∈ S, ¬ p ∣ handOff c) ∧ r ∣ handOff c)).card = 2 * ∏ p ∈ S, (p - 2) ∧
    ((Finset.range (6 * (∏ p ∈ S, p) * r)).filter (fun c => Nat.Coprime c (6 * (∏ p ∈ S, p) * r) ∧
        ∀ p ∈ S, ¬ p ∣ handOff c)).card = 2 * (r - 1) * ∏ p ∈ S, (p - 2) := by
  have hmodr : ∀ x d, (r ∣ x + d ↔ r ∣ x % r + d) := fun x d => dvd_shift_nat (dvd_refl r) x d
  have hoff : ∀ x, ¬ r ∣ x ↔ ¬ r ∣ x % r := fun x => by
    have h0 := hmodr x 0
    simp only [add_zero] at h0
    rw [h0]
  constructor
  · rw [split_facings _ _ _ _ (facing_iff S hS r hr (fun y => r ∣ y)) (fun c h => h.1)
      (fun c h => h.1),
      facing_count S hS r hr h5 hrS 1 4 (by norm_num) (Or.inr rfl) (fun c => ¬ r ∣ c ∧ r ∣ c + 4)
        (fun x => and_congr (hoff x) (hmodr x 4)),
      facing_count S hS r hr h5 hrS 5 2 (by norm_num) (Or.inl rfl) (fun c => ¬ r ∣ c ∧ r ∣ c + 2)
        (fun x => and_congr (hoff x) (hmodr x 2)),
      r_onto_count r 4 (by norm_num) (by omega), r_onto_count r 2 (by norm_num) (by omega)]
    ring
  · have hT := split_facings (Finset.range (6 * (∏ p ∈ S, p) * r)) _ _ _
      (facing_iff S hS r hr (fun _ => True)) (fun c h => h.1) (fun c h => h.1)
    simp only [and_true] at hT
    rw [hT,
      facing_count S hS r hr h5 hrS 1 4 (by norm_num) (Or.inr rfl) (fun c => ¬ r ∣ c) hoff,
      facing_count S hS r hr h5 hrS 5 2 (by norm_num) (Or.inl rfl) (fun c => ¬ r ∣ c) hoff,
      r_off_count r (by omega)]
    ring

/-- **The share.** Over one full turn of a stack, the `r` rule sits above the hand-off on exactly
`1 / (r - 1)` of the off classes that the pins of `S` leave open at the hand-off seat. -/
theorem stack_share_ratio (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (r : ℕ) (hr : r.Prime)
    (h5 : 5 ≤ r) (hrS : r ∉ S) :
    (((Finset.range (6 * (∏ p ∈ S, p) * r)).filter (fun c =>
        Nat.Coprime c (6 * (∏ p ∈ S, p) * r) ∧ (∀ p ∈ S, ¬ p ∣ handOff c) ∧ r ∣ handOff c)).card : ℚ)
      / ((Finset.range (6 * (∏ p ∈ S, p) * r)).filter (fun c =>
        Nat.Coprime c (6 * (∏ p ∈ S, p) * r) ∧ ∀ p ∈ S, ¬ p ∣ handOff c)).card = 1 / (r - 1) := by
  obtain ⟨h1, h2⟩ := stack_share S hS r hr h5 hrS
  rw [h1, h2]
  have hP : (0 : ℚ) < ((∏ p ∈ S, (p - 2) : ℕ) : ℚ) := by
    exact_mod_cast Finset.prod_pos fun p hp => by have := (hS p hp).2; omega
  have hr1 : (r : ℚ) - 1 ≠ 0 := by
    have : (5 : ℚ) ≤ r := by exact_mod_cast h5
    linarith
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)]
  generalize ((∏ p ∈ S, (p - 2) : ℕ) : ℚ) = P at hP ⊢
  rw [Nat.cast_ofNat, Nat.cast_one]
  field_simp

/-- The stack `S = {5}`, `r = 7` (turn 210): 6 of 36, as in `ExactLaws.stack_seven`. -/
theorem stack_seven_general :
    ((Finset.range (6 * (∏ p ∈ ({5} : Finset ℕ), p) * 7)).filter (fun c =>
        Nat.Coprime c (6 * (∏ p ∈ ({5} : Finset ℕ), p) * 7) ∧
        (∀ p ∈ ({5} : Finset ℕ), ¬ p ∣ handOff c) ∧ 7 ∣ handOff c)).card = 6 ∧
    ((Finset.range (6 * (∏ p ∈ ({5} : Finset ℕ), p) * 7)).filter (fun c =>
        Nat.Coprime c (6 * (∏ p ∈ ({5} : Finset ℕ), p) * 7) ∧
        ∀ p ∈ ({5} : Finset ℕ), ¬ p ∣ handOff c)).card = 36 :=
  stack_share {5} (by simp; norm_num) 7 (by norm_num) (by norm_num) (by simp)

/-- The stack `S = {5, 7}`, `r = 11` (turn 2310): 30 of 300, as in `ExactLaws.stack_eleven`. -/
theorem stack_eleven_general :
    ((Finset.range (6 * (∏ p ∈ ({5, 7} : Finset ℕ), p) * 11)).filter (fun c =>
        Nat.Coprime c (6 * (∏ p ∈ ({5, 7} : Finset ℕ), p) * 11) ∧
        (∀ p ∈ ({5, 7} : Finset ℕ), ¬ p ∣ handOff c) ∧ 11 ∣ handOff c)).card = 30 ∧
    ((Finset.range (6 * (∏ p ∈ ({5, 7} : Finset ℕ), p) * 11)).filter (fun c =>
        Nat.Coprime c (6 * (∏ p ∈ ({5, 7} : Finset ℕ), p) * 11) ∧
        ∀ p ∈ ({5, 7} : Finset ℕ), ¬ p ∣ handOff c)).card = 300 :=
  stack_share {5, 7} (by simp; norm_num) 11 (by norm_num) (by norm_num) (by simp)

end HandOffShare

#print axioms HandOffShare.stack_share
#print axioms HandOffShare.stack_share_ratio
