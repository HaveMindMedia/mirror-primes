module

public import Mathlib
public import MirrorPrimesPattern.Periodicity

@[expose] public section

/-!
# How the periods nest, and the shortest period (Turaq Rayn-McLean, 11-29-2026)

Let P = P_R be the period at reach R and r the next block. The new period is r P, laid as r copies of the
old one: copy j holds the seats a + j P (a < P, j < r).

* L8 `periodOf_next`    : the new period is r times the old one.
* L8 `nest_open`        : a seat is open at the new reach exactly when it was open and block r does not land.
* L8 `nest_copy`        : seat a + j P of copy j is open exactly when a is open and r does not strike it.
* L8 `nest_strike_phase`: block r strikes copy j of seat a exactly when j = -a / P on block r.
* L8 `nest_one_strike`  : for every seat a, exactly one of its r copies is struck.
* L8 `nest_struck_seats`: the struck seats are r times the open seats of the old period.
* L8 `nest_count`       : open seats of the new period = (r - 1) times the open seats of the old one.
* L2 `block_seat_closed`, `block_shift_open`, `no_shorter_period` : block q lands on seat q and no block lands
                          on q + P / q; every period of the open pattern is a multiple of P.
* L9 `hand_word_share`  : over one period every hand word sits on the same number of open seats,
                          ((3 - 1) / 2) ((5 - 1) / 2) ... ((R - 1) / 2).
-/

namespace PeriodicityNesting

open Periodicity

/-! ## L8 The nesting law -/

theorem blocksTo_next {R r : ℕ} (hr : IsNextBlock R r) : blocksTo r = insert r (blocksTo R) := by
  ext p
  simp only [Finset.mem_insert, mem_blocksTo]
  constructor
  · rintro ⟨hp, hpr⟩
    by_cases h : p ≤ R
    · exact Or.inr ⟨hp, h⟩
    · left; have := hr.2.2 p hp (by omega); omega
  · rintro (rfl | ⟨hp, h⟩)
    · exact ⟨hr.1, le_refl _⟩
    · exact ⟨hp, by have := hr.2.1; omega⟩

theorem next_not_mem {R r : ℕ} (hr : IsNextBlock R r) : r ∉ blocksTo R := by
  rw [mem_blocksTo]; have := hr.2.1; omega

/-- L8 The new period is r times the old one. -/
theorem periodOf_next {R r : ℕ} (hr : IsNextBlock R r) : periodOf r = r * periodOf R := by
  rw [periodOf, blocksTo_next hr, Finset.prod_insert (next_not_mem hr)]; rfl

/-- The next block does not land on the old period. -/
theorem next_not_dvd {R r : ℕ} (hr : IsNextBlock R r) : ¬ r ∣ periodOf R := by
  intro hd
  have ho := (open_iff_coprime R r).1 (prime_is_open R r hr.1 hr.2.1)
  exact hr.1.one_lt.ne' (Nat.Coprime.eq_one_of_dvd ho hd)

/-- L8 A seat is open at the new reach exactly when it was open at the old reach and block r does not land
on it. -/
theorem nest_open {R r : ℕ} (hr : IsNextBlock R r) (N : ℕ) :
    OpenSeat r N ↔ OpenSeat R N ∧ ¬ CleanSplit N r := by
  unfold OpenSeat
  constructor
  · intro h
    exact ⟨fun p hp hpR => h p hp (by have := hr.2.1; omega), h r hr.1 le_rfl⟩
  · rintro ⟨h1, h2⟩ p hp hpr
    by_cases hpR : p ≤ R
    · exact h1 p hp hpR
    · have := hr.2.2 p hp (by omega)
      have : p = r := by omega
      subst this; exact h2

/-- L8 THE COPIES: seat a + j P of copy j is open at the new reach exactly when seat a is open at the old
reach and block r does not strike it. -/
theorem nest_copy {R r : ℕ} (hr : IsNextBlock R r) (a j : ℕ) :
    OpenSeat r (a + j * periodOf R) ↔ OpenSeat R a ∧ ¬ CleanSplit (a + j * periodOf R) r := by
  rw [nest_open hr, open_periodic_mul]

/-- L8 THE STRIKE PHASE: block r strikes copy j of seat a exactly when j = -a / P on block r. -/
theorem nest_strike_phase {R r : ℕ} (hr : IsNextBlock R r) (a j : ℕ) :
    CleanSplit (a + j * periodOf R) r ↔
      (j : ZMod r) = - (a : ZMod r) * ((periodOf R : ℕ) : ZMod r)⁻¹ := by
  have := Fact.mk hr.1
  have hP : ((periodOf R : ℕ) : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact next_not_dvd hr
  rw [LongHand.clean_iff_dvd, ← ZMod.natCast_eq_zero_iff, eq_mul_inv_iff_mul_eq₀ hP,
    eq_neg_iff_add_eq_zero]
  push_cast
  rw [add_comm]

/-- L8 ONE STRIKE PER OPEN SEAT: of the r copies of any seat a, block r strikes exactly one. -/
theorem nest_one_strike {R r : ℕ} (hr : IsNextBlock R r) (a : ℕ) :
    ∃! j, j < r ∧ CleanSplit (a + j * periodOf R) r := by
  have := Fact.mk hr.1
  set x : ZMod r := - (a : ZMod r) * ((periodOf R : ℕ) : ZMod r)⁻¹
  refine ⟨x.val, ⟨ZMod.val_lt x, ?_⟩, ?_⟩
  · rw [nest_strike_phase hr, ZMod.natCast_zmod_val]
  · rintro j ⟨hj, hc⟩
    rw [nest_strike_phase hr] at hc
    have hx : (j : ZMod r) = x := hc
    rw [← hx, ZMod.val_natCast, Nat.mod_eq_of_lt hj]

/-- L8 THE STRUCK SEATS: the seats that were open and are struck by block r are r times the open seats. -/
theorem nest_struck_seats {R r : ℕ} (hr : IsNextBlock R r) (N : ℕ) :
    (OpenSeat R N ∧ CleanSplit N r) ↔ ∃ b, OpenSeat R b ∧ N = r * b := by
  rw [LongHand.clean_iff_dvd]
  constructor
  · rintro ⟨ho, b, rfl⟩
    refine ⟨b, fun p hp hpR hc => ho p hp hpR ?_, rfl⟩
    rw [LongHand.clean_iff_dvd] at hc ⊢; exact Dvd.dvd.mul_left hc r
  · rintro ⟨b, hb, rfl⟩
    refine ⟨fun p hp hpR hc => ?_, dvd_mul_right r b⟩
    rw [LongHand.clean_iff_dvd] at hc
    rcases (Nat.Prime.dvd_mul hp).1 hc with h | h
    · rcases (Nat.dvd_prime hr.1).1 h with h' | h'
      · exact hp.one_lt.ne' h'
      · have := hr.2.1; omega
    · exact hb p hp hpR ((LongHand.clean_iff_dvd _ _).2 h)

/-- The open seats of one period are counted by the totient of the period. -/
theorem count_open (R : ℕ) :
    ((Finset.range (periodOf R)).filter (OpenSeat R)).card = Nat.totient (periodOf R) := by
  rw [Nat.totient]
  congr 1
  apply Finset.filter_congr
  intro N _
  rw [open_iff_coprime, Nat.coprime_comm]

/-- L8 THE COUNT: the new period holds (r - 1) times as many open seats as the old one. -/
theorem nest_count {R r : ℕ} (hr : IsNextBlock R r) :
    ((Finset.range (periodOf r)).filter (OpenSeat r)).card
      = (r - 1) * ((Finset.range (periodOf R)).filter (OpenSeat R)).card := by
  rw [count_open, count_open, periodOf_next hr, Nat.totient_mul, Nat.totient_prime hr.1]
  exact (open_iff_coprime R r).1 (prime_is_open R r hr.1 hr.2.1)

/-! ## L2 No shorter period -/

/-- L2 Block q lands on its own seat q: seat q is not open at any reach R >= q. -/
theorem block_seat_closed (R q : ℕ) (hq : q.Prime) (h : q ≤ R) : ¬ OpenSeat R q :=
  fun ho => ho q hq h ((LongHand.clean_iff_dvd _ _).2 (dvd_refl q))

/-- L2 No block lands on seat q + P / q, for every block q <= R. -/
theorem block_shift_open (R q : ℕ) (hq : q.Prime) (h : q ≤ R) :
    periodOf R = q * (periodOf R / q) ∧ OpenSeat R (q + periodOf R / q) := by
  have hmem : q ∈ blocksTo R := mem_blocksTo.2 ⟨hq, h⟩
  set E := ∏ p ∈ (blocksTo R).erase q, p
  have hP : periodOf R = q * E := (Finset.mul_prod_erase _ _ hmem).symm
  have hE : periodOf R / q = E := by rw [hP, Nat.mul_div_cancel_left _ hq.pos]
  refine ⟨by rw [hE, hP], ?_⟩
  rw [hE]
  intro p hp hpR hc
  rw [LongHand.clean_iff_dvd] at hc
  by_cases hpq : p = q
  · subst hpq
    have hpE : p ∣ E := (Nat.dvd_add_right (dvd_refl p)).1 hc
    have hco : Nat.Coprime p E := by
      rw [Nat.coprime_prod_right_iff]
      intro s hs
      rw [Finset.mem_erase, mem_blocksTo] at hs
      exact (Nat.coprime_primes hp hs.2.1).2 (Ne.symm hs.1)
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hco hpE)
  · have hpE : p ∣ E := Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hpq, mem_blocksTo.2 ⟨hp, hpR⟩⟩)
    have hpq' : p ∣ q := (Nat.dvd_add_left hpE).1 hc
    rcases (Nat.dvd_prime hq).1 hpq' with h1 | h1
    · exact hp.one_lt.ne' h1
    · exact hpq h1

/-- A shift that keeps the open pattern keeps it under any number of steps. -/
theorem shift_mul (R d : ℕ) (hd : ∀ N, OpenSeat R (N + d) ↔ OpenSeat R N) (k N : ℕ) :
    OpenSeat R (N + k * d) ↔ OpenSeat R N := by
  induction k with
  | zero => simp
  | succ k ih => rw [add_mul, one_mul, ← add_assoc, hd, ih]

/-- L2 NO SHORTER PERIOD: every shift d that keeps the open pattern at reach R is a multiple of P_R. -/
theorem no_shorter_period (R d : ℕ) (hd : ∀ N, OpenSeat R (N + d) ↔ OpenSeat R N) :
    periodOf R ∣ d := by
  set P := periodOf R with hPdef
  have hP0 : 0 < P := periodOf_pos R
  set g := Nat.gcd d P
  have hgP : g ∣ P := Nat.gcd_dvd_right d P
  rcases Nat.lt_or_ge g P with hlt | hge
  swap
  · have : g = P := le_antisymm (Nat.le_of_dvd hP0 hgP) hge
    rw [← this]; exact Nat.gcd_dvd_left d P
  exfalso
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd (n := d) (k := P) hlt
  -- g is a shift that keeps the pattern
  have hg : ∀ N, OpenSeat R (N + g) ↔ OpenSeat R N := by
    intro N
    have e : d * m = g + (d * m / P) * P := by
      have := Nat.mod_add_div (d * m) P; rw [hm] at this; linarith
    rw [← open_periodic_mul R (N + g) (d * m / P), add_assoc, ← e, mul_comm d m, shift_mul R d hd]
  -- a block q dividing P / g
  have hc1 : 1 < P / g := by
    obtain ⟨c, hc⟩ := hgP
    have hg0 : 0 < g := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hc; omega)
    rw [hc, Nat.mul_div_cancel_left _ hg0]
    rcases Nat.lt_or_ge 1 c with h | h
    · exact h
    · interval_cases c <;> omega
  set q := (P / g).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqc : q ∣ P / g := Nat.minFac_dvd _
  have hqP : q ∣ P := hqc.trans (Nat.div_dvd_of_dvd hgP)
  have hqR : q ≤ R := by
    by_contra hR
    have ho := (open_iff_coprime R q).1 (prime_is_open R q hq (by omega))
    exact hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd ho hqP)
  -- P / q is a multiple of g, so it keeps the pattern
  have hmul : ∃ k, P / q = k * g := by
    obtain ⟨c, hc⟩ := hqc
    refine ⟨c, ?_⟩
    have h1 : P = g * (P / g) := (Nat.mul_div_cancel' hgP).symm
    rw [h1, hc, show g * (q * c) = q * (c * g) by ring, Nat.mul_div_cancel_left _ hq.pos]
  obtain ⟨k, hk⟩ := hmul
  have := shift_mul R g hg k q
  rw [← hk] at this
  exact block_seat_closed R q hq hqR (this.1 (block_shift_open R q hq hqR).2)

/-! ## L9 Every hand word has the same share of a period -/

/-- Below n there are n / 2 odd seats and (n - 1) / 2 nonzero even seats. -/
theorem odd_even_counts (n : ℕ) :
    ((Finset.range n).filter (fun b => b ≠ 0 ∧ b % 2 = 1)).card = n / 2 ∧
      ((Finset.range n).filter (fun b => b ≠ 0 ∧ b % 2 = 0)).card = (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    have hn : n ∉ Finset.range n := by simp
    constructor
    · split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), ih.1]; omega
      · rw [ih.1]; omega
    · split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), ih.2]; omega
      · rw [ih.2]; omega

/-- On an odd block r, each sign of hand sits on (r - 1) / 2 leftovers. -/
theorem hand_share_one_block (r : ℕ) (hr : r % 2 = 1) (e : ℤ) (he : e = 1 ∨ e = -1) :
    ((Finset.range r).filter (fun b => ¬ r ∣ b ∧ signedHand b r = e)).card = (r - 1) / 2 := by
  have key : ∀ b ∈ Finset.range r, (¬ r ∣ b ∧ signedHand b r = e ↔
      (b ≠ 0 ∧ b % 2 = (if e = 1 then 1 else 0))) := by
    intro b hb
    rw [Finset.mem_range] at hb
    rw [hand_mod _ _ hr, Nat.mod_eq_of_lt hb, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hb]
    rcases he with rfl | rfl <;> by_cases h0 : b = 0 <;> simp [h0]
  rw [Finset.filter_congr key]
  rcases he with rfl | rfl
  · simp only [↓reduceIte]; rw [(odd_even_counts r).1]; omega
  · simp only [show (-1 : ℤ) ≠ 1 by norm_num, ↓reduceIte]; exact (odd_even_counts r).2

/-- A sum over k copies of a period, read copy by copy. -/
theorem sum_copies (f : ℕ → ℕ) (P k : ℕ) :
    ∑ N ∈ Finset.range (k * P), f N = ∑ j ∈ Finset.range k, ∑ a ∈ Finset.range P, f (a + j * P) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl; intro a _; rw [add_comm]

/-- For a fixed seat a, as j runs over the r copies the leftover of a + j P on r runs over every leftover
once (when r does not land on P). -/
theorem copies_share (r P a : ℕ) (hr : r.Prime) (hP : ¬ r ∣ P) (Q : ℕ → Prop) [DecidablePred Q] :
    ((Finset.range r).filter (fun j => Q ((a + j * P) % r))).card
      = ((Finset.range r).filter Q).card := by
  have := Fact.mk hr
  set f : ℕ → ℕ := fun j => (a + j * P) % r
  have hinj : Set.InjOn f (Finset.range r) := by
    intro j hj j' hj' he
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    have h1 : ((a + j * P : ℕ) : ZMod r) = ((a + j' * P : ℕ) : ZMod r) := by
      rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (a + j' * P)]; exact congrArg _ he
    push_cast at h1
    have hP' : (P : ZMod r) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hP
    have h2 : (j : ZMod r) = j' := mul_right_cancel₀ hP' (add_left_cancel h1)
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h2
    exact h2
  have himg : (Finset.range r).image f = Finset.range r := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
      exact Finset.mem_range.2 (Nat.mod_lt _ hr.pos)
    · rw [Finset.card_image_of_injOn hinj]
  conv_rhs => rw [← himg, Finset.filter_image]
  rw [Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]


/-- Without a new block the blocks, and so the period, stay the same. -/
theorem blocksTo_succ_of_not_prime (R : ℕ) (h : ¬ (R + 1).Prime) : blocksTo (R + 1) = blocksTo R := by
  rw [blocksTo, blocksTo, Finset.range_add_one, Finset.filter_insert, ite_eq_right h]

/-- The odd blocks of the next reach: the new block joins the odd blocks. -/
theorem oddSet_next {R r : ℕ} (hr : IsNextBlock R r) (h2 : r ≠ 2) :
    (blocksTo r).erase 2 = insert r ((blocksTo R).erase 2) := by
  rw [blocksTo_next hr, Finset.erase_insert_of_ne h2]

/-- The old part of a seat's reading (open at reach R, hands on the odd blocks up to R) is the same in
every copy. -/
theorem old_reading_copy (R : ℕ) (eps : ℕ → ℤ) (a j : ℕ) :
    (OpenSeat R (a + j * periodOf R) ∧ ∀ s ∈ (blocksTo R).erase 2, signedHand (a + j * periodOf R) s = eps s)
      ↔ (OpenSeat R a ∧ ∀ s ∈ (blocksTo R).erase 2, signedHand a s = eps s) := by
  rw [open_periodic_mul]
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro s hs
  rw [Finset.mem_erase, mem_blocksTo] at hs
  have ho : s % 2 = 1 := by
    rcases hs.2.1.eq_two_or_odd with h | h
    · exact absurd h hs.1
    · exact h
  obtain ⟨k, hk⟩ := dvd_periodOf hs.2.1 hs.2.2
  rw [hand_eq_of_mod_eq ho (show (a + j * periodOf R) % s = a % s by
    rw [hk, show j * (s * k) = s * (j * k) by ring, Nat.add_mul_mod_self_left])]

/-- L9 EQUAL SHARE OF EVERY HAND WORD: over one period at reach R, for every choice of a forced hand (+1)
or a self-mirror (-1) on each odd block, the open seats carrying exactly those hands number
((3 - 1) / 2) ((5 - 1) / 2) ... ((R - 1) / 2). -/
theorem hand_word_share (R : ℕ) (eps : ℕ → ℤ)
    (he : ∀ r ∈ (blocksTo R).erase 2, eps r = 1 ∨ eps r = -1) :
    ((Finset.range (periodOf R)).filter
        (fun N => OpenSeat R N ∧ ∀ r ∈ (blocksTo R).erase 2, signedHand N r = eps r)).card
      = ∏ r ∈ (blocksTo R).erase 2, (r - 1) / 2 := by
  induction R with
  | zero =>
    have h0 : OpenSeat 0 0 := fun r hr h => absurd h (by have := hr.pos; omega)
    rw [show periodOf 0 = 1 by decide, show blocksTo 0 = ∅ by decide]
    simp only [Finset.range_one, Finset.erase_empty, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true, Finset.prod_empty]
    rw [Finset.filter_singleton, if_pos h0]; rfl
  | succ R ih =>
    by_cases hp : (R + 1).Prime
    swap
    · have hb := blocksTo_succ_of_not_prime R hp
      have hP : periodOf (R + 1) = periodOf R := by rw [periodOf, periodOf, hb]
      have ho : ∀ N, OpenSeat (R + 1) N ↔ OpenSeat R N := fun N => by
        rw [open_iff_coprime, open_iff_coprime, hP]
      rw [hb] at he ⊢
      rw [hP, ← ih he]
      congr 1
      apply Finset.filter_congr
      intro N _
      rw [ho]
    have hr : IsNextBlock R (R + 1) := ⟨hp, by omega, fun p _ h => h⟩
    by_cases h2 : R + 1 = 2
    · have hR : R = 1 := by omega
      subst hR
      change ((Finset.range (periodOf 2)).filter (fun N => OpenSeat 2 N ∧
        ∀ r ∈ (blocksTo 2).erase 2, signedHand N r = eps r)).card = ∏ r ∈ (blocksTo 2).erase 2, (r - 1) / 2
      rw [show (blocksTo 2).erase 2 = ∅ by decide]
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, Finset.prod_empty]
      rw [Finset.filter_congr (fun N _ => open_iff_coprime 2 N), show periodOf 2 = 2 by decide]
      decide
    have hodd : (R + 1) % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h h2
      · exact h
    set r := R + 1 with hrdef
    set S := (blocksTo R).erase 2
    have hrS : r ∉ S := fun h => next_not_mem hr (Finset.mem_of_mem_erase h)
    rw [oddSet_next hr h2] at he ⊢
    rw [Finset.prod_insert hrS, ← ih (fun s hs => he s (Finset.mem_insert_of_mem hs))]
    have hnd := next_not_dvd hr
    -- split the reading of each seat into its old part and the new block
    have hsplit : ∀ N, (OpenSeat r N ∧ ∀ s ∈ insert r S, signedHand N s = eps s) ↔
        ((OpenSeat R N ∧ ∀ s ∈ S, signedHand N s = eps s) ∧
          (¬ r ∣ N % r ∧ signedHand (N % r) r = eps r)) := by
      intro N
      rw [nest_open hr, Finset.forall_mem_insert, LongHand.clean_iff_dvd,
        hand_eq_of_mod_eq hodd (Nat.mod_mod N r).symm,
        show (r ∣ N % r ↔ r ∣ N) by rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]]
      tauto
    rw [Finset.filter_congr (fun N _ => hsplit N), Finset.card_filter, periodOf_next hr, sum_copies,
      Finset.sum_comm, Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hcopy : ∀ j, ((OpenSeat R (a + j * periodOf R) ∧
        ∀ s ∈ S, signedHand (a + j * periodOf R) s = eps s) ∧
          (¬ r ∣ (a + j * periodOf R) % r ∧ signedHand ((a + j * periodOf R) % r) r = eps r)) ↔
        ((OpenSeat R a ∧ ∀ s ∈ S, signedHand a s = eps s) ∧
          (¬ r ∣ (a + j * periodOf R) % r ∧ signedHand ((a + j * periodOf R) % r) r = eps r)) :=
      fun j => and_congr_left' (old_reading_copy R eps a j)
    simp only [hcopy]
    by_cases hA : OpenSeat R a ∧ ∀ s ∈ S, signedHand a s = eps s
    · rw [if_pos hA, mul_one]
      simp only [and_iff_right hA]
      rw [← Finset.card_filter,
        copies_share r (periodOf R) a hp hnd (fun b => ¬ r ∣ b ∧ signedHand b r = eps r),
        hand_share_one_block r hodd (eps r) (he r (Finset.mem_insert_self r S))]
    · simp [hA]

/-- The hand word of N equals the word of signs eps exactly when N carries hand eps r on every odd block. -/
theorem handWord_eq_iff (R N : ℕ) (eps : ℕ → ℤ) :
    handWord R N = (oddBlocks R).map eps ↔ ∀ r ∈ (blocksTo R).erase 2, signedHand N r = eps r := by
  rw [handWord, List.map_inj_left]
  simp only [mem_oddBlocks, Finset.mem_erase, mem_blocksTo]
  constructor
  · intro h r hr; exact h r ⟨hr.2.1, hr.1, hr.2.2⟩
  · intro h r hr; exact h r ⟨hr.2.1, hr.1, hr.2.2⟩

/-- L9 in hand words: over one period every hand word of forced hands and self-mirrors sits on
((3 - 1) / 2) ((5 - 1) / 2) ... ((R - 1) / 2) open seats. -/
theorem hand_word_share_word (R : ℕ) (eps : ℕ → ℤ)
    (he : ∀ r ∈ (blocksTo R).erase 2, eps r = 1 ∨ eps r = -1) :
    ((Finset.range (periodOf R)).filter
        (fun N => OpenSeat R N ∧ handWord R N = (oddBlocks R).map eps)).card
      = ∏ r ∈ (blocksTo R).erase 2, (r - 1) / 2 := by
  rw [← hand_word_share R eps he]
  congr 1
  apply Finset.filter_congr
  intro N _
  rw [handWord_eq_iff]

/-! Small instances: the nest 30 -> 210. -/

/-- Block 7 strikes 7 times the open seats of 30: 7, 49, 77, 91, 119, 133, 161, 203. -/
example : (Finset.range 210).filter (fun N => Nat.Coprime N 30 ∧ 7 ∣ N)
    = {7, 49, 77, 91, 119, 133, 161, 203} := by decide

/-- 48 = (7 - 1) * 8 open seats in the period 210. -/
example : ((Finset.range 210).filter (fun N => Nat.Coprime N 210)).card
    = 6 * ((Finset.range 30).filter (fun N => Nat.Coprime N 30)).card := by decide

end PeriodicityNesting

#print axioms PeriodicityNesting.periodOf_next
#print axioms PeriodicityNesting.nest_open
#print axioms PeriodicityNesting.nest_copy
#print axioms PeriodicityNesting.nest_strike_phase
#print axioms PeriodicityNesting.nest_one_strike
#print axioms PeriodicityNesting.nest_struck_seats
#print axioms PeriodicityNesting.nest_count
#print axioms PeriodicityNesting.block_shift_open
#print axioms PeriodicityNesting.no_shorter_period
#print axioms PeriodicityNesting.hand_word_share
#print axioms PeriodicityNesting.hand_word_share_word
