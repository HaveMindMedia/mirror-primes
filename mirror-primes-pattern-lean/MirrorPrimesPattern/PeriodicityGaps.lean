module

public import Mathlib
public import MirrorPrimesPattern.PeriodicityNesting

@[expose] public section

/-!
# The gaps of a period, the wave mirrors, the centres and the prime account (Turaq Rayn-McLean, 11-29-2026)

The open seats of one period at reach R, read in order, each with the gap to the next open seat (the last
open seat of the period reaching round to the first open seat of the next copy): the cyclic gap list.

* L10 `nextGap_step`      : when block r is laid, a seat keeps its gap unless block r strikes the seat at the
                            end of it; then the struck seat joins its two neighbouring gaps into one.
* L10 `gap_law`           : gaps of size g at the new reach = (r - 2) (gaps of size g before) + (pairs of
                            neighbouring gaps before that add to g), when no old gap is a multiple of r.
* L10 `gap_law_every_reach` : with no hypothesis: gaps of size g at the new reach = (r - 1) or (r - 2) times
                            the gaps of size g before (r - 1 when r divides g) + the joined gaps of size g,
                            a gap that is not a multiple of r joined to the far gap from its end (the first
                            later open seat at a distance not a multiple of r). `joinCount_eq_pairCount`: when
                            no old gap is a multiple of r this is `gap_law`.
* L10 `gapList_length_next`, `gapList_count` : the cyclic gap list has (r - 1) times as many gaps; its count of
                            g is the number of open seats of the period with gap g.
* L6  `wave_zero_mirror`, `wave_half_period`, `hand_half_period` : the wave turns over about every zero 2 m r;
                            a shift by the half period turns every wave over and keeps every hand.
* L3  `gap_mirror`, `innerGaps_palindrome` : the gap list is its own mirror.
* L13 `centre_half_open`, `centre_half_gap`, `centre_zero_open`, `centre_zero_gap` : P/2 - 2 and P/2 + 2 are open with
                            the gap 4 between them; P - 1 and P + 1 are open with the gap 2 between them.
* L15 `prime_wing_account` : over one period the primes' lead on the wing 6j-1 is exactly the excess of the open
                            seats that are not primes on the wing 6j+1.
-/

open Periodicity PeriodicityNesting

/-- Seat 1 is open at every reach. -/
theorem PeriodicityGaps.one_open (R : ℕ) : OpenSeat R 1 := by
  rw [open_iff_coprime]; exact Nat.coprime_one_left _

/-- From every seat there is a later open seat. -/
theorem PeriodicityGaps.exists_next_open (R a : ℕ) : ∃ d, 0 < d ∧ OpenSeat R (a + d) := by
  have hP := periodOf_pos R
  have h1 : a + 1 ≤ (a + 1) * periodOf R := Nat.le_mul_of_pos_right _ hP
  refine ⟨1 + (a + 1) * periodOf R - a, by omega, ?_⟩
  rw [show a + (1 + (a + 1) * periodOf R - a) = 1 + (a + 1) * periodOf R by omega,
    open_periodic_mul]
  exact PeriodicityGaps.one_open R

/-- The gap from seat a to the next open seat after it at reach R. -/
def nextGap (R a : ℕ) : ℕ := Nat.find (PeriodicityGaps.exists_next_open R a)

/-- The open seats of one period at reach R, in order. -/
def openList (R : ℕ) : List ℕ := ((Finset.range (periodOf R)).filter (OpenSeat R)).sort

/-- The cyclic gap list of one period: for each open seat of the period, in order, the gap to the next open
seat (for the last one, the gap round to the first open seat of the next copy of the period). -/
def gapList (R : ℕ) : List ℕ := (openList R).map (nextGap R)

/-- The number of gaps of size g in the cyclic gap list of one period. -/
def gapCount (R g : ℕ) : ℕ :=
  ((Finset.range (periodOf R)).filter (fun a => OpenSeat R a ∧ nextGap R a = g)).card

/-- The number of pairs of neighbouring gaps in the cyclic gap list of one period that add to g: the gap from
an open seat a and the gap that follows it. -/
def pairCount (R g : ℕ) : ℕ :=
  ((Finset.range (periodOf R)).filter
    (fun a => OpenSeat R a ∧ nextGap R a + nextGap R (a + nextGap R a) = g)).card

/-- The gap list without the wrap: the gaps between neighbours of a list, in order. -/
def innerGaps (l : List ℕ) : List ℕ :=
  (List.range (l.length - 1)).map (fun i => l.getD (i + 1) 0 - l.getD i 0)

namespace PeriodicityGaps

/-! ## The gap to the next open seat -/

theorem nextGap_pos (R a : ℕ) : 0 < nextGap R a :=
  (Nat.find_spec (exists_next_open R a)).1

theorem nextGap_open (R a : ℕ) : OpenSeat R (a + nextGap R a) :=
  (Nat.find_spec (exists_next_open R a)).2

theorem nextGap_min (R a e : ℕ) (he : 0 < e) (h : e < nextGap R a) : ¬ OpenSeat R (a + e) :=
  fun ho => Nat.find_min (exists_next_open R a) h ⟨he, ho⟩

/-- The gap is fixed by its three properties: positive, open at its end, nothing open inside. -/
theorem nextGap_eq (R a d : ℕ) (hd : 0 < d) (ho : OpenSeat R (a + d))
    (hm : ∀ e, 0 < e → e < d → ¬ OpenSeat R (a + e)) : nextGap R a = d := by
  apply le_antisymm (Nat.find_min' _ ⟨hd, ho⟩)
  change d ≤ nextGap R a
  by_contra hlt
  exact hm _ (nextGap_pos R a) (by omega) (nextGap_open R a)

/-- The gaps repeat with the period. -/
theorem nextGap_periodic (R a k : ℕ) : nextGap R (a + k * periodOf R) = nextGap R a := by
  apply nextGap_eq
  · exact nextGap_pos R a
  · rw [show a + k * periodOf R + nextGap R a = a + nextGap R a + k * periodOf R by ring,
      open_periodic_mul]; exact nextGap_open R a
  · intro e he hlt
    rw [show a + k * periodOf R + e = a + e + k * periodOf R by ring, open_periodic_mul]
    exact nextGap_min R a e he hlt

theorem nextGap_mod (R a : ℕ) : nextGap R (a % periodOf R) = nextGap R a := by
  conv_rhs => rw [← Nat.mod_add_div a (periodOf R), mul_comm, nextGap_periodic]

/-- At the next block, a seat is open exactly when it was open and the block does not land on it. -/
theorem open_next_iff {R r : ℕ} (hr : IsNextBlock R r) (N : ℕ) :
    OpenSeat r N ↔ OpenSeat R N ∧ ¬ r ∣ N := by
  rw [nest_open hr, LongHand.clean_iff_dvd]

/-! ## L10 The strike joins two gaps -/

/-- L10 STRIKE STEP: when block r is laid, the gap from seat a stays g1 if block r does not land on the seat
a + g1 at its end; if it lands there, the struck seat joins its two neighbouring gaps, g1 + g2 (needs that r
is not a part of the second gap g2). -/
theorem nextGap_step {R r : ℕ} (hr : IsNextBlock R r) (a : ℕ)
    (h2 : ¬ r ∣ nextGap R (a + nextGap R a)) :
    nextGap r a = if r ∣ a + nextGap R a then nextGap R a + nextGap R (a + nextGap R a)
      else nextGap R a := by
  set g1 := nextGap R a
  set g2 := nextGap R (a + g1)
  have o1 : OpenSeat R (a + g1) := nextGap_open R a
  have o2 : OpenSeat R (a + g1 + g2) := nextGap_open R (a + g1)
  have m1 := nextGap_min R a
  have m2 := nextGap_min R (a + g1)
  have p1 := nextGap_pos R a
  have p2 := nextGap_pos R (a + g1)
  split_ifs with hd
  · apply nextGap_eq _ _ _ (by omega)
    · rw [open_next_iff hr, ← add_assoc]
      exact ⟨o2, fun h => h2 ((Nat.dvd_add_right hd).1 h)⟩
    · intro e he hlt
      rw [open_next_iff hr]
      rintro ⟨ho, hnd⟩
      rcases lt_trichotomy e g1 with h | rfl | h
      · exact m1 e he h ho
      · exact hnd hd
      · exact m2 (e - g1) (by omega) (by omega) (by rwa [show a + g1 + (e - g1) = a + e by omega])
  · apply nextGap_eq _ _ _ p1
    · rw [open_next_iff hr]; exact ⟨o1, hd⟩
    · intro e he hlt
      rw [open_next_iff hr]
      exact fun h => m1 e he hlt h.1

/-! ## L10 Counting the gaps -/

theorem dvd_iff_eq_of_lt (r n : ℕ) (h0 : 0 < n) (h : n < 2 * r) : r ∣ n ↔ n = r := by
  constructor
  · rintro ⟨c, rfl⟩
    rcases c with _ | _ | c
    · simp at h0
    · simp
    · rw [show c + 1 + 1 = c + 2 by ring, mul_add] at h; omega
  · rintro rfl; exact dvd_refl _

/-- On one block r, the leftovers b where r lands on neither b nor b + g number r - 2. -/
theorem count_two_free (r g : ℕ) (hr : 0 < r) (hg : ¬ r ∣ g) :
    ((Finset.range r).filter (fun b => ¬ r ∣ b ∧ ¬ r ∣ b + g)).card = r - 2 := by
  have hs : 0 < g % r := Nat.pos_of_ne_zero (fun h => hg (Nat.dvd_of_mod_eq_zero h))
  have hs' : g % r < r := Nat.mod_lt _ hr
  have key : (Finset.range r).filter (fun b => r ∣ b ∨ r ∣ b + g) = {0, r - g % r} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    have e : r ∣ b + g ↔ r ∣ b + g % r := by
      conv_lhs => rw [← Nat.mod_add_div g r, ← add_assoc]
      exact Nat.dvd_add_left (Dvd.intro _ rfl)
    rw [e]
    constructor
    · rintro ⟨hb, h | h⟩
      · left; exact Nat.eq_zero_of_dvd_of_lt h hb
      · right
        rcases Nat.eq_zero_or_pos b with rfl | hb0
        · exact absurd ((Nat.dvd_add_right (dvd_zero r)).1 h) (by
            intro h'; exact absurd (Nat.eq_zero_of_dvd_of_lt h' hs') (by omega))
        · have := (dvd_iff_eq_of_lt r (b + g % r) (by omega) (by omega)).1 h; omega
    · rintro (rfl | rfl)
      · exact ⟨hr, Or.inl (dvd_zero r)⟩
      · exact ⟨by omega, Or.inr (by rw [Nat.sub_add_cancel hs'.le])⟩
  have h2 : ((Finset.range r).filter (fun b => r ∣ b ∨ r ∣ b + g)).card = 2 := by
    rw [key, Finset.card_pair (by omega)]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.range r) (fun b => r ∣ b ∨ r ∣ b + g)
  rw [h2, Finset.card_range] at hsum
  have : (Finset.range r).filter (fun b => ¬ (r ∣ b ∨ r ∣ b + g))
      = (Finset.range r).filter (fun b => ¬ r ∣ b ∧ ¬ r ∣ b + g) := by
    apply Finset.filter_congr; intro b _; tauto
  rw [this] at hsum; omega

/-- On one block r, exactly one leftover b has r landing on b + g and not on b. -/
theorem count_one_join (r g : ℕ) (hr : 0 < r) (hg : ¬ r ∣ g) :
    ((Finset.range r).filter (fun b => ¬ r ∣ b ∧ r ∣ b + g)).card = 1 := by
  have hs : 0 < g % r := Nat.pos_of_ne_zero (fun h => hg (Nat.dvd_of_mod_eq_zero h))
  have hs' : g % r < r := Nat.mod_lt _ hr
  rw [Finset.card_eq_one]
  refine ⟨r - g % r, ?_⟩
  ext b
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  have e : r ∣ b + g ↔ r ∣ b + g % r := by
    conv_lhs => rw [← Nat.mod_add_div g r, ← add_assoc]
    exact Nat.dvd_add_left (Dvd.intro _ rfl)
  rw [e]
  constructor
  · rintro ⟨hb, hnd, h⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · exact absurd (dvd_zero r) hnd
    · have := (dvd_iff_eq_of_lt r (b + g % r) (by omega) (by omega)).1 h; omega
  · rintro rfl
    refine ⟨by omega, fun h => ?_, by rw [Nat.sub_add_cancel hs'.le]⟩
    have := Nat.eq_zero_of_dvd_of_lt h (by omega : r - g % r < r); omega

/-- L10 THE GAP LAW: let r be the next block after R, and suppose no gap of the period at reach R is a
multiple of r. Then the gaps of size g in the period at reach r number (r - 2) times the gaps of size g
before, plus the pairs of neighbouring gaps before that add to g. -/
theorem gap_law {R r : ℕ} (hr : IsNextBlock R r)
    (hgaps : ∀ b < periodOf R, OpenSeat R b → ¬ r ∣ nextGap R b) (g : ℕ) :
    gapCount r g = (r - 2) * gapCount R g + pairCount R g := by
  have hP := periodOf_pos R
  have hr0 : 0 < r := hr.1.pos
  have hall : ∀ b, OpenSeat R b → ¬ r ∣ nextGap R b := by
    intro b hb
    rw [← nextGap_mod]
    apply hgaps _ (Nat.mod_lt _ hP)
    rwa [← open_periodic_mul R (b % periodOf R) (b / periodOf R), mul_comm, Nat.mod_add_div]
  unfold gapCount pairCount
  rw [periodOf_next hr, Finset.card_filter, sum_copies, Finset.sum_comm, Finset.card_filter,
    Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  set g1 := nextGap R a
  set g2 := nextGap R (a + g1)
  by_cases ha : OpenSeat R a
  swap
  · simp only [ha, false_and, ite_false, mul_zero, add_zero]
    apply Finset.sum_eq_zero
    intro j _
    rw [ite_eq_right_iff]
    rw [open_next_iff hr, open_periodic_mul]; tauto
  have hg1 : ¬ r ∣ g1 := hall a ha
  have hg2 : ¬ r ∣ g2 := hall _ (nextGap_open R a)
  have p2 : 0 < g2 := nextGap_pos _ _
  -- read each copy through the leftover of its seat on r
  have hj : ∀ j, (OpenSeat r (a + j * periodOf R) ∧ nextGap r (a + j * periodOf R) = g) ↔
      (fun b => ¬ r ∣ b ∧ (if r ∣ b + g1 then g1 + g2 else g1) = g) ((a + j * periodOf R) % r) := by
    intro j
    have e1 : nextGap R (a + j * periodOf R) = g1 := nextGap_periodic R a j
    have e2 : nextGap R (a + j * periodOf R + g1) = g2 := by
      rw [show a + j * periodOf R + g1 = a + g1 + j * periodOf R by ring, nextGap_periodic]
    have hstep := nextGap_step hr (a + j * periodOf R) (by rw [e1, e2]; exact hg2)
    rw [e1, e2] at hstep
    have d1 : r ∣ (a + j * periodOf R) % r ↔ r ∣ a + j * periodOf R := Nat.dvd_mod_iff (dvd_refl r)
    have d2 : r ∣ (a + j * periodOf R) % r + g1 ↔ r ∣ a + j * periodOf R + g1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]
    simp only [d1, d2, open_next_iff hr, open_periodic_mul, ha, true_and, hstep]
  simp only [hj]
  have hcs := copies_share r (periodOf R) a hr.1 (next_not_dvd hr)
    (fun b => ¬ r ∣ b ∧ (if r ∣ b + g1 then g1 + g2 else g1) = g)
  beta_reduce at hcs
  rw [← Finset.card_filter, hcs]
  simp only [ha, true_and]
  by_cases e : g1 = g
  · have e' : ¬ g1 + g2 = g := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true e), ite_eq_right_of_eq_false _ _ (eq_false e'), mul_one, add_zero, ← count_two_free r g1 hr0 hg1]
    congr 1; apply Finset.filter_congr; intro b _
    split_ifs <;> simp_all
  · by_cases e' : g1 + g2 = g
    · rw [ite_eq_right_of_eq_false _ _ (eq_false e), ite_eq_left_of_eq_true _ _ (eq_true e'), mul_zero, zero_add, ← count_one_join r g1 hr0 hg1]
      congr 1; apply Finset.filter_congr; intro b _
      split_ifs <;> simp_all
    · rw [ite_eq_right_of_eq_false _ _ (eq_false e), ite_eq_right_of_eq_false _ _ (eq_false e'), mul_zero, add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _
      split_ifs <;> simp_all

/-! ## L10 The gap law at every reach -/

open Classical in
/-- The far gap from seat x for block r: the distance to the first later open seat (at reach R) whose
distance from x is not a multiple of r (0 if there is none). -/
noncomputable def farGap (R r x : ℕ) : ℕ :=
  if h : ∃ d, 0 < d ∧ OpenSeat R (x + d) ∧ ¬ r ∣ d then Nat.find h else 0

/-- When r does not divide the period, a far open seat always exists. -/
theorem exists_far_open (R r x : ℕ) (hP : ¬ r ∣ periodOf R) :
    ∃ d, 0 < d ∧ OpenSeat R (x + d) ∧ ¬ r ∣ d := by
  by_cases hd : r ∣ nextGap R x
  · refine ⟨nextGap R x + 1 * periodOf R, by have := nextGap_pos R x; omega, ?_, ?_⟩
    · rw [← add_assoc, open_periodic_mul]; exact nextGap_open R x
    · intro h; exact hP (by rw [one_mul] at h; exact (Nat.dvd_add_right hd).1 h)
  · exact ⟨nextGap R x, nextGap_pos R x, nextGap_open R x, hd⟩

theorem farGap_spec (R r x : ℕ) (hP : ¬ r ∣ periodOf R) :
    0 < farGap R r x ∧ OpenSeat R (x + farGap R r x) ∧ ¬ r ∣ farGap R r x := by
  classical
  have h := exists_far_open R r x hP
  unfold farGap; rw [dif_pos h]; exact Nat.find_spec h

theorem farGap_min (R r x : ℕ) (hP : ¬ r ∣ periodOf R) (e : ℕ) (he : 0 < e) (hlt : e < farGap R r x)
    (ho : OpenSeat R (x + e)) : r ∣ e := by
  classical
  have h := exists_far_open R r x hP
  unfold farGap at hlt; rw [dif_pos h] at hlt
  by_contra hn
  exact Nat.find_min h hlt ⟨he, ho, hn⟩

/-- The far gap is fixed by its properties: positive, open at its end, not a multiple of r, and every
nearer open seat at a multiple of r. -/
theorem farGap_eq (R r x d : ℕ) (hP : ¬ r ∣ periodOf R) (hd : 0 < d) (ho : OpenSeat R (x + d))
    (hn : ¬ r ∣ d) (hm : ∀ e, 0 < e → e < d → OpenSeat R (x + e) → r ∣ e) : farGap R r x = d := by
  obtain ⟨f0, f1, f2⟩ := farGap_spec R r x hP
  rcases lt_trichotomy (farGap R r x) d with h | h | h
  · exact absurd (hm _ f0 h f1) f2
  · exact h
  · exact absurd (farGap_min R r x hP d hd h ho) hn

theorem farGap_periodic (R r x k : ℕ) (hP : ¬ r ∣ periodOf R) :
    farGap R r (x + k * periodOf R) = farGap R r x := by
  obtain ⟨f0, f1, f2⟩ := farGap_spec R r x hP
  apply farGap_eq R r _ _ hP f0
  · rw [show x + k * periodOf R + farGap R r x = x + farGap R r x + k * periodOf R by ring,
      open_periodic_mul]; exact f1
  · exact f2
  · intro e he hlt ho
    rw [show x + k * periodOf R + e = x + e + k * periodOf R by ring, open_periodic_mul] at ho
    exact farGap_min R r x hP e he hlt ho

/-- STRIKE STEP AT EVERY REACH: when block r is laid, the gap from seat a stays g1 if r does not land on
its end; if r lands there, the gap runs on to the first open seat whose distance from the struck seat is
not a multiple of r (every open seat in between, at a multiple of r, is struck too). -/
theorem nextGap_step_far {R r : ℕ} (hr : IsNextBlock R r) (a : ℕ) :
    nextGap r a = if r ∣ a + nextGap R a then nextGap R a + farGap R r (a + nextGap R a)
      else nextGap R a := by
  set g1 := nextGap R a
  have hP := next_not_dvd hr
  obtain ⟨f0, f1, f2⟩ := farGap_spec R r (a + g1) hP
  set F := farGap R r (a + g1)
  have o1 : OpenSeat R (a + g1) := nextGap_open R a
  have m1 := nextGap_min R a
  have p1 := nextGap_pos R a
  split_ifs with hd
  · apply nextGap_eq _ _ _ (by omega)
    · rw [open_next_iff hr, ← add_assoc]
      exact ⟨f1, fun h => f2 ((Nat.dvd_add_right hd).1 h)⟩
    · intro e he hlt
      rw [open_next_iff hr]
      rintro ⟨ho, hnd⟩
      rcases lt_trichotomy e g1 with h | rfl | h
      · exact m1 e he h ho
      · exact hnd hd
      · have ho' : OpenSeat R (a + g1 + (e - g1)) := by
          rwa [show a + g1 + (e - g1) = a + e by omega]
        have := farGap_min R r (a + g1) hP (e - g1) (by omega) (by omega) ho'
        exact hnd (by rw [show a + e = a + g1 + (e - g1) by omega]; exact Nat.dvd_add hd this)
  · apply nextGap_eq _ _ _ p1
    · rw [open_next_iff hr]; exact ⟨o1, hd⟩
    · intro e he hlt
      rw [open_next_iff hr]
      exact fun h => m1 e he hlt h.1

/-- On one block r, the leftovers r does not land on number r - 1. -/
theorem count_free (r : ℕ) (hr : 0 < r) : ((Finset.range r).filter (fun b => ¬ r ∣ b)).card = r - 1 := by
  have key : (Finset.range r).filter (fun b => r ∣ b) = {0} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, h⟩; exact Nat.eq_zero_of_dvd_of_lt h hb
    · rintro rfl; exact ⟨hr, dvd_zero r⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range r) (fun b => r ∣ b)
  rw [key, Finset.card_singleton, Finset.card_range] at hsum; omega

/-- The joined gaps at the new block: from each open seat whose gap is not a multiple of r, the gap
together with the far gap from its end. -/
noncomputable def joinCount (R r g : ℕ) : ℕ :=
  ((Finset.range (periodOf R)).filter (fun a => OpenSeat R a ∧ ¬ r ∣ nextGap R a ∧
    nextGap R a + farGap R r (a + nextGap R a) = g)).card

/-- L10 THE GAP LAW AT EVERY REACH (no hypothesis): with r the next block after R, the gaps of size g at
reach r number (r - 1) times the gaps of size g before when r divides g, (r - 2) times them otherwise,
plus the joined gaps of size g. -/
theorem gap_law_every_reach {R r : ℕ} (hr : IsNextBlock R r) (g : ℕ) :
    gapCount r g = (if r ∣ g then r - 1 else r - 2) * gapCount R g + joinCount R r g := by
  have hP := periodOf_pos R
  have hPr := next_not_dvd hr
  have hr0 : 0 < r := hr.1.pos
  set c := if r ∣ g then r - 1 else r - 2 with hc
  unfold gapCount joinCount
  rw [periodOf_next hr, Finset.card_filter, sum_copies, Finset.sum_comm, Finset.card_filter,
    Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  set g1 := nextGap R a
  set F := farGap R r (a + g1)
  have pF := (farGap_spec R r (a + g1) hPr).1
  by_cases ha : OpenSeat R a
  swap
  · simp only [ha, false_and, ite_false, mul_zero, add_zero]
    apply Finset.sum_eq_zero
    intro j _
    rw [ite_eq_right_iff]
    rw [open_next_iff hr, open_periodic_mul]; tauto
  have hj : ∀ j, (OpenSeat r (a + j * periodOf R) ∧ nextGap r (a + j * periodOf R) = g) ↔
      (fun b => ¬ r ∣ b ∧ (if r ∣ b + g1 then g1 + F else g1) = g) ((a + j * periodOf R) % r) := by
    intro j
    have e1 : nextGap R (a + j * periodOf R) = g1 := nextGap_periodic R a j
    have e2 : farGap R r (a + j * periodOf R + g1) = F := by
      rw [show a + j * periodOf R + g1 = a + g1 + j * periodOf R by ring, farGap_periodic _ _ _ _ hPr]
    have hstep := nextGap_step_far hr (a + j * periodOf R)
    rw [e1, e2] at hstep
    have d1 : r ∣ (a + j * periodOf R) % r ↔ r ∣ a + j * periodOf R := Nat.dvd_mod_iff (dvd_refl r)
    have d2 : r ∣ (a + j * periodOf R) % r + g1 ↔ r ∣ a + j * periodOf R + g1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]
    simp only [d1, d2, open_next_iff hr, open_periodic_mul, ha, true_and, hstep]
  simp only [hj]
  have hcs := copies_share r (periodOf R) a hr.1 hPr
    (fun b => ¬ r ∣ b ∧ (if r ∣ b + g1 then g1 + F else g1) = g)
  beta_reduce at hcs
  rw [← Finset.card_filter, hcs]
  simp only [ha, true_and]
  by_cases hd : r ∣ g1
  · -- a gap that is a multiple of r: never joined, kept in r - 1 copies
    have hsame : ∀ b, (r ∣ b + g1 ↔ r ∣ b) := fun b => (Nat.dvd_add_left hd)
    by_cases e : g1 = g
    · have hcg : c = r - 1 := by rw [hc, if_pos (e ▸ hd)]
      rw [if_pos e, if_neg (fun h => h.1 hd), hcg, mul_one, add_zero, ← count_free r hr0]
      congr 1; apply Finset.filter_congr; intro b _
      constructor
      · rintro ⟨h1, -⟩; exact h1
      · intro h1; exact ⟨h1, by rw [if_neg (fun h => h1 ((hsame b).1 h))]; exact e⟩
    · rw [if_neg e, if_neg (fun h => h.1 hd), mul_zero, add_zero, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro b _ ⟨h1, h2⟩
      rw [if_neg (fun h => h1 ((hsame b).1 h))] at h2; exact e h2
  · by_cases e : g1 = g
    · have e' : ¬ g1 + F = g := by omega
      have hcg : c = r - 2 := by rw [hc, if_neg (e ▸ hd)]
      rw [if_pos e, if_neg (fun h => e' h.2), hcg, mul_one, add_zero, ← count_two_free r g1 hr0 hd]
      congr 1; apply Finset.filter_congr; intro b _
      split_ifs <;> simp_all
    · by_cases e' : g1 + F = g
      · rw [if_neg e, if_pos ⟨hd, e'⟩, mul_zero, zero_add, ← count_one_join r g1 hr0 hd]
        congr 1; apply Finset.filter_congr; intro b _
        split_ifs <;> simp_all
      · rw [if_neg e, if_neg (fun h => e' h.2), mul_zero, add_zero, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro b _
        split_ifs <;> simp_all

/-- When no old gap is a multiple of r, the far gap from the end of a gap is the next gap, so the joined
gaps are the neighbouring pairs and the law at every reach is `gap_law`. -/
theorem joinCount_eq_pairCount {R r : ℕ} (hr : IsNextBlock R r)
    (hgaps : ∀ b < periodOf R, OpenSeat R b → ¬ r ∣ nextGap R b) (g : ℕ) :
    joinCount R r g = pairCount R g := by
  have hP := periodOf_pos R
  have hPr := next_not_dvd hr
  have hall : ∀ b, OpenSeat R b → ¬ r ∣ nextGap R b := by
    intro b hb
    rw [← nextGap_mod]
    apply hgaps _ (Nat.mod_lt _ hP)
    rwa [← open_periodic_mul R (b % periodOf R) (b / periodOf R), mul_comm, Nat.mod_add_div]
  unfold joinCount pairCount
  congr 1; apply Finset.filter_congr; intro a _
  constructor
  · rintro ⟨ha, -, h⟩
    refine ⟨ha, ?_⟩
    have hf : farGap R r (a + nextGap R a) = nextGap R (a + nextGap R a) :=
      farGap_eq R r _ _ hPr (nextGap_pos _ _) (nextGap_open _ _) (hall _ (nextGap_open R a))
        (fun e he hlt ho => absurd ho (nextGap_min _ _ e he hlt))
    rw [← hf]; exact h
  · rintro ⟨ha, h⟩
    refine ⟨ha, hall a ha, ?_⟩
    have hf : farGap R r (a + nextGap R a) = nextGap R (a + nextGap R a) :=
      farGap_eq R r _ _ hPr (nextGap_pos _ _) (nextGap_open _ _) (hall _ (nextGap_open R a))
        (fun e he hlt ho => absurd ho (nextGap_min _ _ e he hlt))
    rw [hf]; exact h

/-! ## L10 The gap list itself -/

/-- The count of g in the cyclic gap list is the number of open seats of the period with gap g. -/
theorem gapList_count (R g : ℕ) : (gapList R).count g = gapCount R g := by
  unfold gapList openList gapCount
  rw [← Multiset.coe_count, ← Multiset.map_coe, Finset.sort_eq, Multiset.count_map,
    ← Finset.filter_val, Finset.filter_filter]
  simp only [Finset.card_val]
  congr 1; apply Finset.filter_congr; intro a _; rw [eq_comm]

/-- The cyclic gap list holds one gap per open seat of the period. -/
theorem gapList_length (R : ℕ) :
    (gapList R).length = ((Finset.range (periodOf R)).filter (OpenSeat R)).card := by
  simp [gapList, openList]

/-- L10 THE NUMBER OF GAPS: laying block r multiplies the number of gaps by r - 1. -/
theorem gapList_length_next {R r : ℕ} (hr : IsNextBlock R r) :
    (gapList r).length = (r - 1) * (gapList R).length := by
  rw [gapList_length, gapList_length, nest_count hr]

/-! ## L6 The wave about its zeros and over the half period -/

/-- L6 ZERO MIRROR: the wave of block r turns over about every zero 2 m r. -/
theorem wave_zero_mirror (r m N : ℕ) (hr : 0 < r) (h : N ≤ 2 * m * r) :
    wave (2 * m * r - N) r = - wave N r := by
  by_cases h0 : N % r = 0
  · have : (2 * m * r - N) % r = 0 := by
      have hd : r ∣ N := Nat.dvd_of_mod_eq_zero h0
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Dvd.intro_left _ rfl) hd)
    simp [wave, h0, this]
  have hN := Nat.div_add_mod N r
  set q := N / r
  set s := N % r
  have hs : s < r := Nat.mod_lt _ hr
  have hs0 : 0 < s := Nat.pos_of_ne_zero h0
  have hq : q < 2 * m := by
    by_contra hc
    have : r * (2 * m) ≤ r * q := Nat.mul_le_mul_left r (by omega)
    have : 2 * m * r = r * (2 * m) := by ring
    omega
  have key : 2 * m * r - N = (r - s) + r * (2 * m - q - 1) := by
    have e : r * (2 * m) = r * (2 * m - q - 1) + r * q + r := by
      rw [← mul_add, ← mul_add_one]; congr 1; omega
    have : 2 * m * r = r * (2 * m) := by ring
    omega
  have hm : (2 * m * r - N) % r = r - s := by
    rw [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hd : (2 * m * r - N) / r = 2 * m - q - 1 := by
    rw [key, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]
  unfold wave
  rw [hm, hd, show N % r = s from rfl, show N / r = q from rfl]
  simp only [show r - s ≠ 0 by omega, h0, ↓reduceIte]
  rcases Nat.mod_two_eq_zero_or_one q with e | e
  · have : (2 * m - q - 1) % 2 = 1 := by omega
    simp [e, this]
  · have : (2 * m - q - 1) % 2 = 0 := by omega
    simp [e, this]

/-- The wave of block r repeats over any number of its periods 2 r. -/
theorem wave_periodic_mul (r N k : ℕ) (hr : 0 < r) : wave (N + k * (2 * r)) r = wave N r := by
  induction k with
  | zero => simp
  | succ k ih => rw [add_mul, one_mul, ← add_assoc, wave_periodic r _ hr, ih]

/-- L6 HALF PERIOD (general form): if block r lands on Pp an odd number of times, a shift by Pp turns the
wave of r over. -/
theorem wave_shift_odd_multiple (r Pp N : ℕ) (hr : 0 < r) (hd : r ∣ Pp) (hodd : Pp / r % 2 = 1) :
    wave (N + Pp) r = - wave N r := by
  obtain ⟨c, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hr] at hodd
  obtain ⟨k, rfl⟩ : ∃ k, c = 2 * k + 1 := ⟨c / 2, by omega⟩
  rw [show N + r * (2 * k + 1) = N + k * (2 * r) + r by ring, wave_shift r _ hr,
    wave_periodic_mul r N k hr]

/-- Every odd block up to R lands on the blocks' own period. -/
theorem dvd_halfPeriod {R r : ℕ} (hp : r.Prime) (h2 : r ≠ 2) (h : r ≤ R) : r ∣ halfPeriod R :=
  Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨h2, mem_blocksTo.2 ⟨hp, h⟩⟩)

/-- L6 HALF PERIOD: a shift by the half period P_R / 2 = 3 * 5 * ... * R turns the wave of every odd block
up to R over. -/
theorem wave_half_period (R r N : ℕ) (hp : r.Prime) (h2 : r ≠ 2) (h : r ≤ R) :
    wave (N + halfPeriod R) r = - wave N r := by
  have hd := dvd_halfPeriod hp h2 h
  apply wave_shift_odd_multiple r _ N hp.pos hd
  obtain ⟨c, hc⟩ := hd
  have ho := halfPeriod_odd R
  rw [hc, Nat.mul_div_cancel_left _ hp.pos]
  rw [hc, Nat.mul_mod] at ho
  rcases Nat.mod_two_eq_zero_or_one c with e | e
  · rw [e, mul_zero] at ho; simp at ho
  · exact e

/-- L6 HALF PERIOD: the shift by the half period keeps the hand of every odd block up to R. -/
theorem hand_half_period (R r N : ℕ) (hp : r.Prime) (h2 : r ≠ 2) (h : r ≤ R) :
    signedHand (N + halfPeriod R) r = signedHand N r := by
  have ho : r % 2 = 1 := by
    rcases hp.eq_two_or_odd with e | e
    · exact absurd e h2
    · exact e
  obtain ⟨c, hc⟩ := dvd_halfPeriod hp h2 h
  exact hand_eq_of_mod_eq ho (by rw [hc, Nat.add_mul_mod_self_left])

/-! ## L3 The gap list is its own mirror -/

/-- L3 GAP MIRROR: the gap g from an open seat a (with a + g inside the period) comes back as the gap from
the mirror seat P - (a + g) to the mirror seat P - a. -/
theorem gap_mirror (R a : ℕ) (ha : OpenSeat R a) (h : a + nextGap R a ≤ periodOf R) :
    nextGap R (periodOf R - (a + nextGap R a)) = nextGap R a := by
  set g := nextGap R a
  apply nextGap_eq _ _ _ (nextGap_pos R a)
  · rw [show periodOf R - (a + g) + g = periodOf R - a by omega, open_mirror R a (by omega)]
    exact ha
  · intro e he hlt
    rw [show periodOf R - (a + g) + e = periodOf R - (a + (g - e)) by omega,
      open_mirror R _ (by omega)]
    exact nextGap_min R a (g - e) (by omega) (by omega)

/-- Seat 0 is not open from reach 2 on. -/
theorem zero_not_open (R : ℕ) (h : 2 ≤ R) : ¬ OpenSeat R 0 :=
  fun ho => ho 2 Nat.prime_two h ((LongHand.clean_iff_dvd _ _).2 (dvd_zero 2))

theorem two_le_periodOf (R : ℕ) (h : 2 ≤ R) : 2 ≤ periodOf R :=
  Nat.le_of_dvd (periodOf_pos R) (dvd_periodOf Nat.prime_two h)

theorem mem_openList {R a : ℕ} : a ∈ openList R ↔ a < periodOf R ∧ OpenSeat R a := by
  simp [openList]

/-- L3 on the list: from reach 2 on, the open seats of the period read backward are their mirrors. -/
theorem openList_reverse (R : ℕ) (h : 2 ≤ R) :
    (openList R).reverse = (openList R).map (fun x => periodOf R - x) := by
  set P := periodOf R
  have hP := two_le_periodOf R h
  have hs : (openList R).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : (openList R).Nodup := Finset.sort_nodup _ _
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
  · rw [List.pairwise_reverse]; exact hs
  · rw [List.pairwise_map]
    exact hs.imp (fun {a b} hab => Nat.sub_le_sub_left hab P)
  · rw [List.perm_ext_iff_of_nodup (List.nodup_reverse.2 hnd)]
    · intro x
      rw [List.mem_reverse, List.mem_map]
      simp only [mem_openList]
      constructor
      · rintro ⟨hx, ho⟩
        have hx0 : x ≠ 0 := fun h0 => zero_not_open R h (h0 ▸ ho)
        refine ⟨P - x, ⟨by omega, (open_mirror R x hx.le).2 ho⟩, by omega⟩
      · rintro ⟨y, ⟨hy, ho⟩, rfl⟩
        have hy0 : y ≠ 0 := fun h0 => zero_not_open R h (h0 ▸ ho)
        exact ⟨by omega, (open_mirror R y hy.le).2 ho⟩
    · apply hnd.map_on
      intro x hx y hy hxy
      rw [mem_openList] at hx hy
      omega

/-- L3 GAP PALINDROME: from reach 2 on, the gaps between neighbouring open seats of one period (read from
the first open seat, seat 1, to the last, P - 1) read the same in both directions. -/
theorem innerGaps_palindrome (R : ℕ) (h : 2 ≤ R) :
    (innerGaps (openList R)).reverse = innerGaps (openList R) := by
  set l := openList R
  set P := periodOf R
  have hrev := openList_reverse R h
  have hs : l.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hle : ∀ i, l.getD i 0 ≤ P := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge i l.length with hi | hi
    · rw [List.getElem?_eq_getElem hi, Option.getD_some]
      exact (mem_openList.1 (List.getElem_mem hi)).1.le
    · rw [List.getElem?_eq_none hi]; simp
  have hmir : ∀ i, i < l.length → l.getD (l.length - 1 - i) 0 = P - l.getD i 0 := by
    intro i hi
    have := congrArg (fun m => m.getD i 0) hrev
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hi,
      List.getElem?_map] at this
    rw [List.getD_eq_getElem?_getD, this, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]; rfl
  have hmono : ∀ i, i + 1 < l.length → l.getD i 0 ≤ l.getD (i + 1) 0 := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (by omega : i < l.length)]
    exact List.pairwise_iff_getElem.1 hs i (i + 1) (by omega) hi (by omega)
  unfold innerGaps
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_reverse, List.length_map, List.length_range] at h1 h2
  rw [List.getElem_reverse, List.getElem_map, List.getElem_map, List.getElem_range,
    List.getElem_range]
  simp only [List.length_map, List.length_range]
  have a1 := hmir (i + 1) (by omega)
  have a2 := hmir i (by omega)
  rw [show l.length - 1 - 1 - i + 1 = l.length - 1 - i by omega,
    show l.length - 1 - 1 - i = l.length - 1 - (i + 1) by omega, a1, a2]
  have := hmono i (by omega)
  have := hle (i + 1)
  omega

/-! ## L13 The centres: the walls of P / 2 and of 0 -/

theorem three_dvd_halfPeriod (R : ℕ) (h : 3 ≤ R) : 3 ∣ halfPeriod R :=
  dvd_halfPeriod Nat.prime_three (by norm_num) h

theorem even_not_open (R N : ℕ) (h : 2 ≤ R) (hN : 2 ∣ N) : ¬ OpenSeat R N :=
  fun ho => ho 2 Nat.prime_two h ((LongHand.clean_iff_dvd _ _).2 hN)

/-- L13 THE CENTRE P / 2: from reach 3 on, the seats P/2 - 2 and P/2 + 2 are open. -/
theorem centre_half_open (R : ℕ) (h : 3 ≤ R) :
    OpenSeat R (halfPeriod R - 2) ∧ OpenSeat R (halfPeriod R + 2) := by
  have hP := periodOf_eq_two_mul R (by omega)
  have hodd := halfPeriod_odd R
  have h3 := Nat.le_of_dvd (by omega) (three_dvd_halfPeriod R h)
  have hplus : OpenSeat R (halfPeriod R + 2) := by
    rw [(centres_of_period R 2 (by omega)).2]
    exact ⟨rfl, (Nat.coprime_two_left).2 (Nat.odd_iff.2 hodd)⟩
  refine ⟨?_, hplus⟩
  rw [show halfPeriod R - 2 = periodOf R - (halfPeriod R + 2) by omega, open_mirror R _ (by omega)]
  exact hplus

/-- L13 THE CENTRE GAP AT P / 2 IS 4: from reach 3 on, the gap from P/2 - 2 to the next open seat is 4. -/
theorem centre_half_gap (R : ℕ) (h : 3 ≤ R) : nextGap R (halfPeriod R - 2) = 4 := by
  have hodd := halfPeriod_odd R
  have h3 := three_dvd_halfPeriod R h
  have h3' := Nat.le_of_dvd (by omega) h3
  apply nextGap_eq _ _ _ (by norm_num)
  · rw [show halfPeriod R - 2 + 4 = halfPeriod R + 2 by omega]; exact (centre_half_open R h).2
  · intro e he hlt
    interval_cases e
    · exact even_not_open R _ (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
    · rw [show halfPeriod R - 2 + 2 = halfPeriod R by omega]
      exact fun ho => ho 3 Nat.prime_three h ((LongHand.clean_iff_dvd _ _).2 h3)
    · exact even_not_open R _ (by omega) (Nat.dvd_of_mod_eq_zero (by omega))

/-- L13 THE CENTRE 0 (= P): from reach 2 on, the seats P - 1 and P + 1 are open. -/
theorem centre_zero_open (R : ℕ) (h : 2 ≤ R) :
    OpenSeat R (periodOf R - 1) ∧ OpenSeat R (periodOf R + 1) := by
  have hP := two_le_periodOf R h
  refine ⟨(open_mirror R 1 (by omega)).2 (one_open R), ?_⟩
  rw [add_comm, open_periodic]; exact one_open R

/-- L13 THE GAP ACROSS 0 IS 2: from reach 2 on, the gap from P - 1 to the next open seat is 2. -/
theorem centre_zero_gap (R : ℕ) (h : 2 ≤ R) : nextGap R (periodOf R - 1) = 2 := by
  have hP := two_le_periodOf R h
  apply nextGap_eq _ _ _ (by norm_num)
  · rw [show periodOf R - 1 + 2 = periodOf R + 1 by omega]; exact (centre_zero_open R h).2
  · intro e he hlt
    have : e = 1 := by omega
    subst this
    rw [show periodOf R - 1 + 1 = periodOf R by omega]
    exact even_not_open R _ h (dvd_periodOf Nat.prime_two h)

/-! ## L15 The prime account of the wing lead -/

/-- L15 THE EXACT ACCOUNT: from reach 3 on, over one period the open primes on the wing 6j-1 minus those on
the wing 6j+1 equal the open seats that are not primes on the wing 6j+1 minus those on the wing 6j-1. -/
theorem prime_wing_account (R : ℕ) (h3 : 3 ≤ R) :
    (((Finset.range (periodOf R)).filter (fun N => OpenSeat R N ∧ N % 6 = 5 ∧ N.Prime)).card : ℤ)
      - ((Finset.range (periodOf R)).filter (fun N => OpenSeat R N ∧ N % 6 = 1 ∧ N.Prime)).card
      = ((Finset.range (periodOf R)).filter (fun N => OpenSeat R N ∧ N % 6 = 1 ∧ ¬ N.Prime)).card
      - ((Finset.range (periodOf R)).filter (fun N => OpenSeat R N ∧ N % 6 = 5 ∧ ¬ N.Prime)).card := by
  have hb := wing_balance_open R h3
  have split : ∀ w, ((Finset.range (periodOf R)).filter (fun N => OpenSeat R N ∧ N % 6 = w)).card
      = ((Finset.range (periodOf R)).filter (fun N => OpenSeat R N ∧ N % 6 = w ∧ N.Prime)).card
        + ((Finset.range (periodOf R)).filter (fun N => OpenSeat R N ∧ N % 6 = w ∧ ¬ N.Prime)).card := by
    intro w
    rw [← Finset.card_filter_add_card_filter_not (s := (Finset.range (periodOf R)).filter
      (fun N => OpenSeat R N ∧ N % 6 = w)) (fun N => N.Prime), Finset.filter_filter,
      Finset.filter_filter]
    simp only [and_assoc]
  rw [split 1, split 5] at hb
  omega

end PeriodicityGaps

#print axioms PeriodicityGaps.nextGap_eq
#print axioms PeriodicityGaps.nextGap_periodic
#print axioms PeriodicityGaps.nextGap_step
#print axioms PeriodicityGaps.gap_law
#print axioms PeriodicityGaps.gapList_count
#print axioms PeriodicityGaps.gapList_length_next
#print axioms PeriodicityGaps.wave_zero_mirror
#print axioms PeriodicityGaps.wave_shift_odd_multiple
#print axioms PeriodicityGaps.wave_half_period
#print axioms PeriodicityGaps.hand_half_period
#print axioms PeriodicityGaps.gap_mirror
#print axioms PeriodicityGaps.openList_reverse
#print axioms PeriodicityGaps.innerGaps_palindrome
#print axioms PeriodicityGaps.centre_half_open
#print axioms PeriodicityGaps.centre_half_gap
#print axioms PeriodicityGaps.centre_zero_open
#print axioms PeriodicityGaps.centre_zero_gap
#print axioms PeriodicityGaps.prime_wing_account
#print axioms PeriodicityGaps.gap_law_every_reach
#print axioms PeriodicityGaps.joinCount_eq_pairCount
