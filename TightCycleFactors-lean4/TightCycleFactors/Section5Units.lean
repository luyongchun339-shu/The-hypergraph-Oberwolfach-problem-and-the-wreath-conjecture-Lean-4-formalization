/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section5Units.lean`: Section 5 of the paper, "Proof of Lemma 3.2" — Stage 2: the
distribution of the units of a row among its remaining cycles.

"Beginning with the chosen block, we go through the units in their cyclic order and distribute
them among the remaining cycles in a fixed order.  Each cycle in turn receives the longest
initial segment of the remaining sequence of units that fits within the cycle.  This segment may
be empty.  All `m` units are distributed in this way.  Indeed, if any unit were left over, each
cycle would have fewer than `ℓ₂` unused vertices, since the next unit did not fit.  The units
already distributed would then have more than `h_i - ℓ₂ ν_i ≥ n_i` vertices in total, which is
impossible.

Consider a cycle which receives a nonempty sequence of units.  The gap of its last unit is
called *marked*.  We redirect this gap so that it ends at the first block of the sequence, and
we add to its word as many letters as the cycle has vertices outside its units.  …  Before the
redirection, the marked gap ended at the first block of the next nonempty sequence.  Hence, the
marked gaps of a row end at the same blocks as before, possibly in a different order."

This file treats the distribution as a statement about numbers: the units are numbered
`0, …, M-1` in their cyclic order, beginning with the chosen block; `u q` is the number of
vertices of the unit `q`; the cycles are numbered `0, …, N-1` in their fixed order, and `cap j`
is the number of vertices of the cycle `j` (and `cap j = 0` for the cycles which receive no
units, namely the cycles of length `k+1` which are set aside in Stage 1).  These data form a
`Distr`.

* `Distr.start j` is the number of units which are distributed among the cycles before the
  cycle `j`, so that the cycle `j` receives the units `start j, …, start (j+1) - 1`;
* `Distr.start_N`: all units are distributed;
* `Distr.cycOf q` is the cycle which receives the unit `q`, and `Distr.off q` is the number of
  vertices of the units which precede the unit `q` in its cycle;
* `Distr.IsLast q`: the unit `q` is the last unit of its cycle, that is, its gap is marked;
* `Distr.ulen q` is the number of vertices of the unit `q` after the letters have been added to
  the words in the marked gaps;
* `Distr.next q` is the unit whose block follows the word of the unit `q` after the
  redirection: `q + 1` if the gap of `q` is not marked, and the first unit of the cycle of `q`
  otherwise.  `Distr.next_bijOn`: the gaps end at the same blocks as before, in a different
  order;
* `Distr.exists_pos` and `Distr.pos_unique`: every vertex of a cycle which receives units
  belongs to exactly one of its units.
-/
module

public import TightCycleFactors.Lemmas
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

/-! ## Sums of the lengths of consecutive units -/

/-- The number of vertices of the units `f, f+1, …, f+j-1`. -/
def unitsLen (u : ℕ → ℕ) (f j : ℕ) : ℕ :=
  ∑ q ∈ range j, u (f + q)

lemma unitsLen_zero (u : ℕ → ℕ) (f : ℕ) : unitsLen u f 0 = 0 := by
  unfold unitsLen
  rw [range_zero, sum_empty]

lemma unitsLen_succ (u : ℕ → ℕ) (f j : ℕ) :
    unitsLen u f (j + 1) = unitsLen u f j + u (f + j) := by
  unfold unitsLen
  rw [sum_range_succ]

lemma unitsLen_add (u : ℕ → ℕ) (f i j : ℕ) :
    unitsLen u f (i + j) = unitsLen u f i + unitsLen u (f + i) j := by
  induction j with
  | zero => rw [add_zero, unitsLen_zero, add_zero]
  | succ j ih =>
    rw [← add_assoc, unitsLen_succ, ih, unitsLen_succ, add_assoc, add_assoc]

lemma unitsLen_le_of_le (u : ℕ → ℕ) (f : ℕ) {i j : ℕ} (h : i ≤ j) :
    unitsLen u f i ≤ unitsLen u f j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [unitsLen_add]
  exact Nat.le_add_right _ _

lemma unitsLen_lt_of_lt {u : ℕ → ℕ} (hu : ∀ q, 0 < u q) (f : ℕ) {i j : ℕ} (h : i < j) :
    unitsLen u f i < unitsLen u f j := by
  have h1 : unitsLen u f (i + 1) ≤ unitsLen u f j := unitsLen_le_of_le u f h
  rw [unitsLen_succ] at h1
  have h2 := hu (f + i)
  omega

lemma unitsLen_le_iff {u : ℕ → ℕ} (hu : ∀ q, 0 < u q) (f : ℕ) {i j : ℕ} :
    unitsLen u f i ≤ unitsLen u f j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra h1
    have h2 := unitsLen_lt_of_lt hu f (not_le.1 h1)
    omega
  · exact unitsLen_le_of_le u f

/-! ## The longest initial segment which fits -/

/-- "the longest initial segment of the remaining sequence of units that fits within the cycle":
the number of units of this segment, when the units `0, …, f-1` have been distributed before and
the cycle has `L` vertices. -/
def fitCount (u : ℕ → ℕ) (M f L : ℕ) : ℕ :=
  Nat.findGreatest (fun j => unitsLen u f j ≤ L) (M - f)

lemma fitCount_le (u : ℕ → ℕ) (M f L : ℕ) : fitCount u M f L ≤ M - f :=
  Nat.findGreatest_le _

lemma unitsLen_fitCount_le (u : ℕ → ℕ) (M f L : ℕ) :
    unitsLen u f (fitCount u M f L) ≤ L :=
  Nat.findGreatest_spec (P := fun j => unitsLen u f j ≤ L) (Nat.zero_le _)
    (by rw [unitsLen_zero]; exact Nat.zero_le _)

lemma lt_unitsLen_of_fitCount_lt {u : ℕ → ℕ} {M f L j : ℕ} (h1 : fitCount u M f L < j)
    (h2 : j ≤ M - f) : L < unitsLen u f j :=
  not_le.1 (Nat.findGreatest_is_greatest (P := fun j => unitsLen u f j ≤ L) h1 h2)

/-! ## The distribution -/

/-- The data of the distribution of the units of a row among its cycles. -/
structure Distr where
  /-- the number of units -/
  M : ℕ
  /-- the number of vertices of each unit -/
  u : ℕ → ℕ
  /-- the number of cycles -/
  N : ℕ
  /-- the number of vertices of each cycle (and `0` for the cycles which receive no units) -/
  cap : ℕ → ℕ

namespace Distr

variable (D : Distr)

/-- The number of units which are distributed among the cycles `0, …, j-1`. -/
def start : ℕ → ℕ
  | 0 => 0
  | j + 1 => start j + fitCount D.u D.M (start j) (D.cap j)

lemma start_zero : D.start 0 = 0 := rfl

lemma start_succ (j : ℕ) :
    D.start (j + 1) = D.start j + fitCount D.u D.M (D.start j) (D.cap j) := rfl

lemma start_le (j : ℕ) : D.start j ≤ D.M := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h := fitCount_le D.u D.M (D.start j) (D.cap j)
    rw [start_succ]
    omega

lemma start_mono {i j : ℕ} (h : i ≤ j) : D.start i ≤ D.start j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (by rw [start_succ]; exact Nat.le_add_right _ _)

/-- The units of the cycle `j` fit within the cycle. -/
lemma unitsLen_start_le (j : ℕ) :
    unitsLen D.u (D.start j) (D.start (j + 1) - D.start j) ≤ D.cap j := by
  rw [start_succ, Nat.add_sub_cancel_left]
  exact unitsLen_fitCount_le _ _ _ _

lemma unitsLen_start_succ (j : ℕ) :
    unitsLen D.u 0 (D.start (j + 1)) =
      unitsLen D.u 0 (D.start j) + unitsLen D.u (D.start j) (D.start (j + 1) - D.start j) := by
  have h := D.start_mono (Nat.le_add_right j 1)
  have h1 : D.start (j + 1) = D.start j + (D.start (j + 1) - D.start j) := by omega
  conv_lhs => rw [h1]
  rw [unitsLen_add, zero_add]

/-- The hypotheses of the distribution: every unit has at least one and at most `ℓ` vertices,
and the units have at most `h - ℓ ν` vertices in total, where `h` is the number of vertices of
the cycles which may receive units and `ν` is the number of these cycles.  (In the paper,
`ℓ = ℓ₂` and the hypothesis is `n_i ≤ h_i - ℓ₂ ν_i`, equation (5.4).) -/
structure Valid (D : Distr) (ℓ : ℕ) : Prop where
  u_pos : ∀ q, 0 < D.u q
  u_le : ∀ q, D.u q ≤ ℓ
  fit : unitsLen D.u 0 D.M + ℓ * ((range D.N).filter fun j => D.cap j ≠ 0).card ≤
    ∑ j ∈ range D.N, D.cap j

variable {D} {ℓ : ℕ}

/-- **"All `m` units are distributed in this way."** -/
theorem start_N (hD : D.Valid ℓ) : D.start D.N = D.M := by
  by_contra hne
  have hlt : D.start D.N < D.M := lt_of_le_of_ne (D.start_le D.N) hne
  -- "each cycle would have fewer than `ℓ₂` unused vertices, since the next unit did not fit"
  have key : ∀ j, j ≤ D.N → ∑ i ∈ range j, D.cap i ≤
      unitsLen D.u 0 (D.start j) + ℓ * ((range j).filter fun i => D.cap i ≠ 0).card := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [range_zero, sum_empty]
      exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      rw [sum_range_succ, unitsLen_start_succ, range_add_one, filter_insert]
      by_cases hc : D.cap j = 0
      · rw [ite_eq_right (not_not.2 hc), hc]
        omega
      · rw [ite_eq_left hc, card_insert_of_notMem (by simp)]
        have h1 : D.start (j + 1) < D.M := lt_of_le_of_lt (D.start_mono hj) hlt
        have h2 : D.cap j < unitsLen D.u (D.start j) (D.start (j + 1) - D.start j + 1) := by
          apply lt_unitsLen_of_fitCount_lt (M := D.M)
          · rw [start_succ, Nat.add_sub_cancel_left]
            exact Nat.lt_succ_self _
          · have := D.start_mono (Nat.le_add_right j 1)
            omega
        rw [unitsLen_succ] at h2
        have h3 := hD.u_le (D.start j + (D.start (j + 1) - D.start j))
        rw [Nat.mul_succ]
        omega
  have h1 := key D.N le_rfl
  have h2 : unitsLen D.u 0 (D.start D.N) < unitsLen D.u 0 D.M := unitsLen_lt_of_lt hD.u_pos 0 hlt
  have h3 := hD.fit
  omega

variable (D)

/-- The cycle which receives the unit `q`. -/
def cycOf (q : ℕ) : ℕ :=
  Nat.findGreatest (fun j => D.start j ≤ q) D.N

/-- The number of vertices of the units which precede the unit `q` in its cycle: the position
of the first vertex of the unit `q`, when the positions of its cycle are counted from the first
vertex of the first unit of the cycle. -/
def off (q : ℕ) : ℕ :=
  unitsLen D.u (D.start (D.cycOf q)) (q - D.start (D.cycOf q))

/-- The unit `q` is the last unit of its cycle: "The gap of its last unit is called
*marked*." -/
def IsLast (q : ℕ) : Prop :=
  D.start (D.cycOf q + 1) = q + 1

instance (q : ℕ) : Decidable (D.IsLast q) := by
  unfold IsLast
  infer_instance

/-- The number of vertices of the unit `q` after "we add to its word as many letters as the
cycle has vertices outside its units": the last unit of a cycle extends to the end of the
cycle. -/
def ulen (q : ℕ) : ℕ :=
  if D.IsLast q then D.cap (D.cycOf q) - D.off q else D.u q

/-- The unit whose block follows the word of the unit `q`: "We redirect this gap so that it ends
at the first block of the sequence". -/
def next (q : ℕ) : ℕ :=
  if D.IsLast q then D.start (D.cycOf q) else q + 1

variable {D}

lemma cycOf_spec (hD : D.Valid ℓ) {q : ℕ} (hq : q < D.M) :
    D.cycOf q < D.N ∧ D.start (D.cycOf q) ≤ q ∧ q < D.start (D.cycOf q + 1) := by
  have h1 : D.start (D.cycOf q) ≤ q :=
    Nat.findGreatest_spec (P := fun j => D.start j ≤ q) (Nat.zero_le D.N) (Nat.zero_le q)
  have h2 : D.cycOf q ≤ D.N := Nat.findGreatest_le D.N
  have h3 : D.cycOf q ≠ D.N := by
    intro h
    rw [h, start_N hD] at h1
    omega
  have h4 : D.cycOf q < D.N := lt_of_le_of_ne h2 h3
  refine ⟨h4, h1, ?_⟩
  by_contra h5
  exact Nat.findGreatest_is_greatest (P := fun j => D.start j ≤ q) (k := D.cycOf q + 1)
    (Nat.lt_succ_self _) (by omega) (not_lt.1 h5)

lemma cycOf_eq {q j : ℕ} (hj : j < D.N) (h1 : D.start j ≤ q) (h2 : q < D.start (j + 1)) :
    D.cycOf q = j := by
  apply le_antisymm
  · by_contra h
    have h3 : D.start (j + 1) ≤ D.start (D.cycOf q) := D.start_mono (by omega)
    have h4 : D.start (D.cycOf q) ≤ q :=
      Nat.findGreatest_spec (P := fun j => D.start j ≤ q) (Nat.zero_le D.N) (Nat.zero_le q)
    omega
  · exact Nat.le_findGreatest hj.le h1

/-- A cycle which receives units has vertices. -/
lemma cap_cycOf_pos (hD : D.Valid ℓ) {q : ℕ} (hq : q < D.M) : 0 < D.cap (D.cycOf q) := by
  obtain ⟨-, h1, h2⟩ := cycOf_spec hD hq
  have h3 := D.unitsLen_start_le (D.cycOf q)
  have h4 : unitsLen D.u (D.start (D.cycOf q)) 0 <
      unitsLen D.u (D.start (D.cycOf q)) (D.start (D.cycOf q + 1) - D.start (D.cycOf q)) :=
    unitsLen_lt_of_lt hD.u_pos _ (by omega)
  omega

lemma off_start (j : ℕ) (hj : j < D.N) (h : D.start j < D.start (j + 1)) :
    D.off (D.start j) = 0 := by
  unfold off
  rw [cycOf_eq hj le_rfl h, Nat.sub_self, unitsLen_zero]

/-- Consecutive units of the same cycle. -/
lemma cycOf_succ (hD : D.Valid ℓ) {q : ℕ} (hq : q < D.M) (h : ¬ D.IsLast q) :
    D.cycOf (q + 1) = D.cycOf q := by
  obtain ⟨h0, h1, h2⟩ := cycOf_spec hD hq
  unfold IsLast at h
  exact cycOf_eq h0 (by omega) (by omega)

lemma off_succ (hD : D.Valid ℓ) {q : ℕ} (hq : q < D.M) (h : ¬ D.IsLast q) :
    D.off (q + 1) = D.off q + D.u q := by
  obtain ⟨h0, h1, h2⟩ := cycOf_spec hD hq
  unfold off
  rw [cycOf_succ hD hq h]
  have h3 : q + 1 - D.start (D.cycOf q) = q - D.start (D.cycOf q) + 1 := by omega
  rw [h3, unitsLen_succ]
  congr 2
  omega

/-- The unit `q` fits within its cycle. -/
lemma off_add_u_le (hD : D.Valid ℓ) {q : ℕ} (hq : q < D.M) :
    D.off q + D.u q ≤ D.cap (D.cycOf q) := by
  obtain ⟨h0, h1, h2⟩ := cycOf_spec hD hq
  have h3 := D.unitsLen_start_le (D.cycOf q)
  have h4 : unitsLen D.u (D.start (D.cycOf q)) (q - D.start (D.cycOf q) + 1) ≤
      unitsLen D.u (D.start (D.cycOf q)) (D.start (D.cycOf q + 1) - D.start (D.cycOf q)) :=
    unitsLen_le_of_le _ _ (by omega)
  rw [unitsLen_succ] at h4
  unfold off
  have h5 : D.start (D.cycOf q) + (q - D.start (D.cycOf q)) = q := by omega
  rw [h5] at h4
  omega

lemma u_le_ulen (hD : D.Valid ℓ) {q : ℕ} (hq : q < D.M) : D.u q ≤ D.ulen q := by
  unfold ulen
  have h := off_add_u_le hD hq
  split_ifs <;> omega

lemma off_add_ulen_le (hD : D.Valid ℓ) {q : ℕ} (hq : q < D.M) :
    D.off q + D.ulen q ≤ D.cap (D.cycOf q) := by
  unfold ulen
  have h := off_add_u_le hD hq
  split_ifs <;> omega

lemma off_add_ulen_of_last (hD : D.Valid ℓ) {q : ℕ} (hq : q < D.M) (h : D.IsLast q) :
    D.off q + D.ulen q = D.cap (D.cycOf q) := by
  unfold ulen
  have h1 := off_add_u_le hD hq
  rw [ite_eq_left h]
  omega

lemma ulen_of_not_last {q : ℕ} (h : ¬ D.IsLast q) : D.ulen q = D.u q := by
  unfold ulen
  rw [ite_eq_right h]

lemma next_of_not_last {q : ℕ} (h : ¬ D.IsLast q) : D.next q = q + 1 := by
  unfold next
  rw [ite_eq_right h]

lemma next_of_last {q : ℕ} (h : D.IsLast q) : D.next q = D.start (D.cycOf q) := by
  unfold next
  rw [ite_eq_left h]

lemma next_lt (hD : D.Valid ℓ) {q : ℕ} (hq : q < D.M) : D.next q < D.M := by
  obtain ⟨h0, h1, h2⟩ := cycOf_spec hD hq
  unfold next
  split_ifs with h
  · omega
  · unfold IsLast at h
    have := D.start_le (D.cycOf q + 1)
    omega

lemma cycOf_next (hD : D.Valid ℓ) {q : ℕ} (hq : q < D.M) : D.cycOf (D.next q) = D.cycOf q := by
  obtain ⟨h0, h1, h2⟩ := cycOf_spec hD hq
  by_cases h : D.IsLast q
  · rw [next_of_last h]
    exact cycOf_eq h0 le_rfl (by omega)
  · rw [next_of_not_last h]
    exact cycOf_succ hD hq h

/-- The first vertex of the block after the word of the unit `q` follows the last vertex of the
unit `q` in the cyclic order of the cycle. -/
lemma off_next (hD : D.Valid ℓ) {q : ℕ} (hq : q < D.M) :
    D.off (D.next q) + (if D.IsLast q then D.cap (D.cycOf q) else 0) = D.off q + D.ulen q := by
  obtain ⟨h0, h1, h2⟩ := cycOf_spec hD hq
  by_cases h : D.IsLast q
  · rw [ite_eq_left h, next_of_last h, off_start _ h0 (by omega), zero_add,
      off_add_ulen_of_last hD hq h]
  · rw [ite_eq_right h, next_of_not_last h, off_succ hD hq h, ulen_of_not_last h, add_zero]

/-- The first unit of a cycle is the unit after the last unit of the cycle, and no other unit
is followed by it. -/
lemma next_injOn (hD : D.Valid ℓ) {q q' : ℕ} (hq : q < D.M) (hq' : q' < D.M)
    (h : D.next q = D.next q') : q = q' := by
  obtain ⟨h0, h1, h2⟩ := cycOf_spec hD hq
  obtain ⟨h0', h1', h2'⟩ := cycOf_spec hD hq'
  have hc : D.cycOf q = D.cycOf q' := by
    rw [← cycOf_next hD hq, ← cycOf_next hD hq', h]
  by_cases hl : D.IsLast q <;> by_cases hl' : D.IsLast q'
  · unfold IsLast at hl hl'
    rw [hc] at hl
    omega
  · rw [next_of_last hl, next_of_not_last hl', hc] at h
    omega
  · rw [next_of_not_last hl, next_of_last hl', ← hc] at h
    omega
  · rw [next_of_not_last hl, next_of_not_last hl'] at h
    omega

/-- **"the marked gaps of a row end at the same blocks as before, possibly in a different
order"**: after the redirection, every block still follows exactly one word. -/
theorem next_bijOn (hD : D.Valid ℓ) :
    Set.BijOn D.next (range D.M : Set ℕ) (range D.M : Set ℕ) := by
  have hmaps : Set.MapsTo D.next (range D.M : Set ℕ) (range D.M : Set ℕ) := by
    intro q hq
    rw [mem_coe, mem_range] at hq ⊢
    exact next_lt hD hq
  have hinj : Set.InjOn D.next (range D.M : Set ℕ) := by
    intro q hq q' hq' h
    rw [mem_coe, mem_range] at hq hq'
    exact next_injOn hD hq hq' h
  refine ⟨hmaps, hinj, ?_⟩
  -- an injective map of a finite set into itself is surjective
  have h1 : (range D.M).image D.next = range D.M := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (next_lt hD (mem_range.1 hq))
    · rw [card_image_of_injOn hinj]
  intro x hx
  rw [← h1, coe_image] at hx
  exact hx

/-! ## The positions of the vertices of a cycle -/

/-- Every position of a cycle which receives units belongs to one of its units. -/
theorem exists_pos {j p : ℕ} (hj : j < D.N) (hcnt : D.start j < D.start (j + 1))
    (hp : p < D.cap j) :
    ∃ q a, q < D.M ∧ D.cycOf q = j ∧ a < D.ulen q ∧ p = D.off q + a := by
  -- the last unit of the cycle `j` which begins at or before the position `p`
  set c := D.start (j + 1) - D.start j with hc
  set i := Nat.findGreatest (fun i => unitsLen D.u (D.start j) i ≤ p) (c - 1) with hi
  have hi1 : unitsLen D.u (D.start j) i ≤ p :=
    Nat.findGreatest_spec (P := fun i => unitsLen D.u (D.start j) i ≤ p) (Nat.zero_le _)
      (by rw [unitsLen_zero]; exact Nat.zero_le _)
  have hi2 : i ≤ c - 1 := Nat.findGreatest_le _
  have hle := D.start_le (j + 1)
  have hq : D.start j + i < D.M := by omega
  have hcyc : D.cycOf (D.start j + i) = j := cycOf_eq hj (Nat.le_add_right _ _) (by omega)
  have hoff : D.off (D.start j + i) = unitsLen D.u (D.start j) i := by
    unfold off
    rw [hcyc, Nat.add_sub_cancel_left]
  refine ⟨D.start j + i, p - unitsLen D.u (D.start j) i, hq, hcyc, ?_, by rw [hoff]; omega⟩
  unfold ulen
  by_cases hlast : D.IsLast (D.start j + i)
  · rw [ite_eq_left hlast, hcyc, hoff]
    omega
  · rw [ite_eq_right hlast]
    unfold IsLast at hlast
    rw [hcyc] at hlast
    have h1 : i < c - 1 := by omega
    have h2 : p < unitsLen D.u (D.start j) (i + 1) :=
      not_le.1 (Nat.findGreatest_is_greatest (P := fun i => unitsLen D.u (D.start j) i ≤ p)
        (k := i + 1) (Nat.lt_succ_self _) (by omega))
    rw [unitsLen_succ] at h2
    omega

/-- The units of a cycle occupy disjoint sets of positions. -/
theorem pos_unique (hD : D.Valid ℓ) {q q' a a' : ℕ} (hq : q < D.M) (hq' : q' < D.M)
    (hc : D.cycOf q = D.cycOf q') (ha : a < D.ulen q) (ha' : a' < D.ulen q')
    (h : D.off q + a = D.off q' + a') : q = q' ∧ a = a' := by
  -- it suffices to exclude `q < q'`
  have key : ∀ {q q' a a' : ℕ}, q < D.M → q' < D.M → D.cycOf q = D.cycOf q' → a < D.ulen q →
      D.off q + a = D.off q' + a' → ¬ q < q' := by
    intro q q' a a' hq hq' hc ha h hlt
    obtain ⟨h0, h1, h2⟩ := cycOf_spec hD hq
    obtain ⟨h0', h1', h2'⟩ := cycOf_spec hD hq'
    have hnl : ¬ D.IsLast q := by
      unfold IsLast
      rw [hc]
      omega
    rw [ulen_of_not_last hnl] at ha
    have h3 : D.off q + D.u q ≤ D.off q' := by
      unfold off
      rw [← hc]
      have h4 : unitsLen D.u (D.start (D.cycOf q)) (q - D.start (D.cycOf q) + 1) ≤
          unitsLen D.u (D.start (D.cycOf q)) (q' - D.start (D.cycOf q)) :=
        unitsLen_le_of_le _ _ (by omega)
      rw [unitsLen_succ] at h4
      have h5 : D.start (D.cycOf q) + (q - D.start (D.cycOf q)) = q := by omega
      rw [h5] at h4
      exact h4
    omega
  have hqq : q = q' := by
    rcases Nat.lt_trichotomy q q' with h1 | h1 | h1
    · exact absurd h1 (key hq hq' hc ha h)
    · exact h1
    · exact absurd h1 (key hq' hq hc.symm ha' h.symm)
  subst hqq
  exact ⟨rfl, by omega⟩

/-! ## Counting -/

/-- A row has at most as many marked gaps as it has cycles which may receive units: "a row has
at most `ν_i` marked gaps". -/
theorem card_isLast_le (hD : D.Valid ℓ) :
    ((range D.M).filter fun q => D.IsLast q).card ≤
      ((range D.N).filter fun j => D.cap j ≠ 0).card := by
  apply card_le_card_of_injOn D.cycOf
  · intro q hq
    rw [mem_coe, mem_filter, mem_range] at hq
    rw [mem_coe, mem_filter, mem_range]
    exact ⟨(cycOf_spec hD hq.1).1, (cap_cycOf_pos hD hq.1).ne'⟩
  · intro q hq q' hq' h
    rw [mem_coe, mem_filter, mem_range] at hq hq'
    have h1 := hq.2
    have h2 := hq'.2
    unfold IsLast at h1 h2
    rw [h] at h1
    omega

/-- The units of the cycles `0, …, j-1`, after the letters have been added to the words in the
marked gaps, and the cycles among them which receive no units have as many vertices as these
cycles. -/
lemma sum_ulen_start (hD : D.Valid ℓ) (j : ℕ) (hj : j ≤ D.N) :
    ∑ q ∈ range (D.start j), D.ulen q +
      ∑ i ∈ (range j).filter (fun i => D.start i = D.start (i + 1)), D.cap i =
      ∑ i ∈ range j, D.cap i := by
  induction j with
  | zero => simp [start_zero]
  | succ j ih =>
    have ih' := ih (by omega)
    have hjN : j < D.N := by omega
    have hmono := D.start_mono (Nat.le_add_right j 1)
    rw [sum_range_succ, range_add_one, filter_insert]
    by_cases hc : D.start j = D.start (j + 1)
    · rw [ite_eq_left hc, sum_insert (by simp), ← hc]
      omega
    · rw [ite_eq_right hc]
      have hlt : D.start j < D.start (j + 1) := lt_of_le_of_ne hmono hc
      -- the units of the cycle `j`
      have hseg : ∑ q ∈ Ico (D.start j) (D.start (j + 1)), D.ulen q = D.cap j := by
        have hlastq : D.start (j + 1) - 1 < D.M := by
          have := D.start_le (j + 1)
          omega
        have hcyc : D.cycOf (D.start (j + 1) - 1) = j := cycOf_eq hjN (by omega) (by omega)
        have hlast : D.IsLast (D.start (j + 1) - 1) := by
          unfold IsLast
          rw [hcyc]
          omega
        have h1 : Ico (D.start j) (D.start (j + 1)) =
            insert (D.start (j + 1) - 1) (Ico (D.start j) (D.start (j + 1) - 1)) := by
          ext x
          simp only [mem_Ico, mem_insert]
          omega
        rw [h1, sum_insert (by simp)]
        have h2 : ∑ q ∈ Ico (D.start j) (D.start (j + 1) - 1), D.ulen q =
            unitsLen D.u (D.start j) (D.start (j + 1) - 1 - D.start j) := by
          unfold unitsLen
          rw [sum_Ico_eq_sum_range]
          apply sum_congr rfl
          intro x hx
          rw [mem_range] at hx
          apply ulen_of_not_last
          unfold IsLast
          have hx' : D.cycOf (D.start j + x) = j := cycOf_eq hjN (by omega) (by omega)
          rw [hx']
          omega
        have h3 := off_add_ulen_of_last hD hlastq hlast
        rw [hcyc] at h3
        have h4 : D.off (D.start (j + 1) - 1) =
            unitsLen D.u (D.start j) (D.start (j + 1) - 1 - D.start j) := by
          unfold off
          rw [hcyc]
        rw [h2, ← h4]
        omega
      have h5 : ∑ q ∈ range (D.start (j + 1)), D.ulen q =
          ∑ q ∈ range (D.start j), D.ulen q + ∑ q ∈ Ico (D.start j) (D.start (j + 1)), D.ulen q :=
        (sum_range_add_sum_Ico _ hmono).symm
      rw [h5, hseg]
      omega

/-- **The number of vertices of the exceptional pieces**: the letters which are added to the
words in the marked gaps and the vertices of the cycles without units are the `h - n_i` vertices
which the units do not use. -/
theorem sum_ulen (hD : D.Valid ℓ) :
    ∑ q ∈ range D.M, D.ulen q +
      ∑ i ∈ (range D.N).filter (fun i => D.start i = D.start (i + 1)), D.cap i =
      ∑ i ∈ range D.N, D.cap i := by
  have h := sum_ulen_start hD D.N le_rfl
  rwa [start_N hD] at h

end Distr

end TCF.Section5
