/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section5Frame.lean`: Section 5 of the paper, "Proof of Lemma 3.2" — Stage 2: the cycles of
a reserved row as sequences of blocks and words.

"Consider a cycle which receives a nonempty sequence of units.  The gap of its last unit is
called *marked*.  We redirect this gap so that it ends at the first block of the sequence, and
we add to its word as many letters as the cycle has vertices outside its units.  The blocks and
words of the sequence then form a tight cycle of the required length."

and (Stage 1)

"Consider a word in a gap.  Since the word has at least `k` letters and a block has `k-1`
anchors, a window which contains a letter of the word contains anchors of at most one block and
no letter of another word.  Such a window is *internal* if it contains no anchor.  Otherwise, it
is a *boundary window*.  It has type `L_j` if it consists of the last `j` anchors of the block
before the gap and the first `k-j` letters of the word, and type `R_j` if it consists of the
last `k-j` letters of the word and the first `j` anchors of the block after the gap, where
`1 ≤ j ≤ k-1`."

The factor `F = F_i` of the row is given, together with the set `SA` of its cycles of length
`k+1` which are set aside in Stage 1 and the numbers `u q` of vertices of the units
(`UnitData`).  The units are distributed among the other cycles as in `Section5Units.lean`.
This assigns to the vertices of `F` their roles in the construction:

* `upos q a` is the `a`-th vertex of the unit `q`, for `a < ulen q`.  The first `k-1` vertices
  of a unit are the anchors of its block (`anchorV q a = upos q a`), and the others are the
  letters of its word (`letterV q p = upos q (k - 1 + p)`), which is the word in the gap after
  the block.
* The windows of the cycle of the unit `q` which begin at a vertex of this unit are the sets
  `uwin q a`, `a < ulen q`.  They are described in `uwin_left` (the boundary windows of type
  `L_j`), `uwin_internal` and `uwin_right` (the boundary windows of type `R_j`, whose anchors
  belong to the block of the unit `next q`).
* `edges_eq`: every edge of `F` is one of these windows or an edge of a cycle without units
  (a cycle which is set aside, or a remaining cycle which receives no unit).
* `card_excVerts_add_le`: the exceptional pieces "have at most `5Jν_i + h_i - n_i` vertices in
  total".
-/
module

public import TightCycleFactors.Section5Units

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-! ## Positions on the cycles of a factor -/

/-- The vertex at the position `p` of the cycle `ρ` of the factor `F`.  The positions are
natural numbers, which are reduced modulo the length of the cycle. -/
def vert (F : TightCycleFactor k V) (ρ : Fin F.numCycles) (p : ℕ) : V :=
  F.cyc ρ ((p : ℕ) : ZMod (F.len ρ))

lemma vert_add_len (F : TightCycleFactor k V) (ρ : Fin F.numCycles) (p : ℕ) :
    vert F ρ (p + F.len ρ) = vert F ρ p := by
  unfold vert
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

lemma vert_inj (F : TightCycleFactor k V) {ρ ρ' : Fin F.numCycles} {p p' : ℕ}
    (hp : p < F.len ρ) (hp' : p' < F.len ρ') (h : vert F ρ p = vert F ρ' p') :
    ρ = ρ' ∧ p = p' := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (F.cyc_inj h)
  subst h1
  exact ⟨rfl, natCast_inj_of_lt hp hp' (eq_of_heq h2)⟩

lemma cycWindow_natCast (F : TightCycleFactor k V) (ρ : Fin F.numCycles) (p : ℕ) :
    cycWindow k (F.cyc ρ) ((p : ℕ) : ZMod (F.len ρ)) =
      (range k).image fun i => vert F ρ (p + i) := by
  unfold cycWindow vert
  apply image_congr
  intro i _
  show F.cyc ρ (((p : ℕ) : ZMod (F.len ρ)) + ((i : ℕ) : ZMod (F.len ρ))) =
    F.cyc ρ ((p + i : ℕ) : ZMod (F.len ρ))
  rw [Nat.cast_add]

lemma mem_cycEdges_iff_vert (F : TightCycleFactor k V) (ρ : Fin F.numCycles) (e : Finset V) :
    e ∈ cycEdges k (F.cyc ρ) ↔
      ∃ p < F.len ρ, ((range k).image fun i => vert F ρ (p + i)) = e := by
  unfold cycEdges
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, (cycWindow_natCast F ρ p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, cycWindow_natCast F ρ p⟩

/-! ## The units of a row -/

/-- The data of a row for the distribution of its units: the factor `F`, the set `SA` of its
cycles which are set aside (they receive no units), the number `M` of units, and the number
`u q` of vertices of the unit `q`. -/
structure UnitData (k : ℕ) (V : Type*) where
  /-- the factor of the row -/
  F : TightCycleFactor k V
  /-- the cycles which are set aside -/
  SA : Finset (Fin F.numCycles)
  /-- the number of units -/
  M : ℕ
  /-- the number of vertices of each unit -/
  u : ℕ → ℕ

namespace UnitData

variable (R : UnitData k V)

/-- The number of vertices of the cycle with index `j` if it is a remaining cycle, and `0` if
it is set aside. -/
def cap (j : ℕ) : ℕ :=
  if h : j < R.F.numCycles then
    (if (⟨j, h⟩ : Fin R.F.numCycles) ∈ R.SA then 0 else R.F.len ⟨j, h⟩)
  else 0

/-- The distribution of the units of the row among its remaining cycles, in the order of their
indices. -/
def D : Distr := ⟨R.M, R.u, R.F.numCycles, R.cap⟩

lemma cap_fin (ρ : Fin R.F.numCycles) : R.cap ρ = if ρ ∈ R.SA then 0 else R.F.len ρ := by
  unfold cap
  rw [dite_eq_left ρ.2]

lemma cap_eq_len {ρ : Fin R.F.numCycles} (h : R.cap ρ ≠ 0) :
    ρ ∉ R.SA ∧ R.cap ρ = R.F.len ρ := by
  rw [cap_fin] at h ⊢
  by_cases hρ : ρ ∈ R.SA
  · rw [ite_eq_left hρ] at h
    exact absurd rfl h
  · exact ⟨hρ, ite_eq_right hρ⟩

lemma cap_le_len (ρ : Fin R.F.numCycles) : R.cap ρ ≤ R.F.len ρ := by
  rw [cap_fin]
  split_ifs
  · exact Nat.zero_le _
  · exact le_rfl

variable [Nonempty V]

/-- The `a`-th vertex of the unit `q`: the vertex at the position `off q + a` of the cycle
which receives the unit `q`. -/
noncomputable def upos (q a : ℕ) : V :=
  if h : R.D.cycOf q < R.F.numCycles then vert R.F ⟨R.D.cycOf q, h⟩ (R.D.off q + a)
  else Classical.arbitrary V

/-- The `a`-th anchor of the block of the unit `q` (`a < k - 1`). -/
noncomputable def anchorV (q a : ℕ) : V := R.upos q a

/-- The `p`-th letter of the word of the unit `q`, that is, of the word in the gap after the
block of the unit `q`. -/
noncomputable def letterV (q p : ℕ) : V := R.upos q (k - 1 + p)

/-- The window of the cycle of the unit `q` which begins at the `a`-th vertex of this unit. -/
noncomputable def uwin (q a : ℕ) : Finset V :=
  (range k).image fun i => R.upos q (a + i)

variable {R} {ℓ : ℕ}

/-- The cycle of `F` which receives the unit `q`. -/
lemma exists_cyc (hR : R.D.Valid ℓ) {q : ℕ} (hq : q < R.M) :
    ∃ ρ : Fin R.F.numCycles, (ρ : ℕ) = R.D.cycOf q ∧ ρ ∉ R.SA ∧
      R.cap (R.D.cycOf q) = R.F.len ρ ∧ ∀ a, R.upos q a = vert R.F ρ (R.D.off q + a) := by
  have h0 : R.D.cycOf q < R.F.numCycles := (Distr.cycOf_spec hR hq).1
  have hpos : 0 < R.cap (R.D.cycOf q) := Distr.cap_cycOf_pos hR hq
  have h1 := R.cap_eq_len (ρ := ⟨R.D.cycOf q, h0⟩) hpos.ne'
  refine ⟨⟨R.D.cycOf q, h0⟩, rfl, h1.1, h1.2, ?_⟩
  intro a
  unfold upos
  rw [dite_eq_left h0]

/-- The cyclic structure of a cycle: the vertices which follow the last vertex of the unit `q`
are the vertices of the unit `next q`. -/
theorem upos_ulen_add (hR : R.D.Valid ℓ) {q : ℕ} (hq : q < R.M) (a : ℕ) :
    R.upos q (R.D.ulen q + a) = R.upos (R.D.next q) a := by
  obtain ⟨ρ, hρ, -, hcap, hpos⟩ := exists_cyc hR hq
  obtain ⟨ρ', hρ', -, -, hpos'⟩ := exists_cyc hR (Distr.next_lt hR hq)
  have hρρ : ρ' = ρ := by
    apply Fin.ext
    rw [hρ', hρ, Distr.cycOf_next hR hq]
  subst hρρ
  rw [hpos, hpos']
  have h1 := Distr.off_next hR hq
  by_cases hl : R.D.IsLast q
  · rw [ite_eq_left hl] at h1
    have h2 : R.D.off q + (R.D.ulen q + a) = R.D.off (R.D.next q) + a + R.F.len ρ' := by
      have h3 : R.D.cap (R.D.cycOf q) = R.F.len ρ' := hcap
      omega
    rw [h2, vert_add_len]
  · rw [ite_eq_right hl] at h1
    have h2 : R.D.off q + (R.D.ulen q + a) = R.D.off (R.D.next q) + a := by omega
    rw [h2]

/-- Distinct positions of the units are distinct vertices. -/
theorem upos_inj (hR : R.D.Valid ℓ) {q q' a a' : ℕ} (hq : q < R.M) (hq' : q' < R.M)
    (ha : a < R.D.ulen q) (ha' : a' < R.D.ulen q') (h : R.upos q a = R.upos q' a') :
    q = q' ∧ a = a' := by
  obtain ⟨ρ, hρ, -, hcap, hpos⟩ := exists_cyc hR hq
  obtain ⟨ρ', hρ', -, hcap', hpos'⟩ := exists_cyc hR hq'
  rw [hpos, hpos'] at h
  have h1 := Distr.off_add_ulen_le hR hq
  have h2 := Distr.off_add_ulen_le hR hq'
  have h3 : R.D.cap (R.D.cycOf q) = R.F.len ρ := hcap
  have h4 : R.D.cap (R.D.cycOf q') = R.F.len ρ' := hcap'
  obtain ⟨h5, h6⟩ := vert_inj R.F (by omega) (by omega) h
  have hc : R.D.cycOf q = R.D.cycOf q' := by rw [← hρ, ← hρ', h5]
  exact Distr.pos_unique hR hq hq' hc ha ha' h6

/-- The windows which begin at the vertices of a unit are windows of its cycle. -/
lemma uwin_eq_cycWindow (hR : R.D.Valid ℓ) {q : ℕ} (hq : q < R.M) (a : ℕ)
    {ρ : Fin R.F.numCycles} (hρ : (ρ : ℕ) = R.D.cycOf q) :
    R.uwin q a = cycWindow k (R.F.cyc ρ) ((R.D.off q + a : ℕ) : ZMod (R.F.len ρ)) := by
  obtain ⟨ρ', hρ', -, -, hpos⟩ := exists_cyc hR hq
  have hρρ : ρ' = ρ := Fin.ext (by rw [hρ', hρ])
  subst hρρ
  rw [cycWindow_natCast]
  unfold uwin
  apply image_congr
  intro i _
  show R.upos q (a + i) = vert R.F ρ' (R.D.off q + a + i)
  rw [hpos, add_assoc]

/-- A cycle which receives units has as many vertices as its capacity. -/
lemma cap_of_start_lt (hR : R.D.Valid ℓ) (ρ : Fin R.F.numCycles)
    (hcnt : R.D.start ρ < R.D.start (ρ + 1)) : ρ ∉ R.SA ∧ R.cap ρ = R.F.len ρ := by
  have hle := R.D.start_le (ρ + 1)
  have hq : R.D.start ρ < R.D.M := by omega
  have hc : R.D.cycOf (R.D.start ρ) = ρ := Distr.cycOf_eq ρ.2 le_rfl hcnt
  have hpos := Distr.cap_cycOf_pos hR hq
  rw [hc] at hpos
  exact R.cap_eq_len hpos.ne'

/-- **"The blocks and words of the sequence then form a tight cycle of the required
length"**: the edges of a cycle which receives units are the windows which begin at the vertices
of its units. -/
theorem cycEdges_eq (hR : R.D.Valid ℓ) (ρ : Fin R.F.numCycles)
    (hcnt : R.D.start ρ < R.D.start (ρ + 1)) :
    cycEdges k (R.F.cyc ρ) =
      ((range R.M).filter fun q => R.D.cycOf q = ρ).biUnion fun q =>
        (range (R.D.ulen q)).image (R.uwin q) := by
  obtain ⟨-, hcap⟩ := cap_of_start_lt hR ρ hcnt
  ext e
  rw [mem_cycEdges_iff_vert, mem_biUnion]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, a, hq, hc, ha, rfl⟩ := Distr.exists_pos (D := R.D) ρ.2 hcnt
      (by show p < R.cap ρ; rw [hcap]; exact hp)
    refine ⟨q, mem_filter.2 ⟨mem_range.2 hq, hc⟩, mem_image.2 ⟨a, mem_range.2 ha, ?_⟩⟩
    rw [uwin_eq_cycWindow hR hq a hc.symm, cycWindow_natCast]
  · rintro ⟨q, hq, he⟩
    rw [mem_filter, mem_range] at hq
    obtain ⟨a, ha, rfl⟩ := mem_image.1 he
    rw [mem_range] at ha
    refine ⟨R.D.off q + a, ?_, ?_⟩
    · have h1 := Distr.off_add_ulen_le hR hq.1
      have h2 : R.D.cap (R.D.cycOf q) = R.F.len ρ := by
        rw [hq.2]
        exact hcap
      omega
    · rw [uwin_eq_cycWindow hR hq.1 a hq.2.symm, cycWindow_natCast]

/-- **The edges of the factor of a row**: every edge is a window which begins at a vertex of a
unit, or an edge of a cycle without units. -/
theorem edges_eq (hR : R.D.Valid ℓ) :
    R.F.edges =
      ((range R.M).biUnion fun q => (range (R.D.ulen q)).image (R.uwin q)) ∪
        (univ.filter fun ρ : Fin R.F.numCycles => R.D.start ρ = R.D.start (ρ + 1)).biUnion
          fun ρ => cycEdges k (R.F.cyc ρ) := by
  ext e
  unfold TightCycleFactor.edges
  rw [mem_biUnion, mem_union, mem_biUnion, mem_biUnion]
  constructor
  · rintro ⟨ρ, -, he⟩
    by_cases hcnt : R.D.start ρ = R.D.start (ρ + 1)
    · exact Or.inr ⟨ρ, mem_filter.2 ⟨mem_univ _, hcnt⟩, he⟩
    · have hlt : R.D.start ρ < R.D.start (ρ + 1) :=
        lt_of_le_of_ne (R.D.start_mono (Nat.le_add_right _ 1)) hcnt
      rw [cycEdges_eq hR ρ hlt, mem_biUnion] at he
      obtain ⟨q, hq, he⟩ := he
      exact Or.inl ⟨q, (mem_filter.1 hq).1, he⟩
  · rintro (⟨q, hq, he⟩ | ⟨ρ, -, he⟩)
    · rw [mem_range] at hq
      obtain ⟨ρ, hρ, -, -, -⟩ := exists_cyc hR hq
      obtain ⟨-, h1, h2⟩ := Distr.cycOf_spec hR hq
      refine ⟨ρ, mem_univ _, ?_⟩
      rw [cycEdges_eq hR ρ (by rw [hρ]; omega), mem_biUnion]
      exact ⟨q, mem_filter.2 ⟨mem_range.2 hq, hρ.symm⟩, he⟩
    · exact ⟨ρ, mem_univ _, he⟩

/-- Every vertex of a cycle which receives units is a vertex of exactly one of its units. -/
theorem exists_upos (hR : R.D.Valid ℓ) (ρ : Fin R.F.numCycles)
    (hcnt : R.D.start ρ < R.D.start (ρ + 1)) {p : ℕ} (hp : p < R.F.len ρ) :
    ∃ q a, q < R.M ∧ R.D.cycOf q = ρ ∧ a < R.D.ulen q ∧ vert R.F ρ p = R.upos q a := by
  obtain ⟨-, hcap⟩ := cap_of_start_lt hR ρ hcnt
  obtain ⟨q, a, hq, hc, ha, rfl⟩ := Distr.exists_pos (D := R.D) ρ.2 hcnt
    (by show p < R.cap ρ; rw [hcap]; exact hp)
  obtain ⟨ρ', hρ', -, -, hpos⟩ := exists_cyc hR hq
  have hρρ : ρ' = ρ := Fin.ext (by rw [hρ', hc])
  subst hρρ
  exact ⟨q, a, hq, hc, ha, (hpos a).symm⟩

/-! ## The three kinds of windows -/

/-- The windows which begin at an anchor: the boundary window of type `L_j` with
`j = k - 1 - a` "consists of the last `j` anchors of the block before the gap and the first
`k-j` letters of the word". -/
theorem uwin_left (q : ℕ) {a : ℕ} (ha : a < k - 1) :
    R.uwin q a = (Ico a (k - 1)).image (R.anchorV q) ∪ (range (a + 1)).image (R.letterV q) := by
  ext v
  unfold uwin anchorV letterV
  simp only [mem_image, mem_range, mem_union, mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : a + i < k - 1
    · exact Or.inl ⟨a + i, ⟨Nat.le_add_right _ _, h⟩, rfl⟩
    · refine Or.inr ⟨a + i - (k - 1), by omega, ?_⟩
      congr 1
      omega
  · rintro (⟨a', ha', rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨a' - a, by omega, by congr 1; omega⟩
    · exact ⟨k - 1 + p - a, by omega, by congr 1; omega⟩

/-- The windows which consist of `k` consecutive letters of the word: the internal windows. -/
theorem uwin_internal (q : ℕ) {a : ℕ} (ha : k - 1 ≤ a) :
    R.uwin q a = (Ico (a - (k - 1)) (a - (k - 1) + k)).image (R.letterV q) := by
  ext v
  unfold uwin letterV
  simp only [mem_image, mem_range, mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨a - (k - 1) + i, by omega, by congr 1; omega⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p - (a - (k - 1)), by omega, by congr 1; omega⟩

/-- The windows which begin at one of the last `k-1` letters of the word: the boundary window
of type `R_j` with `j = a + k - ulen q` "consists of the last `k-j` letters of the word and the
first `j` anchors of the block after the gap", which is the block of the unit `next q`. -/
theorem uwin_right (hR : R.D.Valid ℓ) {q : ℕ} (hq : q < R.M) {a : ℕ} (ha1 : k - 1 ≤ a)
    (ha2 : a < R.D.ulen q) (ha3 : R.D.ulen q ≤ a + k) :
    R.uwin q a = (Ico (a - (k - 1)) (R.D.ulen q - (k - 1))).image (R.letterV q) ∪
      (range (a + k - R.D.ulen q)).image (R.anchorV (R.D.next q)) := by
  ext v
  unfold uwin anchorV letterV
  simp only [mem_image, mem_range, mem_union, mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : a + i < R.D.ulen q
    · exact Or.inl ⟨a + i - (k - 1), by omega, by congr 1; omega⟩
    · refine Or.inr ⟨a + i - R.D.ulen q, by omega, ?_⟩
      rw [← upos_ulen_add hR hq]
      congr 1
      omega
  · rintro (⟨p, hp, rfl⟩ | ⟨a', ha', rfl⟩)
    · exact ⟨k - 1 + p - a, by omega, by congr 1; omega⟩
    · refine ⟨R.D.ulen q + a' - a, by omega, ?_⟩
      rw [← upos_ulen_add hR hq]
      congr 1
      omega

/-! ## The roles of the vertices -/

/-- Every vertex of the factor is a vertex of exactly one unit or a vertex of a cycle without
units. -/
theorem exists_role (hR : R.D.Valid ℓ) (v : V) :
    (∃ q a, q < R.M ∧ a < R.D.ulen q ∧ R.upos q a = v) ∨
      ∃ ρ : Fin R.F.numCycles, R.D.start ρ = R.D.start (ρ + 1) ∧
        ∃ p, p < R.F.len ρ ∧ vert R.F ρ p = v := by
  obtain ⟨ρ, x, rfl⟩ := R.F.exists_cyc_eq v
  have hx : vert R.F ρ x.val = R.F.cyc ρ x := by
    unfold vert
    rw [ZMod.natCast_zmod_val]
  by_cases hcnt : R.D.start ρ = R.D.start (ρ + 1)
  · exact Or.inr ⟨ρ, hcnt, x.val, ZMod.val_lt x, hx⟩
  · have hlt : R.D.start ρ < R.D.start (ρ + 1) :=
      lt_of_le_of_ne (R.D.start_mono (Nat.le_add_right _ 1)) hcnt
    obtain ⟨q, a, hq, -, ha, h⟩ := exists_upos hR ρ hlt (ZMod.val_lt x)
    exact Or.inl ⟨q, a, hq, ha, by rw [← h, hx]⟩

/-- A vertex of a unit does not lie on a cycle without units. -/
theorem upos_ne_vert (hR : R.D.Valid ℓ) {q a : ℕ} (hq : q < R.M) (ha : a < R.D.ulen q)
    {ρ : Fin R.F.numCycles} (hρ : R.D.start ρ = R.D.start (ρ + 1)) {p : ℕ}
    (hp : p < R.F.len ρ) : R.upos q a ≠ vert R.F ρ p := by
  intro h
  obtain ⟨ρ', hρ', -, hcap, hpos⟩ := exists_cyc hR hq
  obtain ⟨-, h1, h2⟩ := Distr.cycOf_spec hR hq
  rw [hpos] at h
  have h3 := Distr.off_add_ulen_le hR hq
  have h4 : R.D.cap (R.D.cycOf q) = R.F.len ρ' := hcap
  obtain ⟨h5, -⟩ := vert_inj R.F (by omega) hp h
  rw [← h5, hρ'] at hρ
  omega

/-! ## The exceptional pieces -/

/-- The vertices of the exceptional pieces of the row: "The words in the marked gaps and the
remaining cycles without units are the *exceptional pieces* of row `i`." -/
noncomputable def excVerts (R : UnitData k V) : Finset V :=
  (((range R.M).filter fun q => R.D.IsLast q).biUnion fun q =>
      (Ico (k - 1) (R.D.ulen q)).image (R.upos q)) ∪
    (univ.filter fun ρ : Fin R.F.numCycles =>
      ρ ∉ R.SA ∧ R.D.start ρ = R.D.start (ρ + 1)).biUnion fun ρ =>
        (range (R.F.len ρ)).image (vert R.F ρ)

omit [Nonempty V] in
lemma sum_cap (R : UnitData k V) :
    ∑ i ∈ range R.F.numCycles, R.cap i =
      ∑ ρ ∈ univ.filter (fun ρ : Fin R.F.numCycles => ρ ∉ R.SA), R.F.len ρ := by
  rw [← Fin.sum_univ_eq_sum_range, sum_filter]
  apply sum_congr rfl
  intro ρ _
  rw [cap_fin]
  by_cases h : ρ ∈ R.SA
  · rw [ite_eq_left h, ite_eq_right (not_not.2 h)]
  · rw [ite_eq_right h, ite_eq_left h]

omit [Nonempty V] in
lemma sum_cap_free (R : UnitData k V) :
    ∑ i ∈ (range R.F.numCycles).filter (fun i => R.D.start i = R.D.start (i + 1)), R.cap i =
      ∑ ρ ∈ univ.filter (fun ρ : Fin R.F.numCycles =>
        ρ ∉ R.SA ∧ R.D.start ρ = R.D.start (ρ + 1)), R.F.len ρ := by
  rw [sum_filter,
    ← Fin.sum_univ_eq_sum_range (fun i => if R.D.start i = R.D.start (i + 1) then R.cap i else 0),
    sum_filter]
  apply sum_congr rfl
  intro ρ _
  rw [cap_fin]
  by_cases h : ρ ∈ R.SA
  · rw [ite_eq_left h, ite_eq_right (fun h' : ρ ∉ R.SA ∧ _ => h'.1 h)]
    split_ifs <;> rfl
  · rw [ite_eq_right h]
    by_cases h' : R.D.start ρ = R.D.start (ρ + 1)
    · rw [ite_eq_left h', ite_eq_left (⟨h, h'⟩ : ρ ∉ R.SA ∧ _)]
    · rw [ite_eq_right h', ite_eq_right (fun h'' : ρ ∉ R.SA ∧ _ => h' h''.2)]

/-- **The number of vertices of the exceptional pieces.**  "By (5.6), they have at most
`5Jν_i + h_i - n_i = o(n)` vertices in total."  Here `∑ ρ ∉ SA, len ρ` is `h_i`,
`unitsLen u 0 M` is `n_i`, and `u q - (k - 1)` is the number of letters which are chosen for the
word of the unit `q` (which is at most `5J`); the sum is over the at most `ν_i` units whose gap
is marked. -/
theorem card_excVerts_add_le (hR : R.D.Valid ℓ) (hu : ∀ q, k - 1 ≤ R.u q) :
    R.excVerts.card + unitsLen R.u 0 R.M ≤
      ∑ ρ ∈ univ.filter (fun ρ : Fin R.F.numCycles => ρ ∉ R.SA), R.F.len ρ +
        ∑ q ∈ (range R.M).filter (fun q => R.D.IsLast q), (R.u q - (k - 1)) := by
  -- the number of exceptional vertices
  have h1 : R.excVerts.card ≤
      ∑ q ∈ (range R.M).filter (fun q => R.D.IsLast q), (R.D.ulen q - (k - 1)) +
        ∑ ρ ∈ univ.filter (fun ρ : Fin R.F.numCycles =>
          ρ ∉ R.SA ∧ R.D.start ρ = R.D.start (ρ + 1)), R.F.len ρ := by
    unfold excVerts
    refine le_trans (card_union_le _ _) (Nat.add_le_add ?_ ?_)
    · refine le_trans card_biUnion_le (sum_le_sum ?_)
      intro q _
      refine le_trans card_image_le ?_
      rw [Nat.card_Ico]
    · refine le_trans card_biUnion_le (sum_le_sum ?_)
      intro ρ _
      refine le_trans card_image_le ?_
      rw [card_range]
  -- the units, with the added letters, and the cycles without units
  have h2 := Distr.sum_ulen hR
  have h3 : ∑ i ∈ range R.D.N, R.D.cap i =
      ∑ ρ ∈ univ.filter (fun ρ : Fin R.F.numCycles => ρ ∉ R.SA), R.F.len ρ := R.sum_cap
  have h4 : ∑ i ∈ (range R.D.N).filter (fun i => R.D.start i = R.D.start (i + 1)), R.D.cap i =
      ∑ ρ ∈ univ.filter (fun ρ : Fin R.F.numCycles =>
        ρ ∉ R.SA ∧ R.D.start ρ = R.D.start (ρ + 1)), R.F.len ρ := R.sum_cap_free
  -- the added letters
  have h5 : ∑ q ∈ range R.D.M, R.D.ulen q =
      unitsLen R.u 0 R.M +
        ∑ q ∈ (range R.M).filter (fun q => R.D.IsLast q), (R.D.ulen q - R.u q) := by
    unfold unitsLen
    rw [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    rw [mem_range] at hq
    rw [zero_add]
    by_cases hl : R.D.IsLast q
    · rw [ite_eq_left hl]
      have := Distr.u_le_ulen hR hq
      show R.D.ulen q = R.D.u q + (R.D.ulen q - R.D.u q)
      omega
    · rw [ite_eq_right hl, add_zero, Distr.ulen_of_not_last hl]
      rfl
  have h6 : ∑ q ∈ (range R.M).filter (fun q => R.D.IsLast q), (R.D.ulen q - (k - 1)) =
      ∑ q ∈ (range R.M).filter (fun q => R.D.IsLast q), (R.D.ulen q - R.u q) +
        ∑ q ∈ (range R.M).filter (fun q => R.D.IsLast q), (R.u q - (k - 1)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    rw [mem_filter, mem_range] at hq
    have h7 : R.D.u q ≤ R.D.ulen q := Distr.u_le_ulen hR hq.1
    have h8 := hu q
    have h9 : R.D.u q = R.u q := rfl
    omega
  omega

end UnitData

end TCF.Section5
