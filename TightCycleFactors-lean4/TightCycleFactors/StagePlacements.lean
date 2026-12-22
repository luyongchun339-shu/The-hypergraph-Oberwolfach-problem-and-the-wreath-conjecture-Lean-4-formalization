/-
Formalization of L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

Section 5, Stage 4. Each filling determines a placement of a word template in
each unmarked gap. Its boundary colours encode exactly the corresponding
boundary windows. We compute the expected incidence of a fixed boundary
encoding among the placements of all rows (equation (5.8)).
-/
module

public import TightCycleFactors.Section5Design
public import TightCycleFactors.Section6Mass

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

open Section6 UnitData

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ} [NeZero m]
variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ}

/-- The cell of the gap following block `q` in a row. -/
def wordCell (ω : RRow k J hm C → Finset (ZMod m) × ZMod m)
    (i : RRow k J hm C) (q : ℕ) : CellC k hm C m :=
  (i.2.1, i.2.2, unitBlock (bsum m i.2.1) (ω i).2 (q + 1))

/-- The choice between the two lengths in Stage 2. -/
def longWord (ω : RRow k J hm C → Finset (ZMod m) × ZMod m)
    (i : RRow k J hm C) (q : ℕ) : Bool :=
  decide ((wordCell ω i q).2.2 ∈ (ω i).1)

lemma ulen_word {i : RRow k J hm C} {q : ℕ}
    (hq : ¬(rowData F SA i (ω i)).D.IsLast q) :
    (rowData F SA i (ω i)).D.ulen q = k - 1 + wlen k J (longWord ω i q) := by
  rw [Distr.ulen_of_not_last hq]
  change k - 1 + tOf k J (ω i).1 (wordCell ω i q).2.2 = _
  simp [tOf, wlen, longWord]

lemma zOf_word {i : RRow k J hm C} {q : ℕ}
    (hq : ¬(rowData F SA i (ω i)).D.IsLast q) (τ : BType k) :
    zOf (rowData F SA i (ω i)) (bsum m i.2.1) (ω i).2 q τ = (wordCell ω i q).2.2 := by
  simp [zOf, Distr.next_of_not_last hq, wordCell]

/-- A gap is unmarked precisely when its unit is not last in the cycle. -/
lemma word_unmarked (h : RowsOK F SA ω ℓ) (i : RRow k J hm C) {q : ℕ} (hq : q < m) :
    (wordCell ω i q).2.2 ∉ markOf F SA i (ω i) ↔ ¬(rowData F SA i (ω i)).D.IsLast q := by
  apply not_congr
  constructor
  · intro hmem
    obtain ⟨q', hq', he⟩ := mem_image.1 hmem
    obtain ⟨hm', hl⟩ := mem_filter.1 hq'
    change unitBlock (bsum m i.2.1) (ω i).2 (q' + 1) =
      unitBlock (bsum m i.2.1) (ω i).2 (q + 1) at he
    rw [unitBlock_succ, unitBlock_succ] at he
    have heq := unitBlock_injOn (h.unit _) (ω i).2 (mem_range.1 hm') hq (add_right_cancel he)
    subst q'
    exact hl
  · intro hl
    exact mem_image.2 ⟨q, mem_filter.2 ⟨mem_range.2 hq, hl⟩, rfl⟩

/-- The filled sequence of letters at the gap after block `q`. -/
def trialWord (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m)
    (i : RRow k J hm C) (φ : Equiv.Perm V) (q : ℕ) :
    Fin (wlen k J (longWord ω i q)) → V :=
  fun p => φ ((rowData F SA i (ω i)).letterV q p)

lemma trialWord_injective (h : RowsOK F SA ω ℓ) (i : RRow k J hm C) (φ : Equiv.Perm V)
    {q : ℕ} (hq : q < m) (hl : ¬(rowData F SA i (ω i)).D.IsLast q) :
    Function.Injective (trialWord F SA ω i φ q) := by
  intro a b hab
  have h1 := upos_inj (h.valid i) (q := q) (q' := q) (a := k - 1 + a.val) (a' := k - 1 + b.val)
    hq hq (by rw [ulen_word hl]; omega) (by rw [ulen_word hl]; omega) (φ.injective hab)
  exact Fin.ext (Nat.add_left_cancel h1.2)

lemma fill_interior (h : RowsOK F SA ω ℓ) {i : RRow k J hm C} {φ : Equiv.Perm V}
    (hφ : φ ∈ rowFills α F SA ω i) {v : V} (hv : v ∉ ancSrc (rowData F SA i (ω i))) :
    φ v ∈ interior α i.1 := by
  have hm := fill_notMem hφ hv
  rw [h.image_ancMap α i] at hm
  simpa using hm

lemma trialWord_interior (h : RowsOK F SA ω ℓ) {i : RRow k J hm C} {φ : Equiv.Perm V}
    (hφ : φ ∈ rowFills α F SA ω i) {q : ℕ} (hq : q < m)
    (hl : ¬(rowData F SA i (ω i)).D.IsLast q) (a : Fin (wlen k J (longWord ω i q))) :
    trialWord F SA ω i φ q a ∈ interior α i.1 := by
  apply fill_interior α h hφ
  unfold letterV
  rw [upos_mem_ancSrc_iff (h.valid i) (h.hu' i) hq (by rw [ulen_word hl]; omega)]
  omega

/-- The edges of the placement of the filled word. The empty set is used
for marked gaps, and for permutations outside the support of the trial. -/
def trialWordEdges (simp : Bool) (h : RowsOK F SA ω ℓ) (i : RRow k J hm C)
    (φ : Equiv.Perm V) (q : Fin m) : Finset (Finset (U5 V k hm C m) × Col5 k J) :=
  if hφ : φ ∈ rowFills α F SA ω i then
    if hl : ¬(rowData F SA i (ω i)).D.IsLast q then
      (T5 k J simp).pEdges (cl5 α) (plOf α i.1 (.word (longWord ω i q)) nofun
        (wordCell ω i q) (trialWord F SA ω i φ q) (trialWord_injective h i φ q.2 hl)
        (trialWord_interior α h hφ q.2 hl))
    else ∅
  else ∅

lemma image_trialWord (i : RRow k J hm C) (φ : Equiv.Perm V) (q : ℕ)
    {L : Finset ℕ} (hL : ∀ x ∈ L, x < wlen k J (longWord ω i q)) :
    (finL (wlen k J (longWord ω i q)) L).image (trialWord F SA ω i φ q) =
    (L.image ((rowData F SA i (ω i)).letterV q)).image φ := by
  rw [image_image]
  ext v
  rw [mem_image, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, mem_finL.mp ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, hL a ha⟩, mem_finL.mpr ha, rfl⟩

lemma image_letterIdx (h : RowsOK F SA ω ℓ) (i : RRow k J hm C) (φ : Equiv.Perm V)
    {q : ℕ} (hl : ¬(rowData F SA i (ω i)).D.IsLast q) (τ : BType k) :
    (finL (wlen k J (longWord ω i q)) (letterIdx k (wlen k J (longWord ω i q)) τ)).image
      (trialWord F SA ω i φ q) = (bwLet (rowData F SA i (ω i)) q τ).image φ := by
  have hlen := wlen_ge (k := k) (J := J) (by have := h.hJ; omega) (longWord ω i q)
  rw [image_trialWord i φ q (letterIdx_lt τ (by omega))]
  unfold bwLet letterIdx
  rw [ulen_word hl, Nat.add_sub_cancel_left, Nat.sub_right_comm, Nat.add_sub_cancel_left]
  split_ifs <;> rfl

/-- A boundary edge determines its pool, type, slot coordinates and letter set. -/
lemma bE_eq_iff {g g' : Pool k J} {τ τ' : BType k} {x x' : CellC k hm C m}
    {E E' : Finset V} :
    bE g τ x E = bE g' τ' x' E' ↔
      g = g' ∧ τ = τ' ∧ SlotAgree τ x' x ∧ E' = E := by
  constructor
  · intro he
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Col5.B.inj he2
    have ha : SlotAgree τ x' x := (slotCoords_subset_iff (e := E)).1
      (by rw [he1]; exact subset_union_left)
    refine ⟨rfl, rfl, ha, ?_⟩
    have hmem : ∀ (v : V) (x : CellC k hm C m) (E : Finset V),
        Sum.inl v ∈ slotCoords τ x ∪ E.map Function.Embedding.inl ↔ v ∈ E := by
      intro v y A
      simp [slotCoords, cvert]
    ext v
    rw [← hmem v x' E', ← hmem v x E, he1]
  · rintro ⟨rfl, rfl, ha, rfl⟩
    unfold bE
    rw [slotCoords_eq_of_agree ha]

/-- Incidence of a specified boundary encoding in an unmarked word placement. -/
theorem bE_mem_trialWordEdges (simp : Bool) (h : RowsOK F SA ω ℓ) {i : RRow k J hm C}
    {φ : Equiv.Perm V} (hφ : φ ∈ rowFills α F SA ω i) (q : Fin m) (g : Pool k J)
    (τ : BType k) (x : CellC k hm C m) (E : Finset V) :
    bE g τ x E ∈ trialWordEdges α simp h i φ q ↔
      ¬(rowData F SA i (ω i)).D.IsLast q ∧ g = i.1 ∧ SlotAgree τ (wordCell ω i q) x ∧
        (bwLet (rowData F SA i (ω i)) q τ).image φ = E := by
  unfold trialWordEdges
  rw [dite_eq_left hφ]
  by_cases hl : ¬(rowData F SA i (ω i)).D.IsLast q
  · rw [dite_eq_left hl]
    unfold plOf
    erw [mem_pEdges_mkPl (J := J) h.hk (by have := h.hJ; omega)]
    constructor
    · rintro (⟨_, _, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨τ', -, he⟩)
      · exact absurd (congrArg Prod.snd he) nofun
      · exact absurd (congrArg Prod.snd he) nofun
      · exact absurd (congrArg Prod.snd he) nofun
      · obtain ⟨hg, rfl, ha, hE⟩ := bE_eq_iff.mp he
        exact ⟨hl, hg, ha, (image_letterIdx h i φ hl τ).symm.trans hE⟩
    · rintro ⟨-, hg, ha, he⟩
      exact Or.inr (Or.inr (Or.inr ⟨τ, nofun, bE_eq_iff.mpr
        ⟨hg, rfl, ha, (image_letterIdx h i φ hl τ).trans he⟩⟩))
  · rw [dite_eq_right hl]
    simp only [notMem_empty, false_iff, not_and]
    exact fun h' => absurd h' hl

/-- Decoding the boundary edge from an unmarked word yields the filled
window, including the anchors at its left or right endpoint. -/
theorem decode_trial_boundary (simp : Bool) (h : RowsOK F SA ω ℓ) {i : RRow k J hm C}
    {φ : Equiv.Perm V} (hφ : φ ∈ rowFills α F SA ω i) (q : Fin m) (g : Pool k J)
    (τ : BType k) (x : CellC k hm C m) (E : Finset V)
    (hf : bE g τ x E ∈ trialWordEdges α simp h i φ q) :
    dec5 α (bE g τ x E) =
      ((bwin (rowData F SA i (ω i)) q τ).image φ).map Function.Embedding.inl ∧
      bwin (rowData F SA i (ω i)) q τ ∉ excWins (rowData F SA i (ω i)) := by
  obtain ⟨hl, rfl, ha, rfl⟩ := (bE_mem_trialWordEdges α simp h hφ q g τ x E).mp hf
  constructor
  · have him : (bwAnc (rowData F SA i (ω i)) q τ).image φ =
        anchorVerts α i.1 τ (wordCell ω i q) := by
      calc
        _ = (bwAnc (rowData F SA i (ω i)) q τ).image
              (ancMap (rowData F SA i (ω i)) (rowAnc α i (ω i).2)) := by
          apply image_congr
          intro v hv
          exact mem_fills.mp hφ _ (bwAnc_subset (h.valid i) q.2 τ hv)
        _ = _ := by
          rw [image_bwAnc (h.valid i) (h.hu i) _ q.2, bwTgt_row, zOf_word hl]
          rfl
    rw [dec5_bE, bwin_eq (h.valid i) (h.hu i) q.2, image_union, him,
      anchorVerts_eq_of_agree α i.1 ha, union_comm]
  · intro he
    exact hl (isLast_of_bwin_exc (h.valid i) (h.hu i) q.2 τ (mem_filter.mp he).2)

/-- The number of word placements containing a fixed edge in one filled row. -/
def wordIncidence (simp : Bool) (h : RowsOK F SA ω ℓ) (i : RRow k J hm C)
    (φ : Equiv.Perm V) (f : Finset (U5 V k hm C m) × Col5 k J) : ℝ :=
  ∑ q, if f ∈ trialWordEdges α simp h i φ q then 1 else 0

/-- All word placements contribute to the count, but only the unique word at
the specified slot can contain this boundary encoding. -/
theorem wordIncidence_bE (simp : Bool) (h : RowsOK F SA ω ℓ) {i : RRow k J hm C}
    {φ : Equiv.Perm V} (hφ : φ ∈ rowFills α F SA ω i) (g : Pool k J)
    (τ : BType k) (x : CellC k hm C m) (E : Finset V) :
    wordIncidence α simp h i φ (bE g τ x E) =
      if g = i.1 ∧ (∀ a ∈ coordPos τ, i.2.1 a = x.1 a) ∧
          x.2.2 ∉ markOf F SA i (ω i) then
        if (bwLet (rowData F SA i (ω i)) (slotUnit F SA ω i τ x.2.2) τ).image φ = E
        then 1 else 0
      else 0 := by
  obtain ⟨hq, hz⟩ := slotUnit_spec h i τ x.2.2
  let q : Fin m := ⟨slotUnit F SA ω i τ x.2.2, hq⟩
  unfold wordIncidence
  rw [sum_eq_single q]
  · have hiff : bE g τ x E ∈ trialWordEdges α simp h i φ q ↔
        ((g = i.1 ∧ (∀ a ∈ coordPos τ, i.2.1 a = x.1 a) ∧
          x.2.2 ∉ markOf F SA i (ω i)) ∧
          (bwLet (rowData F SA i (ω i)) q τ).image φ  = E) := by
      rw [bE_mem_trialWordEdges α simp h hφ]
      constructor
      · rintro ⟨hl, hg, ⟨hz', hb⟩, he⟩
        exact ⟨⟨hg, hb, hz' ▸ (word_unmarked h i hq).mpr hl⟩, he⟩
      · rintro ⟨⟨hg, hb, hm⟩, he⟩
        have hl : ¬(rowData F SA i (ω i)).D.IsLast q := by
          intro hl
          apply hm
          rw [← hz]
          exact zOf_mem_marked (m := m) _ (h.valid i) rfl _ _ hq hl τ
        exact ⟨hl, hg, ⟨(zOf_word hl τ).symm.trans hz, hb⟩, he⟩
    simp only [hiff, ite_and, q]
  · intro q' _ hne
    rw [ite_eq_right]
    intro hf
    obtain ⟨hl, -, ⟨hz', -⟩, -⟩ := (bE_mem_trialWordEdges α simp h hφ q' g τ x E).mp hf
    exact hne (Fin.ext (zOf_inj (m := m) _ (h.valid i) rfl (h.unit _) (ω i).2 τ _ q'.2 _ hq
      ((zOf_word hl τ).trans (hz'.trans hz.symm))))
  · exact fun hn => absurd (mem_univ q) hn

/-- Expected number of word placements containing `f`, summed over the reserved rows. -/
def wordMass (simp : Bool) (h : RowsOK F SA ω ℓ) (ε : (Fin (2 * k) → V) → ℝ)
    (f : Finset (U5 V k hm C m) × Col5 k J) : ℝ :=
  ∑ i, ∑ φ, fillP α F SA ω ε i φ * wordIncidence α simp h i φ f

/-- Equation (5.8) with incidence of actual word placements. The sum runs
over all units of all reserved rows. -/
theorem wordMass_bE (simp : Bool) (h : RowsOK F SA ω ℓ) {ε : (Fin (2 * k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (g : Pool k J) (τ : BType k) (x : CellC k hm C m)
    (E : Finset V) (hE : E ⊆ interior α g) (hEc : E.card = k - τ.j)
    (hs : k ≤ Fintype.card V - (k - 1) * m) :
    wordMass α simp h ε (bE g τ x E) =
      (mslot (markOf F SA) ω g τ x.1 x.2.2 : ℝ) *
        (1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ)) := by
  rw [← slot_mass α h hε g τ x.1 x.2.2 E hE hEc hs, wordMass, Fintype.sum_prod_type,
    sum_eq_single g]
  · rw [sum_filter]
    apply sum_congr rfl
    intro r _
    have hsplit : ∀ (p : Prop) [Decidable p] (w : Equiv.Perm V → ℝ),
        (if p then ∑ φ, w φ else 0) = ∑ φ, if p then w φ else 0 := by
      intro p _ w
      rw [sum_ite_irrel, sum_const_zero]
    rw [hsplit]
    apply sum_congr rfl
    intro φ _
    by_cases hφ : φ ∈ rowFills α F SA ω (g, r)
    · rw [wordIncidence_bE α simp h hφ]
      simp only [true_and, eq_self, mul_ite, mul_zero]
    · simp [fillP, hφ]
  · intro g' _ hne
    apply sum_eq_zero
    intro r _
    apply sum_eq_zero
    intro φ _
    by_cases hφ : φ ∈ rowFills α F SA ω (g', r)
    · rw [wordIncidence_bE α simp h hφ]
      simp [Ne.symm hne]
    · simp [fillP, hφ]
  · exact fun hn => absurd (mem_univ g) hn

end

end TCF.Section5
