/-
Formalization of L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

Section 5, Stage 6. Use the placements of any fixed filling as the family
against which the host is compared. The comparison has exactly m_sigma
edges at each slot. Its decoded multiset is the nonexceptional windows.
-/
module

public import TightCycleFactors.StageSpan
public import TightCycleFactors.StageTotalMass

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Classical

namespace TCF.Section5

open Section6 UnitData

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ} [NeZero m]
variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ} {simp : Bool}

/-- The comparison uses all unmarked words and all set-aside cycles.
Marked units are assigned the empty set. -/
def trialPieces (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) :
    ((RRow k J hm C × Fin m) ⊕ (Σ i, ↥(SA i))) → Finset (Edge5 V k J hm C m) :=
  Sum.elim (fun p => trialWordEdges α simp h p.1 (Φ p.1) p.2)
    (fun p => trialSimplexEdges α h hs p.1 (Φ p.1) p.2)

lemma trialPieces_spec (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i) :
    ∀ j, trialPieces α h hs Φ j = ∅ ∨
      ∃ τ, ∃ φ : (T5 k J simp).Placement (cl5 α : U5 V k hm C m → Cls5 k J) τ,
        trialPieces α h hs Φ j = (T5 k J simp).pEdges (cl5 α) φ := by
  rintro (⟨i, q⟩ | ⟨i, ρ, hρ⟩)
  · simp only [trialPieces, Sum.elim_inl, trialWordEdges, dite_eq_left (hΦ i)]
    by_cases hl : ¬ (rowData F SA i (ω i)).D.IsLast q
    · rw [dite_eq_left hl]
      exact .inr ⟨_, _, rfl⟩
    · rw [dite_eq_right hl]
      exact .inl rfl
  · simp only [trialPieces, Sum.elim_inr, trialSimplexEdges, dite_eq_left (hΦ i), dite_eq_left hρ]
    exact .inr ⟨_, _, rfl⟩

lemma trialPieces_main (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) :
    ∀ j, Main5 α simp (comparisonEdges (trialPieces α h hs Φ) j) := by
  rintro ⟨(⟨i, q⟩ | ⟨i, ρ⟩), f, hf⟩
  · obtain ⟨he, ha⟩ := mem_filter.mp hf
    exact ⟨trialWord_possible α h i (Φ i) q he, ha⟩
  · obtain ⟨he, ha⟩ := mem_filter.mp hf
    exact ⟨trialSimplex_possible α h hs i (Φ i) ρ he, ha⟩

lemma trialPieces_count (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) (f : Edge5 V k J hm C m) :
    ((univ.filter fun j => f ∈ trialPieces α h hs Φ j).card : ℝ) =
      ∑ i, placementCount α h hs i (Φ i) f := by
  have hc : ∀ {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p],
      ((univ.filter p).card : ℝ) = ∑ j, if p j then 1 else 0 := by
    intro ι _ p _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hc, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
  unfold placementCount wordIncidence
  rw [sum_add_distrib]
  simp only [trialPieces, Sum.elim_inl, Sum.elim_inr]
  refine congrArg₂ (· + ·) rfl ?_
  apply sum_congr rfl
  intro i _
  exact sum_coe_sort (SA i) (fun ρ => if f ∈ trialSimplexEdges α h hs i (Φ i) ρ then (1 : ℝ) else 0)

lemma comparison_count {ι : Type*} [Fintype ι] (P : ι → Finset (Edge5 V k J hm C m))
    (Y : Finset (Edge5 V k J hm C m)) (hy : ∀ f ∈ Y, Col5.aux f.2 = false) :
    (univ.filter fun j => comparisonEdges P j ∈ Y).card =
      ∑ f ∈ Y, (univ.filter fun i => f ∈ P i).card := by
  rw [card_filter, Fintype.sum_sigma]
  simp only [card_filter]
  rw [sum_comm (s := Y)]
  apply sum_congr rfl
  intro i _
  unfold comparisonEdges
  rw [sum_coe_sort ((P i).filter fun f => Col5.aux f.2 = false) (fun f => if f ∈ Y then (1 : ℕ) else 0), ← sum_filter, ← sum_filter,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  congr 1
  ext f
  rw [mem_filter, mem_filter, mem_filter]
  exact ⟨fun hf => ⟨hf.2, hf.1.1⟩, fun hf => ⟨⟨hf.2, hy _ hf.1⟩, hf.1⟩⟩

lemma trialPieces_count_set (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) (Y : Finset (Edge5 V k J hm C m))
    (hy : ∀ f ∈ Y, Col5.aux f.2 = false) :
    ((univ.filter fun j => comparisonEdges (trialPieces α h hs Φ) j ∈ Y).card : ℝ) =
      ∑ i, ∑ f ∈ Y, placementCount α h hs i (Φ i) f := by
  rw [comparison_count _ _ hy, Nat.cast_sum, sum_comm]
  apply sum_congr rfl
  intro f _
  exact trialPieces_count α h hs Φ f

/-- Decoded comparison multiplicities are precisely those of the
nonexceptional windows of the filled rows. -/
theorem comparison_multiplicity (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i)
    (e : Finset V) :
    (univ.filter fun j =>
      physicalEdge α (comparisonEdges (trialPieces α h hs Φ) j) = e).card =
      ∑ i, (((F i).edges \ excWins (rowData F SA i (ω i))).filter
        fun w => w.image (Φ i) = e).card := by
  have hiff : ∀ j, physicalEdge α (comparisonEdges (trialPieces α h hs Φ) j) = e ↔
      comparisonEdges (trialPieces α h hs Φ) j ∈ enc5 α k hm C simp e := by
    intro j
    have hf := trialPieces_main α h hs Φ j
    rw [mem_enc5, and_iff_right hf.1, and_iff_right hf.2]
    rcases possible_main h.hk (by have := h.hJ; omega) α hf.1 hf.2 with
      ⟨E, -, he⟩ | ⟨g, τ, x, E, -, -, he⟩
    · rw [he, physicalEdge_pE, dec5_pE]
      exact (map_injective _).eq_iff.symm
    · rw [he, physicalEdge_bE, dec5_bE]
      exact (map_injective _).eq_iff.symm
  apply Nat.cast_injective (R := ℝ)
  rw [filter_congr (fun j _ => hiff j), trialPieces_count_set α h hs Φ _ (fun f hf =>
    ((mem_enc5 α).mp hf).2.1), Nat.cast_sum]
  exact sum_congr rfl fun i _ => sum_placementCount α h hs (hΦ i) e

lemma key5_iff_mem {f : Edge5 V k J hm C m} (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J)
    (hf : Main5 α simp f) (g : Pool k J) (τ : BType k) (x : CellC k hm C m) :
    key5 f = some (g, τ, slotCoords τ x) ↔ f ∈ univ.image (bE g τ x) := by
  rw [mem_image]
  constructor
  · intro he
    rcases possible_main hk hJ α hf.1 hf.2 with ⟨E, -, rfl⟩ | ⟨g', τ', x', E, -, -, rfl⟩
    · exact absurd he nofun
    rw [key5_bE, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    exact ⟨E, mem_univ _, by unfold bE; rw [he]⟩
  · rintro ⟨E, -, rfl⟩
    exact key5_bE g τ x E

lemma placementCount_slot (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    {i : RRow k J hm C} {φ : Equiv.Perm V} (hφ : φ ∈ rowFills α F SA ω i)
    (g : Pool k J) (τ : BType k) (x : CellC k hm C m) :
    ∑ f ∈ univ.image (bE g τ x), placementCount α h hs i φ f =
      if g = i.1 ∧ (∀ a ∈ coordPos τ, i.2.1 a = x.1 a) ∧ x.2.2 ∉ markOf F SA i (ω i)
      then 1 else 0 := by
  have hinj : Function.Injective (bE g τ x : Finset V → Edge5 V k J hm C m) :=
    fun _ _ he => (bE_eq_iff.mp he).2.2.2.symm
  rw [sum_image hinj.injOn]
  simp only [placementCount, bE_notMem_trialSimplexEdges, ↓reduceIte, sum_const_zero, add_zero,
    wordIncidence_bE α simp h hφ, sum_ite_irrel]
  simp

/-- The comparison family has precisely the required slot counts. -/
theorem comparison_slotCount (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i)
    (g : Pool k J) (τ : BType k) (x : CellC k hm C m) :
    slotCount (comparisonEdges (trialPieces α h hs Φ)) (g, τ, slotCoords τ x) =
      mslot (markOf F SA) ω g τ x.1 x.2.2 := by
  apply Nat.cast_injective (R := ℝ)
  rw [slotCount, filter_congr (fun j _ => key5_iff_mem α h.hk (by have := h.hJ; omega)
    (trialPieces_main α h hs Φ j) g τ x)]
  have hy : ∀ f ∈ univ.image (bE g τ x : Finset V → Edge5 V k J hm C m),
      Col5.aux f.2 = false := by
    intro f hf
    obtain ⟨E, -, rfl⟩ := mem_image.mp hf
    rfl
  rw [trialPieces_count_set α h hs Φ _ hy, sum_congr rfl (fun i _ =>
    placementCount_slot α h hs (hΦ i) g τ x), Fintype.sum_prod_type,
    sum_eq_single_of_mem g (mem_univ g)]
  · simp only [eq_self, true_and, mslot]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  · intro g' _ hne
    simp [Ne.symm hne]

/-- Degree of a decoded vertex among the comparison edges. -/
theorem comparison_degree (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i)
    (v : V) :
    (univ.filter fun j =>
      v ∈ physicalEdge α (comparisonEdges (trialPieces α h hs Φ) j)).card =
      ∑ i, (((F i).edges \ excWins (rowData F SA i (ω i))).filter
        fun w => v ∈ w.image (Φ i)).card := by
  let D := fun j => physicalEdge α (comparisonEdges (trialPieces α h hs Φ) j)
  rw [card_filter, ← Finset.sum_fiberwise' univ D
    (fun e => if v ∈ e then (1 : ℕ) else 0)]
  simp only [sum_const, smul_eq_mul, D, comparison_multiplicity α h hs Φ hΦ, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [card_filter, ← Finset.sum_fiberwise' _ (fun w : Finset V => w.image (Φ i))
    (fun e => if v ∈ e then (1 : ℕ) else 0)]
  simp only [sum_const, smul_eq_mul]

lemma slotCount_unrealized (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J)
    {ι : Type*} [Fintype ι] (E : ι → Edge5 V k J hm C m) (hE : ∀ j, Main5 α simp (E j))
    (g : Pool k J) (τ : BType k) (D : Finset (U5 V k hm C m))
    (hd : ¬ ∃ x : CellC k hm C m, slotCoords τ x = D) :
    slotCount E (g, τ, D) = 0 := by
  rw [slotCount, card_eq_zero, filter_eq_empty_iff]
  intro j _ hj
  rcases possible_main hk hJ α (hE j).1 (hE j).2 with
    ⟨e, -, he⟩ | ⟨g', τ', x, e, -, -, he⟩
  · rw [he] at hj
    exact absurd hj nofun
  · rw [he, key5_bE, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl, hd'⟩ := hj
    exact hd ⟨x, hd'⟩

/-- Stage 6 with the actual comparison placements of a fixed filling.
Auxiliary agreement and equality of the residual vertex degrees are
explicit hypotheses. The remaining condition counts encodings at slots. -/
theorem integerSpan_of_filling (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i)
    (hJ : 2 * k * (k - 1) < J)
    (hi : ∀ g : Pool k J, 2 * k ≤ (interior α g).card)
    (hn : 2 * k + 1 ≤ Fintype.card V) (x₀ : CellC k hm C m)
    (A H : Finset (Edge5 V k J hm C m))
    (hA : ∀ f ∈ A, Col5.aux f.2 = true) (hH : ∀ f ∈ H, Main5 α simp f)
    (haux : ∀ f : Edge5 V k J hm C m, Col5.aux f.2 = true →
      (univ.filter fun i => f ∈ trialPieces α h hs Φ i).card = if f ∈ A then 1 else 0)
    (hdeg : ∀ v : V, (univ.filter fun i => v ∈ physicalEdge α (members5 H i)).card =
      ∑ i, (((F i).edges \ excWins (rowData F SA i (ω i))).filter
        fun w => v ∈ w.image (Φ i)).card)
    (hslots : ∀ (g : Pool k J) (τ : BType k) (x : CellC k hm C m),
      slotCount (members5 H) (g, τ, slotCoords τ x) = mslot (markOf F SA) ω g τ x.1 x.2.2) :
    (T5 k J simp).IntegerSpan (cl5 α) (A ∪ H) := by
  refine integerSpan_by_comparison α h.hk hJ hi hn x₀ A H (trialPieces α h hs Φ) hA hH
    (trialPieces_spec α h hs Φ hΦ) haux ?_ ?_
  · rintro ⟨g, τ, D⟩
    by_cases hd : ∃ x : CellC k hm C m, slotCoords τ x = D
    · obtain ⟨x, rfl⟩ := hd
      exact (hslots g τ x).trans (comparison_slotCount α h hs Φ hΦ g τ x).symm
    · have hJ' : 2 * k ≤ 5 * J := by have := h.hJ; omega
      rw [slotCount_unrealized α h.hk hJ' (members5 H) (fun i => hH _ i.2) g τ D hd,
        slotCount_unrealized α h.hk hJ' _ (trialPieces_main α h hs Φ) g τ D hd]
  · exact fun v => (hdeg v).trans (comparison_degree α h hs Φ hΦ v).symm

end

end TCF.Section5
