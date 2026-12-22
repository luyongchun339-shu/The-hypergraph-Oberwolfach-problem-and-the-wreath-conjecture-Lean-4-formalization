/-
Stage 6. The exceptional windows and the packed factors cancel from the
two degree vectors at every physical vertex.
-/
module

public import TightCycleFactors.StageCompareIncidence

@[expose] public section
set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace TCF.Section5
open Section6 UnitData

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ} [NeZero m]
variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ} {simp : Bool}

/-- The set of exceptional edges after the embeddings in Stage 5. -/
def excUnion5 (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (Φ : RRow k J hm C → Equiv.Perm V) :
    Finset (Finset V) :=
  univ.biUnion fun i => (excWins (rowData F SA i (ω i))).image fun w => w.image (Φ i)

lemma degree_of_decoded_bij (S : Finset (Edge5 V k J hm C m)) (E : Finset (Finset V))
    (hdec : Set.BijOn (physicalEdge α) (↑S : Set (Edge5 V k J hm C m)) ↑E) (v : V) :
    (univ.filter fun i => v ∈ physicalEdge α (members5 S i)).card = degree E {v} := by
  apply card_nbij (fun i : ↥S => physicalEdge α i.val)
  · exact fun i hi => mem_filter.mpr ⟨hdec.1 i.property, singleton_subset_iff.mpr (mem_filter.mp hi).2⟩
  · exact fun i _ j _ he => Subtype.ext (hdec.2.1 i.property j.property he)
  · intro e he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    obtain ⟨f,hf,rfl⟩ := hdec.2.2 he
    exact ⟨⟨f,hf⟩,mem_filter.mpr ⟨mem_univ _,singleton_subset_iff.mp hv⟩,rfl⟩

lemma degree_excUnion5 (Φ : RRow k J hm C → Equiv.Perm V)
    (hinj : ∀ i w, w ∈ excWins (rowData F SA i (ω i)) → ∀ j t, t ∈ excWins (rowData F SA j (ω j)) →
      w.image (Φ i) = t.image (Φ j) → i = j) (v : V) :
    degree (excUnion5 F SA ω Φ) {v} =
      ∑ i, degree (excWins (rowData F SA i (ω i))) {(Φ i).symm v} := by
  unfold excUnion5
  rw [degree_biUnion]
  · apply sum_congr rfl
    intro i _
    rw [← degree_image_map_singleton (Φ i)]
    have he : (fun w : Finset V => w.image (Φ i)) = Finset.map (Φ i).toEmbedding := by
      funext w
      rw [map_eq_image]
      rfl
    rw [he]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    obtain ⟨t,ht,he⟩ := mem_image.mp he'
    exact hij (hinj i w hw j t ht he.symm)

lemma residual_degree_row (hk : 0 < k) (Φ : RRow k J hm C → Equiv.Perm V)
    (i : RRow k J hm C) (v : V) :
    (((F i).edges \ excWins (rowData F SA i (ω i))).filter
      fun w => v ∈ w.image (Φ i)).card +
      degree (excWins (rowData F SA i (ω i))) {(Φ i).symm v} = k := by
  have hs : excWins (rowData F SA i (ω i)) ⊆ (F i).edges := filter_subset _ _
  have he (w : Finset V) : v ∈ w.image (Φ i) ↔ {(Φ i).symm v} ⊆ w := by
    rw [mem_image,singleton_subset_iff]
    constructor
    · rintro ⟨a,ha,rfl⟩
      simpa
    exact fun hv => ⟨_,hv,(Φ i).apply_symm_apply v⟩
  rw [filter_congr (fun w _ => he w)]
  change degree _ _ + _ = _
  rw [degree_sdiff hs, Nat.sub_add_cancel (degree_mono hs _), (F i).degree_edges_singleton hk]

variable {ι : Type*} [Fintype ι]

theorem residual_degree (hk : 0 < k) (Φ : RRow k J hm C → Equiv.Perm V)
    (H : Finset (Finset V)) (G : ι → TightCycleFactor k V) (P : ι → Finset (Finset V))
    (hreg : IsRegular H (k * (Fintype.card (RRow k J hm C) + Fintype.card ι)))
    (hexc : ∀ i w, w ∈ excWins (rowData F SA i (ω i)) → w.image (Φ i) ∈ H)
    (hinj : ∀ i w, w ∈ excWins (rowData F SA i (ω i)) → ∀ j t, t ∈ excWins (rowData F SA j (ω j)) →
      w.image (Φ i) = t.image (Φ j) → i = j)
    (hpack : IsPacking (H \ excUnion5 F SA ω Φ) (fun i => (G i).edges) P) (v : V) :
    degree ((H \ excUnion5 F SA ω Φ) \ univ.biUnion P) {v} =
      ∑ i, (((F i).edges \ excWins (rowData F SA i (ω i))).filter
        fun w => v ∈ w.image (Φ i)).card := by
  have he : excUnion5 F SA ω Φ ⊆ H := by
    intro e he
    obtain ⟨i,-,hi⟩ := mem_biUnion.mp he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    exact hexc i w hw
  have hp : univ.biUnion P ⊆ H \ excUnion5 F SA ω Φ := by
    intro e he
    obtain ⟨i,-,hi⟩ := mem_biUnion.mp he
    exact hpack.1 i hi
  have hdeg : degree (univ.biUnion P) {v} = k * Fintype.card ι := by
    rw [degree_biUnion univ P (fun i _ j _ hij => hpack.2.2 i j hij)]
    have hd (i : ι) (_ : i ∈ univ) : degree (P i) {v} = k := by
      obtain ⟨σ,hσ⟩ := hpack.2.1 i
      rw [hσ, degree_image_map_singleton, (G i).degree_edges_singleton hk]
    rw [sum_congr rfl hd, sum_const, card_univ, smul_eq_mul, Nat.mul_comm]
  have hsum := sum_congr (s₁ := univ) rfl (fun i _ => residual_degree_row
    (F := F) (SA := SA) (ω := ω) hk Φ i v)
  rw [sum_add_distrib, ← degree_excUnion5 Φ hinj v, sum_const, card_univ, smul_eq_mul,
    Nat.mul_comm _ k] at hsum
  rw [degree_sdiff hp, hdeg, degree_sdiff he, hreg v, Nat.mul_add]
  omega

/-- Stage 6 of Lemma 3.2 including the auxiliary and degree checks. The
remaining hypothesis on the encoded edges is the exact count at each slot. -/
theorem integerSpan_after_packing (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i)
    (hJ : 2 * k * (k - 1) < J)
    (hi : ∀ g : Pool k J, 2 * k ≤ (interior α g).card)
    (hn : 2 * k + 1 ≤ Fintype.card V) (x₀ : CellC k hm C m)
    (S : Finset (Edge5 V k J hm C m)) (hS : ∀ f ∈ S, Main5 α simp f)
    (hslots : ∀ (g : Pool k J) (τ : BType k) (x : CellC k hm C m),
      slotCount (members5 S) (g, τ, slotCoords τ x) = mslot (markOf F SA) ω g τ x.1 x.2.2)
    (H : Finset (Finset V)) (G : ι → TightCycleFactor k V) (P : ι → Finset (Finset V))
    (hreg : IsRegular H (k * (Fintype.card (RRow k J hm C) + Fintype.card ι)))
    (hexc : ∀ i w, w ∈ excWins (rowData F SA i (ω i)) → w.image (Φ i) ∈ H)
    (hinj : ∀ i w, w ∈ excWins (rowData F SA i (ω i)) → ∀ j t, t ∈ excWins (rowData F SA j (ω j)) →
      w.image (Φ i) = t.image (Φ j) → i = j)
    (hpack : IsPacking (H \ excUnion5 F SA ω Φ) (fun i => (G i).edges) P)
    (hdec : Set.BijOn (physicalEdge α) (↑S : Set (Edge5 V k J hm C m)) ↑((H \ excUnion5 F SA ω Φ) \ univ.biUnion P)) :
    (T5 k J simp).IntegerSpan (cl5 α) (auxAfter α F SA ω Φ ∪ S) := by
  refine integerSpan_of_filling α h hs Φ hΦ hJ hi hn x₀ _ S (auxAfter_aux α Φ) hS
    (comparison_aux α h hs Φ hΦ) (fun v => ?_) hslots
  rw [degree_of_decoded_bij α S _ hdec]
  exact residual_degree (by have := h.hk; omega) Φ H G P hreg hexc hinj hpack v

end
end TCF.Section5
