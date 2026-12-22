/- Stage 7. A slot and the physical edges eligible for it. -/
module

public import TightCycleFactors.StageRecoverGoal
public import TightCycleFactors.StageThinRound

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace TCF.Section5.Thin
open FinProb

set_option linter.unusedSectionVars false


open Section6 Sparse
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {k J hm C m : ℕ} [NeZero m] {simp : Bool} (α : Fin J × ZMod m ↪ V)

abbrev Index (k J hm C m : ℕ) := Pool k J × BType k × CellC k hm C m

def label (i : Index k J hm C m) : Slot5 V k J hm C m :=
  (i.1,i.2.1,slotCoords i.2.1 i.2.2)

def choices (i : Index k J hm C m) : Finset (Edge5 V k J hm C m) :=
  (powersetCard (k-i.2.1.j) (interior α i.1)).image (bE i.1 i.2.1 i.2.2)

theorem choices_spec {i : Index k J hm C m} {f : Edge5 V k J hm C m}
    (hf : f ∈ choices α i) : key5 f = some (label i) := by
  obtain ⟨E,_,rfl⟩ := mem_image.mp hf
  exact key5_bE _ _ _ _

theorem choices_of_key (hk : 3 ≤ k) (hJ : 2*k ≤ 5*J) {i : Index k J hm C m}
    {f : Edge5 V k J hm C m} (hf : Main5 α simp f)
    (he : key5 f = some (label i)) : f ∈ choices α i := by
  obtain ⟨g,τ,x⟩ := i
  change key5 f = some (g,τ,slotCoords τ x) at he
  rcases possible_main hk hJ α hf.1 hf.2 with ⟨E,-,rfl⟩ | ⟨g',τ',x',E,hc,hi,rfl⟩
  · exact absurd he nofun
  rw [key5_bE, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,he⟩ := he
  exact mem_image.mpr ⟨E,mem_powersetCard.mpr ⟨fun _ h => hi _ h,hc⟩,by
    change bE _ _ x E = _
    unfold bE
    rw [he]⟩

lemma letters (g : Pool k J) (τ : BType k) (x : CellC k hm C m)
    {E : Finset V} (hi : E ⊆ interior α g) :
    (physicalEdge α (bE g τ x E)).filter (· ∈ interior α g) = E := by
  rw [physicalEdge_bE]
  ext v
  rw [mem_filter, mem_union]
  exact ⟨fun h => h.1.resolve_right (fun ha => notMem_interior_of_mem_anchorVerts ha h.2),
    fun h => ⟨.inl h, hi h⟩⟩

theorem choices_inj (i : Index k J hm C m) :
    Set.InjOn (physicalEdge α) (choices α i : Set (Edge5 V k J hm C m)) := by
  intro f hf g hg he
  obtain ⟨E,hE,rfl⟩ := mem_image.mp hf
  obtain ⟨E',hE',rfl⟩ := mem_image.mp hg
  have h := congrArg (fun s : Finset V => s.filter (· ∈ interior α i.1)) he
  rw [letters α _ _ _ (mem_powersetCard.mp hE).1, letters α _ _ _ (mem_powersetCard.mp hE').1] at h
  rw [h]

theorem choices_card (i : Index k J hm C m) :
    (choices α i).card = (Fintype.card V - (k-1)*m).choose (k-i.2.1.j) := by
  have hi : Function.Injective (bE i.1 i.2.1 i.2.2 : Finset V → Edge5 V k J hm C m) :=
    fun _ _ h => (bE_eq_iff.mp h).2.2.2.symm
  rw [choices, card_image_of_injective _ hi,card_powersetCard,card_interior]

/-- Fix the anchors and all but one of the letters. The remaining choices
lost from the slot are bounded by one codegree of the complement. -/
theorem choices_loss (hk : 3 ≤ k) (i : Index k J hm C m) (H : Finset (Finset V)) :
    ((choices α i).filter fun f => physicalEdge α f ∉ H).card ≤
      (Fintype.card V)^(k-i.2.1.j-1) * maxCodegree k (kCompl k H) := by
  obtain ⟨g,τ,x⟩ := i
  let A := anchorVerts α g τ x
  have hA : A.card = τ.j := card_anchorVerts α g τ x
  have hj := τ.j_le
  let D := powersetCard (k-τ.j-1) (interior α g)
  let star := fun y : Finset V => (kCompl k H).filter fun e => y ∪ A ⊆ e
  have hd (y) (hy : y ⊆ interior α g) : Disjoint y A :=
    disjoint_left.mpr fun _ hv hw => notMem_interior_of_mem_anchorVerts hw (hy hv)
  have hstar : (D.biUnion star).card ≤ Fintype.card V ^ (k-τ.j-1) *
      maxCodegree k (kCompl k H) := by
    apply card_biUnion_le.trans
    apply le_trans (b := ∑ _ ∈ D, maxCodegree k (kCompl k H))
    · apply sum_le_sum
      intro y hy
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hy
      exact degree_le_maxCodegree _ (S := y ∪ A)
        (by rw [card_union_of_disjoint (hd y hsub),hcard,hA]; omega)
    rw [sum_const, smul_eq_mul]
    apply Nat.mul_le_mul_right
    unfold D
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (card_le_univ _) _)
  apply le_trans _ hstar
  refine card_le_card_of_injOn (physicalEdge α) ?_ ((choices_inj α (g,τ,x)).mono
    (fun _ hf => (mem_filter.mp hf).1))
  intro f hf
  obtain ⟨hf,hout⟩ := mem_filter.mp hf
  obtain ⟨E,hE,rfl⟩ := mem_image.mp hf
  obtain ⟨hE,hc⟩ := mem_powersetCard.mp hE
  change E.card = k-τ.j at hc
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < E.card by omega)
  refine mem_biUnion.mpr ⟨E.erase v,mem_powersetCard.mpr
    ⟨(erase_subset _ _).trans hE,by rw [card_erase_of_mem hv,hc]⟩,
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,hout⟩,?_⟩⟩
  · rw [physicalEdge_bE, card_union_of_disjoint (hd E hE), hA,hc]; omega
  · rw [physicalEdge_bE]
    exact union_subset_union (erase_subset _ _) (Subset.refl _)

theorem possible_mass {ℓ : ℕ} {F : RRow k J hm C → TightCycleFactor k V}
    {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
    {ω : RRow k J hm C → Finset (ZMod m) × ZMod m}
    (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA) (β : (Fin (2*k) → V) → ℝ)
    {f : Edge5 V k J hm C m} (hp : 0 < placementMass α h hs β f) :
    (T5 k J simp).Possible (cl5 α) f := by
  by_contra hn
  have h1 (i) (φ) (q) : f ∉ trialWordEdges α simp h i φ q :=
    fun hm => hn (trialWord_possible α h i φ q hm)
  have h2 (i) (φ) (r) : f ∉ trialSimplexEdges α h hs i φ r :=
    fun hm => hn (trialSimplex_possible α h hs i φ r hm)
  simp [placementMass,placementCount,wordIncidence,h1,h2] at hp

end TCF.Section5.Thin
