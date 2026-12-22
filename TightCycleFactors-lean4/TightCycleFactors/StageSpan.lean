/-
Formalization of L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

Section 5, Stage 6. Compare two families of main edges in the placement
lattice by their decoded vertex degrees and their counts at each slot.
-/
module

public import TightCycleFactors.StageSlot

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Classical

namespace TCF.Section5

open Design Exchange

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k J hm C m : ℕ} [NeZero m] {simp : Bool}

/-- A slot is specified by the pool, the boundary type and the coordinates
that occur in that boundary encoding. -/
abbrev Slot5 (V : Type*) (k J hm C m : ℕ) :=
  Pool k J × BType k × Finset (U5 V k hm C m)

/-- Slot of a boundary encoding. Internal encodings have no slot. -/
def key5 (f : Edge5 V k J hm C m) : Option (Slot5 V k J hm C m) :=
  match f.2 with
  | .B g τ => some (g, τ, f.1.filter (fun u => u.isLeft = false))
  | _ => none

lemma key5_bE (g : Pool k J) (τ : BType k) (x : CellC k hm C m) (E : Finset V) :
    key5 (bE g τ x E) = some (g, τ, slotCoords τ x) := by
  change some (g, τ, ((slotCoords τ x : Finset (U5 V k hm C m)) ∪
    E.map Function.Embedding.inl).filter (fun u => u.isLeft = false)) = _
  congr 3
  ext u
  cases u <;> simp [slotCoords, cvert]

variable (α : Fin J × ZMod m ↪ V)

/-- The decoded set in the original vertex type. -/
def physicalEdge (f : Edge5 V k J hm C m) : Finset V :=
  univ.filter fun v => Sum.inl v ∈ dec5 α f

lemma physicalEdge_pE (e : Finset V) :
    physicalEdge α (pE e : Edge5 V k J hm C m) = e := by
  ext v
  simp [physicalEdge, dec5_pE]

lemma physicalEdge_bE (g : Pool k J) (τ : BType k) (x : CellC k hm C m) (E : Finset V) :
    physicalEdge α (bE g τ x E) = E ∪ anchorVerts α g τ x := by
  ext v
  simp [physicalEdge, dec5_bE]

/-- Predicate for a main edge occurring in some placement. -/
def Main5 (simp : Bool) (f : Edge5 V k J hm C m) : Prop :=
  (T5 k J simp).Possible (cl5 α) f ∧ Col5.aux f.2 = false

lemma card_physicalEdge (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J)
    {f : Edge5 V k J hm C m} (hf : Main5 α simp f) : (physicalEdge α f).card = k := by
  have hd : (physicalEdge α f).map Function.Embedding.inl = dec5 α f := by
    have hsub := (dec5_spec hk hJ α hf.1 hf.2).1
    ext u
    constructor
    · intro hu
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hu
      exact (mem_filter.mp hv).2
    · intro hu
      obtain ⟨v, -, rfl⟩ := mem_map.mp (hsub hu)
      exact mem_map.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩
  have hc := (dec5_spec hk hJ α hf.1 hf.2).2
  rwa [← hd, card_map] at hc

/-- Simultaneous choice of the constants of (S2). -/
lemma slot_constants (hk : 3 ≤ k) (hJ : 2 * k * (k - 1) < J)
    (hi : ∀ g : Pool k J, 2 * k ≤ (interior α g).card) :
    ∃ c : Option (Slot5 V k J hm C m) → Edge5 V k J hm C m → ℤ, c none = 0 ∧
      ∀ f : Edge5 V k J hm C m, Main5 α simp f →
        Pi.single f (1 : ℤ) - (χ5 k J hm C m (physicalEdge α f) + c (key5 f)) ∈
          (T5 k J simp).placementLattice (cl5 α) := by
  classical
  have hJ' : 2 * k ≤ 5 * J := by
    have : 2 * k ≤ 2 * k * (k - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hslot : ∀ σ : Slot5 V k J hm C m, ∃ c : Edge5 V k J hm C m → ℤ,
      ∀ x : CellC k hm C m, slotCoords σ.2.1 x = σ.2.2 →
        ∀ E : Finset V, E ⊆ interior α σ.1 → E.card = k - σ.2.1.j →
          Pi.single (bE σ.1 σ.2.1 x E) (1 : ℤ) -
            (χ5 k J hm C m (E ∪ anchorVerts α σ.1 σ.2.1 x) + c) ∈
              (T5 k J simp).placementLattice (cl5 α) := by
    rintro ⟨g, τ, D⟩
    by_cases hx : ∃ x : CellC k hm C m, slotCoords τ x = D
    · obtain ⟨x, rfl⟩ := hx
      obtain ⟨c, hc⟩ := slot_constant (simp := simp) α hk hJ g x (hi g) τ
      refine ⟨c, ?_⟩
      intro x' hx'
      have ha : SlotAgree τ x' x :=
        (slotCoords_subset_iff (e := (∅ : Finset V))).mp (by
          change slotCoords τ x' = (slotCoords τ x : Finset (U5 V k hm C m)) at hx'
          rw [hx']
          exact subset_union_left)
      exact hc x' ha
    · exact ⟨0, fun x hx' => False.elim (hx ⟨x, hx'⟩)⟩
  choose c hc using hslot
  refine ⟨fun t => t.elim 0 c, rfl, ?_⟩
  intro f hf
  rcases possible_main hk hJ' α hf.1 hf.2 with
    ⟨e, -, rfl⟩ | ⟨g, τ, x, E, hEc, hE, rfl⟩
  · rw [physicalEdge_pE]
    change χ5 k J hm C m e - (χ5 k J hm C m e + 0) ∈ _
    rw [add_zero, sub_self]
    exact AddSubgroup.zero_mem _
  · rw [physicalEdge_bE, key5_bE]
    exact hc (g, τ, slotCoords τ x) x rfl E (fun _ hv => hE _ hv) hEc

/-- A family of main edges is allowed to have repetitions. In particular
this definition applies to the family of main edges of a list of placements. -/
def slotCount {ι : Type*} [Fintype ι] (E : ι → Edge5 V k J hm C m)
    (σ : Slot5 V k J hm C m) : ℕ := (univ.filter fun i => key5 (E i) = some σ).card

lemma sum_slot_constant {ι : Type*} [Fintype ι] (E : ι → Edge5 V k J hm C m)
    (c : Option (Slot5 V k J hm C m) → Edge5 V k J hm C m → ℤ) (hc : c none = 0) :
    ∑ i, c (key5 (E i)) = ∑ σ, slotCount E σ • c (some σ) := by
  rw [← Finset.sum_fiberwise' univ (fun i => key5 (E i)) c, Fintype.sum_option]
  simp only [hc, sum_const, smul_zero, zero_add, slotCount]

/-- The coordinate sum of a family of encodings. -/
def familyVec {ι : Type*} [Fintype ι] (E : ι → Edge5 V k J hm C m) : Edge5 V k J hm C m → ℤ :=
  ∑ i, Pi.single (E i) (1 : ℤ)

/-- The comparison argument of Stage 6. Slot counts cancel all constants
from (S2), and equal vertex degrees let us use (S1) and Lemma 2.3(iv). -/
theorem main_family_congr (hk : 3 ≤ k) (hJ : 2 * k * (k - 1) < J)
    (hi : ∀ g : Pool k J, 2 * k ≤ (interior α g).card)
    (hn : 2 * k + 1 ≤ Fintype.card V) (x : CellC k hm C m)
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (E : ι → Edge5 V k J hm C m) (E' : ι' → Edge5 V k J hm C m)
    (hm1 : ∀ i, Main5 α simp (E i)) (hm2 : ∀ j, Main5 α simp (E' j))
    (hslots : ∀ σ, slotCount E σ = slotCount E' σ)
    (hdeg : ∀ v : V, (univ.filter fun i => v ∈ physicalEdge α (E i)).card =
      (univ.filter fun j => v ∈ physicalEdge α (E' j)).card) :
    familyVec E - familyVec E' ∈ (T5 k J simp).placementLattice (cl5 α) := by
  have hJ' : 2 * k ≤ 5 * J := by
    have : 2 * k ≤ 2 * k * (k - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  let L := (T5 k J simp).placementLattice (cl5 α : U5 V k hm C m → Cls5 k J)
  have hχ := lemma_2_3_iv (k := k) (r := 0) hn (by omega) (χ5 k J hm C m) L
    (swap_mem_lattice α hk hJ x) (fun i => physicalEdge α (E i))
    (fun j => physicalEdge α (E' j)) (fun i => card_physicalEdge α hk hJ' (hm1 i))
    (fun j => card_physicalEdge α hk hJ' (hm2 j)) hdeg
  obtain ⟨c, hc, hres⟩ := slot_constants (simp := simp) (hm := hm) (C := C) α hk hJ hi
  have h1 := L.sum_mem (t := univ) (fun i _ => hres _ (hm1 i))
  have h2 := L.sum_mem (t := univ) (fun j _ => hres _ (hm2 j))
  rw [sum_sub_distrib, sum_add_distrib, sum_slot_constant E c hc,
    sum_congr rfl (f := fun σ => slotCount E σ • c (some σ))
      (g := fun σ => slotCount E' σ • c (some σ)) (fun σ _ => by rw [hslots])] at h1
  rw [sum_sub_distrib, sum_add_distrib, sum_slot_constant E' c hc] at h2
  have h3 := L.add_mem (L.sub_mem h1 h2) hχ
  convert h3 using 1
  unfold familyVec
  abel

/-- A coloured edge family counting each element of a finset once. -/
def members5 (H : Finset (Edge5 V k J hm C m)) : ↥H → Edge5 V k J hm C m := Subtype.val

lemma familyVec_members5 (H : Finset (Edge5 V k J hm C m)) :
    familyVec (members5 H) = (T5 k J simp).edgeVec H := by
  unfold familyVec members5
  rw [sum_coe_sort H (fun f => Pi.single f (1 : ℤ))]
  have h := Section4.edgeVec_image (T5 k J simp) H id Function.injective_id.injOn
  rw [image_id] at h
  exact h.symm

variable {ι : Type*} [Fintype ι]

/-- Main edges of a family of comparison placements. The index retains
the placement in which each occurrence of an edge was found. -/
def comparisonEdges (P : ι → Finset (Edge5 V k J hm C m)) :
    (Σ i, ↥((P i).filter fun f => Col5.aux f.2 = false)) → Edge5 V k J hm C m :=
  fun p => p.2.val

lemma familyVec_comparison (P : ι → Finset (Edge5 V k J hm C m)) :
    familyVec (comparisonEdges P) =
      ∑ i, (T5 k J simp).edgeVec ((P i).filter fun f => Col5.aux f.2 = false) := by
  unfold familyVec
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  exact familyVec_members5 _

/-- Auxiliary agreement is a coordinatewise assertion. There is one
occurrence of each auxiliary edge of `A` and no occurrences outside `A`. -/
lemma auxiliary_agreement (A : Finset (Edge5 V k J hm C m)) (hA : ∀ f ∈ A, Col5.aux f.2 = true)
    (P : ι → Finset (Edge5 V k J hm C m))
    (haux : ∀ f : Edge5 V k J hm C m, Col5.aux f.2 = true →
      (univ.filter fun i => f ∈ P i).card = if f ∈ A then 1 else 0) :
    (T5 k J simp).edgeVec A + familyVec (comparisonEdges P) =
      ∑ i, (T5 k J simp).edgeVec (P i) := by
  rw [familyVec_comparison (simp := simp)]
  funext f
  erw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  simp only [TemplateSystem.edgeVec, mem_filter]
  cases he : Col5.aux f.2
  · have hf : f ∉ A := fun ha => absurd (hA f ha) (by rw [he]; decide)
    simp [hf]
  · simp only [Bool.true_eq_false, and_false, ↓reduceIte, sum_const_zero, add_zero]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, haux f he]
    split_ifs <;> simp

/-- Stage 6, integer span by comparison. It suffices to exhibit placements
with the right auxiliary edge counts, decoded vertex degrees and slot counts.
The comparison placements need not be allowed in the host. -/
theorem integerSpan_by_comparison (hk : 3 ≤ k) (hJ : 2 * k * (k - 1) < J)
    (hi : ∀ g : Pool k J, 2 * k ≤ (interior α g).card)
    (hn : 2 * k + 1 ≤ Fintype.card V) (x : CellC k hm C m)
    (A H : Finset (Edge5 V k J hm C m)) (P : ι → Finset (Edge5 V k J hm C m))
    (hA : ∀ f ∈ A, Col5.aux f.2 = true) (hH : ∀ f ∈ H, Main5 α simp f)
    (hP : ∀ i, P i = ∅ ∨
      ∃ τ, ∃ φ : (T5 k J simp).Placement (cl5 α : U5 V k hm C m → Cls5 k J) τ,
        P i = (T5 k J simp).pEdges (cl5 α) φ)
    (haux : ∀ f : Edge5 V k J hm C m, Col5.aux f.2 = true →
      (univ.filter fun i => f ∈ P i).card = if f ∈ A then 1 else 0)
    (hslots : ∀ σ, slotCount (members5 H) σ = slotCount (comparisonEdges P) σ)
    (hdeg : ∀ v : V, (univ.filter fun i => v ∈ physicalEdge α (members5 H i)).card =
      (univ.filter fun j => v ∈ physicalEdge α (comparisonEdges P j)).card) :
    (T5 k J simp).IntegerSpan (cl5 α) (A ∪ H) := by
  let L := (T5 k J simp).placementLattice (cl5 α : U5 V k hm C m → Cls5 k J)
  have hmP : ∀ j, Main5 α simp (comparisonEdges P j) := by
    rintro ⟨i, f, hf⟩
    obtain ⟨hfi, hmain⟩ := mem_filter.mp hf
    refine ⟨?_, hmain⟩
    rcases hP i with he | ⟨τ, φ, he⟩
    · rw [he] at hfi
      exact absurd hfi (notMem_empty _)
    · rw [he] at hfi
      exact ⟨τ, φ, hfi⟩
  have hcomparison := main_family_congr α hk hJ hi hn x (members5 H) (comparisonEdges P)
    (fun i => hH _ i.2) hmP hslots hdeg
  have hsum : (T5 k J simp).edgeVec A + familyVec (comparisonEdges P) ∈ L := by
    rw [auxiliary_agreement A hA P haux]
    apply L.sum_mem
    intro i _
    rcases hP i with he | ⟨τ, φ, he⟩
    · rw [he]
      have hzero : (T5 k J simp).edgeVec (∅ : Finset (Edge5 V k J hm C m)) = 0 := by
        funext f
        simp [TemplateSystem.edgeVec]
      rw [hzero]
      exact L.zero_mem
    · rw [he]
      exact AddSubgroup.subset_closure ⟨τ, φ, rfl⟩
  have hd : Disjoint A H := by
    rw [disjoint_left]
    intro f hf hf'
    exact absurd (hA f hf) (by rw [(hH f hf').2]; decide)
  rw [TemplateSystem.IntegerSpan, Section4.edgeVec_union _ _ _ hd, ← familyVec_members5 H]
  convert L.add_mem hsum hcomparison using 1
  abel

end

end TCF.Section5
