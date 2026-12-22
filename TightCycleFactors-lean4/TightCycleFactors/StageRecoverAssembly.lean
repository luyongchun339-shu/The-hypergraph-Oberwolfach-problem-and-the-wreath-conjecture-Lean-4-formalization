/- Joining the reserved rows and the packing. -/
module

public import TightCycleFactors.StageRecover
public import TightCycleFactors.StageCompareDegree

@[expose] public section
noncomputable section
open Finset Classical

namespace TCF.Section5

open Section6 UnitData

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ}
  [NeZero m] {simp : Bool} {ℓ : ℕ}
  {ι : Type*} [Fintype ι]

namespace Recover

lemma count_image {X Y : Type*} [DecidableEq Y] (s : Finset X) (f : X → Y)
    (hf : Set.InjOn f ↑s) (y : Y) :
    (s.filter fun a => f a = y).card = if y ∈ s.image f then 1 else 0 := by
  by_cases h : y ∈ s.image f
  · rw [ite_eq_left h, card_eq_one]
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    refine ⟨x, ?_⟩
    ext z
    rw [mem_filter, mem_singleton]
    exact ⟨fun hz => hf hz.1 hx hz.2, by rintro rfl; exact ⟨hx, rfl⟩⟩
  · rw [ite_eq_right h, card_eq_zero, filter_eq_empty_iff]
    exact fun x hx he => h (mem_image.mpr ⟨x, hx, he⟩)

lemma count_union (P : ι → Finset (Finset V))
    (hp : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (e : Finset V) :
    (∑ i, if e ∈ P i then (1 : ℕ) else 0) = if e ∈ univ.biUnion P then 1 else 0 := by
  by_cases h : e ∈ univ.biUnion P
  · rw [ite_eq_left h]
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp h
    rw [sum_eq_single_of_mem i hi, ite_eq_left he]
    intro j _ hj
    exact ite_eq_right fun he' => disjoint_left.mp (hp j i hj) he' he
  · rw [ite_eq_right h]
    exact sum_eq_zero fun i hi => ite_eq_right fun he => h (mem_biUnion.mpr ⟨i, hi, he⟩)

theorem decomposition_of_count (H : Finset (Finset V)) (F P : ι → Finset (Finset V))
    (hcopy : ∀ i, IsCopy (P i) (F i))
    (hc : ∀ e, (∑ i, if e ∈ P i then (1 : ℕ) else 0) = if e ∈ H then 1 else 0) :
    IsDecomposition H F P := by
  have he (e) : (univ.filter fun i => e ∈ P i).card = if e ∈ H then 1 else 0 :=
    (card_filter _ _).trans (hc e)
  refine ⟨⟨?_, hcopy, ?_⟩, ?_⟩
  · intro i e hi
    by_contra hn
    have h := he e
    rw [ite_eq_right hn, card_eq_zero, filter_eq_empty_iff] at h
    exact h (mem_univ i) hi
  · intro i j hn
    refine disjoint_left.mpr fun e hi hj => hn ?_
    have h : (univ.filter fun i => e ∈ P i).card ≤ 1 := by rw [he]; split <;> omega
    exact card_le_one.mp h i (mem_filter.mpr ⟨mem_univ _, hi⟩) j (mem_filter.mpr ⟨mem_univ _, hj⟩)
  · intro e hem
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (univ.filter fun i => e ∈ P i).card by
      rw [he, ite_eq_left hem]; omega)
    exact ⟨i, (mem_filter.mp hi).2⟩

end Recover

open Recover

variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m}

/-- From a template decomposition of the adjusted host and a packing of the
other rows, obtain copies of the prescribed list covering every edge once. -/
theorem hasFactorDecomposition_of_T5 (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i)
    (S : Finset (Edge5 V k J hm C m)) (hS : ∀ f ∈ S, Main5 α simp f)
    (H : Finset (Finset V)) (G : ι → TightCycleFactor k V) (P : ι → Finset (Finset V))
    (hexc : ∀ i w, w ∈ excWins (rowData F SA i (ω i)) → w.image (Φ i) ∈ H)
    (hinj : ∀ i w, w ∈ excWins (rowData F SA i (ω i)) → ∀ j t, t ∈ excWins (rowData F SA j (ω j)) →
      w.image (Φ i) = t.image (Φ j) → i = j)
    (hpack : IsPacking (H \ excUnion5 F SA ω Φ) (fun i => (G i).edges) P)
    (hdec : Set.BijOn (physicalEdge α) (↑S : Set (Edge5 V k J hm C m)) ↑((H \ excUnion5 F SA ω Φ) \ univ.biUnion P))
    (hd : (T5 k J simp).HasDecomposition (cl5 α) (auxAfter α F SA ω Φ ∪ S)) :
    HasFactorDecomposition H (Sum.elim F G) := by
  obtain ⟨Ψ, hfix, hcount⟩ := recover_windows α h hs Φ hΦ S hS hd
  let W := fun i => excWins (rowData F SA i (ω i))
  let Q := fun i => (F i).edges.image (fun w => w.image (Ψ i))
  let A := fun i => (W i).image fun w => w.image (Φ i)
  have ha : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hn
    refine disjoint_left.mpr fun e hi hj => hn ?_
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    obtain ⟨t,ht,he⟩ := mem_image.mp hj
    exact hinj i w hw j t ht he.symm
  have hA : univ.biUnion A ⊆ H := by
    intro e he
    obtain ⟨i, _, hmem⟩ := mem_biUnion.mp he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hmem
    exact hexc i w hw
  have hP : univ.biUnion P ⊆ H \ univ.biUnion A := by
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    exact hpack.1 i hi
  refine ⟨Sum.elim Q P, decomposition_of_count _ _ _ ?_ ?_⟩
  · rintro (i|i)
    · refine ⟨Ψ i, ?_⟩
      exact image_congr (fun w _ => (map_eq_image (Ψ i).toEmbedding w).symm)
    · exact hpack.2.1 i
  intro e
  have hrow (i) : (if e ∈ Q i then (1 : ℕ) else 0) =
      (((F i).edges \ W i).filter fun w => w.image (Ψ i) = e).card +
        (if e ∈ A i then 1 else 0) := by
    have hW : W i ⊆ (F i).edges := filter_subset _ _
    have hq : Set.InjOn (fun w : Finset V => w.image (Ψ i)) ↑(F i).edges :=
      (image_injective (Ψ i).injective).injOn
    have heq : A i = (W i).image fun w => w.image (Ψ i) :=
      image_congr (fun w hw => (hfix i w hw).symm)
    unfold Q
    rw [heq, ← count_image _ _ hq, ← count_image _ _ (hq.mono hW)]
    simp only [card_filter]
    exact (sum_sdiff hW).symm
  rw [Fintype.sum_sum_type]
  change (∑ i, if e ∈ Q i then (1 : ℕ) else 0) + (∑ j, if e ∈ P j then (1 : ℕ) else 0) = _
  rw [sum_congr rfl (fun i _ => hrow i), sum_add_distrib, count_union A ha, count_union P hpack.2.2]
  have hrest : S.image (physicalEdge α) = (H \ univ.biUnion A) \ univ.biUnion P := by
    ext e'
    rw [mem_image]
    exact ⟨by rintro ⟨f,hf,rfl⟩; exact hdec.1 hf, fun he => hdec.2.2 he⟩
  have hcnt := hcount e
  rw [count_image _ _ hdec.2.1, hrest] at hcnt
  unfold W
  rw [hcnt]
  by_cases hp : e ∈ univ.biUnion P
  · obtain ⟨he, hn⟩ := mem_sdiff.mp (hP hp)
    simp [he, hn, hp]
  by_cases he : e ∈ univ.biUnion A
  · simp [he, hA he, hp]
  simp [he, hp]

end TCF.Section5
