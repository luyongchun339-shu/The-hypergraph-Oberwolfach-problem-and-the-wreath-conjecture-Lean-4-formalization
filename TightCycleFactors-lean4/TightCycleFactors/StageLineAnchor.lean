/-
Stage 5. When only one slot coordinate varies, an anchor is fixed
throughout the line as soon as two different slots share that anchor.
-/
module

public import TightCycleFactors.StageSpan
public import TightCycleFactors.StageSparseDesign

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TCF.Section5.Sparse

variable {k J hm C m : ℕ} [NeZero m] {τ : BType k}
  {x y z : CellC k hm C m} {d : Dir k}

/-- Two slots on a line agree away from the varying coordinate. -/
def aligned (τ : BType k) (d : Dir k) (x y : CellC k hm C m) : Prop :=
  ∀ j ∈ insert Dir.z ((coordPos τ).image Dir.b), j ≠ d → coord x j = coord y j

def summands (τ : BType k) (a : Fin (k-1)) : Finset (Fin (k-2)) :=
  univ.filter fun i => if τ.1 then (i : ℕ) < a else a.val ≤ i.val

lemma summands_subset {a : Fin (k-1)} (ha : a ∈ anchorPos τ) :
    summands τ a ⊆ coordPos τ := by
  intro i hi
  simp only [anchorPos, summands, coordPos, mem_filter, mem_univ, true_and] at ha hi ⊢
  cases h : τ.1 <;> simp [h] at ha hi ⊢ <;> omega

def part (τ : BType k) (a : Fin (k-1)) (x : CellC k hm C m) :=
  ∑ i ∈ summands τ a, bval m i (x.1 i)

omit [NeZero m] in
lemma label_formula (τ : BType k) (a : Fin (k-1)) (x : CellC k hm C m) :
    slotLabel τ x.1 x.2.2 a = if τ.1 then x.2.2 + part τ a x else x.2.2 - part τ a x := by
  cases h : τ.1
  · simp [h,slotLabel,part,summands,bsum_sub_pre]
  · simp [h,slotLabel,part,summands,pre]

/-- Cancellation for the unique varying summand. -/
lemma part_inj (hm2 : m = 2 * hm) {a : Fin (k-1)} (ha : a ∈ anchorPos τ)
    {i : Fin (k-2)} (hi : i ∈ summands τ a) (hxy : aligned τ (.b i) x y)
    (he : part τ a x = part τ a y) : x.1 i = y.1 i := by
  let S := summands τ a
  have h : (∑ j ∈ S.erase i, bval m j (x.1 j)) = ∑ j ∈ S.erase i, bval m j (y.1 j) := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨hne, hmem⟩ := mem_erase.mp hj
    have hc : x.1 j = y.1 j := hxy (.b j)
      (mem_insert_of_mem (mem_image_of_mem _ (summands_subset ha hmem)))
      (fun heq => hne (Dir.b.inj heq))
    rw [hc]
  apply bval_injective hm2
  apply add_left_cancel (a := ∑ j ∈ S.erase i, bval m j (x.1 j))
  rw [sum_erase_add S _ hi, h, sum_erase_add S _ hi]
  exact he

lemma fixed_label (hm2 : m = 2 * hm) {a : Fin (k-1)} (ha : a ∈ anchorPos τ)
    (hxy : aligned τ d x y) (hxz : aligned τ d x z) (hne : ¬SlotAgree τ x y)
    (he : slotLabel τ x.1 x.2.2 a = slotLabel τ y.1 y.2.2 a) :
    slotLabel τ x.1 x.2.2 a = slotLabel τ z.1 z.2.2 a := by
  have hz : d ≠ Dir.z := by
    intro hd
    subst d
    have hb (i) (hi : i ∈ coordPos τ) : x.1 i = y.1 i :=
      hxy (.b i) (mem_insert_of_mem (mem_image_of_mem _ hi)) (by simp)
    have hp : part τ a x = part τ a y :=
      sum_congr rfl (fun j hj => congrArg (bval m j) (hb j (summands_subset ha hj)))
    rw [label_formula, label_formula, hp] at he
    apply hne
    refine ⟨?_, hb⟩
    split at he
    · exact add_right_cancel he
    · exact sub_left_inj.mp he
  have h1 := coord_z_eq_iff.mp (hxy .z (mem_insert_self _ _) (Ne.symm hz))
  have h2 := coord_z_eq_iff.mp (hxz .z (mem_insert_self _ _) (Ne.symm hz))
  rw [label_formula, label_formula, h1] at he
  have hp : part τ a x = part τ a y := by
    split at he
    · exact add_left_cancel he
    · exact sub_right_inj.mp he
  have hq : part τ a x = part τ a z := by
    apply sum_congr rfl
    intro i hi
    apply congrArg (bval m i)
    apply hxz (.b i) (mem_insert_of_mem (mem_image_of_mem _ (summands_subset ha hi)))
    intro hd
    subst d
    apply hne
    refine ⟨h1, ?_⟩
    intro j hj
    by_cases hji : j = i
    · subst j
      exact part_inj hm2 ha hi hxy hp
    exact hxy (.b j) (mem_insert_of_mem (mem_image_of_mem _ hj)) (fun h => hji (Dir.b.inj h))
  rw [label_formula, label_formula, h2, hq]

lemma fixed_anchor {V : Type} [DecidableEq V] {α : Fin J × ZMod m ↪ V}
    {g : Pool k J} {v : V} (hm2 : m = 2 * hm)
    (hxy : aligned τ d x y) (hxz : aligned τ d x z) (hne : ¬SlotAgree τ x y)
    (hv : v ∈ anchorVerts α g τ x) (hv' : v ∈ anchorVerts α g τ y) :
    v ∈ anchorVerts α g τ z := by
  obtain ⟨p,hp,rfl⟩ := mem_map.mp hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨b,_,he⟩ := mem_image.mp ((mem_map' α).mp hv')
  have hab : b = a := g.injective (congrArg Prod.fst he)
  subst b
  apply (mem_map' α).mpr
  refine mem_image.mpr ⟨a,ha,?_⟩
  exact Prod.ext rfl (fixed_label hm2 ha hxy hxz hne (congrArg Prod.snd he).symm).symm

end TCF.Section5.Sparse
