/-
Formalization of L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

Section 5, Stage 6, (S2). The cut between the letters inside and outside
a given boundary window, with both orientations treated at once.
-/
module

public import TightCycleFactors.StageSwap

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

open Section6 Exchange Design

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k J hm C m : ℕ} [NeZero m] {simp : Bool}

/-- The position immediately inside a slot's boundary. -/
def cutA (τ : BType k) : Fin (2 * k) :=
  ⟨if τ.1 then k + τ.j else k - τ.j - 1, by
    have := τ.one_le_j; have := τ.j_le; split_ifs <;> omega⟩

/-- The adjacent position outside the boundary. -/
def cutB (τ : BType k) : Fin (2 * k) :=
  ⟨if τ.1 then k + τ.j - 1 else k - τ.j, by
    have := τ.one_le_j; have := τ.j_le; split_ifs <;> omega⟩

/-- Starting position of the unique internal window changed by a swap at the cut. -/
def cutStart (τ : BType k) : ℕ := if τ.1 then τ.j else k - τ.j

def cutSlot (τ : BType k) := finL (2 * k) (letterIdx k (2 * k) τ)
def cutWin (τ : BType k) := finL (2 * k) (Ico (cutStart τ) (cutStart τ + k))

lemma cutStart_le (τ : BType k) : cutStart τ ≤ k := by
  have := τ.j_le
  unfold cutStart
  split_ifs <;> omega

lemma cut_roles (τ : BType k) :
    cutA τ ∈ cutSlot τ ∧ cutB τ ∉ cutSlot τ ∧ cutB τ ∈ cutWin τ ∧ cutA τ ∉ cutWin τ := by
  have := τ.j_le
  have := τ.one_le_j
  simp only [cutA, cutB, cutWin, cutSlot, cutStart, mem_finL, letterIdx, mem_Ico]
  split_ifs <;> simp only [mem_Ico, mem_range] <;> omega

lemma cut_disjoint (τ : BType k) : Disjoint (cutSlot τ) (cutWin τ) := by
  have := τ.j_le
  have := τ.one_le_j
  rw [disjoint_left]
  intro a ha ha'
  simp only [cutSlot, cutWin, cutStart, mem_finL, letterIdx, mem_Ico] at ha ha'
  split_ifs at ha ha' <;> simp only [mem_Ico, mem_range] at ha <;> omega

lemma card_cutSlot (τ : BType k) : (cutSlot τ).card = k - τ.j := by
  rw [cutSlot, card_finL (letterIdx_lt τ (by omega)), card_letterIdx τ (by omega)]

lemma card_cutWin (τ : BType k) : (cutWin τ).card = k := by
  have := cutStart_le τ
  rw [cutWin, card_finL (fun j hj => by have := mem_Ico.mp hj; omega), Nat.card_Ico]
  omega

lemma cut_other_slot (τ σ : BType k) (hne : σ ≠ τ) :
    cutA τ ∈ cutSlot σ ↔ cutB τ ∈ cutSlot σ := by
  have hj : σ.1 = τ.1 → σ.j ≠ τ.j := by
    intro hf he
    apply hne
    exact Prod.ext hf (Fin.ext (Nat.succ.inj he))
  have := τ.j_le
  have := τ.one_le_j
  have := σ.j_le
  have := σ.one_le_j
  simp only [cutA, cutB, cutSlot, mem_finL, letterIdx]
  by_cases hs : σ.1 = τ.1
  · specialize hj hs
    rw [hs]
    split_ifs <;> simp only [mem_Ico, mem_range] <;> omega
  · split_ifs with h1 h2 <;> simp only [mem_Ico, mem_range] <;> first | omega | grind

lemma cut_other_win (τ : BType k) {a : ℕ} (ha : a ≤ k) (hne : a ≠ cutStart τ) :
    cutA τ ∈ finL (2 * k) (Ico a (a + k)) ↔ cutB τ ∈ finL (2 * k) (Ico a (a + k)) := by
  have := τ.j_le
  have := τ.one_le_j
  simp only [cutA, cutB, mem_finL, mem_Ico, cutStart] at *
  split_ifs at hne ⊢ <;> omega

lemma swap_preserves_set {ι : Type*} [DecidableEq ι] (f : ι → V) (S : Finset ι) (a b : ι)
    (h : a ∈ S ↔ b ∈ S) : S.image (fun j => f (Equiv.swap a b j)) = S.image f := by
  have hmem : ∀ j ∈ S, Equiv.swap a b j ∈ S := by
    intro j hj
    by_cases ha : j = a
    · subst j
      rw [Equiv.swap_apply_left]
      exact h.mp hj
    by_cases hb : j = b
    · subst j
      rw [Equiv.swap_apply_right]
      exact h.mpr hj
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    exact hj
  ext v
  rw [mem_image, mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, hmem _ hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, hmem _ hj, by simp⟩

lemma swap_replaces_one {ι : Type*} [DecidableEq ι] (f : ι → V) (S : Finset ι) {a b : ι}
    (ha : a ∈ S) (hb : b ∉ S) :
    S.image (fun j => f (Equiv.swap a b j)) = insert (f b) ((S.erase a).image f) := by
  have hsub : (S.erase a).image (fun j => f (Equiv.swap a b j)) = (S.erase a).image f :=
    swap_preserves_set _ _ _ _ (iff_of_false (notMem_erase _ _)
      (fun h => hb (mem_of_mem_erase h)))
  conv_lhs => rw [← insert_erase ha, image_insert, Equiv.swap_apply_left, hsub]

lemma image_erase_insert {ι : Type*} [DecidableEq ι] (f : ι → V) {S : Finset ι} {a : ι}
    (ha : a ∈ S) : S.image f = insert (f a) ((S.erase a).image f) := by
  conv_lhs => rw [← insert_erase ha, image_insert]

/-- A transposition at a cut changes precisely one boundary and one
internal window. This is the first congruence in the slot swap identity. -/
theorem cut_swap_mem_lattice (α : Fin J × ZMod m ↪ V) (hk : 3 ≤ k)
    (hJ : 2 * k ≤ 5 * J) (g : Pool k J) (x : CellC k hm C m)
    (w : Fin (2 * k) → V) (hw : Function.Injective w) (hint : ∀ j, w j ∈ interior α g)
    (τ : BType k) :
    let w' := fun j => w (Equiv.swap (cutA τ) (cutB τ) j)
    (Pi.single (bE g τ x (shortLet w τ)) (1 : ℤ) - Pi.single (bE g τ x (shortLet w' τ)) 1) +
      (χ5 k J hm C m (shortWin w (cutStart τ)) - χ5 k J hm C m (shortWin w' (cutStart τ))) ∈
        (T5 k J simp).placementLattice (cl5 α) := by
  intro w'
  have h1 := shortWord_mem_lattice (simp := simp) α hk hJ g x w hw hint
  have h2 := shortWord_mem_lattice (simp := simp) α hk hJ g x w'
    (hw.comp (Equiv.swap _ _).injective) (fun j => hint _)
  have ha : shortAux g x w' = shortAux g x w :=
    shortAux_permute g x w _ (Equiv.swap _ _).surjective
  rw [ha] at h2
  have hsub := ((T5 k J simp).placementLattice
    (cl5 α : U5 V k hm C m → Cls5 k J)).sub_mem h1 h2
  rw [add_sub_add_comm, add_sub_add_left_eq_sub, ← sum_sub_distrib,
    ← sum_sub_distrib, sum_eq_single_of_mem τ (mem_univ _),
    sum_eq_single_of_mem (cutStart τ) (mem_range.mpr (Nat.lt_succ_of_le (cutStart_le τ)))] at hsub
  · exact hsub
  · intro a ha hne
    have he : shortWin w' a = shortWin w a := swap_preserves_set _ _ _ _ (cut_other_win τ (Nat.le_of_lt_succ (mem_range.mp ha)) hne)
    rw [he, sub_self]
  · intro σ _ hne
    have he : shortLet w' σ = shortLet w σ := swap_preserves_set _ _ _ _ (cut_other_slot τ σ hne)
    rw [he, sub_self]

/-- The slot residue is the difference of its boundary coordinate and
the coordinate of the decoded internal edge. -/
def slotResidue (α : Fin J × ZMod m ↪ V) (g : Pool k J) (τ : BType k)
    (x : CellC k hm C m) (E : Finset V) : Edge5 V k J hm C m → ℤ :=
  Pi.single (bE g τ x E) 1 - χ5 k J hm C m (E ∪ anchorVerts α g τ x)

/-- The second congruence of the slot swap identity uses (S1) for
the anchors and the other letters of the two changed windows. -/
theorem cut_residue_mem_lattice (α : Fin J × ZMod m ↪ V) (hk : 3 ≤ k)
    (hJ : 2 * k * (k - 1) < J) (g : Pool k J) (x : CellC k hm C m)
    (w : Fin (2 * k) → V) (hw : Function.Injective w) (hint : ∀ j, w j ∈ interior α g)
    (τ : BType k) :
    let w' := fun j => w (Equiv.swap (cutA τ) (cutB τ) j)
    slotResidue α g τ x (shortLet w τ) - slotResidue α g τ x (shortLet w' τ) ∈
        (T5 k J simp).placementLattice (cl5 α) := by
  intro w'
  have hJ' : 2 * k ≤ 5 * J := by
    have : 2 * k ≤ 2 * k * (k - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  let Y := ((cutSlot τ).erase (cutA τ)).image w
  let Z := ((cutWin τ).erase (cutB τ)).image w
  let A := anchorVerts α g τ x
  obtain ⟨ha, hb, hb', ha'⟩ := cut_roles τ
  have hY : ∀ j, w j ∈ Y ↔ j ∈ (cutSlot τ).erase (cutA τ) := fun _ =>
    by simp [Y, mem_image, hw.eq_iff]
  have hZ : ∀ j, w j ∈ Z ↔ j ∈ (cutWin τ).erase (cutB τ) := fun _ =>
    by simp [Z, mem_image, hw.eq_iff]
  have hA : ∀ j, w j ∉ A := fun j h => notMem_interior_of_mem_anchorVerts h (hint j)
  have hYA : Disjoint Y A := by
    rw [disjoint_left]
    intro v hv
    obtain ⟨j, -, rfl⟩ := mem_image.mp hv
    exact hA j
  have hAZ : Disjoint (Y ∪ A) Z := by
    rw [disjoint_left]
    intro v hv hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    exact disjoint_left.mp (cut_disjoint τ)
      (mem_of_mem_erase ((hY j).mp ((mem_union.mp hv).resolve_right (hA j))))
      (mem_of_mem_erase hj)
  have hq : (Quad.mk (Y ∪ A) (w (cutA τ)) (w (cutB τ)) Z).IsValid k 0 := by
    have := τ.one_le_j
    have := τ.j_le
    unfold Quad.IsValid
    dsimp only
    refine ⟨fun he => hb (hw he ▸ ha), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_union_of_disjoint hYA]
      unfold Y A
      rw [card_image_of_injective _ hw, card_erase_of_mem ha, card_cutSlot, card_anchorVerts]
      omega
    · unfold Z
      rw [card_image_of_injective _ hw, card_erase_of_mem hb', card_cutWin]
    · rw [mem_union, hY, not_or]
      exact ⟨notMem_erase _ _, hA _⟩
    · rw [mem_union, hY, not_or]
      exact ⟨fun h => hb (mem_of_mem_erase h), hA _⟩
    · rw [hZ]
      exact fun h => ha' (mem_of_mem_erase h)
    · rw [hZ]
      exact notMem_erase _ _
    · rw [disjoint_iff_inter_eq_empty.mp hAZ, card_empty]
  have h1 := cut_swap_mem_lattice (simp := simp) α hk hJ' g x w hw hint τ
  have h2 := swap_mem_lattice (simp := simp) α hk hJ x _ hq
  have h3 : shortLet w τ = insert (w (cutA τ)) Y := image_erase_insert w ha
  have h4 : shortLet w' τ = insert (w (cutB τ)) Y := swap_replaces_one w _ ha hb
  have h5 : shortWin w (cutStart τ) = insert (w (cutB τ)) Z := image_erase_insert w hb'
  have h6 : shortWin w' (cutStart τ) = insert (w (cutA τ)) Z := by
    unfold w'
    rw [Equiv.swap_comm]
    exact swap_replaces_one w _ hb' ha'
  have hsub := ((T5 k J simp).placementLattice
    (cl5 α : U5 V k hm C m → Cls5 k J)).sub_mem h1 h2
  change (_ - _) ∈ _ at hsub
  simp only [Quad.swap, h5] at hsub
  rw [h6] at hsub
  unfold slotResidue
  rw [h3, h4, insert_union, insert_union]
  convert hsub using 1
  rw [h3, h4]
  unfold A
  abel

end

end TCF.Section5
