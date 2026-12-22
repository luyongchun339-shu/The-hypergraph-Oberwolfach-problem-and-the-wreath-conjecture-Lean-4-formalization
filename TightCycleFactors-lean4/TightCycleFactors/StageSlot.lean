/-
Formalization of L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

Section 5, Stage 6, (S2). Any single replacement at a slot can be
realised in a short word. The residue of the boundary encoding depends
only on the slot.
-/
module

public import TightCycleFactors.StageCut

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

open Design

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k J hm C m : ℕ} [NeZero m] {simp : Bool}

private lemma prepend_injective {A B : Type*} {f : A → B} (hf : Function.Injective f)
    {x : B} (hx : ∀ a, x ≠ f a) :
    Function.Injective (fun a : Option A => a.elim x f) := by
  rintro (_ | a) (_ | b) he
  · rfl
  · exact absurd he (hx b)
  · exact absurd he.symm (hx a)
  · exact congrArg some (hf he)

/-- Prescribe two letters and the set of letters at further positions.
The construction also covers the empty set of further positions. -/
lemma word_with_pair {t : ℕ} {I Y : Finset V} (hI : t ≤ I.card) (hY : Y ⊆ I)
    {S : Finset (Fin t)} (hcard : S.card = Y.card)
    {u v : Fin t} (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v)
    {a b : V} (ha : a ∈ I) (hb : b ∈ I) (haY : a ∉ Y) (hbY : b ∉ Y) (hab : a ≠ b) :
    ∃ w : Fin t → V, Function.Injective w ∧ (∀ j, w j ∈ I) ∧
      S.image w = Y ∧ w u = a ∧ w v = b := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin t) ≤ Fintype.card ↥I by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hI)
  let d : ↥S ≃ ↥Y := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard])
  let f₀ : ↥S → Fin t := fun j => j.val
  let f₁ : Option ↥S → Fin t := fun j => j.elim v f₀
  let f : Option (Option ↥S) → Fin t := fun j => j.elim u f₁
  let g₀ : ↥S → ↥I := fun j => ⟨(d j).val, hY (d j).2⟩
  let g₁ : Option ↥S → ↥I := fun j => j.elim ⟨b, hb⟩ g₀
  let g : Option (Option ↥S) → ↥I := fun j => j.elim ⟨a, ha⟩ g₁
  have hf₀ : Function.Injective f₀ := Subtype.val_injective
  have hf₁ : Function.Injective f₁ := prepend_injective hf₀ (fun j he => hv (he.symm ▸ j.2))
  have hf : Function.Injective f := by
    apply prepend_injective hf₁
    rintro (_ | j)
    · exact huv
    · exact fun he => hu (he.symm ▸ j.2)
  have hg₀ : Function.Injective g₀ := fun _ _ he => d.injective (Subtype.ext (congrArg (fun z : ↥I => z.val) he))
  have hg₁ : Function.Injective g₁ := prepend_injective hg₀
    (fun j he => hbY ((show b = (d j).val from congrArg (fun z : ↥I => z.val) he).symm ▸ (d j).2))
  have hg : Function.Injective g := by
    apply prepend_injective hg₁
    rintro (_ | j) he
    · exact hab (congrArg Subtype.val he)
    · exact haY ((show a = (d j).val from congrArg (fun z : ↥I => z.val) he).symm ▸ (d j).2)
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (fun j => e (f j)) g (e.injective.comp hf) hg
  let w : Fin t → V := fun j => (π (e j)).val
  refine ⟨w, Subtype.val_injective.comp (π.injective.comp e.injective), fun j => (π (e j)).2,
    ?_, congrArg Subtype.val (hπ none), congrArg Subtype.val (hπ (some none))⟩
  have hw : ∀ j : ↥S, w j = (d j).val := fun j => congrArg Subtype.val (hπ (some (some j)))
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (hw ⟨j, hj⟩).symm ▸ (d ⟨j, hj⟩).2
  · intro hx
    obtain ⟨j, hj⟩ := d.surjective ⟨x, hx⟩
    exact ⟨j, j.2, (hw j).trans (congrArg Subtype.val hj)⟩

/-- A single replacement leaves the slot residue unchanged modulo the
placement lattice. -/
theorem slot_replacement (α : Fin J × ZMod m ↪ V) (hk : 3 ≤ k)
    (hJ : 2 * k * (k - 1) < J) (g : Pool k J) (x : CellC k hm C m)
    (hi : 2 * k ≤ (interior α g).card) (τ : BType k)
    {Y : Finset V} (hY : Y ⊆ interior α g) (hc : Y.card = k - τ.j - 1)
    {a b : V} (ha : a ∈ interior α g) (hb : b ∈ interior α g)
    (haY : a ∉ Y) (hbY : b ∉ Y) (hab : a ≠ b) :
    slotResidue α g τ x (insert a Y) - slotResidue α g τ x (insert b Y) ∈
        (T5 k J simp).placementLattice (cl5 α) := by
  obtain ⟨hu, hv, -, -⟩ := cut_roles τ
  have hcard : ((cutSlot τ).erase (cutA τ)).card = Y.card := by
    rw [card_erase_of_mem hu, card_cutSlot, hc]
  obtain ⟨w, hw, hint, hset, hwA, hwB⟩ := word_with_pair hi hY hcard
    (notMem_erase _ _) (fun h => hv (mem_of_mem_erase h)) (fun he => hv (he ▸ hu)) ha hb haY hbY hab
  have h1 := cut_residue_mem_lattice (simp := simp) α hk hJ g x w hw hint τ
  dsimp only at h1
  change slotResidue α g τ x ((cutSlot τ).image w) -
    slotResidue α g τ x ((cutSlot τ).image (fun j => w (Equiv.swap (cutA τ) (cutB τ) j))) ∈ _ at h1
  rw [image_erase_insert w hu, swap_replaces_one w _ hu hv, hset, hwA, hwB] at h1
  exact h1

/-- Connect two sets by replacing one letter at a time. -/
lemma slot_residue_congr (α : Fin J × ZMod m ↪ V) (hk : 3 ≤ k)
    (hJ : 2 * k * (k - 1) < J) (g : Pool k J) (x : CellC k hm C m)
    (hi : 2 * k ≤ (interior α g).card) (τ : BType k) {E E₀ : Finset V}
    (he : E ⊆ interior α g) (hec : E.card = k - τ.j)
    (he₀ : E₀ ⊆ interior α g) (he₀c : E₀.card = k - τ.j) :
    slotResidue α g τ x E - slotResidue α g τ x E₀ ∈
      (T5 k J simp).placementLattice (cl5 α) := by
  generalize hm' : (E \ E₀).card = n
  induction n generalizing E with
  | zero =>
    have hsub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hm')
    have heq := eq_of_subset_of_card_le hsub (by rw [hec, he₀c])
    rw [heq, sub_self]
    exact AddSubgroup.zero_mem _
  | succ n ih =>
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (E \ E₀).card by omega)
    have heq : (E₀ \ E).card = n + 1 := by
      rw [← card_sdiff_comm (hec.trans he₀c.symm)]
      exact hm'
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (E₀ \ E).card by omega)
    rw [mem_sdiff] at ha hb
    have hbY : b ∉ E.erase a := fun h => hb.2 (mem_of_mem_erase h)
    have hc : (E.erase a).card = k - τ.j - 1 := by rw [card_erase_of_mem ha.1, hec]
    have hstep := slot_replacement (simp := simp) α hk hJ g x hi τ
      ((erase_subset a E).trans he) hc (he ha.1) (he₀ hb.1)
      (notMem_erase _ _) hbY (fun h => hb.2 (h ▸ ha.1))
    rw [insert_erase ha.1] at hstep
    have hnew : insert b (E.erase a) ⊆ interior α g :=
      insert_subset (he₀ hb.1) ((erase_subset _ _).trans he)
    have hsize : (insert b (E.erase a)).card = k - τ.j := by
      rw [card_insert_of_notMem hbY, hc]
      have := τ.j_le
      omega
    have hdist : (insert b (E.erase a) \ E₀).card = n := by
      have he' : insert b (E.erase a) \ E₀ = (E \ E₀).erase a := by
        ext v
        simp only [mem_sdiff, mem_insert, mem_erase]
        by_cases hv : v = b
        · subst v
          simp [hb.1]
        · simp [hv, and_assoc]
      rw [he', card_erase_of_mem (mem_sdiff.mpr ha), hm']
      rfl
    have hrest := ih hnew hsize hdist
    have hh := ((T5 k J simp).placementLattice (cl5 α : U5 V k hm C m → Cls5 k J)).add_mem hstep hrest
    rwa [sub_add_sub_cancel] at hh

/-- (S2) One vector works for all encodings at the same slot, even if
the slot is represented by a different row. -/
theorem slot_constant (α : Fin J × ZMod m ↪ V) (hk : 3 ≤ k)
    (hJ : 2 * k * (k - 1) < J) (g : Pool k J) (x : CellC k hm C m)
    (hi : 2 * k ≤ (interior α g).card) (τ : BType k) :
    ∃ c : Edge5 V k J hm C m → ℤ, ∀ (x' : CellC k hm C m), SlotAgree τ x' x →
      ∀ E : Finset V, E ⊆ interior α g → E.card = k - τ.j →
        Pi.single (bE g τ x' E) (1 : ℤ) -
          (χ5 k J hm C m (E ∪ anchorVerts α g τ x') + c) ∈
            (T5 k J simp).placementLattice (cl5 α) := by
  obtain ⟨E₀, hE₀, hc₀⟩ := exists_subset_card_eq (s := interior α g) (n := k - τ.j) (by omega)
  refine ⟨slotResidue α g τ x E₀, ?_⟩
  intro x' hx E hE hc
  unfold bE
  rw [slotCoords_eq_of_agree hx, anchorVerts_eq_of_agree α g hx, ← sub_sub]
  exact slot_residue_congr α hk hJ g x hi τ hE hc hE₀ hc₀

end

end TCF.Section5
