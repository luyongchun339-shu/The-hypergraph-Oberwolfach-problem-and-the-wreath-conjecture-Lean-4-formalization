/- Transporting the comparison family to a decomposition by row permutations. -/
module

public import TightCycleFactors.StageRecoverPiece

@[expose] public section
noncomputable section

open Finset Classical

namespace TCF.Section5.Recover

open Section6 UnitData

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ}
  [NeZero m] {simp : Bool}

lemma align_blocks {I I' : Type*} [Fintype I] [Fintype I']
    {a : I → Finset (Edge5 V k J hm C m)} {b : I' → Finset (Edge5 V k J hm C m)}
    {p : I → Block V k J hm C m} {q : I' → Block V k J hm C m}
    (hp : ∀ i, Describes (p i) (a i)) (hq : ∀ i, Describes (q i) (b i))
    (A : Finset (Edge5 V k J hm C m))
    (ha : ∀ f : Edge5 V k J hm C m, Col5.aux f.2 = true →
      (univ.filter fun i => f ∈ a i).card = if f ∈ A then 1 else 0)
    (hb : ∀ f : Edge5 V k J hm C m, Col5.aux f.2 = true →
      (univ.filter fun i => f ∈ b i).card = if f ∈ A then 1 else 0) :
    ∃ (e : I ≃ I') (σ : RRow k J hm C → Equiv.Perm V),
      (∀ i, (p i).move σ = q (e i)) ∧ ∀ r v, rowX m r v ∉ A → σ r v = v := by
  refine Piece.match_pieces p q (Nat.succ_pos k) (fun r v => rowX m r v ∈ A) ?_ ?_ ?_
  · intro r z
    trans (univ.filter fun i => rowS r z ∈ a i).card
    · apply congrArg Finset.card
      ext i
      simp only [mem_filter, (hp i).rowS_iff]
    trans (univ.filter fun i => rowS r z ∈ b i).card
    · rw [ha _ rfl, hb _ rfl]
    apply congrArg Finset.card
    ext i
    simp only [mem_filter, (hq i).rowS_iff]
  · intro r v
    rw [filter_congr (fun i _ => ((hp i).rowX_iff r v).symm), ha _ rfl]
    split_ifs <;> rfl
  · intro r v
    rw [filter_congr (fun i _ => ((hq i).rowX_iff r v).symm), hb _ rfl]
    split_ifs <;> rfl

/-- Incidences in a decomposition count once on the host and zero off it. -/
theorem count_design {α : Fin J × ZMod m ↪ V} {H : Finset (Edge5 V k J hm C m)}
    {D : Set ((τ : Tmpl5 k J simp) × (T5 k J simp).Placement (cl5 α : U5 V k hm C m → _) τ)}
    (hd : (T5 k J simp).IsDecompositionOf (cl5 α) H D) (f : Edge5 V k J hm C m) :
    (univ.filter fun i : ↥D => f ∈ (T5 k J simp).pEdges (cl5 α) i.val.2).card =
      if f ∈ H then 1 else 0 := by
  by_cases hf : f ∈ H
  · rw [ite_eq_left hf, card_eq_one]
    obtain ⟨i, ⟨hi, hfi⟩, hu⟩ := hd.2 f hf
    refine ⟨⟨i, hi⟩, ?_⟩
    ext j
    rw [mem_filter, mem_singleton]
    exact ⟨fun hj => Subtype.ext (hu _ ⟨j.property, hj.2⟩), by
      rintro rfl
      exact ⟨mem_univ _, hfi⟩⟩
  · rw [ite_eq_right hf, card_eq_zero, filter_eq_empty_iff]
    exact fun i _ hfi => hf (hd.1 _ i.property hfi)

variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ}

/-- The comparison family uses the empty set at marked gaps. Delete these
indices when matching the two families. -/
def live (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) :
    ((RRow k J hm C × Fin m) ⊕ (Σ i, ↥(SA i))) → Prop :=
  Sum.elim (fun p => ¬(rowData F SA p.1 (ω p.1)).D.IsLast p.2) (fun _ => True)

abbrev Live (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) := {i // live F SA ω i}

lemma card_live (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) (f : Edge5 V k J hm C m) :
    (univ.filter fun j : Live F SA ω => f ∈ trialPieces α h hs Φ j.val).card =
      (univ.filter fun j => f ∈ trialPieces α h hs Φ j).card := by
  rw [card_filter, card_filter, ← sum_subtype (univ.filter (live F SA ω))
    (fun j => by simp) (fun j => if f ∈ trialPieces α h hs Φ j then (1 : ℕ) else 0)]
  apply sum_subset (filter_subset _ _)
  rintro (⟨i,q⟩ | ⟨i,ρ⟩) _ hj
  · have hl : ¬ ¬(rowData F SA i (ω i)).D.IsLast q :=
      fun hl => hj (mem_filter.mpr ⟨mem_univ _, hl⟩)
    by_cases hφ : Φ i ∈ rowFills α F SA ω i
    · simp only [trialPieces, Sum.elim_inl, trialWordEdges, dite_eq_left hφ, dite_eq_right hl,
        notMem_empty, ite_false]
    · simp [trialPieces, trialWordEdges, hφ]
  · exact (hj (mem_filter.mpr ⟨mem_univ _, trivial⟩)).elim

/-- The same live index describes the same gap or reserved short cycle after
a change of filling. Its letters are transformed by the row permutation. -/
theorem trial_blocks (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i)
    (j : Live F SA ω) :
    ∃ p, Describes p (trialPieces α h hs Φ j.val) ∧
      ∀ σ : RRow k J hm C → Equiv.Perm V,
        (∀ i, (Φ i).trans (σ i) ∈ rowFills α F SA ω i) →
        Describes (p.move σ) (trialPieces α h hs (fun i => (Φ i).trans (σ i)) j.val) := by
  have hJ : 2 * k ≤ 5 * J := by have := h.hJ; omega
  rcases j with ⟨(⟨i,q⟩ | ⟨i,ρ,hρ⟩), hl⟩
  · change ¬(rowData F SA i (ω i)).D.IsLast q at hl
    refine ⟨block i.1 (wordCell ω i q) (.word (longWord ω i q))
      (trialWord F SA ω i (Φ i) q) (trialWord_injective h i (Φ i) q.2 hl), ?_, ?_⟩
    · simp only [trialPieces, Sum.elim_inl, trialWordEdges, dite_eq_left (hΦ i), dite_eq_left hl]
      exact describes_placement h.hk hJ α _ _ _ _ _
    · intro σ hσ
      simp only [trialPieces, Sum.elim_inl, trialWordEdges, dite_eq_left (hσ i), dite_eq_left hl]
      exact describes_placement h.hk hJ α _ _ _ _ _
  · refine ⟨block i.1 (i.2.1,i.2.2,(0 : ZMod m)) .simplex
      (trialSimplex (F i) (Φ i) ρ) (trialSimplex_injective (F i) (Φ i) ρ), ?_, ?_⟩
    · simp only [trialPieces, Sum.elim_inr, trialSimplexEdges, dite_eq_left (hΦ i), dite_eq_left hρ]
      exact describes_placement h.hk hJ α _ _ _ _ _
    · intro σ hσ
      simp only [trialPieces, Sum.elim_inr, trialSimplexEdges, dite_eq_left (hσ i), dite_eq_left hρ]
      exact describes_placement h.hk hJ α _ _ _ _ _

end TCF.Section5.Recover
