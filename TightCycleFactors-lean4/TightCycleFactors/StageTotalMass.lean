/-
Formalization of L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

Section 5, end of Stage 4. The masses of the encodings of a given set
sum to its expected number of occurrences outside the exceptional windows.
-/
module

public import TightCycleFactors.StageMass

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

open Section6 UnitData

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ} [NeZero m]
variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ} {simp : Bool}

/-- The Stage 3 encodings of a set of physical vertices. -/
def enc5 (k hm C : ℕ) (simp : Bool) (e : Finset V) :
    Finset (Finset (U5 V k hm C m) × Col5 k J) :=
  (T5 k J simp).encodings (cl5 α) (dec5 α) (e.map Function.Embedding.inl)

lemma mem_enc5 {e : Finset V} {f : Finset (U5 V k hm C m) × Col5 k J} :
    f ∈ enc5 α k hm C simp e ↔ (T5 k J simp).Possible (cl5 α) f ∧
      Col5.aux f.2 = false ∧ dec5 α f = e.map Function.Embedding.inl := by
  classical
  unfold enc5 Design.TemplateSystem.encodings
  rw [mem_filter, and_iff_right (mem_univ _)]

lemma trialWord_possible (h : RowsOK F SA ω ℓ) (i : RRow k J hm C) (φ : Equiv.Perm V) (q : Fin m)
    {f : Finset (U5 V k hm C m) × Col5 k J} (hf : f ∈ trialWordEdges α simp h i φ q) :
    (T5 k J simp).Possible (cl5 α) f := by
  unfold trialWordEdges at hf
  by_cases hφ : φ ∈ rowFills α F SA ω i
  · rw [dite_eq_left hφ] at hf
    by_cases hl : ¬ (rowData F SA i (ω i)).D.IsLast q
    · rw [dite_eq_left hl] at hf
      exact ⟨_, _, hf⟩
    · rw [dite_eq_right hl] at hf
      exact absurd hf (notMem_empty _)
  · rw [dite_eq_right hφ] at hf
    exact absurd hf (notMem_empty _)

lemma trialSimplex_possible (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (i : RRow k J hm C) (φ : Equiv.Perm V) (ρ : Fin (F i).numCycles)
    {f : Finset (U5 V k hm C m) × Col5 k J} (hf : f ∈ trialSimplexEdges α h hs i φ ρ) :
    (T5 k J simp).Possible (cl5 α) f := by
  unfold trialSimplexEdges at hf
  split_ifs at hf with hφ hl
  case neg => exact absurd hf (notMem_empty _)
  case neg => exact absurd hf (notMem_empty _)
  exact ⟨_, _, hf⟩

/-- All encodings other than the internal encoding have a boundary colour. -/
lemma exists_bE_of_mem_erase (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J)
    {e : Finset V} {f : Finset (U5 V k hm C m) × Col5 k J}
    (hf : f ∈ (enc5 α k hm C simp e).erase (pE e)) :
    ∃ g τ x E, f = bE g τ x E := by
  obtain ⟨hne, hm⟩ := mem_erase.mp hf
  obtain ⟨hp, hm', hd⟩ := (mem_enc5 α).mp hm
  rcases possible_main hk hJ α hp hm' with ⟨e', -, rfl⟩ | ⟨g, τ, x, E, -, -, rfl⟩
  · rw [dec5_pE] at hd
    exact absurd (congrArg pE (map_injective _ hd)) hne
  · exact ⟨g, τ, x, E, rfl⟩

/-- A boundary window is exceptional precisely when its unit is last. -/
lemma UnitData.bwin_exc_iff {R : UnitData k V} (hR : R.D.Valid ℓ)
    (hu : ∀ q, 3 * k - 1 ≤ R.u q) {q : ℕ} (hq : q < R.M) (τ : BType k) :
    bwin R q τ ∈ excWins R ↔ R.D.IsLast q := by
  constructor
  · exact fun he => isLast_of_bwin_exc hR hu hq τ (mem_filter.mp he).2
  · intro hl
    refine mem_filter.mpr ⟨bwin_mem_edges hR hu hq τ, ?_⟩
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (bwLet R q τ).card by
      rw [card_bwLet hR hu hq]; have := τ.j_le; have := τ.one_le_j; omega)
    obtain ⟨a, ha, ha', rfl⟩ := mem_bwLet hR hu hq τ hv
    rw [bwin_eq hR hu hq, not_disjoint_iff]
    exact ⟨_, mem_union_right _ hv, (upos_mem_excVerts_iff hR hq ha').mpr ⟨hl, ha⟩⟩

/-- The boundary edge with label `τ` in the word of unit `q`. -/
def trialBoundary (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (i : RRow k J hm C)
    (φ : Equiv.Perm V) (q : Fin m) (τ : BType k) : Finset (U5 V k hm C m) × Col5 k J :=
  bE i.1 τ (wordCell ω i q) ((bwLet (rowData F SA i (ω i)) q τ).image φ)

lemma trialBoundary_injective (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (i : RRow k J hm C)
    (φ : Equiv.Perm V) (q : Fin m) : Function.Injective (trialBoundary F SA ω i φ q) :=
  fun _ _ he => (bE_eq_iff.mp he).2.1

/-- For a fixed word, all its boundary encodings of `e` are obtained by
taking the nonexceptional boundary windows equal to `e`. -/
theorem boundary_encodings (h : RowsOK F SA ω ℓ) {i : RRow k J hm C}
    {φ : Equiv.Perm V} (hφ : φ ∈ rowFills α F SA ω i) (q : Fin m) (e : Finset V) :
    ((enc5 α k hm C simp e).erase (pE e)).filter (· ∈ trialWordEdges α simp h i φ q) =
      (univ.filter fun τ : BType k => ¬ (rowData F SA i (ω i)).D.IsLast q ∧
        (bwin (rowData F SA i (ω i)) q τ).image φ = e).image (trialBoundary F SA ω i φ q) := by
  ext f
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hf, hf'⟩
    obtain ⟨g, τ, x, E, rfl⟩ := exists_bE_of_mem_erase α h.hk (by have := h.hJ; omega) hf
    obtain ⟨hl, hg, ha, he⟩ := (bE_mem_trialWordEdges α simp h hφ q g τ x E).mp hf'
    have hdec := ((mem_enc5 α).mp (mem_erase.mp hf).2).2.2
    rw [(decode_trial_boundary α simp h hφ q g τ x E hf').1] at hdec
    exact ⟨τ, mem_filter.mpr ⟨mem_univ _, hl, map_injective _ hdec⟩,
      (bE_eq_iff.mpr ⟨hg, rfl, ha, he⟩).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨-, hl, he⟩ := mem_filter.mp hτ
    have hf : trialBoundary F SA ω i φ q τ ∈ trialWordEdges α simp h i φ q :=
      (bE_mem_trialWordEdges α simp h hφ q _ τ _ _).mpr ⟨hl, rfl, ⟨rfl, fun _ _ => rfl⟩, rfl⟩
    have hd := (decode_trial_boundary α simp h hφ q _ τ _ _ hf).1
    rw [he] at hd
    exact ⟨mem_erase.mpr ⟨fun h' => absurd (congrArg Prod.snd h') nofun,
      (mem_enc5 α).mpr ⟨trialWord_possible α h i φ q hf, rfl, hd⟩⟩, hf⟩

/-- Summing incidence over boundary encodings gives the count of
nonexceptional boundary windows equal to the prescribed set. -/
theorem sum_boundary_count (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    {i : RRow k J hm C} {φ : Equiv.Perm V} (hφ : φ ∈ rowFills α F SA ω i) (e : Finset V) :
    ∑ f ∈ (enc5 α k hm C simp e).erase (pE e), placementCount α h hs i φ f =
      ((((bdEdges (rowData F SA i (ω i))) \ excWins (rowData F SA i (ω i))).filter
        fun w => w.image φ = e).card : ℝ) := by
  have h1 : ∀ f ∈ (enc5 α k hm C simp e).erase (pE e),
      placementCount α h hs i φ f = wordIncidence α simp h i φ f := by
    intro f hf
    obtain ⟨g, τ, x, E, rfl⟩ := exists_bE_of_mem_erase α h.hk (by have := h.hJ; omega) hf
    simp only [placementCount, bE_notMem_trialSimplexEdges, ↓reduceIte, sum_const_zero, add_zero]
  rw [sum_congr rfl h1]
  unfold wordIncidence
  rw [sum_comm]
  let R := rowData F SA i (ω i)
  have h2 : ((bdEdges R \ excWins R).filter fun w => w.image φ = e) =
      (bdEdges R).filter (fun w => w ∉ excWins R ∧ w.image φ = e) := by
    ext w
    simp only [mem_sdiff, mem_filter, and_assoc]
  have h3 : ∀ (s : Finset (Finset V)) (p : Finset V → Prop) [DecidablePred p],
      ((s.filter p).card : ℝ) = ∑ w ∈ s, if p w then 1 else 0 := by
    intro s p _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [h2, h3, bdEdges, sum_image (bwin_injOn (h.valid i) (h.hu i) (by have := h.hk; omega)),
    sum_product, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, boundary_encodings α h hφ,
    card_image_of_injective _ (trialBoundary_injective F SA ω i φ q)]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  apply filter_congr
  intro τ _
  exact and_congr_left' (not_congr (bwin_exc_iff (h.valid i) (h.hu i) q.2 τ).symm)

lemma sum_count_split (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (i : RRow k J hm C) (φ : Equiv.Perm V) (e : Finset V) :
    ∑ f ∈ enc5 α k hm C simp e, placementCount α h hs i φ f =
      (∑ f ∈ (enc5 α k hm C simp e).erase (pE e), placementCount α h hs i φ f) +
        placementCount α h hs i φ (pE e) := by
  by_cases hp : pE e ∈ enc5 α k hm C simp e
  · exact (sum_erase_add _ _ hp).symm
  · have h1 : ∀ q : Fin m, pE e ∉ trialWordEdges α simp h i φ q :=
      fun q hf => hp ((mem_enc5 α).mpr ⟨trialWord_possible α h i φ q hf, rfl, rfl⟩)
    have h2 : ∀ ρ, pE e ∉ trialSimplexEdges α h hs i φ ρ :=
      fun ρ hf => hp ((mem_enc5 α).mpr ⟨trialSimplex_possible α h hs i φ ρ hf, rfl, rfl⟩)
    rw [erase_eq_of_notMem hp]
    have hzero : placementCount α h hs i φ (pE e) = 0 := by
      simp only [placementCount, wordIncidence, h1, h2, ↓reduceIte, sum_const_zero, add_zero]
    rw [hzero, add_zero]

/-- Each nonexceptional occurrence of a set is represented by one
placement and one of its main edges. -/
theorem sum_placementCount (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    {i : RRow k J hm C} {φ : Equiv.Perm V} (hφ : φ ∈ rowFills α F SA ω i) (e : Finset V) :
    ∑ f ∈ enc5 α k hm C simp e, placementCount α h hs i φ f =
      ((((F i).edges \ excWins (rowData F SA i (ω i))).filter fun w => w.image φ = e).card : ℝ) := by
  rw [sum_count_split α h hs, sum_boundary_count α h hs hφ, placementCount_pE α h hs hφ]
  let R := rowData F SA i (ω i)
  have hdecomp : (F i).edges \ excWins R = (bdEdges R \ excWins R) ∪ inside R := by
    have hsub : bdEdges R ⊆ (F i).edges := bdEdges_subset (h.valid i) (h.hu i)
    ext w
    simp only [inside, mem_sdiff, mem_union, not_or]
    by_cases hb : w ∈ bdEdges R
    · have he : w ∈ (F i).edges := hsub hb
      simp [hb, he]
    · simp only [hb, false_and, false_or, not_false_eq_true, true_and]
      rfl
  have hdis : Disjoint (bdEdges R \ excWins R) (inside R) := by
    rw [disjoint_left]
    intro w hw hw'
    exact (mem_sdiff.mp hw').2 (mem_union_left _ (mem_sdiff.mp hw).1)
  rw [hdecomp, filter_union, card_union_of_disjoint (hdis.mono (filter_subset _ _) (filter_subset _ _)),
    Nat.cast_add]

/-- Last assertion of Stage 4, in exact form. -/
theorem sum_placementMass (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (ε : (Fin (2 * k) → V) → ℝ) (e : Finset V) :
    ∑ f ∈ enc5 α k hm C simp e, placementMass α h hs ε f =
      expWin α F SA ω ε e - excWin α F SA ω ε e := by
  unfold placementMass expWin excWin
  rw [sum_comm, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, ← sum_sub_distrib]
  apply sum_congr rfl
  intro φ _
  rw [← mul_sum, ← mul_sub]
  by_cases hφ : φ ∈ rowFills α F SA ω i
  · rw [sum_placementCount α h hs hφ]
    congr 1
    let S := excWins (rowData F SA i (ω i))
    have hsub : S ⊆ (F i).edges := filter_subset _ _
    have heq : (F i).edges = ((F i).edges \ S) ∪ S := (sdiff_union_of_subset hsub).symm
    have hd : Disjoint ((F i).edges \ S) S := sdiff_disjoint
    unfold winCount
    conv_rhs => lhs; arg 1; arg 1; rw [heq]
    rw [filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),
      Nat.cast_add, add_sub_cancel_right]
  · simp [fillP, hφ]

/-- The boundary mass in Stage 7 is bounded by the expected number of
boundary windows, which may also include exceptional windows. -/
theorem sum_boundary_mass_le (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    {ε : (Fin (2 * k) → V) → ℝ} (hε1 : ∀ T, |ε T| ≤ 1) (e : Finset V) :
    ∑ f ∈ (enc5 α k hm C simp e).erase (pE e), placementMass α h hs ε f ≤
      bdWin α F SA ω ε e := by
  unfold placementMass bdWin
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro φ _
  rw [← mul_sum]
  by_cases hφ : φ ∈ rowFills α F SA ω i
  · rw [sum_boundary_count α h hs hφ]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sdiff_subset)))
      (fillP_nonneg α hε1 i φ)
  · simp [fillP, hφ]

/-- The two estimates for the internal mass `μ_e` and the boundary mass
`b_e` at the start of Stage 7. -/
theorem mass_estimates (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    {ε : (Fin (2 * k) → V) → ℝ} (hε1 : ∀ T, |ε T| ≤ 1) (e : Finset V) :
    let b := ∑ f ∈ (enc5 α k hm C simp e).erase (pE e), placementMass α h hs ε f
    placementMass α h hs ε (pE e) + b = expWin α F SA ω ε e - excWin α F SA ω ε e ∧
      b ≤ bdWin α F SA ω ε e := by
  refine ⟨?_, sum_boundary_mass_le α h hs hε1 e⟩
  rw [← sum_placementMass α h hs, add_comm]
  unfold placementMass
  rw [sum_comm, sum_comm (s := enc5 α k hm C simp e), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, sum_comm (s := enc5 α k hm C simp e), ← sum_add_distrib]
  apply sum_congr rfl
  intro φ _
  rw [← mul_sum, ← mul_sum, ← mul_add, sum_count_split α h hs]

end

end TCF.Section5
