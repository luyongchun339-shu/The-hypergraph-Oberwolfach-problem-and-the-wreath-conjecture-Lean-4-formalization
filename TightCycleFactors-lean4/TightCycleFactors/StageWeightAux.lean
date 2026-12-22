/-
Sums at auxiliary edges in the Stage 7 weighting.
-/
module

public import TightCycleFactors.StageWeightLaw

@[expose] public section
set_option linter.unusedSectionVars false
open Finset
open scoped Classical

namespace TCF.Section5.StageWeight
open Section6 UnitData

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ} [NeZero m]
variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ} {simp : Bool}

/-- A sum of one variable per row which is constant for every valid tuple
of row fillings has the same expectation under all the row marginals. -/
lemma rows_expectation (h : RowsOK F SA ω ℓ) {ε : (Fin (2*k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (g : RRow k J hm C → Equiv.Perm V → ℝ) (K : ℝ)
    (he : ∀ Φ : RRow k J hm C → Equiv.Perm V, (∀ i, Φ i ∈ rowFills α F SA ω i) →
      ∑ i, g i (Φ i) = K) :
    ∑ i, ∑ φ, fillP α F SA ω ε i φ * g i φ = K := by
  have hh (i) : (rowFills α F SA ω i).Nonempty := fills_nonempty (h.injOn α i)
  choose Φ hΦ using hh
  rw [← he Φ hΦ]
  apply sum_congr rfl
  intro i _
  have hi (φ) (hφ : φ ∈ rowFills α F SA ω i) : g i φ = g i (Φ i) := by
    let Ψ := Function.update Φ i φ
    have hΨ (j) : Ψ j ∈ rowFills α F SA ω j := by
      by_cases hj : j = i
      · subst j; simpa [Ψ] using hφ
      · rw [show Ψ j = Φ j from Function.update_of_ne hj _ _]; exact hΦ j
    have ht := (he Ψ hΨ).trans (he Φ hΦ).symm
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => g j (Φ j)) (mem_univ i)] at ht
    have heq : (∑ j ∈ univ.erase i, g j (Ψ j)) = ∑ j ∈ univ.erase i, g j (Φ j) :=
      sum_congr rfl fun j hj => congrArg (g j) (Function.update_of_ne (ne_of_mem_erase hj) _ _)
    rw [heq, show Ψ i = φ from Function.update_self _ _ _] at ht
    exact add_right_cancel ht
  calc
    _ = ∑ φ, fillP α F SA ω ε i φ * g i (Φ i) := by
      apply sum_congr rfl
      intro φ _
      by_cases hφ : φ ∈ rowFills α F SA ω i
      · rw [hi φ hφ]
      · simp [fillP,hφ]
    _ = _ := by rw [← sum_mul, sum_fillP α h hε, one_mul]

lemma placementCount_aux (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i)
    (f : Edge5 V k J hm C m) (ha : Col5.aux f.2 = true) :
    ∑ i, placementCount α h hs i (Φ i) f = if f ∈ auxAfter α F SA ω Φ then 1 else 0 := by
  rw [← trialPieces_count α h hs Φ f, comparison_aux α h hs Φ hΦ f ha]
  split <;> simp

theorem mass_sE (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    {ε : (Fin (2*k) → V) → ℝ} (hε : ∀ T, ε (tau T) = - ε T)
    (g : Pool k J) (b : Bool) (x : CellC k hm C m)
    (hf : sE g b x ∈ haux5 α (markOf F SA) ω) :
    placementMass α h hs ε (sE g b x) = 1 := by
  apply rows_expectation α h hε (fun i φ => placementCount α h hs i φ (sE g b x))
  intro Φ hΦ
  rw [placementCount_aux α h hs Φ hΦ _ rfl, ite_eq_left ((sE_mem_auxAfter α Φ g b x).mpr hf)]

theorem mass_rowX (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    {ε : (Fin (2*k) → V) → ℝ} (hε : ∀ T, ε (tau T) = - ε T)
    (hd : 1 ≤ Fintype.card V - (k-1) * m)
    (i : RRow k J hm C) (v : V) (hv : v ∈ interior α i.1) :
    placementMass α h hs ε (rowX m i v) +
      ((rowData F SA i (ω i)).excVerts.card : ℝ) / ((Fintype.card V - (k-1)*m : ℕ) : ℝ) = 1 := by
  let a := fun (φ : Equiv.Perm V) =>
    if v ∈ (rowData F SA i (ω i)).excVerts.image φ then (1 : ℝ) else 0
  let g (j : RRow k J hm C) (φ : Equiv.Perm V) :=
    placementCount α h hs j φ (rowX m i v) + (if i = j then a φ else 0)
  have he (Φ : RRow k J hm C → Equiv.Perm V) (hΦ : ∀ j, Φ j ∈ rowFills α F SA ω j) :
      ∑ j, g j (Φ j) = 1 := by
    unfold g
    rw [sum_add_distrib, placementCount_aux α h hs Φ hΦ _ rfl, sum_ite_eq, ite_eq_left (mem_univ i)]
    by_cases hu : v ∈ (rowData F SA i (ω i)).excVerts.image (Φ i) <;>
      simp [rowX_mem_auxAfter,hv,a,hu,-mem_image]
  have he' := rows_expectation α h hε g 1 he
  unfold g at he'
  simp only [mul_add, sum_add_distrib] at he'
  rw [sum_comm (f := fun j φ => fillP α F SA ω ε j φ * (if i = j then a φ else 0))] at he'
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte] at he'
  rw [← prob_exception α h hε i hd v hv]
  exact he'

theorem mass_aux (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    {ε : (Fin (2*k) → V) → ℝ} (hε : ∀ T, ε (tau T) = - ε T)
    (hd : 1 ≤ Fintype.card V - (k-1) * m)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hexc : ∀ i, ((rowData F SA i (ω i)).excVerts.card : ℝ) ≤
      δ * ((Fintype.card V - (k-1)*m : ℕ) : ℝ))
    (f : Edge5 V k J hm C m) (hf : f ∈ haux5 α (markOf F SA) ω) :
    |placementMass α h hs ε f - 1| ≤ δ := by
  have h0 := hf
  rcases mem_union.mp hf with hs' | hx
  · obtain ⟨⟨g,x⟩, -, rfl⟩ := mem_image.mp hs'
    rw [mass_sE α h hs hε _ _ _ h0, sub_self, abs_zero]
    exact hδ
  · obtain ⟨⟨g,x,v⟩, hv, rfl⟩ := mem_image.mp hx
    rw [xE_row]
    let i := cellRow g x
    have hm' := mass_rowX α h hs hε hd i v (mem_filter.mp hv).2
    have hb := (div_le_iff₀ (by exact_mod_cast (show 0 < Fintype.card V - (k-1)*m from hd) :
      0 < ((Fintype.card V - (k-1)*m : ℕ) : ℝ))).mpr (hexc i)
    have hp : (0:ℝ) ≤ ((rowData F SA i (ω i)).excVerts.card : ℝ) /
      ((Fintype.card V - (k-1)*m : ℕ) : ℝ) := by positivity
    change |placementMass α h hs ε (rowX m i v) - 1| ≤ δ
    rw [abs_le]
    constructor <;> linarith only [hp,hm',hb,hδ]

end
end TCF.Section5.StageWeight
