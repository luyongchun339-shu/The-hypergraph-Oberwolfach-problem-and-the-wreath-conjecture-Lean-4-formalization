/-
Push the row trials onto placements and identify the induced edge weights.
-/
module

public import TightCycleFactors.StageWeightTypes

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

def drawWord (h : RowsOK F SA ω ℓ) (i : RRow k J hm C) (φ : Equiv.Perm V)
    (q : Fin m) (p : Pack α k hm C simp) : ℝ :=
  if hφ : φ ∈ rowFills α F SA ω i then
    if hl : ¬(rowData F SA i (ω i)).D.IsLast q then
      if word α simp ω i q (trialWord F SA ω i φ q) (trialWord_injective h i φ q.2 hl)
        (trialWord_interior α h hφ q.2 hl) = p then 1 else 0
    else 0
  else 0

def drawCycle (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (i : RRow k J hm C) (φ : Equiv.Perm V) (ρ : Fin (F i).numCycles) (p : Pack α k hm C simp) : ℝ :=
  if hφ : φ ∈ rowFills α F SA ω i then
    if hρ : ρ ∈ SA i then
      if cycle α (hs i ρ hρ).2 i (trialSimplex (F i) φ ρ) (trialSimplex_injective (F i) φ ρ)
        (trialSimplex_interior α h hφ hρ) = p then 1 else 0
    else 0
  else 0

/-- Multiplicity, counted by ordered placements, in a fixed filling. -/
def numDraws (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (i : RRow k J hm C) (φ : Equiv.Perm V) (p : Pack α k hm C simp) : ℝ :=
  (∑ q, drawWord α h i φ q p) + ∑ ρ ∈ SA i, drawCycle α h hs i φ ρ p

def weight (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (ε : (Fin (2 * k) → V) → ℝ) (p : Pack α k hm C simp) : ℝ :=
  ∑ i, ∑ φ, fillP α F SA ω ε i φ * numDraws α h hs i φ p

def hit (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m)
    (f : Edge5 V k J hm C m) (p : Pack α k hm C simp) : ℝ :=
  if Allowed F SA ω p ∧ f ∈ (T5 k J simp).pEdges (cl5 α) p.2 then 1 else 0

lemma drawWord_sum (h : RowsOK F SA ω ℓ) (f : Edge5 V k J hm C m)
    (i : RRow k J hm C) (φ : Equiv.Perm V) (hφ : φ ∈ rowFills α F SA ω i) (q : Fin m) :
    ∑ p : Pack α k hm C simp, drawWord α h i φ q p * hit α F SA ω f p =
      if f ∈ trialWordEdges α simp h i φ q then 1 else 0 := by
  unfold trialWordEdges
  rw [dite_eq_left hφ]
  by_cases hl : ¬(rowData F SA i (ω i)).D.IsLast q
  · have hp := word_allowed (simp := simp) α h i q hl (trialWord F SA ω i φ q)
      (trialWord_injective h i φ q.2 hl) (trialWord_interior α h hφ q.2 hl)
    simp only [drawWord, dite_eq_left hφ, dite_eq_left hl, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ↓reduceIte, hit, hp, true_and]
    rfl
  · simp only [drawWord, dite_eq_left hφ, dite_eq_right hl, zero_mul, sum_const_zero,
      notMem_empty, ↓reduceIte]

lemma drawCycle_sum (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (f : Edge5 V k J hm C m) (i : RRow k J hm C) (φ : Equiv.Perm V)
    (hφ : φ ∈ rowFills α F SA ω i) (ρ : Fin (F i).numCycles) (hr : ρ ∈ SA i) :
    ∑ p : Pack α k hm C simp, drawCycle α h hs i φ ρ p * hit α F SA ω f p =
      if f ∈ trialSimplexEdges α h hs i φ ρ then 1 else 0 := by
  have hp := cycle_allowed α h (hs i ρ hr).2 i (trialSimplex (F i) φ ρ)
    (trialSimplex_injective (F i) φ ρ) (trialSimplex_interior α h hφ hr)
  simp only [drawCycle, trialSimplexEdges, dite_eq_left hφ, dite_eq_left hr, ite_mul, one_mul,
    zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, hit, hp, true_and]
  rfl

lemma numDraws_sum (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (f : Edge5 V k J hm C m) (i : RRow k J hm C) (φ : Equiv.Perm V)
    (hφ : φ ∈ rowFills α F SA ω i) :
    ∑ p : Pack α k hm C simp, numDraws α h hs i φ p * hit α F SA ω f p =
      placementCount α h hs i φ f := by
  simp only [numDraws, add_mul, sum_mul, sum_add_distrib]
  unfold placementCount wordIncidence
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl (fun q _ => drawWord_sum α h f i φ hφ q)
  · rw [sum_comm]
    exact sum_congr rfl (fun ρ hr => drawCycle_sum α h hs f i φ hφ ρ hr)

/-- A single weight function yields the required sums for auxiliary and
main colours. -/
theorem weight_sum (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (ε : (Fin (2 * k) → V) → ℝ) (f : Edge5 V k J hm C m) :
    (T5 k J simp).auxWeightSum (cl5 α) (haux5 α (markOf F SA) ω)
      (fun τ φ => weight α h hs ε ⟨τ,φ⟩) f = placementMass α h hs ε f := by
  have he : (T5 k J simp).auxWeightSum (cl5 α) (haux5 α (markOf F SA) ω)
      (fun τ φ => weight α h hs ε ⟨τ,φ⟩) f =
      ∑ p : Pack α k hm C simp, weight α h hs ε p * hit α F SA ω f p := by
    rw [Fintype.sum_sigma]
    unfold Design.TemplateSystem.auxWeightSum
    apply sum_congr rfl
    intro τ _
    apply sum_congr rfl
    intro φ _
    unfold hit Allowed
    split_ifs <;> simp
  rw [he]
  simp only [weight, sum_mul, mul_assoc]
  rw [sum_comm]
  unfold placementMass
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro φ _
  rw [← mul_sum]
  by_cases hφ : φ ∈ rowFills α F SA ω i
  · rw [numDraws_sum α h hs f i φ hφ]
  · simp [fillP,hφ]

end
end TCF.Section5.StageWeight
