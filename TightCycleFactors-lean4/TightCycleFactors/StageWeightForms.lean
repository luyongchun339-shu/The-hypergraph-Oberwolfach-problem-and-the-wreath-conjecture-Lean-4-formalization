/-
Marginal weights of ordered words and simplices.
-/
module

public import TightCycleFactors.StageWeightMass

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

lemma cycle_ne_word {i j : RRow k J hm C} {q : Fin m}
    {w : Fin (wlen k J (longWord ω i q)) → V} {y : Fin (k+1) → V}
    {hw : Function.Injective w} {hy : Function.Injective y}
    {hi : ∀ a, w a ∈ interior α i.1} {hj : ∀ a, y a ∈ interior α j.1} {ok : simp = true} :
    cycle α ok j y hy hj ≠ word α simp ω i q w hw hi :=
  fun he => absurd (congrArg (fun p : Pack α k hm C simp => p.1.kind) he) nofun

lemma numDraws_word (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (i : RRow k J hm C) (q : Fin m) (hl : ¬(rowData F SA i (ω i)).D.IsLast q)
    (w : Fin (wlen k J (longWord ω i q)) → V) (hw : Function.Injective w)
    (hi : ∀ a, w a ∈ interior α i.1) (j : RRow k J hm C)
    (φ : Equiv.Perm V) (hφ : φ ∈ rowFills α F SA ω j) :
    numDraws α h hs j φ (word α simp ω i q w hw hi) =
      if j = i then if trialWord F SA ω i φ q = w then 1 else 0 else 0 := by
  unfold numDraws
  have hz : (∑ ρ ∈ SA j, drawCycle α h hs j φ ρ (word α simp ω i q w hw hi)) = 0 := by
    apply sum_eq_zero
    intro ρ hr
    rw [drawCycle, dite_eq_left hφ, dite_eq_left hr, ite_eq_right (cycle_ne_word α)]
  rw [hz,add_zero]
  by_cases he : j = i
  · subst j
    rw [ite_eq_left rfl, sum_eq_single_of_mem q (mem_univ _)]
    · rw [drawWord,dite_eq_left hφ,dite_eq_left hl]
      exact if_congr sameWord rfl rfl
    · intro r _ hne
      rw [drawWord,dite_eq_left hφ]
      split
      · exact ite_eq_right fun he => hne (word_index h he).2
      · rfl
  · rw [ite_eq_right he]
    apply sum_eq_zero
    intro r _
    rw [drawWord,dite_eq_left hφ]
    split
    · exact ite_eq_right fun hh => he (word_index h hh).1
    · rfl

lemma numDraws_cycle (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (ok : simp = true) (i : RRow k J hm C)
    (w : Fin (k+1) → V) (hw : Function.Injective w)
    (hi : ∀ a, w a ∈ interior α i.1) (j : RRow k J hm C)
    (φ : Equiv.Perm V) (hφ : φ ∈ rowFills α F SA ω j) :
    numDraws α h hs j φ (cycle α ok i w hw hi) =
      if j = i then ∑ ρ ∈ SA i, (if trialSimplex (F i) φ ρ = w then 1 else 0) else 0 := by
  unfold numDraws
  have hz : (∑ q, drawWord α h j φ q (cycle α ok i w hw hi)) = 0 := by
    apply sum_eq_zero
    intro q _
    rw [drawWord,dite_eq_left hφ]
    split
    · exact ite_eq_right (Ne.symm (cycle_ne_word α))
    · rfl
  rw [hz,zero_add]
  by_cases he : j = i
  · subst j
    rw [ite_eq_left rfl]
    apply sum_congr rfl
    intro ρ hr
    rw [drawCycle,dite_eq_left hφ,dite_eq_left hr]
    exact if_congr sameWord rfl rfl
  · rw [ite_eq_right he]
    apply sum_eq_zero
    intro ρ hr
    rw [drawCycle,dite_eq_left hφ,dite_eq_left hr]
    refine ite_eq_right fun hh => he ?_
    unfold cycle at hh
    exact (sameRow hh).1

lemma weight_single_row (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (ε : (Fin (2 * k) → V) → ℝ) (p : Pack α k hm C simp)
    (i : RRow k J hm C) (g : Equiv.Perm V → ℝ)
    (he : ∀ j φ, φ ∈ rowFills α F SA ω j →
      numDraws α h hs j φ p = if j = i then g φ else 0) :
    weight α h hs ε p = ∑ φ, fillP α F SA ω ε i φ * g φ := by
  rw [weight, sum_eq_single_of_mem i (mem_univ _)]
  · apply sum_congr rfl
    intro φ _
    by_cases hφ : φ ∈ rowFills α F SA ω i
    · rw [he i φ hφ, ite_eq_left rfl]
    · simp [fillP,hφ]
  · intro j _ hj
    apply sum_eq_zero
    intro φ _
    by_cases hφ : φ ∈ rowFills α F SA ω j
    · rw [he j φ hφ, ite_eq_right hj, mul_zero]
    · simp [fillP,hφ]

theorem weight_word (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (ε : (Fin (2 * k) → V) → ℝ) (i : RRow k J hm C) (q : Fin m)
    (hl : ¬(rowData F SA i (ω i)).D.IsLast q)
    (w : Fin (wlen k J (longWord ω i q)) → V) (hw : Function.Injective w)
    (hi : ∀ a, w a ∈ interior α i.1) :
    weight α h hs ε (word α simp ω i q w hw hi) =
      ∑ φ, fillP α F SA ω ε i φ * (if trialWord F SA ω i φ q = w then 1 else 0) :=
  weight_single_row α h hs ε _ i _ (numDraws_word α h hs i q hl w hw hi)

theorem weight_cycle (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (ε : (Fin (2 * k) → V) → ℝ) (ok : simp = true) (i : RRow k J hm C)
    (w : Fin (k+1) → V) (hw : Function.Injective w)
    (hi : ∀ a, w a ∈ interior α i.1) :
    weight α h hs ε (cycle α ok i w hw hi) =
      ∑ ρ ∈ SA i, ∑ φ, fillP α F SA ω ε i φ * (if trialSimplex (F i) φ ρ = w then 1 else 0) := by
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact weight_single_row α h hs ε _ i _ (numDraws_cycle α h hs ok i w hw hi)

end
end TCF.Section5.StageWeight
