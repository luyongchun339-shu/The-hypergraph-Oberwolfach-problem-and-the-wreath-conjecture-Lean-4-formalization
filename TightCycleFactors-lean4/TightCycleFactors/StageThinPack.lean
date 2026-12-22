/- Stage 7. Apply Lemma 2.1 to the one list of remaining factors. -/
module

public import TightCycleFactors.StageThinRates

@[expose] public section
open Finset MeasureTheory Filter
open scoped Classical

namespace TCF.Section5.Thin

/-- The leftover of the packing has codegree at most γn, except on a set
of probability at most 1/8. The estimate applies to any coupling with the
selection of the encodings. -/
theorem pack_whp (h21 : Lemma_2_1) (k : ℕ) (hk : 3 ≤ k) (c γ : ℝ)
    (hc : 0 < c) (hg : 0 < γ) (hg' : γ ≤ 1/8) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ →
    ∃ δp : ℝ, 0 < δp ∧ ∃ n₀ : ℕ, ∀ (V ι : Type) [Fintype V] [DecidableEq V] [Fintype ι],
      n₀ ≤ Fintype.card V → ∀ (H : Finset (Finset V)) (G : ι → TightCycleFactor k V),
      IsKGraph k H → (maxCodegree k (kCompl k H) : ℝ) ≤ δp * Fintype.card V →
      c ≤ rho V ι k ξ → rho V ι k ξ ≤ 1 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
        (X : Ω → Finset (Finset V)), IsRandomSubgraph ν H (rho V ι k ξ) X →
        ν {x | ¬ ∃ P : ι → Finset (Finset V), IsPacking (X x) (fun i => (G i).edges) P ∧
          (maxCodegree k (X x \ univ.biUnion P) : ℝ) ≤ γ * Fintype.card V} ≤
          ENNReal.ofReal (1/8) := by
  obtain ⟨ξ₀,hξ₀,h⟩ := h21 k hk 1 1 1 c zero_lt_one hc γ hg
  refine ⟨ξ₀,hξ₀,?_⟩
  intro ξ hξ hξ'
  obtain ⟨δp,hδp,n₀,hh⟩ := h ξ hξ hξ'
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually (eventually_ge_atTop (1:ℝ)))
  refine ⟨δp,hδp,max n₀ N,?_⟩
  intro V ι _ _ _ hn H G hH hΔ hρ hρ' Ω _ ν _ X hX
  let n := Fintype.card V
  let Tr : Unit → PackTriple k :=
    fun _ => { W := V, G := H, J := ι, F := G, ρ := rho V ι k ξ }
  have hlog : 1 ≤ Real.log n ^ 2 := one_le_pow₀ (hN n (le_trans (le_max_right _ _) hn))
  have hcard : (Fintype.card Unit : ℝ) ≤ 1 * Real.log n ^ 2 := by simpa using hlog
  have hp : c / Real.log n ^ 2 ≤ rho V ι k ξ :=
    (div_le_self hc.le hlog).trans hρ
  have hout := hh n (le_trans (le_max_left _ _) hn) Unit Tr hcard
    (fun _ => ⟨hH,by rw [one_mul]; exact le_rfl,by rw [one_mul]; exact le_rfl,hΔ⟩)
    (fun _ => ⟨rfl,hp,hρ'⟩) Ω ν (fun _ => X) (fun _ => hX)
  apply le_trans _ (hout.trans (ENNReal.ofReal_le_ofReal hg'))
  apply measure_mono
  intro x hx hall
  obtain ⟨P,hP,hL⟩ := hall ()
  exact hx ⟨P,hP,hL.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hg.le hρ') (Nat.cast_nonneg _))⟩

end TCF.Section5.Thin
