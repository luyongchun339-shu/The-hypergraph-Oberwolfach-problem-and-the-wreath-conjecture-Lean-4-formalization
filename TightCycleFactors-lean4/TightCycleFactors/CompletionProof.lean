/-
Section 9. Completion from the deterministic design criterion.
-/
module

public import TightCycleFactors.CompletionExtension
public import TightCycleFactors.CompletionWeights

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace TCF

open Design Design.Completion FinProb

/-- **Lemma 2.2** from Lemma 9.3. Both high-probability estimates are
simultaneous over all admissible perturbations. Only the final application
of the design criterion requires the integer span hypothesis. -/
theorem lemma_2_2_of_lemma_9_3 (h93 : Design.Lemma_9_3) : Design.Lemma_2_2 := by
  intro k hk T
  obtain ⟨h,hh,hcrit⟩ := h93 k hk T
  refine ⟨h,hh,?_⟩
  intro c₀ C₀ cπ c₃ c₄ C₄ Cenc hc₀ hcπ hc₃ hc₄ δ hδ
  obtain ⟨b,ε₁,hb,he₁,hExt⟩ := extension_whp T h hh c₀ C₀ cπ c₃ Cenc hcπ hc₃
  obtain ⟨d,D,hd,hWt⟩ := weights_whp hk T h hh c₀ C₀ cπ c₄ C₄ Cenc hc₀ hcπ hc₄
  obtain ⟨η,hη,n₁,hdesign⟩ := hcrit c₀ C₀ b d D hc₀ hb hd
  have hhalf : 0 < δ / 2 := by positivity
  obtain ⟨n₂,hExt'⟩ := hExt (δ/2) hhalf
  obtain ⟨ε₂,he₂,n₃,hWt'⟩ := hWt η (δ/2) hη hhalf
  let ε := min ε₁ ε₂
  refine ⟨ε, lt_min he₁ he₂, max n₁ (max n₂ n₃), ?_⟩
  intro n hn U _ _ cl V H dec π w Ω _ P _ sel hs hsel haux hi hw
  have h₁ : ε ≤ ε₁ := min_le_left _ _
  have h₂ : ε ≤ ε₂ := min_le_right _ _
  have hw' : T.WeightCondition cl ε₂ c₄ C₄ n H π w :=
    ⟨hw.1,fun f hf => (hw.2.1 f hf).trans h₂,fun f hf ha => (hw.2.2 f hf ha).trans h₂⟩
  have hExt'' := hExt' n (by omega) U cl V H dec π hs haux hi
  have hWt'' := hWt' n (by omega) U cl V H dec π w hs hi hw'
  let E := {H₀ | ¬ ∀ G : Finset (T.CEdge U), T.Perturbed cl ε n H₀ G →
    T.IntegerSpan cl G → T.HasDecomposition cl G}
  change P {ω | T.randomHost cl H dec (sel ω) ∈ E} ≤ ENNReal.ofReal δ
  rw [transfer hs hcπ hsel E]
  have hsum := (measure_union_le _ _).trans (add_le_add hExt'' hWt'')
  rw [← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves] at hsum
  apply le_trans (measure_mono ?_) hsum
  intro s hs'
  by_contra hgood
  rcases not_or.mp hgood with ⟨he,hw⟩
  apply hs'
  intro G hp hspan
  have hrelax (r : ℝ) (hr : ε ≤ r) :
      T.Perturbed cl r n (T.randomHost cl H dec s) G :=
    ⟨hp.1,fun B κ c => (hp.2 B κ c).trans (mul_le_mul_of_nonneg_right hr (by positivity))⟩
  exact hdesign n (by omega) U cl hs.class_size G
    (fun f hf => (aux_of_allowed hs hp f hf).1) hspan
    (not_not.mp he G (hrelax ε₁ h₁)) (not_not.mp hw G (hrelax ε₂ h₂))

end TCF

