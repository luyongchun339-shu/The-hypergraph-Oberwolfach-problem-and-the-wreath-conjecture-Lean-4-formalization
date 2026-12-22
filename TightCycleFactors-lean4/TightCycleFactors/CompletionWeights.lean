/-
Section 9. Simultaneous weights for every host within the permitted
line-by-line perturbation of the random host.
-/
module
public import TightCycleFactors.CompletionMean
public import TightCycleFactors.CompletionStability
public import TightCycleFactors.Section4Random

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace TCF.Design.Completion
open FinProb
noncomputable section

variable {k h n : ℕ} {T : TemplateSystem k} {U : Type} [Fintype U] [DecidableEq U]
  {cl : U → T.Cls} {τ : T.Tmpl} {H : Finset (T.CEdge U)}
  {V : Finset U} {dec : T.CEdge U → Finset U} {π : T.CEdge U → ℝ}
  {c₀ C₀ cπ c₄ C₄ ε : ℝ} {Cenc : ℕ} {w : (τ : T.Tmpl) → T.Placement cl τ → ℝ}


lemma aux_of_allowed (hs : T.RandomHostSetting cl n V H dec π c₀ C₀ cπ Cenc)
    {s : Finset U → Option (T.CEdge U)} {G : Finset (T.CEdge U)}
    (hp : T.Perturbed cl ε n (T.randomHost cl H dec s) G)
    (f : T.CEdge U) (hf : f ∈ G) :
    T.Possible cl f ∧ (T.aux f.2 = true → f ∈ H) := by
  by_cases h : f ∈ T.randomHost cl H dec s
  · rcases mem_union.mp h with h | h
    · exact ⟨(hs.aux_host f h).1, fun _ => h⟩
    · obtain ⟨-, h₁, h₂, -⟩ := (mem_filter' _).mp h
      exact ⟨h₁, by simp [h₂]⟩
  · obtain ⟨h₁,h₂⟩ := hp.1 f (mem_sdiff.mpr ⟨hf,h⟩)
    exact ⟨h₁, by simp [h₂]⟩

/-- All edge scores concentrate simultaneously. The deterministic perturbation
estimate also covers edges that are absent from the sample and added later. -/
theorem weights_whp (_hk : 3 ≤ k) (T : TemplateSystem k) (h : ℕ) (hh : 0 < h)
    (c₀ C₀ cπ c₄ C₄ : ℝ) (Cenc : ℕ) (_hc₀ : 0 < c₀) (hcπ : 0 < cπ) (hc₄ : 0 < c₄) :
    ∃ c' C' : ℝ, 0 < c' ∧ ∀ η δ : ℝ, 0 < η → 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (U : Type) [Fintype U] [DecidableEq U] (cl : U → T.Cls) (V : Finset U)
      (Haux : Finset (T.CEdge U)) (dec : T.CEdge U → Finset U) (π : T.CEdge U → ℝ)
      (w : (τ : T.Tmpl) → T.Placement cl τ → ℝ)
      (hs : T.RandomHostSetting cl n V Haux dec π c₀ C₀ cπ Cenc),
      T.DecodeInjective cl h dec → T.WeightCondition cl ε c₄ C₄ n Haux π w →
      μ (law hs hcπ) {s | ¬ ∀ G : Finset (T.CEdge U),
        T.Perturbed cl ε n (T.randomHost cl Haux dec s) G → T.Weights cl η c' C' n G} ≤
      ENNReal.ofReal δ := by
  let C' := max 0 C₄ * multiplier T cπ
  have hm : 0 < multiplier T cπ := zero_lt_one.trans_le (one_le_multiplier T cπ)
  obtain ⟨K,D,hK,hD,hstable⟩ := stability T C₀ C' (2 * multiplier T cπ) Cenc (by positivity)
  refine ⟨c₄, C', hc₄, ?_⟩
  intro η δ hη hδ
  let t := η / 3
  have ht : 0 < t := by unfold t; positivity
  let ε := min 1 (min (t * min 1 cπ) (t / K))
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := min_le_left _ _
  have h₁ : ε / min 1 cπ ≤ t :=
    (div_le_iff₀ (by positivity)).mpr ((min_le_right _ _).trans (min_le_left _ _))
  have h₂ : K * ε ≤ t := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨n₀, hn₀⟩ := eventually_edge_exp T C₀ t D δ ht hD hδ
  refine ⟨ε,he,n₀+1,?_⟩
  intro n hn U _ _ cl V H dec π w hs hi hw
  have hu := fun κ => (hs.class_size κ).2
  let y := boost cl H π w
  let G₀ := fun s => T.randomHost cl H dec s
  let Y (f : T.CEdge U) (s) := score cl y f (G₀ s)
  let q := law hs hcπ
  let F := univ.filter fun f : T.CEdge U => T.Possible cl f
  let bad (f : T.CEdge U) := {s | (T.aux f.2 = true → f ∈ H) ∧
    t ≤ |Y f s - ∑ z, weight q z * Y f z|}
  have hy := boost_size hs hcπ hw hc₄
  have stab (f : T.CEdge U) (hf : T.Possible cl f) (ha : T.aux f.2 = true → f ∈ H) :=
    hstable n (by omega) U cl V H dec π c₀ cπ hs hcπ y hy f
      (score_estimates hs hcπ hc₄ hh hi hw he' f hf ha).2 t ht
  have hbad : μ q (⋃ f ∈ F, bad f) ≤ ENNReal.ofReal δ := by
    refine le_trans (Section4.measure_biUnion_le_mul (μ q) F bad _ ?_)
      (ENNReal.ofReal_le_ofReal (hn₀ n (by omega) U cl hu))
    intro f hf
    by_cases ha : T.aux f.2 = true → f ∈ H
    · apply le_trans (measure_mono ?_) (stab f (mem_filter.mp hf).2 ha).1
      exact fun _ h => h.2
    · simp [bad, ha]
  apply le_trans (measure_mono ?_) hbad
  intro s hs'
  by_contra hgood
  apply hs'
  intro G hp
  refine ⟨y, ?_, ?_⟩
  · intro τ φ hφ
    have ha : T.AuxAllowed cl H φ := fun f hf => (aux_of_allowed hs hp f (hφ hf)).2
    exact ⟨(boost_bounds hs hcπ hw hc₄ φ ha).1, (hy τ φ).2⟩
  · intro f hf
    obtain ⟨hf',ha⟩ := aux_of_allowed hs hp f hf
    have hv : |Y f s - ∑ z, weight q z * Y f z| < t :=
      lt_of_not_ge (fun h' => hgood (Set.mem_biUnion (mem_filter.mpr ⟨mem_univ f,hf'⟩)
        (show s ∈ bad f from ⟨ha,h'⟩)))
    have hmean : |(∑ z, weight q z * Y f z) - 1| ≤ t :=
      (score_estimates hs hcπ hc₄ hh hi hw he' f hf' ha).1.trans h₁
    have hpert : |score cl y f G - Y f s| ≤ t :=
      ((stab f hf' ha).2 ε he.le s G hp).trans h₂
    have hfinal : |score cl y f G - 1| ≤ η := by
      have hsum : 3 * t = η := by unfold t; ring
      rw [abs_lt] at hv
      rw [abs_le] at hmean hpert ⊢
      constructor <;> linarith only [hmean,hv,hpert,hsum]
    unfold score at hfinal
    rw [insert_eq_of_mem hf] at hfinal
    exact hfinal

end
end TCF.Design.Completion
