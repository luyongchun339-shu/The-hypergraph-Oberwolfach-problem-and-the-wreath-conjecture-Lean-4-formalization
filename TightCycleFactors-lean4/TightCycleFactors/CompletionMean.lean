/-
Section 9. Expected placement weights for the random host.
-/
module
public import TightCycleFactors.CompletionBoost
public import TightCycleFactors.CompletionSelection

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


def scale (T : TemplateSystem k) (π : T.CEdge U → ℝ) (f : T.CEdge U) : ℝ :=
  if T.aux f.2 = false then π f else 1

/-- Exactly the other main edges must be selected. -/
lemma forced_iff (hs : T.RandomHostSetting cl n V H dec π c₀ C₀ cπ Cenc)
    (φ : T.Placement cl τ) (ha : T.AuxAllowed cl H φ) (f : T.CEdge U)
    (s : Finset U → Option (T.CEdge U)) :
    T.Allowed cl (insert f (T.randomHost cl H dec s)) φ ↔
      ∀ g ∈ (mains cl φ).erase f, s (dec g) = some g := by
  constructor
  · intro he g hg
    obtain ⟨hne, hg'⟩ := mem_erase.mp hg
    obtain ⟨hp,hm⟩ := mem_filter.mp hg'
    have hx := (mem_insert.mp (he hp)).resolve_left hne
    rcases mem_union.mp hx with hgH | hgH
    · exact False.elim (by simpa [hm] using (hs.aux_host g hgH).2)
    · exact ((mem_filter' _).mp hgH).2.2.2
  · intro he g hg
    by_cases h : g = f
    · exact mem_insert.mpr (Or.inl h)
    apply mem_insert_of_mem
    cases hm : T.aux g.2 with
    | true => exact mem_union_left _ (ha g hg hm)
    | false =>
      exact mem_union_right _ ((mem_filter' _).mpr ⟨mem_univ _, ⟨τ,φ,hg⟩,hm,
        he _ (mem_erase.mpr ⟨h, mem_filter.mpr ⟨hg,hm⟩⟩)⟩)

lemma forced_mean (hs : T.RandomHostSetting cl n V H dec π c₀ C₀ cπ Cenc)
    (hc : 0 < cπ) (hh : 0 < h) (hi : T.DecodeInjective cl h dec)
    (φ : T.Placement cl τ) (f : T.CEdge U) :
    (∑ s, weight (law hs hc) s *
      (if T.Allowed cl (insert f (T.randomHost cl H dec s)) φ ∧ f ∈ T.pEdges cl φ then
        boost cl H π w τ φ else 0)) * scale T π f =
      if T.AuxAllowed cl H φ ∧ f ∈ T.pEdges cl φ then w τ φ else 0 := by
  by_cases ha : T.AuxAllowed cl H φ
  case neg => simp [boost, ha]
  by_cases hf : f ∈ T.pEdges cl φ
  case neg => simp [hf]
  let S := (mains cl φ).erase f
  let P := fun s : Finset U → Option (T.CEdge U) => ∀ g ∈ S, s (dec g) = some g
  have hp (g) (hg : g ∈ mains cl φ) : T.Possible cl g ∧ T.aux g.2 = false :=
    ⟨⟨τ, φ, (mem_filter.mp hg).1⟩, (mem_filter.mp hg).2⟩
  have hpos (g) (hg : g ∈ mains cl φ) : 0 < π g :=
    hc.trans_le (hs.π_lower _ (hp g hg).1 (hp g hg).2)
  have hμ : ∑ s ∈ univ.filter P, weight (law hs hc) s = ∏ g ∈ S, π g := by
    have hu := μ_selected hs hc S (fun g hg => hp g (mem_of_mem_erase hg))
      ((decode_mains hh hi φ).mono (Finset.coe_subset.mpr (erase_subset _ _)))
    have eq : μ (law hs hc) {s | ∀ g ∈ S, s (dec g) = some g} =
        ENNReal.ofReal (∑ s ∈ univ.filter P, weight (law hs hc) s) := by
      rw [μ_apply]
      congr 2
    rw [eq] at hu
    exact (ENNReal.ofReal_eq_ofReal_iff (sum_nonneg (fun _ _ => weight_nonneg _ _))
      (prod_nonneg (fun g hg => (hpos g (mem_of_mem_erase hg)).le))).mp hu
  have hprod : (∏ g ∈ S, π g) * scale T π f = ∏ g ∈ mains cl φ, π g := by
    by_cases hm : T.aux f.2 = false
    · rw [scale, ite_eq_left hm]
      exact prod_erase_mul _ _ (mem_filter.mpr ⟨hf,hm⟩)
    · have hnot : f ∉ mains cl φ := fun he => hm (mem_filter.mp he).2
      simp [S, scale, hm, erase_eq_of_notMem hnot]
  calc
    _ = (∑ s ∈ univ.filter P, weight (law hs hc) s) * boost cl H π w τ φ * scale T π f := by
      conv_rhs => rw [sum_mul, sum_filter]
      congr 1
      apply sum_congr rfl
      intro s _
      by_cases he : P s
      · rw [ite_eq_left he, ite_eq_left (And.intro ((forced_iff hs φ ha f s).mpr he) hf)]
      · rw [ite_eq_right he, ite_eq_right (fun h => he ((forced_iff hs φ ha f s).mp h.1)), mul_zero]
    _ = _ := by
      rw [hμ, mul_right_comm, hprod, boost, ite_eq_left ha, ite_eq_left ⟨ha,hf⟩]
      have hn := (prod_pos hpos).ne'
      field_simp

/-- Formula for the entire expected score. -/
lemma score_mean (hs : T.RandomHostSetting cl n V H dec π c₀ C₀ cπ Cenc)
    (hc : 0 < cπ) (hh : 0 < h) (hi : T.DecodeInjective cl h dec)
    (f : T.CEdge U) :
    (∑ s, weight (law hs hc) s *
        score cl (boost cl H π w) f (T.randomHost cl H dec s)) * scale T π f =
      T.auxWeightSum cl H w f := by
  unfold score TemplateSystem.auxWeightSum
  simp_rw [mul_sum]
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro τ _
  rw [sum_comm, sum_mul]
  exact sum_congr rfl fun φ _ => forced_mean hs hc hh hi φ f

/-- Both the mean error and the total available weight are uniformly bounded. -/
lemma score_estimates (hs : T.RandomHostSetting cl n V H dec π c₀ C₀ cπ Cenc)
    (hc : 0 < cπ) (hl : 0 < c₄) (hh : 0 < h) (hi : T.DecodeInjective cl h dec)
    (hw : T.WeightCondition cl ε c₄ C₄ n H π w) (he : ε ≤ 1)
    (f : T.CEdge U) (hf : T.Possible cl f) (haux : T.aux f.2 = true → f ∈ H) :
    |(∑ s, weight (law hs hc) s *
        score cl (boost cl H π w) f (T.randomHost cl H dec s)) - 1| ≤ ε / min 1 cπ ∧
    (∑ τ, ∑ φ : T.Placement cl τ, if f ∈ T.pEdges cl φ then boost cl H π w τ φ else 0) ≤
      2 * multiplier T cπ := by
  have hb : min 1 cπ ≤ scale T π f ∧ scale T π f ≤ 1 ∧
      |T.auxWeightSum cl H w f - scale T π f| ≤ ε := by
    unfold scale
    cases ha : T.aux f.2 with
    | true => simpa using And.intro (min_le_left 1 cπ) (hw.2.1 _ (haux ha))
    | false =>
      obtain ⟨h₁, h₂⟩ := pi_bounds hs hc f hf ha
      exact ⟨(min_le_right _ _).trans h₁,h₂,hw.2.2 f hf ha⟩
  constructor
  · rw [le_div_iff₀ (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left hb.1 (abs_nonneg _))
    have hpos := (show 0 < min 1 cπ by positivity).trans_le hb.1
    rw [← abs_of_pos hpos, ← abs_mul, sub_mul, one_mul, score_mean hs hc hh hi]
    exact hb.2.2
  · have hm : 0 ≤ multiplier T cπ := zero_le_one.trans (one_le_multiplier T _)
    have hsum : T.auxWeightSum cl H w f ≤ 2 := by
      linarith [(abs_le.mp hb.2.2).2, hb.2.1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum hm)
    unfold TemplateSystem.auxWeightSum
    simp_rw [sum_mul]
    refine sum_le_sum fun τ _ => sum_le_sum fun φ _ => ?_
    by_cases hmem : f ∈ T.pEdges cl φ
    · by_cases ha : T.AuxAllowed cl H φ
      · rw [ite_eq_left hmem, ite_eq_left ⟨ha,hmem⟩]
        exact (boost_bounds hs hc hw hl φ ha).2
      · simp [boost,ha]
    · simp [hmem]

end
end TCF.Design.Completion
