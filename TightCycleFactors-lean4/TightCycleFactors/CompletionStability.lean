/-
Section 9 of Fan and Lu. Stability of the weighted count at a fixed edge.
The same estimate handles both a single resampled coordinate and a perturbation
of the host affecting a bounded number of edges on each line.
-/
module

public import TightCycleFactors.CompletionCount
public import TightCycleFactors.CompletionBoost
public import TightCycleFactors.BoundedDifferences

@[expose] public section

open Finset MeasureTheory
open scoped Classical
namespace TCF.Design.Completion
open FinProb
noncomputable section
variable {k : ℕ} {T : TemplateSystem k} {U : Type} [Fintype U] [DecidableEq U]
  {cl : U → T.Cls} {y : (τ : T.Tmpl) → T.Placement cl τ → ℝ}

/-- Total weight through a fixed edge and some other edge in `R`. -/
def influence (cl : U → T.Cls) (y : (τ : T.Tmpl) → T.Placement cl τ → ℝ)
    (f : T.CEdge U) (R : Finset (T.CEdge U)) :=
  ∑ τ, ∑ φ : T.Placement cl τ,
    if f ∈ T.pEdges cl φ ∧ ∃ g ∈ T.pEdges cl φ, g ≠ f ∧ g ∈ R then y τ φ else 0

lemma score_change (hy : ∀ τ φ, 0 ≤ y τ φ) (f : T.CEdge U)
    {G G' R : Finset (T.CEdge U)} (h : ∀ g, g ∉ R → (g ∈ G ↔ g ∈ G')) :
    |score cl y f G - score cl y f G'| ≤ influence cl y f R := by
  unfold score influence
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun τ _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun φ _ => ?_)
  by_cases hf : f ∈ T.pEdges cl φ
  case neg => simp [hf]
  by_cases hex : ∃ g ∈ T.pEdges cl φ, g ≠ f ∧ g ∈ R
  · rw [ite_eq_left (And.intro hf hex)]
    split_ifs <;> simp [abs_of_nonneg (hy τ φ), hy τ φ]
  · have he : T.Allowed cl (insert f G) φ ↔ T.Allowed cl (insert f G') φ := by
      have hm : ∀ g ∈ T.pEdges cl φ, g ∈ insert f G ↔ g ∈ insert f G' := by
        intro g hg
        by_cases hgf : g = f
        · simp [hgf]
        · have hn : g ∉ R := fun hh => hex ⟨g, hg, hgf, hh⟩
          simp only [mem_insert, h g hn]
      exact ⟨fun hs g hg => (hm g hg).mp (hs hg), fun hs g hg => (hm g hg).mpr (hs hg)⟩
    simp [he, hex]

lemma random_change (hy : ∀ τ φ, 0 ≤ y τ φ) (f : T.CEdge U) (H : Finset (T.CEdge U))
    (dec : T.CEdge U → Finset U) (e : Finset U) (s z : Finset U → Option (T.CEdge U))
    (h : ∀ j, j ≠ e → s j = z j) :
    |score cl y f (T.randomHost cl H dec s) - score cl y f (T.randomHost cl H dec z)| ≤
      influence cl y f (T.encodings cl dec e) := by
  apply score_change hy
  intro g hg
  simp only [TemplateSystem.randomHost, mem_union, mem_filter' _, mem_univ, true_and]
  by_cases hp : T.Possible cl g ∧ T.aux g.2 = false
  · have hn : dec g ≠ e :=
      fun he => hg ((mem_filter' _).mpr ⟨mem_univ _, hp.1, hp.2, he⟩)
    rw [h _ hn]
  · simp only [← and_assoc, hp, false_and]

lemma influence_nonneg (hy : ∀ τ φ, 0 ≤ y τ φ) (f : T.CEdge U) (R : Finset (T.CEdge U)) :
    0 ≤ influence cl y f R := by
  exact sum_nonneg (fun τ _ => sum_nonneg (fun φ _ => by split; exact hy τ φ; exact le_rfl))

/-- A placement contributes to at most `edgeBound T` different coordinates. -/
lemma influence_sum (hy : ∀ τ φ, 0 ≤ y τ φ) (f : T.CEdge U) (dec : T.CEdge U → Finset U) :
    ∑ e, influence cl y f (T.encodings cl dec e) ≤
      (edgeBound T : ℝ) *
        (∑ τ, ∑ φ : T.Placement cl τ, if f ∈ T.pEdges cl φ then y τ φ else 0) := by
  unfold influence
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro τ _
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro φ _
  by_cases hf : f ∈ T.pEdges cl φ
  case neg => simp [hf]
  rw [ite_eq_left hf, ← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hy τ φ)
  apply Nat.cast_le.mpr
  apply le_trans _ (show ((T.pEdges cl φ).image dec).card ≤ edgeBound T from
    card_image_le.trans (edges_le φ))
  apply card_le_card
  intro e he
  obtain ⟨-, -, g, hg, -, hge⟩ := (mem_filter' _).mp he
  exact mem_image.mpr ⟨g, hg, ((mem_filter' _).mp hge).2.2.2⟩


/-- The conditional score has exponential tails under independent selections,
and changes by at most `K ε` under any admissible line perturbation. -/
lemma stability (T : TemplateSystem k) (C₀ C' M : ℝ) (Cenc : ℕ) (hM : 0 < M) :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ (n : ℕ), 0 < n →
    ∀ (U : Type) [Fintype U] [DecidableEq U] (cl : U → T.Cls) (V : Finset U)
      (H : Finset (T.CEdge U)) (dec : T.CEdge U → Finset U) (π : T.CEdge U → ℝ) (c₀ cπ : ℝ)
      (hs : T.RandomHostSetting cl n V H dec π c₀ C₀ cπ Cenc) (hcπ : 0 < cπ)
      (y : (τ : T.Tmpl) → T.Placement cl τ → ℝ),
      (∀ τ φ, 0 ≤ y τ φ ∧ y τ φ ≤ C' * (n : ℝ) ^ ((k : ℤ) - Fintype.card (T.Pos τ))) →
    ∀ f : T.CEdge U, (∑ τ, ∑ φ : T.Placement cl τ, if f ∈ T.pEdges cl φ then y τ φ else 0) ≤ M →
    ∀ t : ℝ, 0 < t →
      let G := fun s => T.randomHost cl H dec s
      let Y := fun s => score cl y f (G s)
      FinProb.μ (law hs hcπ) {s | t ≤ |Y s - ∑ z, FinProb.weight (law hs hcπ) z * Y z|} ≤
        ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (2 * (D / n)))) ∧
      ∀ ε : ℝ, 0 ≤ ε → ∀ s H', T.Perturbed cl ε n (G s) H' →
        |score cl y f H' - Y s| ≤ K * ε := by
  obtain ⟨K, hK, hcount⟩ := two_edge_count T C₀ C'
  let D := K * Cenc * ((edgeBound T : ℝ) * M) + 1
  have hD : 0 < D := by unfold D; positivity
  refine ⟨K, D, hK, hD, ?_⟩
  intro n hn U _ _ cl V H dec π c₀ cπ hs hcπ y hy f hsum t ht G Y
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hy' := fun τ φ => (hy τ φ).1
  have hb := hcount n hn U cl (fun κ => (hs.class_size κ).2) y (fun τ φ => (hy τ φ).2)
  let b := fun e => influence cl y f (T.encodings cl dec e)
  have hb' (e) : b e ≤ K * Cenc / n := by
    apply hb _ _ (by positivity) _ f
    intro s κ c
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans (hs.enc_bounded e))
  have hsq : ∑ e, b e ^ 2 ≤ D / n := by
    calc
      _ ≤ ∑ e, (K * Cenc / n) * b e := by
        apply sum_le_sum
        intro e _
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hb' e) (influence_nonneg hy' _ _)
      _ ≤ (K * Cenc / n) * (edgeBound T * M) := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (influence_sum hy' f dec).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnp.le
  constructor
  · exact bounded_differences (law hs hcπ) Y b (random_change hy' f H dec)
      (div_pos hD hnp) hsq ht.le
  · intro ε hε s H' hp
    let R := (H' \ G s) ∪ (G s \ H')
    have he : ∀ g, g ∉ R → (g ∈ H' ↔ g ∈ G s) := by
      intro g hg
      simp only [R, mem_union, mem_sdiff] at hg
      tauto
    apply le_trans (score_change hy' f he)
    apply le_trans (hb R (ε*n) (by positivity) hp.2 f)
    rw [← mul_assoc, mul_div_cancel_right₀ _ hnp.ne']

end
end TCF.Design.Completion
