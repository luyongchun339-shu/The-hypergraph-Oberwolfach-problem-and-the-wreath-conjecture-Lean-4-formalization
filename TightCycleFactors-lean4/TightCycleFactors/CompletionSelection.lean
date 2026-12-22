/-
Finite product estimates for the random host of Lemma 2.2.
-/
module

public import TightCycleFactors.Completion
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Finset MeasureTheory Filter
open scoped Classical Topology

namespace TCF.Design.Completion

open FinProb

variable {k n : ℕ} {T : TemplateSystem k} {U : Type} [Fintype U] [DecidableEq U]
  {cl : U → T.Cls} {H : Finset (T.CEdge U)}
  {V : Finset U} {dec : T.CEdge U → Finset U} {π : T.CEdge U → ℝ}
  {c₀ C₀ cπ : ℝ} {Cenc : ℕ}

/-- Product formula for sets of possible main edges with distinct decoded coordinates. -/
lemma μ_selected (hs : T.RandomHostSetting cl n V H dec π c₀ C₀ cπ Cenc)
    (hcπ : 0 < cπ) (S : Finset (T.CEdge U))
    (hS : ∀ f ∈ S, T.Possible cl f ∧ T.aux f.2 = false) (hi : Set.InjOn dec (S : Set _)) :
    μ (law hs hcπ) {s | ∀ f ∈ S, s (dec f) = some f} = ENNReal.ofReal (∏ f ∈ S, π f) := by
  let P (e : Finset U) (a : Option (T.CEdge U)) := ∀ f ∈ S, dec f = e → a = some f
  have he : {s : Finset U → Option (T.CEdge U) | ∀ f ∈ S, s (dec f) = some f} =
      {s | ∀ e, P e (s e)} := by
    ext s
    exact ⟨fun h e f hf hed => hed ▸ h f hf, fun h f hf => h _ f hf rfl⟩
  rw [he, μ_box _ P]
  congr 1
  symm
  let F (e : Finset U) := ∑ a ∈ univ.filter (P e), (law hs hcπ e).p a
  have hF (f) (hf : f ∈ S) : π f = F (dec f) := by
    have he' : (univ.filter (P (dec f))) = {some f} := by
      ext a
      rw [mem_filter,mem_singleton]
      refine ⟨fun h => h.2 f hf rfl, ?_⟩
      intro ha
      refine ⟨mem_univ _,?_⟩
      intro g hg hgf
      rw [hi hg hf hgf, ha]
    have hmem : f ∈ T.encodings cl dec (dec f) :=
      (mem_filter' _).mpr ⟨mem_univ _,(hS f hf).1,(hS f hf).2,rfl⟩
    unfold F
    rw [he',sum_singleton]
    change _ = T.selProb cl dec π _ (some f)
    simp [TemplateSystem.selProb,hmem]
  calc
    _ = ∏ f ∈ S, F (dec f) := prod_congr rfl hF
    _ = ∏ e ∈ S.image dec, F e := (prod_image hi).symm
    _ = _ := by
      apply prod_subset (subset_univ _)
      intro e _ he
      have hf : (univ.filter (P e)) = univ := by
        apply filter_true_of_mem
        intro a _ f hf heq
        exact (he (mem_image.mpr ⟨f,hf,heq⟩)).elim
      unfold F
      rw [hf,PDist.sum_one]

omit [DecidableEq U] in
/-- The total number of vertices is linearly bounded by the class sizes. -/
lemma card_vertices (hcl : ∀ κ, ((univ.filter fun u => cl u = κ).card : ℝ) ≤ C₀ * n) :
    (Fintype.card U : ℝ) ≤ (Fintype.card T.Cls * |C₀| + 1) * n := by
  have he := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := cl)
    (fun _ _ => mem_univ _)
  rw [card_univ] at he
  rw [he, Nat.cast_sum]
  apply le_trans (sum_le_sum (fun κ _ => hcl κ))
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left (le_abs_self C₀) (by positivity)).trans
    (le_add_of_nonneg_right zero_le_one)

lemma card_possible (cl : U → T.Cls) :
    (univ.filter fun f : T.CEdge U => T.Possible cl f).card ≤
      Fintype.card U ^ k * Fintype.card T.Col := by
  have hsub : univ.filter (fun f : T.CEdge U => T.Possible cl f) ⊆
      powersetCard k (univ : Finset U) ×ˢ (univ : Finset T.Col) := by
    intro f hf
    obtain ⟨τ,φ,hf⟩ := (mem_filter' _).mp hf |>.2
    obtain ⟨⟨s,c⟩,hm,rfl⟩ := mem_image.mp hf
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,mem_univ _⟩
    change (s.image φ.1).card = k
    rw [card_image_of_injective _ φ.2.1]
    exact T.col_card τ s c (mem_filter.mp hm).2
  apply (card_le_card hsub).trans
  rw [card_product, card_powersetCard, card_univ, card_univ]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

/-- A union bound over the possible edges for exponential failure probabilities. -/
lemma eventually_edge_exp (T : TemplateSystem k) (C₀ t D δ : ℝ) (ht : 0 < t) (hD : 0 < D)
    (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (U : Type) [Fintype U] [DecidableEq U] (cl : U → T.Cls),
      (∀ κ, ((univ.filter fun u => cl u = κ).card : ℝ) ≤ C₀ * n) →
      ((univ.filter fun f : T.CEdge U => T.Possible cl f).card : ℝ) *
        (2 * Real.exp (- (t ^ 2) / (2 * (D / n)))) ≤ δ := by
  let A := (Fintype.card T.Cls : ℝ) * |C₀| + 1
  let b := t ^ 2 / (2 * D)
  have hb : 0 < b := by unfold b; positivity
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k b hb).comp
    tendsto_natCast_atTop_atTop
  have hm := hl.const_mul (A ^ k * Fintype.card T.Col * 2)
  rw [mul_zero] at hm
  apply eventually_atTop.mp
  filter_upwards [hm.eventually (gt_mem_nhds hδ)] with n hn U _ _ cl hcl
  change A ^ k * Fintype.card T.Col * 2 * ((n : ℝ) ^ (k : ℝ) * Real.exp (-b * n)) < δ at hn
  rw [Real.rpow_natCast] at hn
  apply le_trans _ hn.le
  have hc := Nat.cast_le (α := ℝ) |>.mpr (card_possible cl)
  rw [Nat.cast_mul, Nat.cast_pow] at hc
  have hu : (Fintype.card U : ℝ) ≤ A * n := card_vertices hcl
  apply le_trans (mul_le_mul_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu _)
      (by positivity))) (by positivity))
  rw [show -(t ^ 2) / (2 * (D / n)) = -b * n by
    unfold b
    rw [← mul_div_assoc, div_div_eq_mul_div, ← div_mul_eq_mul_div, neg_div]]
  apply le_of_eq
  rw [mul_pow]
  ac_rfl

end TCF.Design.Completion

