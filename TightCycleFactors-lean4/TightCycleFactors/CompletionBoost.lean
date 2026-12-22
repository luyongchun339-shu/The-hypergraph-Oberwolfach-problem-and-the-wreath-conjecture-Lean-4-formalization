/-
Section 9. Inverse probability weighting of placements. The contribution
from the edge under consideration is kept even if it is selected later.
-/
module
public import TightCycleFactors.Completion
public import Mathlib.Tactic.FieldSimp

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

def edgeBound (T : TemplateSystem k) : ℕ :=
  ∑ τ, Fintype.card (Finset (T.Pos τ) × T.Col)

def mains (cl : U → T.Cls) (φ : T.Placement cl τ) :=
  (T.pEdges cl φ).filter fun g => T.aux g.2 = false

omit [Fintype U] in
lemma edges_le (φ : T.Placement cl τ) : (T.pEdges cl φ).card ≤ edgeBound T :=
  card_image_le.trans ((card_le_univ _).trans
    (single_le_sum (f := fun t => Fintype.card (Finset (T.Pos t) × T.Col))
      (fun _ _ => Nat.zero_le _) (mem_univ τ)))

omit [Fintype U] in
/-- Decode injectivity also holds without cloning. Use the same clone index
for every position. -/
lemma decode_mains (hh : 0 < h) (hi : T.DecodeInjective cl h dec)
    (φ : T.Placement cl τ) : Set.InjOn dec (mains cl φ : Set _) := by
  let i : Fin h := ⟨0,hh⟩
  let j (x : T.Pos τ) := (x,i)
  let ψ (x : T.Clone τ h) := φ.val x.1
  have liftEdge (f : T.CEdge U) (hf : f ∈ mains cl φ) :
      ∃ r : T.Requirement τ h, r.edge ψ = f ∧ T.aux r.colour = false ∧
        ∀ x ∈ r.clones, x.2 = i := by
    obtain ⟨hf, hm⟩ := mem_filter.mp hf
    obtain ⟨⟨s,c⟩, hp, rfl⟩ := mem_image.mp hf
    have hs : ∀ x ∈ s.image j, x.2 = i := by
      intro x hx
      obtain ⟨u, -, rfl⟩ := mem_image.mp hx
      rfl
    refine ⟨⟨s.image j, c, ?_, ?_⟩, ?_, hm, hs⟩
    · exact fun x hx y hy he => Prod.ext he ((hs _ hx).trans (hs _ hy).symm)
    · rw [image_image, show (Prod.fst ∘ j) = id from rfl, image_id]
      exact (mem_filter.mp hp).2
    · simp [TemplateSystem.Requirement.edge, image_image, Function.comp_def, ψ, j]
  intro f hf g hg he
  obtain ⟨r, rfl, hr, hr'⟩ := liftEdge f hf
  obtain ⟨s, rfl, hs, hs'⟩ := liftEdge g hg
  have hu : ∀ x ∈ r.clones ∪ s.clones, x.2 = i := by
    intro x hx
    exact (mem_union.mp hx).elim (hr' x) (hs' x)
  have heq : r.clones = s.clones := by
    by_contra hn
    apply hi τ ψ r s hr hs _ (fun x _ => φ.property.2 x.1) hn he
    intro x hx y hy hxy
    exact Prod.ext (φ.property.1 hxy) ((hu _ hx).trans (hu _ hy).symm)
  have hc : r.colour = s.colour := by
    have h₁ := r.col_eq
    rw [heq, s.col_eq] at h₁
    exact Option.some.inj h₁.symm
  exact Prod.ext (congrArg (fun S : Finset (T.Clone τ h) => S.image ψ) heq) hc

lemma pi_bounds (hs : T.RandomHostSetting cl n V H dec π c₀ C₀ cπ Cenc)
    (hc : 0 < cπ) (f : T.CEdge U) (hf : T.Possible cl f) (hm : T.aux f.2 = false) :
    cπ ≤ π f ∧ π f ≤ 1 := by
  refine ⟨hs.π_lower f hf hm, le_trans ?_ (hs.π_sum (dec f))⟩
  apply single_le_sum _ ((mem_filter' _).mpr ⟨mem_univ _,hf,hm,rfl⟩)
  intro g hg
  obtain ⟨-,hg,hg',-⟩ := (mem_filter' _).mp hg
  exact hc.le.trans (hs.π_lower _ hg hg')

def multiplier (T : TemplateSystem k) (cπ : ℝ) : ℝ :=
  (max 1 cπ⁻¹) ^ edgeBound T

lemma one_le_multiplier (T : TemplateSystem k) (cπ : ℝ) : 1 ≤ multiplier T cπ :=
  one_le_pow₀ (le_max_left _ _)

def boost (cl : U → T.Cls) (H : Finset (T.CEdge U)) (π : T.CEdge U → ℝ)
    (w : (τ : T.Tmpl) → T.Placement cl τ → ℝ) (τ : T.Tmpl) (φ : T.Placement cl τ) :=
  if T.AuxAllowed cl H φ then w τ φ * (∏ g ∈ mains cl φ, π g)⁻¹ else 0

lemma boost_bounds (hs : T.RandomHostSetting cl n V H dec π c₀ C₀ cπ Cenc)
    (hc : 0 < cπ) (hw : T.WeightCondition cl ε c₄ C₄ n H π w) (hl : 0 < c₄)
    (φ : T.Placement cl τ) (ha : T.AuxAllowed cl H φ) :
    c₄ * (n : ℝ) ^ ((k : ℤ) - Fintype.card (T.Pos τ)) ≤ boost cl H π w τ φ ∧
    boost cl H π w τ φ ≤ w τ φ * multiplier T cπ := by
  have hp (g) (hg : g ∈ mains cl φ) := pi_bounds hs hc g
    ⟨τ, φ, (mem_filter.mp hg).1⟩ (mem_filter.mp hg).2
  have h0 : 0 ≤ w τ φ := (by positivity : 0 ≤ c₄ * (n : ℝ) ^
    ((k : ℤ) - Fintype.card (T.Pos τ))).trans (hw.1 τ φ ha).1
  rw [boost, ite_eq_left ha, ← prod_inv_distrib]
  constructor
  · refine (hw.1 τ φ ha).1.trans (le_mul_of_one_le_right h0 (one_le_prod₀ (fun g hg => ?_)))
    exact (one_le_inv₀ (hc.trans_le (hp g hg).1)).mpr (hp g hg).2
  · apply mul_le_mul_of_nonneg_left _ h0
    calc
      _ ≤ ∏ _g ∈ mains cl φ, max 1 cπ⁻¹ := by
        apply prod_le_prod₀
        · exact fun g hg => inv_nonneg.mpr (hc.le.trans (hp g hg).1)
        · exact fun g hg => (inv_anti₀ hc (hp g hg).1).trans (le_max_right _ _)
      _ ≤ _ := by
        rw [prod_const]
        exact pow_le_pow_right₀ (le_max_left _ _) ((card_filter_le _ _).trans (edges_le φ))

lemma boost_size (hs : T.RandomHostSetting cl n V H dec π c₀ C₀ cπ Cenc)
    (hc : 0 < cπ) (hw : T.WeightCondition cl ε c₄ C₄ n H π w) (hl : 0 < c₄)
    (τ : T.Tmpl) (φ : T.Placement cl τ) :
    0 ≤ boost cl H π w τ φ ∧ boost cl H π w τ φ ≤
      (max 0 C₄ * multiplier T cπ) * (n : ℝ) ^ ((k : ℤ) - Fintype.card (T.Pos τ)) := by
  have hm : 0 ≤ multiplier T cπ := zero_le_one.trans (one_le_multiplier T _)
  by_cases ha : T.AuxAllowed cl H φ
  · obtain ⟨h₁, h₂⟩ := boost_bounds hs hc hw hl φ ha
    refine ⟨le_trans (by positivity) h₁, h₂.trans ?_⟩
    rw [mul_right_comm (max 0 C₄)]
    exact mul_le_mul_of_nonneg_right ((hw.1 τ φ ha).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) hm
  · rw [boost, ite_eq_right ha]
    exact ⟨le_rfl, by positivity⟩

/-- Score at `f` with `f` itself regarded as present. -/
def score (cl : U → T.Cls) (y : (τ : T.Tmpl) → T.Placement cl τ → ℝ)
    (f : T.CEdge U) (G : Finset (T.CEdge U)) : ℝ :=
  ∑ τ, ∑ φ : T.Placement cl τ,
    if T.Allowed cl (insert f G) φ ∧ f ∈ T.pEdges cl φ then y τ φ else 0

end
end TCF.Design.Completion
