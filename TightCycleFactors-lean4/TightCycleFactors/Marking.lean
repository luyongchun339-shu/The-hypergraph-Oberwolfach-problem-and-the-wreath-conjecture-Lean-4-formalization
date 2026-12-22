/-
A finite coupling for Lemma 2.4(iii) of Fan and Lu.

Give each cell an independent mark (in, out, or undecided). Conditional on
the marks choose a uniform compatible tuple of sets, falling back to the
full family if compatibility is impossible. Relabelling within each row
shows that the unconditional output is uniform on the product. This avoids
real-valued order statistics and the need to break ties.
-/
module

public import TightCycleFactors.FinProbTools
public import TightCycleFactors.PermCount

@[expose] public section

open Finset MeasureTheory

namespace TCF.Marking
open FinProb
noncomputable section

/-- Transfer failure bounds from weighted trials to a uniform finite output.
The coupling is specified by the nonempty sets of allowed outputs `R w`.
Transitivity of the symmetries guarantees uniformity. -/
theorem transfer {A W Ω : Type} [DecidableEq A] [Fintype W] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → A)
    (U : Finset A) (hU : U.Nonempty)
    (hf : ∀ a ∈ U, MeasurableSet {x | f x = a} ∧
      μ {x | f x = a} = ENNReal.ofReal (U.card : ℝ)⁻¹)
    (w : W → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (R : W → Finset A) (hr : ∀ x, (R x).Nonempty ∧ R x ⊆ U)
    (hsymm : ∀ a ∈ U, ∀ b ∈ U, ∃ e : Equiv.Perm W, ∀ x,
      w (e x) = w x ∧ (R (e x)).card = (R x).card ∧ (b ∈ R (e x) ↔ a ∈ R x))
    (bad : A → Prop) (lost : W → Prop) [DecidablePred lost]
    (imp : ∀ x, ¬ lost x → ∀ a ∈ R x, ¬ bad a) :
    μ {x | bad (f x)} ≤ ENNReal.ofReal (∑ x ∈ univ.filter lost, w x) := by
  classical
  let z (x : W) (a : A) := if a ∈ R x then w x / (R x).card else 0
  have hz (x : W) : ∑ a ∈ U, z x a = w x := by
    have h : (0 : ℝ) < (R x).card := by exact_mod_cast (hr x).1.card_pos
    simp only [z, sum_ite_mem, inter_eq_right.mpr (hr x).2, sum_const, nsmul_eq_mul]
    field_simp
  have hcol (a : A) (ha : a ∈ U) : ∑ x, z x a = (U.card : ℝ)⁻¹ := by
    have h : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
    apply mul_left_cancel₀ h.ne'
    rw [mul_inv_cancel₀ h.ne', ← hw1, ← nsmul_eq_mul, ← sum_const]
    calc
      _ = ∑ b ∈ U, ∑ x, z x b := by
        apply sum_congr rfl
        intro b hb
        obtain ⟨e, he⟩ := hsymm a ha b hb
        rw [← Equiv.sum_comp e (fun x => z x b)]
        exact sum_congr rfl fun x _ => by simp only [z, (he x).1, (he x).2.1, (he x).2.2]
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun x _ => hz x
  let E (a : A) := {x | f x = a}
  have hmass (T : Finset A) (hT : T ⊆ U) :
      μ (⋃ a ∈ T, E a) = ENNReal.ofReal (∑ _a ∈ T, (U.card : ℝ)⁻¹) := by
    rw [measure_biUnion_finset, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    · exact sum_congr rfl fun a ha => (hf a (hT ha)).2
    · intro a _ b _ hab
      exact Set.disjoint_left.2 fun x h₁ h₂ => hab ((show f x = a from h₁).symm.trans h₂)
    · exact fun a ha => (hf a (hT ha)).1
  have hnull : μ (⋃ a ∈ U, E a)ᶜ = 0 := by
    have h : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
    rw [prob_compl_eq_one_sub (U.measurableSet_biUnion (fun a ha => (hf a ha).1)),
      hmass U Subset.rfl, sum_const, nsmul_eq_mul, mul_inv_cancel₀ h.ne',
      ENNReal.ofReal_one, tsub_self]
  have hsub : {x | bad (f x)} ⊆ (⋃ a ∈ U.filter bad, E a) ∪ (⋃ a ∈ U, E a)ᶜ := by
    intro x hx
    by_cases h : f x ∈ U
    · exact Or.inl (Set.mem_biUnion (mem_filter.2 ⟨h, hx⟩) rfl)
    · right
      intro hm
      obtain ⟨a, ha, he⟩ := Set.mem_iUnion₂.1 hm
      exact h ((show f x = a from he).symm ▸ ha)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hnull, add_zero, hmass _ (filter_subset _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [sum_congr rfl (fun a ha => (hcol a (mem_filter.mp ha).1).symm), sum_comm, sum_filter]
  apply sum_le_sum
  intro x _
  by_cases hx : lost x
  · rw [ite_eq_left hx, ← hz x]
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro a _ _
    unfold z
    split
    · exact div_nonneg (hw x) (by positivity)
    · exact le_rfl
  · rw [ite_eq_right hx]
    apply sum_nonpos
    intro a ha
    have h : a ∉ R x := fun hh => imp x hx a hh (mem_filter.mp ha).2
    simp [z, h]

variable {p : ℕ} {β : Type} [DecidableEq β]

def domain (X : Fin p → Finset β) : Finset (Fin p × β) :=
  univ.biUnion fun i => (X i).image (Prod.mk i)

@[simp] lemma mem_domain {X : Fin p → Finset β} (q : Fin p × β) :
    q ∈ domain X ↔ q.2 ∈ X q.1 := by
  rcases q with ⟨i,x⟩
  simp [domain]

abbrev Marks (X : Fin p → Finset β) := (domain X) → Option Bool

def cell (X : Fin p → Finset β) (i : Fin p) (x : X i) : domain X :=
  ⟨(i,x), (mem_domain _).2 x.property⟩

def choices (X : Fin p → Finset β) (d : Fin p → ℕ) : Finset (Fin p → Finset β) :=
  Fintype.piFinset fun i => powersetCard (d i) (X i)

def fits {X : Fin p → Finset β} (ω : Marks X) (A : Fin p → Finset β) : Prop :=
  ∀ q : domain X, (ω q = some true → q.val.2 ∈ A q.val.1) ∧
    (ω q = some false → q.val.2 ∉ A q.val.1)

open Classical in
def compatible {X : Fin p → Finset β} (d : Fin p → ℕ) (ω : Marks X) :=
  (choices X d).filter (fits ω)

def allowed {X : Fin p → Finset β} (d : Fin p → ℕ) (ω : Marks X) :=
  if (compatible d ω).Nonempty then compatible d ω else choices X d

/-- Within-row permutations preserve the marking probabilities and transport
the allowed sets bijectively. -/
lemma symmetry (X : Fin p → Finset β) (d : Fin p → ℕ)
    (q : PDist (Option Bool)) (A : Fin p → Finset β) (hA : A ∈ choices X d)
    (B : Fin p → Finset β) (hB : B ∈ choices X d) :
    ∃ e : Equiv.Perm (Marks X), ∀ ω,
      weight (fun _ => q) (e ω) = weight (fun _ => q) ω ∧
      (allowed d (e ω)).card = (allowed d ω).card ∧
      (B ∈ allowed d (e ω) ↔ A ∈ allowed d ω) := by
  classical
  have ha i := mem_powersetCard.mp (Fintype.mem_piFinset.mp hA i)
  have hb i := mem_powersetCard.mp (Fintype.mem_piFinset.mp hB i)
  choose ρ hρ hfix using fun i => PermCount.exists_perm_image_eq _ (A i) (B i) rfl
    ((ha i).2.trans (hb i).2.symm)
  have hx (i : Fin p) (x : β) : x ∈ X i ↔ ρ i x ∈ X i := by
    have fixed (y : β) (hy : y ∉ X i) : ρ i y = y :=
      hfix i y (fun h => hy (union_subset (ha i).1 (hb i).1 h))
    constructor
    · intro h
      by_contra hn
      apply hn
      rw [(ρ i).injective (fixed _ hn)]
      exact h
    · intro h
      by_contra hn
      exact hn ((fixed x hn) ▸ h)
  let σ : Equiv.Perm (domain X) :=
    (Equiv.prodCongrRight ρ).subtypeEquiv (by
      rintro ⟨i,x⟩
      simp only [mem_domain, Equiv.prodCongrRight_apply]
      exact hx i x)
  let e := σ.arrowCongr (Equiv.refl (Option Bool))
  let t : Equiv.Perm (Fin p → Finset β) := Equiv.piCongrRight fun i => (ρ i).finsetCongr
  have ht (C : Fin p → Finset β) (i : Fin p) : t C i = (C i).image (ρ i) := by
    change (C i).map (ρ i).toEmbedding = _
    rw [map_eq_image]
    rfl
  have htA : t A = B := funext fun i => (ht A i).trans (hρ i)
  have hC (C : Fin p → Finset β) : C ∈ choices X d ↔ t C ∈ choices X d := by
    simp only [choices, Fintype.mem_piFinset, mem_powersetCard, ht,
      card_image_of_injective _ (ρ _).injective]
    apply forall_congr'
    intro i
    rw [image_subset_iff]
    simp only [← hx, Finset.subset_iff]
  refine ⟨e, fun ω => ⟨Equiv.prod_comp σ.symm (fun i => q.p (ω i)), ?_⟩⟩
  have hf (C : Fin p → Finset β) : fits ω C ↔ fits (e ω) (t C) := by
    unfold fits
    conv_rhs => rw [← σ.forall_congr_right]
    apply forall_congr'
    intro u
    have he : e ω (σ u) = ω u := congrArg ω (σ.symm_apply_apply u)
    rw [he]
    change _ ↔ (_ → ρ u.val.1 u.val.2 ∈ t C u.val.1) ∧
      (_ → ρ u.val.1 u.val.2 ∉ t C u.val.1)
    simp only [ht, mem_image, Equiv.apply_eq_iff_eq, exists_eq_right]
  have hc (C : Fin p → Finset β) : C ∈ compatible d ω ↔ t C ∈ compatible d (e ω) := by
    simp only [compatible, mem_filter, hC C, hf C]
  have hn : (compatible d ω).Nonempty ↔ (compatible d (e ω)).Nonempty := by
    rw [← card_pos, ← card_pos, card_equiv t hc]
  have hd (C : Fin p → Finset β) : C ∈ allowed d ω ↔ t C ∈ allowed d (e ω) := by
    unfold allowed
    simp only [hn]
    split
    · exact hc C
    · exact hC C
  exact ⟨(card_equiv t hd).symm, htA ▸ (hd A).symm⟩

/-- Forced inclusions and exclusions. -/
def row {X : Fin p → Finset β} (ω : Marks X) (i : Fin p) (b : Bool) :=
  (univ.filter fun x : X i => ω (cell X i x) = some b).image Subtype.val

lemma row_mem {X : Fin p → Finset β} (ω : Marks X) (i : Fin p) (b : Bool) (x : β) :
    x ∈ row ω i b ↔ ∃ h : x ∈ X i, ω (cell X i ⟨x,h⟩) = some b := by
  simp [row, Subtype.exists]

lemma extend {X : Fin p → Finset β} (ω : Marks X) (d : Fin p → ℕ)
    (h : ∀ i, (row ω i true).card ≤ d i ∧ d i + (row ω i false).card ≤ (X i).card) :
    (compatible d ω).Nonempty := by
  have hall (i : Fin p) : ∃ A, row ω i true ⊆ A ∧ A ⊆ X i \ row ω i false ∧ A.card = d i := by
    apply exists_subsuperset_card_eq _ (h i).1
    · have hsub : row ω i false ⊆ X i := fun x hx => ((row_mem _ _ _ _).1 hx).choose
      rw [card_sdiff_of_subset hsub]
      exact Nat.le_sub_of_add_le (h i).2
    · intro x hx
      obtain ⟨hx, he⟩ := (row_mem _ _ _ _).1 hx
      refine mem_sdiff.mpr ⟨hx, fun hm => ?_⟩
      obtain ⟨_, he'⟩ := (row_mem _ _ _ _).1 hm
      rw [he] at he'
      contradiction
  choose A hA using hall
  refine ⟨A, (mem_filter' _).2 ⟨Fintype.mem_piFinset.mpr (fun i =>
    mem_powersetCard.mpr ⟨(hA i).2.1.trans sdiff_subset, (hA i).2.2⟩), ?_⟩⟩
  intro q
  have hx := (mem_domain q.val).mp q.property
  constructor
  · exact fun he => (hA _).1 ((row_mem _ _ _ _).2 ⟨hx, he⟩)
  · exact fun he hm => (mem_sdiff.mp ((hA _).2.1 hm)).2 ((row_mem _ _ _ _).2 ⟨hx, he⟩)

/-- Comparison with the sampling law in the exact statement of Lemma 2.4(iii).
Only the probabilities of *valid* tuples are assumed. -/
theorem compare (X : Fin p → Finset β) (d : Fin p → ℕ) (hd : ∀ i, d i ≤ (X i).card)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Fin p → Ω → Finset β)
    (hS : ∀ A : Fin p → Finset β, MeasurableSet {ω | ∀ i, S i ω = A i} ∧
      ((∀ i, A i ∈ powersetCard (d i) (X i)) → μ {ω | ∀ i, S i ω = A i} =
        ENNReal.ofReal (∏ i, (((X i).card.choose (d i) : ℕ) : ℝ)⁻¹)))
    (q : PDist (Option Bool)) (bad : (Fin p → Finset β) → Prop) (lost : Marks X → Prop)
    (imp : ∀ ω, ¬ lost ω → (compatible d ω).Nonempty ∧
      ∀ A, fits ω A → ¬ bad A) :
    μ {ω | bad (fun i => S i ω)} ≤
      FinProb.μ (fun _ : domain X => q) {ω | lost ω} := by
  classical
  have hn : (choices X d).Nonempty :=
    Fintype.piFinset_nonempty.mpr fun i => powersetCard_nonempty.mpr (hd i)
  let Q := fun _ : domain X => q
  rw [μ_apply]
  refine transfer μ (fun ω i => S i ω) (choices X d) hn ?_ (weight Q)
    (weight_nonneg Q) (sum_weight Q) (allowed d) ?_ (symmetry X d q) bad
    (fun x => x ∈ {ω | lost ω}) ?_
  · intro A hA
    simp only [funext_iff, choices, Fintype.card_piFinset, card_powersetCard,
      Nat.cast_prod, ← prod_inv_distrib]
    exact ⟨(hS A).1, (hS A).2 (Fintype.mem_piFinset.mp hA)⟩
  · intro ω
    unfold allowed
    split
    · exact ⟨by assumption, filter_subset _ _⟩
    · exact ⟨hn, Subset.rfl⟩
  · intro ω hω A hA
    rw [allowed, ite_eq_left (imp ω hω).1] at hA
    exact (imp ω hω).2 A ((mem_filter' _).mp hA).2

end
end TCF.Marking
