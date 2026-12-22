/-
Extension in Lemma 2.2, probabilistic step. Concentration is uniform over
all partial placements, and the resulting lower bounds survive simultaneous
perturbations of every line.
-/
module

public import TightCycleFactors.CompletionUnion
public import TightCycleFactors.Concentration
public import TightCycleFactors.Section4Random

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped Classical Topology

namespace TCF.Design.Completion

open FinProb

variable {k h n : ℕ} {T : TemplateSystem k} {U : Type} [Fintype U] [DecidableEq U]
  {cl : U → T.Cls} {H : Finset (T.CEdge U)}
  {V : Finset U} {dec : T.CEdge U → Finset U} {π : T.CEdge U → ℝ}
  {c₀ C₀ cπ c : ℝ} {Cenc : ℕ} {τ : T.Tmpl}
  {Z : Finset (T.Clone τ h)} {ψ : T.Clone τ h → U} {x : T.Clone τ h}

noncomputable local instance : Fintype (T.Requirement τ h) := Fintype.ofFinite _

/-- A product lower bound and the bounded dependence hypothesis for
arbitrary sets of requirements at the candidates. -/
private lemma many_selected (T : TemplateSystem k) (a : ℕ) (ha : 0 < a) (C : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ N : ℕ, Real.log n ^ 2 ≤ (N : ℝ) →
    ∀ (U : Type) [Fintype U] [DecidableEq U] (cl : U → T.Cls) (V : Finset U)
      (H : Finset (T.CEdge U)) (dec : T.CEdge U → Finset U) (π : T.CEdge U → ℝ)
      (c₀ C₀ cπ : ℝ) (Cenc : ℕ) (hs : T.RandomHostSetting cl n V H dec π c₀ C₀ cπ Cenc) (hcπ : 0 < cπ)
      (G : Fin N → Finset (T.CEdge U)),
      (∀ j, (G j).card ≤ a) →
      (∀ j, ∀ f ∈ G j, T.Possible cl f ∧ T.aux f.2 = false) →
      (∀ j, Set.InjOn dec (G j : Set _)) →
      (∀ e, (univ.filter fun j => e ∈ (G j).image dec).card ≤ a) →
      μ (law hs hcπ) {s | ((univ.filter fun j => ∀ f ∈ G j, s (dec f) = some f).card : ℝ)
        < (min cπ 1)^a * N - (N:ℝ)^(7/8:ℝ)} ≤ ENNReal.ofReal ((n:ℝ)^(-C)) := by
  obtain ⟨n₀,h₀⟩ := lemma_2_4_i a ha C
  refine ⟨n₀, ?_⟩
  intro n hn N hN U _ _ cl V H dec π c₀ C₀ cπ Cenc hs hcπ G hG hm hd he
  let D (j) := (G j).image dec
  let A := Option (T.CEdge U)
  let B (j) : Set (D j → A) :=
    {t | ∀ f, ∀ hf : f ∈ G j, t ⟨dec f, mem_image_of_mem dec hf⟩ = some f}
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSingletonClass A := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let q := law hs hcπ
  have hb : ∀ j, MeasurableSet (B j) := fun j => Set.Countable.measurableSet (Set.to_countable _)
  have h := @h₀ n hn N hN (FunΩ (Finset U) A) ⊤ (μ q) _ (Finset U) (fun _ => A)
    (fun _ => ⊤) (fun i s => s i) (fun _ => measurable_from_top) (iIndepFun_coord q)
    D B (fun j => card_image_le.trans (hG j)) hb (fun e => by
      apply le_trans _ (he e)
      exact le_of_eq (congrArg Finset.card (FinProb.filter_congr' _ _ (fun _ _ => Iff.rfl))))
  apply le_trans (measure_mono ?_) h
  intro s hs'
  rw [Set.mem_ofPred_eq]
  have heq : ∀ (d : DecidablePred (fun j => (fun i : D j => s i) ∈ B j)),
      @Finset.filter _ _ d univ = (univ.filter fun j => ∀ f ∈ G j, s (dec f) = some f) :=
    fun _ => FinProb.filter_congr' _ _ (fun _ _ => Iff.rfl)
  rw [heq]
  have hBe (j) : {s' : FunΩ (Finset U) A | (fun i : D j => s' i) ∈ B j} =
      {s' | ∀ f ∈ G j, s' (dec f) = some f} := by
    ext s'
    exact ⟨fun h f hf => h f hf, fun h f hf => h f hf⟩
  simp only [hBe]
  have hsum : (min cπ 1)^a * N ≤
      ∑ j, (μ q {s' | ∀ f ∈ G j, s' (dec f) = some f}).toReal := by
    rw [show (min cπ 1)^a * N = ∑ _j : Fin N, (min cπ 1)^a by simp [mul_comm]]
    apply sum_le_sum
    intro j _
    have hp (f) (hf : f ∈ G j) := hs.π_lower f (hm j f hf).1 (hm j f hf).2
    unfold q
    rw [μ_selected hs hcπ _ (hm j) (hd j),
      ENNReal.toReal_ofReal (prod_nonneg fun f hf => hcπ.le.trans (hp f hf))]
    apply le_trans (pow_le_pow_of_le_one (by positivity) (min_le_right cπ 1) (hG j))
    rw [← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun f hf => (min_le_left _ _).trans (hp f hf))
  exact lt_abs.mpr (Or.inr (by
    change ((univ.filter fun j => ∀ f ∈ G j, s (dec f) = some f).card : ℝ) <
      (min cπ 1)^a * N - (N:ℝ)^(7/8:ℝ) at hs'
    rw [neg_sub, lt_sub_iff_add_lt']
    apply lt_of_le_of_lt _ ((lt_sub_iff_add_lt.mp hs').trans_le hsum)
    apply add_le_add_left
    apply Nat.cast_le.mpr
    exact le_of_eq (congrArg Finset.card (FinProb.filter_congr' _ _ (fun _ _ => Iff.rfl)))))


set_option maxHeartbeats 800000 in
/-- Every possible previous placement supplies linearly many candidates in
the random host, with a polynomially small failure probability of arbitrary
fixed degree. -/
private lemma test_whp (T : TemplateSystem k) (h : ℕ) (hh : 0 < h) (cπ c : ℝ)
    (hcπ : 0 < cπ) (hc : 0 < c) (Cenc : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (U : Type) [Fintype U] [DecidableEq U] (cl : U → T.Cls) (V : Finset U)
      (H : Finset (T.CEdge U)) (dec : T.CEdge U → Finset U) (π : T.CEdge U → ℝ)
      (c₀ C₀ : ℝ) (hs : T.RandomHostSetting cl n V H dec π c₀ C₀ cπ Cenc),
      T.AuxExtension cl h c n H → T.DecodeInjective cl h dec →
      ∀ (τ : T.Tmpl) (Z : Finset (T.Clone τ h)) (ψ : T.Clone τ h → U),
      Valid cl Z ψ → ∀ x, x ∉ Z →
      μ (law hs hcπ) {s | ((choices cl (T.randomHost cl H dec s) (fun _ => True)
        Z ψ x).card : ℝ) < b * n} ≤ ENNReal.ofReal ((n:ℝ)^(-C)) := by
  let a := reqBound T h + reqBound T h * Cenc + 1
  let p := (min cπ 1)^a
  have hp : 0 < p := by unfold p; positivity
  refine ⟨p*c/2, by positivity, ?_⟩
  intro C
  obtain ⟨n₁,h₁⟩ := eventually_sample p c hp hc
  obtain ⟨n₂,h₂⟩ := many_selected T a (Nat.succ_pos _) C
  refine ⟨max n₁ n₂, ?_⟩
  intro n hn U _ _ cl V H dec π c₀ C₀ hs haux hd τ Z ψ hv x hx
  let S := choices cl H (fun col => T.aux col = true) Z ψ x
  have hS : c * n ≤ (S.card : ℝ) := haux τ Z ψ hv.1 hv.2 x hx
  obtain ⟨hnp,hN⟩ := h₁ n (le_of_max_le_left hn)
  obtain ⟨hlog,hmin⟩ := hN S.card hS
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let v (j : Fin S.card) := (e j).val
  have hvS (j) : v j ∈ S := (e j).property
  have hvi : Function.Injective v := Subtype.val_injective.comp e.injective
  let u (j) := Function.update ψ x (v j)
  let R := univ.filter fun r : T.Requirement τ h =>
    T.aux r.colour = false ∧ x ∈ r.clones ∧ r.clones ⊆ insert x Z
  let F (j) (r : T.Requirement τ h) := r.edge (u j)
  let G (j) := R.image (F j)
  have hR : R.card ≤ reqBound T h := (card_le_univ _).trans (req_le τ h)
  have hG (j) : (G j).card ≤ a :=
    card_image_le.trans (hR.trans (by unfold a; omega))
  have hm (j) : ∀ f ∈ G j, T.Possible cl f ∧ T.aux f.2 = false := by
    intro f hf
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hf
    obtain ⟨-,hcol,-,hr'⟩ := (mem_filter' _).mp hr
    exact ⟨possible_of_candidate hh (mul_pos hc hnp) haux hv hx (hvS j) r hr', hcol⟩
  have hdi (j) : Set.InjOn dec (G j : Set _) := by
    intro f hf g hg hfg
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hf
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hg
    obtain ⟨-,hcr,-,hr'⟩ := (mem_filter' _).mp hr
    obtain ⟨-,hct,-,ht'⟩ := (mem_filter' _).mp ht
    obtain ⟨-,hcl,hu,-⟩ := (mem_filter' _).mp (hvS j)
    have hv' := valid_update hv hx hcl hu
    have hs' : r.clones ∪ t.clones ⊆ insert x Z := union_subset hr' ht'
    have heq : r.clones = t.clones := by
      by_contra hne
      exact hd τ (u j) r t hcr hct (hv'.1.mono hs') (fun z hz => hv'.2 z (hs' hz)) hne hfg
    have hec : r.colour = t.colour := by
      have := r.col_eq
      rw [heq,t.col_eq] at this
      exact (Option.some.inj this).symm
    exact Prod.ext (congrArg (Finset.image (u j)) heq) hec
  have hdeg (d) : (univ.filter fun j => d ∈ (G j).image dec).card ≤ a := by
    let B (r : T.Requirement τ h) := univ.filter fun j => dec (F j r) = d
    have hb (r) (hr : r ∈ R) : (B r).card ≤ Cenc := by
      obtain ⟨-,hcr,hrx,hr'⟩ := (mem_filter' _).mp hr
      apply le_trans _ (hs.enc_bounded d)
      apply card_le_card_of_injOn (fun j => F j r)
      · intro j hj
        exact (mem_filter' _).mpr ⟨mem_univ _, (hm j _ (mem_image_of_mem _ hr)).1,
          hcr,(mem_filter.mp hj).2⟩
      · intro i _ j _ he
        exact hvi (edge_inj r hrx hr' ((mem_filter' _).mp (hvS i)).2.2.1 he)
    have hsub : (univ.filter fun j => d ∈ (G j).image dec) ⊆ R.biUnion B := by
      intro j hj
      obtain ⟨f,hf,hfd⟩ := mem_image.mp (mem_filter.mp hj).2
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hf
      exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨mem_univ _,hfd⟩⟩
    apply (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum hb).trans ?_))
    rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hR).trans (by unfold a; omega)
  apply le_trans (measure_mono ?_)
    (h₂ n (le_of_max_le_right hn) S.card hlog U cl V H dec π c₀ C₀ cπ Cenc hs hcπ
      G hG hm hdi hdeg)
  intro s hbad
  rw [Set.mem_ofPred_eq] at hbad ⊢
  apply lt_of_le_of_lt _ (hbad.trans_le hmin)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn v _ hvi.injOn
  intro j hj
  obtain ⟨-,hcl,hu,hreq⟩ := (mem_filter' _).mp (hvS j)
  refine (mem_filter' _).mpr ⟨mem_univ _, hcl, hu, ?_⟩
  intro r _ hrx hr'
  cases hcol : T.aux r.colour
  · have hr : r ∈ R := (mem_filter' _).mpr ⟨mem_univ _,hcol,hrx,hr'⟩
    have hf : F j r ∈ G j := mem_image_of_mem _ hr
    exact mem_union_right _ ((mem_filter' _).mpr
      ⟨mem_univ _, (hm j _ hf).1,hcol,((mem_filter' _).mp hj).2 _ hf⟩)
  · exact mem_union_left _ (hreq r hcol hrx hr')


/-- Uniform extension for every host differing from the sample by at most
`ε n` edges on each line. The lower bound and the perturbation tolerance
are chosen before the target failure probability. -/
theorem extension_whp (T : TemplateSystem k) (h : ℕ) (hh : 0 < h)
    (c₀ C₀ cπ c : ℝ) (Cenc : ℕ) (hcπ : 0 < cπ) (hc : 0 < c) :
    ∃ c' ε : ℝ, 0 < c' ∧ 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (U : Type) [Fintype U] [DecidableEq U] (cl : U → T.Cls) (V : Finset U)
      (H : Finset (T.CEdge U)) (dec : T.CEdge U → Finset U) (π : T.CEdge U → ℝ)
      (hs : T.RandomHostSetting cl n V H dec π c₀ C₀ cπ Cenc),
      T.AuxExtension cl h c n H → T.DecodeInjective cl h dec →
      μ (law hs hcπ) {s | ¬ ∀ G : Finset (T.CEdge U),
        T.Perturbed cl ε n (T.randomHost cl H dec s) G → T.Extension cl h c' n G} ≤
      ENNReal.ofReal δ := by
  obtain ⟨b,hb,hprob⟩ := test_whp T h hh cπ c hcπ hc Cenc
  let ε := (b / 2) / ((reqBound T h : ℝ) + 1)
  have he : 0 < ε := by unfold ε; positivity
  have hle : reqBound T h * ε ≤ b / 2 := by
    have he' : (reqBound T h + (1 : ℝ)) * ε = b / 2 := mul_div_cancel₀ _ (by positivity)
    linarith
  refine ⟨(min (b/2) 1) ^ cloneBound T h, ε, by positivity, he, ?_⟩
  intro δ hδ
  obtain ⟨C,hC⟩ := eventually_tests T h C₀
  obtain ⟨n₁,h₁⟩ := hC δ hδ
  obtain ⟨n₂,h₂⟩ := hprob C
  refine ⟨max n₁ n₂, ?_⟩
  intro n hn U _ _ cl V H dec π hs haux hd
  let G₀ := fun s => T.randomHost cl H dec s
  let E (i : Tests T h U) := {s | Valid cl i.2.1 i.2.2.1 ∧ i.2.2.2 ∉ i.2.1 ∧
    ((choices cl (G₀ s) (fun _ => True) i.2.1 i.2.2.1 i.2.2.2).card : ℝ) < b * n}
  have hbad : μ (law hs hcπ) (⋃ i ∈ univ, E i) ≤ ENNReal.ofReal δ := by
    apply le_trans (Section4.measure_biUnion_le_mul _ univ E ((n:ℝ)^(-C)) ?_)
    · rw [card_univ]
      exact ENNReal.ofReal_le_ofReal (h₁ n (le_of_max_le_left hn) U cl
        (fun κ => (hs.class_size κ).2))
    · rintro ⟨τ,Z,ψ,x⟩ _
      by_cases h : Valid cl Z ψ ∧ x ∉ Z
      · apply le_trans (measure_mono ?_)
          (h₂ n (le_of_max_le_right hn) U cl V H dec π c₀ C₀ hs haux hd τ Z ψ h.1 x h.2)
        exact fun _ he => he.2.2
      · have he' : E ⟨τ,Z,ψ,x⟩ = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr (fun _ he => h ⟨he.1,he.2.1⟩)
        simp [he']
  apply le_trans (measure_mono ?_) hbad
  intro s hs'
  by_contra hgood
  have hstep : Step cl (G₀ s) (fun _ => True) h (b * n) := by
    intro τ Z ψ hv x hx
    exact le_of_not_gt (fun hlt => hgood (Set.mem_biUnion (mem_univ ⟨τ,Z,ψ,x⟩)
      (show s ∈ E ⟨τ,Z,ψ,x⟩ from ⟨hv,hx,hlt⟩)))
  have hH : T.IsHost cl (G₀ s) := by
    intro f hf
    rcases mem_union.mp hf with hf | hf
    · exact (hs.aux_host f hf).1
    · exact ((mem_filter' _).mp hf).2.1
  apply hs'
  intro G hp
  apply extension_of_step (by positivity : 0 < b / 2)
  intro τ Z ψ hv x hx
  apply le_trans _ (step_perturbed hstep hp hH he.le τ Z ψ hv x hx)
  linarith only [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) n)]

end TCF.Design.Completion

