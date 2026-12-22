/-
Section 9. Common neighbourhoods in a random subgraph concentrate simultaneously.
Only the point masses in IsRandomSubgraph are used. Events for different triples
need not be independent.
-/
module

public import TightCycleFactors.PackingDense
public import TightCycleFactors.Section4Assign
public import TightCycleFactors.Section4Random

@[expose] public section
set_option linter.unusedSectionVars false
open Finset MeasureTheory
namespace TCF.Packing
open FinProb
noncomputable section

lemma transfer {Ω Ω' A : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {m : Measure Ω} [IsProbabilityMeasure m] {m' : Measure Ω'} [IsProbabilityMeasure m']
    {X : Ω → A} {Y : Ω' → A} (U : Finset A) (hY : ∀ ω, Y ω ∈ U)
    (h : ∀ a ∈ U, MeasurableSet {ω | X ω = a} ∧ MeasurableSet {ω | Y ω = a} ∧
      m {ω | X ω = a} = m' {ω | Y ω = a})
    (P : A → Prop) :
    m {ω | P (X ω)} ≤ m' {ω | P (Y ω)} := by
  classical
  let U' := U.filter (fun a => ¬P a)
  let E := fun a => {ω | X ω = a}
  let E' := fun a => {ω | Y ω = a}
  have hs : {ω | P (X ω)} ⊆ (⋃ a ∈ U', E a)ᶜ := by
    intro ω hω hm
    obtain ⟨a, ha, he⟩ := Set.mem_iUnion₂.mp hm
    exact (mem_filter.mp ha).2 ((show X ω = a from he) ▸ (show P (X ω) from hω))
  have he : {ω | P (Y ω)} = (⋃ a ∈ U', E' a)ᶜ := by
    ext ω
    simp [U', E']
    constructor
    · rintro h a _ ha rfl
      exact ha h
    · intro h
      by_contra hp
      exact h _ (hY ω) hp rfl
  have hX : ∀ a ∈ U', MeasurableSet (E a) := fun a ha => (h a (mem_filter.mp ha).1).1
  have hY' : ∀ a ∈ U', MeasurableSet (E' a) := fun a ha => (h a (mem_filter.mp ha).1).2.1
  apply (measure_mono hs).trans
  rw [he, prob_compl_eq_one_sub (U'.measurableSet_biUnion hX),
    prob_compl_eq_one_sub (U'.measurableSet_biUnion hY'),
    measure_biUnion_finset _ hX, measure_biUnion_finset _ hY',
    sum_congr rfl (fun a ha => (h a (mem_filter.mp ha).1).2.2 : ∀ a ∈ U', m (E a) = m' (E' a))]
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun ω ha hb => hab ((show Y ω = a from ha).symm.trans hb)
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun ω ha hb => hab ((show X ω = a from ha).symm.trans hb)

variable {k t : ℕ} {V : Type} [Fintype V] [DecidableEq V]

def cn (G A : Finset (Finset V)) : Finset V := univ.filter (EJ.IsCommonNeighbour G A)

lemma cn_lower (hk : 1 ≤ k) {G : Finset (Finset V)} (hG : IsKGraph k G)
    {A : Finset (Finset V)} (hA : ∀ S ∈ A, S.card = k-1) (hAt : A.card ≤ t) :
    Fintype.card V ≤ (cn G A).card + t * (k + maxCodegree k (kCompl k G)) := by
  let D := fun S => univ.filter (fun v : V => insert v S ∉ G)
  have hsub : univ \ cn G A ⊆ A.biUnion D := by
    intro v hv
    have hn : ¬ ∀ S ∈ A, insert v S ∈ G :=
      fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ v, h⟩)
    push Not at hn
    obtain ⟨S, hS, hn⟩ := hn
    exact mem_biUnion.mpr ⟨S, hS, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
  have hcard : ∀ S ∈ A, (D S).card ≤ k + maxCodegree k (kCompl k G) := by
    intro S hS
    have h1 := degree_add_degree_kCompl hk hG (hA S hS)
    have h2 := degree_le_maxCodegree (kCompl k G) (hA S hS)
    have h3 : degree G S ≤ (univ.filter fun v => insert v S ∈ G).card := by
      rw [degree_eq_card_filter_insert hk hG (hA S hS)]
      apply card_le_card
      ·
        intro v hv
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.2⟩
    have h4 : (univ.filter fun v => insert v S ∈ G).card + (D S).card = Fintype.card V :=
      (card_filter_add_card_filter_not (fun v => insert v S ∈ G)).trans card_univ
    omega
  have hb := calc
    (univ \ cn G A).card ≤ (A.biUnion D).card := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _S ∈ A, (k + maxCodegree k (kCompl k G)) := sum_le_sum hcard
    _ ≤ t * (k + maxCodegree k (kCompl k G)) := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hAt
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at hb
  omega

def demands (A : Finset (Finset V)) (v : V) := A.image fun S => insert v S

lemma demands_card {A G : Finset (Finset V)} (hG : IsKGraph k G) {v : V}
    (hA : ∀ S ∈ A, S.card = k-1) (hv : EJ.IsCommonNeighbour G A v) (hk : 1 ≤ k) :
    (demands A v).card = A.card := by
  have hnot : ∀ S ∈ A, v ∉ S := by
    intro S hS h
    have he := hG _ (hv S hS)
    rw [insert_eq_of_mem h, hA S hS] at he
    omega
  unfold demands
  apply card_image_iff.mpr
  intro S hS T hT he
  simpa [hnot S hS, hnot T hT] using congrArg (fun e : Finset V => e.erase v) he

abbrev Trial (V : Type) := FunΩ (Finset V) (Option Unit)

def random (G : Finset (Finset V)) (ω : Trial V) := G.filter (fun e => ω e = some ())

def success (G A : Finset (Finset V)) (v : V) : Set (↥(demands A v) → Option Unit) :=
  {x | EJ.IsCommonNeighbour G A v ∧ ∀ e, x e = some ()}

lemma success_iff (G A : Finset (Finset V)) (v : V) (ω : Trial V) :
    (fun e : ↥(demands A v) => ω e) ∈ success G A v ↔
      EJ.IsCommonNeighbour (random G ω) A v := by
  constructor
  · rintro ⟨h, h'⟩ S hS
    exact mem_filter.mpr ⟨h S hS, h' ⟨_, mem_image_of_mem _ hS⟩⟩
  · intro h
    refine ⟨fun S hS => (mem_filter.mp (h S hS)).1, ?_⟩
    rintro ⟨e, he⟩
    obtain ⟨S, hS, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp (h S hS)).2

lemma success_mass (q : Finset V → PDist (Option Unit))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hq : ∀ e, (q e).p (some ()) = ρ)
    {A G : Finset (Finset V)} (hG : IsKGraph k G)
    (hA : ∀ S ∈ A, S.card = k-1) (hk : 1 ≤ k) (v : V) :
    (μ q {ω : Trial V | (fun e : ↥(demands A v) => ω e) ∈ success G A v}).toReal =
      if EJ.IsCommonNeighbour G A v then ρ ^ A.card else 0 := by
  classical
  by_cases h : EJ.IsCommonNeighbour G A v
  · rw [ite_eq_left h]
    have eq : {ω : Trial V | (fun e : ↥(demands A v) => ω e) ∈ success G A v} =
        {ω | ∀ e, e ∈ demands A v → ω e = some ()} := by
      ext ω
      simp [success, h, Subtype.forall]
    rw [eq, μ_box q (fun e x => e ∈ demands A v → x = some ())]
    have fac (e : Finset V) :
        ∑ x ∈ univ.filter (fun x : Option Unit => e ∈ demands A v → x = some ()), (q e).p x =
          if e ∈ demands A v then ρ else 1 := by
      by_cases he : e ∈ demands A v
      · simp [he, sum_filter, hq]
      · simp [he, (q e).sum_one]
    rw [prod_congr rfl (fun e _ => fac e), prod_ite_mem, univ_inter, prod_const,
      demands_card hG hA h hk, ENNReal.toReal_ofReal (by positivity)]
  · simp [success, h]


lemma demand_frequency {A : Finset (Finset V)} (hA : ∀ S ∈ A, S.card = k-1)
    (hk : 1 ≤ k) (e : Finset V) :
    (univ.filter fun j => e ∈ demands A ((Fintype.equivFin V).symm j)).card ≤ k := by
  let J := univ.filter fun j => e ∈ demands A ((Fintype.equivFin V).symm j)
  by_cases h : J.Nonempty
  · obtain ⟨j, hj⟩ := h
    obtain ⟨S, hS, he⟩ := mem_image.mp (mem_filter.mp hj).2
    have hcard : e.card ≤ k := by
      rw [← he]
      have := card_insert_le ((Fintype.equivFin V).symm j) S
      have := hA S hS
      omega
    apply le_trans _ hcard
    rw [← card_image_of_injective J (Fintype.equivFin V).symm.injective]
    apply card_le_card
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨T, _, rfl⟩ := mem_image.mp (mem_filter.mp hi).2
    exact mem_insert_self _ _
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)).le.trans (Nat.zero_le _)

lemma cn_concentration (hi : Lemma_2_4_i) (hk : 1 ≤ k) (t : ℕ) (C : ℝ) :
    ∃ N₁ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], N₁ ≤ Fintype.card V →
      Real.log (Fintype.card V) ^ 2 ≤ (Fintype.card V : ℝ) →
    ∀ G : Finset (Finset V), IsKGraph k G →
    ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
      (X : Ω → Finset (Finset V)), IsRandomSubgraph m G ρ X →
    ∀ A : Finset (Finset V), (∀ S ∈ A, S.card = k - 1) → A.card ≤ t →
      m {ω | ¬ X ω ⊆ G ∨ (Fintype.card V : ℝ) ^ (7/8 : ℝ) <
        |((cn (X ω) A).card : ℝ) - (cn G A).card * ρ ^ A.card|} ≤
      ENNReal.ofReal ((Fintype.card V : ℝ) ^ (-C)) := by
  classical
  obtain ⟨N₁, h⟩ := hi (max k t) (lt_of_lt_of_le hk (le_max_left _ _)) C
  refine ⟨N₁, ?_⟩
  intro V _ _ hN hlog G hG ρ hρ hρ' Ω _ m _ X hX A hA hAt
  let q : Finset V → PDist (Option Unit) := fun _ =>
    PDist.ofSub (fun _ : Unit => ρ) (fun _ => hρ) (by simpa using hρ')
  have hq : ∀ e, (q e).p (some ()) = ρ := fun _ => rfl
  have hmass : ∀ a ∈ G.powerset, MeasurableSet {ω | X ω = a} ∧
      @MeasurableSet (Trial V) ⊤ {ω | random G ω = a} ∧
      m {ω | X ω = a} = μ q {ω | random G ω = a} := by
    intro a ha
    have hs := mem_powerset.mp ha
    exact ⟨(hX a).1, MeasurableSpace.measurableSet_top,
      ((hX a).2 hs).trans (Section4.prob_assigned_eq q () ρ G a hs (fun e _ => hq e)).symm⟩
  apply (@transfer Ω (Trial V) _ _ ⊤ m _ (μ q) _ X (random G) G.powerset (fun ω => mem_powerset.mpr (filter_subset _ _)) hmass
    (fun H => ¬ H ⊆ G ∨ (Fintype.card V : ℝ) ^ (7/8 : ℝ) <
        |((cn H A).card : ℝ) - (cn G A).card * ρ ^ A.card|)).trans
  let _inst : MeasurableSpace (Option Unit) := ⊤
  let N := Fintype.card V
  let f := (Fintype.equivFin V).symm
  have hm : ∀ j, MeasurableSet (success G A (f j)) := by
    intro j
    by_cases hv : EJ.IsCommonNeighbour G A (f j)
    · have eq : success G A (f j) =
          ⋂ e, (fun x : ↥(demands A (f j)) → Option Unit => x e) ⁻¹' {some ()} := by
        ext x
        simp [success, hv]
      rw [eq]
      exact MeasurableSet.iInter fun e => measurable_pi_apply e MeasurableSpace.measurableSet_top
    · simp [success, hv]
  have key := @h N hN N hlog (Trial V) ⊤ (μ q) _ (Finset V) (fun _ => Option Unit)
    (fun _ => _inst) (fun (i : Finset V) (ω : Trial V) => ω i)
    (fun _ => measurable_from_top) (iIndepFun_coord q)
    (fun j => demands A (f j)) (fun j => success G A (f j))
    (fun _ => card_image_le.trans (hAt.trans (le_max_right _ _))) hm
    (fun e => by
      apply le_trans _ (le_max_left k t)
      have he := demand_frequency hA hk e
      apply le_trans _ he
      exact le_of_eq (congrArg Finset.card (filter_congr' _ _ (fun _ _ => Iff.rfl))))
  refine le_trans (measure_mono ?_) key
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  rcases hω with hn | hω
  · exact False.elim (hn (filter_subset _ _))
  apply lt_of_lt_of_eq hω
  congr 2
  · congr 1
    symm
    apply card_bij (fun j _ => f j)
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (success_iff _ _ _ _).mp ((mem_filter' _).mp hj).2⟩
    · exact fun _ _ _ _ hh => f.injective hh
    · intro v hv
      obtain ⟨j, rfl⟩ := f.surjective v
      exact ⟨j, (mem_filter' _).mpr ⟨mem_univ _,
        (success_iff _ _ _ _).mpr (mem_filter.mp hv).2⟩, rfl⟩
  · symm
    calc
      _ = ∑ j, if EJ.IsCommonNeighbour G A (f j) then ρ ^ A.card else 0 :=
        sum_congr rfl (fun j _ => success_mass q hρ hq hG hA hk (f j))
      _ = ∑ v, if EJ.IsCommonNeighbour G A v then ρ ^ A.card else 0 :=
        Equiv.sum_comp f (fun v => if EJ.IsCommonNeighbour G A v then ρ ^ A.card else 0)
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl


def family (f : Fin t → Idx k V) := univ.image (fun i => (f i).val)

lemma family_mem (f : Fin t → Idx k V) : ∀ S ∈ family f, S.card = k-1 := by
  intro S hS
  obtain ⟨i, _, rfl⟩ := mem_image.mp hS
  exact (mem_powersetCard.mp (f i).property).2

lemma family_cover (A : Finset (Finset V)) (hA : ∀ S ∈ A, S.card = k-1)
    (hA1 : 1 ≤ A.card) (hAt : A.card ≤ t) : ∃ f : Fin t → Idx k V, family f = A := by
  obtain ⟨g, hg⟩ := Section4.exists_tuple A (card_pos.mp hA1) hAt
  refine ⟨fun i => ⟨g i, mem_powersetCard.mpr ⟨subset_univ _, hA _ ((hg _).mpr ⟨i, rfl⟩)⟩⟩, ?_⟩
  ext S
  simp only [family, mem_image, mem_univ, true_and]
  exact (hg S).symm

lemma cn_typical {N a b x : ℝ} (ha : a ≤ N) (hb : N ≤ a + b)
    {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) (hN : 0 ≤ N)
    (hsmall : N ^ (7/8:ℝ) ≤ ε / 2 * ρ ^ t * N) (hρ1 : ρ ≤ 1)
    (hdelta : b ≤ ε / 2 * N) {d : ℕ} (hd : d ≤ t)
    (hx : |x - a * ρ ^ d| ≤ N ^ (7/8:ℝ)) :
    (1-ε) * ρ ^ d * N ≤ x ∧ x ≤ (1+ε) * ρ ^ d * N := by
  have hs : |x - a * ρ ^ d| ≤ ε / 2 * ρ ^ d * N := by
    apply le_trans (hx.trans hsmall)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ hρ1 hd) (by positivity)) hN
  obtain ⟨hlo, hhi⟩ := abs_le.mp hs
  constructor
  · linarith [mul_le_mul_of_nonneg_right (show N ≤ a + ε/2*N by linarith)
      (pow_nonneg hρ d)]
  · linarith [mul_le_mul_of_nonneg_right ha (pow_nonneg hρ d),
      show 0 ≤ ε * ρ ^ d * N by positivity]

/-- Simultaneous typicality for one triple, with failure at most `N⁻¹`. -/
theorem random_typical (hi : Lemma_2_4_i) (hk : 1 ≤ k) (t : ℕ) :
    ∃ N₁ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], N₁ ≤ Fintype.card V →
      Real.log (Fintype.card V) ^ 2 ≤ (Fintype.card V : ℝ) →
    ∀ G : Finset (Finset V), IsKGraph k G →
    ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
    ∀ ε : ℝ, 0 < ε →
      (Fintype.card V : ℝ) ^ (7/8 : ℝ) ≤ ε / 2 * ρ ^ t * Fintype.card V →
      (t:ℝ) * (k + (maxCodegree k (kCompl k G) : ℝ)) ≤ ε / 2 * Fintype.card V →
    ∀ (Ω : Type) [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
      (X : Ω → Finset (Finset V)), IsRandomSubgraph m G ρ X →
      m {ω | ¬ (IsKGraph k (X ω) ∧ EJ.IsTypical k ε t ρ (X ω))} ≤
        ENNReal.ofReal (1 / (Fintype.card V : ℝ)) := by
  classical
  let D := (k-1)*t
  obtain ⟨N₁, hc⟩ := cn_concentration hi hk t ((D+1:ℕ):ℝ)
  refine ⟨max k N₁, ?_⟩
  intro V _ _ hN hlog G hG ρ hρ hρ' ε hε hsmall hdelta Ω _ m _ X hX
  let N := Fintype.card V
  have hkN : k ≤ N := (le_max_left _ _).trans hN
  have hp : (0:ℝ) < N := by exact_mod_cast hk.trans hkN
  let bad := fun f : Fin t → Idx k V => {ω | ¬ X ω ⊆ G ∨ (N : ℝ) ^ (7/8 : ℝ) <
        |((cn (X ω) (family f)).card : ℝ) - (cn G (family f)).card * ρ ^ (family f).card|}
  have hb := Section4.measure_biUnion_le_mul m univ bad ((N:ℝ)^(-((D+1:ℕ):ℝ)))
    (fun f _ => hc V ((le_max_right _ _).trans hN) hlog G hG ρ hρ hρ' Ω m X hX
      (family f) (family_mem f) (card_image_le.trans (by simp)))
  refine le_trans (measure_mono ?_) (hb.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hω
    by_contra h
    have good (f : Fin t → Idx k V) : ω ∉ bad f :=
      fun h' => h (Set.mem_biUnion (mem_univ f) h')
    apply hω
    constructor
    · obtain ⟨S, hS⟩ := exists_finset_card_eq (V := V) (by omega : k-1 ≤ N)
      let f : Fin t → Idx k V := fun _ => ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS⟩⟩
      exact hG.mono (by by_contra hn; exact good f (Or.inl hn))
    · intro A hA hA1 hAt
      obtain ⟨f, rfl⟩ := family_cover A hA hA1 hAt
      have h1 : ((cn G (family f)).card : ℝ) ≤ N := by
        exact_mod_cast card_le_univ _
      have h2 : (N:ℝ) ≤ (cn G (family f)).card +
          (t:ℝ) * (k + (maxCodegree k (kCompl k G) : ℝ)) := by
        exact_mod_cast cn_lower hk hG hA hAt
      exact cn_typical h1 h2 hρ hε hp.le hsmall hρ' hdelta hAt
        (not_lt.mp (fun hh => good f (Or.inr hh)))
  · have hcard : (univ : Finset (Fin t → Idx k V)).card ≤ N^D := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin]
      unfold Idx
      rw [Fintype.card_coe, card_powersetCard, card_univ, show D = (k-1)*t by rfl, pow_mul]
      exact Nat.pow_le_pow_left (Nat.choose_le_pow _ _) t
    rw [Real.rpow_neg hp.le, Real.rpow_natCast, pow_succ]
    apply le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard :
      ((univ : Finset (Fin t → Idx k V)).card : ℝ) ≤ (N:ℝ)^D) (by positivity))
    change _ ≤ 1 / (N:ℝ)
    field_simp
    exact le_rfl
end
end TCF.Packing
