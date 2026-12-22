/-
Concentration inequalities for Fan and Lu, *Decomposing complete hypergraphs
into tight cycle factors*, Lemma 2.4(i) and (ii).
-/
module

public import TightCycleFactors.Section2Statements
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TCF.Concentration

/-- The exponential tail absorbs both a union bound over `N+1` points and any
fixed power of `n`, even when there is no upper bound on `N` in terms of `n`. -/
lemma eventually_exp_tail (C K : ℝ) (hK : 0 < K) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ N : ℕ, Real.log n ^ 2 ≤ (N : ℝ) →
    2 * ((N : ℝ) + 1) * Real.exp (-((N : ℝ) ^ (7 / 8 : ℝ)) ^ 2 / (K * N)) ≤
      (n : ℝ) ^ (-C) := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => Real.log n ^ (1/4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp ht
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 1),
    hq.eventually (eventually_ge_atTop (K * (5 + |C|)))] with n hn hl hq N hN
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hN1 : 1 ≤ (N : ℝ) := by nlinarith
  have hNp : 0 < (N : ℝ) := by linarith
  have hNq := hq.trans (Real.rpow_le_rpow (by linarith) (by nlinarith : Real.log n ≤ N)
    (by norm_num))
  have hNs : Real.log n ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hN
  have hlog : Real.log (2 * ((N : ℝ) + 1)) ≤ 5 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    apply le_trans (Real.log_le_log (by positivity)
      (show 2 * ((N : ℝ) + 1) ≤ 4 * N by linarith))
    rw [Real.log_mul (by norm_num) hNp.ne']
    have ht' := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
    have hs' := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ) ^ (1 / 2 : ℝ) by positivity)
    rw [Real.log_rpow hNp] at hs'
    linarith
  have hpow : (5 + |C|) * (N : ℝ) ^ (1 / 2 : ℝ) ≤
      ((N : ℝ) ^ (7 / 8 : ℝ)) ^ 2 / (K * N) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = K * (5 + |C|) * ((N : ℝ) ^ (1 / 2 : ℝ) * N) := by ring
      _ ≤ (N : ℝ) ^ (1/4 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * N) := by gcongr
      _ = _ := by
        rw [← mul_assoc, ← Real.rpow_add hNp, ← Real.rpow_add_one hNp.ne',
          ← Real.rpow_mul_natCast hNp.le]
        norm_num
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow hnp, neg_div]
  have hcl : C * Real.log n ≤ |C| * (N : ℝ) ^ (1 / 2 : ℝ) :=
    mul_le_mul (le_abs_self C) hNs (by linarith) (abs_nonneg _)
  linarith

/-! ### Coloring the intersection graph of the supports -/

open Classical in
/-- Assign `a²+1` colors greedily. Within each color, the supports are disjoint. -/
lemma disjoint_colors {I : Type} {N a : ℕ} (D : Fin N → Finset I)
    (hD : ∀ j, (D j).card ≤ a)
    (hdeg : ∀ i, (univ.filter fun j => i ∈ D j).card ≤ a) :
    ∃ c : Fin N → Fin (a * a + 1), ∀ j k, j ≠ k → c j = c k → Disjoint (D j) (D k) := by
  suffices ∀ s : Finset (Fin N), ∃ c : Fin N → Fin (a * a + 1),
      ∀ j ∈ s, ∀ k ∈ s, j ≠ k → c j = c k → Disjoint (D j) (D k) by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨c, hc⟩ := ih
    let U := (D j).biUnion (fun i => univ.filter fun k => i ∈ D k)
    have hU : U.card ≤ a * a :=
      card_biUnion_le.trans <| (sum_le_sum (fun i _ => hdeg i)).trans <| by
        simpa using Nat.mul_le_mul_right a (hD j)
    have hlt : (U.image c).card < (univ : Finset (Fin (a * a + 1))).card := by
      rw [card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans hU)
    obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hdis : ∀ k, b = c k → Disjoint (D j) (D k) := by
      intro k he
      refine disjoint_left.mpr fun i hij hik => hb (mem_image.mpr ⟨k, ?_, he.symm⟩)
      exact mem_biUnion.mpr ⟨i, hij, mem_filter.mpr ⟨mem_univ _, hik⟩⟩
    refine ⟨fun k => if k = j then b else c k, ?_⟩
    intro k hk l hl hkl he
    rcases mem_insert.mp hk with rfl | hk
    · apply hdis
      simpa [Ne.symm hkl] using he
    rcases mem_insert.mp hl with rfl | hl
    · apply Disjoint.symm
      apply hdis
      simpa [hkl] using he.symm
    · apply hc k hk l hl hkl
      simpa [ne_of_mem_of_not_mem hk hj, ne_of_mem_of_not_mem hl hj] using he


/-! ### Subgaussian estimates -/

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma weaken {X : Ω → ℝ} {a b : ℝ≥0} (hx : HasSubgaussianMGF X a μ)
    (hab : a ≤ b) : HasSubgaussianMGF X b μ where
  integrable_exp_mul := hx.integrable_exp_mul
  mgf_le t := by
    apply (hx.mgf_le t).trans
    gcongr

/-- Hoeffding's lemma for a centered event indicator. -/
private lemma indicator {E : Set Ω} (hE : MeasurableSet E) :
    HasSubgaussianMGF (fun ω => E.indicator (1 : Ω → ℝ) ω - μ.real E) 1 μ := by
  have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := -1) (b := 1)
    ((measurable_const (a := (1:ℝ))).indicator hE).aemeasurable
    (ae_of_all _ (fun ω => by by_cases h : ω ∈ E <;> simp [h]))
  change HasSubgaussianMGF
    (fun ω => E.indicator (1 : Ω → ℝ) ω - ∫ x, E.indicator (1 : Ω → ℝ) x ∂μ) _ μ at h
  rw [integral_indicator_one hE] at h
  convert h using 1
  ext
  simp
  norm_num

variable {I : Type} {β : I → Type} [∀ i, MeasurableSpace (β i)] {N : ℕ}

/-- Within one color, an event is independent of the sum of all remaining
centered indicators, by disjointness of the underlying coordinates. -/
private lemma disjoint_sum (D : Fin N → Finset I) (Y : ∀ i, Ω → β i)
    (hY : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ)
    (f : ∀ j, (∀ i : {i // i ∈ D j}, β i) → ℝ) (hf : ∀ j, Measurable (f j))
    (hsg : ∀ j, HasSubgaussianMGF (fun ω => f j (fun i => Y i ω)) 1 μ)
    (s : Finset (Fin N)) (hs : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint (D j) (D k)) :
    HasSubgaussianMGF (fun ω => ∑ j ∈ s, f j (fun i => Y i ω)) s.card μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hdis : Disjoint (D j) (s.biUnion D) := by
      refine disjoint_left.mpr fun i hij hiU => ?_
      obtain ⟨k,hk,hik⟩ := mem_biUnion.mp hiU
      exact disjoint_left.mp (hs j (mem_insert_self _ _) k (mem_insert_of_mem hk)
        (ne_of_mem_of_not_mem hk hj).symm) hij hik
    have hsg' := ih (fun a ha b hb => hs a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    simp_rw [sum_insert hj, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_comm
      (s.card : ℝ≥0) 1]
    apply (hsg j).add_of_indepFun hsg'
    let pr (k : s) (i : D k) : s.biUnion D := ⟨i, mem_biUnion.mpr ⟨k, k.property, i.property⟩⟩
    let g (x : ∀ i : s.biUnion D, β i) := ∑ k ∈ s.attach, f k (fun i => x (pr k i))
    have hg : Measurable g := by
      apply Finset.measurable_sum
      intro k _
      exact (hf k).comp (Measurable.of_eval (f := fun (x : ∀ i : s.biUnion D, β i) i => x (pr k i))
        (fun i => measurable_pi_apply _))
    have hh := (hi.indepFun_finset _ _ hdis hY).comp (hf j) hg
    change IndepFun _ (fun ω => ∑ k ∈ s.attach, f k (fun i => Y i ω)) μ at hh
    convert hh using 1
    · rfl
    funext ω
    exact (sum_attach s (fun k => f k (fun i => Y i ω))).symm

/-- No independence is needed between colors. -/
private lemma combine {J : Type} (s : Finset J) (X : J → Ω → ℝ) {d : ℝ≥0}
    (hx : ∀ j, HasSubgaussianMGF (X j) d μ) :
    HasSubgaussianMGF (fun ω => ∑ j ∈ s, X j ω) ((s.card : ℝ≥0) ^ 2 * d) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp_rw [sum_insert hj, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    convert (hx j).add ih using 1
    rw [NNReal.sqrt_mul, NNReal.sqrt_sq, show NNReal.sqrt d + (s.card : ℝ≥0) * NNReal.sqrt d =
      ((s.card : ℝ≥0) + 1) * NNReal.sqrt d by ring, mul_pow, NNReal.sq_sqrt]


open Classical in
/-- An exponential form of Lemma 2.4(i), valid for all sample sizes. -/
lemma count_subgaussian {a : ℕ} (Y : ∀ i, Ω → β i)
    (hY : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ)
    (D : Fin N → Finset I) (B : ∀ j, Set (∀ i : {i // i ∈ D j}, β i))
    (hD : ∀ j, (D j).card ≤ a) (hB : ∀ j, MeasurableSet (B j))
    (hdeg : ∀ i, (univ.filter fun j => i ∈ D j).card ≤ a) :
    HasSubgaussianMGF (fun ω =>
      ((univ.filter fun j => (fun i : {i // i ∈ D j} => Y i ω) ∈ B j).card : ℝ) -
        ∑ j, (μ {ω' | (fun i : {i // i ∈ D j} => Y i ω') ∈ B j}).toReal)
      (((a * a + 1 : ℕ) : ℝ≥0) ^ 2 * N) μ := by
  obtain ⟨c, hc⟩ := disjoint_colors D hD hdeg
  let E (j : Fin N) := {ω | (fun i : {i // i ∈ D j} => Y i ω) ∈ B j}
  have hE : ∀ j, MeasurableSet (E j) := fun j =>
    (Measurable.of_eval (f := fun ω (i : D j) => Y i ω) (fun i => hY i)) (hB j)
  let f (j : Fin N) (x : ∀ i : D j, β i) := (B j).indicator (fun _ => (1:ℝ)) x - μ.real (E j)
  have hf : ∀ j, Measurable (f j) := fun j =>
    (measurable_const.indicator (hB j)).sub_const _
  have hsg : ∀ j, HasSubgaussianMGF (fun ω => f j (fun i => Y i ω)) 1 μ := by
    intro j
    convert indicator (μ := μ) (hE j) using 1
    funext ω
    simp [f, E, Set.indicator]
  let X (b : Fin (a * a + 1)) (ω : Ω) := ∑ j with c j = b, f j (fun i => Y i ω)
  have hX : ∀ b, HasSubgaussianMGF (X b) N μ := by
    intro b
    apply weaken (disjoint_sum D Y hY hi f hf hsg (univ.filter (fun j => c j = b)) ?_)
    · exact_mod_cast (show (univ.filter (fun j => c j = b)).card ≤ N by
        simpa using card_le_univ (univ.filter (fun j => c j = b)))
    · intro j hj k hk hjk
      exact hc j k hjk ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm)
  have h := combine univ X hX
  rw [card_univ, Fintype.card_fin] at h
  convert h using 1
  funext ω
  dsimp [X]
  rw [sum_fiberwise univ c (fun j => f j (fun i => Y i ω))]
  simp only [f, Set.indicator, sum_sub_distrib, sum_boole, measureReal_def, E]

/-- Convert the two one-sided Chernoff bounds to a bound for absolute error. -/
lemma two_sided {Z : Ω → ℝ} {d : ℝ≥0} (h : HasSubgaussianMGF Z d μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < |Z ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * d)) := by
  have hs : {ω | t < |Z ω|} ⊆ {ω | t ≤ Z ω} ∪ {ω | t ≤ -Z ω} := by
    intro ω hω
    change t < |Z ω| at hω
    rcases lt_abs.mp hω with hh | hh
    · exact Or.inl hh.le
    · exact Or.inr (by dsimp; linarith)
  rw [two_mul]
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add (h.measure_ge_le ht) (h.neg.measure_ge_le ht)))

end TCF.Concentration

namespace TCF

open Concentration

/-- **Lemma 2.4(i)**. Bounded dependence gives concentration of the event count. -/
theorem lemma_2_4_i : Lemma_2_4_i := by
  intro a _ C
  obtain ⟨n₀, h⟩ := eventually_exp_tail C (2 * ((a * a + 1 : ℕ) : ℝ) ^ 2) (by positivity)
  refine ⟨n₀, ?_⟩
  intro n hn N hN Ω _ μ _ I β _ Y hY hi D B hD hB hdeg
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
  apply le_trans (two_sided (count_subgaussian Y hY hi D B hD hB hdeg) (by positivity))
  apply le_trans _ (h n hn N hN)
  rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_natCast, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)


namespace Concentration

/-! ### Uniform empirical counts -/

/-- An independent uniform sample at a single threshold. -/
private lemma threshold {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (x : Fin N → Ω → ℝ)
    (hx : ∀ i, Measurable (x i)) (hi : iIndepFun x μ)
    {y : ℝ} (hy : 0 ≤ y) (hu : ∀ i, μ {ω | x i ω ≤ y} = ENNReal.ofReal y) :
    HasSubgaussianMGF
      (fun ω => ((univ.filter fun i => x i ω ≤ y).card : ℝ) - y * N) N μ := by
  let f (z : ℝ) := (Set.Iic y).indicator (fun _ => (1:ℝ)) z - y
  have hf : Measurable f := (measurable_const.indicator measurableSet_Iic).sub_const _
  have hsg : ∀ i, HasSubgaussianMGF (f ∘ x i) 1 μ := by
    intro i
    have hE : MeasurableSet {ω | x i ω ≤ y} := hx i measurableSet_Iic
    have h := indicator (μ := μ) hE
    rw [measureReal_def, hu i, ENNReal.toReal_ofReal hy] at h
    convert h using 1
    funext ω
    simp [f, Set.indicator]
  have h := HasSubgaussianMGF.sum_of_iIndepFun
    (hi.comp (fun _ => f) (fun _ => hf)) (s := univ) (c := fun _ => 1) (fun i _ => hsg i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  convert h using 1
  funext ω
  simp [Function.comp_apply, f, Set.indicator, sum_sub_distrib, sum_boole, mul_comm]

/-- Extend estimates from the `N+1` grid points to all real thresholds. -/
private lemma interpolate {N : ℕ} (hN : 0 < (N : ℝ)) (f : ℝ → ℝ) (hf : Monotone f)
    {t : ℝ} (ht : 1 ≤ t)
    (hgrid : ∀ i : Fin (N+1), |f (i.val / (N : ℝ)) - (i.val / (N : ℝ)) * N| ≤ t) :
    ∀ y : ℝ, 0 ≤ y → y ≤ 1 → |f y - y * N| ≤ 2 * t := by
  intro y hy hy'
  have hp : 0 ≤ y * N := by positivity
  have hb : y * N ≤ N := mul_le_of_le_one_left hN.le hy'
  let i : Fin (N+1) := ⟨⌊y * N⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hb)⟩
  let j : Fin (N+1) := ⟨⌈y * N⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr hb)⟩
  have h₁ : f (i.val / (N : ℝ)) ≤ f y := hf ((div_le_iff₀ hN).mpr (Nat.floor_le hp))
  have h₂ : f y ≤ f (j.val / (N : ℝ)) := hf ((le_div_iff₀ hN).mpr (Nat.le_ceil _))
  have h₃ : y * N < (i.val : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₄ : (j.val : ℝ) < y * N + 1 := Nat.ceil_lt_add_one hp
  have hi := (abs_le.mp (hgrid i)).1
  have hj := (abs_le.mp (hgrid j)).2
  rw [div_mul_cancel₀ _ hN.ne'] at hi hj
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Concentration

/-- **Lemma 2.4(ii)**. A simultaneous bound at all real thresholds in the unit interval. -/
theorem lemma_2_4_ii : Lemma_2_4_ii := by
  intro C
  obtain ⟨n₀, h⟩ := eventually_exp_tail C 2 (by norm_num)
  refine ⟨n₀, ?_⟩
  intro n hn N hN Ω _ μ _ x hx hi hu
  by_cases hZ : N = 0
  · subst N
    simp
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hZ
  have hNp : 0 < (N : ℝ) := by linarith
  let t := (N : ℝ) ^ (7 / 8 : ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow hN1 (by norm_num)
  let f (ω : Ω) (y : ℝ) := ((univ.filter fun i => x i ω ≤ y).card : ℝ)
  have hf (ω : Ω) : Monotone (f ω) := by
    intro y z hyz
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hiy
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hiy).2.trans hyz⟩
  let y (j : Fin (N+1)) := j.val / (N : ℝ)
  let bad (j : Fin (N+1)) := {ω | t < |f ω (y j) - y j * N|}
  have hb (j : Fin (N+1)) : μ.real (bad j) ≤ 2 * Real.exp (-t ^ 2 / (2 * N)) := by
    have hj : y j ≤ 1 := by
      unfold y
      rw [div_le_iff₀ hNp, one_mul]
      exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hj' : 0 ≤ y j := by unfold y; positivity
    simpa using two_sided (threshold x hx hi hj' (fun i => hu i (y j) hj' hj))
      (show 0 ≤ t by linarith)
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
  apply le_trans (measureReal_mono (μ := μ) (s₂ := ⋃ j, bad j) ?_)
  · apply le_trans (measureReal_iUnion_fintype_le bad)
    apply le_trans (sum_le_sum (fun j _ => hb j))
    apply le_trans _ (h n hn N hN)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, t]
    exact le_of_eq (by ring)
  · intro ω hω
    by_contra hbad
    exact hω (interpolate hNp (f ω) (hf ω) ht (fun i =>
      le_of_not_gt fun hi' => hbad (Set.mem_iUnion.mpr ⟨i, hi'⟩)))

end TCF

