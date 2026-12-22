/-
Fan and Lu, Lemma 2.4(iii). Independent three-valued marks encode the
low, middle and high scores of the paper. Only part (i) is needed.
-/
module

public import TightCycleFactors.Marking
public import TightCycleFactors.Section4Params

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace TCF.Marking
open FinProb

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A test requests the same mark on each cell in its support. -/
def hits {N : ℕ} (D : Fin N → Finset I) (pos : Fin N → Bool)
    (ω : I → Option Bool) : Finset (Fin N) :=
  univ.filter fun j => ∀ i ∈ D j, ω i = some (pos j)

lemma hit_probability (q : PDist (Option Bool)) {r : ℝ}
    (hq : ∀ b, q.p (some b) = r) (hr : 0 < r) (s : Finset I) (b : Bool) :
    (μ (fun _ : I => q) {ω | ∀ i ∈ s, ω i = some b}).toReal = r ^ s.card := by
  classical
  rw [μ_box (fun _ : I => q) (fun i x => i ∈ s → x = some b)]
  have h (i : I) :
      ∑ x ∈ univ.filter (fun x => i ∈ s → x = some b), q.p x = if i ∈ s then r else 1 := by
    by_cases hi : i ∈ s
    · simp [hi, filter_eq', hq]
    · simp [hi, q.sum_one]
  simp only [h, prod_ite_mem, univ_inter, prod_const, ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ s.card)]

/-- Concentration for the number of tests certified by the independent marks. -/
lemma many_hits (h24 : Lemma_2_4_i) (a : ℕ) (ha : 0 < a) (C : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ N : ℕ, Real.log n ^ 2 ≤ (N : ℝ) →
    ∀ (I : Type) [Fintype I] [DecidableEq I] (q : PDist (Option Bool)) (r : ℝ),
      (∀ b, q.p (some b) = r) → 0 < r → r ≤ 1 →
      (N : ℝ) ^ (7/8 : ℝ) ≤ (r ^ a / 2) * N →
    ∀ (D : Fin N → Finset I) (pos : Fin N → Bool), (∀ j, (D j).card ≤ a) →
      (∀ i, (univ.filter fun j => i ∈ D j).card ≤ a) →
      μ (fun _ : I => q) {ω | ((hits D pos ω).card : ℝ) < (r ^ a / 2) * N} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-C)) := by
  classical
  obtain ⟨n₀, h⟩ := h24 a ha C
  refine ⟨n₀, ?_⟩
  intro n hn N hN I _ _ q r hq hr hr1 he D pos hD hdeg
  let _ : MeasurableSpace (Option Bool) := ⊤
  let Q (_ : I) := q
  let B (j : Fin N) : Set (D j → Option Bool) := {f | ∀ i, f i = some (pos j)}
  have hB (j : Fin N) : MeasurableSet (B j) := by
    have hset : B j = ⋂ i : D j, (fun f : D j → Option Bool => f i) ⁻¹' {some (pos j)} := by
      ext f
      simp [B]
    rw [hset]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i MeasurableSpace.measurableSet_top
  refine le_trans (measure_mono ?_) (@h n hn N hN (FunΩ I (Option Bool)) ⊤ (μ Q) _
    I (fun _ => Option Bool) (fun _ => ⊤) (fun i ω => ω i) (fun _ => measurable_from_top)
    (iIndepFun_coord Q) D B hD hB (fun i => le_trans (card_le_card (fun j hj =>
      mem_filter.mpr ⟨mem_univ j, ((mem_filter' _).mp hj).2⟩)) (hdeg i)))
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  have hp (j : Fin N) (x : FunΩ I (Option Bool)) :
      (fun i : D j => x i) ∈ B j ↔ ∀ i ∈ D j, x i = some (pos j) := by
    simp [B]
  have hmean : (N : ℝ) * r ^ a ≤
      ∑ j, (μ Q {x | (fun i : D j => x i) ∈ B j}).toReal := by
    calc
      _ = ∑ _j : Fin N, r ^ a := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        have hs : {x : FunΩ I (Option Bool) | (fun i : D j => x i) ∈ B j} =
            {x | ∀ i ∈ D j, x i = some (pos j)} := Set.ext fun x => hp _ _
        rw [hs, hit_probability q hq hr]
        exact pow_le_pow_of_le_one hr.le hr1 (hD j)
  have ht : (univ.filter fun j => (fun i : D j => ω i) ∈ B j) = hits D pos ω := by
    unfold hits
    exact filter_congr' _ _ (fun j _ => hp j ω)
  have ht' : ∀ (ip : DecidablePred (fun j => (fun i : D j => ω i) ∈ B j)),
      @Finset.filter (Fin N) _ ip univ = hits D pos ω := fun ip =>
    (filter_congr' _ _ (fun _ _ => Iff.rfl)).trans ht
  rw [ht']
  apply lt_of_lt_of_le _ (neg_le_abs _)
  change _ < -(((hits D pos ω).card : ℝ) - ∑ j, (μ Q {x | (fun i : D j => x i) ∈ B j}).toReal)
  linarith only [he, hω, hmean]

/-- Row counts for either of the two marks. -/
lemma few_marks (h24 : Lemma_2_4_i) (C : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (p : ℕ) (β : Type) [DecidableEq β] (X : Fin p → Finset β)
      (i : Fin p), Real.log n ^ 2 ≤ ((X i).card : ℝ) →
    ∀ (q : PDist (Option Bool)) (b : Bool) (r : ℝ), q.p (some b) = r →
      ((X i).card : ℝ) ^ (7/8 : ℝ) ≤ r * (X i).card →
      μ (fun _ : domain X => q) {ω | 2 * r * (X i).card < ((row ω i b).card : ℝ)} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-C)) := by
  obtain ⟨n₀, h⟩ := coord_events_concentration h24 C
  refine ⟨n₀, ?_⟩
  intro n hn p β _ X i hi q b r hq he
  let e := (X i).equivFin.symm
  have hinj : Function.Injective (fun j => cell X i (e j)) :=
    fun _ _ hij => e.injective (Subtype.ext (congrArg (fun x : domain X => x.val.2) hij))
  refine le_trans (measure_mono ?_) (h n hn (domain X) (Option Bool) (fun _ => q)
    _ hi _ hinj (fun _ x => x = some b))
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [row, card_image_of_injective _ Subtype.val_injective] at hω
  have hcount : (univ.filter fun j => ω (cell X i (e j)) = some b).card =
      (univ.filter fun x : X i => ω (cell X i x) = some b).card :=
    card_equiv e (fun j => by simp)
  rw [hcount]
  simp only [filter_eq', mem_univ, ↓reduceIte, sum_singleton, hq, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  apply lt_of_lt_of_le _ (le_abs_self _)
  linarith

/-- Union bound over one family of tests and two row counts per index. -/
lemma union_bound {Ω : Type} {m : MeasurableSpace Ω} (μ : Measure Ω)
    {p n P : ℕ} (hp : p ≤ n ^ P) (hn : 3 ≤ n) (C : ℝ) (E : Set Ω) (F : Fin p × Bool → Set Ω)
    (hE : μ E ≤ ENNReal.ofReal ((n : ℝ) ^ (-(C + P + 1)))) 
    (hF : ∀ i, μ (F i) ≤ ENNReal.ofReal ((n : ℝ) ^ (-(C + P + 1)))) :
    μ (E ∪ ⋃ i, F i) ≤ ENNReal.ofReal ((n : ℝ) ^ (-C)) := by
  let δ := (n : ℝ) ^ (-(C + P + 1))
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hp' : (p : ℝ) ≤ (n : ℝ) ^ P := by exact_mod_cast hp
  have hc : 1 + p * (2 : ℝ) ≤ (n : ℝ) ^ ((P : ℝ) + 1) := by
    rw [Real.rpow_add hnp, Real.rpow_one, Real.rpow_natCast]
    nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ n by linarith) (n := P)]
  have hsum := (measure_iUnion_fintype_le μ F).trans
    (sum_le_sum (fun i _ => hF i))
  refine (measure_union_le _ _).trans ((add_le_add hE hsum).trans ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add hδ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  rw [← one_add_mul]
  refine (mul_le_mul_of_nonneg_right hc hδ).trans ?_
  unfold δ
  rw [← Real.rpow_add hnp]
  exact le_of_eq (by congr 1; ring)

end
end TCF.Marking

namespace TCF
open FinProb Marking

/-- Lemma 2.4(iii) follows from (i) alone. -/
theorem lemma_2_4_iii_of_i (h24 : Lemma_2_4_i) : Lemma_2_4_iii := by
  classical
  intro a ha γ hγ P
  let r := min (γ / 2) (1 / 2)
  have hr : 0 < r := by unfold r; positivity
  have hrγ : 2 * r ≤ γ := by linarith [show r ≤ γ / 2 from min_le_left _ _]
  have hhalf : r ≤ 1 / 2 := min_le_right _ _
  let q := PDist.ofSub (fun _ : Bool => r) (fun _ => hr.le) (by simp; linarith)
  have hq (b : Bool) : q.p (some b) = r := rfl
  let c := r ^ a / 2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  intro C
  obtain ⟨n₁, h₁⟩ := many_hits h24 a ha (C + P + 1)
  obtain ⟨n₂, h₂⟩ := few_marks h24 (C + P + 1)
  obtain ⟨n₀, h₀⟩ := Section4.eventually_params 1 one_pos (max 3 (max n₁ n₂))
    (max ((1/r)^8) ((1/c)^8))
  refine ⟨n₀, ?_⟩
  intro n hn N hN p hp β _ X d hX Ω _ ν _ S hS cells pos hsize hsub hdeg
  obtain ⟨hn', hlog, -⟩ := h₀ n hn
  have hd i : d i ≤ (X i).card := by
    have he := (hX i).2.2
    have hl : (d i : ℝ) ≤ (X i).card := by
      nlinarith [mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) (X i).card)]
    exact_mod_cast hl
  let D (j : Fin N) := (cells j).subtype (· ∈ domain X)
  have hD (j) : (D j).card ≤ a := by
    rw [show D j = _ from rfl, card_subtype]
    exact (card_filter_le _ _).trans (hsize j)
  have hocc (i : domain X) : (univ.filter fun j => i ∈ D j).card ≤ a := by
    refine (card_le_card ?_).trans (hdeg i.val)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ j, mem_subtype.mp (mem_filter.mp hj).2⟩
  let Q := fun _ : domain X => q
  let E := {ω : Marks X | ((hits D pos ω).card : ℝ) < c * N}
  let F := fun ib : Fin p × Bool => {ω : Marks X |
    2 * r * (X ib.1).card < ((row ω ib.1 ib.2).card : ℝ)}
  have hE := h₁ n (by omega) N hN (domain X) q r hq hr (by linarith)
    (Section4.rpow_seven_eighths_le hc ((le_max_right _ _).trans (hlog.trans hN))) D pos hD hocc
  have hF (ib : Fin p × Bool) : μ Q (F ib) ≤ ENNReal.ofReal ((n : ℝ) ^ (-(C + P + 1))) :=
    h₂ n (by omega) p β X ib.1 (hX _).1 q ib.2 r (hq _) (Section4.rpow_seven_eighths_le hr
      ((le_max_left _ _).trans (hlog.trans (hX _).1)))
  let bad (A : Fin p → Finset β) := ((univ.filter fun j : Fin N =>
    (pos j = true ∧ ∀ u ∈ cells j, u.2 ∈ A u.1) ∨
    (pos j = false ∧ ∀ u ∈ cells j, u.2 ∉ A u.1)).card : ℝ) < c * N
  refine le_trans (Marking.compare X d hd ν S hS q bad (fun ω => ω ∈ E ∪ ⋃ i, F i) ?_)
    (union_bound (μ Q) hp (by omega) C E F hE hF)
  intro ω hω
  have hrow (i : Fin p) (b : Bool) :
      ((row ω i b).card : ℝ) ≤ γ * (X i).card := by
    have hb : ω ∉ F (i, b) := fun h => hω (Or.inr (Set.mem_iUnion.mpr ⟨(i,b),h⟩))
    exact le_trans (le_of_not_gt hb) (mul_le_mul_of_nonneg_right hrγ (by positivity))
  constructor
  · apply Marking.extend
    intro i
    constructor
    · exact_mod_cast (hrow i true).trans (hX i).2.1
    · have h : (d i : ℝ) + (row ω i false).card ≤ (X i).card := by
        linarith only [(hX i).2.2, hrow i false]
      exact_mod_cast h
  · intro A hf hb
    apply hω
    left
    refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) hb
    intro j hj
    have hm := (mem_filter.mp hj).2
    have force (u) (hu : u ∈ cells j) :
        (pos j = true → u.2 ∈ A u.1) ∧ (pos j = false → u.2 ∉ A u.1) := by
      let v : domain X := ⟨u, (mem_domain _).mpr (hsub j u hu)⟩
      have h := hf v
      rw [hm v (mem_subtype.mpr hu)] at h
      exact ⟨fun ht => h.1 (congrArg some ht), fun ht => h.2 (congrArg some ht)⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    cases h : pos j with
    | true => exact Or.inl ⟨rfl, fun u hu => (force u hu).1 h⟩
    | false => exact Or.inr ⟨rfl, fun u hu => (force u hu).2 h⟩

end TCF
