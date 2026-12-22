/- Stage 7. Reserve extra boundary encodings, then thin only flagged choices. -/
module

public import TightCycleFactors.StageThinLaw

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace TCF.Section5.Thin
open FinProb

set_option linter.unusedSectionVars false


variable {E F : Type} [DecidableEq E] [Fintype E] [DecidableEq F] [Fintype F]
  {enc : E → Finset F} {π : F → ℝ} {d : ℝ}

/-- A slot with target t has expected size (1+d)t before thinning. The unflagged
selections have mean at most (1-d)t. The interval between these two counts
absorbs both sampling errors and deletions. -/
theorem round_one (h : Valid enc π d) (D : F → E) (s : Finset F) (t : ℕ)
    (hs : ∀ f ∈ s, f ∈ enc (D f)) (hp : ∑ f ∈ s, π f = (1+d)*t)
    (x : E → Draw F) (H : Finset E)
    (hl : ((s.filter fun f => D f ∉ H).card : ℝ) ≤ d * t / 2)
    (ha : |((outcome s D chose x).card : ℝ) - mean (law enc π d h) s D chose| ≤ d * t / 2)
    (hb : |((outcome s D keep x).card : ℝ) - mean (law enc π d h) s D keep| ≤ d * t / 2) :
    ∃ b : Finset F, b.card = t ∧ (outcome s D keep x).filter (fun f => D f ∈ H) ⊆ b ∧
      b ⊆ (outcome s D chose x).filter (fun f => D f ∈ H) := by
  let a := outcome s D chose x
  let b := outcome s D keep x
  let r := fun f => D f ∈ H
  have hs' : ∑ f ∈ s, mass enc π (D f) f = (1+d)*t :=
    (sum_congr rfl fun f hf => ite_eq_left (hs f hf)).trans hp
  unfold mean at ha hb
  simp_rw [law_chose, hs'] at ha
  simp_rw [law_keep, ← mul_sum, hs'] at hb
  have hnonneg : 0 ≤ d * (t : ℝ) := mul_nonneg h.pos.le (by positivity)
  have hb' : (b.filter r).card ≤ t := by
    apply le_trans (card_filter_le _ _)
    apply Nat.cast_le (α := ℝ) |>.mp
    unfold b
    nlinarith only [(abs_le.mp hb).2, hnonneg, show 0 ≤ d^2 * (t:ℝ) by positivity]
  have ha' : t ≤ (a.filter r).card := by
    have hsub : a ⊆ a.filter r ∪ s.filter (fun f => D f ∉ H) := by
      intro f hf
      by_cases hh : D f ∈ H
      · exact mem_union_left _ (mem_filter.mpr ⟨hf,hh⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hf).1,hh⟩)
    have hcard : (a.card : ℝ) ≤ (a.filter r).card + ((s.filter fun f => D f ∉ H).card : ℝ) :=
      by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    apply Nat.cast_le (α := ℝ) |>.mp
    unfold a at *
    linarith only [hcard, hl, (abs_le.mp ha).1]
  have hba : b.filter r ⊆ a.filter r := by
    apply filter_subset_filter
    intro f hf
    obtain ⟨hs,hf⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨hs,by unfold chose; rw [show x (D f) = _ from hf]; rfl⟩
  obtain ⟨B,h1,h2,h3⟩ := exists_subsuperset_card_eq hba hb' ha'
  exact ⟨B,h3,h1,h2⟩

private theorem five_events {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (A B C D E S : Set Ω)
    (a : ν A ≤ ENNReal.ofReal (1/8)) (b : ν B ≤ ENNReal.ofReal (1/8))
    (c : ν C ≤ ENNReal.ofReal (1/8)) (d : ν D ≤ ENNReal.ofReal (1/8))
    (e : ν E ≤ ENNReal.ofReal (1/8)) (s : ν S = 0) :
    ∃ x, x ∉ A ∧ x ∉ B ∧ x ∉ C ∧ x ∉ D ∧ x ∉ E ∧ x ∉ S := by
  have hu : ν (A ∪ B ∪ C ∪ D ∪ E ∪ S) ≤
      ν A + ν B + ν C + ν D + ν E + ν S := by
    iterate 4
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    exact measure_union_le _ _
  have h := hu.trans (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add a b) c) d) e) s.le)
  have hl : ν (A ∪ B ∪ C ∪ D ∪ E ∪ S) < 1 := by
    refine h.trans_lt ?_
    rw [add_zero]
    repeat rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  obtain ⟨x,hx⟩ := exists_notMem_of_measure_lt_one ν _ hl
  exact ⟨x, by simpa [and_assoc] using hx⟩

/-- The two further events may depend on the entire draw. In the application
they are successful packing and robustness of the random host. -/
theorem simultaneous_round (P : ℕ) (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (E F I L : Type) [Fintype E] [DecidableEq E] [Fintype F]
      [DecidableEq F] [Fintype I] [Fintype L] (enc : E → Finset F) (π : F → ℝ)
      (h : Valid enc π d) (D : F → E) (s : I → Finset F) (t : I → ℕ)
      (lines : L → Finset E) (H : Finset E),
      Fintype.card I ≤ n^P → Fintype.card L ≤ n^P →
      (∀ i, Set.InjOn D (s i : Set F)) → (∀ i, ∀ f ∈ s i, f ∈ enc (D f)) →
      (∀ i, ∑ f ∈ s i, π f = (1+d)*t i) →
      (∀ i, c * max ((s i).card : ℝ) n ≤ t i) →
      (∀ i, (((s i).filter fun f => D f ∉ H).card : ℝ) ≤ d * t i / 2) →
      (∀ l, (lines l).card ≤ n) →
    ∀ A B : (E → Draw F) → Prop,
      μ (law enc π d h) {x | ¬ A x} ≤ ENNReal.ofReal (1/8) →
      μ (law enc π d h) {x | ¬ B x} ≤ ENNReal.ofReal (1/8) →
      ∃ x, A x ∧ B x ∧ (∀ e f b, x e = some (f,b) → f ∈ enc e) ∧
        (∀ i, ∃ b : Finset F, b.card = t i ∧
          (outcome (s i) D keep x).filter (fun f => D f ∈ H) ⊆ b ∧
          b ⊆ (outcome (s i) D chose x).filter (fun f => D f ∈ H)) ∧
        ∀ l, (((lines l).filter fun e => marked (x e)).card : ℝ) ≤ 3*d*n := by
  obtain ⟨n₁,h₁⟩ := simultaneous P (d*c/2) (by positivity)
  obtain ⟨n₂,h₂⟩ := simultaneous P d hd
  refine ⟨max n₁ n₂,?_⟩
  intro n hn E F I L _ _ _ _ _ _ enc π h D s t lines H hi hl hinj hm hp ht hH hL A B ha hb
  let q := law enc π d h
  have hu := h₁ n (by omega) E F _ I q s D chose hi hinj
  have hv := h₁ n (by omega) E F _ I q s D keep hi hinj
  have hw := h₂ n (by omega) E E _ L q lines id (fun _ => marked) hl
    (fun _ => Function.injective_id.injOn)
  obtain ⟨x,ha',hb',hu',hv',hw',hxs⟩ := @five_events _ ⊤ (μ q) _ _ _ _ _ _ _
    ha hb hu hv hw (μ_support q)
  simp only [Set.mem_ofPred_eq, not_not] at ha' hb' hu' hv' hw' hxs
  refine ⟨x,ha',hb',?_,?_,?_⟩
  · intro e f b hx
    exact law_support enc π d h e f b (hx ▸ hxs e)
  · intro i
    have hle : d*c/2 * max ((s i).card : ℝ) n ≤ d*t i/2 := by
      linarith only [mul_le_mul_of_nonneg_left (ht i) hd.le]
    exact round_one h D (s i) (t i) (hm i) (hp i) x H (hH i)
      ((hu' i).trans hle) ((hv' i).trans hle)
  · intro l
    have hln := Nat.cast_le (α := ℝ) |>.mpr (hL l)
    have hle : mean q (lines l) id (fun _ => marked) ≤ 2*d*n := by
      apply le_trans (sum_le_sum (s := lines l) (fun e _ => law_mark enc π d h e))
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hln (by positivity)
    have ht' := (abs_le.mp (hw' l)).2
    rw [max_eq_right hln] at ht'
    change ((outcome (lines l) id (fun _ => marked) x).card : ℝ) ≤ _
    linarith only [ht',hle]

end TCF.Section5.Thin
