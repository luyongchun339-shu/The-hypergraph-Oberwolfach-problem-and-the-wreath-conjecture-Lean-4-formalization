/-
Fan and Lu, §5, Stage 7. After conditioning on the nominations, round
the boundary selections to the exact slot counts, controlling all lines
at once. The priorities are indexed by physical edges. We need only the
two thresholds bracketing 1/2, so ties inside that interval are harmless.
-/
module
public import TightCycleFactors.Concentration
public import TightCycleFactors.Section4Params
public import TightCycleFactors.Section4Random

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace TCF.Section5.Priority

open scoped Classical
variable {E I L : Type} [DecidableEq E] [Fintype I] [Fintype L]

/-- The edges whose priority does not exceed `t`. -/
noncomputable def below (x : E → ℝ) (S : Finset E) (t : ℝ) :=
  S.filter fun e => x e ≤ t

def Accurate (x : E → ℝ) (S : Finset E) (δ : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    |((below x S t).card : ℝ) - t * S.card| ≤ δ / 2 * S.card

omit [DecidableEq E] in
lemma below_mono (x : E → ℝ) (S : Finset E) {a b : ℝ} (h : a ≤ b) :
    below x S a ⊆ below x S b :=
  fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans h⟩

/-- A deterministic certificate for the priority adjustment. -/
def Adjusted (S : I → Finset E) (m : I → ℕ) (lines : L → Finset E)
    (x : E → ℝ) (δ : ℝ) (n : ℕ) : Prop :=
  ∃ B : I → Finset E,
    (∀ i, B i ⊆ S i ∧ (B i).card = m i) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, below x (S i) (1/2 - δ) ⊆ B i ∧ B i ⊆ below x (S i) (1/2 + δ)) ∧
    ∀ l, (((lines l).filter fun e => ∃ i, e ∈ S i ∧
       ¬ (e ∈ B i ↔ x e ≤ 1/2)).card : ℝ) ≤ 3 * δ * n

omit [Fintype L] in
/-- Passing from two bracketing thresholds to exact cardinalities. -/
theorem adjust {n : ℕ} {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (S : I → Finset E) (m : I → ℕ) (lines : L → Finset E)
    (hdis : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hm : ∀ i, |(m i : ℝ) - (1/2) * (S i).card| ≤ δ/2 * (S i).card)
    (hl : ∀ l, (lines l).card ≤ n)
    (x : E → ℝ) (ha : ∀ i, Accurate x (S i) δ)
    (hb : ∀ l, ((lines l).card : ℝ) ≤ 3 * δ * n ∨ Accurate x (lines l) δ) :
    Adjusted S m lines x δ n := by
  classical
  let a := 1/2 - δ
  let b := 1/2 + δ
  have ha₀ : 0 ≤ a := by unfold a; linarith
  have ha₁ : a ≤ 1 := by unfold a; linarith
  have hb₀ : 0 ≤ b := by unfold b; linarith
  have hb₁ : b ≤ 1 := by unfold b; linarith
  have hab : a ≤ b := by unfold a b; linarith
  have hex (i : I) : ∃ B, below x (S i) a ⊆ B ∧ B ⊆ below x (S i) b ∧ B.card = m i := by
    apply exists_subsuperset_card_eq (below_mono x (S i) hab)
    · apply Nat.cast_le (α := ℝ) |>.mp
      have hh := (abs_le.mp (ha i a ha₀ ha₁)).2
      unfold a at *
      linarith only [hh, (abs_le.mp (hm i)).1]
    · apply Nat.cast_le (α := ℝ) |>.mp
      have hh := (abs_le.mp (ha i b hb₀ hb₁)).1
      unfold b at *
      linarith only [hh, (abs_le.mp (hm i)).2]
  choose B hB using hex
  have sub i : B i ⊆ S i := (hB i).2.1.trans (filter_subset _ _)
  refine ⟨B, fun i => ⟨sub i, (hB i).2.2⟩,
    fun i j h => (hdis i j h).mono (sub i) (sub j), fun i => ⟨(hB i).1,(hB i).2.1⟩, ?_⟩
  intro l
  rcases hb l with h | h
  · exact (Nat.cast_le.mpr (card_filter_le _ _)).trans h
  have hcard : ((below x (lines l) b \ below x (lines l) a).card : ℝ) ≤ 3 * δ * n := by
    rw [card_sdiff_of_subset (below_mono x (lines l) hab),
      Nat.cast_sub (card_le_card (below_mono x (lines l) hab))]
    refine le_trans (b := 3 * δ * (lines l).card) ?_
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hl l)) (by positivity))
    have h₁ := (abs_le.mp (h a ha₀ ha₁)).1
    have h₂ := (abs_le.mp (h b hb₀ hb₁)).2
    unfold a b at *
    linarith only [h₁,h₂]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hcard
  intro e he
  obtain ⟨hl',i,hi,hn⟩ := (FinProb.mem_filter' _).mp he
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hl',?_⟩, ?_⟩
  · by_contra hgt
    have hnB : e ∉ B i := fun h => hgt (mem_filter.mp ((hB i).2.1 h)).2
    exact hn (iff_of_false hnB (fun hx => hgt (hx.trans (by unfold b; linarith))))
  · intro hx
    have he' := (mem_filter.mp hx).2
    exact hn (iff_of_true ((hB i).1 (mem_filter.mpr ⟨hi,he'⟩))
      (he'.trans (by unfold a; linarith)))

/-- Lemma 2.4(ii) restricted to the physical edges of a single line or slot. -/
lemma accurate_whp (C δ : ℝ) (hd : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (E Ω : Type) [DecidableEq E] [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (x : E → Ω → ℝ),
      (∀ i, Measurable (x i)) → iIndepFun x μ →
      (∀ i, ∀ y : ℝ, 0 ≤ y → y ≤ 1 → μ {ω | x i ω ≤ y} = ENNReal.ofReal y) →
    ∀ S : Finset E, Real.log n ^ 2 ≤ (S.card : ℝ) →
      μ {ω | ¬ Accurate (fun e => x e ω) S δ} ≤ ENNReal.ofReal ((n : ℝ) ^ (-C)) := by
  obtain ⟨n₁, h₁⟩ := lemma_2_4_ii C
  obtain ⟨n₀, h₀⟩ := Section4.eventually_params 1 one_pos n₁ ((1 / (δ/4)) ^ 8)
  refine ⟨n₀, ?_⟩
  intro n hn E Ω _ _ μ _ x hx hi hu S hS
  let e := S.equivFin.symm
  let f : Fin S.card → E := fun j => e j
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have h := h₁ n (h₀ n hn).1 _ hS Ω μ (fun i => x (f i)) (fun i => hx _) (hi.precomp hf)
    (fun i => hu _)
  refine le_trans (measure_mono ?_) h
  intro ω hb ha
  apply hb
  intro y hy hy'
  have he := ha y hy hy'
  have hcount : ((univ.filter fun j => x (f j) ω ≤ y).card) =
      (below (fun i => x i ω) S y).card := by
    apply card_bij (fun j _ => f j)
    · intro j hj
      exact mem_filter.mpr ⟨(e j).2, (mem_filter.mp hj).2⟩
    · exact fun _ _ _ _ h => hf h
    · intro u hu'
      obtain ⟨hs', hy''⟩ := mem_filter.mp hu'
      refine ⟨e.symm ⟨u,hs'⟩, ?_, ?_⟩ <;> simp [f,hy'']
  rw [← hcount]
  refine he.trans ?_
  have hr := Section4.rpow_seven_eighths_le (show 0 < δ/4 by positivity) ((h₀ n hn).2.1.trans hS)
  linarith

/-- A single draw of the priorities works simultaneously on all slots and
all decoded lines. The probability bound retains the number of tests, so
it applies to families of any fixed polynomial size by increasing `C`. -/
theorem adjustment_whp (C δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (E I L Ω : Type) [DecidableEq E] [Fintype I] [Fintype L] [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (x : E → Ω → ℝ),
      (∀ i, Measurable (x i)) → iIndepFun x μ →
      (∀ i, ∀ y : ℝ, 0 ≤ y → y ≤ 1 → μ {ω | x i ω ≤ y} = ENNReal.ofReal y) →
      ∀ (S : I → Finset E) (m : I → ℕ) (lines : L → Finset E),
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
      (∀ i, Real.log n ^ 2 ≤ ((S i).card : ℝ)) →
      (∀ i, |(m i : ℝ) - (1/2) * (S i).card| ≤ δ/2 * (S i).card) →
      (∀ l, (lines l).card ≤ n) →
      μ {ω | ¬ Adjusted S m lines (fun e => x e ω) δ n} ≤
        ENNReal.ofReal (((Fintype.card I : ℝ) + Fintype.card L) * (n : ℝ) ^ (-C)) := by
  obtain ⟨n₁, h₁⟩ := accurate_whp C δ hd
  obtain ⟨n₀, h₀⟩ := Section4.eventually_params (3 * δ) (by positivity) n₁ 0
  refine ⟨n₀, ?_⟩
  intro n hn E I L Ω _ _ _ _ μ _ x hx hi hu S m lines hdis hS hm hl
  have ht := h₁ n (h₀ n hn).1 E Ω μ x hx hi hu
  let A := fun i => {ω | ¬ Accurate (fun e => x e ω) (S i) δ}
  let B := fun l => {ω | ¬ (((lines l).card : ℝ) ≤ 3 * δ * n ∨
    Accurate (fun e => x e ω) (lines l) δ)}
  have hA := TCF.Section4.measure_biUnion_le_mul μ univ A _ (fun i _ => ht _ (hS i))
  have hB : μ (⋃ l ∈ univ, B l) ≤ ENNReal.ofReal
      ((univ : Finset L).card * (n : ℝ) ^ (-C)) := by
    apply TCF.Section4.measure_biUnion_le_mul
    intro l _
    by_cases he : ((lines l).card : ℝ) ≤ 3 * δ * n
    · have hempty : B l = ∅ := Set.eq_empty_of_forall_notMem (fun _ h => h (Or.inl he))
      rw [hempty, measure_empty]
      exact bot_le
    · apply le_trans (measure_mono ?_) (ht (lines l) (by linarith [(h₀ n hn).2.2]))
      exact fun _ h h' => h (Or.inr h')
  rw [card_univ] at hA hB
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add hA hB))
  intro ω hω
  by_contra hn
  exact hω (adjust hd hd' S m lines hdis hm hl (fun e => x e ω)
    (fun i => not_not.mp fun hh => hn (Or.inl (Set.mem_biUnion (mem_univ i) hh)))
    (fun l => not_not.mp fun hh => hn (Or.inr (Set.mem_biUnion (mem_univ l) hh))))

end TCF.Section5.Priority
