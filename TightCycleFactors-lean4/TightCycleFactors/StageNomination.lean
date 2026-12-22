/-
Fan and Lu, Section 5, Stage 7. Concentration of the number of nominations
at every slot, including the loss from restricting to the residual host.
-/
module

public import TightCycleFactors.Concentration
public import TightCycleFactors.FinProbTools
public import TightCycleFactors.CompletionUnion
public import TightCycleFactors.Section4Random

@[expose] public section

open Finset MeasureTheory Function

namespace TCF.Section5
open FinProb

/-- The members of `H'` that nominate slot `i`. The outcome at an edge can
encode arbitrary additional information, including assignment to the packing. -/
def nominators {I E A : Type} [DecidableEq E] [DecidableEq I]
    (F : I → Finset E) (vote : E → A → Option I) (s : E → A) (H' : Finset E) (i : I) :=
  (F i ∩ H').filter fun e => vote e (s e) = some i

/-- Since at most one slot is nominated, the subsequent adjustments use
disjoint sets of edges. -/
lemma nominators_disjoint {I E A : Type} [DecidableEq E] [DecidableEq I]
    (F : I → Finset E) (vote : E → A → Option I) (s : E → A) (H' : Finset E) :
    Pairwise (Disjoint on nominators F vote s H') := by
  intro i j hij
  exact disjoint_left.mpr fun _ hi hj =>
    hij (Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))

/-- Concentrate the number of nominations before deleting any edges.
The expected count at a slot is exactly twice its target. -/
private lemma full_nomination_counts (P : ℕ) (C : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < (n : ℝ) →
    ∀ (I E A : Type) [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
      [Fintype A] [DecidableEq A] (q : E → PDist A) (F : I → Finset E)
      (vote : E → A → Option I) (m : I → ℕ),
      Fintype.card I ≤ n ^ P →
      (∀ i, 0 < ((F i).card : ℝ) ∧ Real.log n ^ 2 ≤ ((F i).card : ℝ)) →
      (∀ i, ∀ e ∈ F i,
        ∑ a ∈ univ.filter (fun a => vote e a = some i), (q e).p a =
          2 * (m i : ℝ) / (F i).card) →
      μ q {s | ¬ ∀ i, |(((F i).filter fun e => vote e (s e) = some i).card : ℝ)
        - 2 * m i| ≤ ((F i).card : ℝ) ^ (7/8:ℝ)} ≤ ENNReal.ofReal ((n:ℝ)^(-C)) := by
  obtain ⟨n₀,h₀⟩ := coord_events_concentration lemma_2_4_i (C + P)
  refine ⟨n₀, ?_⟩
  intro n hn hnp I E A _ _ _ _ _ _ q F vote m hI hF hq
  let B (i : I) := {s : E → A | ((F i).card : ℝ) ^ (7/8:ℝ) <
    |(((F i).filter fun e => vote e (s e) = some i).card : ℝ) - 2 * m i|}
  apply le_trans (measure_mono (t := ⋃ i ∈ univ, B i) ?_)
  · apply le_trans (Section4.measure_biUnion_le_mul (μ q) univ B ((n:ℝ)^(-(C+P))) ?_)
    · apply ENNReal.ofReal_le_ofReal
      rw [card_univ]
      have hc := Nat.cast_le (α := ℝ) |>.mpr hI
      rw [Nat.cast_pow] at hc
      apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity))
      rw [← Real.rpow_natCast, ← Real.rpow_add hnp,
        show (P:ℝ) + -(C+P) = -C by ring]
    · intro i _
      let v (j : Fin (F i).card) := ((F i).equivFin.symm j).val
      have hv : Function.Injective v := Subtype.val_injective.comp (F i).equivFin.symm.injective
      let Q (j : Fin (F i).card) (a : A) := vote (v j) a = some i
      have he : (∑ j, ∑ a ∈ univ.filter (Q j), (q (v j)).p a) = 2 * (m i : ℝ) := by
        rw [sum_congr rfl (fun j _ => hq i (v j) ((F i).equivFin.symm j).property),
          sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (hF i).1.ne']
      have hi := h₀ n hn E A q (F i).card (hF i).2 v hv Q
      rw [he] at hi
      apply le_trans (measure_mono ?_) hi
      intro s hs
      rw [Set.mem_ofPred_eq]
      have hcard : (univ.filter fun j => Q j (s (v j))).card =
          ((F i).filter fun e => vote e (s e) = some i).card := by
        refine card_bij' (fun j _ => v j)
          (fun e he => (F i).equivFin ⟨e,(mem_filter.mp he).1⟩) ?_ ?_ ?_ ?_
        · intro j hj
          exact mem_filter.mpr ⟨((F i).equivFin.symm j).property,(mem_filter.mp hj).2⟩
        · intro e he
          simpa [v,Q] using (mem_filter.mp he).2
        · intro j hj
          exact (F i).equivFin.apply_symm_apply j
        · intro e he
          simp [v]
      rw [hcard]
      exact hs
  · intro s hs
    rw [Set.mem_ofPred_eq] at hs
    obtain ⟨i,hi⟩ := not_forall.mp hs
    exact Set.mem_biUnion (mem_univ i) (show s ∈ B i from lt_of_not_ge hi)


/-- Stage 7, count estimates after restricting to `H'`. For each slot `i`,
`F i` is its set of eligible edges (the slot anchors together with any
eligible letters). The hypotheses bound its size below by a linear function
and require the target `m i` to be a positive fraction of the eligible set.
The conclusion is uniform even if `H'` is chosen after the nominations. -/
theorem nomination_counts (P : ℕ) (c δ : ℝ) (hc : 0 < c)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (I E A : Type) [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
      [Fintype A] [DecidableEq A] (q : E → PDist A) (F : I → Finset E)
      (vote : E → A → Option I) (m : I → ℕ),
      Fintype.card I ≤ n ^ P →
      (∀ i, c * n ≤ ((F i).card : ℝ) ∧ c * (F i).card ≤ (m i : ℝ)) →
      (∀ i, ∀ e ∈ F i,
        ∑ a ∈ univ.filter (fun a => vote e a = some i), (q e).p a =
          2 * (m i : ℝ) / (F i).card) →
      μ q {s | ¬ ∀ H' : Finset E, (∀ i, ((F i \ H').card : ℝ) ≤ ε * (F i).card) →
        ∀ i, Real.log n ^ 2 ≤ ((nominators F vote s H' i).card : ℝ) ∧
          |(m i : ℝ) - (1/2) * (nominators F vote s H' i).card| ≤
            δ/2 * (nominators F vote s H' i).card} ≤ ENNReal.ofReal ((n:ℝ)^(-C)) := by
  let ε := δ * c / 2
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,?_⟩
  intro C
  obtain ⟨n₁,h₁⟩ := full_nomination_counts P C
  obtain ⟨n₂,h₂⟩ := Design.Completion.eventually_sample ε c he hc
  obtain ⟨n₃,h₃⟩ := Design.Completion.eventually_sample 1 (c*c) one_pos (by positivity)
  refine ⟨max n₁ (max n₂ n₃), ?_⟩
  intro n hn I E A _ _ _ _ _ _ q F vote m hI hF hq
  obtain ⟨hnp,hN⟩ := h₂ n (by omega)
  have hF' (i) := hN _ (hF i).1
  apply le_trans (measure_mono ?_)
    (h₁ n (by omega) hnp I E A q F vote m hI
      (fun i => ⟨(mul_pos hc hnp).trans_le (hF i).1, (hF' i).1⟩) hq)
  intro s hs
  rw [Set.mem_ofPred_eq] at hs ⊢
  refine mt (fun h H' hH i => ?_) hs
  let S := nominators F vote s H' i
  let S₀ := (F i).filter fun e => vote e (s e) = some i
  have hsub : S ⊆ S₀ := by
    intro e he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_inter.mp he).1,hv⟩
  have hsub' : S₀ ⊆ S ∪ (F i \ H') := by
    intro e he
    obtain ⟨hf,hv⟩ := mem_filter.mp he
    by_cases hh : e ∈ H'
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hf,hh⟩,hv⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hf,hh⟩)
  have hl : (S₀.card : ℝ) ≤ S.card + ε * (F i).card := by
    apply le_trans _ (add_le_add_right (hH i) _)
    exact_mod_cast (card_le_card hsub').trans (card_union_le _ _)
  have hu : (S.card : ℝ) ≤ S₀.card := Nat.cast_le.mpr (card_le_card hsub)
  have herr : |(S₀.card : ℝ) - 2 * m i| ≤ ε * (F i).card :=
    (h i).trans (by linarith only [(hF' i).2,
      show 0 ≤ ε*c/2*(n:ℝ) by positivity])
  rw [abs_le] at herr
  have hsmall : 2 * ε * (F i).card ≤ c * (F i).card := by
    unfold ε
    linarith only [mul_le_mul_of_nonneg_right (show δ ≤ 1 by linarith)
      (show 0 ≤ c * (F i).card by positivity)]
  have hS : c * (F i).card ≤ (S.card : ℝ) := by linarith only [hl,herr,hsmall,(hF i).2]
  constructor
  · apply ((h₃ n (by omega)).2 S.card _).1
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hF i).1 hc.le).trans hS
  · have hh : 2 * ε * (F i).card ≤ δ * S.card := by
      unfold ε
      linarith only [mul_le_mul_of_nonneg_left hS hd.le]
    change |(m i : ℝ) - (1/2) * S.card| ≤ δ/2 * S.card
    rw [abs_le]
    constructor <;> linarith only [hl,hu,herr,hh]




/-- Realize the independent nominations and the packing outcome. At an edge
`e`, `none` means assigned to the packing, `some none` means retained without
a nomination, and `some (some i)` means retained with nomination `i`.
The only required feasibility inequality is that the total nomination
probability does not exceed the retention probability. -/
theorem nomination_law {I E : Type} [Fintype I] [DecidableEq I] [DecidableEq E]
    (F : I → Finset E) (m : I → ℕ) (p : ℝ) (hp : p ≤ 1)
    (hs : ∀ e, (∑ i, if e ∈ F i then 2 * (m i : ℝ) / (F i).card else 0) ≤ p) :
    ∃ q : E → PDist (Option (Option I)),
      (∀ e, (q e).p none = 1 - p) ∧
      (∀ e, (q e).p (some none) =
        p - ∑ i, if e ∈ F i then 2 * (m i : ℝ) / (F i).card else 0) ∧
      ∀ i, ∀ e ∈ F i, ∑ a ∈ univ.filter (fun a : Option (Option I) => a.join = some i),
        (q e).p a = 2 * (m i : ℝ) / (F i).card := by
  let x (e : E) (i : I) := if e ∈ F i then 2 * (m i : ℝ) / (F i).card else 0
  let y (e : E) (a : Option I) := a.elim (p - ∑ i, x e i) (x e)
  have hy (e : E) : ∑ a, y e a = p := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  have hpos (e : E) (a : Option I) : 0 ≤ y e a := by
    cases a with
    | none => exact sub_nonneg.mpr (hs e)
    | some i =>
      change 0 ≤ x e i
      unfold x
      split <;> positivity
  let q := fun e => PDist.ofSub (y e) (hpos e) ((hy e).le.trans hp)
  refine ⟨q,fun e => ?_,fun e => rfl,?_⟩
  · rw [show (q e).p none = 1 - ∑ a, y e a by rfl,hy]
  · intro i e he
    have hf : univ.filter (fun a : Option (Option I) => a.join = some i) = {some (some i)} := by
      ext a
      rcases a with _ | (_ | j) <;> simp
    rw [hf,sum_singleton]
    exact ite_eq_left he

end TCF.Section5

