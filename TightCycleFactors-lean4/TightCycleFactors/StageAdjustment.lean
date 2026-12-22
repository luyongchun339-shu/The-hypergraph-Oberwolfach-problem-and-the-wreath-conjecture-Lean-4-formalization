/-
Stage 7 of Fan and Lu. The same assignment supplies the packing graph
and the nominations. Quantifiers record the order of the two random
choices, with probabilities for priorities conditional on nominations.
-/
module
public import TightCycleFactors.StageNomination
public import TightCycleFactors.StagePriority
public import TightCycleFactors.Section4Assign

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace TCF.Section5
open FinProb Priority

/-- The distribution at each physical edge, together with exact rounding of
the surviving nominations at line cost at most `3δn`. Here `F i` consists of the
physical edges admitting an encoding at slot `i`. Uniformity in `H'` allows
any host satisfying the deletion bounds. -/
theorem slot_adjustment (P : ℕ) (c δ : ℝ) (hc : 0 < c) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
      (F : I → Finset (Finset V)) (m : I → ℕ) (p : ℝ),
      p ≤ 1 → (∀ e, (∑ i, if e ∈ F i then 2 * (m i : ℝ) / (F i).card else 0) ≤ p) →
      Fintype.card I ≤ n ^ P →
      (∀ i, c * n ≤ ((F i).card : ℝ) ∧ c * (F i).card ≤ (m i : ℝ)) →
    ∃ q : Finset V → PDist (Option (Option I)),
      (∀ G : Finset (Finset V), @IsRandomSubgraph _ ⊤ (μ q) _ G (1-p)
        (fun s => G.filter fun e => s e = none)) ∧
      μ q {s | ¬ ∀ H' : Finset (Finset V), (∀ i, ((F i \ H').card : ℝ) ≤ ε * (F i).card) →
        ∀ (L Ω : Type) [Fintype L] [MeasurableSpace Ω]
          (ν : Measure Ω) [IsProbabilityMeasure ν] (x : Finset V → Ω → ℝ),
          (∀ i, Measurable (x i)) → iIndepFun x ν →
          (∀ i, ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ν {ω | x i ω ≤ y} = ENNReal.ofReal y) →
          ∀ lines : L → Finset (Finset V), (∀ l, (lines l).card ≤ n) →
          ν {ω | ¬ Adjusted (nominators F (fun _ a => a.join) s H') m lines
            (fun e => x e ω) δ n} ≤
            ENNReal.ofReal (((Fintype.card I : ℝ) + Fintype.card L) * (n : ℝ) ^ (-C))} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-C)) := by
  obtain ⟨ε,he,hnom⟩ := nomination_counts P c δ hc hd hd'
  refine ⟨ε, he, ?_⟩
  intro C
  obtain ⟨n₁,h₁⟩ := hnom C
  obtain ⟨n₂,h₂⟩ := adjustment_whp C δ hd hd'
  refine ⟨max n₁ n₂, ?_⟩
  intro n hn V I _ _ _ _ F m p hp hs hI hF
  obtain ⟨q,hq,-,hv⟩ := nomination_law F m p hp hs
  let vote := fun (_ : Finset V) (a : Option (Option I)) => a.join
  refine ⟨q, ?_, ?_⟩
  · intro G A
    exact ⟨MeasurableSpace.measurableSet_top, fun hAG =>
      Section4.prob_value_eq q none _ G A hAG (fun e _ => hq e)⟩
  · apply le_trans (measure_mono ?_) (h₁ n (by omega) I (Finset V) _ q F vote m hI hF hv)
    intro s hbad hgood
    apply hbad
    intro G hG L Ω _ _ ν _ x hx hi hu lines hl
    exact h₂ n (by omega) (Finset V) I L Ω ν x hx hi hu (nominators F vote s G)
      m lines (fun _ _ h => nominators_disjoint F vote s G h)
      (fun i => (hgood G hG i).1) (fun i => (hgood G hG i).2) hl

end TCF.Section5
