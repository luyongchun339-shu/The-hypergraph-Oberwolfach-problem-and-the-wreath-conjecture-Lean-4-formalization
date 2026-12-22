/- Stage 7. Simultaneous count estimates for tests using distinct physical edges. -/
module

public import TightCycleFactors.StageNomination
public import TightCycleFactors.Section4Params

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace TCF.Section5.Thin
open FinProb

set_option linter.unusedSectionVars false


variable {E B A : Type} [DecidableEq E] [Fintype E] [Fintype A] [DecidableEq A]

def outcome (s : Finset B) (d : B → E) (r : B → A → Prop) (x : E → A) :=
  s.filter fun b => r b (x (d b))

def mean (q : E → PDist A) (s : Finset B) (d : B → E) (r : B → A → Prop) :=
  ∑ b ∈ s, ∑ a ∈ univ.filter (r b), (q (d b)).p a

theorem estimate (C ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (E B A : Type) [DecidableEq E] [Fintype E] [Fintype A]
      [DecidableEq A] (q : E → PDist A) (s : Finset B) (d : B → E)
      (r : B → A → Prop), Set.InjOn d (s : Set B) →
      μ q {x | ¬ |((outcome s d r x).card : ℝ) - mean q s d r| ≤
        ε * max (s.card : ℝ) n} ≤ ENNReal.ofReal ((n : ℝ) ^ (-C)) := by
  obtain ⟨n₁, h₁⟩ := coord_events_concentration lemma_2_4_i C
  obtain ⟨n₀, h₀⟩ := Section4.eventually_params ε hε n₁ ((1/ε)^8)
  refine ⟨n₀, ?_⟩
  intro n hn E B A _ _ _ _ q s d r hd
  obtain ⟨hn',hl,hu⟩ := h₀ n hn
  by_cases hs : Real.log n ^ 2 ≤ (s.card : ℝ)
  · let e := s.equivFin.symm
    let v := fun j => (e j).val
    let Q := fun j => r (v j)
    have he : Function.Injective v := Subtype.val_injective.comp e.injective
    have hi : Function.Injective (d ∘ v) :=
      fun i j h => he (hd (e i).property (e j).property h)
    have htest := h₁ n hn' E A q s.card hs (d ∘ v) hi Q
    have hmean : (∑ j, ∑ a ∈ univ.filter (Q j), (q ((d ∘ v) j)).p a) =
        mean q s d r := by
      unfold mean
      rw [← sum_attach s]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    apply le_trans (measure_mono ?_) htest
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    have hcard : (univ.filter fun j => Q j (x ((d ∘ v) j))).card =
        (outcome s d r x).card := by
      apply card_bij (fun j _ => v j)
      · intro j hj
        exact mem_filter.mpr ⟨(e j).property,(mem_filter.mp hj).2⟩
      · exact fun _ _ _ _ h => he h
      · intro b hb
        obtain ⟨hb,hr⟩ := mem_filter.mp hb
        refine ⟨e.symm ⟨b,hb⟩, ?_, ?_⟩ <;> simp [Q,v,hr]
    rw [hcard,hmean]
    exact lt_of_le_of_lt ((Section4.rpow_seven_eighths_le hε (hl.trans hs)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le)) (lt_of_not_ge hx)
  · have hu' : (s.card : ℝ) ≤ ε * max (s.card : ℝ) n := by
      exact (show (s.card : ℝ) ≤ ε * n by linarith).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le)
    have hm : mean q s d r ≤ (s.card : ℝ) := by
      calc
        _ ≤ ∑ _ ∈ s, (1 : ℝ) := by
          apply sum_le_sum
          intro b _
          rw [← (q (d b)).sum_one]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun a _ _ => (q _).nonneg a)
        _ = _ := by simp
    have hp : 0 ≤ mean q s d r :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => (q _).nonneg _
    have hempty : {x | ¬ |((outcome s d r x).card : ℝ) - mean q s d r| ≤
        ε * max (s.card : ℝ) n} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x
      have h : ((outcome s d r x).card : ℝ) ≤ s.card := Nat.cast_le.mpr (card_filter_le _ _)
      have h0 := Nat.cast_nonneg (α := ℝ) (outcome s d r x).card
      exact fun hb => hb (abs_le.mpr (by constructor <;> linarith))
    rw [hempty,measure_empty]
    exact bot_le

/-- A fixed small failure budget for a polynomial family of tests. -/
theorem simultaneous (P : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (E B A I : Type) [DecidableEq E] [Fintype E] [Fintype A]
      [DecidableEq A] [Fintype I] (q : E → PDist A) (s : I → Finset B) (d : B → E)
      (r : B → A → Prop), Fintype.card I ≤ n^P → (∀ i, Set.InjOn d (s i : Set B)) →
      μ q {x | ¬ ∀ i, |((outcome (s i) d r x).card : ℝ) - mean q (s i) d r| ≤
        ε * max ((s i).card : ℝ) n} ≤ ENNReal.ofReal (1/8) := by
  obtain ⟨n₀,h₀⟩ := estimate ((P : ℝ)+1) ε hε
  refine ⟨max 8 n₀,?_⟩
  intro n hn E B A I _ _ _ _ _ q s d r hI hd
  let Bad := fun i => {x | ¬ |((outcome (s i) d r x).card : ℝ) - mean q (s i) d r| ≤
    ε * max ((s i).card : ℝ) n}
  apply le_trans (measure_mono (t := ⋃ i ∈ univ, Bad i) ?_)
  · apply le_trans (Section4.measure_biUnion_le_mul (μ q) univ Bad
      ((n : ℝ) ^ (-((P : ℝ)+1))) (fun i _ => h₀ n (by omega) E B A q (s i) d r (hd i)))
    rw [card_univ]
    apply ENNReal.ofReal_le_ofReal
    have h8 : (8:ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
    have hn0 : (0:ℝ) < n := by linarith
    have h := Nat.cast_le (α := ℝ) |>.mpr hI
    rw [Nat.cast_pow] at h
    apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
    rw [← Real.rpow_natCast, ← Real.rpow_add hn0,
      show (P:ℝ) + -((P:ℝ)+1) = -1 by ring, Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h8
  · intro x hx
    obtain ⟨i,hi⟩ := not_forall.mp hx
    exact Set.mem_biUnion (mem_univ i) (show x ∈ Bad i from hi)

end TCF.Section5.Thin
