/- Fan and Lu, §9. The deterministic design criterion, using only the
quoted labelled-complex theorem of Keevash as a hypothesis. -/
module

public import TightCycleFactors.KRegular
public import TightCycleFactors.KWeights
public import TightCycleFactors.KExt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
open Finset Filter
open scoped Topology

namespace TCF

/-- For fixed positive density and exponent the order bounds in Theorem 9.2
hold simultaneously for all sufficiently large classes. -/
private theorem order_bound (δ ω b : ℝ) (N₀ : ℕ) (hδ : 0 < δ) (hω : 0 < ω)
    (hb : 0 < b) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ, b * (n : ℝ) ≤ N →
      N₀ < N ∧ (N : ℝ) ^ (-δ) < ω := by
  obtain ⟨B,hB⟩ := eventually_atTop.1
    ((tendsto_rpow_neg_atTop hδ).eventually (gt_mem_nhds hω))
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max B (N₀ : ℝ) / b)
  refine ⟨n₀, fun n hn N hN => ?_⟩
  have h : max B (N₀ : ℝ) < (N : ℝ) := by
    have hl := (div_lt_iff₀ hb).mp (hn₀.trans_le (Nat.cast_le.mpr hn))
    rw [mul_comm] at hl
    exact hl.trans_le hN
  exact ⟨Nat.cast_lt.mp (max_lt_iff.mp h).2, hB _ (max_lt_iff.mp h).1.le⟩

/-- **Lemma 9.3**. Pad the templates, apply Theorem 9.2 to the labelled
complex and read back the selected placements. No bound on the sizes of
classes is used to choose the clone count. -/
theorem lemma_9_3 (hK : Keevash_Theorem) : Design.Lemma_9_3 := by
  classical
  intro k hk T
  by_cases hdc : Nonempty T.Cls ∧ Nonempty T.Col
  case neg =>
    refine ⟨1, by decide, fun _ _ _ _ _ _ _ _ => ⟨1, one_pos, 1, ?_⟩⟩
    intro n hn U _ _ cl _ H hH _ _ _
    refine ⟨∅, by simp, ?_⟩
    intro f hf
    obtain ⟨τ, φ, hφ⟩ := hH f hf
    obtain ⟨s,c,hc⟩ := T.active_of_edge cl φ hφ
    obtain ⟨i,_⟩ := card_pos.mp (show 0 < s.card by rw [T.col_card _ _ _ hc]; omega)
    exact (hdc ⟨⟨T.cls τ i⟩,⟨c⟩⟩).elim
  obtain ⟨⟨b⟩,hcol⟩ := hdc
  obtain ⟨q,hq,⟨P⟩⟩ := T.exists_pad b
  obtain ⟨ω₀,N₀,hω₀,hK'⟩ :=
    hK k hk q hq (Fintype.card T.Col) (Fintype.card_pos_iff.mpr hcol)
  let h : ℕ := 2 ^ (50 * q ^ 3)
  refine ⟨h, by unfold h; positivity, ?_⟩
  intro c₀ C₀ c₂ c₄ C₄ hc₀ hc₂ hc₄
  obtain ⟨ω₁,n₁,hω₁,hw⟩ := T.padded_weights P hq c₀ C₀ c₄ C₄ hc₀ hc₄
  obtain ⟨ω₂,hω₂,n₂,he⟩ := T.kExtendable P h c₀ C₀ c₂ hc₀ hc₂
  let ω := min (ω₀ / 2) (min ω₁ ω₂)
  have hω : 0 < ω := by unfold ω; positivity
  have hω0 : ω < ω₀ := (min_le_left _ _).trans_lt (half_lt_self hω₀)
  have hω12 : ω ≤ ω₁ ∧ ω ≤ ω₂ := le_min_iff.mp (min_le_right _ _)
  let δ := (2 : ℝ) ^ (-(1000 * (q : ℝ) ^ 5))
  obtain ⟨n₃,hN⟩ := order_bound δ ω c₀ N₀ (by unfold δ; positivity) hω hc₀
  let ε := ω ^ (h ^ 20)
  have hε : 0 < ε := pow_pos hω _
  refine ⟨ε, hε, max (max n₁ n₂) n₃, ?_⟩
  intro n hn U _ _ cl hb H hH hi hx hy
  obtain ⟨hn12,hn3⟩ := max_le_iff.mp hn
  obtain ⟨hn1,hn2⟩ := max_le_iff.mp hn12
  obtain ⟨hNU,hwN⟩ := hN n hn3 (Fintype.card U)
    ((hb b).1.trans (Nat.cast_le.mpr (card_le_univ _)))
  obtain ⟨hext,y,hbnd,hsum⟩ := hw ω hω hω12.1 n hn1 U cl hb ε H hy
  apply T.recover_host P cl hext H hH
  refine hK' U hNU ω hwN hω0 ε hε le_rfl (T.sg P) (T.cx P cl)
    (T.adapted P cl) T.Active (T.gamma P) (T.gamma_separate P (by omega))
    (T.elementary P cl) _ ?_ (T.intCombination P cl hext H hi)
    (T.regular P cl hext H hH ε ω y hbnd hsum)
    (he n hn2 ω hω hω12.2 U cl hb H hx _ _ _ _ (T.le_vecAt P cl hext H hH))
  intro ψ hnψ
  funext d
  rw [T.liftVec_apply, ite_eq_right hnψ]
  rfl

end TCF
