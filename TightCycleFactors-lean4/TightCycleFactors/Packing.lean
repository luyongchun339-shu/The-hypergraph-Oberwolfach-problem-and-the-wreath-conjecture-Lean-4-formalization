/-
Fan and Lu, Section 9. Packing (Lemma 2.1) from the Ehard–Joos theorem
and the concentration estimate of Lemma 2.4(i).
-/
module

public import TightCycleFactors.PackingRandom
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
open Finset MeasureTheory Filter
namespace TCF.Packing

lemma eventually_log_sq {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Real.log n ^ 2 ≤ C * (n:ℝ)^η := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 hη).bound hC
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  simpa [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (Real.log n)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) η)] using hn

lemma eventually_density {c₀ cρ η : ℝ} (h₀ : 0 < c₀) (hcρ : 0 < cρ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ N ρ : ℝ, c₀*n ≤ N → cρ / Real.log n ^ 2 ≤ ρ → N^(-η) ≤ ρ := by
  filter_upwards [eventually_log_sq (show 0 < cρ * c₀^η by positivity) hη,
    eventually_ge_atTop 2] with n hn hn' N ρ hN hρ
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn'
  have hlog := Real.log_pos hp
  have hNp : 0 < N := (show 0 < c₀ * n by positivity).trans_le hN
  apply le_trans _ hρ
  rw [Real.rpow_neg hNp.le, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  apply le_trans hn
  rw [mul_assoc, ← Real.mul_rpow h₀.le (Nat.cast_nonneg n)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hN hη.le) hcρ.le

lemma density_small {N ρ η δ : ℝ} {t : ℕ} (hN : 1 ≤ N) (hδ : 0 < δ)
    (hlarge : 1/δ ≤ N^(1/16:ℝ)) (hρ : N^(-η) ≤ ρ) (ht : η*t ≤ 1/16) :
    N^(7/8:ℝ) ≤ δ * ρ^t * N := by
  have hNp : 0 < N := by linarith
  have hρp : 0 ≤ ρ := (Real.rpow_nonneg hNp.le _).trans hρ
  calc
    _ ≤ (δ * N^(1/16:ℝ)) * N^(7/8:ℝ) := by
        apply le_mul_of_one_le_left (by positivity)
        rwa [mul_comm δ, ← div_le_iff₀ hδ]
    _ = δ * (N ^ (-(1/16:ℝ)) * N) := by
        rw [mul_assoc, ← Real.rpow_add hNp, ← Real.rpow_add_one hNp.ne']
        norm_num
    _ ≤ δ * ((N^(-η))^t * N) := by
        rw [← Real.rpow_mul_natCast hNp.le]
        have h := Real.rpow_le_rpow_of_exponent_le hN
          (show -(1/16:ℝ) ≤ -η * t by linarith)
        gcongr
    _ ≤ _ := by rw [mul_assoc δ (ρ^t)]; gcongr

lemma eventually_parameters {k t : ℕ} (ht : 0 < t) (M : ℕ) {c₀ cρ ξ ε : ℝ}
    (h₀ : 0 < c₀) (hcρ : 0 < cρ) (hξ : 0 < ξ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) (ρ Δ : ℝ),
      c₀*n ≤ N → cρ / Real.log n ^ 2 ≤ ρ → Δ ≤ δ*n →
      M ≤ N ∧ (k : ℝ) ≤ Real.log N ∧ Real.log N ^ 2 ≤ (N:ℝ) ∧
      (k : ℝ)^2 ≤ ξ * N ∧ (N:ℝ)^(-ε) ≤ ρ ∧
      (N:ℝ)^(7/8:ℝ) ≤ ξ * ρ * N ∧
      (N:ℝ)^(7/8:ℝ) ≤ ε / 2 * ρ ^ t * N ∧
      (t:ℝ) * (k + Δ) ≤ ε / 2 * N := by
  let η : ℝ := min ε (1/16/t)
  have hη : 0 < η := by unfold η; positivity
  have hηt : η*t ≤ 1/16 := (le_div_iff₀ (by positivity : (0:ℝ) < t)).mp (min_le_right _ _)
  have hη1 : η*↑(1:ℕ) ≤ 1/16 :=
    le_trans (by gcongr; exact ht) hηt
  have hηε : η ≤ ε := min_le_left _ _
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^(1/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := eventually_atTop.mp (show ∀ᶠ N : ℕ in atTop,
      M ≤ N ∧ (1:ℝ) ≤ N ∧ (k : ℝ) ≤ Real.log N ∧ Real.log N ^ 2 ≤ (N:ℝ) ∧
      (k : ℝ)^2 ≤ ξ * N ∧ (t:ℝ)*k ≤ ε/4 * N ∧
      1/ξ ≤ (N:ℝ)^(1/16:ℝ) ∧ 1/(ε/2) ≤ (N:ℝ)^(1/16:ℝ) from by
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 1,
      hlog.eventually (eventually_ge_atTop (k:ℝ)), eventually_log_sq zero_lt_one zero_lt_one,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((k:ℝ)^2/ξ)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((t:ℝ)*k/(ε/4))),
      hpow.eventually (eventually_ge_atTop (1/ξ)), hpow.eventually (eventually_ge_atTop (1/(ε/2)))]
      with N hM hN h1 h2 h3 h4 h5 h6
    refine ⟨hM, by exact_mod_cast hN, h1, by simpa using h2, ?_, ?_, h5, h6⟩
    · rw [mul_comm]; exact (div_le_iff₀ hξ).mp h3
    · rw [mul_comm (ε/4)]; exact (div_le_iff₀ (by positivity : 0 < ε/4)).mp h4)
  refine ⟨ε/4 * c₀ / t, by positivity, ?_⟩
  filter_upwards [eventually_density h₀ hcρ hη,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((L:ℝ) / c₀))]
    with n hd hl N ρ Δ hn hρ hΔ
  have hLN : (L:ℝ) ≤ N := by
    apply le_trans _ hn
    rw [mul_comm]
    exact (div_le_iff₀ h₀).mp hl
  obtain ⟨hM, hN, h1, h2, h3, h4, h5, h6⟩ := hL N (by exact_mod_cast hLN)
  have hr := hd N ρ hn hρ
  refine ⟨hM, h1, h2, h3, (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hηε)).trans hr,
    by simpa using density_small hN hξ h5 hr hη1,
    density_small hN (by positivity) h6 hr hηt, ?_⟩
  have htd : (t:ℝ) * Δ ≤ ε/4*N := calc
    _ ≤ (t:ℝ) * (ε/4 * c₀ / t * n) := by gcongr
    _ = ε/4 * (c₀ * n) := by field_simp
    _ ≤ _ := by gcongr
  linarith


/-- **Lemma 2.1 (Packing)** conditional solely on Theorem 9.1 and Lemma 2.4(i).
No independence between different triples is needed. -/
theorem lemma_2_1_of_tools (hEJ : EhardJoos_Theorem) (hi : Lemma_2_4_i) : Lemma_2_1 := by
  classical
  intro k hk c₀ C₀ Ctr cρ h₀ hcρ γ hγ
  refine ⟨min (1/2) (γ / (5 * (|C₀|+1))), by positivity, ?_⟩
  intro ξ hξ hξ₀
  have hξ' : ξ ≤ 1/2 := hξ₀.trans (min_le_left _ _)
  have hξC : 5 * ξ * C₀ ≤ γ := by
    have h := (le_div_iff₀ (by positivity : 0 < 5 * (|C₀|+1))).mp
      (hξ₀.trans (min_le_right _ _))
    nlinarith [le_abs_self C₀, mul_le_mul_of_nonneg_left (le_abs_self C₀) hξ.le]
  obtain ⟨N₀, t, ε, ht, hε, pack⟩ := pack_of_typical hEJ hk hξ hξ'
  obtain ⟨N₁, htyp⟩ := random_typical hi (by omega : 1 ≤ k) t
  obtain ⟨δ, hδ, hparam⟩ :=
    eventually_parameters (k := k) ht (max N₀ N₁) h₀ hcρ hξ hε
  refine ⟨δ, hδ, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop 1, hparam,
    eventually_log_sq (by positivity : 0 < γ * c₀ / (|Ctr| + 1)) zero_lt_one]
    with n hn hp hlog ι _ Tr htr hg hr Ω _ m _ X hX
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hcard : (Fintype.card ι:ℝ) ≤ γ * (c₀ * n) := by
    rw [Real.rpow_one] at hlog
    calc
      _ ≤ (|Ctr|+1) * Real.log n ^ 2 := htr.trans (mul_le_mul_of_nonneg_right
          (by linarith [le_abs_self Ctr]) (sq_nonneg _))
      _ ≤ (|Ctr|+1) * (γ*c₀ / (|Ctr|+1) * n) := by gcongr
      _ = _ := by field_simp
  let bad := fun i => {ω | ¬ ∃ P : (Tr i).J → Finset (Finset (Tr i).W),
      IsPacking (X i ω) (fun j => ((Tr i).F j).edges) P ∧
      (maxCodegree k (X i ω \ univ.biUnion P) : ℝ) ≤ γ * (Tr i).ρ * n}
  have hb (i : ι) : m (bad i) ≤ ENNReal.ofReal (1 / (c₀ * n)) := by
    obtain ⟨hgk, hNlo, hNhi, hcodeg⟩ := hg i
    obtain ⟨heq, hρlo, hρhi⟩ := hr i
    obtain ⟨hN, hlogN, hlogN', hkN, hρN, h1, h2, h3⟩ :=
      hp _ _ _ hNlo hρlo hcodeg
    have hρ : 0 ≤ (Tr i).ρ := (by positivity : 0 ≤ cρ / Real.log n ^ 2).trans hρlo
    have hb' := htyp (Tr i).W ((le_max_right _ _).trans hN) hlogN' (Tr i).G hgk
      (Tr i).ρ hρ hρhi ε hε h2 h3 Ω m (X i) (hX i)
    apply le_trans _ (hb'.trans (ENNReal.ofReal_le_ofReal
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < c₀ * n) hNlo)))
    apply measure_mono
    intro ω hω hgood
    obtain ⟨P, hP, hL⟩ := pack (Tr i).W ((le_max_left _ _).trans hN) hlogN hkN
      (Tr i).J (Tr i).F (Tr i).ρ heq hρN hρhi h1 (X i ω) hgood.1 hgood.2
    apply hω
    refine ⟨P, hP, hL.trans ?_⟩
    calc
      _ ≤ 5 * ξ * (Tr i).ρ * (C₀ * n) :=
        mul_le_mul_of_nonneg_left hNhi (by positivity)
      _ = 5 * ξ * C₀ * (Tr i).ρ * n := by ring
      _ ≤ _ := by gcongr
  have hu := Section4.measure_biUnion_le_mul m univ bad (1 / (c₀*n)) (fun i _ => hb i)
  refine le_trans (measure_mono ?_) (hu.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hω
    obtain ⟨i, hi'⟩ := not_forall.mp hω
    exact Set.mem_biUnion (mem_univ i) hi'
  · rw [card_univ, ← mul_div_assoc, mul_one]
    exact (div_le_iff₀ (by positivity)).mpr hcard

end TCF.Packing
