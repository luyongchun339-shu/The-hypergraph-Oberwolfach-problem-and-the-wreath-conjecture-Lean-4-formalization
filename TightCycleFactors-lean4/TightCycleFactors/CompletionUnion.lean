/-
Polynomial union bound for the partial placement tests in Lemma 2.2.
-/
module

public import TightCycleFactors.CompletionSelection

@[expose] public section
open Finset Filter
open scoped Classical

namespace TCF.Design.Completion

variable {k : ℕ}

/-- Template, already placed clones, their values, and the next clone. -/
abbrev Tests (T : TemplateSystem k) (h : ℕ) (U : Type) :=
  Σ τ : T.Tmpl, Finset (T.Clone τ h) × (T.Clone τ h → U) × T.Clone τ h

/-- The test count grows polynomially with degree bounded by the number of
clones. A single exponent works for all target probabilities. -/
lemma eventually_tests (T : TemplateSystem k) (h : ℕ) (C₀ : ℝ) :
    ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (U : Type) [Fintype U] (cl : U → T.Cls),
      (∀ κ, ((univ.filter fun u => cl u = κ).card : ℝ) ≤ C₀ * n) →
      (Fintype.card (Tests T h U) : ℝ) * (n:ℝ)^(-C) ≤ δ := by
  let A := (Fintype.card T.Cls : ℝ) * |C₀| + 1
  let D := cloneBound T h
  let B := (Fintype.card (Tests T h Unit) : ℝ) * A ^ D
  refine ⟨((D+1:ℕ):ℝ), ?_⟩
  intro δ hδ
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B / δ))]
    with n hn hn' U _ cl hcl
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  have hA : 1 ≤ A := le_add_of_nonneg_left (by positivity)
  have hu : (Fintype.card U : ℝ) ≤ A * n := card_vertices hcl
  have hc : (Fintype.card (Tests T h U) : ℝ) ≤ B * (n:ℝ) ^ D := by
    unfold B Tests
    rw [mul_assoc, ← mul_pow, Fintype.card_sigma, Fintype.card_sigma, Nat.cast_sum,
      Nat.cast_sum, sum_mul]
    apply sum_le_sum
    intro τ _
    have hp : (Fintype.card U : ℝ) ^ Fintype.card (T.Clone τ h) ≤ (A * n) ^ D :=
      (pow_le_pow_left₀ (by positivity) hu _).trans
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hA hn1) (clone_le τ h))
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_unit, one_pow, one_mul,
      Nat.cast_mul, Nat.cast_pow]
    simp only [Fintype.card_prod] at hp
    rw [mul_assoc, mul_comm _ ((A * n) ^ D)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
  rw [Real.rpow_neg hnp.le, Real.rpow_natCast, pow_succ, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  apply le_trans hc
  have hh : B ≤ δ * n := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hn'
  rw [mul_comm ((n:ℝ)^D), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (by positivity)



lemma eventually_sample (p c : ℝ) (hp : 0 < p) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < (n:ℝ) ∧ ∀ N : ℕ, c * n ≤ (N:ℝ) →
      Real.log n ^ 2 ≤ (N:ℝ) ∧ p * c / 2 * n ≤ p * N - (N:ℝ) ^ (7/8:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).bound hc
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually h,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (((2/p)^8)/c))]
    with n hn hlog hlarge
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨hn', ?_⟩
  intro N hN
  have hNp : 0 < (N:ℝ) := (mul_pos hc hn').trans_le hN
  have h1 : Real.log n ^ 2 ≤ c * n := by
    simpa [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (Real.log n)),
      abs_of_nonneg hn'.le] using hlog
  have h2 : (2/p)^8 ≤ (N:ℝ) := by
    apply le_trans _ hN
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hlarge
  have h3 : 2/p ≤ (N:ℝ)^(1/8:ℝ) := by
    have h4 := Real.rpow_le_rpow (by positivity) h2 (show (0:ℝ) ≤ 1/8 by norm_num)
    rwa [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2/p), show (↑(8:ℕ):ℝ) * (1/8) = 1 by norm_num,
      Real.rpow_one] at h4
  have h4 : (2/p) * (N:ℝ)^(7/8:ℝ) ≤ N := by
    apply le_trans (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (N:ℝ)^(7/8:ℝ)))
    rw [← Real.rpow_add hNp, show (1/8:ℝ) + 7/8 = 1 by norm_num, Real.rpow_one]
  rw [div_mul_eq_mul_div, div_le_iff₀ hp] at h4
  exact ⟨h1.trans hN, by linarith [mul_le_mul_of_nonneg_left hN hp.le]⟩

end TCF.Design.Completion
