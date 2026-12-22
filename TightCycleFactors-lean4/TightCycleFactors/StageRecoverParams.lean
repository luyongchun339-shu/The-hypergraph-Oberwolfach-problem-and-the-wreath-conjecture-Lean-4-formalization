/- Quantitative choice of the Stage 2 tolerances. -/
module

public import TightCycleFactors.StageRecoverRows

@[expose] public section
noncomputable section

namespace TCF.Section5.Recover

open Section6

/-- The tolerance for the common-neighbour estimates in Stage 3. -/
def auxDensity (c c₂ : ℝ) := min (c₂ / 2) (1/2) * c / 2

structure Budget (k J K A n ν : ℕ) (η c c₂ δ Λ : ℝ) (E : ℕ) : Prop where
  large : 20*J ≤ n
  cap : capC k J ≤ n
  log : Real.log n ^ 2 ≤ c*n
  units : 2*((5*J+k-1:ℕ):ℝ)*ν ≤ η*n
  exc : E = (10*J+k-1)*ν + (5*J-2*k)
  smallexc : (E:ℝ) ≤ δ*n
  biasexc : (E:ℝ) ≤ η*n/4
  window : Kexc k J * ((E:ℝ) + Λ) / n ≤ δ
  marks : 0 ≤ Λ
  half : Λ ≤ c*n/2
  err : ∀ D m : ℕ, c*n ≤ (D:ℝ) → D ≤ capC k J*n → c*n ≤ (m:ℝ) →
    (D:ℝ)*ν/m + (D:ℝ)^(7/8:ℝ) ≤ Λ
  cls : auxDensity c c₂ * n + K ≤ c * n
  aux : auxDensity c c₂ * n + K ≤ c₂ * (c * n) - A*Λ

set_option maxHeartbeats 1200000 in
/-- The clone count fixes A and thereby the density from the random tests.
The target error δ is chosen afterwards. Both the exceptional windows and
the marked cells must have density small compared to it. -/
theorem choose_budget {k J K A : ℕ} {η c c₂ δ : ℝ} (hJ : 0 < J) (hA : 0 < A)
    (hη : 0 < η) (hc : 0 < c) (hc₂ : 0 < c₂) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ ν : ℕ, (ν:ℝ) ≤ ε*n → ∃ (Λ : ℝ) (E : ℕ), Budget k J K A n ν η c c₂ δ Λ E := by
  let p := min (c₂ / 2) (1/2)
  let t := min (min δ (η/4)) (min (δ / (2*(|Kexc k J|+1))) (min (c/2) (p*c/A)))
  have hp : 0 < p := by unfold p; positivity
  have ht : 0 < t := by unfold t; positivity
  have htd : t ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have htη : t ≤ η/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hte : t ≤ δ / (2*(|Kexc k J|+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have htc : t ≤ c/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htp : t ≤ p*c/A := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let b := ((capC k J:ℝ) + 1)
  let u := t / (2*b)
  have hb : 0 < b := by unfold b; positivity
  have hu : 0 < u := by unfold u; positivity
  let M := ((10*J+k-1 : ℕ):ℝ)
  let L := ((5*J+k-1 : ℕ):ℝ)
  let X := ((5*J-2*k : ℕ):ℝ)
  let ε := min (min δ (u*c)) (min (η / (2*L+1)) (t/(2*M+1)))
  have hε : 0 < ε := by unfold ε L M; positivity
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hεu : ε ≤ u*c := (min_le_left _ _).trans (min_le_right _ _)
  have hεL : ε ≤ η / (2*L+1) := (min_le_right _ _).trans (min_le_left _ _)
  have hεM : ε ≤ t / (2*M+1) := (min_le_right _ _).trans (min_le_right _ _)
  have haux : 0 < auxDensity c c₂ := by unfold auxDensity; positivity
  let N := 20*J + capC k J + ⌈2*X/t⌉₊ + ⌈(K:ℝ)/auxDensity c c₂⌉₊
  obtain ⟨N', hN⟩ := Section4.eventually_params c hc N ((1/u)^8)
  refine ⟨ε,hε,hεδ,N',?_⟩
  intro n hn ν hν
  obtain ⟨hn',hlog,hlog'⟩ := hN n hn
  unfold N at hn'
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : 2*X / t ≤ n := (Nat.le_ceil _).trans
    (by exact_mod_cast (show ⌈2*X/t⌉₊ ≤ n by omega))
  have hk : (K:ℝ) / auxDensity c c₂ ≤ n := (Nat.le_ceil _).trans
    (by exact_mod_cast (show ⌈(K:ℝ)/auxDensity c c₂⌉₊ ≤ n by omega))
  rw [div_le_iff₀ ht] at hx
  rw [div_le_iff₀ haux] at hk
  rw [le_div_iff₀ (by unfold M; positivity)] at hεM
  rw [le_div_iff₀ (by unfold L; positivity)] at hεL
  rw [le_div_iff₀ (by positivity)] at hte htp
  let E := (10*J+k-1)*ν + (5*J-2*k)
  have hE : (E : ℝ) ≤ t*n := by
    have he : (E:ℝ) = M*ν + X := by unfold E M X; push_cast; ring
    rw [he]
    linarith [mul_le_mul_of_nonneg_right hεM hn0.le,
      mul_le_mul_of_nonneg_left hν (show 0 ≤ M by unfold M; positivity), mul_pos hε hn0]
  have hK : auxDensity c c₂ * n + K ≤ p*c*n := by
    change (K:ℝ) ≤ n * (p*c/2) at hk
    change p*c/2 * n + K ≤ p*c*n
    linarith
  refine ⟨t*n,E,by omega,by omega,by linarith,?_,rfl,?_,?_,?_,by positivity,?_,?_,?_,?_⟩
  · change 2*L*ν ≤ η*n
    linarith [mul_le_mul_of_nonneg_right hεL hn0.le,
      mul_le_mul_of_nonneg_left hν (show 0 ≤ L by unfold L; positivity), mul_pos hε hn0]
  · exact hE.trans (mul_le_mul_of_nonneg_right htd hn0.le)
  · exact hE.trans ((mul_le_mul_of_nonneg_right htη hn0.le).trans_eq (by ring))
  · rw [div_le_iff₀ hn0]
    have hke : Kexc k J ≤ |Kexc k J| + 1 := by linarith [le_abs_self (Kexc k J)]
    calc
      _ ≤ (|Kexc k J| + 1) * (t*n + t*n) :=
        mul_le_mul hke (add_le_add_left hE _) (by positivity) (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hte hn0.le]
  · exact (mul_le_mul_of_nonneg_right htc hn0.le).trans_eq (by ring)
  · intro D m hD hD' hm
    have hm0 : (0:ℝ) < m := (mul_pos hc hn0).trans_le hm
    have hfrac : (ν:ℝ) / m ≤ u := by
      rw [div_le_iff₀ hm0]
      exact hν.trans ((mul_le_mul_of_nonneg_right hεu hn0.le).trans
        ((mul_assoc u c _).le.trans (mul_le_mul_of_nonneg_left hm hu.le)))
    have hpow := Section4.rpow_seven_eighths_le hu
      (hlog.trans (show Real.log n ^ 2 ≤ c*n by linarith) |>.trans hD)
    have hDb : (D:ℝ) ≤ b*n := by
      have hdc : (D:ℝ) ≤ (capC k J:ℝ)*n := by exact_mod_cast hD'
      unfold b
      linarith
    have hub : u * (2*b) = t := div_mul_cancel₀ _ (by positivity)
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg D),
      mul_le_mul_of_nonneg_left hDb hu.le, congrArg (· * (n:ℝ)) hub]
  · have hp1 : p ≤ 1 := (min_le_right _ _).trans (by norm_num)
    exact hK.trans (by nlinarith [mul_le_mul_of_nonneg_right hp1 (mul_pos hc hn0).le])
  · have hp2 : p ≤ c₂ / 2 := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right hp2 (mul_pos hc hn0).le,
      mul_le_mul_of_nonneg_right htp hn0.le]

end TCF.Section5.Recover
