/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section6Numeric.lean`: the numerical estimates behind the second part of equation (6.2),
with explicit constants.

* `main_term_le`: "the windows without anchors contribute
  `(1 - O_k(1/J)) (1 - 2(k-1)m/n) \binom sk^{-1}` to `μ_0(e)`.  This differs from
  `\binom nk^{-1}` by `O_k(1/(J n^k))`, since `m ≤ n/(2J)` and `s = n - (k-1)m`."
* `bd_term_le`: "the windows of this type contribute at most
  `(m/n) · O_k(J^{-j}) · 2^{j-1}/m^j · \binom s{k-j}^{-1} = O_k(1/(J n^k))` to `μ_0(e)`, where
  we use `m > n/(4J)` and `s ≥ n/2`."
-/
module

public import TightCycleFactors.Lemmas
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace TCF.Section6

/-- `n^j ≤ j! 4^j \binom sj` if `s - j + 1 ≥ n/4`. -/
lemma pow_le_factorial_mul_choose {s n j : ℕ} (hs : n ≤ 4 * (s + 1 - j)) :
    (n : ℝ) ^ j ≤ (j.factorial : ℝ) * 4 ^ j * (s.choose j : ℝ) := by
  have h1 : n ^ j ≤ (4 * (s + 1 - j)) ^ j := Nat.pow_le_pow_left hs j
  have h2 : (s + 1 - j) ^ j ≤ j.factorial * s.choose j := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial s j
  have h3 : n ^ j ≤ j.factorial * 4 ^ j * s.choose j := by
    calc n ^ j ≤ (4 * (s + 1 - j)) ^ j := h1
      _ = 4 ^ j * (s + 1 - j) ^ j := by rw [mul_pow]
      _ ≤ 4 ^ j * (j.factorial * s.choose j) := Nat.mul_le_mul_left _ h2
      _ = j.factorial * 4 ^ j * s.choose j := by ring
  exact_mod_cast h3

/-- `\binom sj^{-1} ≤ j! 4^j / n^j` if `s - j + 1 ≥ n/4`. -/
lemma inv_choose_le {s n j : ℕ} (hn : 0 < n) (hs : n ≤ 4 * (s + 1 - j)) :
    (1 : ℝ) / (s.choose j : ℝ) ≤ (j.factorial : ℝ) * 4 ^ j / (n : ℝ) ^ j := by
  have hC : (0 : ℝ) < (s.choose j : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : j ≤ s)
  have hnR : (0 : ℝ) < (n : ℝ) ^ j := by positivity
  rw [div_le_div_iff₀ hC hnR, one_mul]
  exact pow_le_factorial_mul_choose hs

/-- `k! \binom nk ≤ n^k`. -/
lemma factorial_mul_choose_le_pow (n k : ℕ) :
    (k.factorial : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
  have h := Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  exact_mod_cast h

/-- `\binom nk - \binom{n-x}k ≤ x \binom{n-1}{k-1}`. -/
lemma choose_sub_ge (n k : ℕ) (hk : 1 ≤ k) : ∀ x : ℕ, x ≤ n →
    n.choose k ≤ (n - x).choose k + x * (n - 1).choose (k - 1) := by
  intro x
  induction x with
  | zero => intro _; simp
  | succ x ih =>
    intro hx
    have h1 := ih (by omega)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h2 : n - x = (n - (x + 1)) + 1 := by omega
    have h3 : (n - x).choose (k' + 1) =
        (n - (x + 1)).choose k' + (n - (x + 1)).choose (k' + 1) := by
      rw [h2]
      exact Nat.choose_succ_succ' _ _
    have h4 : (n - (x + 1)).choose k' ≤ (n - 1).choose k' :=
      Nat.choose_le_choose k' (by omega)
    have h5 : (x + 1) * (n - 1).choose (k' + 1 - 1) =
        x * (n - 1).choose (k' + 1 - 1) + (n - 1).choose (k' + 1 - 1) := by ring
    have h6 : k' + 1 - 1 = k' := by omega
    rw [h6] at h1 h5 ⊢
    omega

/-- `J^r ≤ 2^r (J)_r` if `2r ≤ J + 2`. -/
lemma pow_le_two_pow_mul_descFactorial {J r : ℕ} (h : 2 * r ≤ J + 2) :
    (J : ℝ) ^ r ≤ 2 ^ r * (J.descFactorial r : ℝ) := by
  have h1 : J ^ r ≤ (2 * (J + 1 - r)) ^ r := Nat.pow_le_pow_left (by omega) r
  have h2 := Nat.pow_sub_le_descFactorial J r
  have h3 : J ^ r ≤ 2 ^ r * J.descFactorial r := by
    calc J ^ r ≤ (2 * (J + 1 - r)) ^ r := h1
      _ = 2 ^ r * (J + 1 - r) ^ r := by rw [mul_pow]
      _ ≤ 2 ^ r * J.descFactorial r := Nat.mul_le_mul_left _ h2
  exact_mod_cast h3

lemma inv_sub_inv_le {Cn Cs P x k n : ℝ} (hCs : 0 < Cs) (hCn : 0 < Cn) (hn : 0 < n)
    (h1 : Cn ≤ Cs + x * P) (h2 : n * P = k * Cn) :
    1 / Cs - 1 / Cn ≤ (1 / Cs) * (x * k / n) := by
  have hP : P = k * Cn / n := by
    rw [eq_div_iff hn.ne']
    linarith
  rw [div_sub_div _ _ hCs.ne' hCn.ne', div_le_iff₀ (mul_pos hCs hCn)]
  have h3 : (1 / Cs) * (x * k / n) * (Cs * Cn) = x * P := by
    rw [hP]
    field_simp
  rw [h3]
  linarith

/-- **The windows without anchors** (second part of (6.2)): with `s = n - (k-1)m`, the number
`(1 - θ)(1 - 2(k-1)m/n) \binom sk^{-1}` differs from `\binom nk^{-1}` by at most
`k! 4^k · 2k^2/(J n^k)`, where `θ ≤ k(k-1)/J` is the proportion of the pools which do not
contain `e` in their interiors. -/
theorem main_term_le {k n m J : ℕ} (hk : 2 ≤ k) (hJ : 2 * k ≤ J) (h1 : 2 * J * m ≤ n)
    (hn : 4 * k ≤ n) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ : θ * (J : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1)) :
    |1 / (n.choose k : ℝ) -
        (1 - θ) * (((n - m * (2 * (k - 1)) : ℕ) : ℝ) / (n : ℝ)) *
          (1 / ((n - (k - 1) * m).choose k : ℝ))| ≤
      (k.factorial : ℝ) * 4 ^ k * (2 * (k : ℝ) ^ 2) / ((J : ℝ) * (n : ℝ) ^ k) := by
  set x : ℕ := (k - 1) * m with hx
  have hxJ : x ≤ J * m := Nat.mul_le_mul_right m (by omega)
  have h2 : 2 * J * m = 2 * (J * m) := by ring
  have hxn : 2 * x ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hJpos : 0 < J := by omega
  have hsn : n ≤ 4 * (n - x + 1 - k) := by omega
  have hks : k ≤ n - x := by omega
  have hCs : (0 : ℝ) < ((n - x).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hks
  have hCn : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hJR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJpos
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  -- `b = 1/\binom sk ≤ U`
  have hb := inv_choose_le (s := n - x) (n := n) (j := k) hnpos hsn
  set b : ℝ := 1 / ((n - x).choose k : ℝ) with hbdef
  set a : ℝ := 1 / (n.choose k : ℝ) with hadef
  set U : ℝ := (k.factorial : ℝ) * 4 ^ k / (n : ℝ) ^ k with hU
  have hbpos : 0 < b := by positivity
  have hapos : 0 < a := by positivity
  have hUpos : 0 < U := by positivity
  -- `a ≤ b` and `b - a ≤ b x k / n`
  have hab0 : a ≤ b :=
    one_div_le_one_div_of_le hCs (by exact_mod_cast Nat.choose_le_choose k (Nat.sub_le n x))
  have h3 := choose_sub_ge n k (by omega) x (by omega)
  have h4 := mul_choose_pred n k (by omega) (by omega)
  have h3R : (n.choose k : ℝ) ≤ ((n - x).choose k : ℝ) + (x : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast h3
  have h4R : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (k : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast h4
  have hab : b - a ≤ b * ((x : ℝ) * (k : ℝ) / (n : ℝ)) := inv_sub_inv_le hCs hCn hnR h3R h4R
  -- `y = x/n ≤ (k-1)/(2J)`
  set y : ℝ := (x : ℝ) / (n : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyJ : y * (2 * (J : ℝ)) ≤ (k : ℝ) - 1 := by
    have h5 : (x : ℝ) = ((k : ℝ) - 1) * (m : ℝ) := by
      rw [hx, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have h6 : 2 * (J : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    rw [hy, div_mul_eq_mul_div, div_le_iff₀ hnR, h5]
    have h7 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h6 h7]
  have hy2 : 2 * y ≤ 1 := by
    rw [hy, mul_div_assoc', div_le_one hnR]
    exact_mod_cast hxn
  -- the proportion of the windows without anchors
  have hρ : (((n - m * (2 * (k - 1)) : ℕ) : ℝ) / (n : ℝ)) = 1 - 2 * y := by
    have h5 : m * (2 * (k - 1)) = 2 * x := by rw [hx]; ring
    rw [h5, Nat.cast_sub hxn, hy]
    push_cast
    field_simp
  rw [hρ]
  have hxk : (x : ℝ) * (k : ℝ) / (n : ℝ) = y * (k : ℝ) := by rw [hy]; ring
  rw [hxk] at hab
  -- the two bounds
  have hK : (k.factorial : ℝ) * 4 ^ k * (2 * (k : ℝ) ^ 2) / ((J : ℝ) * (n : ℝ) ^ k) =
      U * (2 * (k : ℝ) ^ 2 / (J : ℝ)) := by
    rw [hU]
    field_simp
  rw [hK]
  have hyk : y ≤ ((k : ℝ) - 1) / (2 * (J : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    exact hyJ
  have hθJ : θ ≤ (k : ℝ) * ((k : ℝ) - 1) / (J : ℝ) := by
    rw [le_div_iff₀ hJR]
    exact hθ
  have hfrac1 : y * (k : ℝ) ≤ 2 * (k : ℝ) ^ 2 / (J : ℝ) := by
    have h5 : ((k : ℝ) - 1) / (2 * (J : ℝ)) * (k : ℝ) ≤ 2 * (k : ℝ) ^ 2 / (J : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hJR]
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right hyk (by linarith)) h5
  have hfrac2 : 2 * y + θ ≤ 2 * (k : ℝ) ^ 2 / (J : ℝ) := by
    have h5 : 2 * (((k : ℝ) - 1) / (2 * (J : ℝ))) + (k : ℝ) * ((k : ℝ) - 1) / (J : ℝ) ≤
        2 * (k : ℝ) ^ 2 / (J : ℝ) := by
      have h6 : 2 * (((k : ℝ) - 1) / (2 * (J : ℝ))) = ((k : ℝ) - 1) / (J : ℝ) := by
        field_simp
      rw [h6, ← add_div, div_le_div_iff₀ hJR hJR]
      nlinarith
    linarith
  have hfrac0 : (0 : ℝ) ≤ 2 * (k : ℝ) ^ 2 / (J : ℝ) := by positivity
  have hρ0 : 0 ≤ (1 - θ) * (1 - 2 * y) := mul_nonneg (by linarith) (by linarith)
  have hρ1 : (1 - θ) * (1 - 2 * y) ≤ 1 := by nlinarith
  have hyk0 : 0 ≤ y * (k : ℝ) := mul_nonneg hy0 (by linarith)
  have hyθ0 : 0 ≤ 2 * y + θ := by linarith
  clear_value a b U y
  rw [abs_le]
  constructor
  · -- `a - (1-θ)ρb ≥ a - b ≥ -b y k`
    have h5 : (1 - θ) * (1 - 2 * y) * b ≤ 1 * b := mul_le_mul_of_nonneg_right hρ1 hbpos.le
    have h6 : b * (y * (k : ℝ)) ≤ U * (2 * (k : ℝ) ^ 2 / (J : ℝ)) :=
      mul_le_mul hb hfrac1 hyk0 hUpos.le
    linarith only [h5, h6, hab, hab0]
  · -- `a - (1-θ)ρb ≤ b (2y + θ)`
    have h7 : 2 * y + θ - 2 * y * θ ≤ 2 * y + θ := by nlinarith only [mul_nonneg hy0 hθ0]
    have h5 : b * (2 * y + θ - 2 * y * θ) ≤ b * (2 * y + θ) :=
      mul_le_mul_of_nonneg_left h7 hbpos.le
    have h8 : b - (1 - θ) * (1 - 2 * y) * b = b * (2 * y + θ - 2 * y * θ) := by ring
    have h6 : b * (2 * y + θ) ≤ U * (2 * (k : ℝ) ^ 2 / (J : ℝ)) :=
      mul_le_mul hb hfrac2 hyθ0 hUpos.le
    linarith only [h5, h6, h8, hab0]

/-- **The windows with anchors** (second part of (6.2)): the contribution of the boundary
windows of a type with `j` anchors. -/
theorem bd_term_le {k n J hm C s j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 ≤ k) (hJ : 2 * k ≤ J)
    (hn8 : n ≤ 8 * J * hm) (hsn : n ≤ 4 * (s + 1 - (k - j))) (hnpos : 0 < n) (hC : 0 < C)
    (hhm : 0 < hm) :
    ((C : ℝ) * ((k : ℝ) ^ j * ((J : ℝ) ^ (k - 1 - j) * (hm : ℝ) ^ (k - 1 - j)))) /
        (s.choose (k - j) : ℝ) /
        (((J.descFactorial (k - 1) : ℝ) * ((hm : ℝ) ^ (k - 2) * (C : ℝ))) * (n : ℝ)) ≤
      (k : ℝ) ^ k * (k.factorial : ℝ) * 64 ^ k / ((J : ℝ) * (n : ℝ) ^ k) := by
  obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, k = a + c + 2 := ⟨k - (c + 1) - 1, by omega⟩
  have e01 : a + c + 2 - 1 - (c + 1) = a := by omega
  have e02 : a + c + 2 - (c + 1) = a + 1 := by omega
  have e03 : a + c + 2 - 1 = a + c + 1 := by omega
  have e04 : a + c + 2 - 2 = a + c := by omega
  rw [e02] at hsn
  rw [e01, e02, e03, e04]
  have hJpos : 0 < J := by omega
  have hJR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJpos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hhmR : (0 : ℝ) < (hm : ℝ) := by exact_mod_cast hhm
  have hQ : (0 : ℝ) < (s.choose (a + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : a + 1 ≤ s)
  have hD : (0 : ℝ) < (J.descFactorial (a + c + 1) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.2 (by omega)
  set K : ℝ := ((a + c + 2 : ℕ) : ℝ) with hKdef
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hKdef]
    exact_mod_cast (by omega : 1 ≤ a + c + 2)
  have e1 : (n : ℝ) ^ (a + 1) ≤
      ((a + 1).factorial : ℝ) * 4 ^ (a + 1) * (s.choose (a + 1) : ℝ) :=
    pow_le_factorial_mul_choose hsn
  have e2 : (J : ℝ) ^ (a + c + 1) ≤ 2 ^ (a + c + 1) * (J.descFactorial (a + c + 1) : ℝ) :=
    pow_le_two_pow_mul_descFactorial (by omega)
  have e3 : (n : ℝ) ^ c ≤ (8 * (J : ℝ)) ^ c * (hm : ℝ) ^ c := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ hnR.le
    exact_mod_cast hn8
  have e4 : K ^ (c + 1) * (((a + 1).factorial : ℝ) * 4 ^ (a + 1)) * 8 ^ c * 2 ^ (a + c + 1) ≤
      K ^ (a + c + 2) * ((a + c + 2).factorial : ℝ) * 64 ^ (a + c + 2) := by
    have hN1 : (4 : ℝ) ^ (a + 1) ≤ 4 ^ (a + c + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hN2 : (8 : ℝ) ^ c ≤ 8 ^ (a + c + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hN3 : (2 : ℝ) ^ (a + c + 1) ≤ 2 ^ (a + c + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hN4 : (64 : ℝ) ^ (a + c + 2) = 4 ^ (a + c + 2) * 8 ^ (a + c + 2) * 2 ^ (a + c + 2) := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    have hKp : K ^ (c + 1) ≤ K ^ (a + c + 2) := pow_le_pow_right₀ hK1 (by omega)
    have hf : ((a + 1).factorial : ℝ) ≤ ((a + c + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : a + 1 ≤ a + c + 2)
    rw [hN4]
    calc K ^ (c + 1) * (((a + 1).factorial : ℝ) * 4 ^ (a + 1)) * 8 ^ c * 2 ^ (a + c + 1)
        ≤ K ^ (a + c + 2) * (((a + c + 2).factorial : ℝ) * 4 ^ (a + c + 2)) *
            8 ^ (a + c + 2) * 2 ^ (a + c + 2) := by gcongr
      _ = K ^ (a + c + 2) * ((a + c + 2).factorial : ℝ) *
            (4 ^ (a + c + 2) * 8 ^ (a + c + 2) * 2 ^ (a + c + 2)) := by ring
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (C : ℝ) * (K ^ (c + 1) * ((J : ℝ) ^ a * (hm : ℝ) ^ a)) * ((J : ℝ) * (n : ℝ) ^ (a + c + 2))
      = (C : ℝ) * K ^ (c + 1) * (J : ℝ) ^ (a + 1) * (hm : ℝ) ^ a *
          ((n : ℝ) ^ (a + 1) * (n : ℝ) ^ c * (n : ℝ)) := by ring
    _ ≤ (C : ℝ) * K ^ (c + 1) * (J : ℝ) ^ (a + 1) * (hm : ℝ) ^ a *
          ((((a + 1).factorial : ℝ) * 4 ^ (a + 1) * (s.choose (a + 1) : ℝ)) *
            ((8 * (J : ℝ)) ^ c * (hm : ℝ) ^ c) * (n : ℝ)) := by gcongr
    _ = (C : ℝ) * K ^ (c + 1) * (((a + 1).factorial : ℝ) * 4 ^ (a + 1)) * 8 ^ c *
          (hm : ℝ) ^ (a + c) * (s.choose (a + 1) : ℝ) * (n : ℝ) * (J : ℝ) ^ (a + c + 1) := by
        ring
    _ ≤ (C : ℝ) * K ^ (c + 1) * (((a + 1).factorial : ℝ) * 4 ^ (a + 1)) * 8 ^ c *
          (hm : ℝ) ^ (a + c) * (s.choose (a + 1) : ℝ) * (n : ℝ) *
            (2 ^ (a + c + 1) * (J.descFactorial (a + c + 1) : ℝ)) := by gcongr
    _ = (K ^ (c + 1) * (((a + 1).factorial : ℝ) * 4 ^ (a + 1)) * 8 ^ c * 2 ^ (a + c + 1)) *
          ((s.choose (a + 1) : ℝ) * (((J.descFactorial (a + c + 1) : ℝ) *
            ((hm : ℝ) ^ (a + c) * (C : ℝ))) * (n : ℝ))) := by ring
    _ ≤ (K ^ (a + c + 2) * ((a + c + 2).factorial : ℝ) * 64 ^ (a + c + 2)) *
          ((s.choose (a + 1) : ℝ) * (((J.descFactorial (a + c + 1) : ℝ) *
            ((hm : ℝ) ^ (a + c) * (C : ℝ))) * (n : ℝ))) := by gcongr

end TCF.Section6
