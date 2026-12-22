/-
A finite bounded differences inequality for the selection step of §9.
The proof uses symmetrization for one coordinate and then integrates out
one coordinate at a time, so arbitrary finite alphabets are permitted.
-/
module

public import TightCycleFactors.FinProb
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset Real MeasureTheory

namespace TCF.FinProb

noncomputable section
namespace BD

variable {ι A : Type} [DecidableEq ι] [Fintype ι] [Fintype A]

/-- Symmetrization with an independent copy. -/
lemma one_coordinate (p : PDist A) (g : A → ℝ) {c : ℝ}
    (h : ∀ a b, |g a - g b| ≤ c) (t : ℝ) :
    ∑ a, p.p a * exp (t * g a) ≤
      exp (c ^ 2 * t ^ 2 / 2) * exp (t * ∑ a, p.p a * g a) := by
  let m := ∑ a, p.p a * g a
  let u (a b : A) := exp (t * (g a - g b))
  have hj (a : A) : exp (t * g a) ≤ (∑ b, p.p b * u a b) * exp (t * m) := by
    have hs : ∑ b, p.p b * (t * (m - g b) + 1) = 1 := by
      simp only [mul_add, mul_one, sum_add_distrib, p.sum_one]
      simp_rw [mul_left_comm (p.p _) t, ← mul_sum, mul_sub, sum_sub_distrib, ← sum_mul, p.sum_one]
      simp [m]
    calc
      _ = ∑ b, p.p b * (t * (m - g b) + 1) * exp (t * g a) := by
        rw [← sum_mul, hs, one_mul]
      _ ≤ _ := by
        rw [sum_mul]
        apply sum_le_sum
        intro b _
        rw [mul_assoc, mul_assoc, show u a b * exp (t * m) =
          exp (t * (m - g b)) * exp (t * g a) by
            unfold u; rw [← exp_add, ← exp_add]; congr 1; ring]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le) (p.nonneg _)
  have hu (a b : A) : (u a b + u b a) / 2 ≤ exp (c ^ 2 * t ^ 2 / 2) := by
    have hab := h a b
    have hs : (g a - g b) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    unfold u
    rw [show t * (g b - g a) = -(t * (g a - g b)) by ring, ← cosh_eq]
    apply (cosh_le_exp_half_sq _).trans
    rw [exp_le_exp, mul_pow, mul_comm (t ^ 2)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) (by norm_num)
  let T (a b : A) := p.p a * (p.p b * u a b)
  have hT : ∑ a, ∑ b, T a b ≤ exp (c ^ 2 * t ^ 2 / 2) := by
    calc
      _ = ∑ a, ∑ b, (T a b + T b a) / 2 := by
        simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
        rw [sum_comm (f := fun a b => T b a)]
        ring
      _ ≤ ∑ a, ∑ b, p.p a * (p.p b * exp (c ^ 2 * t ^ 2 / 2)) := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu a b) (p.nonneg b))
          (p.nonneg a) using 1
        unfold T
        ring
      _ = _ := by simp only [← mul_sum, ← sum_mul, p.sum_one, one_mul]
  refine (sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hj a) (p.nonneg a))).trans ?_
  simp_rw [← mul_assoc, ← sum_mul]
  conv_lhs => simp only [mul_sum]
  exact mul_le_mul_of_nonneg_right hT (exp_pos _).le

def avg (q : ι → PDist A) (i : ι) (f : FunΩ ι A → ℝ) (x : FunΩ ι A) :=
  ∑ a, (q i).p a * f (Function.update x i a)

/-- Resampling a single coordinate preserves the product law. -/
lemma resample (q : ι → PDist A) (i : ι) (f : FunΩ ι A → ℝ) :
    ∑ x, weight q x * avg q i f x = ∑ x, weight q x * f x := by
  let swap (z : FunΩ ι A × A) : FunΩ ι A × A := (Function.update z.1 i z.2, z.1 i)
  have hi : Function.Involutive swap := by
    rintro ⟨x,a⟩
    simp [swap, Function.update_idem]
  let e := hi.toPerm
  let g (z : FunΩ ι A × A) := weight q z.1 * ((q i).p z.2 * f z.1)
  have hs (x : FunΩ ι A) (a : A) :
      g (e (x,a)) = weight q x * ((q i).p a * f (Function.update x i a)) := by
    change weight q (Function.update x i a) * ((q i).p (x i) * _) = _
    unfold weight
    rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ (fun j => (q j).p (x j)) (mem_univ i),
      Function.update_self]
    have he : ∏ j ∈ univ.erase i, (q j).p (Function.update x i a j) =
        ∏ j ∈ univ.erase i, (q j).p (x j) := by
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [he]
    change _ * (_ * f (Function.update x i a)) = _
    ring
  have h := Equiv.sum_comp e g
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp_rw [hs] at h
  unfold avg
  simp_rw [mul_sum]
  rw [h]
  apply sum_congr rfl
  intro x _
  simp only [g, ← mul_sum, ← sum_mul, (q i).sum_one, one_mul]

/-- Integrate one coordinate at a time. Averaging preserves the bounds on
the oscillations of all remaining coordinates. -/
lemma mgf (q : ι → PDist A) (c : ι → ℝ) (t : ℝ) (s : Finset ι)
    (f : FunΩ ι A → ℝ) (hs : ∀ x y, (∀ j ∈ s, x j = y j) → f x = f y)
    (h : ∀ i ∈ s, ∀ x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) :
    ∑ x, weight q x * exp (t * f x) ≤
      exp ((∑ i ∈ s, c i ^ 2) * t ^ 2 / 2) * exp (t * ∑ x, weight q x * f x) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have hn : (univ : Finset (FunΩ ι A)).Nonempty := by
      by_contra hn
      have hu := sum_weight q
      rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hu
      exact zero_ne_one hu
    obtain ⟨x, _⟩ := hn
    have hh : f = (fun _ => f x) := funext fun y => hs _ _ (by simp)
    rw [hh]
    simp [← sum_mul, sum_weight]
  | @insert i s hi ih =>
    let g := avg q i f
    have hg : ∀ x y, (∀ j ∈ s, x j = y j) → g x = g y := by
      intro x y he
      apply sum_congr rfl
      intro a _
      congr 1
      apply hs
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp
      · simp [Function.update_of_ne (ne_of_mem_of_not_mem hj hi), he j hj]
    have hh : ∀ l ∈ s, ∀ x y, (∀ j, j ≠ l → x j = y j) → |g x - g y| ≤ c l := by
      intro l hl x y he
      unfold g avg
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ a, (q i).p a * c l := by
          apply sum_le_sum
          intro a _
          rw [← mul_sub, abs_mul, abs_of_nonneg ((q i).nonneg a)]
          apply mul_le_mul_of_nonneg_left _ ((q i).nonneg a)
          apply h l (mem_insert_of_mem hl)
          intro j hj
          by_cases hj' : j = i
          · simp [hj']
          · simp [Function.update_of_ne hj', he j hj]
        _ = c l := by rw [← sum_mul, (q i).sum_one, one_mul]
    have hrec := ih g hg hh
    rw [show (∑ x, weight q x * g x) = _ from resample q i f] at hrec
    rw [← resample q i (fun x => exp (t * f x)), sum_insert hi, add_mul, add_div,
      exp_add, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hrec (exp_pos _).le)
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
    apply one_coordinate (g := fun a => f (Function.update x i a))
    intro a b
    apply h i (mem_insert_self _ _)
    intro j hj
    simp [Function.update_of_ne hj]

lemma tail (q : ι → PDist A) (f : FunΩ ι A → ℝ) (c : ι → ℝ)
    (h : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i)
    {v t : ℝ} (hv : 0 < v) (hc : ∑ i, c i ^ 2 ≤ v) (ht : 0 ≤ t) :
    μ q {x | t ≤ f x - ∑ y, weight q y * f y} ≤
      ENNReal.ofReal (exp (-(t ^ 2) / (2 * v))) := by
  classical
  let m := ∑ y, weight q y * f y
  let b := t/v
  have hb : 0 ≤ b := div_nonneg ht hv.le
  have he := mgf q c b univ f
    (fun x y hx => congrArg f (funext fun j => hx j (mem_univ _))) (fun i _ => h i)
  rw [μ_apply]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_mul_le_mul_right _ (exp_pos (b * (m + t)))
  rw [sum_mul, sum_filter]
  refine le_trans (b := ∑ x, weight q x * exp (b * f x)) ?_ (he.trans ?_)
  · apply sum_le_sum
    intro x _
    split
    next hx =>
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
      rw [exp_le_exp]
      exact mul_le_mul_of_nonneg_left (by change t ≤ f x - m at hx; linarith) hb
    next => exact mul_nonneg (weight_nonneg _ _) (exp_pos _).le
  · rw [← exp_add, ← exp_add, exp_le_exp]
    calc
      _ ≤ v * b ^ 2 / 2 + b * m :=
        add_le_add_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (by norm_num)) _
      _ = _ := by unfold b; field_simp; ring

end BD

/-- Two-sided bounded differences for a product of arbitrary finite distributions.
The positive upper bound `v` can be used even when all influences vanish. -/
theorem bounded_differences {ι A : Type} [DecidableEq ι] [Fintype ι] [Fintype A]
    (q : ι → PDist A) (f : FunΩ ι A → ℝ) (c : ι → ℝ)
    (h : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i)
    {v t : ℝ} (hv : 0 < v) (hc : ∑ i, c i ^ 2 ≤ v) (ht : 0 ≤ t) :
    μ q {x | t ≤ |f x - ∑ y, weight q y * f y|} ≤
      ENNReal.ofReal (2 * exp (-(t ^ 2) / (2 * v))) := by
  have h₁ := BD.tail q f c h hv hc ht
  have h₂ := BD.tail q (fun x => -f x) c (fun i x y he => by
    rw [neg_sub_neg, abs_sub_comm]; exact h i x y he) hv hc ht
  rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add h₁ h₂))
  intro x hx
  simp only [Set.mem_union, Set.mem_ofPred_eq, mul_neg, sum_neg_distrib, neg_sub_neg] at hx ⊢
  rcases le_abs.mp hx with h' | h'
  · exact Or.inl h'
  · exact Or.inr (by linarith)

end
end TCF.FinProb
