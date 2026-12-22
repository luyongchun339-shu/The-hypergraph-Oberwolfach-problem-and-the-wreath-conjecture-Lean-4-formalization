/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section4Params.lean`: Section 4 of the paper, "Proof of Lemma 3.1" — the parameters and
the numerical estimates.

* "Every edge of `\overline H` contains `k` sets of `k-1` vertices, so
  `e(\overline H) ≤ \binom n{k-1} Δ_{k-1}(\overline H)/k = o(n^k)`.  By (1.1), this gives
  `M = e(H)/n = (1-o(1)) M₀`" (equation (3.1)): `edge_count_bounds`.
* "Let `T = ⌈log² n⌉`, and let `m` be the largest multiple of `T` such that `B = m^{k-1}`
  satisfies `B ≤ ηM/2`.  Then `m = Θ(n)` by (3.1)": `exists_m`, `c₁_bound`.
* "Let `u = b⌊ηn/(2b)⌋`": `u_bounds`.
* "since `B w_u = O(1)` and `B w_{n-u} = O(1)`": `mul_wN_le`, `choose_le_mul_choose`.
* Equation (4.1) and the computation of the sum of the probabilities of the indices
  ("`= 1 - W(e) + o(1)`"): `main_estimate`, `prob_estimates`.
* "it is of the required order `n^{1-b}`": `wt4_bounds`, `zpow_T4`.
* The conditions "for all sufficiently large `n`": `eventually_params`,
  `rpow_seven_eighths_le`.
* The estimates in the form in which the proof of Lemma 3.1 (`Section4Proof.lean`) uses them:
  `param_estimates` (`B w_u = O(1)`, `B w_{n-u} = Θ(1)`, `B u/\binom nk = Ω(1)`),
  `assign_estimates` (equation (4.1) and the sum of the probabilities of the indices) and
  `rho_bounds` (`p_*` and `p_j` satisfy the hypotheses of Lemma 2.1; the leftovers have maximum
  codegree `o(n)`).
-/
module

public import TightCycleFactors.Section4Outcome
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section4

open Design FinProb

/-! ## The number of rows -/

/-- Equation (3.1): `M n = e(H) ≤ \binom nk` and
`\binom nk - M n = e(\overline H) ≤ 2 ε \binom nk` if `Δ_{k-1}(\overline H) ≤ ε n`. -/
lemma edge_count_bounds {V : Type*} [Fintype V] [DecidableEq V] {k M : ℕ} (hk : 2 ≤ k)
    (hn : 2 * k ≤ Fintype.card V) (H : Finset (Finset V)) (hH : IsKGraph k H)
    (hreg : IsRegular H (k * M)) (ε : ℝ)
    (hcodeg : (maxCodegree k (kCompl k H) : ℝ) ≤ ε * (Fintype.card V : ℝ)) :
    (M : ℝ) * (Fintype.card V : ℝ) ≤ ((Fintype.card V).choose k : ℝ) ∧
    ((Fintype.card V).choose k : ℝ) - (M : ℝ) * (Fintype.card V : ℝ) ≤
      2 * ε * ((Fintype.card V).choose k : ℝ) := by
  classical
  -- `e(H) = M n`
  have hHcard : H.card = Fintype.card V * M := by
    have h1 := hreg.card_mul_eq hH
    have h2 : k * H.card = k * (Fintype.card V * M) := by
      rw [← h1]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) h2
  -- `e(\overline H) + e(H) = \binom nk`
  have hcompl : (kCompl k H).card + H.card = (Fintype.card V).choose k := by
    unfold kCompl
    rw [card_sdiff_of_subset hH.subset_complete]
    have h1 : (completeKGraph k V).card = (Fintype.card V).choose k := by
      unfold completeKGraph
      rw [card_powersetCard, card_univ]
    have h2 := card_le_card hH.subset_complete
    omega
  -- "Every edge of `\overline H` contains `k` sets of `k-1` vertices"
  have hdc : k * (kCompl k H).card ≤
      (Fintype.card V).choose (k - 1) * maxCodegree k (kCompl k H) := by
    have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (S e : Finset V) => S ⊆ e) (s := powersetCard (k - 1) (univ : Finset V))
      (t := kCompl k H)
    have h1 : ∑ S ∈ powersetCard (k - 1) (univ : Finset V),
        (bipartiteAbove (fun (S e : Finset V) => S ⊆ e) (kCompl k H) S).card ≤
        (Fintype.card V).choose (k - 1) * maxCodegree k (kCompl k H) := by
      calc ∑ S ∈ powersetCard (k - 1) (univ : Finset V),
            (bipartiteAbove (fun (S e : Finset V) => S ⊆ e) (kCompl k H) S).card
          ≤ ∑ _S ∈ powersetCard (k - 1) (univ : Finset V), maxCodegree k (kCompl k H) := by
            apply sum_le_sum
            intro S hS
            exact degree_le_maxCodegree (kCompl k H) (mem_powersetCard.1 hS).2
        _ = (Fintype.card V).choose (k - 1) * maxCodegree k (kCompl k H) := by
            rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]
    have h2 : ∑ e ∈ kCompl k H,
        (bipartiteBelow (fun (S e : Finset V) => S ⊆ e)
          (powersetCard (k - 1) (univ : Finset V)) e).card = (kCompl k H).card * k := by
      apply sum_const_nat
      intro e he
      have hek : e.card = k := by
        unfold kCompl at he
        exact mem_completeKGraph.1 (mem_sdiff.1 he).1
      have h3 : bipartiteBelow (fun (S e : Finset V) => S ⊆ e)
          (powersetCard (k - 1) (univ : Finset V)) e = powersetCard (k - 1) e := by
        ext S
        simp only [bipartiteBelow, mem_filter, mem_powersetCard, subset_univ, true_and]
        exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      rw [h3, card_powersetCard, hek]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.choose_succ_self_right]
    rw [hsum, h2] at h1
    rw [mul_comm]
    exact h1
  -- `\binom n{k-1} (n - k + 1) = k \binom nk`
  have hch : (Fintype.card V).choose k * k =
      (Fintype.card V).choose (k - 1) * (Fintype.card V - (k - 1)) := by
    have h1 := Nat.choose_succ_right_eq (Fintype.card V) (k - 1)
    have h2 : k - 1 + 1 = k := by omega
    rw [h2] at h1
    exact h1
  -- the estimates in real numbers
  have hcomplR : ((kCompl k H).card : ℝ) + (H.card : ℝ) = ((Fintype.card V).choose k : ℝ) := by
    exact_mod_cast hcompl
  have hHcardR : (H.card : ℝ) = (Fintype.card V : ℝ) * (M : ℝ) := by exact_mod_cast hHcard
  have hdnR : (Fintype.card V : ℝ) ≤ 2 * ((Fintype.card V - (k - 1) : ℕ) : ℝ) := by
    have h1 : Fintype.card V ≤ 2 * (Fintype.card V - (k - 1)) := by omega
    exact_mod_cast h1
  have hdcR : (k : ℝ) * ((kCompl k H).card : ℝ) ≤
      ((Fintype.card V).choose (k - 1) : ℝ) * (maxCodegree k (kCompl k H) : ℝ) := by
    exact_mod_cast hdc
  have hchR : ((Fintype.card V).choose k : ℝ) * (k : ℝ) =
      ((Fintype.card V).choose (k - 1) : ℝ) * ((Fintype.card V - (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast hch
  have hn0' : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V)
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  set Cn : ℝ := ((Fintype.card V).choose k : ℝ) with hCn
  set Hb : ℝ := ((kCompl k H).card : ℝ) with hHb
  set d : ℝ := ((Fintype.card V - (k - 1) : ℕ) : ℝ) with hd
  set C1 : ℝ := ((Fintype.card V).choose (k - 1) : ℝ) with hC1
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0 : ℝ) < n := hn0'
  have hC1' : (0 : ℝ) ≤ C1 := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hCn0 : (0 : ℝ) ≤ Cn := Nat.cast_nonneg _
  have hHb0 : (0 : ℝ) ≤ Hb := Nat.cast_nonneg _
  have hMn : (M : ℝ) * n = Cn - Hb := by
    linarith
  have hdn : n ≤ 2 * d := hdnR
  have h1 : (k : ℝ) * Hb ≤ C1 * (ε * n) :=
    hdcR.trans (mul_le_mul_of_nonneg_left hcodeg hC1')
  have h3 : Cn * (k : ℝ) = C1 * d := hchR
  -- `Hb d ≤ Cn ε n`
  have h4 : (k : ℝ) * (Hb * d) ≤ (k : ℝ) * (Cn * (ε * n)) := by
    calc (k : ℝ) * (Hb * d) = (k : ℝ) * Hb * d := by ring
      _ ≤ C1 * (ε * n) * d := mul_le_mul_of_nonneg_right h1 hd0
      _ = C1 * d * (ε * n) := by ring
      _ = (k : ℝ) * (Cn * (ε * n)) := by rw [← h3]; ring
  have h5 : Hb * d ≤ Cn * (ε * n) := le_of_mul_le_mul_left h4 hk0
  have h6 : Hb * n ≤ 2 * ε * Cn * n := by
    calc Hb * n ≤ Hb * (2 * d) := mul_le_mul_of_nonneg_left hdn hHb0
      _ = 2 * (Hb * d) := by ring
      _ ≤ 2 * (Cn * (ε * n)) := by linarith
      _ = 2 * ε * Cn * n := by ring
  have h7 : Hb ≤ 2 * ε * Cn := le_of_mul_le_mul_right h6 hn0
  constructor
  · rw [hMn]
    linarith
  · rw [hMn]
    linarith

/-! ## Binomial coefficients and `w_N` -/

lemma choose_le_mul_choose {k n N : ℕ} {x : ℝ} (hx : 0 < x)
    (hN : x * (n : ℝ) ≤ ((N + 1 - k : ℕ) : ℝ)) :
    (n.choose k : ℝ) ≤ (1 / x) ^ k * (N.choose k : ℝ) := by
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k n
  have h2 : ((N + 1 - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) ≤ (N.choose k : ℝ) :=
    Nat.pow_le_choose k N
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hxn : (0 : ℝ) ≤ x * (n : ℝ) := mul_nonneg hx.le (Nat.cast_nonneg _)
  have h3 : (n : ℝ) ^ k = (1 / x) ^ k * (x * (n : ℝ)) ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp
  have h4 : (x * (n : ℝ)) ^ k ≤ ((N + 1 - k : ℕ) : ℝ) ^ k := pow_le_pow_left₀ hxn hN k
  have hx' : (0 : ℝ) ≤ (1 / x) ^ k := by positivity
  calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := h1
    _ = (1 / x) ^ k * ((x * (n : ℝ)) ^ k / (k.factorial : ℝ)) := by rw [h3]; ring
    _ ≤ (1 / x) ^ k * (((N + 1 - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hx'
        exact div_le_div_of_nonneg_right h4 hf.le
    _ ≤ (1 / x) ^ k * (N.choose k : ℝ) := mul_le_mul_of_nonneg_left h2 hx'

lemma wN_nonneg (k N : ℕ) : 0 ≤ wN k N := by
  unfold wN
  positivity

/-- "`B w_u = O(1)` and `B w_{n-u} = O(1)`". -/
lemma mul_wN_le {k n N : ℕ} {Bq K : ℝ} (hBq : 0 ≤ Bq) (hNk : k ≤ N) (hNn : N ≤ n)
    (hBn : Bq * (n : ℝ) ≤ (n.choose k : ℝ)) (hK : (n.choose k : ℝ) ≤ K * (N.choose k : ℝ)) :
    Bq * wN k N ≤ K := by
  have hC : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hNk
  unfold wN
  rw [← mul_div_assoc, div_le_iff₀ hC]
  have h1 : Bq * (N : ℝ) ≤ Bq * (n : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hNn) hBq
  linarith

lemma le_mul_wN {k n N : ℕ} {Bq β : ℝ} (hβ : 0 ≤ β) (hk : 1 ≤ k) (hNk : k ≤ N) (hNn : N ≤ n)
    (hB : β * (n : ℝ) ^ (k - 1) ≤ Bq) : β ≤ Bq * wN k N := by
  have hC : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hNk
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  unfold wN
  rw [← mul_div_assoc, le_div_iff₀ hC]
  have h1 : (N.choose k : ℝ) ≤ (N : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow N k
  have h2 : (N : ℝ) ^ k = (N : ℝ) ^ (k - 1) * (N : ℝ) := by
    rw [← pow_succ]
    congr 1
    omega
  have h3 : (N : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ (k - 1) :=
    pow_le_pow_left₀ hN0 (by exact_mod_cast hNn) _
  calc β * (N.choose k : ℝ) ≤ β * ((N : ℝ) ^ (k - 1) * (N : ℝ)) := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hβ
    _ ≤ β * ((n : ℝ) ^ (k - 1) * (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hβ
        exact mul_le_mul_of_nonneg_right h3 hN0
    _ = β * (n : ℝ) ^ (k - 1) * (N : ℝ) := by ring
    _ ≤ Bq * (N : ℝ) := mul_le_mul_of_nonneg_right hB hN0

/-! ## The parameters `m` and `u` -/

/-- "let `m` be the largest multiple of `T` such that `B = m^{k-1}` satisfies `B ≤ ηM/2`.  Then
`m = Θ(n)`".  Here `x = ηM/2`, and `m` is the largest multiple of `T` which is at most `n` and
satisfies `m^{k-1} ≤ x` (in the application, `x < n^{k-1}`, so that the restriction `m ≤ n` does
not change this multiple).  The proof of Lemma 3.1 uses only the properties stated here. -/
lemma exists_m {k T n : ℕ} (hk : 2 ≤ k) (hT : 0 < T) {c₁ x : ℝ} (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1)
    (hTn : (T : ℝ) ≤ c₁ * (n : ℝ) / 2) (hx : c₁ * (n : ℝ) ^ (k - 1) ≤ x) :
    ∃ m : ℕ, T ∣ m ∧ (m : ℝ) ^ (k - 1) ≤ x ∧ c₁ * (n : ℝ) / 2 ≤ (m : ℝ) ∧ m ≤ n := by
  classical
  have hT' : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ c₁ * (n : ℝ) / (T : ℝ) := by positivity
  set y₀ : ℕ := T * ⌊c₁ * (n : ℝ) / (T : ℝ)⌋₊ with hy₀
  have hfl : ((⌊c₁ * (n : ℝ) / (T : ℝ)⌋₊ : ℕ) : ℝ) ≤ c₁ * (n : ℝ) / (T : ℝ) := Nat.floor_le hq0
  have hfl2 : c₁ * (n : ℝ) / (T : ℝ) < ((⌊c₁ * (n : ℝ) / (T : ℝ)⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hy₀le : (y₀ : ℝ) ≤ c₁ * (n : ℝ) := by
    rw [hy₀, Nat.cast_mul]
    calc (T : ℝ) * ((⌊c₁ * (n : ℝ) / (T : ℝ)⌋₊ : ℕ) : ℝ) ≤ (T : ℝ) * (c₁ * (n : ℝ) / (T : ℝ)) :=
          mul_le_mul_of_nonneg_left hfl hT'.le
      _ = c₁ * (n : ℝ) := by field_simp
  have hy₀ge : c₁ * (n : ℝ) / 2 ≤ (y₀ : ℝ) := by
    rw [hy₀, Nat.cast_mul]
    have h1 := mul_lt_mul_of_pos_left hfl2 hT'
    have h2 : (T : ℝ) * (c₁ * (n : ℝ) / (T : ℝ)) = c₁ * (n : ℝ) := by field_simp
    rw [h2] at h1
    linarith
  have hy₀n : y₀ ≤ n := by
    have h1 : (y₀ : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast h1
  have hy₀P : T ∣ y₀ ∧ (y₀ : ℝ) ^ (k - 1) ≤ x := by
    refine ⟨Dvd.intro _ rfl, ?_⟩
    have h1 : c₁ ^ (k - 1) ≤ c₁ := by
      calc c₁ ^ (k - 1) ≤ c₁ ^ 1 := pow_le_pow_of_le_one hc₁.le hc₁1 (by omega)
        _ = c₁ := pow_one _
    calc (y₀ : ℝ) ^ (k - 1) ≤ (c₁ * (n : ℝ)) ^ (k - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hy₀le _
      _ = c₁ ^ (k - 1) * (n : ℝ) ^ (k - 1) := mul_pow _ _ _
      _ ≤ c₁ * (n : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ x := hx
  have hspec := Nat.findGreatest_spec (P := fun y : ℕ => T ∣ y ∧ (y : ℝ) ^ (k - 1) ≤ x)
    hy₀n hy₀P
  refine ⟨Nat.findGreatest (fun y : ℕ => T ∣ y ∧ (y : ℝ) ^ (k - 1) ≤ x) n, hspec.1, hspec.2,
    ?_, Nat.findGreatest_le n⟩
  have h1 : y₀ ≤ Nat.findGreatest (fun y : ℕ => T ∣ y ∧ (y : ℝ) ^ (k - 1) ≤ x) n :=
    Nat.le_findGreatest hy₀n hy₀P
  exact hy₀ge.trans (by exact_mod_cast h1)

/-- The condition of `exists_m` for `x = ηM/2`, from `M n ≥ \binom nk / 2`. -/
lemma c₁_bound {k n M : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) {η c₁ : ℝ} (hη : 0 ≤ η)
    (hc₁ : c₁ ≤ η / (2 ^ (k + 2) * (k.factorial : ℝ)))
    (hM : (n.choose k : ℝ) / 2 ≤ (M : ℝ) * (n : ℝ)) :
    c₁ * (n : ℝ) ^ (k - 1) ≤ η * (M : ℝ) / 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h1 : ((n + 1 - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) ≤ (n.choose k : ℝ) :=
    Nat.pow_le_choose k n
  have h2 : (n : ℝ) / 2 ≤ ((n + 1 - k : ℕ) : ℝ) := by
    have h3 : n ≤ 2 * (n + 1 - k) := by omega
    have h4 : (n : ℝ) ≤ 2 * ((n + 1 - k : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  have h5 : ((n : ℝ) / 2) ^ k ≤ ((n + 1 - k : ℕ) : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) h2 k
  have h6 : ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) ≤ (n.choose k : ℝ) :=
    le_trans (div_le_div_of_nonneg_right h5 hf.le) h1
  have h7 : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
    rw [← pow_succ]
    congr 1
    omega
  -- multiply by `n`
  have h8 : c₁ * (n : ℝ) ^ (k - 1) * (n : ℝ) ≤ η * (M : ℝ) / 2 * (n : ℝ) := by
    have h9 : c₁ * (n : ℝ) ^ k ≤ η / (2 ^ (k + 2) * (k.factorial : ℝ)) * (n : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hc₁ (by positivity)
    have h10 : η / (2 ^ (k + 2) * (k.factorial : ℝ)) * (n : ℝ) ^ k =
        η / 4 * (((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) := by
      rw [div_pow, pow_add]
      field_simp
      ring
    have h11 : η / 4 * (((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) ≤ η / 4 * (n.choose k : ℝ) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    have h12 : η / 4 * (n.choose k : ℝ) ≤ η / 2 * ((M : ℝ) * (n : ℝ)) := by
      have h13 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ η / 2)
      linarith
    calc c₁ * (n : ℝ) ^ (k - 1) * (n : ℝ) = c₁ * (n : ℝ) ^ k := by rw [h7]; ring
      _ ≤ η / 2 * ((M : ℝ) * (n : ℝ)) := by linarith
      _ = η * (M : ℝ) / 2 * (n : ℝ) := by ring
  exact le_of_mul_le_mul_right h8 hn0

/-- "Let `u = b⌊ηn/(2b)⌋`." -/
lemma u_bounds {b n : ℕ} (hb : 0 < b) {η : ℝ} (hη : 0 < η)
    (hn : 4 * (b : ℝ) / η ≤ (n : ℝ)) :
    ((b * ⌊η * (n : ℝ) / (2 * (b : ℝ))⌋₊ : ℕ) : ℝ) ≤ η * (n : ℝ) / 2 ∧
      η * (n : ℝ) / 4 ≤ ((b * ⌊η * (n : ℝ) / (2 * (b : ℝ))⌋₊ : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ η * (n : ℝ) / (2 * (b : ℝ)) := by positivity
  have hfl : ((⌊η * (n : ℝ) / (2 * (b : ℝ))⌋₊ : ℕ) : ℝ) ≤ η * (n : ℝ) / (2 * (b : ℝ)) :=
    Nat.floor_le hq0
  have hfl2 : η * (n : ℝ) / (2 * (b : ℝ)) < ((⌊η * (n : ℝ) / (2 * (b : ℝ))⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2 : (b : ℝ) * (η * (n : ℝ) / (2 * (b : ℝ))) = η * (n : ℝ) / 2 := by field_simp
  have h3 : 4 * (b : ℝ) ≤ η * (n : ℝ) := by
    rw [div_le_iff₀ hη] at hn
    linarith
  rw [Nat.cast_mul]
  constructor
  · calc (b : ℝ) * ((⌊η * (n : ℝ) / (2 * (b : ℝ))⌋₊ : ℕ) : ℝ)
        ≤ (b : ℝ) * (η * (n : ℝ) / (2 * (b : ℝ))) := mul_le_mul_of_nonneg_left hfl hb'.le
      _ = η * (n : ℝ) / 2 := h2
  · have h1 := mul_lt_mul_of_pos_left hfl2 hb'
    rw [h2] at h1
    linarith

/-! ## The main estimates -/

/-- Equation (4.1) and the sum of the probabilities of the indices.

Here `a` and `a'` are the numbers `a_e` and `a'_e`, `ρ₁ = \binom uk \binom nk^{-1}` and
`ρ₂ = \binom{n-u}k \binom nk^{-1}`, `B = Bj · T`, `wu = w_u` and `wnu = w_{n-u}`, and (R1) is
`|a - T ρ₁| ≤ ϑ T` and `|a' - T ρ₂| ≤ ϑ T`.  The first inequality is
"`(B/T) w_u a_e = B u \binom nk^{-1} + o(1)`", and the second one is the computation
"`B_* w_n + (B/T) w_{n-u} a'_e = M/M₀ - B u \binom nk^{-1} + o(1)`". -/
lemma main_estimate {Tr Bj B Mr nr Cn ur wu wnu ρ₁ ρ₂ a a' ϑ K₁ : ℝ}
    (hTr : 0 < Tr) (hBj : 0 ≤ Bj) (hB : B = Bj * Tr) (hCn : 0 < Cn) (hwu : 0 ≤ wu)
    (hwnu : 0 ≤ wnu) (h1 : B * wu ≤ K₁) (h1' : B * wnu ≤ K₁)
    (hρ₁ : ρ₁ * wu = ur / Cn) (hρ₂ : ρ₂ * wnu = (nr - ur) / Cn)
    (ha : |a - Tr * ρ₁| ≤ ϑ * Tr) (ha' : |a' - Tr * ρ₂| ≤ ϑ * Tr) :
    |Bj * a * wu - B * (ur / Cn)| ≤ K₁ * ϑ ∧
    |Bj * a * wu + ((Mr - B) * (nr / Cn) + Bj * a' * wnu) - Mr * nr / Cn| ≤ 2 * K₁ * ϑ := by
  have hϑ : 0 ≤ ϑ := by
    have h2 : 0 ≤ ϑ * Tr := le_trans (abs_nonneg _) ha
    exact nonneg_of_mul_nonneg_left h2 hTr
  have e1 : Bj * a * wu = B * (ρ₁ * wu) + Bj * wu * (a - Tr * ρ₁) := by
    rw [hB]
    ring
  have e2 : Bj * a' * wnu = B * (ρ₂ * wnu) + Bj * wnu * (a' - Tr * ρ₂) := by
    rw [hB]
    ring
  have b1 : |Bj * wu * (a - Tr * ρ₁)| ≤ K₁ * ϑ := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hBj hwu)]
    calc Bj * wu * |a - Tr * ρ₁| ≤ Bj * wu * (ϑ * Tr) :=
          mul_le_mul_of_nonneg_left ha (mul_nonneg hBj hwu)
      _ = B * wu * ϑ := by rw [hB]; ring
      _ ≤ K₁ * ϑ := mul_le_mul_of_nonneg_right h1 hϑ
  have b2 : |Bj * wnu * (a' - Tr * ρ₂)| ≤ K₁ * ϑ := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hBj hwnu)]
    calc Bj * wnu * |a' - Tr * ρ₂| ≤ Bj * wnu * (ϑ * Tr) :=
          mul_le_mul_of_nonneg_left ha' (mul_nonneg hBj hwnu)
      _ = B * wnu * ϑ := by rw [hB]; ring
      _ ≤ K₁ * ϑ := mul_le_mul_of_nonneg_right h1' hϑ
  constructor
  · have h3 : Bj * a * wu - B * (ur / Cn) = Bj * wu * (a - Tr * ρ₁) := by
      rw [e1, hρ₁]
      ring
    rw [h3]
    exact b1
  · have h3 : Bj * a * wu + ((Mr - B) * (nr / Cn) + Bj * a' * wnu) - Mr * nr / Cn =
        Bj * wu * (a - Tr * ρ₁) + Bj * wnu * (a' - Tr * ρ₂) := by
      rw [e1, e2, hρ₁, hρ₂]
      field_simp
      ring
    rw [h3]
    calc |Bj * wu * (a - Tr * ρ₁) + Bj * wnu * (a' - Tr * ρ₂)|
        ≤ |Bj * wu * (a - Tr * ρ₁)| + |Bj * wnu * (a' - Tr * ρ₂)| := abs_add_le _ _
      _ ≤ K₁ * ϑ + K₁ * ϑ := add_le_add b1 b2
      _ = 2 * K₁ * ϑ := by ring

/-- "Since `W(e) = Ω(1)`, this sum is less than `1` when `n` is large, so the random assignment
is well defined, and `e` belongs to `R` with probability `W(e) + o(1)`."

Here `W = W(e)`, `S'` is the sum of the probabilities of the indices divided by `1 + ξ`, and
`q = M/M₀`. -/
lemma prob_estimates {W S' ξ ε Kϑ Wmin q : ℝ} (hξ : 0 ≤ ξ) (hq1 : 1 - 2 * ε ≤ q) (hq2 : q ≤ 1)
    (hsum : |W + S' - q| ≤ 2 * Kϑ) (hW : 2 * Wmin - Kϑ ≤ W) (hS' : 0 ≤ S')
    (hKϑ : 3 * Kϑ ≤ Wmin / 2) (hξW : ξ ≤ Wmin / 2) :
    Wmin ≤ 1 - (1 + ξ) * S' ∧ |W - (1 - (1 + ξ) * S')| ≤ 2 * ε + 2 * Kϑ + ξ := by
  obtain ⟨hs1, hs2⟩ := abs_le.1 hsum
  have hS1 : S' ≤ 1 := by linarith
  have hξS : ξ * S' ≤ ξ := mul_le_of_le_one_right hξ hS1
  have hξS0 : 0 ≤ ξ * S' := mul_nonneg hξ hS'
  constructor
  · nlinarith
  · rw [abs_le]
    constructor
    · nlinarith
    · nlinarith

/-! ## The order of the weights -/

/-- The exponent `k - q` of Lemma 2.2 for the template of Section 4, which "has `b + k - 1`
positions": `n^{k-q} = n^{1-b}`. -/
lemma zpow_T4 {k b : ℕ} [NeZero b] (hk : 1 ≤ k) (hb : 1 ≤ b) (x : ℝ) (τ : (T4 k b).Tmpl) :
    x ^ ((k : ℤ) - (Fintype.card ((T4 k b).Pos τ) : ℤ)) = (x ^ (b - 1))⁻¹ := by
  have h1 : Fintype.card ((T4 k b).Pos τ) = b + (k - 1) := by
    show Fintype.card (ZMod b ⊕ Fin (k - 1)) = _
    rw [Fintype.card_sum, ZMod.card, Fintype.card_fin]
  rw [h1]
  have h2 : (k : ℤ) - ((b + (k - 1) : ℕ) : ℤ) = -((b - 1 : ℕ) : ℤ) := by omega
  rw [h2, zpow_neg, zpow_natCast]

/-- "[The weight `u/(b(u)_b)`] is of the required order `n^{1-b}`". -/
lemma wt4_bounds {b u n : ℕ} (hb : 2 ≤ b) (hbu : 2 * b ≤ u) (hun : u ≤ n) {η : ℝ} (hη : 0 < η)
    (hu : η * (n : ℝ) / 4 ≤ (u : ℝ)) :
    1 / (b : ℝ) * ((n : ℝ) ^ (b - 1))⁻¹ ≤ wt4 b u ∧
      wt4 b u ≤ 2 ^ b * (4 / η) ^ (b - 1) * ((n : ℝ) ^ (b - 1))⁻¹ := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hu0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hD0 : (0 : ℝ) < (u.descFactorial b : ℝ) := descFactorial_pos_real (by omega)
  have hupow : (u : ℝ) ^ b = (u : ℝ) ^ (b - 1) * (u : ℝ) := by
    rw [← pow_succ]
    congr 1
    omega
  unfold wt4
  constructor
  · -- `(u)_b ≤ u^b`
    have h1 : (u.descFactorial b : ℝ) ≤ (u : ℝ) ^ b := by
      exact_mod_cast Nat.descFactorial_le_pow u b
    have h2 : (u : ℝ) ^ (b - 1) ≤ (n : ℝ) ^ (b - 1) :=
      pow_le_pow_left₀ hu0.le (by exact_mod_cast hun) _
    rw [le_div_iff₀ (mul_pos hb0 hD0)]
    have h3 : 1 / (b : ℝ) * ((n : ℝ) ^ (b - 1))⁻¹ * ((b : ℝ) * (u.descFactorial b : ℝ)) =
        (u.descFactorial b : ℝ) / (n : ℝ) ^ (b - 1) := by
      field_simp
    rw [h3, div_le_iff₀ (pow_pos hn0 _)]
    calc (u.descFactorial b : ℝ) ≤ (u : ℝ) ^ (b - 1) * (u : ℝ) := by rw [← hupow]; exact h1
      _ ≤ (n : ℝ) ^ (b - 1) * (u : ℝ) := mul_le_mul_of_nonneg_right h2 hu0.le
      _ = (u : ℝ) * (n : ℝ) ^ (b - 1) := by ring
  · -- `(u)_b ≥ (u/2)^b`
    have h1 : ((u + 1 - b : ℕ) : ℝ) ^ b ≤ (u.descFactorial b : ℝ) := by
      exact_mod_cast Nat.pow_sub_le_descFactorial u b
    have h2 : (u : ℝ) / 2 ≤ ((u + 1 - b : ℕ) : ℝ) := by
      have h3 : u ≤ 2 * (u + 1 - b) := by omega
      have h4 : (u : ℝ) ≤ 2 * ((u + 1 - b : ℕ) : ℝ) := by exact_mod_cast h3
      linarith
    have h5 : ((u : ℝ) / 2) ^ b ≤ (u.descFactorial b : ℝ) :=
      le_trans (pow_le_pow_left₀ (by positivity) h2 b) h1
    -- `u ≥ η n / 4`
    have h6 : (η * (n : ℝ) / 4) ^ (b - 1) ≤ (u : ℝ) ^ (b - 1) :=
      pow_le_pow_left₀ (by positivity) hu _
    rw [div_le_iff₀ (mul_pos hb0 hD0)]
    have h7 : 2 ^ b * (4 / η) ^ (b - 1) * ((n : ℝ) ^ (b - 1))⁻¹ * (η * (n : ℝ) / 4) ^ (b - 1) =
        2 ^ b := by
      rw [div_pow, div_pow, mul_pow]
      field_simp
    have h8 : (0 : ℝ) ≤ 2 ^ b * (4 / η) ^ (b - 1) * ((n : ℝ) ^ (b - 1))⁻¹ := by positivity
    have h9 : (2 : ℝ) ^ b * ((u : ℝ) / 2) ^ b = (u : ℝ) ^ b := by
      rw [← mul_pow]
      congr 1
      field_simp
    have h10 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    calc (u : ℝ) = 2 ^ b * (u : ℝ) / 2 ^ b := by field_simp
      _ = 2 ^ b * (4 / η) ^ (b - 1) * ((n : ℝ) ^ (b - 1))⁻¹ * (η * (n : ℝ) / 4) ^ (b - 1) *
            (u : ℝ) / 2 ^ b := by rw [h7]
      _ ≤ 2 ^ b * (4 / η) ^ (b - 1) * ((n : ℝ) ^ (b - 1))⁻¹ * (u : ℝ) ^ (b - 1) *
            (u : ℝ) / 2 ^ b := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hu0.le
          exact mul_le_mul_of_nonneg_left h6 h8
      _ = 2 ^ b * (4 / η) ^ (b - 1) * ((n : ℝ) ^ (b - 1))⁻¹ * ((u : ℝ) ^ b / 2 ^ b) := by
          rw [hupow]
          ring
      _ = 2 ^ b * (4 / η) ^ (b - 1) * ((n : ℝ) ^ (b - 1))⁻¹ * ((u : ℝ) / 2) ^ b := by
          rw [div_pow (u : ℝ) 2 b]
      _ ≤ 2 ^ b * (4 / η) ^ (b - 1) * ((n : ℝ) ^ (b - 1))⁻¹ * (u.descFactorial b : ℝ) :=
          mul_le_mul_of_nonneg_left h5 h8
      _ ≤ 2 ^ b * (4 / η) ^ (b - 1) * ((n : ℝ) ^ (b - 1))⁻¹ *
            ((b : ℝ) * (u.descFactorial b : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ h8
          nlinarith

/-! ## Sufficiently large `n` -/

/-- `T^{7/8} = o(T)`: the error term of (R1). -/
lemma rpow_seven_eighths_le {T ϑ : ℝ} (hϑ : 0 < ϑ) (hT : (1 / ϑ) ^ 8 ≤ T) :
    T ^ (7 / 8 : ℝ) ≤ ϑ * T := by
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : T ^ (7 / 8 : ℝ) * T ^ (1 / 8 : ℝ) = T := by
    rw [← Real.rpow_add hT0]
    norm_num
  have h2 : 1 / ϑ ≤ T ^ (1 / 8 : ℝ) := by
    have h3 : ((1 / ϑ) ^ 8) ^ (1 / 8 : ℝ) ≤ T ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h4 : ((1 / ϑ) ^ 8) ^ (1 / 8 : ℝ) = 1 / ϑ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [h4] at h3
  have h5 : 0 ≤ T ^ (7 / 8 : ℝ) := Real.rpow_nonneg hT0.le _
  calc T ^ (7 / 8 : ℝ) = ϑ * (T ^ (7 / 8 : ℝ) * (1 / ϑ)) := by field_simp
    _ ≤ ϑ * (T ^ (7 / 8 : ℝ) * T ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h5) hϑ.le
    _ = ϑ * T := by rw [h1]

/-- The conditions on `n` which hold for all sufficiently large `n`: `n ≥ N₁`,
`log² n ≥ K`, and `log² n + 1 ≤ θ n`. -/
lemma eventually_params (θ : ℝ) (hθ : 0 < θ) (N₁ : ℕ) (K : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      N₁ ≤ n ∧ K ≤ Real.log n ^ 2 ∧ Real.log n ^ 2 + 1 ≤ θ * (n : ℝ) := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, N₁ ≤ n := Filter.eventually_ge_atTop N₁
  have ht : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, K ≤ Real.log n ^ 2 := by
    filter_upwards [ht.eventually_ge_atTop (max 1 K)] with n hn
    have h3 : 1 ≤ Real.log n := le_trans (le_max_left _ _) hn
    have h4 : K ≤ Real.log n := le_trans (le_max_right _ _) hn
    nlinarith
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, Real.log n ^ 2 + 1 ≤ θ * (n : ℝ) := by
    have ht2 := (Real.tendsto_pow_log_div_mul_add_atTop (θ / 2) 0 2 (by positivity)).comp
      tendsto_natCast_atTop_atTop
    have h4 := ht2.eventually (gt_mem_nhds (zero_lt_one' ℝ))
    filter_upwards [h4, Filter.eventually_ge_atTop ⌈2 / θ⌉₊] with n hn hn2
    have h5 : 2 / θ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn2)
    have h6 : 2 ≤ θ * (n : ℝ) := by
      rw [div_le_iff₀ hθ] at h5
      linarith
    have h7 : (0 : ℝ) < θ / 2 * (n : ℝ) + 0 := by linarith
    have h8 : Real.log (n : ℝ) ^ 2 / (θ / 2 * (n : ℝ) + 0) < 1 := hn
    rw [div_lt_one h7] at h8
    linarith
  exact Filter.eventually_atTop.1 (h1.and (h2.and h3))

/-! ## The estimates of Section 4, assembled

The three lemmas below collect, for the parameters `T`, `m`, `B = m^{k-1}` and `u` of Section 4,
the estimates which the proof of Lemma 3.1 uses: `B w_u = O(1)`, `B w_{n-u} = Θ(1)`,
`B u / \binom nk = Ω(1)` (`param_estimates`); equation (4.1) and "the sum of the probabilities
of the indices is less than `1`" (`assign_estimates`); and the bounds for the probabilities
`p_*` and `p_j` with which Lemma 2.1 is applied (`rho_bounds`). -/

/-- `\binom Nk / \binom nk \cdot w_N = N / \binom nk`. -/
lemma choose_div_mul_wN {k N n : ℕ} (hN : k ≤ N) (hn : k ≤ n) :
    (N.choose k : ℝ) / (n.choose k : ℝ) * wN k N = (N : ℝ) / (n.choose k : ℝ) := by
  have h1 : (0 : ℝ) < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hN
  have h2 : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hn
  unfold wN
  field_simp

/-- The estimates for `B = m^{k-1}` and `u`: `2b ≤ u`, `k + u ≤ n`, `B ≤ M/2`,
`B w_u ≤ K₁`, `β₀ ≤ B w_{n-u} ≤ K₁` and `2 W_{min} ≤ B u / \binom nk`. -/
lemma param_estimates {k b n M m u : ℕ} {η₁ c₁ β₀ Wmin K₁ : ℝ} (hk : 3 ≤ k) (hb : k + 2 ≤ b)
    (hη₁0 : 0 < η₁) (hη₁1 : η₁ ≤ 1) (hc₁0 : 0 < c₁)
    (hβ₀def : β₀ = (c₁ / 2) ^ (k - 1)) (hWmindef : Wmin = β₀ * η₁ / 8)
    (hK₁def : K₁ = (8 / η₁) ^ k)
    (hn2k : 2 * k ≤ n) (hb8 : 8 * (b : ℝ) ≤ η₁ * (n : ℝ))
    (hMn : (M : ℝ) * (n : ℝ) ≤ (n.choose k : ℝ))
    (hmpow : (m : ℝ) ^ (k - 1) ≤ η₁ * (M : ℝ) / 2) (hmlow : c₁ * (n : ℝ) / 2 ≤ (m : ℝ))
    (hu1 : (u : ℝ) ≤ η₁ * (n : ℝ) / 2) (hu2 : η₁ * (n : ℝ) / 4 ≤ (u : ℝ)) :
    (2 * b ≤ u ∧ k + u ≤ n) ∧
    (m : ℝ) ^ (k - 1) ≤ (M : ℝ) / 2 ∧
    (m : ℝ) ^ (k - 1) * wN k u ≤ K₁ ∧ (m : ℝ) ^ (k - 1) * wN k (n - u) ≤ K₁ ∧
    β₀ ≤ (m : ℝ) ^ (k - 1) * wN k (n - u) ∧
    2 * Wmin ≤ (m : ℝ) ^ (k - 1) * ((u : ℝ) / (n.choose k : ℝ)) := by
  have hnR0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkb : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : k ≤ b)
  have hηn : η₁ * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left hnR0.le hη₁1
  have hηn0 : 0 < η₁ * (n : ℝ) := mul_pos hη₁0 hnR0
  have h2bu : 2 * b ≤ u := by
    have h1 : ((2 * b : ℕ) : ℝ) ≤ (u : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h1
  have hkun : k + u ≤ n := by
    have h1 : ((k + u : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h1
  have hku : k ≤ u := by omega
  have hun : u ≤ n := by omega
  have hMR0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ (m : ℝ) ^ (k - 1) := pow_nonneg (Nat.cast_nonneg _) _
  have hBM2 : (m : ℝ) ^ (k - 1) ≤ (M : ℝ) / 2 := by
    linarith [mul_nonneg (sub_nonneg.2 hη₁1) hMR0]
  have hCn0 : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hBn : (m : ℝ) ^ (k - 1) * (n : ℝ) ≤ (n.choose k : ℝ) := by
    have h1 : (m : ℝ) ^ (k - 1) * (n : ℝ) ≤ (M : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hnR0.le
    linarith
  have hKeq : (1 / (η₁ / 8)) ^ k = K₁ := by rw [hK₁def, one_div_div]
  have hKu : (n.choose k : ℝ) ≤ K₁ * (u.choose k : ℝ) := by
    have h1 := choose_le_mul_choose (k := k) (n := n) (N := u) (x := η₁ / 8) (by linarith) (by
      have h2 : ((u + 1 - k : ℕ) : ℝ) = (u : ℝ) + 1 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [h2]
      linarith)
    rwa [hKeq] at h1
  have hKnu : (n.choose k : ℝ) ≤ K₁ * ((n - u).choose k : ℝ) := by
    have h1 := choose_le_mul_choose (k := k) (n := n) (N := n - u) (x := η₁ / 8)
      (by linarith) (by
      have h2 : ((n - u + 1 - k : ℕ) : ℝ) = (n : ℝ) - (u : ℝ) + 1 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, Nat.cast_sub hun]
      rw [h2]
      linarith)
    rwa [hKeq] at h1
  have hβ₀0 : 0 < β₀ := by rw [hβ₀def]; exact pow_pos (half_pos hc₁0) _
  have hWmin0 : 0 < Wmin := by
    rw [hWmindef]; exact div_pos (mul_pos hβ₀0 hη₁0) (by norm_num)
  have hβB : β₀ * (n : ℝ) ^ (k - 1) ≤ (m : ℝ) ^ (k - 1) := by
    rw [hβ₀def, ← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (half_pos hc₁0).le hnR0.le)
    linarith
  refine ⟨⟨h2bu, hkun⟩, hBM2, mul_wN_le hB0 hku hun hBn hKu,
    mul_wN_le hB0 (by omega) (Nat.sub_le _ _) hBn hKnu,
    le_mul_wN hβ₀0.le (by omega) (by omega) (Nat.sub_le _ _) hβB, ?_⟩
  rw [← mul_div_assoc, le_div_iff₀ hCn0]
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
  have h2 : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
    rw [← pow_succ]
    congr 1
    omega
  calc 2 * Wmin * (n.choose k : ℝ) ≤ 2 * Wmin * ((n : ℝ) ^ (k - 1) * (n : ℝ)) := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = β₀ * (n : ℝ) ^ (k - 1) * (η₁ * (n : ℝ) / 4) := by rw [hWmindef]; ring
    _ ≤ (m : ℝ) ^ (k - 1) * (u : ℝ) := mul_le_mul hβB hu2 (by linarith) hB0

/-- **Equation (4.1) and the sum of the probabilities.**  For a `k`-set `e`, let `a` be the
number of indices `j` with `e ⊆ I_j` and `a'` the number of indices `j` with `e ∩ I_j = ∅`; by
(R1), `a = (1 ± ϑ)T \binom uk/\binom nk` and `a' = (1 ± ϑ)T \binom{n-u}k/\binom nk`.  Then
the probability `1 - (p_* + a' p_j)` that `e` receives no index is at least `W_{min}`, and it
differs from `W(e) = (B/T) a w_u` by at most `ε₂`. -/
lemma assign_estimates {k n u M Bj T : ℕ} {B ξ ε ε₂ ϑ Wmin K₁ a a' pS pL : ℝ}
    (hn : 0 < n) (hTR0 : (0 : ℝ) < (T : ℝ)) (hB : B = (Bj : ℝ) * (T : ℝ))
    (hku : k ≤ u) (hkun : k + u ≤ n)
    (hξ0 : 0 ≤ ξ) (hξW : ξ ≤ Wmin / 2) (hξε : ξ ≤ ε₂ / 3) (hεε₂ : ε ≤ ε₂ / 8)
    (hKϑ1 : K₁ * ϑ ≤ Wmin / 6) (hKϑ2 : K₁ * ϑ ≤ ε₂ / 6)
    (hMn : (M : ℝ) * (n : ℝ) ≤ (n.choose k : ℝ))
    (hMn2 : (n.choose k : ℝ) - (M : ℝ) * (n : ℝ) ≤ 2 * ε * (n.choose k : ℝ))
    (hBM : B ≤ (M : ℝ))
    (h1u : B * wN k u ≤ K₁) (h1nu : B * wN k (n - u) ≤ K₁)
    (h2W : 2 * Wmin ≤ B * ((u : ℝ) / (n.choose k : ℝ)))
    (hpS : pS = (1 + ξ) * ((M : ℝ) - B) * wN k n)
    (hpL : pL = (1 + ξ) * (Bj : ℝ) * wN k (n - u))
    (ha : |a - (T : ℝ) * ((u.choose k : ℝ) / (n.choose k : ℝ))| ≤ ϑ * (T : ℝ))
    (ha' : |a' - (T : ℝ) * (((n - u).choose k : ℝ) / (n.choose k : ℝ))| ≤ ϑ * (T : ℝ))
    (ha'0 : 0 ≤ a') :
    Wmin ≤ 1 - (pS + a' * pL) ∧
    |(Bj : ℝ) * a * wN k u - (1 - (pS + a' * pL))| ≤ ε₂ := by
  have hun : u ≤ n := by omega
  have hnR0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hCn0 : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hρ₁ := choose_div_mul_wN hku (by omega : k ≤ n)
  have hρ₂ : ((n - u).choose k : ℝ) / (n.choose k : ℝ) * wN k (n - u) =
      ((n : ℝ) - (u : ℝ)) / (n.choose k : ℝ) := by
    rw [choose_div_mul_wN (by omega : k ≤ n - u) (by omega : k ≤ n), Nat.cast_sub hun]
  obtain ⟨hW1, hW2⟩ := main_estimate (Mr := (M : ℝ)) (nr := (n : ℝ)) hTR0
    (Nat.cast_nonneg Bj) hB hCn0 (wN_nonneg k u) (wN_nonneg k (n - u)) h1u h1nu hρ₁ hρ₂ ha ha'
  have hWlow := (abs_le.1 hW1).1
  have hS'0 : 0 ≤ ((M : ℝ) - B) * ((n : ℝ) / (n.choose k : ℝ)) +
      (Bj : ℝ) * a' * wN k (n - u) := by
    apply add_nonneg
    · exact mul_nonneg (by linarith) (div_nonneg hnR0.le hCn0.le)
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha'0) (wN_nonneg _ _)
  have hq1 : 1 - 2 * ε ≤ (M : ℝ) * (n : ℝ) / (n.choose k : ℝ) := by
    rw [le_div_iff₀ hCn0]
    linarith
  have hq2 : (M : ℝ) * (n : ℝ) / (n.choose k : ℝ) ≤ 1 := by
    rw [div_le_one hCn0]
    exact hMn
  obtain ⟨hπ1, hπ2⟩ := prob_estimates (ξ := ξ) (ε := ε) (Kϑ := K₁ * ϑ) (Wmin := Wmin)
    hξ0 hq1 hq2 (le_of_le_of_eq hW2 (by ring)) (by linarith) hS'0 (by linarith) hξW
  have hsumeq : pS + a' * pL =
      (1 + ξ) * (((M : ℝ) - B) * ((n : ℝ) / (n.choose k : ℝ)) +
        (Bj : ℝ) * a' * wN k (n - u)) := by
    rw [hpS, hpL]
    unfold wN
    ring
  rw [hsumeq]
  exact ⟨hπ1, hπ2.trans (by linarith)⟩

/-- **The probabilities `p_*` and `p_j`**: they lie in `[c_ρ/\log^2 n, 1]`, as Lemma 2.1
requires, and the leftovers `γ p_* n`, `γ p_j n` (for `T` indices `j`) of the packings and the
complement of `H` together have maximum codegree at most `ε₂ n`. -/
lemma rho_bounds {k n u M Bj T : ℕ} {B ξ γ ε ε₂ K₁ β₀ cρ pS pL a₀ : ℝ}
    (hn : 0 < n) (hkn : k ≤ n) (hTR0 : (0 : ℝ) < (T : ℝ)) (hB : B = (Bj : ℝ) * (T : ℝ))
    (hB0 : 0 ≤ B) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hε₂ : 0 ≤ ε₂)
    (hγ0 : 0 ≤ γ) (hγK : γ * (1 + 2 * K₁) ≤ ε₂ / 4) (hεε₂ : ε ≤ ε₂ / 8)
    (hcρ0 : 0 ≤ cρ) (hcρβ : cρ ≤ β₀ / 2) (hcρ4 : cρ ≤ 1 / 4)
    (hlog1 : 1 ≤ Real.log (n : ℝ) ^ 2) (hlogK₁ : 4 * K₁ ≤ Real.log (n : ℝ) ^ 2)
    (hlogT : Real.log (n : ℝ) ^ 2 ≤ (T : ℝ)) (hTle : (T : ℝ) ≤ Real.log (n : ℝ) ^ 2 + 1)
    (hMnlow : (n.choose k : ℝ) / 2 ≤ (M : ℝ) * (n : ℝ)) (hBM2 : B ≤ (M : ℝ) / 2)
    (h1nu : B * wN k (n - u) ≤ K₁) (h3nu : β₀ ≤ B * wN k (n - u))
    (hpS : pS = (1 + ξ) * ((M : ℝ) - B) * wN k n)
    (hpL : pL = (1 + ξ) * (Bj : ℝ) * wN k (n - u))
    (hsum : pS + a₀ * pL ≤ 1) (ha₀ : 0 ≤ a₀) :
    0 ≤ pS ∧ 0 ≤ pL ∧ pS ≤ 1 ∧ cρ / Real.log (n : ℝ) ^ 2 ≤ pS ∧ pL ≤ 1 ∧
      cρ / Real.log (n : ℝ) ^ 2 ≤ pL ∧
      γ * pS * (n : ℝ) + (T : ℝ) * (γ * pL * (n : ℝ)) + ε * (n : ℝ) ≤ ε₂ * (n : ℝ) := by
  have hnR0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hCn0 : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hL0 : (0 : ℝ) < Real.log (n : ℝ) ^ 2 := by linarith
  have hMR0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hMB0 : (0 : ℝ) ≤ (M : ℝ) - B := by linarith
  have hw0 : 0 ≤ wN k n := wN_nonneg _ _
  have hw1 : 0 ≤ wN k (n - u) := wN_nonneg _ _
  have hX0 : 0 ≤ ((M : ℝ) - B) * wN k n := mul_nonneg hMB0 hw0
  have hBw0 : 0 ≤ B * wN k (n - u) := mul_nonneg hB0 hw1
  have hpS0 : 0 ≤ pS := by
    rw [hpS]
    exact mul_nonneg (mul_nonneg (by linarith) hMB0) hw0
  have hpL0 : 0 ≤ pL := by
    rw [hpL]
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hw1
  have hpS1 : pS ≤ 1 := by
    have h1 := mul_nonneg ha₀ hpL0
    linarith
  have hquarter : (1 : ℝ) / 4 ≤ ((M : ℝ) - B) * wN k n := by
    unfold wN
    rw [← mul_div_assoc, le_div_iff₀ hCn0]
    linarith [mul_le_mul_of_nonneg_right hBM2 hnR0.le]
  have hpSlow : cρ / Real.log (n : ℝ) ^ 2 ≤ pS := by
    have h2 : ((M : ℝ) - B) * wN k n ≤ pS := by
      rw [hpS]
      linarith [mul_nonneg hξ0 hX0]
    have h4 : cρ / Real.log (n : ℝ) ^ 2 ≤ cρ := div_le_self hcρ0 hlog1
    linarith
  have hTpL : (T : ℝ) * pL = (1 + ξ) * (B * wN k (n - u)) := by
    rw [hpL, hB]
    ring
  have hTpL2 : (T : ℝ) * pL ≤ 2 * K₁ := by
    rw [hTpL]
    linarith [mul_le_mul_of_nonneg_right hξ1 hBw0]
  have hpL1 : pL ≤ 1 := by
    have h1 : (T : ℝ) * pL ≤ (T : ℝ) * 1 := by linarith
    exact le_of_mul_le_mul_left h1 hTR0
  have hpLlow : cρ / Real.log (n : ℝ) ^ 2 ≤ pL := by
    rw [div_le_iff₀ hL0]
    have h1 : β₀ ≤ (T : ℝ) * pL := by
      rw [hTpL]
      linarith [mul_nonneg hξ0 hBw0]
    have h3 : (T : ℝ) * pL ≤ 2 * Real.log (n : ℝ) ^ 2 * pL :=
      mul_le_mul_of_nonneg_right (by linarith) hpL0
    linarith
  refine ⟨hpS0, hpL0, hpS1, hpSlow, hpL1, hpLlow, ?_⟩
  have h1 : γ * pS * (n : ℝ) + (T : ℝ) * (γ * pL * (n : ℝ)) + ε * (n : ℝ) =
      (γ * (pS + (T : ℝ) * pL) + ε) * (n : ℝ) := by ring
  rw [h1]
  apply mul_le_mul_of_nonneg_right _ hnR0.le
  have h2 : γ * (pS + (T : ℝ) * pL) ≤ γ * (1 + 2 * K₁) :=
    mul_le_mul_of_nonneg_left (by linarith) hγ0
  linarith

end TCF.Section4
