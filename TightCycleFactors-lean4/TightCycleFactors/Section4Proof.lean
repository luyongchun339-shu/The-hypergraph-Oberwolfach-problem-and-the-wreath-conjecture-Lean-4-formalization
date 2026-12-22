/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section4Proof.lean`: Section 4 of the paper, "Proof of Lemma 3.1" — the proof.

The theorem `section4Construction_of_tools` derives the statement `Section4Construction` of
`Section4.lean` from the tools of Section 2:

* Lemma 2.1 (Packing), `Lemma_2_1`;
* Lemma 2.2 (Completion), `Design.Lemma_2_2`;
* Lemma 2.4(i) and Lemma 2.4(iii) (Concentration), `Lemma_2_4_i` and `Lemma_2_4_iii`.

Together with `lemma_3_1_of_construction` (`Section4.lean`), this is the complete proof of
Lemma 3.1 of Section 4 of the paper from these four statements (`lemma_3_1_of_tools`).  The file
Open.lean supplies these tools from Theorem 9.1 and Lemma 9.3.

The proof follows the text of Section 4:

1. the choice of the constants, of `T = ⌈log² n⌉`, `m`, `B = m^{k-1}` and `u`, of the chosen
   rows (`rows`) and of the reserved cycles (`Res`);
2. the sets `I_j` with (R1), (R2), (R3) (`exists_reserved_sets`, `Section4Random.lean`);
3. the estimates for `W(e)` and for the sum of the probabilities of the indices
   (`Section4Params.lean`);
4. the random assignment (`Section4Assign.lean`), to which Lemma 2.1 is applied with the
   `T + 1` triples and Lemma 2.2 with the design of Section 4, whose conditions (i), (ii), (iii)
   are verified in `Section4Conditions.lean`;
5. an outcome of the random assignment for which the packings exist and the conclusion of
   Lemma 2.2 holds (`construction_of_outcome`, `Section4Outcome.lean`).

The asymptotic notation of the paper is unwound with the following constants: `c₁` (`m ≥ c₁n/2`),
`Wmin` (`W(e) = Ω(1)`), `K₁` (`B w_u = O(1)` and `B w_{n-u} = O(1)`), `ϑ` (the error `o(T)` of
(R1) is at most `ϑ T`), `ξ` (the parameter of Lemma 2.1), `γ` (the conclusion `o(ρ n)` of
Lemma 2.1 is at most `γ ρ n`), and `ε₂` (the `o(1)` and `o(n)` of Lemma 2.2).

Two technical points in which the formal proof differs from the wording of the paper:

* The statement `Lemma_3_1` does not assume `η ≤ 1`.  The proof therefore uses
  `η₁ = min {η, 1}` in place of `η` in the definitions of `m` (the largest multiple of `T`
  with `m^{k-1} ≤ η₁ M/2`) and of `u = b ⌊η₁ n/(2b)⌋`.  For `η ≤ 1`, these are the parameters
  of the paper.
* "We fix an outcome of the random assignment": besides the two events of the paper (the
  packings exist; the conclusion of Lemma 2.2 holds), the outcome is also chosen outside the
  event of probability `0` that some `k`-set is assigned to an index `j` although it is not a
  subset of `V_j` (`FinProb.μ_support`).  In the paper, this is part of the definition of the
  random assignment.
-/
module

public import TightCycleFactors.Section4
public import TightCycleFactors.Section4Random
public import TightCycleFactors.Section4Params

@[expose] public section

set_option linter.unusedSectionVars false

open Finset MeasureTheory

namespace TCF.Section4

open Design FinProb

/-- **The random construction of Section 4** (`Section4Construction`), from Lemma 2.1,
Lemma 2.2, Lemma 2.4(i) and Lemma 2.4(iii). -/
theorem section4Construction_of_tools (h21 : Lemma_2_1) (h22 : Design.Lemma_2_2)
    (h24i : Lemma_2_4_i) (h24iii : Lemma_2_4_iii) : Section4Construction := by
  classical
  intro k hk b hb η hη
  have : NeZero b := ⟨by omega⟩
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  -- ## The constants
  obtain ⟨η₁, hη₁def⟩ : ∃ η₁ : ℝ, η₁ = min η 1 := ⟨_, rfl⟩
  have hη₁0 : 0 < η₁ := by rw [hη₁def]; exact lt_min hη one_pos
  have hη₁1 : η₁ ≤ 1 := by rw [hη₁def]; exact min_le_right _ _
  have hη₁η : η₁ ≤ η := by rw [hη₁def]; exact min_le_left _ _
  -- the constant `h` of Lemma 2.2
  obtain ⟨h, hh, H22⟩ := h22 k hk (T4 k b)
  -- (R2) and (R3) for the numbers of labels and pairs which occur in condition (i)
  obtain ⟨cR, hcR, hcR1, n₀R, HR⟩ := exists_reserved_sets h24i h24iii k
    (max (h ^ (k - 1)) (b * (h * h ^ (k - 1))))
    (lt_of_lt_of_le (pow_pos hh _) (le_max_left _ _)) (η₁ / 4) (by linarith)
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁ : ℝ, c₁ = min 1 (η₁ / (2 ^ (k + 2) * (k.factorial : ℝ))) :=
    ⟨_, rfl⟩
  have hfac : (0 : ℝ) < 2 ^ (k + 2) * (k.factorial : ℝ) := by positivity
  have hc₁0 : 0 < c₁ := by rw [hc₁def]; exact lt_min one_pos (div_pos hη₁0 hfac)
  have hc₁1 : c₁ ≤ 1 := by rw [hc₁def]; exact min_le_left _ _
  have hc₁η : c₁ ≤ η₁ / (2 ^ (k + 2) * (k.factorial : ℝ)) := by
    rw [hc₁def]; exact min_le_right _ _
  obtain ⟨β₀, hβ₀def⟩ : ∃ β₀ : ℝ, β₀ = (c₁ / 2) ^ (k - 1) := ⟨_, rfl⟩
  have hβ₀0 : 0 < β₀ := by rw [hβ₀def]; exact pow_pos (half_pos hc₁0) _
  obtain ⟨Wmin, hWmindef⟩ : ∃ Wmin : ℝ, Wmin = β₀ * η₁ / 8 := ⟨_, rfl⟩
  have hWmin0 : 0 < Wmin := by
    rw [hWmindef]; exact div_pos (mul_pos hβ₀0 hη₁0) (by norm_num)
  obtain ⟨K₁, hK₁def⟩ : ∃ K₁ : ℝ, K₁ = (8 / η₁) ^ k := ⟨_, rfl⟩
  have hK₁0 : 0 < K₁ := by rw [hK₁def]; exact pow_pos (div_pos (by norm_num) hη₁0) _
  have hK₁ne : K₁ ≠ 0 := hK₁0.ne'
  -- Lemma 2.2
  obtain ⟨ε₂, hε₂, n₀₂, H22'⟩ := H22 (c₁ / 2) 1 Wmin (cR * c₁ / 4) (1 / (b : ℝ))
    (2 ^ b * (4 / η₁) ^ (b - 1)) 1 (half_pos hc₁0) hWmin0
    (div_pos (mul_pos hcR hc₁0) (by norm_num)) (one_div_pos.2 hb0) (1 / 4) (by norm_num)
  -- Lemma 2.1
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = min (1 / 4) (ε₂ / (4 * (1 + 2 * K₁))) := ⟨_, rfl⟩
  have h12K : (0 : ℝ) < 1 + 2 * K₁ := by linarith
  have h12Kne : (1 + 2 * K₁) ≠ 0 := h12K.ne'
  have hγ0 : 0 < γ := by
    rw [hγdef]; exact lt_min (by norm_num) (div_pos hε₂ (by linarith))
  have hγ4 : γ ≤ 1 / 4 := by rw [hγdef]; exact min_le_left _ _
  have hγK : γ * (1 + 2 * K₁) ≤ ε₂ / 4 := by
    have h1 : γ ≤ ε₂ / (4 * (1 + 2 * K₁)) := by rw [hγdef]; exact min_le_right _ _
    calc γ * (1 + 2 * K₁) ≤ ε₂ / (4 * (1 + 2 * K₁)) * (1 + 2 * K₁) :=
          mul_le_mul_of_nonneg_right h1 h12K.le
      _ = ε₂ / 4 := by field_simp
  obtain ⟨cρ, hcρdef⟩ : ∃ cρ : ℝ, cρ = min (β₀ / 2) (1 / 4) := ⟨_, rfl⟩
  have hcρ0 : 0 < cρ := by rw [hcρdef]; exact lt_min (half_pos hβ₀0) (by norm_num)
  have hcρβ : cρ ≤ β₀ / 2 := by rw [hcρdef]; exact min_le_left _ _
  have hcρ4 : cρ ≤ 1 / 4 := by rw [hcρdef]; exact min_le_right _ _
  obtain ⟨ξ₀, hξ₀, H21⟩ := h21 k hk (1 / 2) 1 3 cρ (by norm_num) hcρ0 γ hγ0
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℝ, ξ = min ξ₀ (min (Wmin / 2) (min (ε₂ / 3) 1)) := ⟨_, rfl⟩
  have hξ0 : 0 < ξ := by
    rw [hξdef]
    exact lt_min hξ₀ (lt_min (half_pos hWmin0) (lt_min (by linarith) one_pos))
  have hξξ₀ : ξ ≤ ξ₀ := by rw [hξdef]; exact min_le_left _ _
  have hξW : ξ ≤ Wmin / 2 := by
    rw [hξdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hξε : ξ ≤ ε₂ / 3 := by
    rw [hξdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξ1 : ξ ≤ 1 := by
    rw [hξdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ε₁, hε₁, n₀₁, H21'⟩ := H21 ξ hξ0 hξξ₀
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min ε₁ (min (ε₂ / 8) (1 / 4)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hεdef]; exact lt_min hε₁ (lt_min (by linarith) (by norm_num))
  have hεε₁ : ε ≤ ε₁ := by rw [hεdef]; exact min_le_left _ _
  have hεε₂ : ε ≤ ε₂ / 8 := by
    rw [hεdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ 1 / 4 := by
    rw [hεdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ϑ, hϑdef⟩ : ∃ ϑ : ℝ, ϑ = min (Wmin / (6 * K₁)) (ε₂ / (6 * K₁)) := ⟨_, rfl⟩
  have hϑ0 : 0 < ϑ := by
    rw [hϑdef]
    exact lt_min (div_pos hWmin0 (by linarith)) (div_pos hε₂ (by linarith))
  have hKϑ1 : K₁ * ϑ ≤ Wmin / 6 := by
    have h1 : ϑ ≤ Wmin / (6 * K₁) := by rw [hϑdef]; exact min_le_left _ _
    calc K₁ * ϑ ≤ K₁ * (Wmin / (6 * K₁)) := mul_le_mul_of_nonneg_left h1 hK₁0.le
      _ = Wmin / 6 := by field_simp
  have hKϑ2 : K₁ * ϑ ≤ ε₂ / 6 := by
    have h1 : ϑ ≤ ε₂ / (6 * K₁) := by rw [hϑdef]; exact min_le_right _ _
    calc K₁ * ϑ ≤ K₁ * (ε₂ / (6 * K₁)) := mul_le_mul_of_nonneg_left h1 hK₁0.le
      _ = ε₂ / 6 := by field_simp
  -- "for all sufficiently large `n`"
  obtain ⟨n₀e, He⟩ := eventually_params (c₁ / 4) (by linarith)
    (n₀R + n₀₁ + n₀₂ + 2 * k + 3 + ⌈8 * (b : ℝ) / η₁⌉₊ +
      ⌈4 * (((b + (k - 1)) * h : ℕ) : ℝ) / (cR * c₁)⌉₊)
    (max 1 (max ((1 / ϑ) ^ 8) (4 * K₁)))
  refine ⟨ε, hε0, n₀e, ?_⟩
  intro V _ _ hV ι _ hι H hH hreg hcodeg F hF
  have instι : DecidableEq ι := Classical.decEq ι
  obtain ⟨hnN₁, hlogK, hlogθ⟩ := He (Fintype.card V) hV
  have hn₀R : n₀R ≤ Fintype.card V := by omega
  have hn₀₁ : n₀₁ ≤ Fintype.card V := by omega
  have hn₀₂ : n₀₂ ≤ Fintype.card V := by omega
  have hn2k : 2 * k ≤ Fintype.card V := by omega
  have hn3 : 3 ≤ Fintype.card V := by omega
  have hceil1 : ⌈8 * (b : ℝ) / η₁⌉₊ ≤ Fintype.card V := by omega
  have hceil2 : ⌈4 * (((b + (k - 1)) * h : ℕ) : ℝ) / (cR * c₁)⌉₊ ≤ Fintype.card V := by omega
  have hnR0 : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V)
  have hb8 : 8 * (b : ℝ) ≤ η₁ * (Fintype.card V : ℝ) := by
    have h1 : 8 * (b : ℝ) / η₁ ≤ (Fintype.card V : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hceil1)
    rw [div_le_iff₀ hη₁0] at h1
    linarith only [h1]
  have hclones : (((b + (k - 1)) * h : ℕ) : ℝ) ≤ cR * c₁ * (Fintype.card V : ℝ) / 4 := by
    have h1 : 4 * (((b + (k - 1)) * h : ℕ) : ℝ) / (cR * c₁) ≤ (Fintype.card V : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hceil2)
    rw [div_le_iff₀ (mul_pos hcR hc₁0)] at h1
    linarith only [h1]
  have hηn : η₁ * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) :=
    mul_le_of_le_one_left hnR0.le hη₁1
  have hlog1 : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 2 := le_trans (le_max_left _ _) hlogK
  have hlogϑ : (1 / ϑ) ^ 8 ≤ Real.log (Fintype.card V : ℝ) ^ 2 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogK
  have hlogK₁ : 4 * K₁ ≤ Real.log (Fintype.card V : ℝ) ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogK
  have hlogT : Real.log (Fintype.card V : ℝ) ^ 2 ≤
      ((⌈Real.log (Fintype.card V : ℝ) ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hTle : ((⌈Real.log (Fintype.card V : ℝ) ^ 2⌉₊ : ℕ) : ℝ) ≤
      Real.log (Fintype.card V : ℝ) ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (le_trans zero_le_one hlog1)).le
  have hsection : ∀ (n M T : ℕ), n = Fintype.card V → M = Fintype.card ι →
      T = ⌈Real.log (Fintype.card V : ℝ) ^ 2⌉₊ →
      ∃ m u : ℕ, 0 < m ∧ b ∣ u ∧
        ∃ (rows : (Fin (k - 1) → Fin m) → ι) (I : (Fin (k - 1) → Fin m) → Finset V)
          (P : ι → Finset (Finset V)),
          Function.Injective rows ∧ (∀ r, (I r).card = u) ∧
          (∀ i, P i ⊆ H) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
          (∀ i, (∀ r, rows r ≠ i) → IsCopy (P i) (F i).edges) ∧
          (∀ r, IsPartialCopy k b u (F (rows r)) (I r) (P (rows r))) ∧
          ((T4 k b).IntegerSpan (cl4 V k b m) (host4 b I (H \ univ.biUnion P)) →
            (T4 k b).HasDecomposition (cl4 V k b m) (host4 b I (H \ univ.biUnion P))) := by
    intro n M T hndef hMdef hTdef
    rw [← hndef] at hn₀R hn₀₁ hn₀₂ hn2k hn3 hnR0 hb8 hclones hηn
    rw [← hndef] at hlog1 hlogϑ hlogK₁ hlogθ hcodeg hF
    rw [← hTdef, ← hndef] at hlogT hTle
    rw [← hMdef] at hreg hF
    -- ## The parameters `T`, `m`, `B`, `u`
    have hT1 : 1 ≤ T := by
      have h1 : (1 : ℝ) ≤ (T : ℝ) := hlog1.trans hlogT
      exact_mod_cast h1
    have : NeZero T := ⟨by omega⟩
    have hTR0 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hTc : (T : ℝ) ≤ c₁ / 4 * (n : ℝ) := hTle.trans hlogθ
    have hc₁n : 0 < c₁ * (n : ℝ) := mul_pos hc₁0 hnR0
    have hc₁n1 : c₁ * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left hnR0.le hc₁1
    have hTn : T ≤ n := by
      have h1 : (T : ℝ) ≤ (n : ℝ) := by linarith only [hTc, hc₁n1, hnR0]
      exact_mod_cast h1
    have hTϑ : (T : ℝ) ^ (7 / 8 : ℝ) ≤ ϑ * (T : ℝ) :=
      rpow_seven_eighths_le hϑ0 (hlogϑ.trans hlogT)
    have hbn : b ≤ n := by
      have h1 : (b : ℝ) ≤ (n : ℝ) := by linarith only [hb8, hηn, hb0]
      exact_mod_cast h1
    -- the number of rows
    obtain ⟨hMn, hMn2⟩ := edge_count_bounds (M := M) (by omega)
      (by rw [← hndef]; exact hn2k) H hH hreg ε (by rw [← hndef]; exact hcodeg)
    rw [← hndef] at hMn hMn2
    have hCn0 : (0 : ℝ) < (n.choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
    have hMR0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have hMnlow : (n.choose k : ℝ) / 2 ≤ (M : ℝ) * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hε4 hCn0.le
      linarith only [h1, hMn2]
    obtain ⟨m, hTm, hmpow, hmlow, hmn⟩ := exists_m (k := k) (T := T) (n := n) (by omega)
      (by omega) hc₁0 hc₁1 (by linarith only [hTc, hc₁n])
      (c₁_bound (M := M) (by omega) hn2k hη₁0.le hc₁η hMnlow)
    have hm0 : 0 < m := by
      have h1 : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by linarith only [hc₁n]) hmlow
      exact_mod_cast h1
    obtain ⟨hu1, hu2⟩ := u_bounds (b := b) (n := n) (by omega) hη₁0
      (by rw [div_le_iff₀ hη₁0]; linarith only [hb8, hb0])
    obtain ⟨u, hudef⟩ : ∃ u : ℕ, u = b * ⌊η₁ * (n : ℝ) / (2 * (b : ℝ))⌋₊ := ⟨_, rfl⟩
    rw [← hudef] at hu1 hu2
    have hub : b ∣ u := ⟨_, hudef⟩
    obtain ⟨⟨h2bu, hkun⟩, hBM2, h1u, h1nu, h3nu, h2W⟩ := param_estimates hk hb hη₁0 hη₁1 hc₁0
      hβ₀def hWmindef hK₁def hn2k hb8 hMn hmpow hmlow hu1 hu2
    have hun : u ≤ n := by omega
    have hku : k ≤ u := by omega
    have hbu : b ≤ u := by omega
    -- ## The chosen rows and the reserved cycles
    have hB_le : m ^ (k - 1) ≤
        (univ.filter fun i => η * (n : ℝ) ≤ ((F i).vertsOnLength b : ℝ)).card := by
      have h1 : ((m ^ (k - 1) : ℕ) : ℝ) ≤
          ((univ.filter fun i => η * (n : ℝ) ≤ ((F i).vertsOnLength b : ℝ)).card : ℝ) := by
        rw [Nat.cast_pow]
        refine le_trans hmpow (le_trans ?_ hF)
        linarith only [mul_nonneg (sub_nonneg.2 hη₁η) hMR0, mul_nonneg hη₁0.le hMR0]
      exact_mod_cast h1
    obtain ⟨emb⟩ : Nonempty ((Fin (k - 1) → Fin m) ↪
        {i // i ∈ univ.filter fun i => η * (n : ℝ) ≤ ((F i).vertsOnLength b : ℝ)}) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
      exact hB_le
    obtain ⟨rows, hrowsdef⟩ : ∃ rows : (Fin (k - 1) → Fin m) → ι,
        rows = fun r => (emb r).1 := ⟨_, rfl⟩
    have hrows : Function.Injective rows := by
      intro r r' hrr'
      rw [hrowsdef] at hrr'
      exact emb.injective (Subtype.ext hrr')
    have hgood : ∀ r, η * (n : ℝ) ≤ ((F (rows r)).vertsOnLength b : ℝ) := by
      intro r
      rw [hrowsdef]
      exact (mem_filter.1 (emb r).2).2
    have hres : ∀ r, ∃ Res : Finset (Fin (F (rows r)).numCycles),
        Res.card * b = u ∧ ∀ ρ ∈ Res, (F (rows r)).len ρ = b := by
      intro r
      have h1 := hgood r
      rw [(F (rows r)).vertsOnLength_eq b] at h1
      have h2 : u ≤ b * (univ.filter fun i => (F (rows r)).len i = b).card := by
        have h3 : (u : ℝ) ≤
            ((b * (univ.filter fun i => (F (rows r)).len i = b).card : ℕ) : ℝ) := by
          refine le_trans ?_ h1
          linarith only [hu1, mul_nonneg (sub_nonneg.2 hη₁η) hnR0.le,
            mul_nonneg hη₁0.le hnR0.le]
        exact_mod_cast h3
      rw [hudef] at h2
      have h3 := Nat.le_of_mul_le_mul_left h2 (by omega : 0 < b)
      obtain ⟨Res, hRsub, hRcard⟩ := exists_subset_card_eq h3
      refine ⟨Res, ?_, fun ρ hρ => (mem_filter.1 (hRsub hρ)).2⟩
      rw [hRcard, hudef, mul_comm]
    choose Res hRes hlen using hres
    -- ## The sets `I_j`
    obtain ⟨I, hIcard, hR1a, hR1b, hR2, hR3⟩ := HR V (by rw [← hndef]; exact hn₀R) T u
      (by rw [← hndef]; exact hlogT) (by rw [← hndef]; exact hTn) hku
      (by rw [← hndef]; exact hkun) (by rw [← hndef]; linarith only [hu2])
      (by rw [← hndef]; linarith only [hu1, hηn, hnR0])
    rw [← hndef] at hR1a hR1b hR2
    -- ## The factors `F'_r`
    have hcardW : ∀ j : ZMod T, Fintype.card {v // v ∉ I j} = n - u := by
      intro j
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hIcard j, hndef]
    have hsub : ∀ (j : ZMod T) (r : Fin (k - 1) → Fin m),
        ∃ (F' : TightCycleFactor k {v // v ∉ I j}) (g : V → {v // v ∉ I j}),
          Set.InjOn g {v | (F (rows r)).cycleIndex v ∉ Res r} ∧
          F'.edges = ((Res r)ᶜ.biUnion fun ρ => cycEdges k ((F (rows r)).cyc ρ)).image
            (Finset.image g) := by
      intro j r
      apply exists_subfactor
      · rw [← Fintype.card_pos_iff, hcardW j]
        omega
      · rw [hcardW j, sum_congr rfl (hlen r), sum_const, smul_eq_mul, hRes r, ← hndef]
        omega
    choose subF g hg hsubF using hsub
    -- ## The numbers of rows
    obtain ⟨Bj, hBjdef⟩ : ∃ Bj : ℕ, Bj = m ^ (k - 2) * (m / T) := ⟨_, rfl⟩
    have hBjT : Bj * T = m ^ (k - 1) := by
      rw [hBjdef, mul_assoc, Nat.div_mul_cancel hTm, ← pow_succ]
      congr 1
      omega
    have hcardL : ∀ j : ZMod T,
        Fintype.card {r : Fin (k - 1) → Fin m // label T r = j} = Bj := by
      intro j
      rw [Fintype.card_subtype, hBjdef]
      exact card_label_eq (by omega) hTm j
    obtain ⟨Ms, hMsdef⟩ : ∃ Ms : ℕ, Ms = Fintype.card {i // ∀ r, rows r ≠ i} := ⟨_, rfl⟩
    have hcardS : Ms + m ^ (k - 1) = M := by
      have hmM : m ^ (k - 1) ≤ M := by
        rw [hMdef]
        exact hB_le.trans (card_le_univ _)
      rw [hMsdef, Fintype.card_subtype]
      have h1 : (univ.filter fun i => ∀ r, rows r ≠ i) = univ \ univ.image rows := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_image, not_exists, ne_eq]
      rw [h1, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hrows, card_univ,
        card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← hMdef]
      omega
    -- ## The probabilities
    obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (Bj : ℝ) * (T : ℝ) := ⟨_, rfl⟩
    have hBm : (m : ℝ) ^ (k - 1) = B := by
      have h1 : ((Bj * T : ℕ) : ℝ) = ((m ^ (k - 1) : ℕ) : ℝ) := by rw [hBjT]
      push_cast at h1
      rw [hBdef]
      linarith only [h1]
    rw [hBm] at hBM2 h1u h1nu h3nu h2W
    have hB0 : 0 ≤ B := by
      rw [hBdef]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hMsR : (Ms : ℝ) = (M : ℝ) - B := by
      have h1 : ((Ms + m ^ (k - 1) : ℕ) : ℝ) = (M : ℝ) := by rw [hcardS]
      push_cast at h1
      rw [hBm] at h1
      linarith only [h1]
    obtain ⟨pS, hpSdef⟩ : ∃ pS : ℝ, pS = (1 + ξ) * (Ms : ℝ) * wN k n := ⟨_, rfl⟩
    obtain ⟨pL, hpLdef⟩ : ∃ pL : ℝ, pL = (1 + ξ) * (Bj : ℝ) * wN k (n - u) := ⟨_, rfl⟩
    have hpS' : pS = (1 + ξ) * ((M : ℝ) - B) * wN k n := by rw [hpSdef, hMsR]
    -- equation (4.1), and "this sum is less than `1` when `n` is large"
    have hest : ∀ e : Finset V, e.card = k →
        Wmin ≤ 1 - (pS + ((univ.filter fun j : ZMod T => Disjoint e (I j)).card : ℝ) * pL) ∧
        |(Bj : ℝ) * ((univ.filter fun x : ZMod T => e ⊆ I x).card : ℝ) * wN k u -
          (1 - (pS + ((univ.filter fun j : ZMod T => Disjoint e (I j)).card : ℝ) * pL))| ≤
            ε₂ := fun e he =>
      assign_estimates (by omega : 0 < n) hTR0 hBdef hku hkun hξ0.le hξW hξε hεε₂ hKϑ1 hKϑ2
        hMn hMn2 (by linarith only [hBM2, hMR0]) h1u h1nu h2W hpS' hpLdef
        ((hR1a e he).trans hTϑ) ((hR1b e he).trans hTϑ) (Nat.cast_nonneg _)
    have hsum : ∀ e : Finset V, e.card = k →
        pS + ((univ.filter fun j : ZMod T => Disjoint e (I j)).card : ℝ) * pL ≤ 1 := by
      intro e he
      linarith only [(hest e he).1, hWmin0]
    -- the bounds for `p_*` and `p_j`
    obtain ⟨e₀, he₀⟩ := exists_finset_card_eq (V := V) (m := k) (by omega)
    obtain ⟨hpS0, hpL0, hpS1, hpSlow, hpL1, hpLlow, hβ⟩ := rho_bounds (γ := γ) (ε := ε)
      (ε₂ := ε₂) (K₁ := K₁) (β₀ := β₀) (cρ := cρ) (by omega : 0 < n) (by omega : k ≤ n) hTR0
      hBdef hB0 hξ0.le hξ1 hε₂.le hγ0.le hγK hεε₂ hcρ0.le hcρβ hcρ4 hlog1 hlogK₁ hlogT hTle
      hMnlow hBM2 h1nu h3nu hpS' hpLdef (hsum e₀ he₀) (Nat.cast_nonneg _)
    -- ## The random assignment
    set q := asgDist k I pS pL hpS0 hpL0 hsum with hqdef
    have hqnone : ∀ e : Finset V, e.card = k → (q e).p none =
        1 - (pS + ((univ.filter fun j : ZMod T => Disjoint e (I j)).card : ℝ) * pL) :=
      fun e he => asgDist_none I pS pL hpS0 hpL0 hsum e he
    -- ## Lemma 2.2 for the design of Section 4
    have hRHS := randomHostSetting_T4 (k := k) (b := b) (m := m) (by omega) (by omega)
      (by rw [← hndef]; exact hbn) (Irow I) (fun e => (q e).p none) (c₁ / 2) 1 Wmin
      (by linarith only [hc₁1]) le_rfl (by rw [← hndef]; linarith only [hmlow])
      (by rw [← hndef, one_mul]; exact_mod_cast hmn)
      (fun e he => by rw [hqnone e he]; exact (hest e he).1)
      (fun e he => by
        rw [hqnone e he]
        have h2 : (0 : ℝ) ≤ ((univ.filter fun j : ZMod T => Disjoint e (I j)).card : ℝ) * pL :=
          mul_nonneg (Nat.cast_nonneg _) hpL0
        linarith only [h2, hpS0])
    have hIRS := isRandomSelection_sel4 (k := k) (b := b) (m := m) (by omega) (by omega)
      (by rw [← hndef]; exact hbn) hm0 q
    have hAE := auxExtension_T4 (k := k) (b := b) hTm hm0
      (Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card V)) h cR (cR * c₁ / 4) I
      (fun J hJ => by
        have h1 := hR2 J (hJ.trans (le_max_left _ _))
        rw [← hndef]
        exact h1)
      (fun Q hQ => hR3 Q (hQ.trans (le_max_right _ _)))
      (by
        rw [← hndef]
        linarith only [hclones, mul_le_mul_of_nonneg_left hc₁n1 hcR.le,
          mul_nonneg hcR.le hc₁n.le])
      (by
        rw [← hndef]
        linarith only [hclones, mul_le_mul_of_nonneg_left hmlow hcR.le])
    have hDI := decodeInjective_T4 (V := V) (k := k) (b := b) (m := m) h
    have hWC := weightCondition_T4 (k := k) (b := b) (m := m) (by omega) (by omega) hbu hTm I
      hIcard ε₂ (1 / (b : ℝ)) (2 ^ b * (4 / η₁) ^ (b - 1)) hε₂.le (fun e => (q e).p none)
      (fun τ => by
        rw [zpow_T4 (by omega) (by omega) _ τ, ← hndef]
        exact wt4_bounds (by omega) h2bu hun hη₁0 hu2)
      (fun e he => by
        rw [hqnone e he, ← hBjdef, Nat.cast_mul]
        exact (hest e he).2)
    have H22'' := @H22' (Fintype.card V) (by rw [← hndef]; exact hn₀₂) (U4 V k m) _ _
      (cl4 V k b m) (univ.map Function.Embedding.inl) (host4 b (Irow I) ∅) (fun f => f.1)
      (fun f => (q (unInl f.1)).p none) (fun _ _ => wt4 b u)
      (FunΩ (Finset V) (Option (Option (ZMod T)))) ⊤ (μ q) _ sel4 hRHS hIRS hAE hDI hWC
    -- ## Lemma 2.1 for the `T + 1` packings
    let Tr : Option (ZMod T) → PackTriple k := fun i =>
      match i with
      | none => { W := V, G := H, J := {i // ∀ r, rows r ≠ i}, F := fun i => F i.1, ρ := pS }
      | some j => { W := {v // v ∉ I j}, G := GL H I j,
                    J := {r : Fin (k - 1) → Fin m // label T r = j},
                    F := fun r => subF j r.1, ρ := pL }
    let X : (i : Option (ZMod T)) → FunΩ (Finset V) (Option (Option (ZMod T))) →
        Finset (Finset (Tr i).W) := fun i =>
      match i with
      | none => XS H
      | some j => XL H I j
    have hcardι : (Fintype.card (Option (ZMod T)) : ℝ) ≤ 3 * Real.log (n : ℝ) ^ 2 := by
      rw [Fintype.card_option, ZMod.card]
      push_cast
      linarith only [hTle, hlog1]
    have hTr1 : ∀ i, IsKGraph k (Tr i).G ∧ (1 / 2 : ℝ) * (n : ℝ) ≤ ((Tr i).N : ℝ) ∧
        ((Tr i).N : ℝ) ≤ 1 * (n : ℝ) ∧
        (maxCodegree k (kCompl k (Tr i).G) : ℝ) ≤ ε₁ * (n : ℝ) := by
      intro i
      cases i with
      | none =>
        refine ⟨hH, ?_, ?_, ?_⟩
        · show (1 / 2 : ℝ) * (n : ℝ) ≤ ((Fintype.card V : ℕ) : ℝ)
          rw [← hndef]
          linarith only [hnR0]
        · show ((Fintype.card V : ℕ) : ℝ) ≤ 1 * (n : ℝ)
          rw [← hndef, one_mul]
        · exact hcodeg.trans (mul_le_mul_of_nonneg_right hεε₁ hnR0.le)
      | some j =>
        refine ⟨isKGraph_GL hH I j, ?_, ?_, ?_⟩
        · show (1 / 2 : ℝ) * (n : ℝ) ≤ ((Fintype.card {v // v ∉ I j} : ℕ) : ℝ)
          rw [hcardW j, Nat.cast_sub hun]
          linarith only [hu1, hηn]
        · show ((Fintype.card {v // v ∉ I j} : ℕ) : ℝ) ≤ 1 * (n : ℝ)
          rw [hcardW j, Nat.cast_sub hun]
          linarith only [Nat.cast_nonneg (α := ℝ) u]
        · refine le_trans (Nat.cast_le.2 (maxCodegree_kCompl_GL_le H I j)) ?_
          exact hcodeg.trans (mul_le_mul_of_nonneg_right hεε₁ hnR0.le)
    have hTr2 : ∀ i, (Tr i).ρ = (1 + ξ) * ((Tr i).m : ℝ) * wN k (Tr i).N ∧
        cρ / Real.log (n : ℝ) ^ 2 ≤ (Tr i).ρ ∧ (Tr i).ρ ≤ 1 := by
      intro i
      cases i with
      | none =>
        refine ⟨?_, hpSlow, hpS1⟩
        show pS = (1 + ξ) * ((Fintype.card {i // ∀ r, rows r ≠ i} : ℕ) : ℝ) *
          wN k (Fintype.card V)
        rw [← hMsdef, ← hndef]
        exact hpSdef
      | some j =>
        refine ⟨?_, hpLlow, hpL1⟩
        show pL = (1 + ξ) *
          ((Fintype.card {r : Fin (k - 1) → Fin m // label T r = j} : ℕ) : ℝ) *
          wN k (Fintype.card {v // v ∉ I j})
        rw [hcardL j, hcardW j]
        exact hpLdef
    have hX : ∀ i, @IsRandomSubgraph (FunΩ (Finset V) (Option (Option (ZMod T)))) ⊤ (μ q)
        (Tr i).W (Tr i).G (Tr i).ρ (X i) := by
      intro i
      cases i with
      | none => exact isRandomSubgraph_XS hH I pS pL hpS0 hpL0 hsum
      | some j => exact isRandomSubgraph_XL hH I pS pL hpS0 hpL0 hsum j
    have H21'' := @H21' n hn₀₁ (Option (ZMod T)) _ Tr hcardι hTr1 hTr2
      (FunΩ (Finset V) (Option (Option (ZMod T)))) ⊤ (μ q) _ X hX
    -- ## "We fix an outcome of the random assignment for which these packings exist and for
    -- which the conclusion of Lemma 2.2 holds."
    have hsupp := μ_support q
    have hlt : (0 : ENNReal) + ENNReal.ofReal γ + ENNReal.ofReal (1 / 4) < 1 := by
      rw [zero_add, ← ENNReal.ofReal_add hγ0.le (by norm_num)]
      exact ENNReal.ofReal_lt_one.2 (by linarith only [hγ4])
    obtain ⟨ω, hω⟩ := exists_notMem_of_measure_lt_one (μ q) (_ ∪ _ ∪ _)
      (lt_of_le_of_lt (le_trans (measure_union_le _ _) (add_le_add
        (le_trans (measure_union_le _ _) (add_le_add (le_of_eq hsupp) H21'')) H22'')) hlt)
    have hωA : ∀ e, (q e).p (ω e) ≠ 0 := not_not.1 (fun hc => hω (Or.inl (Or.inl hc)))
    have hωB : ∀ i, ∃ P : (Tr i).J → Finset (Finset (Tr i).W),
        IsPacking (X i ω) (fun j => ((Tr i).F j).edges) P ∧
        (maxCodegree k (X i ω \ univ.biUnion P) : ℝ) ≤ γ * (Tr i).ρ * (n : ℝ) :=
      not_not.1 (fun hc => hω (Or.inl (Or.inr hc)))
    have hωC : ∀ H' : Finset ((T4 k b).CEdge (U4 V k m)),
        (T4 k b).Perturbed (cl4 V k b m) ε₂ (Fintype.card V)
          ((T4 k b).randomHost (cl4 V k b m) (host4 b (Irow (k := k) (m := m) I) ∅)
            (fun f => f.1) (sel4 ω)) H' →
        (T4 k b).IntegerSpan (cl4 V k b m) H' → (T4 k b).HasDecomposition (cl4 V k b m) H' :=
      not_not.1 (fun hc => hω (Or.inr hc))
    obtain ⟨Pstar, hPstar, hLS⟩ := hωB none
    have hωBj := fun j : ZMod T => hωB (some j)
    choose Pk hPk hLL using hωBj
    have hdisj : ∀ (e : Finset V) (j : ZMod T), e.card = k → ω e = some (some j) →
        Disjoint e (I j) := by
      intro e j he hωe
      by_contra hnd
      apply hωA e
      rw [hωe]
      show asgP k I pS pL e (some j) = 0
      rw [asgP_some I pS pL e he j, ite_eq_right hnd]
    obtain ⟨P, hPH, hPdisj, hcopy, hpart, himp⟩ := construction_of_outcome (k := k) (b := b)
      (m := m) (T := T) (u := u) (by omega) (by omega) (by rw [← hndef]; exact hbn) hm0 H hH F
      I rows hrows Res hRes hlen subF g hg hsubF ω hdisj Pstar hPstar Pk hPk ε₂
      (γ * pS * (n : ℝ)) (γ * pL * (n : ℝ)) (ε * (n : ℝ)) hLS hLL
      (by rw [hndef]; rw [hndef] at hcodeg; exact hcodeg) (by rw [← hndef]; exact hβ) hωC
    exact ⟨m, u, hm0, hub, rows, Irow I, P, hrows, fun r => hIcard _, hPH, hPdisj, hcopy,
      hpart, himp⟩
  exact hsection (Fintype.card V) (Fintype.card ι) ⌈Real.log (Fintype.card V : ℝ) ^ 2⌉₊ rfl rfl
    rfl

/-- **Lemma 3.1, from the tools of Section 2**: Section 4 of the paper. -/
theorem lemma_3_1_of_tools (h21 : Lemma_2_1) (h22 : Design.Lemma_2_2) (h24i : Lemma_2_4_i)
    (h24iii : Lemma_2_4_iii) : Lemma_3_1 :=
  lemma_3_1_of_construction (section4Construction_of_tools h21 h22 h24i h24iii)

end TCF.Section4
