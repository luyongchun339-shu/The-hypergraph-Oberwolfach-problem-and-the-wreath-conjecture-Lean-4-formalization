/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section3.lean`: Section 3 of the paper, "Proof of Theorem 1.2".

The paper reduces Theorem 1.2 to Lemmas 3.1 and 3.2 by a compactness argument (a sequence of
counterexamples with `ε = 1/j`).  Here the same argument is carried out directly in
`ε`–`n₀` form: `theorem_1_2_of_lemmas` proves

    Lemma 3.1 ∧ Lemma 3.2 ⟹ Theorem 1.2

with no further assumptions.  The two cases of the proof are exactly the two cases of the
paper: either some fixed length `b ∈ [k+2, D]` carries at least `γ n M` vertices (then Lemma 3.1
applies), or the total number of cycles of length at least `k+2` is small (then Markov's
inequality and Lemma 3.2 apply).
-/
module

public import TightCycleFactors.Statements
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF

variable {V : Type*} [DecidableEq V]

/-- Averaging (used twice in the proof of Theorem 1.2): if `f i ≤ n` for all `i` and
`∑ i, f i ≥ c n M`, where `M` is the number of indices, then at least `(c/2) M` indices `i`
satisfy `f i ≥ (c/2) n`.

In the paper: "at least `γ M / 2` rows have at least `γ n / 2` such vertices, since each row
has only `n` vertices" and "by (1.2), at least `β M / 2` rows satisfy `h(F_i) ≥ β n / 2`". -/
lemma card_filter_ge_of_sum_ge {ι : Type*} [Fintype ι] (f : ι → ℝ) {n c : ℝ} (hn : 0 < n)
    (hc : 0 ≤ c) (hf : ∀ i, f i ≤ n)
    (hsum : c * n * (Fintype.card ι : ℝ) ≤ ∑ i, f i) :
    c / 2 * (Fintype.card ι : ℝ) ≤ ((univ.filter fun i => c / 2 * n ≤ f i).card : ℝ) := by
  classical
  set R := univ.filter fun i => c / 2 * n ≤ f i with hR
  have h1 : ∑ i, f i =
      ∑ i ∈ R, f i + ∑ i ∈ univ.filter (fun i => ¬ c / 2 * n ≤ f i), f i := by
    rw [hR, sum_filter_add_sum_filter_not]
  have h2 : ∑ i ∈ R, f i ≤ R.card * n := by
    have h := sum_le_card_nsmul R f n (fun i _ => hf i)
    rwa [nsmul_eq_mul] at h
  have h3 : ∑ i ∈ univ.filter (fun i => ¬ c / 2 * n ≤ f i), f i ≤
      (Fintype.card ι : ℝ) * (c / 2 * n) := by
    have h := sum_le_card_nsmul (univ.filter fun i => ¬ c / 2 * n ≤ f i) f (c / 2 * n)
      (fun i hi => le_of_lt (not_le.1 (mem_filter.1 hi).2))
    rw [nsmul_eq_mul] at h
    refine h.trans ?_
    have hcard : ((univ.filter fun i => ¬ c / 2 * n ≤ f i).card : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast card_le_univ _
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have h4 : c / 2 * (Fintype.card ι : ℝ) * n ≤ R.card * n := by nlinarith
  exact le_of_mul_le_mul_right h4 hn

namespace TightCycleFactor

variable {k : ℕ} (F : TightCycleFactor k V)

/-- The counting step in the proof of Theorem 1.2: "for any fixed integer `D ≥ k+2`, there are
[few] such cycles of length at most `D` and at most `n M / D` longer cycles".  For a single
factor: the number of cycles of length at least `k+2` is at most the number of vertices on
cycles of length in `[k+2, D]` plus `n / D`. -/
lemma mul_numCyclesGE_le [Fintype V] {D : ℕ} (hD : k + 2 ≤ D) :
    D * F.numCyclesGE (k + 2) ≤
      D * ∑ b ∈ Icc (k + 2) D, F.vertsOnLength b + Fintype.card V := by
  have hsplit : F.numCyclesGE (k + 2) =
      (univ.filter fun i => k + 2 ≤ F.len i ∧ F.len i ≤ D).card +
        (univ.filter fun i => D < F.len i).card := by
    unfold numCyclesGE
    rw [← card_union_of_disjoint]
    · congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_union]
      omega
    · rw [disjoint_filter]
      intro i _ h
      omega
  have h1 : (univ.filter fun i => k + 2 ≤ F.len i ∧ F.len i ≤ D).card ≤
      ∑ b ∈ Icc (k + 2) D, F.vertsOnLength b := by
    have h1' : (univ.filter fun i => k + 2 ≤ F.len i ∧ F.len i ≤ D).card =
        ∑ b ∈ Icc (k + 2) D, (univ.filter fun i => F.len i = b).card := by
      rw [card_eq_sum_card_fiberwise (f := F.len) (t := Icc (k + 2) D)]
      · apply sum_congr rfl
        intro b hb
        rw [mem_Icc] at hb
        congr 1
        ext i
        simp only [mem_filter, mem_univ, true_and]
        omega
      · intro i hi
        exact mem_Icc.2 (mem_filter.1 hi).2
    rw [h1']
    apply sum_le_sum
    intro b hb
    rw [mem_Icc] at hb
    rw [F.vertsOnLength_eq]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have h2 : D * (univ.filter fun i => D < F.len i).card ≤ Fintype.card V := by
    rw [← F.sum_len]
    calc D * (univ.filter fun i => D < F.len i).card
        = ∑ _i ∈ univ.filter (fun i => D < F.len i), D := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ univ.filter (fun i => D < F.len i), F.len i :=
          sum_le_sum fun i hi => le_of_lt (mem_filter.1 hi).2
      _ ≤ ∑ i, F.len i := sum_le_sum_of_subset (filter_subset _ _)
  rw [hsplit, mul_add]
  have h3 := Nat.mul_le_mul_left D h1
  omega

lemma numCyclesGE_cast_le [Fintype V] {D : ℕ} (hD : k + 2 ≤ D) :
    (F.numCyclesGE (k + 2) : ℝ) ≤
      ∑ b ∈ Icc (k + 2) D, (F.vertsOnLength b : ℝ) + (Fintype.card V : ℝ) / D := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have h := F.mul_numCyclesGE_le hD
  have h' : (D : ℝ) * F.numCyclesGE (k + 2) ≤
      D * ∑ b ∈ Icc (k + 2) D, (F.vertsOnLength b : ℝ) + Fintype.card V := by
    exact_mod_cast h
  have key : (F.numCyclesGE (k + 2) : ℝ) * D ≤
      (∑ b ∈ Icc (k + 2) D, (F.vertsOnLength b : ℝ) + (Fintype.card V : ℝ) / D) * D := by
    rw [add_mul, div_mul_cancel₀ _ hDpos.ne']
    nlinarith
  exact le_of_mul_le_mul_right key hDpos

end TightCycleFactor

lemma maxCodegree_cast_le [Fintype V] {k : ℕ} {x : ℝ} (hx : 0 ≤ x) {H : Finset (Finset V)}
    (h : ∀ S : Finset V, S.card = k - 1 → (degree H S : ℝ) ≤ x) :
    (maxCodegree k H : ℝ) ≤ x := by
  unfold maxCodegree
  rcases (powersetCard (k - 1) (univ : Finset V)).eq_empty_or_nonempty with h0 | hne
  · rw [h0, sup_empty]
    simpa using hx
  · obtain ⟨S, hS, hSeq⟩ := exists_mem_eq_sup _ hne (degree H)
    rw [hSeq]
    exact h S (mem_powersetCard.1 hS).2

/-- The passage from the minimum codegree condition of Theorem 1.2 to the setting of
Section 3: by (2.1), `δ_{k-1}(H) ≥ (1-ε) n` implies `Δ_{k-1}(\overline H) ≤ ε n`. -/
lemma maxCodegree_kCompl_le [Fintype V] {k : ℕ} (hk : 1 ≤ k) {H : Finset (Finset V)}
    (hH : IsKGraph k H) {ε : ℝ} (hε : 0 ≤ ε)
    (hcod : (1 - ε) * (Fintype.card V : ℝ) ≤ (minCodegree k H : ℝ)) :
    (maxCodegree k (kCompl k H) : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
  apply maxCodegree_cast_le (by positivity)
  intro S hS
  have h1 := degree_add_degree_kCompl hk hH hS
  have h2 : (minCodegree k H : ℝ) ≤ degree H S := by exact_mod_cast minCodegree_le H hS
  have h3 : degree H S + degree (kCompl k H) S ≤ Fintype.card V := by omega
  have h4 : (degree H S : ℝ) + degree (kCompl k H) S ≤ Fintype.card V := by exact_mod_cast h3
  nlinarith

/-- **Section 3: Theorem 1.2 follows from Lemmas 3.1 and 3.2.** -/
theorem theorem_1_2_of_lemmas (h31 : Lemma_3_1) (h32 : Lemma_3_2) : Theorem_1_2 := by
  intro k hk β hβ hβ1
  -- Lemma 3.2 with `η = β / 4`
  obtain ⟨ε₂, hε₂, n₂, H32⟩ := h32 k hk (β / 4) (by positivity)
  -- the threshold `D` for "long" cycles and the density `γ`
  set D : ℕ := max (k + 2) ⌈8 / (ε₂ * β)⌉₊ with hDdef
  have hD1 : k + 2 ≤ D := le_max_left _ _
  have hD2 : 8 / (ε₂ * β) ≤ (D : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (k + 2) ⌈8 / (ε₂ * β)⌉₊)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  set γ : ℝ := ε₂ * β / (8 * D) with hγdef
  have hγ : 0 < γ := by positivity
  -- Lemma 3.1 for every `b ∈ [k+2, D]`, with `η = γ / 2`
  have H31 := fun (b : ℕ) (hb : k + 2 ≤ b) => h31 k hk b hb (γ / 2) (by positivity)
  choose! ε₁ hε₁ n₁ H31 using H31
  have hne : (Icc (k + 2) D).Nonempty := ⟨k + 2, mem_Icc.2 ⟨le_rfl, hD1⟩⟩
  refine ⟨min ε₂ ((Icc (k + 2) D).inf' hne ε₁),
    lt_min hε₂ ((Finset.lt_inf'_iff hne).2 fun b hb => hε₁ b (mem_Icc.1 hb).1),
    max 1 (max n₂ ((Icc (k + 2) D).sup n₁)), ?_⟩
  intro V _ _ hn ι _ hM H hH hreg hcod F hF
  classical
  set ε : ℝ := min ε₂ ((Icc (k + 2) D).inf' hne ε₁) with hεdef
  have hεpos : 0 < ε :=
    lt_min hε₂ ((Finset.lt_inf'_iff hne).2 fun b hb => hε₁ b (mem_Icc.1 hb).1)
  have hn1 : 1 ≤ Fintype.card V := le_trans (le_max_left _ _) hn
  have hn2 : n₂ ≤ Fintype.card V :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn1
  have hMpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hM
  -- the setting of Section 3: `Δ_{k-1}(\overline H) ≤ ε n`
  have hΔ : (maxCodegree k (kCompl k H) : ℝ) ≤ ε * (Fintype.card V : ℝ) :=
    maxCodegree_kCompl_le (by omega) hH hεpos.le hcod
  by_cases hcase : ∃ b ∈ Icc (k + 2) D,
      γ * (Fintype.card V : ℝ) * (Fintype.card ι : ℝ) ≤ ∑ i, ((F i).vertsOnLength b : ℝ)
  · -- Case 1: some fixed length `b` carries at least `γ n M` vertices; apply Lemma 3.1.
    obtain ⟨b, hb, hsum⟩ := hcase
    have hb' := mem_Icc.1 hb
    have hεb : ε ≤ ε₁ b := (min_le_right _ _).trans (Finset.inf'_le _ hb)
    have hnb : n₁ b ≤ Fintype.card V :=
      le_trans (le_trans (le_trans (Finset.le_sup (f := n₁) hb) (le_max_right _ _))
        (le_max_right _ _)) hn
    have hrows := card_filter_ge_of_sum_ge (fun i => ((F i).vertsOnLength b : ℝ)) hnpos hγ.le
      (fun i => by exact_mod_cast (F i).vertsOnLength_le b) hsum
    exact H31 b hb'.1 V hnb ι hM H hH hreg
      (hΔ.trans (mul_le_mul_of_nonneg_right hεb hnpos.le)) F hrows
  · -- Case 2: every length `b ∈ [k+2, D]` carries fewer than `γ n M` vertices.
    push Not at hcase
    -- the total number of cycles of length at least `k+2` is at most `(ε₂ β / 4) n M`
    have hT : ∑ i, ((F i).numCyclesGE (k + 2) : ℝ) ≤
        ε₂ * β / 4 * ((Fintype.card V : ℝ) * (Fintype.card ι : ℝ)) := by
      have e1 : (D : ℝ) * (γ * (Fintype.card V : ℝ) * (Fintype.card ι : ℝ)) =
          ε₂ * β / 8 * ((Fintype.card V : ℝ) * (Fintype.card ι : ℝ)) := by
        rw [hγdef]
        field_simp
      have e2 : (Fintype.card V : ℝ) / D ≤ ε₂ * β / 8 * (Fintype.card V : ℝ) := by
        rw [div_le_iff₀ hDpos]
        have h8 : 1 ≤ ε₂ * β / 8 * D := by
          have h := hD2
          rw [div_le_iff₀ (by positivity)] at h
          linarith
        nlinarith
      have hcard : ((Icc (k + 2) D).card : ℝ) ≤ D := by
        have : (Icc (k + 2) D).card ≤ D := by
          rw [Nat.card_Icc]
          omega
        exact_mod_cast this
      calc ∑ i, ((F i).numCyclesGE (k + 2) : ℝ)
          ≤ ∑ i, (∑ b ∈ Icc (k + 2) D, ((F i).vertsOnLength b : ℝ) +
              (Fintype.card V : ℝ) / D) :=
            sum_le_sum fun i _ => (F i).numCyclesGE_cast_le hD1
        _ = ∑ b ∈ Icc (k + 2) D, ∑ i, ((F i).vertsOnLength b : ℝ) +
              (Fintype.card ι : ℝ) * ((Fintype.card V : ℝ) / D) := by
            rw [sum_add_distrib, sum_comm, sum_const, card_univ, nsmul_eq_mul]
        _ ≤ ∑ _b ∈ Icc (k + 2) D, γ * (Fintype.card V : ℝ) * (Fintype.card ι : ℝ) +
              (Fintype.card ι : ℝ) * ((Fintype.card V : ℝ) / D) := by
            have := sum_le_sum fun b hb => (hcase b hb).le
            linarith
        _ = ((Icc (k + 2) D).card : ℝ) * (γ * (Fintype.card V : ℝ) * (Fintype.card ι : ℝ)) +
              (Fintype.card ι : ℝ) * ((Fintype.card V : ℝ) / D) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * (γ * (Fintype.card V : ℝ) * (Fintype.card ι : ℝ)) +
              (Fintype.card ι : ℝ) * (ε₂ * β / 8 * (Fintype.card V : ℝ)) := by
            have hpos : 0 ≤ γ * (Fintype.card V : ℝ) * (Fintype.card ι : ℝ) := by positivity
            have i1 := mul_le_mul_of_nonneg_right hcard hpos
            have i2 := mul_le_mul_of_nonneg_left e2 hMpos.le
            linarith
        _ = ε₂ * β / 4 * ((Fintype.card V : ℝ) * (Fintype.card ι : ℝ)) := by
            rw [e1]
            ring
    -- Markov's inequality: few rows have more than `ε₂ n` cycles of length at least `k+2`
    set Bad := univ.filter fun i =>
      ε₂ * (Fintype.card V : ℝ) < ((F i).numCyclesGE (k + 2) : ℝ) with hBad
    have hBadcard : (Bad.card : ℝ) ≤ β / 4 * (Fintype.card ι : ℝ) := by
      have h1 : (Bad.card : ℝ) * (ε₂ * (Fintype.card V : ℝ)) ≤
          ∑ i ∈ Bad, ((F i).numCyclesGE (k + 2) : ℝ) := by
        have h := card_nsmul_le_sum Bad (fun i => ((F i).numCyclesGE (k + 2) : ℝ))
          (ε₂ * (Fintype.card V : ℝ)) (fun i hi => (mem_filter.1 hi).2.le)
        rwa [nsmul_eq_mul] at h
      have h2 : ∑ i ∈ Bad, ((F i).numCyclesGE (k + 2) : ℝ) ≤
          ∑ i, ((F i).numCyclesGE (k + 2) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by positivity
      have h3 : (Bad.card : ℝ) * (ε₂ * (Fintype.card V : ℝ)) ≤
          β / 4 * (Fintype.card ι : ℝ) * (ε₂ * (Fintype.card V : ℝ)) := by
        calc (Bad.card : ℝ) * (ε₂ * (Fintype.card V : ℝ))
            ≤ ε₂ * β / 4 * ((Fintype.card V : ℝ) * (Fintype.card ι : ℝ)) :=
              h1.trans (h2.trans hT)
          _ = β / 4 * (Fintype.card ι : ℝ) * (ε₂ * (Fintype.card V : ℝ)) := by ring
      exact le_of_mul_le_mul_right h3 (by positivity)
    -- by (1.2), many rows have `h(F_i) ≥ β n / 2`
    have hGood := card_filter_ge_of_sum_ge (fun i => ((F i).h : ℝ)) hnpos hβ.le
      (fun i => by exact_mod_cast (F i).h_le) hF
    -- hence many rows satisfy both conditions of Lemma 3.2
    have hsub : (univ.filter fun i => β / 2 * (Fintype.card V : ℝ) ≤ ((F i).h : ℝ)) ⊆
        (univ.filter fun i => β / 4 * (Fintype.card V : ℝ) ≤ ((F i).h : ℝ) ∧
          ((F i).numCyclesGE (k + 2) : ℝ) ≤ ε₂ * (Fintype.card V : ℝ)) ∪ Bad := by
      intro i hi
      rw [mem_filter] at hi
      rw [mem_union, mem_filter, hBad, mem_filter]
      by_cases hbad : ε₂ * (Fintype.card V : ℝ) < ((F i).numCyclesGE (k + 2) : ℝ)
      · exact Or.inr ⟨mem_univ _, hbad⟩
      · refine Or.inl ⟨mem_univ _, ?_, not_lt.1 hbad⟩
        have : β / 4 * (Fintype.card V : ℝ) ≤ β / 2 * (Fintype.card V : ℝ) := by
          have := mul_nonneg hβ.le hnpos.le
          linarith
        exact this.trans hi.2
    have hcardle := (card_le_card hsub).trans (card_union_le _ _)
    have hcardle' : ((univ.filter fun i =>
        β / 2 * (Fintype.card V : ℝ) ≤ ((F i).h : ℝ)).card : ℝ) ≤
        ((univ.filter fun i => β / 4 * (Fintype.card V : ℝ) ≤ ((F i).h : ℝ) ∧
          ((F i).numCyclesGE (k + 2) : ℝ) ≤ ε₂ * (Fintype.card V : ℝ)).card : ℝ) +
          (Bad.card : ℝ) := by
      exact_mod_cast hcardle
    have hrows : β / 4 * (Fintype.card ι : ℝ) ≤
        ((univ.filter fun i => β / 4 * (Fintype.card V : ℝ) ≤ ((F i).h : ℝ) ∧
          ((F i).numCyclesGE (k + 2) : ℝ) ≤ ε₂ * (Fintype.card V : ℝ)).card : ℝ) := by
      linarith
    exact H32 V hn2 ι hM H hH hreg
      (hΔ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnpos.le)) F hrows

end TCF
