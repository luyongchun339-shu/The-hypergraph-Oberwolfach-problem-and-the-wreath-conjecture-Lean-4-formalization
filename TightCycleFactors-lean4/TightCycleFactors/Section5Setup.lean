/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section5Setup.lean`: Section 5 of the paper, "Proof of Lemma 3.2" — the choices of
Stage 1 (the retained rows, the parameters `m` and `C`, the reserved rows) and the numbers
`d_i` of Stage 2 (equations (5.4)–(5.6)).

## The retained rows

The paper argues along a subsequence: "Pass to a further subsequence along which a median of the
ratios `a_i/n` converges to a limit `λ`.  If `λ > 0`, let `δ = λ/2`, retain the rows with
`a_i ≥ δn` and put `s_i = a_i` in these rows.  If `λ = 0`, retain the rows at or below the
median and put `s_i = 0` in these rows.  In either case, for all sufficiently large `n` we have
at least `ηM/2` retained rows, and `a_i - s_i = o(n)` uniformly over them."

According to the conventions on asymptotic notation of Section 2 (see `Statements.lean`), the
`ε`–`n₀` form of this paragraph is the following statement about a single list of factors
(`exists_retained`).  Let `δ₀ ≥ 0` be a threshold, and suppose that at least `ηM` rows `i`
satisfy `h(F_i) ≥ ηn` and have at most `εn` cycles of length at least `k+2`.  Then

* either at least half of these rows satisfy `a_i ≥ δ₀ n`; we retain these rows and put
  `s_i = a_i` (this is the case `λ > 0`, with `δ = δ₀`);
* or at least half of these rows satisfy `a_i < δ₀ n`; we retain these rows and put `s_i = 0`
  (this is the case `λ = 0`: here `a_i - s_i < δ₀ n`).

In both cases there are at least `ηM/2` retained rows, the number `ν_i` of the remaining cycles
is at most `(ε + δ₀) n`, and `h_i = n - (k+1) s_i ≥ ηn` (equation (5.1)).  In the proof of
Lemma 3.2 the threshold `δ₀` is chosen so small that the second case is covered by the
construction with `ν_i = o(n)`; the constants for the first case are chosen afterwards and may
depend on `δ₀`.

## The parameters

* `exists_m`: "let `m` be the largest power of two with `m ≤ n/(2J)`, so that `m > n/(4J)`";
* `card_compl_anchors`: the set `U` of the vertices outside the anchor classes has at least
  `n/2` vertices;
* `Cof`, `two_mul_card_rrow_le`, `le_Cof`: "`C` is the largest integer such that the total
  number `B = G (m/2)^{k-2} C` of pairs `(g, r)` is at most half the number of retained rows";
* `Cof_bounds`: "we have `C = Θ(n)` and `B = Ω(M₀)`";
* `exists_reserved`: "We choose `B` retained rows and assign them bijectively to the pairs
  `(g, r)`";
* `dOf`, `dOf_spec`, `le_dOf`, `dOf_bounds`: the number `d_i` of the words with `5J` letters
  and the equations (5.4), (5.5) and (5.6).
-/
module

public import TightCycleFactors.Section5Row
public import Mathlib.Data.Nat.Log

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-! ## The cycles of length `k+1` and the remaining cycles -/

/-- The set of the cycles of length `k+1` of a factor. -/
def shortCycles (F : TightCycleFactor k V) : Finset (Fin F.numCycles) :=
  univ.filter fun ρ => F.len ρ = k + 1

/-- `a_i`: "the number of cycles of length `k+1` in `F_i`". -/
def aOf (F : TightCycleFactor k V) : ℕ := (shortCycles F).card

lemma numRemaining_add_card (F : TightCycleFactor k V) (SA : Finset (Fin F.numCycles)) :
    numRemaining F SA + SA.card = F.numCycles := by
  unfold numRemaining
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin F.numCycles)))
    (fun ρ => ρ ∈ SA)
  rw [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin] at h1
  omega

/-- Equation (5.1): the remaining cycles "have `h_i = n - (k+1) s_i` … vertices in total". -/
lemma vertsRemaining_add (F : TightCycleFactor k V) (SA : Finset (Fin F.numCycles))
    (hSA : ∀ ρ ∈ SA, F.len ρ = k + 1) :
    vertsRemaining F SA + (k + 1) * SA.card = Fintype.card V := by
  rw [← F.sum_len]
  unfold vertsRemaining
  have h1 : ∑ ρ ∈ SA, F.len ρ = (k + 1) * SA.card := by
    rw [sum_congr rfl hSA, sum_const, smul_eq_mul, mul_comm]
  have h2 := sum_filter_add_sum_filter_not (univ : Finset (Fin F.numCycles))
    (fun ρ => ρ ∈ SA) F.len
  rw [filter_mem_eq_inter, univ_inter] at h2
  omega

/-- If all cycles of length `k+1` are set aside, then `h_i = h(F_i)`. -/
lemma vertsRemaining_shortCycles (F : TightCycleFactor k V) :
    vertsRemaining F (shortCycles F) = F.h := by
  unfold vertsRemaining TightCycleFactor.h
  rw [sum_filter]
  apply sum_congr rfl
  intro ρ _
  have h1 := F.le_len ρ
  unfold shortCycles
  by_cases h : F.len ρ = k + 1
  · have h2 : ¬ ρ ∉ univ.filter fun ρ : Fin F.numCycles => F.len ρ = k + 1 := by
      rw [not_not, mem_filter]
      exact ⟨mem_univ _, h⟩
    rw [ite_eq_right h2, ite_eq_right (by omega : ¬ k + 2 ≤ F.len ρ)]
  · have h2 : ρ ∉ univ.filter fun ρ : Fin F.numCycles => F.len ρ = k + 1 := by
      rw [mem_filter]
      exact fun h' => h h'.2
    rw [ite_eq_left h2, ite_eq_left (by omega : k + 2 ≤ F.len ρ)]

/-- If all cycles of length `k+1` are set aside, then the remaining cycles are the cycles of
length at least `k+2`. -/
lemma numRemaining_shortCycles (F : TightCycleFactor k V) :
    numRemaining F (shortCycles F) = F.numCyclesGE (k + 2) := by
  unfold numRemaining TightCycleFactor.numCyclesGE shortCycles
  congr 1
  ext ρ
  have h1 := F.le_len ρ
  simp only [mem_filter, mem_univ, true_and]
  omega

lemma numRemaining_empty (F : TightCycleFactor k V) : numRemaining F ∅ = F.numCycles := by
  have h1 := numRemaining_add_card F ∅
  rw [card_empty] at h1
  omega

lemma vertsRemaining_empty (F : TightCycleFactor k V) :
    vertsRemaining F ∅ = Fintype.card V := by
  have h1 := vertsRemaining_add F ∅ (fun ρ h => absurd h (notMem_empty ρ))
  rw [card_empty] at h1
  omega

lemma numCycles_eq (F : TightCycleFactor k V) :
    F.numCycles = aOf F + F.numCyclesGE (k + 2) := by
  have h1 := numRemaining_add_card F (shortCycles F)
  rw [numRemaining_shortCycles] at h1
  unfold aOf
  omega

/-! ## Stage 1: the retained rows -/

/-- **Stage 1: the retained rows** (see the header of this file for the correspondence with the
text of the paper).  The set `R` consists of the retained rows, and `SA i` is the set of the
`s_i` cycles of length `k+1` of the row `i` which are set aside for the design: "In each
retained row `i` we set aside `s_i` cycles of length `k+1` for the design.  The distinction
between the two cases ensures that either `s_i = 0` for every retained row or `s_i ≥ δn` for
every retained row …  The other cycles of `F_i` are the *remaining cycles* of row `i`.  …
their number `ν_i` is `o(n)`.  They have `h_i = n - (k+1) s_i ≥ ηn` vertices in total, since
`h_i` is either `h(F_i)` or `n`." -/
theorem exists_retained {ι : Type*} [Fintype ι] (F : ι → TightCycleFactor k V) (η ε δ₀ : ℝ)
    (hδ₀ : 0 ≤ δ₀)
    (hgood : η * (Fintype.card ι : ℝ) ≤ ((univ.filter fun i =>
      η * (Fintype.card V : ℝ) ≤ ((F i).h : ℝ) ∧
      ((F i).numCyclesGE (k + 2) : ℝ) ≤ ε * (Fintype.card V : ℝ)).card : ℝ)) :
    ∃ (R : Finset ι) (SA : (i : ι) → Finset (Fin (F i).numCycles)),
      η * (Fintype.card ι : ℝ) / 2 ≤ (R.card : ℝ) ∧
      (∀ i ∈ R, ∀ ρ ∈ SA i, (F i).len ρ = k + 1) ∧
      (∀ i ∈ R, η * (Fintype.card V : ℝ) ≤ (vertsRemaining (F i) (SA i) : ℝ)) ∧
      (∀ i ∈ R, (numRemaining (F i) (SA i) : ℝ) ≤ (ε + δ₀) * (Fintype.card V : ℝ)) ∧
      ((∀ i ∈ R, SA i = ∅) ∨ (∀ i ∈ R, δ₀ * (Fintype.card V : ℝ) ≤ ((SA i).card : ℝ))) := by
  classical
  set G : Finset ι := univ.filter fun i =>
    η * (Fintype.card V : ℝ) ≤ ((F i).h : ℝ) ∧
    ((F i).numCyclesGE (k + 2) : ℝ) ≤ ε * (Fintype.card V : ℝ) with hG
  set G₁ : Finset ι := G.filter fun i => δ₀ * (Fintype.card V : ℝ) ≤ (aOf (F i) : ℝ) with hG₁
  set G₂ : Finset ι := G.filter fun i => ¬ δ₀ * (Fintype.card V : ℝ) ≤ (aOf (F i) : ℝ) with hG₂
  have hsum : G₁.card + G₂.card = G.card := card_filter_add_card_filter_not _
  have hsum' : (G₁.card : ℝ) + (G₂.card : ℝ) = (G.card : ℝ) := by exact_mod_cast hsum
  have hnn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  by_cases hcase : (G.card : ℝ) / 2 ≤ (G₁.card : ℝ)
  · -- the case `λ > 0`: `s_i = a_i`
    refine ⟨G₁, fun i => shortCycles (F i), by linarith, ?_, ?_, ?_, Or.inr ?_⟩
    · intro i _ ρ hρ
      exact (mem_filter.1 hρ).2
    · intro i hi
      rw [vertsRemaining_shortCycles]
      exact (mem_filter.1 (mem_filter.1 hi).1).2.1
    · intro i hi
      rw [numRemaining_shortCycles]
      have h1 := (mem_filter.1 (mem_filter.1 hi).1).2.2
      nlinarith
    · intro i hi
      exact (mem_filter.1 hi).2
  · -- the case `λ = 0`: `s_i = 0`
    refine ⟨G₂, fun i => ∅, by linarith, ?_, ?_, ?_, Or.inl fun i _ => rfl⟩
    · intro i _ ρ hρ
      exact absurd hρ (notMem_empty ρ)
    · intro i hi
      rw [vertsRemaining_empty]
      have h1 := (mem_filter.1 (mem_filter.1 hi).1).2.1
      have h2 : ((F i).h : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (F i).h_le
      linarith
    · intro i hi
      rw [numRemaining_empty, numCycles_eq, Nat.cast_add]
      have h1 := (mem_filter.1 (mem_filter.1 hi).1).2.2
      have h2 := not_le.1 (mem_filter.1 hi).2
      linarith

/-! ## Stage 1: the parameter `m` and the set `U` -/

/-- "let `m` be the largest power of two with `m ≤ n/(2J)`, so that `m > n/(4J)`."  Here
`m = 2^e = 2 hm`, and `m` is the largest power of two with `2Jm ≤ n`, since
`n < 2J · 2^{e+1} = 4Jm`. -/
lemma exists_m {J n : ℕ} (hJ : 0 < J) (hn : 4 * J ≤ n) :
    ∃ e hm m : ℕ, m = 2 ^ e ∧ m = 2 * hm ∧ 2 * J * m ≤ n ∧ n < 2 * J * 2 ^ (e + 1) ∧
      n < 4 * J * m := by
  have hx : 2 ≤ n / (2 * J) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  set e := Nat.log 2 (n / (2 * J)) with he
  have he1 : 0 < e := Nat.log_pos (by omega) hx
  have h1 : 2 ^ e ≤ n / (2 * J) := Nat.pow_log_le_self 2 (by omega)
  have h2 : n / (2 * J) < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by omega) _
  rw [Nat.le_div_iff_mul_le (by omega)] at h1
  rw [Nat.div_lt_iff_lt_mul (by omega)] at h2
  have h3 : (2 : ℕ) ^ e = 2 * 2 ^ (e - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h4 : (2 : ℕ) ^ (e + 1) = 2 * 2 ^ e := pow_succ' 2 e
  refine ⟨e, 2 ^ (e - 1), 2 ^ e, rfl, h3, ?_, ?_, ?_⟩
  · calc 2 * J * 2 ^ e = 2 ^ e * (2 * J) := by ring
      _ ≤ n := h1
  · calc n < 2 ^ (e + 1) * (2 * J) := h2
      _ = 2 * J * 2 ^ (e + 1) := by ring
  · calc n < 2 ^ (e + 1) * (2 * J) := h2
      _ = 4 * J * 2 ^ e := by rw [h4]; ring

/-- "We partition `V` into `J` anchor classes of size `m`, each of which is identified with
`Z_m`, and a set `U` of at least `n/2` vertices."  The anchor classes are given by an injective
map `α : Fin J × Z_m → V`, and `U` is the complement of its range. -/
lemma card_compl_anchors {J m : ℕ} [NeZero m] (α : Fin J × ZMod m ↪ V)
    (h : 2 * J * m ≤ Fintype.card V) :
    ((univ.map α)ᶜ : Finset V).card = Fintype.card V - J * m ∧
      Fintype.card V ≤ 2 * ((univ.map α)ᶜ : Finset V).card := by
  have h1 : ((univ.map α)ᶜ : Finset V).card = Fintype.card V - J * m := by
    rw [card_compl, card_map, card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have h2 : 2 * J * m = 2 * (J * m) := by ring
  refine ⟨h1, ?_⟩
  omega

/-- There is room for the anchor classes. -/
lemma exists_anchors {J m : ℕ} [NeZero m] (h : J * m ≤ Fintype.card V) :
    Nonempty (Fin J × ZMod m ↪ V) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  exact h

/-! ## Stage 1: the parameter `C` and the reserved rows -/

/-- "`C` is the largest integer such that the total number `B = G (m/2)^{k-2} C` of pairs
`(g, r)` is at most half the number of retained rows."  Here `R₁` is the number of the retained
rows and `hm = m/2`. -/
def Cof (k J hm R₁ : ℕ) : ℕ := R₁ / (2 * (J.descFactorial (k - 1) * hm ^ (k - 2)))

/-- "the total number `B = G (m/2)^{k-2} C` of pairs `(g, r)` is at most half the number of
retained rows.  Thus, `B ≤ M/2`." -/
lemma two_mul_card_rrow_le (k J hm R₁ : ℕ) :
    2 * Fintype.card (RRow k J hm (Cof k J hm R₁)) ≤ R₁ := by
  rw [card_rrow]
  unfold Cof
  have h1 := Nat.div_mul_le_self R₁ (2 * (J.descFactorial (k - 1) * hm ^ (k - 2)))
  calc 2 * (J.descFactorial (k - 1) * (hm ^ (k - 2) *
        (R₁ / (2 * (J.descFactorial (k - 1) * hm ^ (k - 2))))))
      = R₁ / (2 * (J.descFactorial (k - 1) * hm ^ (k - 2))) *
          (2 * (J.descFactorial (k - 1) * hm ^ (k - 2))) := by ring
    _ ≤ R₁ := h1

/-- `C` is the largest integer with this property. -/
lemma le_Cof {k J hm R₁ C' : ℕ} (hpos : 0 < J.descFactorial (k - 1) * hm ^ (k - 2))
    (h : 2 * Fintype.card (RRow k J hm C') ≤ R₁) : C' ≤ Cof k J hm R₁ := by
  unfold Cof
  rw [Nat.le_div_iff_mul_le (by omega)]
  rw [card_rrow] at h
  calc C' * (2 * (J.descFactorial (k - 1) * hm ^ (k - 2)))
      = 2 * (J.descFactorial (k - 1) * (hm ^ (k - 2) * C')) := by ring
    _ ≤ R₁ := h

/-- "We choose `B` retained rows and assign them bijectively to the pairs `(g, r)`.  These rows
are called *reserved*, and a reserved row is identified with its pair `(g, r)`." -/
lemma exists_reserved {ι : Type*} [DecidableEq ι] (R : Finset ι) {J hm C : ℕ}
    (h : Fintype.card (RRow k J hm C) ≤ R.card) :
    ∃ ρ : RRow k J hm C ↪ ι, ∀ i, ρ i ∈ R := by
  have h1 : Fintype.card (RRow k J hm C) ≤ Fintype.card ↥R := by
    rw [Fintype.card_coe]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h1
  exact ⟨e.trans (Function.Embedding.subtype _), fun i => (e i).2⟩

/-- "By (3.1), we have `C = Θ(n)` and `B = Ω(M₀)`."  Here `R₁` is the number of the retained
rows, which is of order `n^{k-1}` by (3.1) (the hypotheses `hR1` and `hR2`); the conclusion is
`c n ≤ C ≤ c' n` and `B ≥ R₁/4`, for `n ≥ 4J/c₀`. -/
theorem Cof_bounds {J : ℕ} (hk : 3 ≤ k) (hJ : k ≤ J) {c₀ : ℝ} (hc₀ : 0 < c₀) {n hm R₁ : ℕ}
    (hn : 4 * (J : ℝ) / c₀ ≤ (n : ℝ)) (h1 : 4 * J * hm ≤ n) (h2 : n < 8 * J * hm)
    (hR1 : c₀ * (n : ℝ) ^ (k - 1) ≤ (R₁ : ℝ)) (hR2 : R₁ ≤ n ^ (k - 1)) :
    c₀ / (4 * J) * (n : ℝ) ≤ (Cof k J hm R₁ : ℝ) ∧
    Cof k J hm R₁ ≤ (8 * J) ^ (k - 2) * n ∧
    (R₁ : ℝ) / 4 ≤ (Fintype.card (RRow k J hm (Cof k J hm R₁)) : ℝ) := by
  set G := J.descFactorial (k - 1) with hG
  set P := G * hm ^ (k - 2) with hP
  set C := Cof k J hm R₁ with hC
  have hCdef : C = R₁ / (2 * P) := rfl
  have hJ0 : 0 < J := by omega
  have hhm : 0 < hm := by
    rcases Nat.eq_zero_or_pos hm with h | h
    · rw [h] at h2
      omega
    · exact h
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by omega) hJ0) hhm) h1
  have hG0 : 0 < G := Nat.pos_of_ne_zero (fun h => by
    rw [hG, Nat.descFactorial_eq_zero_iff_lt] at h
    omega)
  have hGle : G ≤ J ^ (k - 1) := Nat.descFactorial_le_pow J (k - 1)
  have hP0 : 0 < P := Nat.mul_pos hG0 (pow_pos hhm _)
  have hd1 : C * (2 * P) ≤ R₁ := by
    rw [hCdef]
    exact Nat.div_mul_le_self R₁ (2 * P)
  have hd2 : R₁ < 2 * P * (C + 1) := by
    rw [hCdef]
    exact Nat.lt_mul_div_succ R₁ (by omega)
  have hJhm : J * hm ≤ n := by
    have h3 : 4 * J * hm = 4 * (J * hm) := by ring
    omega
  have hPle : P ≤ J * n ^ (k - 2) := by
    have h3 : J ^ (k - 1) = J * J ^ (k - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    calc P ≤ J ^ (k - 1) * hm ^ (k - 2) := Nat.mul_le_mul_right _ hGle
      _ = J * (J * hm) ^ (k - 2) := by rw [h3, mul_pow]; ring
      _ ≤ J * n ^ (k - 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hJhm _)
  have hpowN : n ^ (k - 1) = n * n ^ (k - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  -- the upper bound
  have hup : C ≤ (8 * J) ^ (k - 2) * n := by
    have h3 : n ^ (k - 2) ≤ (8 * J * hm) ^ (k - 2) := Nat.pow_le_pow_left h2.le _
    have h4 : hm ^ (k - 2) ≤ 2 * P := by
      have h5 : 1 * hm ^ (k - 2) ≤ G * hm ^ (k - 2) := Nat.mul_le_mul_right (hm ^ (k - 2)) hG0
      rw [one_mul] at h5
      omega
    have h6 : C * hm ^ (k - 2) ≤ n ^ (k - 1) :=
      le_trans (le_trans (Nat.mul_le_mul_left _ h4) hd1) hR2
    apply Nat.le_of_mul_le_mul_right (c := n ^ (k - 2)) _ (pow_pos hn0 _)
    calc C * n ^ (k - 2) ≤ C * (8 * J * hm) ^ (k - 2) := Nat.mul_le_mul_left _ h3
      _ = (8 * J) ^ (k - 2) * (C * hm ^ (k - 2)) := by rw [mul_pow]; ring
      _ ≤ (8 * J) ^ (k - 2) * n ^ (k - 1) := Nat.mul_le_mul_left _ h6
      _ = (8 * J) ^ (k - 2) * n * n ^ (k - 2) := by rw [hpowN]; ring
  -- real estimates
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hJR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ0
  have hc₀n : 4 * (J : ℝ) ≤ c₀ * (n : ℝ) := by
    rw [div_le_iff₀ hc₀] at hn
    linarith
  have hpow : (n : ℝ) ^ (k - 1) = (n : ℝ) * (n : ℝ) ^ (k - 2) := by exact_mod_cast hpowN
  have hX : (0 : ℝ) < (n : ℝ) ^ (k - 2) := pow_pos hnR _
  have hPleR : (P : ℝ) ≤ (J : ℝ) * (n : ℝ) ^ (k - 2) := by exact_mod_cast hPle
  have hd2R : (R₁ : ℝ) < 2 * (P : ℝ) * ((C : ℝ) + 1) := by exact_mod_cast hd2
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
  have hlow : c₀ / (4 * J) * (n : ℝ) ≤ (C : ℝ) := by
    have h6 : c₀ * (n : ℝ) * (n : ℝ) ^ (k - 2) <
        2 * (J : ℝ) * ((C : ℝ) + 1) * (n : ℝ) ^ (k - 2) := by
      calc c₀ * (n : ℝ) * (n : ℝ) ^ (k - 2) = c₀ * (n : ℝ) ^ (k - 1) := by rw [hpow]; ring
        _ ≤ (R₁ : ℝ) := hR1
        _ < 2 * (P : ℝ) * ((C : ℝ) + 1) := hd2R
        _ ≤ 2 * ((J : ℝ) * (n : ℝ) ^ (k - 2)) * ((C : ℝ) + 1) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            linarith
        _ = 2 * (J : ℝ) * ((C : ℝ) + 1) * (n : ℝ) ^ (k - 2) := by ring
    have h7 : c₀ * (n : ℝ) < 2 * (J : ℝ) * ((C : ℝ) + 1) := lt_of_mul_lt_mul_right h6 hX.le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hB : (R₁ : ℝ) / 4 ≤ (Fintype.card (RRow k J hm C) : ℝ) := by
    have h8 : (Fintype.card (RRow k J hm C) : ℝ) = (P : ℝ) * (C : ℝ) := by
      rw [card_rrow, hP]
      push_cast
      ring
    rw [h8]
    have h9 : 4 * (J : ℝ) * (n : ℝ) ^ (k - 2) ≤ (R₁ : ℝ) := by
      calc 4 * (J : ℝ) * (n : ℝ) ^ (k - 2) ≤ c₀ * (n : ℝ) * (n : ℝ) ^ (k - 2) :=
            mul_le_mul_of_nonneg_right hc₀n hX.le
        _ = c₀ * (n : ℝ) ^ (k - 1) := by rw [hpow]; ring
        _ ≤ (R₁ : ℝ) := hR1
    linarith
  exact ⟨hlow, hup, hB⟩

/-! ## Stage 2: the numbers `d_i` -/

/-- `d_i`: "we take the number `d_i` of words with `5J` letters to be the largest integer such
that `n_i = m ℓ₁ + d_i (ℓ₂ - ℓ₁)` satisfies `n_i ≤ h_i - ℓ₂ ν_i`" (equation (5.4)), where
`ℓ₁ = 3k - 1` and `ℓ₂ = 5J + k - 1`. -/
def dOf (k J m h ν : ℕ) : ℕ :=
  (h - (5 * J + k - 1) * ν - m * (3 * k - 1)) / (5 * J - 2 * k)

/-- Equations (5.4) and (5.6): `n_i ≤ h_i - ℓ₂ ν_i`, and "By the choice of `d_i` in (5.4),
`ℓ₂ ν_i ≤ h_i - n_i < ℓ₂ ν_i + ℓ₂ - ℓ₁`", where `n_i = m ℓ₁ + d_i (ℓ₂ - ℓ₁)`. -/
lemma dOf_spec {J m h ν : ℕ} (hJ : 2 * k < 5 * J)
    (hfit : m * (3 * k - 1) + (5 * J + k - 1) * ν ≤ h) :
    m * (3 * k - 1) + dOf k J m h ν * (5 * J - 2 * k) + (5 * J + k - 1) * ν ≤ h ∧
    h < m * (3 * k - 1) + (dOf k J m h ν + 1) * (5 * J - 2 * k) + (5 * J + k - 1) * ν := by
  unfold dOf
  set X := h - (5 * J + k - 1) * ν - m * (3 * k - 1) with hX
  have h1 := Nat.div_mul_le_self X (5 * J - 2 * k)
  have h2 := Nat.lt_mul_div_succ X (by omega : 0 < 5 * J - 2 * k)
  rw [mul_comm (5 * J - 2 * k)] at h2
  constructor <;> omega

/-- `d_i` is the largest integer with `n_i ≤ h_i - ℓ₂ ν_i`. -/
lemma le_dOf {J m h ν d : ℕ} (hJ : 2 * k < 5 * J)
    (hfit : m * (3 * k - 1) + d * (5 * J - 2 * k) + (5 * J + k - 1) * ν ≤ h) :
    d ≤ dOf k J m h ν := by
  unfold dOf
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

/-- Equation (5.5): "By (5.1) and the bounds on `m`, we have
`2Jη - o(1) ≤ (h_i - ℓ₂ ν_i)/m ≤ 4J`.  For large `J`, the lower bound exceeds `ℓ₁` and the upper
bound is smaller than `ℓ₂`, in both cases by a positive constant.  Hence, `d_i` is well defined,
and there is a fixed `γ > 0` such that `γ m ≤ d_i ≤ (1 - γ) m` for all reserved rows."

Here `γ = η/20`; "large `J`" is `J ≥ 6k/η`, "`ν_i = o(n)`" is `2 ℓ₂ ν_i ≤ ηn`, and `n` is
sufficiently large if `n ≥ 80J/η`. -/
theorem dOf_bounds {J : ℕ} (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η) (hJ : 6 * (k : ℝ) ≤ η * (J : ℝ))
    {n m h ν : ℕ} (hn : 80 * (J : ℝ) / η ≤ (n : ℝ)) (h1 : 2 * J * m ≤ n) (h2 : n < 4 * J * m)
    (hh : η * (n : ℝ) ≤ (h : ℝ)) (hhn : h ≤ n)
    (hν : 2 * ((5 * J + k - 1 : ℕ) : ℝ) * (ν : ℝ) ≤ η * (n : ℝ)) :
    2 * k < 5 * J ∧ m * (3 * k - 1) + (5 * J + k - 1) * ν ≤ h ∧
    η / 20 * (m : ℝ) ≤ (dOf k J m h ν : ℝ) ∧ (dOf k J m h ν : ℝ) ≤ (1 - η / 20) * (m : ℝ) := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hJpos : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hJ
      linarith
    · exact h0
  have hJR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJpos
  have hnR : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hhnR : (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhn
  have hη1 : η ≤ 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hJk : 6 * (k : ℝ) ≤ (J : ℝ) := by nlinarith
  have hJk' : 6 * k ≤ J := by exact_mod_cast hJk
  have h5J : 2 * k < 5 * J := by omega
  have h1R : 2 * (J : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
  have h2R : (n : ℝ) < 4 * (J : ℝ) * (m : ℝ) := by exact_mod_cast h2
  have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hνR : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg _
  have hm20 : 20 ≤ η * (m : ℝ) := by
    rw [div_le_iff₀ hη] at hn
    have h3 : 80 * (J : ℝ) < 4 * (J : ℝ) * (m : ℝ) * η := by nlinarith
    nlinarith
  -- the casts of the natural numbers `ℓ₂`, `ℓ₁` and `ℓ₂ - ℓ₁`
  have hℓ₂ : ((5 * J + k - 1 : ℕ) : ℝ) = 5 * (J : ℝ) + (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hℓ₁ : ((3 * k - 1 : ℕ) : ℝ) = 3 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hΔ : ((5 * J - 2 * k : ℕ) : ℝ) = 5 * (J : ℝ) - 2 * (k : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have e1 : 6 * (k : ℝ) * (m : ℝ) ≤ η * (J : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hJ hmR
  have e2 : η * (2 * (J : ℝ) * (m : ℝ)) ≤ η * (n : ℝ) := mul_le_mul_of_nonneg_left h1R hη.le
  have h3 : (5 * (J : ℝ) + (k : ℝ) - 1) * (ν : ℝ) ≤ η * (n : ℝ) / 2 := by
    rw [hℓ₂] at hν
    linarith
  have h4 : (m : ℝ) * (3 * (k : ℝ) - 1) ≤ η * (n : ℝ) / 4 := by linarith
  -- "`d_i` is well defined"
  have hfit : m * (3 * k - 1) + (5 * J + k - 1) * ν ≤ h := by
    have h5 : ((m * (3 * k - 1) + (5 * J + k - 1) * ν : ℕ) : ℝ) ≤ (h : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hℓ₂, hℓ₁]
      linarith
    exact_mod_cast h5
  obtain ⟨hs1, hs2⟩ := dOf_spec h5J hfit
  set d := dOf k J m h ν with hd
  have hs1R : (m : ℝ) * (3 * (k : ℝ) - 1) + (d : ℝ) * (5 * (J : ℝ) - 2 * (k : ℝ)) +
      (5 * (J : ℝ) + (k : ℝ) - 1) * (ν : ℝ) ≤ (h : ℝ) := by
    have h5 : ((m * (3 * k - 1) + d * (5 * J - 2 * k) + (5 * J + k - 1) * ν : ℕ) : ℝ) ≤
        (h : ℝ) := by exact_mod_cast hs1
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hℓ₁, hΔ,
      hℓ₂] at h5
    exact h5
  have hs2R : (h : ℝ) < (m : ℝ) * (3 * (k : ℝ) - 1) +
      ((d : ℝ) + 1) * (5 * (J : ℝ) - 2 * (k : ℝ)) + (5 * (J : ℝ) + (k : ℝ) - 1) * (ν : ℝ) := by
    have h5 : (h : ℝ) <
        ((m * (3 * k - 1) + (d + 1) * (5 * J - 2 * k) + (5 * J + k - 1) * ν : ℕ) : ℝ) := by
      exact_mod_cast hs2
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hℓ₁, hΔ, hℓ₂,
      Nat.cast_add, Nat.cast_one] at h5
    exact h5
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  have hΔ0 : (0 : ℝ) < 5 * (J : ℝ) - 2 * (k : ℝ) := by linarith
  refine ⟨h5J, hfit, ?_, ?_⟩
  · -- the lower bound
    have e3 : η * (m : ℝ) / 2 * (J : ℝ) < 5 * ((d : ℝ) + 1) * (J : ℝ) := by
      have e4 : ((d : ℝ) + 1) * (5 * (J : ℝ) - 2 * (k : ℝ)) ≤ ((d : ℝ) + 1) * (5 * (J : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have e5 : η * (m : ℝ) / 2 < 5 * ((d : ℝ) + 1) := lt_of_mul_lt_mul_right e3 hJR.le
    linarith
  · -- the upper bound
    have e5 : 4 * (J : ℝ) - 3 * (k : ℝ) + 1 ≤ (1 - η / 20) * (5 * (J : ℝ) - 2 * (k : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_right hη1 hΔ0.le]
    have e6 : (4 * (J : ℝ) - 3 * (k : ℝ) + 1) * (m : ℝ) ≤
        (1 - η / 20) * (5 * (J : ℝ) - 2 * (k : ℝ)) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right e5 hmR
    have e7 : (0 : ℝ) ≤ (5 * (J : ℝ) + (k : ℝ) - 1) * (ν : ℝ) :=
      mul_nonneg (by linarith) hνR
    have e8 : (d : ℝ) * (5 * (J : ℝ) - 2 * (k : ℝ)) <
        (1 - η / 20) * (m : ℝ) * (5 * (J : ℝ) - 2 * (k : ℝ)) := by linarith
    exact le_of_lt (lt_of_mul_lt_mul_right e8 hΔ0.le)

end TCF.Section5
