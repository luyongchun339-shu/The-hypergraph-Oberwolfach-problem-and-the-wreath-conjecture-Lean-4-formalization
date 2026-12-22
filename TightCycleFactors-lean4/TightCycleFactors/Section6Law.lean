/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section6Law.lean`: the biased filling of Section 6 — equations (6.6) and (6.7) and the
properties (i) and (iii) of Lemma 5.1.

"We now define the biased filling.  For a sequence `T` of `2k` distinct vertices of `V`, let
`N(T)` be the number of segments in the reserved rows whose pools contain the elements of `T` in
their interiors, so that `N(τT) = N(T)`.  We have `N(T) ≥ ηBn/(16k)`.   (6.6)
…
In the biased filling, a segment whose letters can form the sequences `T` and `τT` receives the
sequence `T` with probability `(1 + ε_T)/2`, where `ε_T = Bn(s)_{2k} ζ(T)/N(T)`.   (6.7)"

* `NT`, `NT_tau`, `NT_ge`: the numbers `N(T)` and equation (6.6).
* `epsT`, `epsT_tau`, `abs_epsT_le`: the numbers `ε_T` of (6.7); "This is consistent, since
  `ε_{τT} = -ε_T`", and `|ε_T| ≤ 1/2` when `J` is large.
* `expWin_eq`: the effect of the bias on the expected number of windows equal to `e`.
* `expWin_epsT`: **Lemma 5.1 (i)**, "the expected number of windows equal to `e` in the biased
  filling is therefore `Bn(μ_0(e) + D(e)) = B/M_0`".
* `bdWin_bias_eq`, `bdWin_le_quarter`: "The windows with anchors … are not affected by the bias
  …, the windows with anchors contribute `O_k(B/(JM_0))` to this expected number, which is at
  most `B/(4M_0)` when `J` is large."
* `word_prob`: **Lemma 5.1 (iii)**, the word of an unmarked gap.
* `exists_biased_filling`: the existence of the biased filling with these properties.
-/
module

public import TightCycleFactors.Section6Balance
public import TightCycleFactors.Section6Swaps
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section6

open Section5 Section5.UnitData

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ} [NeZero m]

variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ}

/-! ## Equation (6.6) -/

/-- The number of segments of the reserved row `i`. -/
noncomputable def segCount (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (i : RRow k J hm C) : ℕ :=
  (segs (rowData F SA i (ω i))).card

/-- `N(T)`: "the number of segments in the reserved rows whose pools contain the elements of `T`
in their interiors". -/
noncomputable def NT (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (T : Fin (2 * k) → V) : ℕ :=
  ∑ i : RRow k J hm C, if (∀ j, T j ∈ interior α i.1) then segCount F SA ω i else 0

/-- "so that `N(τT) = N(T)`". -/
lemma NT_tau (T : Fin (2 * k) → V) : NT α F SA ω (tau T) = NT α F SA ω T := by
  unfold NT
  apply sum_congr rfl
  intro i _
  have h1 : (∀ j, tau T j ∈ interior α i.1) ↔ (∀ j, T j ∈ interior α i.1) := by
    constructor
    · intro h j
      have h2 := h (tauIdx k j)
      unfold tau at h2
      rwa [tauIdx_tauIdx] at h2
    · intro h j
      exact h _
  simp only [h1]

/-- "The remaining cycles of a reserved row `i` have `h_i` vertices, of which `(k-1)m` are
anchors and `o(n)` belong to exceptional pieces. …  a word with `t ≥ 2k` letters has
`⌊t/(2k)⌋ ≥ t/(4k)` segments." -/
lemma vertsRemaining_le_segCount (h : RowsOK F SA ω ℓ) (i : RRow k J hm C) :
    vertsRemaining (F i) (SA i) ≤
      4 * k * segCount F SA ω i + (k - 1) * m + (excVerts (rowData F SA i (ω i))).card := by
  have h1 := sum_letters_add (h.valid i) (h.hu' i)
  have h2 := sum_letters_le_card_segs (R := rowData F SA i (ω i)) (h.hu i)
    (by have := h.hk; omega)
  have h4 : (∑ q ∈ (range (rowData F SA i (ω i)).M).filter
      (fun q => ¬ (rowData F SA i (ω i)).D.IsLast q), ((rowData F SA i (ω i)).u q - (k - 1))) +
      (k - 1) * m + (rowData F SA i (ω i)).excVerts.card = vertsRemaining (F i) (SA i) := h1
  unfold segCount
  omega

/-- **Equation (6.6)**: `N(T) ≥ ηBn/(16k)`.  "Indeed, when `J` is large, at least half of the
pools contain the elements of `T` in their interiors, and all pools have the same number of
rows.  …  By (5.1), at least `ηn/2` of these vertices are therefore letters of words in gaps
which are not marked".  Here `E₁` is a bound for the number of vertices of the exceptional
pieces of a row. -/
theorem NT_ge (h : RowsOK F SA ω ℓ) (hJ4 : 4 * k * (k - 1) ≤ J) {η : ℝ} (hη : 0 ≤ η) (E₁ : ℕ)
    (hh : ∀ i, η * (Fintype.card V : ℝ) ≤ (vertsRemaining (F i) (SA i) : ℝ))
    (hexc : ∀ i, (excVerts (rowData F SA i (ω i))).card ≤ E₁)
    (hsmall : (((k - 1) * m + E₁ : ℕ) : ℝ) ≤ η * (Fintype.card V : ℝ) / 2)
    (T : Fin (2 * k) → V) :
    η * (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) / (16 * (k : ℝ)) ≤
      (NT α F SA ω T : ℝ) := by
  have hk := h.hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  -- the segments of a row
  have hseg : ∀ i : RRow k J hm C,
      η * (Fintype.card V : ℝ) / (8 * (k : ℝ)) ≤ (segCount F SA ω i : ℝ) := by
    intro i
    have h1 := vertsRemaining_le_segCount h i
    have h2 := hexc i
    have h3 : vertsRemaining (F i) (SA i) ≤ 4 * k * segCount F SA ω i + ((k - 1) * m + E₁) := by
      omega
    have h3R : (vertsRemaining (F i) (SA i) : ℝ) ≤
        4 * (k : ℝ) * (segCount F SA ω i : ℝ) + (((k - 1) * m + E₁ : ℕ) : ℝ) := by
      exact_mod_cast h3
    have h4 := hh i
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- at least half of the rows
  set e : Finset V := univ.image T with he
  have hcond : ∀ g : Pool k J, (∀ j, T j ∈ interior α g) ↔ e ⊆ interior α g := by
    intro g
    rw [he]
    constructor
    · intro h1 v hv
      obtain ⟨j, -, rfl⟩ := mem_image.1 hv
      exact h1 j
    · intro h1 j
      exact h1 (mem_image_of_mem T (mem_univ j))
  have hecard : e.card ≤ 2 * k := by
    rw [he]
    refine le_trans card_image_le ?_
    rw [card_univ, Fintype.card_fin]
  set G : ℕ := (univ.filter fun g : Pool k J => e ⊆ interior α g).card with hG
  set G' : ℕ := (univ.filter fun g : Pool k J => ¬ e ⊆ interior α g).card with hG'
  have hGG : G + G' = J.descFactorial (k - 1) := by
    rw [hG, hG', card_filter_add_card_filter_not, card_univ, card_pool]
  have hG'le := card_pools_not_interior (k := k) α e
  rw [← hG'] at hG'le
  have hG2 : J.descFactorial (k - 1) ≤ 2 * G := by
    have h1 : J * (2 * G') ≤ J * J.descFactorial (k - 1) := by
      calc J * (2 * G') = 2 * (J * G') := by ring
        _ ≤ 2 * (e.card * ((k - 1) * J.descFactorial (k - 1))) := Nat.mul_le_mul_left 2 hG'le
        _ ≤ 2 * (2 * k * ((k - 1) * J.descFactorial (k - 1))) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hecard)
        _ = 4 * k * (k - 1) * J.descFactorial (k - 1) := by ring
        _ ≤ J * J.descFactorial (k - 1) := Nat.mul_le_mul_right _ hJ4
    have hJpos : 0 < J := by
      have := h.hJ
      omega
    have h2 := Nat.le_of_mul_le_mul_left h1 hJpos
    omega
  have hrows : (Fintype.card (RRow k J hm C) : ℝ) ≤
      2 * ((univ.filter fun i : RRow k J hm C => ∀ j, T j ∈ interior α i.1).card : ℝ) := by
    have h1 : (univ.filter fun i : RRow k J hm C => ∀ j, T j ∈ interior α i.1) =
        univ.filter fun i : RRow k J hm C => e ⊆ interior α i.1 := by
      apply filter_congr
      intro i _
      exact hcond i.1
    rw [h1, card_rows_interior α e, card_rrow]
    have h2 : J.descFactorial (k - 1) * (hm ^ (k - 2) * C) ≤ 2 * (G * (hm ^ (k - 2) * C)) := by
      calc J.descFactorial (k - 1) * (hm ^ (k - 2) * C) ≤ 2 * G * (hm ^ (k - 2) * C) :=
            Nat.mul_le_mul_right _ hG2
        _ = 2 * (G * (hm ^ (k - 2) * C)) := by ring
    exact_mod_cast h2
  -- the sum over the rows
  have hNT : (NT α F SA ω T : ℝ) =
      ∑ i : RRow k J hm C, if (∀ j, T j ∈ interior α i.1) then (segCount F SA ω i : ℝ) else 0 := by
    unfold NT
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp
  have hlow : ((univ.filter fun i : RRow k J hm C => ∀ j, T j ∈ interior α i.1).card : ℝ) *
      (η * (Fintype.card V : ℝ) / (8 * (k : ℝ))) ≤ (NT α F SA ω T : ℝ) := by
    rw [hNT, card_filter_cast, sum_mul]
    apply sum_le_sum
    intro i _
    split_ifs
    · rw [one_mul]
      exact hseg i
    · rw [zero_mul]
  have hηn : 0 ≤ η * (Fintype.card V : ℝ) / (8 * (k : ℝ)) := by positivity
  have h5 : η * (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) / (16 * (k : ℝ)) =
      (Fintype.card (RRow k J hm C) : ℝ) / 2 * (η * (Fintype.card V : ℝ) / (8 * (k : ℝ))) := by
    field_simp
    ring
  rw [h5]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hηn) hlow
  linarith

/-! ## Equation (6.7) -/

/-- **Equation (6.7)**: `ε_T = Bn(s)_{2k} ζ(T)/N(T)`. -/
noncomputable def epsT (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (ζ : (Fin (2 * k) → V) → ℝ)
    (T : Fin (2 * k) → V) : ℝ :=
  (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) *
    ((Fintype.card V - (k - 1) * m).descFactorial (2 * k) : ℝ) * ζ T / (NT α F SA ω T : ℝ)

/-- "This is consistent, since `ε_{τT} = -ε_T` by (6.5)." -/
lemma epsT_tau {ζ : (Fin (2 * k) → V) → ℝ} (hζ : ∀ T, ζ (tau T) = - ζ T) (T : Fin (2 * k) → V) :
    epsT α F SA ω ζ (tau T) = - epsT α F SA ω ζ T := by
  unfold epsT
  rw [hζ, NT_tau]
  ring

/-- `|ε_T| ≤ 1/2` if `N(T)` is at least twice `Bn(s)_{2k}` times a bound for `|ζ(T)|`. -/
lemma abs_epsT_le {ζ : (Fin (2 * k) → V) → ℝ} {T : Fin (2 * k) → V} {X ζmax : ℝ} (hX : 0 < X)
    (hNT : X ≤ (NT α F SA ω T : ℝ)) (hζ : |ζ T| ≤ ζmax)
    (hsmall : (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) *
      ((Fintype.card V - (k - 1) * m).descFactorial (2 * k) : ℝ) * ζmax ≤ X / 2) :
    |epsT α F SA ω ζ T| ≤ 1 / 2 := by
  have hNpos : (0 : ℝ) < (NT α F SA ω T : ℝ) := lt_of_lt_of_le hX hNT
  have hc : (0 : ℝ) ≤ (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) *
      ((Fintype.card V - (k - 1) * m).descFactorial (2 * k) : ℝ) := by positivity
  unfold epsT
  rw [abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos hNpos, div_le_iff₀ hNpos]
  have h1 := mul_le_mul_of_nonneg_left hζ hc
  linarith

/-! ## The effect of the bias on the windows -/

/-- **The effect of the bias on the expected number of windows.**  "by (6.7), the bias adds to
the expected number of windows equal to `e` the coefficient of `χ(e)` in
`∑_T N(T) ε_T/(s)_{2k} C(T)`", where the sum is over the sequences `T` of `2k` distinct
vertices. -/
theorem expWin_eq (h : RowsOK F SA ω ℓ) {ε : (Fin (2 * k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (e : Finset V) :
    expWin α F SA ω ε e = expWin α F SA ω 0 e +
      (((Fintype.card V - (k - 1) * m - 2 * k).factorial : ℝ) /
        ((Fintype.card V - (k - 1) * m).factorial : ℝ)) *
        ∑ T : Fin (2 * k) → V,
          if Function.Injective T then (NT α F SA ω T : ℝ) * (ε T * halfInd T e) else 0 := by
  have hk0 : 0 < k := by have := h.hk; omega
  have hrow : ∀ i : RRow k J hm C,
      ∑ φ, fillP α F SA ω ε i φ * (winCount (F i) φ e : ℝ) =
        ∑ φ, fillP α F SA ω 0 i φ * (winCount (F i) φ e : ℝ) +
          (((Fintype.card V - (k - 1) * m - 2 * k).factorial : ℝ) /
            ((Fintype.card V - (k - 1) * m).factorial : ℝ)) *
            ((segCount F SA ω i : ℝ) *
              ∑ T ∈ injSeqs k (univ \ interior α i.1), ε T * halfInd T e) := by
    intro i
    rw [sum_fillP_mul α ε i (fun φ => (winCount (F i) φ e : ℝ)),
      sum_fillP_mul α 0 i (fun φ => (winCount (F i) φ e : ℝ))]
    simp only [rowW_zero, mul_one]
    have hw := sum_bias_windows (h.segSys i) hk0 hε (h.injOn α i) (F i).edges
      (fun σ hσ => half_mem_edges (h.valid i) (h.hu i) hk0 hσ)
      (fun w hw σ hσ h1 h2 => edge_inv (h.valid i) (h.hu i) hk0 hw hσ h1 h2) e
    rw [h.card_ancSrc i, h.image_ancMap α i] at hw
    have hw' : ∑ φ ∈ rowFills α F SA ω i, (winCount (F i) φ e : ℝ) * rowW F SA ω ε i φ =
        ∑ φ ∈ rowFills α F SA ω i, (winCount (F i) φ e : ℝ) +
          ((Fintype.card V - (k - 1) * m - 2 * k).factorial : ℝ) * (segCount F SA ω i : ℝ) *
            ∑ T ∈ injSeqs k (univ \ interior α i.1), ε T * halfInd T e := hw
    rw [hw']
    ring
  unfold expWin
  simp only [hrow]
  rw [sum_add_distrib, ← mul_sum]
  congr 2
  -- the sum over the rows and the sequences
  have h1 : ∀ i : RRow k J hm C, (segCount F SA ω i : ℝ) *
      ∑ T ∈ injSeqs k (univ \ interior α i.1), ε T * halfInd T e =
      ∑ T : Fin (2 * k) → V, if Function.Injective T then
        (if (∀ j, T j ∈ interior α i.1) then (segCount F SA ω i : ℝ) else 0) *
          (ε T * halfInd T e) else 0 := by
    intro i
    unfold injSeqs
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro T _
    have h2 : (∀ j, T j ∉ univ \ interior α i.1) ↔ (∀ j, T j ∈ interior α i.1) := by
      constructor
      · intro h3 j
        by_contra h4
        exact h3 j (mem_sdiff.2 ⟨mem_univ _, h4⟩)
      · intro h3 j h4
        exact (mem_sdiff.1 h4).2 (h3 j)
    by_cases hT : Function.Injective T
    · by_cases hI : ∀ j, T j ∈ interior α i.1
      · rw [ite_eq_left (⟨hT, h2.2 hI⟩ : Function.Injective T ∧ ∀ j, T j ∉ univ \ interior α i.1),
          ite_eq_left hT, ite_eq_left hI]
      · rw [ite_eq_right (fun h3 : Function.Injective T ∧ ∀ j, T j ∉ univ \ interior α i.1 =>
          hI (h2.1 h3.2)), ite_eq_left hT, ite_eq_right hI]
        ring
    · rw [ite_eq_right (fun h3 : Function.Injective T ∧ ∀ j, T j ∉ univ \ interior α i.1 =>
        hT h3.1), ite_eq_right hT]
      ring
  simp only [h1]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  split_ifs with hT
  · rw [← sum_mul]
    congr 1
    unfold NT
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp
  · rw [sum_const_zero]

/-- **Lemma 5.1 (i).**  "the bias adds to the expected number of windows equal to `e` the
coefficient of `χ(e)` in `∑_T N(T) ε_T/(s)_{2k} C(T) = Bn ∑_T ζ(T) C(T) = Bn ∑_{e'} D(e') χ(e')`,
where the last equation is (6.5).  By (6.1), the expected number of windows equal to `e` in the
biased filling is therefore `Bn(μ_0(e) + D(e)) = B/M_0`."  (Here `B/M_0 = Bn/\binom nk`.) -/
theorem expWin_epsT (h : RowsOK F SA ω ℓ) (hC : 0 < C) {ζ : (Fin (2 * k) → V) → ℝ}
    (hζ1 : ∀ T, ζ (tau T) = - ζ T) (hζ2 : ∀ T, ¬ Function.Injective T → ζ T = 0)
    (hζ3 : ∀ χ : Finset V → ℝ, ∑ e ∈ powersetCard k (univ : Finset V), Dfun α F SA ω e * χ e =
      ∑ T, ζ T * (χ (firstHalf T) + χ (lastHalf T)))
    (hNT : ∀ T : Fin (2 * k) → V, Function.Injective T → 0 < NT α F SA ω T)
    (hs2 : 2 * k ≤ Fintype.card V - (k - 1) * m) (e : Finset V) (he : e.card = k) :
    expWin α F SA ω (epsT α F SA ω ζ) e =
      (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) /
        ((Fintype.card V).choose k : ℝ) := by
  have hB : (0 : ℝ) < (Fintype.card (RRow k J hm C) : ℝ) := by
    exact_mod_cast card_rrow_pos h hC
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hfac := factorial_pos_real (Fintype.card V - (k - 1) * m)
  have hfac2 := factorial_pos_real (Fintype.card V - (k - 1) * m - 2 * k)
  rw [expWin_eq α h (epsT_tau α hζ1) e]
  have hsum : ∑ T : Fin (2 * k) → V, (if Function.Injective T then
      (NT α F SA ω T : ℝ) * (epsT α F SA ω ζ T * halfInd T e) else 0) =
      (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) *
        ((Fintype.card V - (k - 1) * m).descFactorial (2 * k) : ℝ) * Dfun α F SA ω e := by
    have h1 : ∀ T : Fin (2 * k) → V, (if Function.Injective T then
        (NT α F SA ω T : ℝ) * (epsT α F SA ω ζ T * halfInd T e) else 0) =
        (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) *
          ((Fintype.card V - (k - 1) * m).descFactorial (2 * k) : ℝ) *
            (ζ T * halfInd T e) := by
      intro T
      split_ifs with hT
      · have hpos : (0 : ℝ) < (NT α F SA ω T : ℝ) := by exact_mod_cast hNT T hT
        unfold epsT
        field_simp
      · rw [hζ2 T hT]
        ring
    simp only [h1]
    rw [← mul_sum]
    congr 1
    have h2 := hζ3 (fun x => if x = e then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h2
    rw [sum_ite_eq' (powersetCard k (univ : Finset V)) e,
      ite_eq_left (mem_powersetCard_univ.2 he)] at h2
    rw [h2]
    apply sum_congr rfl
    intro T _
    unfold halfInd
    ring
  rw [hsum]
  have hdesc : ((Fintype.card V - (k - 1) * m - 2 * k).factorial : ℝ) *
      ((Fintype.card V - (k - 1) * m).descFactorial (2 * k) : ℝ) =
      ((Fintype.card V - (k - 1) * m).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hs2
  have hmu : expWin α F SA ω 0 e =
      (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) * mu0 α F SA ω e := by
    unfold mu0
    field_simp
  rw [hmu]
  unfold Dfun
  have h3 : ((Fintype.card V - (k - 1) * m - 2 * k).factorial : ℝ) /
      ((Fintype.card V - (k - 1) * m).factorial : ℝ) *
      ((Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) *
        ((Fintype.card V - (k - 1) * m).descFactorial (2 * k) : ℝ) *
          (1 / ((Fintype.card V).choose k : ℝ) - mu0 α F SA ω e)) =
      (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) *
        (1 / ((Fintype.card V).choose k : ℝ) - mu0 α F SA ω e) := by
    rw [div_mul_eq_mul_div, div_eq_iff hfac.ne']
    rw [← hdesc]
    ring
  rw [h3]
  ring

/-! ## The windows with anchors -/

/-- "The windows with anchors … are not affected by the bias." -/
theorem bdWin_bias_eq (h : RowsOK F SA ω ℓ) {ε : (Fin (2 * k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (e : Finset V) :
    bdWin α F SA ω ε e = bdWin α F SA ω 0 e := by
  have hk0 : 0 < k := by have := h.hk; omega
  unfold bdWin
  apply sum_congr rfl
  intro i _
  rw [sum_fillP_mul α ε i (fun φ => (((bdEdges (rowData F SA i (ω i))).filter
      fun w => w.image φ = e).card : ℝ)),
    sum_fillP_mul α 0 i (fun φ => (((bdEdges (rowData F SA i (ω i))).filter
      fun w => w.image φ = e).card : ℝ))]
  congr 1
  rw [sum_fills_bd α h i e (rowW F SA ω ε i), sum_fills_bd α h i e (rowW F SA ω 0 i)]
  apply sum_congr rfl
  intro q hq
  rw [mem_range] at hq
  apply sum_congr rfl
  intro τ _
  have h1 := sum_bias_window_inv (h.segSys i) hk0 hε
    (ancMap (rowData F SA i (ω i)) (rowAnc α i (ω i).2)) (bwin (rowData F SA i (ω i)) q τ) e
    (fun σ hσ => bwin_inv (h.valid i) (h.hu i) hk0 hq τ hσ)
  have h2 : ∑ φ ∈ rowFills α F SA ω i,
      (if (bwin (rowData F SA i (ω i)) q τ).image φ = e then (1 : ℝ) else 0) *
        rowW F SA ω ε i φ = (bdCnt α F SA ω i q τ e : ℝ) := h1
  rw [h2]
  simp only [rowW_zero, mul_one]
  unfold bdCnt
  rw [card_filter_cast]

/-- "the windows with anchors contribute `O_k(B/(JM_0))` to this expected number, which is at
most `B/(4M_0)` when `J` is large." -/
theorem bdWin_le_quarter (h : RowsOK F SA ω ℓ) (hC : 0 < C)
    (h1 : 2 * J * m ≤ Fintype.card V) (h2 : Fintype.card V < 4 * J * m)
    (hn : 4 * k ≤ Fintype.card V)
    (hJq : 8 * ((k : ℝ) - 1) * Kbd k ≤ (J : ℝ) * (k.factorial : ℝ))
    {ε : (Fin (2 * k) → V) → ℝ} (hε : ∀ T, ε (tau T) = - ε T) (e : Finset V)
    (he : e.card = k) :
    bdWin α F SA ω ε e ≤
      (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) /
        ((Fintype.card V).choose k : ℝ) / 4 := by
  have hk := h.hk
  have hB : (0 : ℝ) < (Fintype.card (RRow k J hm C) : ℝ) := by
    exact_mod_cast card_rrow_pos h hC
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hJR : (0 : ℝ) < (J : ℝ) := by
    exact_mod_cast (by have := h.hJ; omega : 0 < J)
  have hCn : (0 : ℝ) < ((Fintype.card V).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ Fintype.card V)
  have hkf := factorial_pos_real k
  rw [bdWin_bias_eq α h hε e]
  have h3 := bdWin_zero_le α h hC h1 h2 hn e he
  rw [div_le_iff₀ (by positivity)] at h3
  refine le_trans h3 ?_
  have h4 := factorial_mul_choose_le_pow (Fintype.card V) k
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hKbd := Kbd_pos k (by omega)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), div_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  have h5 : 8 * ((k : ℝ) - 1) * Kbd k * ((Fintype.card V).choose k : ℝ) ≤
      (J : ℝ) * (Fintype.card V : ℝ) ^ k := by
    calc 8 * ((k : ℝ) - 1) * Kbd k * ((Fintype.card V).choose k : ℝ)
        ≤ (J : ℝ) * (k.factorial : ℝ) * ((Fintype.card V).choose k : ℝ) :=
          mul_le_mul_of_nonneg_right hJq hCn.le
      _ = (J : ℝ) * ((k.factorial : ℝ) * ((Fintype.card V).choose k : ℝ)) := by ring
      _ ≤ (J : ℝ) * (Fintype.card V : ℝ) ^ k := mul_le_mul_of_nonneg_left h4 hJR.le
  nlinarith [mul_le_mul_of_nonneg_left h5 (mul_nonneg hB.le hnR.le)]

/-! ## The words: Lemma 5.1 (iii) -/

/-- **Lemma 5.1 (iii).**  "For every gap `z` of a reserved row `i = (g, r)` which is not marked,
every sequence of `t_i(z)` distinct vertices of `I_g` is the word in this gap with probability
`Θ(n^{-t_i(z)})`."

"recall that, in the uniform filling, a sequence of `t` distinct vertices of `I_g` is the word in
a given gap with `t_i(z) = t` with probability `1/(s)_t`.  The bias multiplies this probability
by a factor between `1/2` and `3/2` for each of the at most `5J/(2k)` segments of the word".

The gap is the gap of the unit `q` of the row, which is not the last unit of its cycle; the word
has `t = u q - (k - 1)` letters, and the constants are `2^{-5J}` and `6^{5J}`. -/
theorem word_prob (h : RowsOK F SA ω ℓ) {ε : (Fin (2 * k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (hε2 : ∀ T, |ε T| ≤ 1 / 2)
    (h1 : 2 * J * m ≤ Fintype.card V) (hn : 20 * J ≤ Fintype.card V) (i : RRow k J hm C)
    {q : ℕ} (hq : q < m) (hl : ¬ (rowData F SA i (ω i)).D.IsLast q)
    (y : Fin ((rowData F SA i (ω i)).u q - (k - 1)) → V) (hy : Function.Injective y)
    (hyI : ∀ p, y p ∈ interior α i.1) :
    (1 / 2 : ℝ) ^ (5 * J) / (Fintype.card V : ℝ) ^ ((rowData F SA i (ω i)).u q - (k - 1)) ≤
        ∑ φ, fillP α F SA ω ε i φ *
          (if ∀ p : Fin ((rowData F SA i (ω i)).u q - (k - 1)),
            φ ((rowData F SA i (ω i)).letterV q p) = y p then (1 : ℝ) else 0) ∧
      ∑ φ, fillP α F SA ω ε i φ *
          (if ∀ p : Fin ((rowData F SA i (ω i)).u q - (k - 1)),
            φ ((rowData F SA i (ω i)).letterV q p) = y p then (1 : ℝ) else 0) ≤
        (6 : ℝ) ^ (5 * J) / (Fintype.card V : ℝ) ^ ((rowData F SA i (ω i)).u q - (k - 1)) := by
  have hk := h.hk
  have hJ := h.hJ
  have hk0 : 0 < k := by omega
  have hu1 := h.hu i q
  have hu2 := rowData_u_le F SA ω (by omega : 2 * k ≤ 5 * J) i q
  have ht0 : 0 < ((rowData F SA i (ω i)).u q - (k - 1)) := by omega
  have hxJ : (k - 1) * m ≤ J * m := Nat.mul_le_mul_right m (by omega)
  have h1' : 2 * J * m = 2 * (J * m) := by ring
  set s : ℕ := Fintype.card V - (k - 1) * m with hs
  have hts : ((rowData F SA i (ω i)).u q - (k - 1)) ≤ s := by omega
  have hsn : s ≤ Fintype.card V := Nat.sub_le _ _
  have hn4 : Fintype.card V ≤ 4 * (s + 1 - ((rowData F SA i (ω i)).u q - (k - 1))) := by omega
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  -- the probability of the word
  have hyA : ∀ p, y p ∉ (ancSrc (rowData F SA i (ω i))).image
      (ancMap (rowData F SA i (ω i)) (rowAnc α i (ω i).2)) := by
    intro p
    rw [h.image_ancMap α i, mem_sdiff]
    exact fun h3 => h3.2 (hyI p)
  have hw := sum_bias_word_row (h.valid i) (h.hu i) hk0 (h.ancInj α i) hε hq hl ht0 y hy hyA
  rw [h.card_ancSrc i] at hw
  rw [sum_fillP_mul α ε i]
  have hw' : ∑ φ ∈ rowFills α F SA ω i,
      (if ∀ p : Fin ((rowData F SA i (ω i)).u q - (k - 1)), φ ((rowData F SA i (ω i)).letterV q p) = y p then (1 : ℝ) else 0) *
        rowW F SA ω ε i φ =
      ((s - ((rowData F SA i (ω i)).u q - (k - 1))).factorial : ℝ) * ∏ σ ∈ wordSegs (rowData F SA i (ω i)) q,
        (1 + ε (fun j => y (wordIdx k ht0 σ j))) := hw
  rw [hw']
  -- the factor of the bias
  set P₀ : ℝ := ∏ σ ∈ wordSegs (rowData F SA i (ω i)) q,
    (1 + ε (fun j => y (wordIdx k ht0 σ j))) with hP₀
  have hcard : (wordSegs (rowData F SA i (ω i)) q).card ≤ 5 * J := by
    rw [card_wordSegs]
    exact le_trans (Nat.div_le_self _ _) hu2
  have hP₀low : (1 / 2 : ℝ) ^ (5 * J) ≤ P₀ := by
    have h3 : (1 / 2 : ℝ) ^ (wordSegs (rowData F SA i (ω i)) q).card ≤ P₀ := by
      rw [hP₀, ← prod_const]
      apply prod_le_prod₀
      · intro σ _
        norm_num
      · intro σ _
        have := abs_le.1 (hε2 (fun j => y (wordIdx k ht0 σ j)))
        linarith
    exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard) h3
  have hP₀up : P₀ ≤ (3 / 2 : ℝ) ^ (5 * J) := by
    have h3 : P₀ ≤ (3 / 2 : ℝ) ^ (wordSegs (rowData F SA i (ω i)) q).card := by
      rw [hP₀, ← prod_const]
      apply prod_le_prod₀
      · intro σ _
        have := abs_le.1 (hε2 (fun j => y (wordIdx k ht0 σ j)))
        linarith
      · intro σ _
        have := abs_le.1 (hε2 (fun j => y (wordIdx k ht0 σ j)))
        linarith
    exact le_trans h3 (pow_le_pow_right₀ (by norm_num) hcard)
  have hP₀0 : 0 ≤ P₀ := le_trans (by positivity) hP₀low
  -- the probability `1/(s)_t` of the uniform filling
  have hfac : ((s - ((rowData F SA i (ω i)).u q - (k - 1))).factorial : ℝ) * (s.descFactorial ((rowData F SA i (ω i)).u q - (k - 1)) : ℝ) = (s.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hts
  have hdpos : (0 : ℝ) < (s.descFactorial ((rowData F SA i (ω i)).u q - (k - 1)) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.2 hts
  have hst := factorial_pos_real (s - ((rowData F SA i (ω i)).u q - (k - 1)))
  have hsf := factorial_pos_real s
  have hprob : 1 / (s.factorial : ℝ) * (((s - ((rowData F SA i (ω i)).u q - (k - 1))).factorial : ℝ) * P₀) =
      P₀ / (s.descFactorial ((rowData F SA i (ω i)).u q - (k - 1)) : ℝ) := by
    rw [← hfac]
    field_simp
  rw [hprob]
  have hd1 : (s.descFactorial ((rowData F SA i (ω i)).u q - (k - 1)) : ℝ) ≤ (Fintype.card V : ℝ) ^ ((rowData F SA i (ω i)).u q - (k - 1)) := by
    have h3 : s.descFactorial ((rowData F SA i (ω i)).u q - (k - 1)) ≤ Fintype.card V ^ ((rowData F SA i (ω i)).u q - (k - 1)) :=
      le_trans (Nat.descFactorial_le_pow s ((rowData F SA i (ω i)).u q - (k - 1))) (Nat.pow_le_pow_left hsn ((rowData F SA i (ω i)).u q - (k - 1)))
    exact_mod_cast h3
  have hd2 : (Fintype.card V : ℝ) ^ ((rowData F SA i (ω i)).u q - (k - 1)) ≤ 4 ^ ((rowData F SA i (ω i)).u q - (k - 1)) * (s.descFactorial ((rowData F SA i (ω i)).u q - (k - 1)) : ℝ) := by
    have h3 : Fintype.card V ^ ((rowData F SA i (ω i)).u q - (k - 1)) ≤ 4 ^ ((rowData F SA i (ω i)).u q - (k - 1)) * s.descFactorial ((rowData F SA i (ω i)).u q - (k - 1)) := by
      calc Fintype.card V ^ ((rowData F SA i (ω i)).u q - (k - 1)) ≤ (4 * (s + 1 - ((rowData F SA i (ω i)).u q - (k - 1)))) ^ ((rowData F SA i (ω i)).u q - (k - 1)) := Nat.pow_le_pow_left hn4 ((rowData F SA i (ω i)).u q - (k - 1))
        _ = 4 ^ ((rowData F SA i (ω i)).u q - (k - 1)) * (s + 1 - ((rowData F SA i (ω i)).u q - (k - 1))) ^ ((rowData F SA i (ω i)).u q - (k - 1)) := by rw [mul_pow]
        _ ≤ 4 ^ ((rowData F SA i (ω i)).u q - (k - 1)) * s.descFactorial ((rowData F SA i (ω i)).u q - (k - 1)) :=
            Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial s ((rowData F SA i (ω i)).u q - (k - 1)))
    exact_mod_cast h3
  have hnt : (0 : ℝ) < (Fintype.card V : ℝ) ^ ((rowData F SA i (ω i)).u q - (k - 1)) := by positivity
  constructor
  · rw [div_le_div_iff₀ hnt hdpos]
    calc (1 / 2 : ℝ) ^ (5 * J) * (s.descFactorial ((rowData F SA i (ω i)).u q - (k - 1)) : ℝ)
        ≤ P₀ * (s.descFactorial ((rowData F SA i (ω i)).u q - (k - 1)) : ℝ) := mul_le_mul_of_nonneg_right hP₀low hdpos.le
      _ ≤ P₀ * (Fintype.card V : ℝ) ^ ((rowData F SA i (ω i)).u q - (k - 1)) := mul_le_mul_of_nonneg_left hd1 hP₀0
  · rw [div_le_div_iff₀ hdpos hnt]
    have h4 : (4 : ℝ) ^ ((rowData F SA i (ω i)).u q - (k - 1)) ≤ 4 ^ (5 * J) := pow_le_pow_right₀ (by norm_num) hu2
    have h6 : (6 : ℝ) ^ (5 * J) = (3 / 2) ^ (5 * J) * 4 ^ (5 * J) := by
      rw [← mul_pow]
      norm_num
    calc P₀ * (Fintype.card V : ℝ) ^ ((rowData F SA i (ω i)).u q - (k - 1)) ≤ P₀ * (4 ^ ((rowData F SA i (ω i)).u q - (k - 1)) * (s.descFactorial ((rowData F SA i (ω i)).u q - (k - 1)) : ℝ)) :=
          mul_le_mul_of_nonneg_left hd2 hP₀0
      _ ≤ (3 / 2 : ℝ) ^ (5 * J) * (4 ^ (5 * J) * (s.descFactorial ((rowData F SA i (ω i)).u q - (k - 1)) : ℝ)) := by
          apply mul_le_mul hP₀up _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h4 hdpos.le
      _ = (6 : ℝ) ^ (5 * J) * (s.descFactorial ((rowData F SA i (ω i)).u q - (k - 1)) : ℝ) := by
          rw [h6]
          ring

/-! ## The existence of the biased filling -/

lemma Kbal_nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ Kbal k := by
  unfold Kbal
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2 := (Kbd_pos k (by omega)).le
  have h3 := (factorial_pos_real k).le
  have h4 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  positivity

/-- **The biased filling of Lemma 5.1**, properties (i) and (iii).

"There is a biased filling with the following properties.
(i) For every `k`-subset `e` of `V`, the expected number of windows of the reserved rows which
are equal to `e` is `B/M_0`. …  the boundary windows contribute at most `B/(4M_0)`.
(iii) For every gap `z` of a reserved row `i = (g, r)` which is not marked, every sequence of
`t_i(z)` distinct vertices of `I_g` is the word in this gap with probability `Θ(n^{-t_i(z)})`."

The bias is `ε_T` of equation (6.7), where `ζ` is given by equation (6.5) for the function `D` of
equation (6.1).  The three hypotheses on `J` hold "when `J` is large": they are
`J ≥ 4k(k-1)`, `ηJ k! ≥ 256 k^2 K_k` (which gives `|ε_T| ≤ 1/2`) and `J k! ≥ 8(k-1) k^k k! 64^k`.
`E₁` is a bound for the number of vertices of the exceptional pieces of a row (which is `o(n)`
by Stage 2); the hypothesis `(k-1)m + E₁ ≤ ηn/2` holds when `J` and `n` are large.  The
remaining clause of (i), on the exceptional windows, and the property (ii) are treated in
`Section6Exc.lean` and `Section5Mass.lean`. -/
theorem exists_biased_filling (h : RowsOK F SA ω ℓ) (hC : 0 < C)
    (h1 : 2 * J * m ≤ Fintype.card V) (h2 : Fintype.card V < 4 * J * m)
    (hn : 20 * J ≤ Fintype.card V) {η : ℝ} (hη : 0 < η) (hJ4 : 4 * k * (k - 1) ≤ J)
    (hJη : 256 * (k : ℝ) ^ 2 * Kbal k ≤ η * (J : ℝ) * (k.factorial : ℝ))
    (hJq : 8 * ((k : ℝ) - 1) * Kbd k ≤ (J : ℝ) * (k.factorial : ℝ)) (E₁ : ℕ)
    (hh : ∀ i, η * (Fintype.card V : ℝ) ≤ (vertsRemaining (F i) (SA i) : ℝ))
    (hexc : ∀ i, (excVerts (rowData F SA i (ω i))).card ≤ E₁)
    (hsmall : (((k - 1) * m + E₁ : ℕ) : ℝ) ≤ η * (Fintype.card V : ℝ) / 2) :
    ∃ ε : (Fin (2 * k) → V) → ℝ, (∀ T, ε (tau T) = - ε T) ∧ (∀ T, |ε T| ≤ 1 / 2) ∧
      (∀ e : Finset V, e.card = k → expWin α F SA ω ε e =
        (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) /
          ((Fintype.card V).choose k : ℝ)) ∧
      (∀ e : Finset V, e.card = k → bdWin α F SA ω ε e ≤
        (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) /
          ((Fintype.card V).choose k : ℝ) / 4) ∧
      (∀ (i : RRow k J hm C) (q : ℕ), q < m → ¬ (rowData F SA i (ω i)).D.IsLast q →
        ∀ y : Fin ((rowData F SA i (ω i)).u q - (k - 1)) → V, Function.Injective y →
          (∀ p, y p ∈ interior α i.1) →
          (1 / 2 : ℝ) ^ (5 * J) /
              (Fintype.card V : ℝ) ^ ((rowData F SA i (ω i)).u q - (k - 1)) ≤
            ∑ φ, fillP α F SA ω ε i φ *
              (if ∀ p : Fin ((rowData F SA i (ω i)).u q - (k - 1)),
                φ ((rowData F SA i (ω i)).letterV q p) = y p then (1 : ℝ) else 0) ∧
          ∑ φ, fillP α F SA ω ε i φ *
              (if ∀ p : Fin ((rowData F SA i (ω i)).u q - (k - 1)),
                φ ((rowData F SA i (ω i)).letterV q p) = y p then (1 : ℝ) else 0) ≤
            (6 : ℝ) ^ (5 * J) /
              (Fintype.card V : ℝ) ^ ((rowData F SA i (ω i)).u q - (k - 1))) := by
  have hk := h.hk
  have hJ := h.hJ
  have hxJ : (k - 1) * m ≤ J * m := Nat.mul_le_mul_right m (by omega)
  have h1' : 2 * J * m = 2 * (J * m) := by ring
  have hs2 : 2 * k ≤ Fintype.card V - (k - 1) * m := by omega
  have hnpos : 0 < Fintype.card V := by omega
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hnpos
  have hJR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hB : (0 : ℝ) < (Fintype.card (RRow k J hm C) : ℝ) := by
    exact_mod_cast card_rrow_pos h hC
  have hCn : (0 : ℝ) < ((Fintype.card V).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ Fintype.card V)
  have hKbal := Kbal_nonneg k (by omega)
  -- equation (6.5)
  obtain ⟨ζ, hζ1, hζ2, hζ3, hζ4⟩ := exists_zeta (k := k) (by omega) (by omega)
    (Dfun α F SA ω) (Kbal k / ((J : ℝ) * (Fintype.card V : ℝ) ^ k))
    (fun v => sum_Dfun_eq_zero α h hC (by omega) v)
    (fun e he => abs_Dfun_le α h hC h1 h2 (by omega) e (mem_powersetCard_univ.1 he))
  -- equation (6.6)
  have hNTge := NT_ge α h hJ4 hη.le E₁ hh hexc hsmall
  have hX : 0 < η * (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) /
      (16 * (k : ℝ)) := by positivity
  have hNTpos : ∀ T : Fin (2 * k) → V, Function.Injective T → 0 < NT α F SA ω T := by
    intro T _
    have h3 := lt_of_lt_of_le hX (hNTge T)
    exact_mod_cast h3
  -- `|ε_T| ≤ 1/2`
  have hε2 : ∀ T, |epsT α F SA ω ζ T| ≤ 1 / 2 := by
    intro T
    apply abs_epsT_le α hX (hNTge T) (hζ3 T)
    set d : ℝ := ((Fintype.card V - (k - 1) * m).descFactorial (2 * k) : ℝ) with hd
    set f2 : ℝ := ((Fintype.card V - 2 * k).factorial : ℝ) with hf2
    set f : ℝ := ((Fintype.card V).factorial : ℝ) with hf
    set Cn : ℝ := ((Fintype.card V).choose k : ℝ) with hCndef
    have hfpos : 0 < f := factorial_pos_real _
    have hf2pos : 0 < f2 := factorial_pos_real _
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    have e1 : d * f2 ≤ f := by
      have h3 : (Fintype.card V - (k - 1) * m).descFactorial (2 * k) ≤
          (Fintype.card V).descFactorial (2 * k) :=
        Nat.descFactorial_le (2 * k) (Nat.sub_le _ _)
      have h4 := Nat.factorial_mul_descFactorial (by omega : 2 * k ≤ Fintype.card V)
      have h5 : (Fintype.card V - (k - 1) * m).descFactorial (2 * k) *
          (Fintype.card V - 2 * k).factorial ≤ (Fintype.card V).factorial := by
        calc (Fintype.card V - (k - 1) * m).descFactorial (2 * k) *
              (Fintype.card V - 2 * k).factorial
            ≤ (Fintype.card V).descFactorial (2 * k) * (Fintype.card V - 2 * k).factorial :=
              Nat.mul_le_mul_right _ h3
          _ = (Fintype.card V).factorial := by rw [mul_comm]; exact h4
      rw [hd, hf2, hf]
      exact_mod_cast h5
    have e2 := factorial_mul_choose_le_pow (Fintype.card V) k
    have hr1 : d * f2 / f ≤ 1 := (div_le_one hfpos).2 e1
    have hr2 : Kbal k * (8 * (k : ℝ) * Cn) / ((J : ℝ) * (Fintype.card V : ℝ) ^ k) ≤
        η / (32 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc Kbal k * (8 * (k : ℝ) * Cn) * (32 * (k : ℝ))
          = (256 * (k : ℝ) ^ 2 * Kbal k) * Cn := by ring
        _ ≤ (η * (J : ℝ) * (k.factorial : ℝ)) * Cn := mul_le_mul_of_nonneg_right hJη hCn.le
        _ = η * (J : ℝ) * ((k.factorial : ℝ) * Cn) := by ring
        _ ≤ η * (J : ℝ) * (Fintype.card V : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = η * ((J : ℝ) * (Fintype.card V : ℝ) ^ k) := by ring
    have hr12 : (d * f2 / f) *
        (Kbal k * (8 * (k : ℝ) * Cn) / ((J : ℝ) * (Fintype.card V : ℝ) ^ k)) ≤
        1 * (η / (32 * (k : ℝ))) :=
      mul_le_mul hr1 hr2 (by positivity) (by norm_num)
    have hgoal : (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) * d *
        (Kbal k / ((J : ℝ) * (Fintype.card V : ℝ) ^ k) * (8 * (k : ℝ) * Cn) * f2 / f) =
        (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) * ((d * f2 / f) *
          (Kbal k * (8 * (k : ℝ) * Cn) / ((J : ℝ) * (Fintype.card V : ℝ) ^ k))) := by
      field_simp
    have hfin : (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) *
        (1 * (η / (32 * (k : ℝ)))) =
        η * (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) / (16 * (k : ℝ)) / 2 := by
      field_simp
      ring
    have hmain : (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) * d *
        (Kbal k / ((J : ℝ) * (Fintype.card V : ℝ) ^ k) * (8 * (k : ℝ) * Cn) * f2 / f) ≤
        η * (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) / (16 * (k : ℝ)) / 2 := by
      rw [hgoal, ← hfin]
      exact mul_le_mul_of_nonneg_left hr12 (by positivity)
    convert hmain using 2
  refine ⟨epsT α F SA ω ζ, epsT_tau α hζ1, hε2, ?_, ?_, ?_⟩
  · intro e he
    exact expWin_epsT α h hC hζ1 hζ2 hζ4 hNTpos hs2 e he
  · intro e he
    exact bdWin_le_quarter α h hC h1 h2 (by omega) hJq (epsT_tau α hζ1) e he
  · intro i q hq hl y hy hyI
    exact word_prob α h (epsT_tau α hζ1) hε2 h1 hn i hq hl y hy hyI

end TCF.Section6
