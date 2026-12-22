/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section6Balance.lean`: equations (6.1) and (6.2) of Section 6.

"The reserved rows have `Bn` windows in total.  For a `k`-subset `e` of `V`, let `μ_0(e)` be the
expected number of these windows equal to `e` in the uniform filling, divided by `Bn`, and let
`D(e) = \binom nk^{-1} - μ_0(e)`.   (6.1)
We claim that every vertex `v ∈ V` and every `k`-subset `e` of `V` satisfy
`∑_{e' ∋ v} D(e') = 0` and `|D(e)| = O_k(1/(J n^k))`.   (6.2)"

* `RowsOK`: the standing assumptions on the reserved rows after Stages 1 and 2.
* `expWin ε e`: the expected number of windows of the reserved rows which are equal to `e` in
  the biased filling with the bias `ε` (`ε = 0`: the uniform filling); `mu0`, `Dfun`: the
  numbers `μ_0(e)` and `D(e)`; `bdWin ε e`: the contribution of the windows with anchors.
* `sum_Dfun_eq_zero`: the first part of (6.2).
* `expWin_zero_eq`, `bdWin_zero_le`, `abs_Dfun_le`: the second part of (6.2), with the explicit
  constant `Kbal k`.
-/
module

public import TightCycleFactors.Section5Trial
public import TightCycleFactors.Section6Numeric
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section6

open Section5 Section5.UnitData

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ} [NeZero m]

/-- The standing assumptions on the reserved rows after Stages 1 and 2: `k ≥ 3`, `J ≥ 2k`,
`m = 2 · (m/2)` is such that the sums `b_1 + ⋯ + b_{k-2}` are units of `Z_m` (this holds since
`m` is a power of `2`, see `isUnit_bsum`), and the units of every reserved row are distributed
among its remaining cycles as in Stage 2. -/
structure RowsOK (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (ℓ : ℕ) : Prop where
  hk : 3 ≤ k
  hJ : 2 * k ≤ J
  hm2 : m = 2 * hm
  unit : ∀ b : BCoord k hm, IsUnit (bsum m b)
  valid : ∀ i, (rowData F SA i (ω i)).D.Valid ℓ

variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ}

namespace RowsOK

variable (h : RowsOK F SA ω ℓ)
include h

lemma hu (i : RRow k J hm C) (q : ℕ) : 3 * k - 1 ≤ (rowData F SA i (ω i)).u q :=
  rowData_u_ge F SA ω (by have := h.hk; omega) (by have := h.hJ; omega) i q

lemma hu' (i : RRow k J hm C) (q : ℕ) : k - 1 ≤ (rowData F SA i (ω i)).u q := by
  have := h.hu i q
  omega

lemma card_ancSrc (i : RRow k J hm C) :
    (ancSrc (rowData F SA i (ω i))).card = (k - 1) * m :=
  UnitData.card_ancSrc (h.valid i) (h.hu' i)

lemma ancInj (i : RRow k J hm C) : AncInj (rowData F SA i (ω i)) (rowAnc α i (ω i).2) :=
  rowAnc_ancInj α F SA ω i (h.unit _)

lemma injOn (i : RRow k J hm C) :
    Set.InjOn (ancMap (rowData F SA i (ω i)) (rowAnc α i (ω i).2))
      (ancSrc (rowData F SA i (ω i)) : Set V) :=
  ancMap_injOn (h.valid i) (h.hu' i) (h.ancInj α i)

lemma card_rowFills (i : RRow k J hm C) :
    (rowFills α F SA ω i).card = (Fintype.card V - (k - 1) * m).factorial := by
  unfold rowFills
  rw [card_fills (h.injOn α i), h.card_ancSrc i]

lemma segSys (i : RRow k J hm C) :
    SegSys k (ancSrc (rowData F SA i (ω i))) (segs (rowData F SA i (ω i)))
      (sgL (rowData F SA i (ω i))) :=
  UnitData.segSys (h.valid i) (h.hu i) (by have := h.hk; omega)

lemma image_ancMap (i : RRow k J hm C) :
    (ancSrc (rowData F SA i (ω i))).image (ancMap (rowData F SA i (ω i)) (rowAnc α i (ω i).2)) =
      univ \ interior α i.1 :=
  image_ancMap_row α F SA ω i (h.valid i) (h.hu' i) (h.unit _)

end RowsOK

/-! ## Expectations with respect to the fillings -/

lemma factorial_pos_real (N : ℕ) : (0 : ℝ) < (N.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos N

/-- The expectation of a function of the filling of the reserved row `i`. -/
lemma sum_fillP_mul (ε : (Fin (2 * k) → V) → ℝ) (i : RRow k J hm C) (X : Equiv.Perm V → ℝ) :
    ∑ φ, fillP α F SA ω ε i φ * X φ =
      (1 / ((Fintype.card V - (k - 1) * m).factorial : ℝ)) *
        ∑ φ ∈ rowFills α F SA ω i, X φ * rowW F SA ω ε i φ := by
  unfold fillP
  simp only [ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, mul_sum]
  apply sum_congr rfl
  intro φ _
  ring

lemma rowW_zero (i : RRow k J hm C) (φ : Equiv.Perm V) :
    rowW F SA ω (0 : (Fin (2 * k) → V) → ℝ) i φ = 1 := by
  unfold rowW biasW
  simp

/-- The probabilities of the biased filling of a row add up to `1`. -/
theorem sum_fillP (h : RowsOK F SA ω ℓ) {ε : (Fin (2 * k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (i : RRow k J hm C) :
    ∑ φ, fillP α F SA ω ε i φ = 1 := by
  have h1 := sum_fillP_mul α (F := F) (SA := SA) (ω := ω) ε i (fun _ => 1)
  simp only [mul_one, one_mul] at h1
  rw [h1]
  unfold rowW rowFills
  rw [sum_fills_biasW (h.segSys i) (by have := h.hk; omega) hε, card_fills (h.injOn α i),
    h.card_ancSrc i]
  have := factorial_pos_real (Fintype.card V - (k - 1) * m)
  field_simp

/-- The probabilities of the biased filling are nonnegative if `|ε_T| ≤ 1`. -/
lemma fillP_nonneg {ε : (Fin (2 * k) → V) → ℝ} (hε1 : ∀ T, |ε T| ≤ 1) (i : RRow k J hm C)
    (φ : Equiv.Perm V) : 0 ≤ fillP α F SA ω ε i φ := by
  unfold fillP
  split_ifs
  · apply div_nonneg _ (factorial_pos_real _).le
    unfold rowW biasW
    apply prod_nonneg
    intro σ _
    have := abs_le.1 (hε1 (segSeq k (sgL (rowData F SA i (ω i))) φ σ))
    linarith
  · exact le_rfl

/-- **The expected number of windows** of the reserved rows which are equal to `e` in the biased
filling with the bias `ε`. -/
noncomputable def expWin (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (ε : (Fin (2 * k) → V) → ℝ)
    (e : Finset V) : ℝ :=
  ∑ i, ∑ φ, fillP α F SA ω ε i φ * (winCount (F i) φ e : ℝ)

/-- `μ_0(e)`: "the expected number of these windows equal to `e` in the uniform filling, divided
by `Bn`". -/
noncomputable def mu0 (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (e : Finset V) : ℝ :=
  expWin α F SA ω 0 e / ((Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ))

/-- Equation (6.1): `D(e) = \binom nk^{-1} - μ_0(e)`. -/
noncomputable def Dfun (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (e : Finset V) : ℝ :=
  1 / ((Fintype.card V).choose k : ℝ) - mu0 α F SA ω e

/-- The expected number of the windows with anchors (the boundary windows) of the reserved rows
which are equal to `e`. -/
noncomputable def bdWin (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (ε : (Fin (2 * k) → V) → ℝ)
    (e : Finset V) : ℝ :=
  ∑ i, ∑ φ, fillP α F SA ω ε i φ *
    (((bdEdges (rowData F SA i (ω i))).filter fun w => w.image φ = e).card : ℝ)

/-- The number of the fillings of the reserved row `i` in which the boundary window of type `τ`
at the word of the unit `q` is equal to `e`. -/
noncomputable def bdCnt (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (i : RRow k J hm C) (q : ℕ) (τ : BType k)
    (e : Finset V) : ℕ :=
  ((rowFills α F SA ω i).filter
    fun φ : Equiv.Perm V => (bwin (rowData F SA i (ω i)) q τ).image φ = e).card

/-! ## The first part of (6.2) -/

/-- "every vertex lies in exactly `k` windows of every reserved row". -/
lemma sum_winCount (hk : 0 < k) (F₀ : TightCycleFactor k V) (φ : Equiv.Perm V) (v : V) :
    ∑ e ∈ (powersetCard k (univ : Finset V)).filter (fun e => v ∈ e), winCount F₀ φ e = k := by
  have h1 : (F₀.edges.filter fun w => v ∈ w.image φ).card = k := by
    refine Eq.trans ?_ (F₀.degree_edges_singleton hk (φ.symm v))
    unfold degree
    congr 1
    apply filter_congr
    intro w _
    rw [singleton_subset_iff, mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Equiv.symm_apply_apply]
      exact hu
    · intro hw
      exact ⟨φ.symm v, hw, Equiv.apply_symm_apply φ v⟩
  refine Eq.trans ?_ h1
  symm
  rw [card_eq_sum_card_fiberwise (f := fun w : Finset V => w.image φ)
    (t := (powersetCard k (univ : Finset V)).filter (fun e => v ∈ e))]
  · apply sum_congr rfl
    intro e he
    rw [mem_filter] at he
    unfold winCount
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro w _
    constructor
    · rintro ⟨-, h2⟩
      exact h2
    · intro h2
      exact ⟨by rw [h2]; exact he.2, h2⟩
  · intro w hw
    rw [mem_coe, mem_filter] at hw
    rw [mem_coe, mem_filter, mem_powersetCard_univ, card_image_of_injective _ φ.injective]
    exact ⟨F₀.isKGraph_edges w hw.1, hw.2⟩

lemma card_rrow_pos (h : RowsOK F SA ω ℓ) (hC : 0 < C) :
    0 < Fintype.card (RRow k J hm C) := by
  have h1 := h.hk
  have h2 := h.hJ
  have hhm : 0 < hm := by
    have := NeZero.pos m
    have := h.hm2
    omega
  rw [card_rrow]
  exact Nat.mul_pos (Nat.descFactorial_pos.2 (by omega)) (Nat.mul_pos (pow_pos hhm _) hC)

/-- **The first part of (6.2)**: `∑_{e' ∋ v} D(e') = 0`.  "note that every vertex lies in exactly
`k` windows of every reserved row, so the numbers `μ_0(e')` in this sum add up to `k/n`.  The
same holds for the numbers `\binom nk^{-1}`, since `v` lies in a proportion `k/n` of the
`k`-subsets of `V`." -/
theorem sum_Dfun_eq_zero (h : RowsOK F SA ω ℓ) (hC : 0 < C) (hn : k ≤ Fintype.card V)
    (v : V) :
    ∑ e ∈ (powersetCard k (univ : Finset V)).filter (fun e => v ∈ e), Dfun α F SA ω e = 0 := by
  have hk0 : 0 < k := by have := h.hk; omega
  have hnpos : 0 < Fintype.card V := Fintype.card_pos
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hnpos
  have hB : (0 : ℝ) < (Fintype.card (RRow k J hm C) : ℝ) := by
    exact_mod_cast card_rrow_pos h hC
  have hCn : (0 : ℝ) < ((Fintype.card V).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  -- the numbers `\binom nk^{-1}`
  have h1 : (((powersetCard k (univ : Finset V)).filter (fun e => v ∈ e)).card : ℝ) *
      (Fintype.card V : ℝ) = (k : ℝ) * ((Fintype.card V).choose k : ℝ) := by
    have h2 : ((powersetCard k (univ : Finset V)).filter (fun e => v ∈ e)).card =
        (Fintype.card V - 1).choose (k - 1) := by
      rw [← degree_completeKGraph_singleton (V := V) hk0 v]
      unfold degree completeKGraph
      congr 1
      apply filter_congr
      intro e _
      rw [singleton_subset_iff]
    rw [h2]
    have h3 := mul_choose_pred (Fintype.card V) k hnpos hk0
    rw [mul_comm]
    exact_mod_cast h3
  -- the numbers `μ_0(e')`
  have h4 : ∑ e ∈ (powersetCard k (univ : Finset V)).filter (fun e => v ∈ e),
      expWin α F SA ω 0 e = (Fintype.card (RRow k J hm C) : ℝ) * (k : ℝ) := by
    unfold expWin
    rw [sum_comm]
    have h5 : ∀ i : RRow k J hm C,
        ∑ e ∈ (powersetCard k (univ : Finset V)).filter (fun e => v ∈ e),
          ∑ φ, fillP α F SA ω 0 i φ * (winCount (F i) φ e : ℝ) = (k : ℝ) := by
      intro i
      rw [sum_comm]
      have h6 : ∀ φ : Equiv.Perm V,
          ∑ e ∈ (powersetCard k (univ : Finset V)).filter (fun e => v ∈ e),
            fillP α F SA ω 0 i φ * (winCount (F i) φ e : ℝ) =
            fillP α F SA ω 0 i φ * (k : ℝ) := by
        intro φ
        rw [← mul_sum]
        congr 1
        exact_mod_cast sum_winCount hk0 (F i) φ v
      simp only [h6]
      rw [← sum_mul, sum_fillP α h (ε := 0) (fun T => by simp) i, one_mul]
    simp only [h5]
    rw [sum_const, card_univ, nsmul_eq_mul]
  unfold Dfun mu0
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div, h4]
  have h7 : (((powersetCard k (univ : Finset V)).filter (fun e => v ∈ e)).card : ℝ) =
      (k : ℝ) * ((Fintype.card V).choose k : ℝ) / (Fintype.card V : ℝ) := by
    rw [eq_div_iff hnR.ne']
    exact h1
  rw [h7]
  field_simp
  ring

/-! ## The second part of (6.2) -/

/-- The windows of a reserved row in the uniform filling. -/
lemma row_unif (h : RowsOK F SA ω ℓ) (i : RRow k J hm C) (e : Finset V) (he : e.card = k)
    (hs : k ≤ Fintype.card V - (k - 1) * m) :
    ∑ φ ∈ rowFills α F SA ω i, (winCount (F i) φ e : ℝ) =
      ((Fintype.card V - m * (2 * (k - 1)) : ℕ) : ℝ) *
        (if e ⊆ interior α i.1 then
          ((Fintype.card V - (k - 1) * m).factorial : ℝ) /
            ((Fintype.card V - (k - 1) * m).choose k : ℝ) else 0) +
      ∑ q ∈ range m, ∑ τ : BType k, (bdCnt α F SA ω i q τ e : ℝ) := by
  have h1 := row_unif_windows (h.valid i) (h.hu i) (by have := h.hk; omega) (h.ancInj α i) e he
    (by rw [h.card_ancSrc i]; exact hs)
  rw [h.card_ancSrc i, h.image_ancMap α i] at h1
  have hcond : Disjoint e (univ \ interior α i.1) ↔ e ⊆ interior α i.1 := by
    rw [disjoint_left]
    constructor
    · intro h2 x hx
      by_contra h3
      exact h2 hx (mem_sdiff.2 ⟨mem_univ _, h3⟩)
    · intro h2 x hx h3
      exact (mem_sdiff.1 h3).2 (h2 hx)
  simp only [hcond] at h1
  exact h1

/-- The contribution of the boundary windows, in terms of the single boundary windows. -/
lemma sum_fills_bd (h : RowsOK F SA ω ℓ) (i : RRow k J hm C) (e : Finset V)
    (W : Equiv.Perm V → ℝ) :
    ∑ φ ∈ rowFills α F SA ω i,
        (((bdEdges (rowData F SA i (ω i))).filter fun w => w.image φ = e).card : ℝ) * W φ =
      ∑ q ∈ range m, ∑ τ : BType k, ∑ φ ∈ rowFills α F SA ω i,
        (if (bwin (rowData F SA i (ω i)) q τ).image φ = e then (1 : ℝ) else 0) * W φ := by
  have hk0 : 0 < k := by have := h.hk; omega
  simp only [card_filter_cast, sum_mul]
  rw [sum_comm]
  unfold bdEdges
  rw [sum_image (bwin_injOn (h.valid i) (h.hu i) hk0), sum_product]
  rfl

/-- **The windows without anchors and the windows with anchors in the uniform filling**: the
expected number of windows equal to `e` is the number of the rows whose pools contain `e` in
their interiors, multiplied by `(n - 2(k-1)m) \binom sk^{-1}`, plus the contribution of the
boundary windows. -/
theorem expWin_zero_eq (h : RowsOK F SA ω ℓ) (e : Finset V) (he : e.card = k)
    (hs : k ≤ Fintype.card V - (k - 1) * m) :
    expWin α F SA ω 0 e =
      ((Fintype.card V - m * (2 * (k - 1)) : ℕ) : ℝ) *
        (1 / ((Fintype.card V - (k - 1) * m).choose k : ℝ)) *
          ((univ.filter fun i : RRow k J hm C => e ⊆ interior α i.1).card : ℝ) +
        bdWin α F SA ω 0 e := by
  have hfac := factorial_pos_real (Fintype.card V - (k - 1) * m)
  unfold expWin bdWin
  rw [card_filter_cast, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_fillP_mul α 0 i (fun φ => (winCount (F i) φ e : ℝ)),
    sum_fillP_mul α 0 i (fun φ => (((bdEdges (rowData F SA i (ω i))).filter
      fun w => w.image φ = e).card : ℝ))]
  simp only [rowW_zero, mul_one]
  rw [row_unif α h i e he hs]
  have h2 := sum_fills_bd α h i e (fun _ => 1)
  simp only [mul_one] at h2
  rw [h2]
  have h3 : ∀ q ∈ range m, ∀ τ : BType k, ∑ φ ∈ rowFills α F SA ω i,
      (if (bwin (rowData F SA i (ω i)) q τ).image φ = e then (1 : ℝ) else 0) =
      (bdCnt α F SA ω i q τ e : ℝ) := by
    intro q _ τ
    unfold bdCnt
    rw [card_filter_cast]
  rw [sum_congr rfl (fun q hq => sum_congr rfl (fun τ _ => h3 q hq τ))]
  split_ifs with hint
  · field_simp
  · ring

/-- The number of the reserved rows whose pools contain `e` in their interiors: "All pools have
the same number of rows". -/
lemma card_rows_interior (e : Finset V) :
    (univ.filter fun i : RRow k J hm C => e ⊆ interior α i.1).card =
      (univ.filter fun g : Pool k J => e ⊆ interior α g).card * (hm ^ (k - 2) * C) := by
  have h1 : (univ.filter fun i : RRow k J hm C => e ⊆ interior α i.1) =
      (univ.filter fun g : Pool k J => e ⊆ interior α g) ×ˢ (univ : Finset (Row k hm C)) := by
    ext ⟨g, r⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
  rw [h1, card_product, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]

/-- A boundary window of a row can only be equal to `e` if the anchors of its slot lie in `e`,
and then its letters are the other vertices of `e` with probability at most
`\binom s{k-j}^{-1}`. -/
lemma bdCnt_le (h : RowsOK F SA ω ℓ) (i : RRow k J hm C) {q : ℕ} (hq : q < m) (τ : BType k)
    (e : Finset V) (hs : k ≤ Fintype.card V - (k - 1) * m) :
    (bdCnt α F SA ω i q τ e : ℝ) / ((Fintype.card V - (k - 1) * m).factorial : ℝ) ≤
      if (slotAnchors i.1 τ i.2.1
          (zOf (rowData F SA i (ω i)) (bsum m i.2.1) (ω i).2 q τ)).map α ⊆ e then
        1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) else 0 := by
  have hfac := factorial_pos_real (Fintype.card V - (k - 1) * m)
  have h1 := row_bd_le (h.valid i) (h.hu i) (h.ancInj α i) e (q := q) hq τ
    (by rw [h.card_ancSrc i]; exact hs)
  rw [h.card_ancSrc i, bwTgt_row α i (rowData F SA i (ω i)) (ω i).2 q τ] at h1
  rw [div_le_iff₀ hfac]
  refine le_trans h1 (le_of_eq ?_)
  split_ifs
  · field_simp
  · ring

/-- The boundary windows of a given type: "Consider one of the `2(k-1)` types, with `j` anchors
…".  The number of the triples of a pool, coordinates and a gap for which the anchors of the
slot lie in `e` is bounded in `card_slot_triples_le`. -/
lemma sum_bdCnt_le (h : RowsOK F SA ω ℓ) (τ : BType k) (e : Finset V)
    (hs : k ≤ Fintype.card V - (k - 1) * m) :
    ∑ i : RRow k J hm C, ∑ q ∈ range m,
        (bdCnt α F SA ω i q τ e : ℝ) / ((Fintype.card V - (k - 1) * m).factorial : ℝ) ≤
      (C : ℝ) * ((univ.filter fun p : Pool k J × BCoord k hm × ZMod m =>
        (slotAnchors p.1 τ p.2.1 p.2.2).map α ⊆ e).card : ℝ) *
          (1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ)) := by
  set c : ℝ := 1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) with hc
  have h1 : ∑ i : RRow k J hm C, ∑ q ∈ range m,
        (bdCnt α F SA ω i q τ e : ℝ) / ((Fintype.card V - (k - 1) * m).factorial : ℝ) ≤
      ∑ i : RRow k J hm C, ∑ z : ZMod m,
        (if (slotAnchors i.1 τ i.2.1 z).map α ⊆ e then c else 0) := by
    apply sum_le_sum
    intro i _
    rw [← sum_range_eq_sum_zmod
      (fun q => zOf (rowData F SA i (ω i)) (bsum m i.2.1) (ω i).2 q τ)
      (zOf_inj (m := m) (rowData F SA i (ω i)) (h.valid i) rfl (h.unit _) (ω i).2 τ)
      (fun z => if (slotAnchors i.1 τ i.2.1 z).map α ⊆ e then c else 0)]
    apply sum_le_sum
    intro q hq
    exact bdCnt_le α h i (mem_range.1 hq) τ e hs
  refine le_trans h1 (le_of_eq ?_)
  have e1 : ∑ i : RRow k J hm C, ∑ z : ZMod m,
        (if (slotAnchors i.1 τ i.2.1 z).map α ⊆ e then c else 0) =
      ∑ g : Pool k J, ∑ b : BCoord k hm, (C : ℝ) *
        ((∑ z : ZMod m, if (slotAnchors g τ b z).map α ⊆ e then (1 : ℝ) else 0) * c) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro g _
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro b _
    show ∑ _y : Fin C, ∑ z : ZMod m, (if (slotAnchors g τ b z).map α ⊆ e then c else 0) = _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_mul]
    congr 1
    apply sum_congr rfl
    intro z _
    split_ifs <;> simp
  have e2 : ((univ.filter fun p : Pool k J × BCoord k hm × ZMod m =>
        (slotAnchors p.1 τ p.2.1 p.2.2).map α ⊆ e).card : ℝ) =
      ∑ g : Pool k J, ∑ b : BCoord k hm, ∑ z : ZMod m,
        if (slotAnchors g τ b z).map α ⊆ e then (1 : ℝ) else 0 := by
    rw [card_filter_cast, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro g _
    rw [Fintype.sum_prod_type]
  rw [e1, e2, mul_sum, sum_mul]
  apply sum_congr rfl
  intro g _
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro b _
  ring

/-- The contribution of the boundary windows in the uniform filling, in terms of the numbers
`bdCnt`. -/
lemma bdWin_zero_eq (h : RowsOK F SA ω ℓ) (e : Finset V) :
    bdWin α F SA ω 0 e =
      ∑ τ : BType k, ∑ i : RRow k J hm C, ∑ q ∈ range m,
        (bdCnt α F SA ω i q τ e : ℝ) / ((Fintype.card V - (k - 1) * m).factorial : ℝ) := by
  unfold bdWin
  rw [sum_comm (s := (univ : Finset (BType k))) (t := (univ : Finset (RRow k J hm C)))]
  apply sum_congr rfl
  intro i _
  rw [sum_fillP_mul α 0 i (fun φ => (((bdEdges (rowData F SA i (ω i))).filter
      fun w => w.image φ = e).card : ℝ))]
  simp only [rowW_zero, mul_one]
  have h2 := sum_fills_bd α h i e (fun _ => 1)
  simp only [mul_one] at h2
  rw [h2, sum_comm, mul_sum]
  apply sum_congr rfl
  intro τ _
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  unfold bdCnt
  rw [card_filter_cast]
  ring

lemma bdWin_zero_nonneg (e : Finset V) : 0 ≤ bdWin α F SA ω 0 e := by
  unfold bdWin
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro φ _
  exact mul_nonneg (fillP_nonneg α (fun T => by simp) i φ) (Nat.cast_nonneg _)

/-- The constant of the boundary windows: `k^k k! 64^k`. -/
noncomputable def Kbd (k : ℕ) : ℝ := (k : ℝ) ^ k * (k.factorial : ℝ) * 64 ^ k

/-- The constant of the second part of (6.2). -/
noncomputable def Kbal (k : ℕ) : ℝ :=
  (k.factorial : ℝ) * 4 ^ k * (2 * (k : ℝ) ^ 2) + 2 * ((k : ℝ) - 1) * Kbd k

lemma Kbd_pos (k : ℕ) (hk : 0 < k) : 0 < Kbd k := by
  unfold Kbd
  have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have := factorial_pos_real k
  positivity

/-- **The windows with anchors**: "the windows of this type contribute at most … `O_k(1/(J n^k))`
to `μ_0(e)`"; the contribution of all `2(k-1)` types to `μ_0(e)` is at most
`2(k-1) k^k k! 64^k/(J n^k)`. -/
theorem bdWin_zero_le (h : RowsOK F SA ω ℓ) (hC : 0 < C) (h1 : 2 * J * m ≤ Fintype.card V)
    (h2 : Fintype.card V < 4 * J * m) (hn : 4 * k ≤ Fintype.card V) (e : Finset V)
    (he : e.card = k) :
    bdWin α F SA ω 0 e / ((Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ)) ≤
      2 * ((k : ℝ) - 1) * Kbd k / ((J : ℝ) * (Fintype.card V : ℝ) ^ k) := by
  have hk := h.hk
  have hJ := h.hJ
  have hm2 := h.hm2
  have hhm : 0 < hm := by
    have := NeZero.pos m
    omega
  have hxJ : (k - 1) * m ≤ J * m := Nat.mul_le_mul_right m (by omega)
  have h1' : 2 * J * m = 2 * (J * m) := by ring
  have hs : k ≤ Fintype.card V - (k - 1) * m := by omega
  have hnpos : 0 < Fintype.card V := by omega
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hnpos
  have hBpos : (0 : ℝ) < (Fintype.card (RRow k J hm C) : ℝ) := by
    exact_mod_cast card_rrow_pos h hC
  have hBcast : (Fintype.card (RRow k J hm C) : ℝ) =
      (J.descFactorial (k - 1) : ℝ) * ((hm : ℝ) ^ (k - 2) * (C : ℝ)) := by
    rw [card_rrow]
    push_cast
    ring
  have hn8 : Fintype.card V ≤ 8 * J * hm := by
    have h3 : 4 * J * m = 8 * J * hm := by rw [hm2]; ring
    omega
  rw [bdWin_zero_eq α h e, sum_div]
  have hterm : ∀ τ : BType k, (∑ i : RRow k J hm C, ∑ q ∈ range m,
      (bdCnt α F SA ω i q τ e : ℝ) / ((Fintype.card V - (k - 1) * m).factorial : ℝ)) /
        ((Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ)) ≤
      Kbd k / ((J : ℝ) * (Fintype.card V : ℝ) ^ k) := by
    intro τ
    have hj1 := τ.one_le_j
    have hj2 := τ.j_le
    have h3 := sum_bdCnt_le α h τ e hs
    have h4 := card_slot_triples_le (J := J) (by omega : 2 ≤ k) hm2 α τ e
    rw [he] at h4
    have h4R : ((univ.filter fun p : Pool k J × BCoord k hm × ZMod m =>
        (slotAnchors p.1 τ p.2.1 p.2.2).map α ⊆ e).card : ℝ) ≤
        (k : ℝ) ^ τ.j * ((J : ℝ) ^ (k - 1 - τ.j) * (hm : ℝ) ^ (k - 1 - τ.j)) := by
      exact_mod_cast h4
    have hCh : (0 : ℝ) < ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k - τ.j ≤ Fintype.card V - (k - 1) * m)
    have h5 : (∑ i : RRow k J hm C, ∑ q ∈ range m,
        (bdCnt α F SA ω i q τ e : ℝ) / ((Fintype.card V - (k - 1) * m).factorial : ℝ)) ≤
        ((C : ℝ) * ((k : ℝ) ^ τ.j * ((J : ℝ) ^ (k - 1 - τ.j) * (hm : ℝ) ^ (k - 1 - τ.j)))) /
          ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) := by
      refine le_trans h3 ?_
      rw [mul_one_div]
      apply div_le_div_of_nonneg_right _ hCh.le
      exact mul_le_mul_of_nonneg_left h4R (by positivity)
    have h6 := bd_term_le (k := k) (n := Fintype.card V) (J := J) (hm := hm) (C := C)
      (s := Fintype.card V - (k - 1) * m) (j := τ.j) hj1 (by omega) hJ hn8 (by omega) hnpos hC
      hhm
    rw [hBcast]
    refine le_trans (div_le_div_of_nonneg_right h5 (by positivity)) ?_
    unfold Kbd
    exact h6
  refine le_trans (sum_le_sum (fun τ _ => hterm τ)) (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
  ring

/-- **The second part of (6.2)**: `|D(e)| ≤ K_k/(J n^k)` for every `k`-subset `e` of `V`, with
the explicit constant `Kbal k`. -/
theorem abs_Dfun_le (h : RowsOK F SA ω ℓ) (hC : 0 < C) (h1 : 2 * J * m ≤ Fintype.card V)
    (h2 : Fintype.card V < 4 * J * m) (hn : 4 * k ≤ Fintype.card V) (e : Finset V)
    (he : e.card = k) :
    |Dfun α F SA ω e| ≤ Kbal k / ((J : ℝ) * (Fintype.card V : ℝ) ^ k) := by
  have hk := h.hk
  have hJ := h.hJ
  have hhm : 0 < hm := by
    have := NeZero.pos m
    have := h.hm2
    omega
  have hxJ : (k - 1) * m ≤ J * m := Nat.mul_le_mul_right m (by omega)
  have h1' : 2 * J * m = 2 * (J * m) := by ring
  have hs : k ≤ Fintype.card V - (k - 1) * m := by omega
  have hnpos : 0 < Fintype.card V := by omega
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hnpos
  have hJR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hBpos : (0 : ℝ) < (Fintype.card (RRow k J hm C) : ℝ) := by
    exact_mod_cast card_rrow_pos h hC
  have hPpos : (0 : ℝ) < (J.descFactorial (k - 1) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.2 (by omega)
  have hrowpos : (0 : ℝ) < (hm : ℝ) ^ (k - 2) * (C : ℝ) := by
    have : (0 : ℝ) < (hm : ℝ) := by exact_mod_cast hhm
    have : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
    positivity
  have hBcast : (Fintype.card (RRow k J hm C) : ℝ) =
      (J.descFactorial (k - 1) : ℝ) * ((hm : ℝ) ^ (k - 2) * (C : ℝ)) := by
    rw [card_rrow]
    push_cast
    ring
  -- the proportion `θ` of the pools which do not contain `e` in their interiors
  set G : ℕ := (univ.filter fun g : Pool k J => e ⊆ interior α g).card with hG
  set G' : ℕ := (univ.filter fun g : Pool k J => ¬ e ⊆ interior α g).card with hG'
  have hGG : G + G' = J.descFactorial (k - 1) := by
    rw [hG, hG', card_filter_add_card_filter_not, card_univ, card_pool]
  have hG'le : J * G' ≤ k * ((k - 1) * J.descFactorial (k - 1)) := by
    have := card_pools_not_interior (k := k) α e
    rw [he] at this
    exact this
  set θ : ℝ := (G' : ℝ) / (J.descFactorial (k - 1) : ℝ) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hPpos]
    exact_mod_cast (by omega : G' ≤ J.descFactorial (k - 1))
  have hθJ : θ * (J : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
    rw [hθ, div_mul_eq_mul_div, div_le_iff₀ hPpos]
    have h3 : (J : ℝ) * (G' : ℝ) ≤
        (k : ℝ) * (((k - 1 : ℕ) : ℝ) * (J.descFactorial (k - 1) : ℝ)) := by
      exact_mod_cast hG'le
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h3
    linarith
  have hGθ : (G : ℝ) = (1 - θ) * (J.descFactorial (k - 1) : ℝ) := by
    rw [hθ]
    have h3 : (G : ℝ) + (G' : ℝ) = (J.descFactorial (k - 1) : ℝ) := by exact_mod_cast hGG
    field_simp
    linarith
  -- the decomposition of `μ_0(e)`
  have hmu : mu0 α F SA ω e =
      (1 - θ) * (((Fintype.card V - m * (2 * (k - 1)) : ℕ) : ℝ) / (Fintype.card V : ℝ)) *
        (1 / ((Fintype.card V - (k - 1) * m).choose k : ℝ)) +
      bdWin α F SA ω 0 e / ((Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ)) := by
    unfold mu0
    rw [expWin_zero_eq α h e he hs, card_rows_interior α e, add_div]
    congr 1
    rw [hBcast, Nat.cast_mul, hGθ]
    push_cast
    field_simp
  have hmain := main_term_le (k := k) (n := Fintype.card V) (m := m) (J := J) (by omega) hJ h1
    hn θ hθ0 hθ1 hθJ
  have hbd := bdWin_zero_le α h hC h1 h2 hn e he
  have hbd0 : 0 ≤ bdWin α F SA ω 0 e /
      ((Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ)) :=
    div_nonneg (bdWin_zero_nonneg α e) (by positivity)
  unfold Dfun
  rw [hmu]
  have hK : Kbal k / ((J : ℝ) * (Fintype.card V : ℝ) ^ k) =
      (k.factorial : ℝ) * 4 ^ k * (2 * (k : ℝ) ^ 2) / ((J : ℝ) * (Fintype.card V : ℝ) ^ k) +
        2 * ((k : ℝ) - 1) * Kbd k / ((J : ℝ) * (Fintype.card V : ℝ) ^ k) := by
    unfold Kbal
    rw [add_div]
  rw [hK]
  have habs := abs_le.1 hmain
  rw [abs_le]
  constructor <;> linarith [habs.1, habs.2]

end TCF.Section6
