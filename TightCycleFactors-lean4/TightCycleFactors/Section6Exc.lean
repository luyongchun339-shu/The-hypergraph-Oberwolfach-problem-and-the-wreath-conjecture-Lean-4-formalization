/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section6Exc.lean`: the exceptional windows in Lemma 5.1 (i).

"The exceptional windows contribute `o(1)` to this number".

"The windows with anchors and the exceptional windows are not affected by the bias.  …  A row
has `o(n)` exceptional windows without anchors, each of which is equal to `e` with probability
at most `\binom sk^{-1}`, so these windows contribute `o(1)`.  The exceptional windows with
anchors are the boundary windows at the marked gaps.  Such a window can be equal to `e` only if
its anchors are those of a slot whose anchors lie in `e` …, and the number of such slots is
bounded.  …  By (5.7), there are `o(n^{k-j})` such rows, and, in each of them, the `k-j` letters
of the window are the other vertices of `e` with probability `\binom s{k-j}^{-1}`.  Hence, these
windows contribute `o(1)` as well".

* `excWin ε e`: the expected number of exceptional windows of the reserved rows which are equal
  to `e`.
* `excWin_bias_eq`: the exceptional windows are not affected by the bias.
* `excWin_le`: the contribution of the exceptional windows is at most `K (E₁ + Λ)/n`, where
  `E₁` is a bound for the number of vertices of the exceptional pieces of a row, `Λ` is a bound
  for the number of rows of a line (along which the coordinate `c` varies) in which a given gap
  is marked, and `K = Kexc k J` only depends on `k` and `J`.  By Stage 2, `E₁ = o(n)` and
  `Λ = o(n)`.
-/
module

public import TightCycleFactors.Section6Law

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section6

open Section5 Section5.UnitData

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ} [NeZero m]

variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ}

/-- The expected number of exceptional windows of the reserved rows which are equal to `e`. -/
noncomputable def excWin (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (ε : (Fin (2 * k) → V) → ℝ)
    (e : Finset V) : ℝ :=
  ∑ i, ∑ φ, fillP α F SA ω ε i φ *
    (((excWins (rowData F SA i (ω i))).filter fun w => w.image φ = e).card : ℝ)

/-- The exceptional windows of a row are not affected by the bias. -/
lemma sum_fills_exc (h : RowsOK F SA ω ℓ) {ε : (Fin (2 * k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (i : RRow k J hm C) (e : Finset V) :
    ∑ φ ∈ rowFills α F SA ω i,
        (((excWins (rowData F SA i (ω i))).filter fun w => w.image φ = e).card : ℝ) *
          rowW F SA ω ε i φ =
      ∑ w ∈ excWins (rowData F SA i (ω i)),
        (((rowFills α F SA ω i).filter fun φ : Equiv.Perm V => w.image φ = e).card : ℝ) := by
  have hk0 : 0 < k := by have := h.hk; omega
  have h1 : ∀ φ : Equiv.Perm V,
      (((excWins (rowData F SA i (ω i))).filter fun w => w.image φ = e).card : ℝ) *
        rowW F SA ω ε i φ =
      ∑ w ∈ excWins (rowData F SA i (ω i)),
        (if w.image φ = e then (1 : ℝ) else 0) * rowW F SA ω ε i φ := by
    intro φ
    rw [card_filter_cast, sum_mul]
  simp only [h1]
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  exact sum_bias_window_inv (h.segSys i) hk0 hε
    (ancMap (rowData F SA i (ω i)) (rowAnc α i (ω i).2)) w e
    (fun σ hσ => excWin_inv (h.valid i) (h.hu i) hk0 hw hσ)

/-- "The windows with anchors and the exceptional windows are not affected by the bias." -/
theorem excWin_bias_eq (h : RowsOK F SA ω ℓ) {ε : (Fin (2 * k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (e : Finset V) :
    excWin α F SA ω ε e = excWin α F SA ω 0 e := by
  unfold excWin
  apply sum_congr rfl
  intro i _
  rw [sum_fillP_mul α ε i (fun φ => (((excWins (rowData F SA i (ω i))).filter
      fun w => w.image φ = e).card : ℝ)),
    sum_fillP_mul α 0 i (fun φ => (((excWins (rowData F SA i (ω i))).filter
      fun w => w.image φ = e).card : ℝ)),
    sum_fills_exc α h hε i e, sum_fills_exc α h (ε := 0) (fun T => by simp) i e]

/-- The exceptional windows of one row. -/
lemma row_exc_le (h : RowsOK F SA ω ℓ) (i : RRow k J hm C) (e : Finset V) (he : e.card = k)
    (hs : k ≤ Fintype.card V - (k - 1) * m) (E₁ : ℕ)
    (hexc : (excVerts (rowData F SA i (ω i))).card ≤ E₁) :
    ∑ w ∈ excWins (rowData F SA i (ω i)),
        (((rowFills α F SA ω i).filter fun φ : Equiv.Perm V => w.image φ = e).card : ℝ) /
          ((Fintype.card V - (k - 1) * m).factorial : ℝ) ≤
      (k : ℝ) * (E₁ : ℝ) * (1 / ((Fintype.card V - (k - 1) * m).choose k : ℝ)) +
        ∑ τ : BType k, ∑ z ∈ markOf F SA i (ω i),
          (if (slotAnchors i.1 τ i.2.1 z).map α ⊆ e then
            1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) else 0) := by
  have hk := h.hk
  have hk0 : 0 < k := by omega
  have hfac := factorial_pos_real (Fintype.card V - (k - 1) * m)
  have hCk : (0 : ℝ) < ((Fintype.card V - (k - 1) * m).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hs
  set R := rowData F SA i (ω i) with hR
  rw [← sum_sdiff (inter_subset_left : excWins R ∩ bdEdges R ⊆ excWins R)]
  apply add_le_add
  · -- the exceptional windows without anchors
    have h1 : ∀ w ∈ excWins R \ (excWins R ∩ bdEdges R),
        (((rowFills α F SA ω i).filter fun φ : Equiv.Perm V => w.image φ = e).card : ℝ) /
          ((Fintype.card V - (k - 1) * m).factorial : ℝ) ≤
        1 / ((Fintype.card V - (k - 1) * m).choose k : ℝ) := by
      intro w hw
      rw [mem_sdiff, mem_inter, not_and] at hw
      have hw1 : w ∈ R.F.edges := (mem_filter.1 hw.1).1
      have hd := disjoint_ancSrc_of_notMem_bdEdges (h.valid i) (h.hu i) hk0 hw1 (hw.2 hw.1)
      have hwk : w.card = k := R.F.isKGraph_edges w hw1
      have h2 := card_free_window (h.injOn α i) w hd e (by rw [he, hwk])
      rw [hwk, h.card_ancSrc i] at h2
      have h3 : ((rowFills α F SA ω i).filter fun φ : Equiv.Perm V => w.image φ = e).card *
          (Fintype.card V - (k - 1) * m).choose k ≤
          (Fintype.card V - (k - 1) * m).factorial := by
        have h4 : ((rowFills α F SA ω i).filter fun φ : Equiv.Perm V => w.image φ = e).card *
            (Fintype.card V - (k - 1) * m).choose k =
            if Disjoint e ((ancSrc R).image (ancMap R (rowAnc α i (ω i).2))) then
              (Fintype.card V - (k - 1) * m).factorial else 0 := h2
        rw [h4]
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _
      rw [div_le_div_iff₀ hfac hCk, one_mul]
      exact_mod_cast h3
    refine le_trans (sum_le_card_nsmul _ _ _ h1) ?_
    rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h5 : (excWins R \ (excWins R ∩ bdEdges R)).card ≤ k * E₁ :=
      le_trans (card_le_card sdiff_subset)
        (le_trans (card_excWins_le hk0) (Nat.mul_le_mul_left k hexc))
    exact_mod_cast h5
  · -- the boundary windows at the marked gaps
    set Idx : Finset (ℕ × BType k) :=
      ((range m).filter fun q => R.D.IsLast q) ×ˢ (univ : Finset (BType k)) with hIdx
    have hsub : excWins R ∩ bdEdges R ⊆ Idx.image fun p => bwin R p.1 p.2 := by
      intro w hw
      rw [mem_inter] at hw
      obtain ⟨⟨q, τ⟩, hp, rfl⟩ := mem_image.1 hw.2
      rw [mem_product, mem_range] at hp
      have hlast := isLast_of_bwin_exc (h.valid i) (h.hu i) hp.1 τ (mem_filter.1 hw.1).2
      exact mem_image.2 ⟨(q, τ), mem_product.2
        ⟨mem_filter.2 ⟨mem_range.2 hp.1, hlast⟩, mem_univ _⟩, rfl⟩
    have hinj : Set.InjOn (fun p : ℕ × BType k => bwin R p.1 p.2) (Idx : Set (ℕ × BType k)) :=
      (bwin_injOn (h.valid i) (h.hu i) hk0).mono (by
        intro p hp
        rw [mem_coe, hIdx, mem_product, mem_filter] at hp
        exact mem_coe.2 (mem_product.2 ⟨hp.1.1, hp.2⟩))
    have h1 : ∑ w ∈ excWins R ∩ bdEdges R,
        (((rowFills α F SA ω i).filter fun φ : Equiv.Perm V => w.image φ = e).card : ℝ) /
          ((Fintype.card V - (k - 1) * m).factorial : ℝ) ≤
        ∑ p ∈ Idx, (bdCnt α F SA ω i p.1 p.2 e : ℝ) /
          ((Fintype.card V - (k - 1) * m).factorial : ℝ) := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => by positivity)) ?_
      rw [sum_image hinj]
      rfl
    refine le_trans h1 ?_
    rw [hIdx, sum_product, sum_comm]
    apply sum_le_sum
    intro τ _
    -- the gaps of the slots of these windows are marked
    set G : ZMod m → ℝ := fun z => if (slotAnchors i.1 τ i.2.1 z).map α ⊆ e then
      1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) else 0 with hG
    have hG0 : ∀ z, 0 ≤ G z := by
      intro z
      show (0 : ℝ) ≤ if (slotAnchors i.1 τ i.2.1 z).map α ⊆ e then
        1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) else 0
      split_ifs <;> positivity
    have h2 : ∑ q ∈ (range m).filter (fun q => R.D.IsLast q),
        (bdCnt α F SA ω i q τ e : ℝ) / ((Fintype.card V - (k - 1) * m).factorial : ℝ) ≤
        ∑ q ∈ (range m).filter (fun q => R.D.IsLast q),
          G (zOf R (bsum m i.2.1) (ω i).2 q τ) := by
      apply sum_le_sum
      intro q hq
      rw [mem_filter, mem_range] at hq
      exact bdCnt_le α h i hq.1 τ e hs
    refine le_trans h2 ?_
    have hzinj : Set.InjOn (fun q => zOf R (bsum m i.2.1) (ω i).2 q τ)
        (((range m).filter fun q => R.D.IsLast q : Finset ℕ) : Set ℕ) := by
      intro q hq q' hq' hqq
      rw [mem_coe, mem_filter, mem_range] at hq hq'
      exact zOf_inj (m := m) R (h.valid i) rfl (h.unit _) (ω i).2 τ q hq.1 q' hq'.1 hqq
    rw [← sum_image (f := G) hzinj]
    apply sum_le_sum_of_subset_of_nonneg
    · intro z hz
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hz
      rw [mem_filter, mem_range] at hq
      exact zOf_mem_marked (m := m) R (h.valid i) rfl (bsum m i.2.1) (ω i).2 hq.1 hq.2 τ
    · intro z _ _
      exact hG0 z

/-- The constant of the exceptional windows. -/
noncomputable def Kexc (k J : ℕ) : ℝ :=
  2 * (k : ℝ) * (k : ℝ) ^ k * (J : ℝ) ^ k * (k.factorial : ℝ) * 4 ^ k

/-- **The exceptional windows in Lemma 5.1 (i)**: "The exceptional windows contribute `o(1)` to
this number."  The contribution is at most `Kexc k J · (E₁ + Λ)/n`, where the exceptional pieces
of every row have at most `E₁` vertices and every gap is marked in at most `Λ` rows of every
line of rows along which the coordinate `c` varies (the property (M1) of Stage 2); `B ≤ n^{k-1}`
is the number of reserved rows. -/
theorem excWin_le (h : RowsOK F SA ω ℓ) (h1 : 2 * J * m ≤ Fintype.card V)
    (hn : 4 * k ≤ Fintype.card V)
    (hBn : (Fintype.card (RRow k J hm C) : ℝ) ≤ (Fintype.card V : ℝ) ^ (k - 1)) (E₁ : ℕ)
    (hexc : ∀ i, (excVerts (rowData F SA i (ω i))).card ≤ E₁) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hM1 : ∀ (g : Pool k J) (b : BCoord k hm) (z : ZMod m),
      ((univ.filter fun c' : Fin C => z ∈ markOf F SA (g, (b, c')) (ω (g, (b, c')))).card : ℝ) ≤
        Λ)
    {ε : (Fin (2 * k) → V) → ℝ} (hε : ∀ T, ε (tau T) = - ε T) (e : Finset V)
    (he : e.card = k) :
    excWin α F SA ω ε e ≤ Kexc k J * ((E₁ : ℝ) + Λ) / (Fintype.card V : ℝ) := by
  have hk := h.hk
  have hJ := h.hJ
  have hm2 := h.hm2
  have hk0 : 0 < k := by omega
  have hxJ : (k - 1) * m ≤ J * m := Nat.mul_le_mul_right m (by omega)
  have h1' : 2 * J * m = 2 * (J * m) := by ring
  have hmJ : m ≤ J * m := Nat.le_mul_of_pos_left m (by omega)
  have hs : k ≤ Fintype.card V - (k - 1) * m := by omega
  have hnpos : 0 < Fintype.card V := by omega
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hnpos
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  have hJR : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 1 ≤ J)
  have hhmn : (hm : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : hm ≤ Fintype.card V)
  have hfac := factorial_pos_real (Fintype.card V - (k - 1) * m)
  have hkf := factorial_pos_real k
  have hB0 : (0 : ℝ) ≤ (Fintype.card (RRow k J hm C) : ℝ) := Nat.cast_nonneg _
  have hE0 : (0 : ℝ) ≤ (E₁ : ℝ) := Nat.cast_nonneg _
  rw [excWin_bias_eq α h hε e]
  -- the sum over the rows
  have hrows : excWin α F SA ω 0 e ≤
      ∑ i : RRow k J hm C, ((k : ℝ) * (E₁ : ℝ) *
        (1 / ((Fintype.card V - (k - 1) * m).choose k : ℝ)) +
        ∑ τ : BType k, ∑ z ∈ markOf F SA i (ω i),
          (if (slotAnchors i.1 τ i.2.1 z).map α ⊆ e then
            1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) else 0)) := by
    unfold excWin
    apply sum_le_sum
    intro i _
    rw [sum_fillP_mul α 0 i (fun φ => (((excWins (rowData F SA i (ω i))).filter
        fun w => w.image φ = e).card : ℝ)),
      sum_fills_exc α h (ε := 0) (fun T => by simp) i e, mul_sum]
    refine le_trans (le_of_eq ?_) (row_exc_le α h i e he hs E₁ (hexc i))
    apply sum_congr rfl
    intro w _
    ring
  refine le_trans hrows ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_comm]
  -- the first term
  have hT1 : (Fintype.card (RRow k J hm C) : ℝ) * ((k : ℝ) * (E₁ : ℝ) *
      (1 / ((Fintype.card V - (k - 1) * m).choose k : ℝ))) ≤
      (k : ℝ) * (k.factorial : ℝ) * 4 ^ k * (E₁ : ℝ) / (Fintype.card V : ℝ) := by
    have h3 := inv_choose_le (s := Fintype.card V - (k - 1) * m) (n := Fintype.card V) (j := k)
      hnpos (by omega)
    have h4 : (Fintype.card V : ℝ) ^ k = (Fintype.card V : ℝ) ^ (k - 1) * (Fintype.card V : ℝ) := by
      rw [← pow_succ]
      congr 1
      omega
    calc (Fintype.card (RRow k J hm C) : ℝ) * ((k : ℝ) * (E₁ : ℝ) *
          (1 / ((Fintype.card V - (k - 1) * m).choose k : ℝ)))
        ≤ (Fintype.card V : ℝ) ^ (k - 1) * ((k : ℝ) * (E₁ : ℝ) *
            ((k.factorial : ℝ) * 4 ^ k / (Fintype.card V : ℝ) ^ k)) := by
          apply mul_le_mul hBn _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (k : ℝ) * (k.factorial : ℝ) * 4 ^ k * (E₁ : ℝ) / (Fintype.card V : ℝ) := by
          rw [h4]
          field_simp
  -- the terms of the types
  have hT2 : ∀ τ : BType k, ∑ i : RRow k J hm C, ∑ z ∈ markOf F SA i (ω i),
      (if (slotAnchors i.1 τ i.2.1 z).map α ⊆ e then
        1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) else 0) ≤
      (k : ℝ) ^ k * (J : ℝ) ^ k * (k.factorial : ℝ) * 4 ^ k * Λ / (Fintype.card V : ℝ) := by
    intro τ
    have hj1 := τ.one_le_j
    have hj2 := τ.j_le
    set c : ℝ := 1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) with hc
    have hc0 : 0 ≤ c := by positivity
    -- the rows of a line in which the gap is marked
    have e1 : ∑ i : RRow k J hm C, ∑ z ∈ markOf F SA i (ω i),
        (if (slotAnchors i.1 τ i.2.1 z).map α ⊆ e then c else 0) =
        ∑ g : Pool k J, ∑ b : BCoord k hm, ∑ z : ZMod m,
          (if (slotAnchors g τ b z).map α ⊆ e then c else 0) *
            ((univ.filter fun c' : Fin C =>
              z ∈ markOf F SA (g, (b, c')) (ω (g, (b, c')))).card : ℝ) := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro g _
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro b _
      have e2 : ∀ c' : Fin C, ∑ z ∈ markOf F SA (g, (b, c')) (ω (g, (b, c'))),
          (if (slotAnchors g τ b z).map α ⊆ e then c else 0) =
          ∑ z : ZMod m, if z ∈ markOf F SA (g, (b, c')) (ω (g, (b, c'))) then
            (if (slotAnchors g τ b z).map α ⊆ e then c else 0) else 0 := by
        intro c'
        rw [sum_ite_mem, univ_inter]
      show ∑ c' : Fin C, ∑ z ∈ markOf F SA (g, (b, c')) (ω (g, (b, c'))),
        (if (slotAnchors g τ b z).map α ⊆ e then c else 0) = _
      simp only [e2]
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      rw [card_filter_cast, mul_sum]
      apply sum_congr rfl
      intro c' _
      split_ifs <;> simp
    have e3 : ∑ g : Pool k J, ∑ b : BCoord k hm, ∑ z : ZMod m,
        (if (slotAnchors g τ b z).map α ⊆ e then c else 0) *
          ((univ.filter fun c' : Fin C =>
            z ∈ markOf F SA (g, (b, c')) (ω (g, (b, c')))).card : ℝ) ≤
        ∑ g : Pool k J, ∑ b : BCoord k hm, ∑ z : ZMod m,
          (if (slotAnchors g τ b z).map α ⊆ e then (1 : ℝ) else 0) * (c * Λ) := by
      apply sum_le_sum
      intro g _
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro z _
      split_ifs
      · rw [one_mul]
        exact mul_le_mul_of_nonneg_left (hM1 g b z) hc0
      · rw [zero_mul, zero_mul]
    have e4 : ∑ g : Pool k J, ∑ b : BCoord k hm, ∑ z : ZMod m,
        (if (slotAnchors g τ b z).map α ⊆ e then (1 : ℝ) else 0) * (c * Λ) =
        ((univ.filter fun p : Pool k J × BCoord k hm × ZMod m =>
          (slotAnchors p.1 τ p.2.1 p.2.2).map α ⊆ e).card : ℝ) * (c * Λ) := by
      rw [card_filter_cast, Fintype.sum_prod_type, sum_mul]
      apply sum_congr rfl
      intro g _
      rw [Fintype.sum_prod_type, sum_mul]
      apply sum_congr rfl
      intro b _
      rw [sum_mul]
    rw [e1]
    refine le_trans e3 ?_
    rw [e4]
    have h4 := card_slot_triples_le (J := J) (by omega : 2 ≤ k) hm2 α τ e
    rw [he] at h4
    have h4R : ((univ.filter fun p : Pool k J × BCoord k hm × ZMod m =>
        (slotAnchors p.1 τ p.2.1 p.2.2).map α ⊆ e).card : ℝ) ≤
        (k : ℝ) ^ τ.j * ((J : ℝ) ^ (k - 1 - τ.j) * (hm : ℝ) ^ (k - 1 - τ.j)) := by
      exact_mod_cast h4
    have h5 := inv_choose_le (s := Fintype.card V - (k - 1) * m) (n := Fintype.card V)
      (j := k - τ.j) hnpos (by omega)
    -- numerical estimate
    have hkj : (k : ℝ) ^ τ.j ≤ (k : ℝ) ^ k := pow_le_pow_right₀ hkR (by omega)
    have hJa : (J : ℝ) ^ (k - 1 - τ.j) ≤ (J : ℝ) ^ k := pow_le_pow_right₀ hJR (by omega)
    have hhma : (hm : ℝ) ^ (k - 1 - τ.j) ≤ (Fintype.card V : ℝ) ^ (k - 1 - τ.j) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hhmn _
    have hfj : ((k - τ.j).factorial : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le k τ.j)
    have h4j : (4 : ℝ) ^ (k - τ.j) ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le k τ.j)
    have hnpow : (Fintype.card V : ℝ) ^ (k - τ.j) =
        (Fintype.card V : ℝ) ^ (k - 1 - τ.j) * (Fintype.card V : ℝ) := by
      rw [← pow_succ]
      congr 1
      omega
    calc ((univ.filter fun p : Pool k J × BCoord k hm × ZMod m =>
          (slotAnchors p.1 τ p.2.1 p.2.2).map α ⊆ e).card : ℝ) * (c * Λ)
        ≤ ((k : ℝ) ^ k * ((J : ℝ) ^ k * (Fintype.card V : ℝ) ^ (k - 1 - τ.j))) *
            (((k.factorial : ℝ) * 4 ^ k / (Fintype.card V : ℝ) ^ (k - τ.j)) * Λ) := by
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · refine le_trans h4R ?_
            gcongr
          · apply mul_le_mul_of_nonneg_right _ hΛ
            refine le_trans h5 ?_
            gcongr
      _ = (k : ℝ) ^ k * (J : ℝ) ^ k * (k.factorial : ℝ) * 4 ^ k * Λ / (Fintype.card V : ℝ) := by
          rw [hnpow]
          field_simp
  refine le_trans (add_le_add hT1 (sum_le_sum (fun τ _ => hT2 τ))) ?_
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  unfold Kexc
  have hk1 : ((2 * (k - 1) : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast (by omega : 2 * (k - 1) ≤ 2 * k)
  have hkk : (1 : ℝ) ≤ (k : ℝ) ^ k * (J : ℝ) ^ k := by
    have h3 : (1 : ℝ) ≤ (k : ℝ) ^ k := one_le_pow₀ hkR
    have h4 : (1 : ℝ) ≤ (J : ℝ) ^ k := one_le_pow₀ hJR
    nlinarith
  set A : ℝ := (k : ℝ) ^ k * (J : ℝ) ^ k with hA
  set P : ℝ := (k.factorial : ℝ) * 4 ^ k with hP
  have hPpos : 0 < P := by positivity
  have hstep : (k : ℝ) * (k.factorial : ℝ) * 4 ^ k * (E₁ : ℝ) / (Fintype.card V : ℝ) +
      ((2 * (k - 1) : ℕ) : ℝ) *
        ((k : ℝ) ^ k * (J : ℝ) ^ k * (k.factorial : ℝ) * 4 ^ k * Λ / (Fintype.card V : ℝ)) =
      ((k : ℝ) * P * (E₁ : ℝ) + ((2 * (k - 1) : ℕ) : ℝ) * (A * P * Λ)) /
        (Fintype.card V : ℝ) := by
    rw [hA, hP]
    field_simp
  rw [hstep]
  apply div_le_div_of_nonneg_right _ hnR.le
  have hgoal : 2 * (k : ℝ) * (k : ℝ) ^ k * (J : ℝ) ^ k * (k.factorial : ℝ) * 4 ^ k *
      ((E₁ : ℝ) + Λ) = 2 * (k : ℝ) * A * P * (E₁ : ℝ) + 2 * (k : ℝ) * A * P * Λ := by
    rw [hA, hP]
    ring
  rw [hgoal]
  have hx1 : (k : ℝ) * P * (E₁ : ℝ) ≤ 2 * (k : ℝ) * A * P * (E₁ : ℝ) := by
    have h3 : (k : ℝ) * P * (E₁ : ℝ) * 1 ≤ (k : ℝ) * P * (E₁ : ℝ) * (2 * A) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hx2 : ((2 * (k - 1) : ℕ) : ℝ) * (A * P * Λ) ≤ 2 * (k : ℝ) * A * P * Λ := by
    have h3 := mul_le_mul_of_nonneg_right hk1 (by positivity : (0 : ℝ) ≤ A * P * Λ)
    linarith
  linarith

end TCF.Section6
