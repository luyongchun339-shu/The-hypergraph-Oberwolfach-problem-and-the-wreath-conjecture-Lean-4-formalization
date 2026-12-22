/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section6Mass.lean`: equation (5.8) of Stage 4 and the property (ii) of Lemma 5.1, in
terms of the windows of the reserved rows, and the summary of Lemma 5.1.

"Let `f` be an encoding at a slot `σ` with `j` anchors and pool `g`.  The boundary window at `σ`
of each of the `m_σ` words concerned contains `k-j` letters, which form a uniformly random
`(k-j)`-subset of `I_g`, and so `μ_f = m_σ \binom s{k-j}^{-1}`.   (5.8)
…
For (ii), consider first an encoding `f` at a slot `σ` with `j` anchors.  The boundary windows
are distributed as in the uniform filling, so `μ_f = m_σ \binom s{k-j}^{-1}`, which is `Ω(1)` by
(5.7).  Consider now the internal encoding of a `k`-subset `e` of `V`.  It describes the windows
equal to `e` which have no anchors and are not exceptional.  By (i), its mass is at least
`3B/(4M_0) - o(1)`, which is `Ω(1)`, since `B = Ω(M_0)`."

The masses are expressed here by the windows which the encodings describe:

* `intWin ε e`: the expected number of the windows of the reserved rows which are equal to `e`,
  have no anchors and are not exceptional (the mass of the internal encoding of `e`);
  `intWin_ge`: it is at least `3B/(4M_0)` minus the contribution of the exceptional windows.
* `slotUnit`, `prob_bwLet`, `slot_mass`: equation (5.8) — in every row in which the slot occurs,
  the letters of the boundary window at the slot form a given `(k-j)`-subset of `I_g` with
  probability `\binom s{k-j}^{-1}`, also in the biased filling; the sum over the `m_σ` rows in
  which the gap of the slot is not marked is `m_σ \binom s{k-j}^{-1}`.
* `slot_mass_ge`: this is `Ω(1)` by (5.7).
* `lemma_5_1`: the summary of Lemma 5.1.

(The description of the windows by the placements of the design of Stage 3, that is, the
identification of these numbers with the masses `μ_f` of the encodings as they are defined
through placements, is not part of this file.)
-/
module

public import TightCycleFactors.Section6Exc

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section6

open Section5 Section5.UnitData

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ} [NeZero m]

variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ}

/-! ## The windows without anchors which are not exceptional -/

/-- The expected number of the windows of the reserved rows which are equal to `e`, have no
anchors and are not exceptional: "the internal encoding of a `k`-subset `e` of `V` … describes
the windows equal to `e` which have no anchors and are not exceptional." -/
noncomputable def intWin (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (ε : (Fin (2 * k) → V) → ℝ)
    (e : Finset V) : ℝ :=
  ∑ i, ∑ φ, fillP α F SA ω ε i φ *
    ((((F i).edges \ (bdEdges (rowData F SA i (ω i)) ∪
      excWins (rowData F SA i (ω i)))).filter fun w => w.image φ = e).card : ℝ)

/-- Every window has anchors, is exceptional, or is described by an internal encoding. -/
theorem expWin_le_add {ε : (Fin (2 * k) → V) → ℝ} (hε1 : ∀ T, |ε T| ≤ 1) (e : Finset V) :
    expWin α F SA ω ε e ≤ intWin α F SA ω ε e + bdWin α F SA ω ε e + excWin α F SA ω ε e := by
  unfold expWin intWin bdWin excWin
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro φ _
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (fillP_nonneg α hε1 i φ)
  have h1 : (F i).edges.filter (fun w => w.image φ = e) ⊆
      (((F i).edges \ (bdEdges (rowData F SA i (ω i)) ∪
        excWins (rowData F SA i (ω i)))).filter fun w => w.image φ = e) ∪
      ((bdEdges (rowData F SA i (ω i))).filter fun w => w.image φ = e) ∪
      ((excWins (rowData F SA i (ω i))).filter fun w => w.image φ = e) := by
    intro w hw
    rw [mem_filter] at hw
    simp only [mem_union, mem_filter, mem_sdiff, not_or]
    by_cases hb : w ∈ bdEdges (rowData F SA i (ω i))
    · exact Or.inl (Or.inr ⟨hb, hw.2⟩)
    · by_cases hx : w ∈ excWins (rowData F SA i (ω i))
      · exact Or.inr ⟨hx, hw.2⟩
      · exact Or.inl (Or.inl ⟨⟨hw.1, hb, hx⟩, hw.2⟩)
  have h2 := le_trans (card_le_card h1)
    (le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _))
  unfold winCount
  exact_mod_cast h2

/-- **Lemma 5.1 (ii) for the internal encodings**: "By (i), its mass is at least
`3B/(4M_0) - o(1)`". -/
theorem intWin_ge {ε : (Fin (2 * k) → V) → ℝ} (hε1 : ∀ T, |ε T| ≤ 1) (e : Finset V) {X Y : ℝ}
    (hexp : expWin α F SA ω ε e = X) (hbd : bdWin α F SA ω ε e ≤ X / 4)
    (hexc : excWin α F SA ω ε e ≤ Y) : 3 * X / 4 - Y ≤ intWin α F SA ω ε e := by
  have h1 := expWin_le_add α (F := F) (SA := SA) (ω := ω) hε1 e
  linarith

/-! ## Equation (5.8) -/

lemma exists_unit_zOf (h : RowsOK F SA ω ℓ) (i : RRow k J hm C) (τ : BType k) (z : ZMod m) :
    ∃ q, q < m ∧ zOf (rowData F SA i (ω i)) (bsum m i.2.1) (ω i).2 q τ = z := by
  have hinj : Set.InjOn (fun q => zOf (rowData F SA i (ω i)) (bsum m i.2.1) (ω i).2 q τ)
      (range m : Set ℕ) := by
    intro q hq q' hq' hqq
    rw [mem_coe, mem_range] at hq hq'
    exact zOf_inj (m := m) (rowData F SA i (ω i)) (h.valid i) rfl (h.unit _) (ω i).2 τ q hq q'
      hq' hqq
  have h1 : (range m).image
      (fun q => zOf (rowData F SA i (ω i)) (bsum m i.2.1) (ω i).2 q τ) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, card_range, ZMod.card]
  have h2 : z ∈ (range m).image
      (fun q => zOf (rowData F SA i (ω i)) (bsum m i.2.1) (ω i).2 q τ) := by
    rw [h1]
    exact mem_univ z
  obtain ⟨q, hq, hqz⟩ := mem_image.1 h2
  exact ⟨q, mem_range.1 hq, hqz⟩

open Classical in
/-- The unit of the reserved row `i` whose boundary window of type `τ` has the anchors of the
slot of this type at the gap `z`: "In each reserved row in which `σ` occurs, there is exactly one
window of the type specified by `σ` with these anchors." -/
noncomputable def slotUnit (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (i : RRow k J hm C) (τ : BType k)
    (z : ZMod m) : ℕ :=
  if hz : ∃ q, q < m ∧ zOf (rowData F SA i (ω i)) (bsum m i.2.1) (ω i).2 q τ = z then
    Classical.choose hz
  else 0

lemma slotUnit_spec (h : RowsOK F SA ω ℓ) (i : RRow k J hm C) (τ : BType k) (z : ZMod m) :
    slotUnit F SA ω i τ z < m ∧
      zOf (rowData F SA i (ω i)) (bsum m i.2.1) (ω i).2 (slotUnit F SA ω i τ z) τ = z := by
  have hz := exists_unit_zOf h i τ z
  unfold slotUnit
  rw [dite_eq_left hz]
  exact Classical.choose_spec hz

/-- **The boundary windows in the biased filling**: "The boundary window at `σ` of each of the
… words concerned contains `k-j` letters, which form a uniformly random `(k-j)`-subset of
`I_g`"; "The boundary windows are distributed as in the uniform filling". -/
theorem prob_bwLet (h : RowsOK F SA ω ℓ) {ε : (Fin (2 * k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (i : RRow k J hm C) {q : ℕ} (hq : q < m) (τ : BType k)
    (E : Finset V) (hE : E ⊆ interior α i.1) (hEc : E.card = k - τ.j)
    (hs : k ≤ Fintype.card V - (k - 1) * m) :
    ∑ φ, fillP α F SA ω ε i φ *
        (if (bwLet (rowData F SA i (ω i)) q τ).image φ = E then (1 : ℝ) else 0) =
      1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) := by
  have hk0 : 0 < k := by have := h.hk; omega
  have hfac := factorial_pos_real (Fintype.card V - (k - 1) * m)
  have hj2 := τ.j_le
  set R := rowData F SA i (ω i) with hR
  set A : Finset V := bwTgt R (rowAnc α i (ω i).2) q τ with hA
  have himg := image_bwAnc (h.valid i) (h.hu i) (rowAnc α i (ω i).2) hq τ
  -- the anchors of the window lie outside the interior
  have hAimg : A ⊆ (ancSrc R).image (ancMap R (rowAnc α i (ω i).2)) := by
    rw [hA, ← himg]
    exact image_subset_image (bwAnc_subset (h.valid i) hq τ)
  have hEdis : Disjoint E ((ancSrc R).image (ancMap R (rowAnc α i (ω i).2))) := by
    rw [h.image_ancMap α i, disjoint_left]
    intro x hx hx'
    exact (mem_sdiff.1 hx').2 (hE hx)
  have hEA : Disjoint A E := by
    rw [disjoint_left]
    intro x hx hx'
    exact disjoint_left.1 hEdis hx' (hAimg hx)
  rw [sum_fillP_mul α ε i]
  -- the letters form `E` if and only if the window is `A ∪ E`
  have h1 : ∀ φ ∈ rowFills α F SA ω i,
      (if (bwLet R q τ).image φ = E then (1 : ℝ) else 0) * rowW F SA ω ε i φ =
      (if (bwin R q τ).image φ = A ∪ E then (1 : ℝ) else 0) * rowW F SA ω ε i φ := by
    intro φ hφ
    have h2 : (bwin R q τ).image φ = A ∪ (bwLet R q τ).image φ := by
      rw [bwin_eq (h.valid i) (h.hu i) hq τ, image_union, hA, ← himg]
      congr 1
      apply image_congr
      intro a ha
      exact mem_fills.1 hφ a (bwAnc_subset (h.valid i) hq τ ha)
    have h3 : Disjoint A ((bwLet R q τ).image φ) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx'
      exact fill_notMem hφ (fun hv' => disjoint_left.1 (bwLet_disjoint (h.valid i) (h.hu i) hq τ)
        hv hv') (hAimg hx)
    have h4 : ((bwLet R q τ).image φ = E) ↔ ((bwin R q τ).image φ = A ∪ E) := by
      rw [h2]
      constructor
      · intro h5
        rw [h5]
      · intro h5
        have h6 : (A ∪ (bwLet R q τ).image φ) \ A = (A ∪ E) \ A := by rw [h5]
        rwa [union_sdiff_cancel_left h3, union_sdiff_cancel_left hEA] at h6
    simp only [h4]
  rw [sum_congr rfl h1]
  have h5 := sum_bias_window_inv (h.segSys i) hk0 hε (ancMap R (rowAnc α i (ω i).2))
    (bwin R q τ) (A ∪ E) (fun σ hσ => bwin_inv (h.valid i) (h.hu i) hk0 hq τ hσ)
  have h5' : ∑ φ ∈ rowFills α F SA ω i,
      (if (bwin R q τ).image φ = A ∪ E then (1 : ℝ) else 0) * rowW F SA ω ε i φ =
      (((rowFills α F SA ω i).filter
        fun φ : Equiv.Perm V => (bwin R q τ).image φ = A ∪ E).card : ℝ) := h5
  rw [h5']
  -- the uniform filling
  have h6 := card_window_eq (h.injOn α i) (bwAnc R q τ) (bwLet R q τ)
    (bwAnc_subset (h.valid i) hq τ) (bwLet_disjoint (h.valid i) (h.hu i) hq τ) (A ∪ E)
    (by rw [himg]; exact subset_union_left)
    (by rw [himg, union_sdiff_cancel_left hEA]; exact hEdis)
    (by rw [himg, union_sdiff_cancel_left hEA, hEc, card_bwLet (h.valid i) (h.hu i) hq τ])
  rw [← bwin_eq (h.valid i) (h.hu i) hq τ, card_bwLet (h.valid i) (h.hu i) hq τ,
    h.card_ancSrc i] at h6
  have hCh : (0 : ℝ) < ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - τ.j ≤ Fintype.card V - (k - 1) * m)
  have h6R : (((rowFills α F SA ω i).filter
      fun φ : Equiv.Perm V => (bwin R q τ).image φ = A ∪ E).card : ℝ) *
      ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) =
      ((Fintype.card V - (k - 1) * m).factorial : ℝ) := by
    exact_mod_cast h6
  rw [eq_div_iff hCh.ne', mul_assoc, h6R]
  field_simp

/-- **Equation (5.8)**: `μ_f = m_σ \binom s{k-j}^{-1}`.  The slot `σ` is given by its pool `g`,
its type `τ`, its gap `z` and the coordinates `b_a`, `a ∈ coordPos τ`; `E` is the set of the
`k-j` letters of the encoding.  The sum is over the `m_σ = mslot …` rows in which the slot occurs
and its gap is not marked, and the event is that the letters of the boundary window at the slot
form the set `E`. -/
theorem slot_mass (h : RowsOK F SA ω ℓ) {ε : (Fin (2 * k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (g : Pool k J) (τ : BType k) (b : BCoord k hm) (z : ZMod m)
    (E : Finset V) (hE : E ⊆ interior α g) (hEc : E.card = k - τ.j)
    (hs : k ≤ Fintype.card V - (k - 1) * m) :
    ∑ r ∈ univ.filter (fun r : Row k hm C =>
        (∀ a ∈ coordPos τ, r.1 a = b a) ∧ z ∉ markOf F SA (g, r) (ω (g, r))),
      ∑ φ, fillP α F SA ω ε (g, r) φ *
        (if (bwLet (rowData F SA (g, r) (ω (g, r)))
          (slotUnit F SA ω (g, r) τ z) τ).image φ = E then (1 : ℝ) else 0) =
      (mslot (markOf F SA) ω g τ b z : ℝ) *
        (1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ)) := by
  have h1 : ∀ r ∈ univ.filter (fun r : Row k hm C =>
      (∀ a ∈ coordPos τ, r.1 a = b a) ∧ z ∉ markOf F SA (g, r) (ω (g, r))),
      ∑ φ, fillP α F SA ω ε (g, r) φ *
        (if (bwLet (rowData F SA (g, r) (ω (g, r)))
          (slotUnit F SA ω (g, r) τ z) τ).image φ = E then (1 : ℝ) else 0) =
      1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) := by
    intro r _
    exact prob_bwLet α h hε (g, r) (slotUnit_spec h (g, r) τ z).1 τ E hE hEc hs
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  rfl

/-- **Lemma 5.1 (ii) for the encodings at a slot**: `μ_f = m_σ \binom s{k-j}^{-1}`, "which is
`Ω(1)` by (5.7)".  Here `C ≥ c_C n` rows of every line contain a given slot, at most
`Λ ≤ C/2` of them with a marked gap, and `n < 4Jm`. -/
theorem slot_mass_ge (h : RowsOK F SA ω ℓ) (hC : 0 < C) (h2 : Fintype.card V < 4 * J * m)
    (hs : k ≤ Fintype.card V - (k - 1) * m) {cC : ℝ} (hcC : 0 ≤ cC)
    (hCn : cC * (Fintype.card V : ℝ) ≤ (C : ℝ)) (Λ : ℝ) (hΛC : Λ ≤ (C : ℝ) / 2)
    (hM1 : ∀ (g : Pool k J) (b : BCoord k hm) (z : ZMod m),
      ((univ.filter fun c' : Fin C => z ∈ markOf F SA (g, (b, c')) (ω (g, (b, c')))).card : ℝ) ≤
        Λ)
    (g : Pool k J) (τ : BType k) (b : BCoord k hm) (z : ZMod m) :
    cC / 2 * (1 / (8 * (J : ℝ))) ^ k ≤
      (mslot (markOf F SA) ω g τ b z : ℝ) *
        (1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ)) := by
  have hk := h.hk
  have hJ := h.hJ
  have hm2 := h.hm2
  have hj1 := τ.one_le_j
  have hj2 := τ.j_le
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hJR : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 1 ≤ J)
  have hhm : 0 < hm := by
    have := NeZero.pos m
    omega
  have hhmR : (0 : ℝ) < (hm : ℝ) := by exact_mod_cast hhm
  have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  -- equation (5.7)
  have h3 := le_mslot hC (markOf F SA) ω g Λ (fun x => hM1 g x.1 x.2.2) τ b z
  have h4 : (C : ℝ) / 2 * (hm : ℝ) ^ (k - 1 - τ.j) ≤ (mslot (markOf F SA) ω g τ b z : ℝ) := by
    have h5 : (hm : ℝ) ^ (k - 1 - τ.j) * Λ ≤ (hm : ℝ) ^ (k - 1 - τ.j) * ((C : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hΛC (by positivity)
    linarith
  -- `hm ≥ n/(8J)`
  have hn8 : (Fintype.card V : ℝ) ≤ 8 * (J : ℝ) * (hm : ℝ) := by
    have h5 : 4 * J * m = 8 * J * hm := by rw [hm2]; ring
    have h6 : Fintype.card V ≤ 8 * J * hm := by omega
    exact_mod_cast h6
  have hhmlow : (Fintype.card V : ℝ) ^ (k - 1 - τ.j) * (1 / (8 * (J : ℝ))) ^ (k - 1 - τ.j) ≤
      (hm : ℝ) ^ (k - 1 - τ.j) := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  -- `\binom s{k-j} ≤ n^{k-j}`
  have hChpos : (0 : ℝ) < ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - τ.j ≤ Fintype.card V - (k - 1) * m)
  have hch : ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ) ≤
      (Fintype.card V : ℝ) ^ (k - τ.j) := by
    have h5 := factorial_mul_choose_le_pow (Fintype.card V - (k - 1) * m) (k - τ.j)
    have h6 : (1 : ℝ) ≤ ((k - τ.j).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k - τ.j)
    have h7 : ((Fintype.card V - (k - 1) * m : ℕ) : ℝ) ^ (k - τ.j) ≤
        (Fintype.card V : ℝ) ^ (k - τ.j) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le _ _) _
    nlinarith
  have hnpow : (Fintype.card V : ℝ) ^ (k - τ.j) =
      (Fintype.card V : ℝ) ^ (k - 1 - τ.j) * (Fintype.card V : ℝ) := by
    rw [← pow_succ]
    congr 1
    omega
  -- the lower bound for `m_σ`
  set L : ℝ := cC / 2 * (1 / (8 * (J : ℝ))) ^ (k - 1 - τ.j) with hL
  have hL0 : 0 ≤ L := by positivity
  have hlow : L * (Fintype.card V : ℝ) ^ (k - τ.j) ≤ (mslot (markOf F SA) ω g τ b z : ℝ) := by
    refine le_trans ?_ h4
    rw [hnpow, hL]
    calc cC / 2 * (1 / (8 * (J : ℝ))) ^ (k - 1 - τ.j) *
          ((Fintype.card V : ℝ) ^ (k - 1 - τ.j) * (Fintype.card V : ℝ))
        = (cC * (Fintype.card V : ℝ)) / 2 * ((Fintype.card V : ℝ) ^ (k - 1 - τ.j) *
            (1 / (8 * (J : ℝ))) ^ (k - 1 - τ.j)) := by ring
      _ ≤ (C : ℝ) / 2 * (hm : ℝ) ^ (k - 1 - τ.j) := by
          apply mul_le_mul _ hhmlow (by positivity) (by positivity)
          linarith
  have hpow : (1 / (8 * (J : ℝ))) ^ k ≤ (1 / (8 * (J : ℝ))) ^ (k - 1 - τ.j) := by
    apply pow_le_pow_of_le_one (by positivity) _ (by omega)
    rw [div_le_one (by positivity)]
    linarith
  have hstep : cC / 2 * (1 / (8 * (J : ℝ))) ^ k ≤ L := by
    rw [hL]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  refine le_trans hstep ?_
  rw [mul_one_div, le_div_iff₀ hChpos]
  exact le_trans (mul_le_mul_of_nonneg_left hch hL0) hlow

/-! ## Summary: Lemma 5.1 -/

/-- **Lemma 5.1**, in terms of the windows of the reserved rows.

"There is a biased filling with the following properties.
(i) For every `k`-subset `e` of `V`, the expected number of windows of the reserved rows which
are equal to `e` is `B/M_0`.  The exceptional windows contribute `o(1)` to this number, and the
boundary windows contribute at most `B/(4M_0)`.
(ii) Every encoding `f` satisfies `μ_f = Ω(1)`.
(iii) For every gap `z` of a reserved row `i = (g, r)` which is not marked, every sequence of
`t_i(z)` distinct vertices of `I_g` is the word in this gap with probability `Θ(n^{-t_i(z)})`."

The biased filling is given by the bias `ε` (`fillP … ε i φ` is the probability of the filling
`φ` of the row `i`, see `Section5Trial.lean`); `B/M_0 = Bn/\binom nk`.  In (i), the `o(1)` is
`Kexc k J (E₁ + Λ)/n`, where `E₁ = o(n)` bounds the number of vertices of the exceptional pieces
of a row and `Λ = o(n)` bounds the number of rows of a line in which a given gap is marked.  In
(ii), the mass of the internal encoding of `e` is `intWin ε e`, and the mass of an encoding at a
slot is given by equation (5.8) (`slot_mass`; it is `Ω(1)` by `slot_mass_ge`).  The hypotheses
on `J` hold when `J` is large, see `exists_biased_filling`. -/
theorem lemma_5_1 (h : RowsOK F SA ω ℓ) (hC : 0 < C)
    (h1 : 2 * J * m ≤ Fintype.card V) (h2 : Fintype.card V < 4 * J * m)
    (hn : 20 * J ≤ Fintype.card V) {η : ℝ} (hη : 0 < η) (hJ4 : 4 * k * (k - 1) ≤ J)
    (hJη : 256 * (k : ℝ) ^ 2 * Kbal k ≤ η * (J : ℝ) * (k.factorial : ℝ))
    (hJq : 8 * ((k : ℝ) - 1) * Kbd k ≤ (J : ℝ) * (k.factorial : ℝ)) (E₁ : ℕ)
    (hh : ∀ i, η * (Fintype.card V : ℝ) ≤ (vertsRemaining (F i) (SA i) : ℝ))
    (hexc : ∀ i, (excVerts (rowData F SA i (ω i))).card ≤ E₁)
    (hsmall : (((k - 1) * m + E₁ : ℕ) : ℝ) ≤ η * (Fintype.card V : ℝ) / 2)
    (hBn : (Fintype.card (RRow k J hm C) : ℝ) ≤ (Fintype.card V : ℝ) ^ (k - 1)) (Λ : ℝ)
    (hΛ : 0 ≤ Λ)
    (hM1 : ∀ (g : Pool k J) (b : BCoord k hm) (z : ZMod m),
      ((univ.filter fun c' : Fin C => z ∈ markOf F SA (g, (b, c')) (ω (g, (b, c')))).card : ℝ) ≤
        Λ) :
    ∃ ε : (Fin (2 * k) → V) → ℝ, (∀ T, ε (tau T) = - ε T) ∧ (∀ T, |ε T| ≤ 1 / 2) ∧
      -- (i)
      (∀ e : Finset V, e.card = k →
        expWin α F SA ω ε e =
          (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) /
            ((Fintype.card V).choose k : ℝ) ∧
        excWin α F SA ω ε e ≤ Kexc k J * ((E₁ : ℝ) + Λ) / (Fintype.card V : ℝ) ∧
        bdWin α F SA ω ε e ≤
          (Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) /
            ((Fintype.card V).choose k : ℝ) / 4) ∧
      -- (ii)
      (∀ e : Finset V, e.card = k →
        3 * ((Fintype.card (RRow k J hm C) : ℝ) * (Fintype.card V : ℝ) /
            ((Fintype.card V).choose k : ℝ)) / 4 -
          Kexc k J * ((E₁ : ℝ) + Λ) / (Fintype.card V : ℝ) ≤ intWin α F SA ω ε e) ∧
      (∀ (g : Pool k J) (τ : BType k) (b : BCoord k hm) (z : ZMod m) (E : Finset V),
        E ⊆ interior α g → E.card = k - τ.j →
        ∑ r ∈ univ.filter (fun r : Row k hm C =>
            (∀ a ∈ coordPos τ, r.1 a = b a) ∧ z ∉ markOf F SA (g, r) (ω (g, r))),
          ∑ φ, fillP α F SA ω ε (g, r) φ *
            (if (bwLet (rowData F SA (g, r) (ω (g, r)))
              (slotUnit F SA ω (g, r) τ z) τ).image φ = E then (1 : ℝ) else 0) =
          (mslot (markOf F SA) ω g τ b z : ℝ) *
            (1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ))) ∧
      -- (iii)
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
  have hs : k ≤ Fintype.card V - (k - 1) * m := by omega
  obtain ⟨ε, hε1, hε2, hexp, hbd, hword⟩ := exists_biased_filling α h hC h1 h2 hn hη hJ4 hJη hJq
    E₁ hh hexc hsmall
  have hε3 : ∀ T, |ε T| ≤ 1 := fun T => le_trans (hε2 T) (by norm_num)
  have hexcW : ∀ e : Finset V, e.card = k →
      excWin α F SA ω ε e ≤ Kexc k J * ((E₁ : ℝ) + Λ) / (Fintype.card V : ℝ) :=
    fun e he => excWin_le α h h1 (by omega) hBn E₁ hexc Λ hΛ hM1 hε1 e he
  refine ⟨ε, hε1, hε2, ?_, ?_, ?_, hword⟩
  · intro e he
    exact ⟨hexp e he, hexcW e he, hbd e he⟩
  · intro e he
    exact intWin_ge α hε3 e (hexp e he) (hbd e he) (hexcW e he)
  · intro g τ b z E hE hEc
    exact slot_mass α h hε1 g τ b z E hE hEc hs

end TCF.Section6
