/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section5Trial.lean`: Stage 4 of Section 5 for the reserved rows — the fillings.

"**Stage 4.** We fill the reserved rows at random …  Consider a reserved row `i = (g, r)`.  By
Stages 1 and 2, its anchors occupy `(k-1)m` of the `n` vertices of `F_i`, and the other `s`
vertices of `F_i` are … mapped to `I_g` by a uniformly random bijection, independently for all
reserved rows."

* `rowAnc α i x₀ q a`: the vertex of `V` which is the `a`-th anchor of the block of the unit `q`
  of the reserved row `i` (whose cyclic order of blocks begins with the block `x₀`).  The
  anchors are distinct (`rowAnc_inj`), and the vertices which are not anchors of the row are the
  vertices of the interior `I_g` of its pool (`image_ancMap_row`).
* `rowFills α F SA ω i`: the fillings of the reserved row `i`; `fillP … ε i φ`: the probability
  of the filling `φ` in the biased filling with the bias `ε` (`ε = 0` is the uniform filling);
  `winCount F φ e`: the number of windows of the row which are equal to `e`.
* `bwTgt_row`: the anchors of a boundary window are the anchors of a slot (equation (5.3)).
  `zOf_inj`: "Here, the redirection of the marked gaps plays no role, since the marked gaps of a
  row end at the same blocks as before, in a different order."  `zOf_mem_marked`: a boundary
  window at a marked gap has the anchors of a slot whose gap is marked.
* `card_slot_triples_le`: the number of the pools, coordinates and gaps for which the anchors of
  a slot of a given type lie in a given set ("each of these classes contains exactly one vertex
  of `e`, which has probability `O_k(J^{-j})`.  Given the pool, the anchors of the window
  correspond under (5.3) to a tuple of coordinates …").
* `row_unif_windows`, `row_bd_le`: the distribution of the windows of a row in the uniform
  filling.
* `sum_prod_mul_sum`: expectations of sums over the rows with respect to independent fillings
  of the rows.
-/
module

public import TightCycleFactors.Section5Filling
public import TightCycleFactors.Section5Stage2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

open Section6 UnitData

variable {V : Type*} [Fintype V] [DecidableEq V] {k J hm C m : ℕ}

/-! ## Independent fillings -/

/-- The expectation of a sum of functions of the coordinates with respect to a product
distribution is the sum of the expectations with respect to the marginal distributions. -/
theorem sum_prod_mul_sum {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (p : ι → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1) (X : ι → A → ℝ) :
    ∑ Φ : ι → A, (∏ i, p i (Φ i)) * ∑ i, X i (Φ i) = ∑ i, ∑ a, p i a * X i a := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have h1 : ∀ Φ : ι → A, (∏ j, p j (Φ j)) * X i (Φ i) =
      ∏ j, (p j (Φ j) * if j = i then X i (Φ j) else 1) := by
    intro Φ
    rw [prod_mul_distrib, prod_ite_eq' univ i (fun j => X i (Φ j))]
    simp
  simp only [h1]
  have h2 := (Finset.prod_univ_sum (fun _ : ι => (univ : Finset A))
    (fun j a => p j a * if j = i then X i a else 1)).symm
  rw [Fintype.piFinset_univ] at h2
  rw [h2]
  have h3 : ∀ j : ι, ∑ a, (p j a * if j = i then X i a else 1) =
      if j = i then ∑ a, p i a * X i a else 1 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj, hp j]
  simp only [h3]
  rw [prod_ite_eq' univ i (fun _ => ∑ a, p i a * X i a)]
  simp

/-! ## Slots whose anchors lie in a given set -/

lemma card_pools_agree_le (P : Finset (Fin (k - 1))) (g₀ : Pool k J) :
    (univ.filter fun g : Pool k J => ∀ a ∈ P, g a = g₀ a).card ≤ J ^ (k - 1 - P.card) := by
  have h := card_filter_agree P (fun a => g₀ a)
  rw [Fintype.card_fin, Fintype.card_fin] at h
  rw [← h]
  apply card_le_card_of_injOn (fun g : Pool k J => (g : Fin (k - 1) → Fin J))
  · intro g hg
    rw [mem_coe, mem_filter] at hg
    exact mem_coe.2 ((FinProb.mem_filter' _).2 ⟨mem_univ _, hg.2⟩)
  · intro g _ g' _ h
    exact DFunLike.coe_injective h

/-- "its `j` anchor classes form a uniformly random sequence of `j` distinct anchor classes.  If
the window is equal to `e`, then each of these classes contains exactly one vertex of `e` …
Given the pool, the anchors of the window correspond under (5.3) to a tuple of coordinates
which is uniformly distributed over `m(m/2)^{j-1}` tuples": the number of triples of a pool,
coordinates and a gap for which the anchors of the slot of type `τ` lie in `e`. -/
theorem card_slot_triples_le [NeZero m] (hk : 2 ≤ k) (hm2 : m = 2 * hm)
    (α : Fin J × ZMod m ↪ V) (τ : BType k) (e : Finset V) :
    (univ.filter fun p : Pool k J × BCoord k hm × ZMod m =>
      (slotAnchors p.1 τ p.2.1 p.2.2).map α ⊆ e).card ≤
      e.card ^ τ.j * (J ^ (k - 1 - τ.j) * hm ^ (k - 1 - τ.j)) := by
  set X := univ.filter fun p : Pool k J × BCoord k hm × ZMod m =>
    (slotAnchors p.1 τ p.2.1 p.2.2).map α ⊆ e with hX
  let key : Pool k J × BCoord k hm × ZMod m → (Fin (k - 1) → Option V) := fun p a =>
    if a ∈ anchorPos τ then some (α (p.1 a, slotLabel τ p.2.1 p.2.2 a)) else none
  set K : Finset (Fin (k - 1) → Option V) :=
    Fintype.piFinset fun a => if a ∈ anchorPos τ then e.image some else {none} with hK
  have hKcard : K.card = e.card ^ τ.j := by
    rw [hK, Fintype.card_piFinset]
    have h1 : ∀ a : Fin (k - 1),
        (if a ∈ anchorPos τ then e.image some else ({none} : Finset (Option V))).card =
          if a ∈ anchorPos τ then e.card else 1 := by
      intro a
      split_ifs
      · exact card_image_of_injective _ (Option.some_injective V)
      · exact card_singleton _
    simp only [h1]
    rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter,
      card_anchorPos]
  have hmaps : ∀ p ∈ X, key p ∈ K := by
    intro p hp
    rw [hX, mem_filter] at hp
    rw [hK, Fintype.mem_piFinset]
    intro a
    show (if a ∈ anchorPos τ then some (α (p.1 a, slotLabel τ p.2.1 p.2.2 a)) else none) ∈ _
    split_ifs with ha
    · apply mem_image_of_mem
      apply hp.2
      exact mem_map_of_mem _ (mem_image_of_mem _ ha)
    · exact mem_singleton_self _
  have hfib : ∀ κ ∈ K, (X.filter fun p => key p = κ).card ≤
      J ^ (k - 1 - τ.j) * hm ^ (k - 1 - τ.j) := by
    intro κ _
    rcases (X.filter fun p => key p = κ).eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
    · rw [h0, card_empty]
      exact Nat.zero_le _
    · rw [mem_filter] at hp₀
      have agree : ∀ p : Pool k J × BCoord k hm × ZMod m, key p = κ →
          (∀ a ∈ anchorPos τ, p.1 a = p₀.1 a) ∧ p.2.2 = p₀.2.2 ∧
            ∀ a ∈ coordPos τ, p.2.1 a = p₀.2.1 a := by
        intro p hp
        have h1 : ∀ a ∈ anchorPos τ, (p.1 a, slotLabel τ p.2.1 p.2.2 a) =
            (p₀.1 a, slotLabel τ p₀.2.1 p₀.2.2 a) := by
          intro a ha
          have h2 : key p a = key p₀ a := congrFun (hp.trans hp₀.2.symm) a
          have h3 : (if a ∈ anchorPos τ then some (α (p.1 a, slotLabel τ p.2.1 p.2.2 a))
              else none) = (if a ∈ anchorPos τ then
                some (α (p₀.1 a, slotLabel τ p₀.2.1 p₀.2.2 a)) else none) := h2
          rw [ite_eq_left ha, ite_eq_left ha] at h3
          exact α.injective (Option.some_injective V h3)
        have h4 : ∀ a ∈ anchorPos τ, p.1 a = p₀.1 a := fun a ha => (Prod.mk.inj (h1 a ha)).1
        have h5 : slotAnchors p₀.1 τ p.2.1 p.2.2 = slotAnchors p₀.1 τ p₀.2.1 p₀.2.2 := by
          unfold slotAnchors
          apply image_congr
          intro a ha
          rw [mem_coe] at ha
          show (p₀.1 a, slotLabel τ p.2.1 p.2.2 a) = (p₀.1 a, slotLabel τ p₀.2.1 p₀.2.2 a)
          rw [(Prod.mk.inj (h1 a ha)).2]
        exact ⟨h4, slotAnchors_injective hk hm2 p₀.1 τ h5⟩
      have hpool := card_pools_agree_le (J := J) (anchorPos τ) p₀.1
      rw [card_anchorPos] at hpool
      have hco := card_slotCoords (hm := hm) τ p₀.2.1
      have h6 : (X.filter fun p => key p = κ).card ≤
          ((univ.filter fun g : Pool k J => ∀ a ∈ anchorPos τ, g a = p₀.1 a) ×ˢ
            (univ.filter fun b' : BCoord k hm => ∀ a ∈ coordPos τ, b' a = p₀.2.1 a)).card := by
        apply card_le_card_of_injOn (fun p : Pool k J × BCoord k hm × ZMod m => (p.1, p.2.1))
        · intro p hp
          rw [mem_coe, mem_filter] at hp
          obtain ⟨hg, -, hb⟩ := agree p hp.2
          exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hg⟩,
            mem_filter.2 ⟨mem_univ _, hb⟩⟩)
        · intro p hp p' hp' h
          rw [mem_coe, mem_filter] at hp hp'
          obtain ⟨-, hz, -⟩ := agree p hp.2
          obtain ⟨-, hz', -⟩ := agree p' hp'.2
          obtain ⟨h7, h8⟩ := Prod.mk.inj h
          exact Prod.ext h7 (Prod.ext h8 (hz.trans hz'.symm))
      rw [card_product, hco] at h6
      exact le_trans h6 (Nat.mul_le_mul_right _ hpool)
  have h := card_le_mul_card_image_of_maps_to hmaps _ hfib
  rw [hKcard, mul_comm] at h
  exact h

/-! ## The anchors of a reserved row -/

section Rows

variable [Nonempty V] [NeZero m]

/-- The `a`-th anchor (`a < k - 1`) of the block of the unit `q` of the reserved row `i`, whose
cyclic order of blocks begins with the block `x₀`: the vertex `α (A_{a+1}, x)` of the anchor
class `A_{a+1}` of the pool of the row, whose label is determined by the block. -/
noncomputable def rowAnc (α : Fin J × ZMod m ↪ V) (i : RRow k J hm C) (x₀ : ZMod m)
    (q a : ℕ) : V :=
  if h : a < k - 1 then α (blockAnchor i.1 i.2.1 (unitBlock (bsum m i.2.1) x₀ q) ⟨a, h⟩)
  else Classical.arbitrary V

lemma rowAnc_of_lt (α : Fin J × ZMod m ↪ V) (i : RRow k J hm C) (x₀ : ZMod m) (q : ℕ) {a : ℕ}
    (h : a < k - 1) :
    rowAnc α i x₀ q a = α (blockAnchor i.1 i.2.1 (unitBlock (bsum m i.2.1) x₀ q) ⟨a, h⟩) := by
  unfold rowAnc
  rw [dite_eq_left h]

/-- The anchors of a row are distinct vertices. -/
lemma rowAnc_inj (α : Fin J × ZMod m ↪ V) (i : RRow k J hm C) (hβ : IsUnit (bsum m i.2.1))
    (x₀ : ZMod m) {q q' a a' : ℕ} (hq : q < m) (hq' : q' < m) (ha : a < k - 1)
    (ha' : a' < k - 1) (h : rowAnc α i x₀ q a = rowAnc α i x₀ q' a') : q = q' ∧ a = a' := by
  rw [rowAnc_of_lt α i x₀ q ha, rowAnc_of_lt α i x₀ q' ha'] at h
  have h1 := α.injective h
  unfold blockAnchor at h1
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  have h4 : (⟨a, ha⟩ : Fin (k - 1)) = ⟨a', ha'⟩ := i.1.injective h2
  have h5 : a = a' := congrArg Fin.val h4
  subst h5
  exact ⟨unitBlock_injOn hβ x₀ hq hq' (add_right_cancel h3), rfl⟩

/-- The vertices which are anchors of a row are the vertices outside the interior of its pool:
"these `s` vertices are mapped to `I_g`". -/
lemma mem_rowAnc_image (α : Fin J × ZMod m ↪ V) (i : RRow k J hm C)
    (hβ : IsUnit (bsum m i.2.1)) (x₀ : ZMod m) (v : V) :
    v ∈ (range m).biUnion (fun q => (range (k - 1)).image (rowAnc α i x₀ q)) ↔
      v ∉ interior α i.1 := by
  rw [notMem_interior, mem_biUnion]
  constructor
  · rintro ⟨q, -, hv⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
    rw [mem_range] at ha
    rw [rowAnc_of_lt α i x₀ q ha]
    exact ⟨⟨a, ha⟩, _, rfl⟩
  · rintro ⟨a, x, rfl⟩
    refine ⟨unitIdx (bsum m i.2.1) x₀ (x - pre m i.2.1 a), mem_range.2 (unitIdx_lt _ _ _),
      mem_image.2 ⟨a, mem_range.2 a.2, ?_⟩⟩
    rw [rowAnc_of_lt α i x₀ _ a.2]
    unfold blockAnchor
    rw [unitBlock_unitIdx hβ, sub_add_cancel]

lemma three_k_le_unitLen (hk : 1 ≤ k) (hJ : 2 * k ≤ 5 * J) (β : ZMod m) (S : Finset (ZMod m))
    (x₀ : ZMod m) (q : ℕ) : 3 * k - 1 ≤ unitLen k J β S x₀ q := by
  unfold unitLen tOf
  split_ifs <;> omega

lemma unitLen_sub_le (hJ : 2 * k ≤ 5 * J) (β : ZMod m) (S : Finset (ZMod m)) (x₀ : ZMod m)
    (q : ℕ) : unitLen k J β S x₀ q - (k - 1) ≤ 5 * J := by
  unfold unitLen tOf
  split_ifs <;> omega

lemma image_rowAnc_eq (α : Fin J × ZMod m ↪ V) (i : RRow k J hm C) (x₀ : ZMod m)
    (P : Finset ℕ) (hP : ∀ a ∈ P, a < k - 1) (q : ℕ) :
    P.image (rowAnc α i x₀ q) =
      (univ.filter fun a : Fin (k - 1) => (a : ℕ) ∈ P).image
        fun a => α (blockAnchor i.1 i.2.1 (unitBlock (bsum m i.2.1) x₀ q) a) := by
  ext v
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, hP a ha⟩, ha, (rowAnc_of_lt α i x₀ q (hP a ha)).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, rowAnc_of_lt α i x₀ q a.2⟩

lemma slotAnchors_map (α : Fin J × ZMod m ↪ V) (g : Pool k J) (τ : BType k)
    (b : BCoord k hm) (z : ZMod m) :
    (slotAnchors g τ b z).map α =
      (anchorPos τ).image fun a => α (blockAnchor g b (anchorBlock τ b z) a) := by
  rw [map_eq_image]
  unfold slotAnchors
  rw [image_image]
  apply image_congr
  intro a _
  show α (g a, slotLabel τ b z a) = α (blockAnchor g b (anchorBlock τ b z) a)
  rw [blockAnchor_anchorBlock]

/-- The gap of the slot of the boundary window of type `τ` at the word of the unit `q`: for the
types `L_j`, the gap of this word; for the types `R_j`, the gap which ends at the block which
follows this word (if the gap of the word is marked, this block is the first block of the
cycle). -/
def zOf (R : UnitData k V) (β x₀ : ZMod m) (q : ℕ) (τ : BType k) : ZMod m :=
  if τ.1 then unitBlock β x₀ (R.D.next q) else unitBlock β x₀ (q + 1)

/-- **Equation (5.3) for the windows of a row**: the anchors of the boundary window of type `τ`
at the word of the unit `q` are the anchors of the slot of this type at the gap `zOf`. -/
theorem bwTgt_row (α : Fin J × ZMod m ↪ V) (i : RRow k J hm C) (R : UnitData k V)
    (x₀ : ZMod m) (q : ℕ) (τ : BType k) :
    bwTgt R (rowAnc α i x₀) q τ =
      (slotAnchors i.1 τ i.2.1 (zOf R (bsum m i.2.1) x₀ q τ)).map α := by
  have h1 := τ.one_le_j
  have h2 := τ.j_le
  rw [slotAnchors_map]
  unfold bwTgt zOf
  split_ifs with hτ
  · rw [image_rowAnc_eq α i x₀ (range τ.j) (fun a ha => by rw [mem_range] at ha; omega)]
    have hset : (univ.filter fun a : Fin (k - 1) => (a : ℕ) ∈ range τ.j) = anchorPos τ := by
      unfold anchorPos
      apply filter_congr
      intro a _
      rw [ite_eq_left hτ, mem_range]
    have hblock : anchorBlock τ i.2.1 (unitBlock (bsum m i.2.1) x₀ (R.D.next q)) =
        unitBlock (bsum m i.2.1) x₀ (R.D.next q) := by
      unfold anchorBlock
      rw [ite_eq_left hτ]
    rw [hset, hblock]
  · rw [image_rowAnc_eq α i x₀ (Ico (k - 1 - τ.j) (k - 1))
      (fun a ha => by rw [mem_Ico] at ha; exact ha.2)]
    have hset : (univ.filter fun a : Fin (k - 1) => (a : ℕ) ∈ Ico (k - 1 - τ.j) (k - 1)) =
        anchorPos τ := by
      unfold anchorPos
      apply filter_congr
      intro a _
      rw [ite_eq_right hτ, mem_Ico]
      exact ⟨fun h => h.1, fun h => ⟨h, a.2⟩⟩
    have hblock : anchorBlock τ i.2.1 (unitBlock (bsum m i.2.1) x₀ (q + 1)) =
        unitBlock (bsum m i.2.1) x₀ q := by
      unfold anchorBlock
      rw [ite_eq_right hτ, unitBlock_succ, add_sub_cancel_right]
    rw [hset, hblock]

lemma sum_range_eq_sum_zmod {A : Type*} [AddCommMonoid A] (zf : ℕ → ZMod m)
    (hinj : ∀ q < m, ∀ q' < m, zf q = zf q' → q = q') (G : ZMod m → A) :
    ∑ q ∈ range m, G (zf q) = ∑ z : ZMod m, G z := by
  have hinj' : Set.InjOn zf (range m : Set ℕ) := by
    intro q hq q' hq' h
    rw [mem_coe, mem_range] at hq hq'
    exact hinj q hq q' hq' h
  have h1 : (range m).image zf = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj', card_range, ZMod.card]
  rw [← h1, sum_image hinj']

/-- "the redirection of the marked gaps plays no role, since the marked gaps of a row end at the
same blocks as before, in a different order": the gaps of the slots of the boundary windows of
a given type at the words of a row are all the gaps, each of them once. -/
lemma zOf_inj {ℓ : ℕ} (R : UnitData k V) (hR : R.D.Valid ℓ) (hM : R.M = m) {β : ZMod m}
    (hβ : IsUnit β) (x₀ : ZMod m) (τ : BType k) :
    ∀ q < m, ∀ q' < m, zOf R β x₀ q τ = zOf R β x₀ q' τ → q = q' := by
  intro q hq q' hq' h
  have hq1 : q < R.D.M := by rw [← hM] at hq; exact hq
  have hq1' : q' < R.D.M := by rw [← hM] at hq'; exact hq'
  unfold zOf at h
  split_ifs at h with hτ
  · have h1 := Distr.next_lt hR hq1
    have h2 := Distr.next_lt hR hq1'
    have h3 : R.D.M = m := hM
    exact Distr.next_injOn hR hq1 hq1' (unitBlock_injOn hβ x₀ (by omega) (by omega) h)
  · rw [unitBlock_succ, unitBlock_succ] at h
    exact unitBlock_injOn hβ x₀ hq hq' (add_right_cancel h)

/-- A boundary window at the word of a unit whose gap is marked has the anchors of a slot whose
gap is marked: "For types `R_j` this follows since the marked gaps of a row end at the same
blocks as before." -/
lemma zOf_mem_marked {ℓ : ℕ} (R : UnitData k V) (hR : R.D.Valid ℓ) (hM : R.M = m)
    (β x₀ : ZMod m) {q : ℕ} (hq : q < m) (hl : R.D.IsLast q) (τ : BType k) :
    zOf R β x₀ q τ ∈
      ((range m).filter fun q => R.D.IsLast q).image fun q => unitBlock β x₀ (q + 1) := by
  have hq1 : q < R.D.M := by rw [← hM] at hq; exact hq
  have h3 : R.D.M = m := hM
  unfold zOf
  split_ifs with hτ
  · have h1 := Distr.next_lt hR hq1
    have h2 := Distr.start_cycOf_next hR hq1 hl
    rcases Nat.eq_zero_or_pos (R.D.next q) with h0 | h0
    · refine mem_image.2 ⟨m - 1, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, ?_⟩
      · have h4 := Distr.isLast_pred_M hR (by omega : 0 < R.D.M)
        rw [h3] at h4
        exact h4
      · rw [h0]
        have h5 : m - 1 + 1 = 0 + m := by omega
        rw [h5, unitBlock_add_card]
    · refine mem_image.2 ⟨R.D.next q - 1, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, ?_⟩
      · exact Distr.isLast_pred_of_first hR h1 h0 h2
      · have h5 : R.D.next q - 1 + 1 = R.D.next q := by omega
        rw [h5]
  · exact mem_image.2 ⟨q, mem_filter.2 ⟨mem_range.2 hq, hl⟩, rfl⟩

/-! ## The reserved rows and their fillings -/

variable (α : Fin J × ZMod m ↪ V) (F : RRow k J hm C → TightCycleFactor k V)
  (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
  (ω : RRow k J hm C → Finset (ZMod m) × ZMod m)

/-- The fillings of the reserved row `i`: the permutations of `V` which map the anchors of the
factor `F_i` of the row to the anchors of the row in `V`.  The image of `F_i` under a filling is
"a copy of its factor on `V`". -/
noncomputable def rowFills (i : RRow k J hm C) : Finset (Equiv.Perm V) :=
  fills (ancSrc (rowData F SA i (ω i))) (ancMap (rowData F SA i (ω i)) (rowAnc α i (ω i).2))

/-- The weight of a filling of the reserved row `i` in the biased filling with the bias `ε`. -/
noncomputable def rowW (ε : (Fin (2 * k) → V) → ℝ) (i : RRow k J hm C) (φ : Equiv.Perm V) : ℝ :=
  biasW k ε (segs (rowData F SA i (ω i))) (sgL (rowData F SA i (ω i))) φ

/-- **The biased filling**: the probability of the filling `φ` of the reserved row `i`.  The
number `s!` of fillings is `(n - (k-1)m)!`.  For `ε = 0` this is the uniform filling. -/
noncomputable def fillP (ε : (Fin (2 * k) → V) → ℝ) (i : RRow k J hm C) (φ : Equiv.Perm V) : ℝ :=
  if φ ∈ rowFills α F SA ω i then
    rowW F SA ω ε i φ / ((Fintype.card V - (k - 1) * m).factorial : ℝ)
  else 0

/-- The number of windows of the copy of the factor `F` under the filling `φ` which are equal to
the set `e`. -/
def winCount (F : TightCycleFactor k V) (φ : Equiv.Perm V) (e : Finset V) : ℕ :=
  (F.edges.filter fun w => w.image φ = e).card

omit [Nonempty V] in
/-- The windows of a row are the edges of the copy of its factor on `V`. -/
lemma winCount_eq (F : TightCycleFactor k V) (φ : Equiv.Perm V) (e : Finset V) :
    winCount F φ e = ((F.map φ).edges.filter fun w => w = e).card := by
  unfold winCount
  rw [TightCycleFactor.edges_map, filter_image]
  rw [card_image_of_injective _ (Finset.map_injective φ.toEmbedding)]
  congr 1
  apply filter_congr
  intro w _
  rw [map_eq_image]
  rfl

lemma rowData_M (i : RRow k J hm C) : (rowData F SA i (ω i)).M = m := rfl

lemma rowData_u_ge (hk : 1 ≤ k) (hJ : 2 * k ≤ 5 * J) (i : RRow k J hm C) (q : ℕ) :
    3 * k - 1 ≤ (rowData F SA i (ω i)).u q :=
  three_k_le_unitLen hk hJ _ _ _ q

lemma rowData_u_le (hJ : 2 * k ≤ 5 * J) (i : RRow k J hm C) (q : ℕ) :
    (rowData F SA i (ω i)).u q - (k - 1) ≤ 5 * J :=
  unitLen_sub_le hJ _ _ _ q

lemma rowAnc_ancInj (i : RRow k J hm C) (hβ : IsUnit (bsum m i.2.1)) :
    AncInj (rowData F SA i (ω i)) (rowAnc α i (ω i).2) :=
  fun _ hq _ hq' _ ha _ ha' h => rowAnc_inj α i hβ (ω i).2 hq hq' ha ha' h

/-- The images of the anchors of a reserved row are the vertices outside the interior of its
pool. -/
lemma image_ancMap_row {ℓ : ℕ} (i : RRow k J hm C) (hR : (rowData F SA i (ω i)).D.Valid ℓ)
    (hu : ∀ q, k - 1 ≤ (rowData F SA i (ω i)).u q) (hβ : IsUnit (bsum m i.2.1)) :
    (ancSrc (rowData F SA i (ω i))).image (ancMap (rowData F SA i (ω i)) (rowAnc α i (ω i).2)) =
      univ \ interior α i.1 := by
  rw [image_ancMap hR hu]
  ext v
  rw [mem_sdiff]
  simp only [mem_univ, true_and]
  exact mem_rowAnc_image α i hβ (ω i).2 v

end Rows

/-! ## The windows of a row in the uniform filling -/

namespace UnitData

variable [Nonempty V] {R : UnitData k V} {ℓ : ℕ}

/-- **The windows of a row in the uniform filling.**  "A row with pool `g` has `2(k-1)m` windows
with anchors, since every gap has `k-1` boundary windows at each of its two ends, and each of
its other `n - 2(k-1)m` windows is a uniformly random `k`-subset of `I_g`." -/
theorem row_unif_windows (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 0 < k)
    {anc : ℕ → ℕ → V} (hanc : AncInj R anc) (e : Finset V) (he : e.card = k)
    (hs : k ≤ Fintype.card V - (ancSrc R).card) :
    ∑ φ ∈ fills (ancSrc R) (ancMap R anc),
        ((R.F.edges.filter fun w => w.image φ = e).card : ℝ) =
      ((Fintype.card V - R.M * (2 * (k - 1)) : ℕ) : ℝ) *
        (if Disjoint e ((ancSrc R).image (ancMap R anc)) then
          ((Fintype.card V - (ancSrc R).card).factorial : ℝ) /
            ((Fintype.card V - (ancSrc R).card).choose k : ℝ) else 0) +
      ∑ q ∈ range R.M, ∑ τ : BType k,
        (((fills (ancSrc R) (ancMap R anc)).filter
          fun φ : Equiv.Perm V => (bwin R q τ).image φ = e).card : ℝ) := by
  have hu' : ∀ q, k - 1 ≤ R.u q := fun q => by have := hu q; omega
  have hf := ancMap_injOn hR hu' hanc
  have hC : (0 : ℝ) < ((Fintype.card V - (ancSrc R).card).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hs
  have hsw : ∑ φ ∈ fills (ancSrc R) (ancMap R anc),
        ((R.F.edges.filter fun w => w.image φ = e).card : ℝ) =
      ∑ w ∈ R.F.edges, (((fills (ancSrc R) (ancMap R anc)).filter
        fun φ : Equiv.Perm V => w.image φ = e).card : ℝ) := by
    simp only [card_filter_cast]
    exact sum_comm
  rw [hsw, ← sum_sdiff (bdEdges_subset hR hu)]
  congr 1
  · have h1 : ∀ w ∈ R.F.edges \ bdEdges R, (((fills (ancSrc R) (ancMap R anc)).filter
        fun φ : Equiv.Perm V => w.image φ = e).card : ℝ) =
        (if Disjoint e ((ancSrc R).image (ancMap R anc)) then
          ((Fintype.card V - (ancSrc R).card).factorial : ℝ) /
            ((Fintype.card V - (ancSrc R).card).choose k : ℝ) else 0) := by
      intro w hw
      rw [mem_sdiff] at hw
      have hd := disjoint_ancSrc_of_notMem_bdEdges hR hu hk hw.1 hw.2
      have hwk : w.card = k := R.F.isKGraph_edges w hw.1
      have h2 := card_free_window hf w hd e (by rw [he, hwk])
      rw [hwk] at h2
      split_ifs with hdis
      · rw [ite_eq_left hdis] at h2
        rw [eq_div_iff hC.ne']
        exact_mod_cast h2
      · rw [ite_eq_right hdis] at h2
        have h3 : ((fills (ancSrc R) (ancMap R anc)).filter
            fun φ : Equiv.Perm V => w.image φ = e).card = 0 := by
          rcases mul_eq_zero.1 h2 with h4 | h4
          · exact h4
          · exact absurd h4 (Nat.choose_pos hs).ne'
        rw [h3, Nat.cast_zero]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, card_sdiff_of_subset (bdEdges_subset hR hu),
      R.F.card_edges hk, card_bdEdges hR hu hk]
  · unfold bdEdges
    rw [sum_image (bwin_injOn hR hu hk), sum_product]

/-- "the `k-j` letters of the window form a uniformly random subset of `I_g`, so they are the
other vertices of `e` with probability at most `\binom s{k-j}^{-1}`": a boundary window can only
be equal to `e` if the images of its anchors lie in `e`. -/
theorem row_bd_le (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) {anc : ℕ → ℕ → V}
    (hanc : AncInj R anc) (e : Finset V) {q : ℕ} (hq : q < R.M) (τ : BType k)
    (hs : k ≤ Fintype.card V - (ancSrc R).card) :
    (((fills (ancSrc R) (ancMap R anc)).filter
      fun φ : Equiv.Perm V => (bwin R q τ).image φ = e).card : ℝ) ≤
      if bwTgt R anc q τ ⊆ e then
        ((Fintype.card V - (ancSrc R).card).factorial : ℝ) /
          ((Fintype.card V - (ancSrc R).card).choose (k - τ.j) : ℝ) else 0 := by
  have hu' : ∀ q, k - 1 ≤ R.u q := fun q => by have := hu q; omega
  have hf := ancMap_injOn hR hu' hanc
  have h1 := card_window_le hf (bwAnc R q τ) (bwLet R q τ) (bwAnc_subset hR hq τ)
    (bwLet_disjoint hR hu hq τ) e
  rw [← bwin_eq hR hu hq τ, card_bwLet hR hu hq τ, image_bwAnc hR hu anc hq τ] at h1
  have hpos : 0 < (Fintype.card V - (ancSrc R).card).choose (k - τ.j) :=
    Nat.choose_pos (by omega)
  have hC : (0 : ℝ) < ((Fintype.card V - (ancSrc R).card).choose (k - τ.j) : ℝ) := by
    exact_mod_cast hpos
  split_ifs with h
  · rw [ite_eq_left h] at h1
    rw [le_div_iff₀ hC]
    exact_mod_cast h1
  · rw [ite_eq_right h, Nat.le_zero] at h1
    have h3 : ((fills (ancSrc R) (ancMap R anc)).filter
        fun φ : Equiv.Perm V => (bwin R q τ).image φ = e).card = 0 := by
      rcases mul_eq_zero.1 h1 with h4 | h4
      · exact h4
      · exact absurd h4 hpos.ne'
    rw [h3, Nat.cast_zero]

end UnitData

end TCF.Section5
