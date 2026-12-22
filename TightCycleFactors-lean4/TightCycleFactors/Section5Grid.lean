/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section5Grid.lean`: Section 5 of the paper, "Proof of Lemma 3.2" — Stage 1: the pools, the
indices of the reserved rows, the blocks, the gaps and the slots.

"We partition `V` into `J` *anchor classes* of size `m`, each of which is identified with `Z_m`,
and a set `U` of at least `n/2` vertices.  The element of `Z_m` which corresponds to a vertex of
an anchor class is the *label* of this vertex.  A *pool* is a sequence `g = (A_1, …, A_{k-1})`
of `k-1` distinct anchor classes, and its *interior* is `I_g = V ∖ (A_1 ∪ ⋯ ∪ A_{k-1})` …"

## Conventions

* The anchor classes are indexed by `Fin J`, and the vertex of the anchor class `A` with label
  `x` is the pair `(A, x) : Fin J × ZMod m`.  The identification of these pairs with vertices
  of `H` is an injective map `α : Fin J × ZMod m ↪ V`, which is chosen in Stage 5 of the proof;
  everything in this file which mentions `V` holds for every such map.  The set `U` is the
  complement of the range of `α`.
* `m = 2 hm` is even (it is a power of two in the paper).  "`𝓑_1` is the set of the odd elements
  of `Z_m`, each of `𝓑_2, …, 𝓑_{k-2}` is the set of the even elements of `Z_m`": each of these
  sets has `hm = m/2` elements, which are indexed by `Fin hm`; `bval m a y` is the element of
  `𝓑_{a+1}` with index `y`.  The coordinates `(b_1, …, b_{k-2})` of a row are a map
  `b : Fin (k-2) → Fin hm` (`BCoord`), and the indices `r = (b_1, …, b_{k-2}, c)` of (5.2) are
  the pairs `(b, c)` with `c : Fin C` (`Row`).
* The positions in a block are numbered `0, …, k-2`, so that the `a`-th anchor of a block lies
  in the class `g a = A_{a+1}`.
* The types `L_j` and `R_j` (`1 ≤ j ≤ k-1`) of boundary windows are the pairs `(false, j-1)`
  and `(true, j-1)` in `Bool × Fin (k-1)` (`BType`).
* A slot "consists of a pool, a type `L_j` or `R_j` and a tuple of coordinates as in (5.3)".
  The tuple of coordinates consists of `z` and of the coordinates `b_a` with `a ∈ coordPos τ`;
  a slot is given here by a pool `g`, a type `τ`, a label `z` and coordinates `b`, of which only
  those in `coordPos τ` matter (`slotAnchors_congr`).
-/
module

public import TightCycleFactors.Lemmas
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

/-! ## Counting lemmas -/

lemma card_filter_fin_lt (n c : ℕ) (h : c ≤ n) :
    (univ.filter fun a : Fin n => (a : ℕ) < c).card = c := by
  have h1 : (univ.filter fun a : Fin n => (a : ℕ) < c).image Fin.val = range c := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective, h1, card_range]

lemma card_filter_fin_le (n c : ℕ) (h : c ≤ n) :
    (univ.filter fun a : Fin n => c ≤ (a : ℕ)).card = n - c := by
  have h1 : (univ.filter fun a : Fin n => c ≤ (a : ℕ)) =
      univ \ univ.filter fun a : Fin n => (a : ℕ) < c := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, not_lt]
  rw [h1, card_sdiff_of_subset (subset_univ _), card_filter_fin_lt n c h, card_univ,
    Fintype.card_fin]

/-- The number of maps which agree with a given map on a given set. -/
lemma card_filter_agree {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    (S : Finset ι) (f₀ : ι → X) :
    (univ.filter fun f : ι → X => ∀ a ∈ S, f a = f₀ a).card =
      Fintype.card X ^ (Fintype.card ι - S.card) := by
  have h1 : (univ.filter fun f : ι → X => ∀ a ∈ S, f a = f₀ a) =
      Fintype.piFinset fun a => if a ∈ S then ({f₀ a} : Finset X) else univ := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h a
      by_cases ha : a ∈ S
      · rw [ite_eq_left ha, mem_singleton]
        exact h a ha
      · rw [ite_eq_right ha]
        exact mem_univ _
    · intro h a ha
      have h2 := h a
      rwa [ite_eq_left ha, mem_singleton] at h2
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ a : ι, (if a ∈ S then ({f₀ a} : Finset X) else univ).card =
      if a ∈ S then 1 else Fintype.card X := by
    intro a
    by_cases ha : a ∈ S
    · rw [ite_eq_left ha, ite_eq_left ha, card_singleton]
    · rw [ite_eq_right ha, ite_eq_right ha, card_univ]
  rw [prod_congr rfl (fun a _ => h2 a), prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  have h3 : (univ.filter fun a : ι => a ∉ S) = univ \ S := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
  rw [h3, card_sdiff_of_subset (subset_univ _), card_univ]

/-- Double counting and symmetry: `|β| · #{c : v ∈ c} = |ι| · (|β|)_{|ι|}`, where `c` runs
through the injective maps `ι → β`. -/
lemma card_embeddings_through' {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    [DecidableEq β] (v : β) :
    Fintype.card β * (univ.filter fun c : ι ↪ β => ∃ y, c y = v).card =
      Fintype.card ι * (Fintype.card β).descFactorial (Fintype.card ι) := by
  classical
  have hsymm : ∀ v' : β, (univ.filter fun c : ι ↪ β => ∃ y, c y = v').card =
      (univ.filter fun c : ι ↪ β => ∃ y, c y = v).card := by
    intro v'
    apply card_nbij' (fun c => c.trans (Equiv.swap v v').toEmbedding)
      (fun c => c.trans (Equiv.swap v v').toEmbedding)
    · intro c hc
      rw [mem_coe, mem_filter] at hc ⊢
      obtain ⟨y, hy⟩ := hc.2
      exact ⟨mem_univ _, y, by simp [hy]⟩
    · intro c hc
      rw [mem_coe, mem_filter] at hc ⊢
      obtain ⟨y, hy⟩ := hc.2
      exact ⟨mem_univ _, y, by simp [hy]⟩
    · intro c _
      ext y
      simp
    · intro c _
      ext y
      simp
  have hsum : ∑ v' : β, (univ.filter fun c : ι ↪ β => ∃ y, c y = v').card =
      ∑ _c : ι ↪ β, Fintype.card ι := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    rw [← card_filter]
    have h1 : (univ.filter fun v' : β => ∃ y, c y = v') = univ.image c := by
      ext v'
      simp
    rw [h1, card_image_of_injective _ c.injective, card_univ]
  rw [sum_congr rfl (fun v' _ => hsymm v'), sum_const, sum_const, card_univ, card_univ,
    smul_eq_mul, smul_eq_mul, Fintype.card_embedding_eq] at hsum
  rw [hsum, mul_comm]

/-! ## Pools -/

/-- "A *pool* is a sequence `g = (A_1, …, A_{k-1})` of `k-1` distinct anchor classes".  The
anchor classes are indexed by `Fin J`, and `g a` is the class `A_{a+1}`. -/
abbrev Pool (k J : ℕ) : Type := Fin (k - 1) ↪ Fin J

/-- "Let `G = (J)_{k-1}` be the number of pools." -/
theorem card_pool (k J : ℕ) : Fintype.card (Pool k J) = J.descFactorial (k - 1) := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- A given anchor class belongs to a proportion `(k-1)/J` of the pools. -/
theorem card_pools_through {k J : ℕ} (A : Fin J) :
    J * (univ.filter fun g : Pool k J => ∃ a, g a = A).card =
      (k - 1) * J.descFactorial (k - 1) := by
  have h := card_embeddings_through' (ι := Fin (k - 1)) (β := Fin J) A
  rw [Fintype.card_fin, Fintype.card_fin] at h
  convert h

/-! ## The coordinates of the rows -/

/-- The coordinates `(b_1, …, b_{k-2}) ∈ 𝓑_1 × ⋯ × 𝓑_{k-2}` of a row; the elements of each set
`𝓑_a` are indexed by `Fin hm`, where `hm = m/2` (see `bval`). -/
abbrev BCoord (k hm : ℕ) : Type := Fin (k - 2) → Fin hm

/-- The indices `r = (b_1, …, b_{k-2}, c) ∈ 𝓑_1 × ⋯ × 𝓑_{k-2} × {1, …, C}` of (5.2). -/
abbrev Row (k hm C : ℕ) : Type := BCoord k hm × Fin C

/-- "a reserved row is identified with its pair `(g, r)`". -/
abbrev RRow (k J hm C : ℕ) : Type := Pool k J × Row k hm C

/-- "the total number `B = G (m/2)^{k-2} C` of pairs `(g, r)`". -/
theorem card_rrow (k J hm C : ℕ) :
    Fintype.card (RRow k J hm C) = J.descFactorial (k - 1) * (hm ^ (k - 2) * C) := by
  rw [Fintype.card_prod, card_pool, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]

variable {k J hm C m : ℕ}

/-- The element of `𝓑_{a+1}` with index `y`: "`𝓑_1` is the set of the odd elements of `Z_m`,
each of `𝓑_2, …, 𝓑_{k-2}` is the set of the even elements of `Z_m`". -/
def bval (m : ℕ) {k hm : ℕ} (a : Fin (k - 2)) (y : Fin hm) : ZMod m :=
  ((2 * (y : ℕ) + (if (a : ℕ) = 0 then 1 else 0) : ℕ) : ZMod m)

lemma bval_injective (hm2 : m = 2 * hm) (a : Fin (k - 2)) :
    Function.Injective (bval m (hm := hm) a) := by
  intro y y' h
  unfold bval at h
  have hy := y.2
  have hy' := y'.2
  have h1 := natCast_inj_of_lt (t := m) (a := 2 * (y : ℕ) + (if (a : ℕ) = 0 then 1 else 0))
    (b := 2 * (y' : ℕ) + (if (a : ℕ) = 0 then 1 else 0)) (by split_ifs <;> omega)
    (by split_ifs <;> omega) h
  exact Fin.ext (by omega)

/-- The elements `bval m a y` are precisely the elements of `Z_m` of the parity of `𝓑_{a+1}`. -/
lemma exists_bval_iff [NeZero m] (hm2 : m = 2 * hm) (a : Fin (k - 2)) (x : ZMod m) :
    (∃ y, bval m (hm := hm) a y = x) ↔ x.val % 2 = if (a : ℕ) = 0 then 1 else 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    have hy := y.2
    have hlt : 2 * (y : ℕ) + (if (a : ℕ) = 0 then 1 else 0) < m := by split_ifs <;> omega
    show ((2 * (y : ℕ) + (if (a : ℕ) = 0 then 1 else 0) : ℕ) : ZMod m).val % 2 = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    split_ifs <;> omega
  · intro hx
    have hxm := ZMod.val_lt x
    refine ⟨⟨x.val / 2, by omega⟩, ?_⟩
    unfold bval
    have h1 : 2 * (x.val / 2) + (if (a : ℕ) = 0 then 1 else 0) = x.val := by
      rw [← hx]
      omega
    show ((2 * (x.val / 2) + (if (a : ℕ) = 0 then 1 else 0) : ℕ) : ZMod m) = x
    rw [h1, ZMod.natCast_zmod_val]

/-- The sum `b_1 + ⋯ + b_{k-2}`. -/
def bsum (m : ℕ) {k hm : ℕ} (b : BCoord k hm) : ZMod m :=
  ∑ a, bval m a (b a)

/-- "The sum `b_1 + ⋯ + b_{k-2}` is odd by the choice of the sets `𝓑_a`, and `m` is a power of
two, so this sum generates `Z_m`." -/
theorem isUnit_bsum {e : ℕ} (hk : 3 ≤ k) (hpow : m = 2 ^ e) (b : BCoord k hm) :
    IsUnit (bsum m b) := by
  have h1 : bsum m b =
      ((∑ a : Fin (k - 2), (2 * (b a : ℕ) + (if (a : ℕ) = 0 then 1 else 0)) : ℕ) : ZMod m) := by
    unfold bsum bval
    rw [Nat.cast_sum]
  have h2 : ∑ a : Fin (k - 2), (if (a : ℕ) = 0 then 1 else 0) = 1 := by
    rw [sum_eq_single (⟨0, by omega⟩ : Fin (k - 2))]
    · simp
    · intro a _ ha
      have : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
      rw [ite_eq_right this]
    · intro h
      exact absurd (mem_univ _) h
  have h3 : Odd (∑ a : Fin (k - 2), (2 * (b a : ℕ) + (if (a : ℕ) = 0 then 1 else 0))) := by
    rw [sum_add_distrib, h2, ← mul_sum]
    exact ⟨_, rfl⟩
  rw [h1, hpow, ZMod.isUnit_iff_coprime]
  exact (Nat.coprime_two_right.2 h3).pow_right e

/-- The sum `b_1 + ⋯ + b_a` of the first `a` coordinates: the difference of the labels of the
`a`-th anchor (counted from `0`) and of the first anchor of a block. -/
def pre (m : ℕ) {k hm : ℕ} (b : BCoord k hm) (a : ℕ) : ZMod m :=
  ∑ a' ∈ univ.filter (fun a' : Fin (k - 2) => (a' : ℕ) < a), bval m a' (b a')

lemma pre_zero (b : BCoord k hm) : pre m b 0 = 0 := by
  unfold pre
  rw [filter_false_of_mem (fun a _ => Nat.not_lt_zero _), sum_empty]

lemma pre_succ (b : BCoord k hm) (a : ℕ) (ha : a < k - 2) :
    pre m b (a + 1) = pre m b a + bval m ⟨a, ha⟩ (b ⟨a, ha⟩) := by
  unfold pre
  have h1 : (univ.filter fun a' : Fin (k - 2) => (a' : ℕ) < a + 1) =
      insert (⟨a, ha⟩ : Fin (k - 2)) (univ.filter fun a' : Fin (k - 2) => (a' : ℕ) < a) := by
    ext a'
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [h1, sum_insert (by simp), add_comm]

lemma pre_of_le (b : BCoord k hm) (a : ℕ) (ha : k - 2 ≤ a) : pre m b a = bsum m b := by
  unfold pre bsum
  rw [filter_true_of_mem (fun a' _ => lt_of_lt_of_le a'.2 ha)]

/-- `b_{a+1} + ⋯ + b_{k-2} = (b_1 + ⋯ + b_{k-2}) - (b_1 + ⋯ + b_a)`. -/
lemma bsum_sub_pre (b : BCoord k hm) (a : ℕ) :
    bsum m b - pre m b a =
      ∑ a' ∈ univ.filter (fun a' : Fin (k - 2) => a ≤ (a' : ℕ)), bval m a' (b a') := by
  unfold bsum pre
  rw [sub_eq_iff_eq_add, ← sum_filter_add_sum_filter_not univ (fun a' : Fin (k - 2) => a ≤ (a' : ℕ))]
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  ext a'
  simp only [mem_filter, mem_univ, true_and, not_le]

/-! ## Blocks -/

/-- The `a`-th anchor (`0 ≤ a ≤ k-2`) of the block which begins at the label `x`.

"For `1 ≤ a ≤ k-2` and every `x ∈ Z_m`, we join the vertex of `A_a` with label `x` to the vertex
of `A_{a+1}` with label `x + b_a`.  This yields `m` vertex-disjoint sequences of `k-1` vertices,
each of which begins in `A_1` and ends in `A_{k-1}`.  These sequences are the *blocks* of the
row, and their vertices are its *anchors*." -/
def blockAnchor (g : Pool k J) (b : BCoord k hm) (x : ZMod m) (a : Fin (k - 1)) :
    Fin J × ZMod m :=
  (g a, x + pre m b a)

/-- Consecutive anchors of a block are joined as in the definition: the label increases by
`b_{a+1}` from the `a`-th anchor to the next. -/
lemma blockAnchor_succ (g : Pool k J) (b : BCoord k hm) (x : ZMod m) (a : ℕ) (ha : a < k - 2) :
    (blockAnchor g b x ⟨a + 1, by omega⟩).2 =
      (blockAnchor g b x ⟨a, by omega⟩).2 + bval m ⟨a, ha⟩ (b ⟨a, ha⟩) := by
  show x + pre m b (a + 1) = x + pre m b a + _
  rw [pre_succ b a ha, add_assoc]

/-- A block begins at its label in `A_1` and ends at this label plus `b_1 + ⋯ + b_{k-2}` in
`A_{k-1}`. -/
lemma blockAnchor_first (g : Pool k J) (b : BCoord k hm) (x : ZMod m) (h : 0 < k - 1) :
    blockAnchor g b x ⟨0, h⟩ = (g ⟨0, h⟩, x) := by
  show (g ⟨0, h⟩, x + pre m b 0) = _
  rw [pre_zero, add_zero]

lemma blockAnchor_last (g : Pool k J) (b : BCoord k hm) (x : ZMod m) (h : k - 2 < k - 1) :
    blockAnchor g b x ⟨k - 2, h⟩ = (g ⟨k - 2, h⟩, x + bsum m b) := by
  show (g ⟨k - 2, h⟩, x + pre m b (k - 2)) = _
  rw [pre_of_le b (k - 2) le_rfl]

/-- The blocks of a row are vertex-disjoint. -/
theorem blockAnchor_injective (g : Pool k J) (b : BCoord k hm) :
    Function.Injective fun p : ZMod m × Fin (k - 1) => blockAnchor g b p.1 p.2 := by
  rintro ⟨x, a⟩ ⟨x', a'⟩ h
  have h1 : g a = g a' := congrArg Prod.fst h
  have h2 : x + pre m b a = x' + pre m b a' := congrArg Prod.snd h
  have h3 : a = a' := g.injective h1
  subst h3
  rw [add_left_inj] at h2
  rw [h2]

/-- The anchors of a row are the vertices of the anchor classes of its pool. -/
theorem exists_blockAnchor_iff (g : Pool k J) (b : BCoord k hm) (p : Fin J × ZMod m) :
    (∃ x a, blockAnchor g b x a = p) ↔ ∃ a, g a = p.1 := by
  constructor
  · rintro ⟨x, a, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, ha⟩
    refine ⟨p.2 - pre m b a, a, ?_⟩
    show (g a, p.2 - pre m b a + pre m b a) = p
    rw [sub_add_cancel, ha]

/-! ## The cyclic order of the blocks and the gaps

"For every `z ∈ Z_m`, the *gap* `z` leads from the block which ends at the vertex of `A_{k-1}`
with label `z` to the block which begins at the vertex of `A_1` with label `z`.  The latter block
ends at the label `z + b_1 + ⋯ + b_{k-2}`, so it is followed by the gap with this label."

Thus, with `β = b_1 + ⋯ + b_{k-2}`, the block which begins at `x` is followed by the gap
`x + β`, which is followed by the block which begins at `x + β`. -/

/-- The block (given by the label at which it begins) which is reached from the block `x₀` after
`q` steps of the cyclic order. -/
def unitBlock (β x₀ : ZMod m) (q : ℕ) : ZMod m :=
  x₀ + (q : ZMod m) * β

lemma unitBlock_zero (β x₀ : ZMod m) : unitBlock β x₀ 0 = x₀ := by
  unfold unitBlock
  rw [Nat.cast_zero, zero_mul, add_zero]

lemma unitBlock_succ (β x₀ : ZMod m) (q : ℕ) :
    unitBlock β x₀ (q + 1) = unitBlock β x₀ q + β := by
  unfold unitBlock
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

lemma unitBlock_add_card (β x₀ : ZMod m) (q : ℕ) :
    unitBlock β x₀ (q + m) = unitBlock β x₀ q := by
  unfold unitBlock
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

/-- The number of steps from the block `x₀` to the block `x`. -/
def unitIdx (β x₀ x : ZMod m) : ℕ :=
  ((x - x₀) * β⁻¹).val

lemma unitIdx_lt [NeZero m] (β x₀ x : ZMod m) : unitIdx β x₀ x < m :=
  ZMod.val_lt _

lemma unitBlock_unitIdx [NeZero m] {β : ZMod m} (hβ : IsUnit β) (x₀ x : ZMod m) :
    unitBlock β x₀ (unitIdx β x₀ x) = x := by
  unfold unitBlock unitIdx
  rw [ZMod.natCast_zmod_val, mul_assoc, ZMod.inv_mul_of_unit β hβ, mul_one, add_sub_cancel]

lemma unitBlock_injOn [NeZero m] {β : ZMod m} (hβ : IsUnit β) (x₀ : ZMod m) {q q' : ℕ}
    (hq : q < m) (hq' : q' < m) (h : unitBlock β x₀ q = unitBlock β x₀ q') : q = q' := by
  unfold unitBlock at h
  exact natCast_inj_of_lt hq hq' (hβ.mul_left_injective (add_left_cancel h))

lemma unitIdx_unitBlock [NeZero m] {β : ZMod m} (hβ : IsUnit β) (x₀ : ZMod m) {q : ℕ}
    (hq : q < m) : unitIdx β x₀ (unitBlock β x₀ q) = q :=
  unitBlock_injOn hβ x₀ (unitIdx_lt _ _ _) hq (unitBlock_unitIdx hβ x₀ _)

/-- "Hence, the blocks and the gaps alternate along a single cyclic order which contains all `m`
blocks": every block is reached from the block `x₀` after exactly one number `q < m` of steps. -/
theorem existsUnique_unitBlock [NeZero m] {β : ZMod m} (hβ : IsUnit β) (x₀ x : ZMod m) :
    ∃! q, q < m ∧ unitBlock β x₀ q = x :=
  ⟨unitIdx β x₀ x, ⟨unitIdx_lt _ _ _, unitBlock_unitIdx hβ x₀ x⟩,
    fun _ hq => unitBlock_injOn hβ x₀ hq.1 (unitIdx_lt _ _ _)
      (hq.2.trans (unitBlock_unitIdx hβ x₀ x).symm)⟩

/-! ## Boundary windows and equation (5.3) -/

/-- The types `L_j` and `R_j`, `1 ≤ j ≤ k-1`, of boundary windows: `(false, j-1)` is the type
`L_j`, and `(true, j-1)` is the type `R_j`. -/
abbrev BType (k : ℕ) : Type := Bool × Fin (k - 1)

/-- The number `j` of anchors of a boundary window of the given type. -/
def BType.j (τ : BType k) : ℕ := (τ.2 : ℕ) + 1

lemma BType.one_le_j (τ : BType k) : 1 ≤ τ.j := Nat.succ_le_succ (Nat.zero_le _)

lemma BType.j_le (τ : BType k) : τ.j ≤ k - 1 := τ.2.2

/-- The positions in their block of the anchors of a boundary window: the last `j` positions for
the type `L_j` (the anchors lie in `A_{k-1}, A_{k-2}, …, A_{k-j}`), and the first `j` positions
for the type `R_j` (the anchors lie in `A_1, …, A_j`). -/
def anchorPos (τ : BType k) : Finset (Fin (k - 1)) :=
  univ.filter fun a => if τ.1 then (a : ℕ) < τ.j else k - 1 - τ.j ≤ (a : ℕ)

/-- The coordinates among `b_1, …, b_{k-2}` which occur in equation (5.3):
`D_{L_j} = (z, b_{k-j}, …, b_{k-2})` and `D_{R_j} = (z, b_1, …, b_{j-1})`. -/
def coordPos (τ : BType k) : Finset (Fin (k - 2)) :=
  univ.filter fun a => if τ.1 then (a : ℕ) + 1 < τ.j else k - 1 - τ.j ≤ (a : ℕ)

lemma card_anchorPos (τ : BType k) : (anchorPos τ).card = τ.j := by
  have h1 := τ.one_le_j
  have h2 := τ.j_le
  unfold anchorPos
  cases hτ : τ.1
  · simp only [Bool.false_eq_true, ite_false]
    rw [card_filter_fin_le _ _ (by omega)]
    omega
  · simp only [ite_true]
    rw [card_filter_fin_lt _ _ h2]

lemma card_coordPos (τ : BType k) : (coordPos τ).card = τ.j - 1 := by
  have h1 := τ.one_le_j
  have h2 := τ.j_le
  unfold coordPos
  cases hτ : τ.1
  · simp only [Bool.false_eq_true, ite_false]
    rw [card_filter_fin_le _ _ (by omega)]
    omega
  · simp only [ite_true]
    have h3 : (univ.filter fun a : Fin (k - 2) => (a : ℕ) + 1 < τ.j) =
        univ.filter fun a : Fin (k - 2) => (a : ℕ) < τ.j - 1 := by
      ext a
      simp only [mem_filter, mem_univ, true_and]
      omega
    rw [h3, card_filter_fin_lt _ _ (by omega)]

/-- The label of the anchor in the class `g a` of a boundary window at the gap `z`:
"the last `j` anchors before the gap lie in `A_{k-1}, A_{k-2}, …, A_{k-j}` and have the labels
`z`, `z - b_{k-2}`, `z - b_{k-2} - b_{k-3}` and so on, and the first `j` anchors after the gap
lie in `A_1, …, A_j` and have the labels `z`, `z + b_1`, `z + b_1 + b_2` and so on." -/
def slotLabel (τ : BType k) (b : BCoord k hm) (z : ZMod m) (a : Fin (k - 1)) : ZMod m :=
  if τ.1 then z + pre m b a else z - (bsum m b - pre m b a)

/-- The block to which the anchors of a boundary window at the gap `z` belong: the block before
the gap, which ends at the label `z`, for the types `L_j`, and the block after the gap, which
begins at the label `z`, for the types `R_j`. -/
def anchorBlock (τ : BType k) (b : BCoord k hm) (z : ZMod m) : ZMod m :=
  if τ.1 then z else z - bsum m b

lemma blockAnchor_anchorBlock (g : Pool k J) (τ : BType k) (b : BCoord k hm) (z : ZMod m)
    (a : Fin (k - 1)) :
    blockAnchor g b (anchorBlock τ b z) a = (g a, slotLabel τ b z a) := by
  unfold blockAnchor anchorBlock slotLabel
  cases τ.1
  · simp only [Bool.false_eq_true, ite_false]
    rw [sub_add, ]
  · simp only [ite_true]

/-- The anchors of the boundary window of type `τ` at the gap `z` of a row with pool `g` and
coordinates `b`: the anchors of the slot. -/
def slotAnchors (g : Pool k J) (τ : BType k) (b : BCoord k hm) (z : ZMod m) :
    Finset (Fin J × ZMod m) :=
  (anchorPos τ).image fun a => (g a, slotLabel τ b z a)

lemma card_slotAnchors (g : Pool k J) (τ : BType k) (b : BCoord k hm) (z : ZMod m) :
    (slotAnchors g τ b z).card = τ.j := by
  unfold slotAnchors
  rw [card_image_of_injective, card_anchorPos]
  intro a a' h
  exact g.injective (congrArg Prod.fst h)

/-- "The anchors of a boundary window at the gap `z` are determined by the coordinates (5.3)":
the labels of the anchors only depend on `z` and on the coordinates `b_a` with
`a ∈ coordPos τ`. -/
lemma slotLabel_congr (τ : BType k) {b b' : BCoord k hm} (z : ZMod m)
    (h : ∀ a ∈ coordPos τ, b a = b' a) {a : Fin (k - 1)} (ha : a ∈ anchorPos τ) :
    slotLabel (m := m) τ b z a = slotLabel τ b' z a := by
  unfold slotLabel
  unfold anchorPos at ha
  rw [mem_filter] at ha
  cases hτ : τ.1
  · simp only [Bool.false_eq_true, ite_false]
    rw [hτ] at ha
    simp only [Bool.false_eq_true, ite_false] at ha
    rw [bsum_sub_pre, bsum_sub_pre]
    congr 1
    apply sum_congr rfl
    intro a' ha'
    rw [mem_filter] at ha'
    rw [h a' ?_]
    unfold coordPos
    rw [mem_filter, hτ]
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨mem_univ _, by omega⟩
  · simp only [ite_true]
    rw [hτ] at ha
    simp only [ite_true] at ha
    congr 1
    unfold pre
    apply sum_congr rfl
    intro a' ha'
    rw [mem_filter] at ha'
    rw [h a' ?_]
    unfold coordPos
    rw [mem_filter, hτ]
    simp only [ite_true]
    exact ⟨mem_univ _, by omega⟩

theorem slotAnchors_congr (g : Pool k J) (τ : BType k) {b b' : BCoord k hm} (z : ZMod m)
    (h : ∀ a ∈ coordPos τ, b a = b' a) :
    slotAnchors (m := m) g τ b z = slotAnchors g τ b' z := by
  unfold slotAnchors
  apply image_congr
  intro a ha
  show (g a, slotLabel τ b z a) = (g a, slotLabel τ b' z a)
  rw [slotLabel_congr τ z h (mem_coe.1 ha)]

/-- "Conversely, the anchors determine the coordinates in (5.3), since `z` is the label of the
anchor nearest to the gap and every `b_a` is the difference of the labels of two consecutive
anchors." -/
theorem slotAnchors_injective (hk : 2 ≤ k) (hm2 : m = 2 * hm) (g : Pool k J) (τ : BType k)
    {b b' : BCoord k hm} {z z' : ZMod m}
    (h : slotAnchors g τ b z = slotAnchors g τ b' z') :
    z = z' ∧ ∀ a ∈ coordPos τ, b a = b' a := by
  have h1 := τ.one_le_j
  have h2 := τ.j_le
  -- the labels agree at every position
  have hlab : ∀ a ∈ anchorPos τ, slotLabel (m := m) τ b z a = slotLabel τ b' z' a := by
    intro a ha
    have h3 : (g a, slotLabel (m := m) τ b z a) ∈ slotAnchors g τ b' z' := by
      rw [← h]
      exact mem_image_of_mem _ ha
    obtain ⟨a', -, ha'⟩ := mem_image.1 h3
    have h4 : a' = a := g.injective (congrArg Prod.fst ha')
    subst h4
    exact (congrArg Prod.snd ha').symm
  unfold anchorPos at hlab
  unfold slotLabel at hlab
  unfold coordPos
  cases hτ : τ.1
  · -- the types `L_j`
    rw [hτ] at hlab
    simp only [Bool.false_eq_true, ite_false, mem_filter, mem_univ, true_and] at hlab ⊢
    have hz : z = z' := by
      have h3 := hlab ⟨k - 2, by omega⟩ (by show k - 1 - τ.j ≤ k - 2; omega)
      rw [pre_of_le b (k - 2) le_rfl, pre_of_le b' (k - 2) le_rfl, sub_self, sub_self, sub_zero,
        sub_zero] at h3
      exact h3
    refine ⟨hz, ?_⟩
    intro a ha
    have h3 := hlab ⟨a, by omega⟩ (by show k - 1 - τ.j ≤ (a : ℕ); omega)
    have h4 := hlab ⟨(a : ℕ) + 1, by omega⟩ (by show k - 1 - τ.j ≤ (a : ℕ) + 1; omega)
    rw [show pre m b ((⟨(a : ℕ) + 1, by omega⟩ : Fin (k - 1)) : ℕ) = pre m b ((a : ℕ) + 1) from rfl,
      show pre m b' ((⟨(a : ℕ) + 1, by omega⟩ : Fin (k - 1)) : ℕ) = pre m b' ((a : ℕ) + 1)
        from rfl, pre_succ b a a.2, pre_succ b' a a.2] at h4
    rw [show pre m b ((⟨(a : ℕ), by omega⟩ : Fin (k - 1)) : ℕ) = pre m b (a : ℕ) from rfl,
      show pre m b' ((⟨(a : ℕ), by omega⟩ : Fin (k - 1)) : ℕ) = pre m b' (a : ℕ) from rfl] at h3
    have h5 : bval m ⟨(a : ℕ), a.2⟩ (b ⟨(a : ℕ), a.2⟩) = bval m ⟨(a : ℕ), a.2⟩ (b' ⟨(a : ℕ), a.2⟩) := by
      linear_combination h4 - h3
    exact bval_injective hm2 a h5
  · -- the types `R_j`
    rw [hτ] at hlab
    simp only [ite_true, mem_filter, mem_univ, true_and] at hlab ⊢
    have hz : z = z' := by
      have h3 := hlab ⟨0, by omega⟩ (by show 0 < τ.j; omega)
      rw [show pre m b ((⟨0, by omega⟩ : Fin (k - 1)) : ℕ) = pre m b 0 from rfl,
        show pre m b' ((⟨0, by omega⟩ : Fin (k - 1)) : ℕ) = pre m b' 0 from rfl, pre_zero,
        pre_zero, add_zero, add_zero] at h3
      exact h3
    refine ⟨hz, ?_⟩
    intro a ha
    have h3 := hlab ⟨a, by omega⟩ (by show (a : ℕ) < τ.j; omega)
    have h4 := hlab ⟨(a : ℕ) + 1, by omega⟩ (by show (a : ℕ) + 1 < τ.j; omega)
    rw [show pre m b ((⟨(a : ℕ) + 1, by omega⟩ : Fin (k - 1)) : ℕ) = pre m b ((a : ℕ) + 1) from rfl,
      show pre m b' ((⟨(a : ℕ) + 1, by omega⟩ : Fin (k - 1)) : ℕ) = pre m b' ((a : ℕ) + 1)
        from rfl, pre_succ b a a.2, pre_succ b' a a.2] at h4
    rw [show pre m b ((⟨(a : ℕ), by omega⟩ : Fin (k - 1)) : ℕ) = pre m b (a : ℕ) from rfl,
      show pre m b' ((⟨(a : ℕ), by omega⟩ : Fin (k - 1)) : ℕ) = pre m b' (a : ℕ) from rfl] at h3
    have h5 : bval m ⟨(a : ℕ), a.2⟩ (b ⟨(a : ℕ), a.2⟩) = bval m ⟨(a : ℕ), a.2⟩ (b' ⟨(a : ℕ), a.2⟩) := by
      linear_combination h4 - h3
    exact bval_injective hm2 a h5

/-! ## Slots

"A *slot* consists of a pool, a type `L_j` or `R_j` and a tuple of coordinates as in (5.3), and
we say that the slot has `j` anchors."  The slot of the pool `g` and the type `τ` with the
coordinates `z` and `b_a`, `a ∈ coordPos τ`, occurs in the row `(g, (b', c))` if `b'` agrees with
`b` on `coordPos τ`. -/

/-- The number of the tuples `(b_1, …, b_{k-2})` in which a slot with `j` anchors occurs: the
slot "prescribes `j-1` of the coordinates in (5.2)".  These tuples are also the
"`(m/2)^{k-1-j}` lines along which `c` varies" of the cells in which the slot occurs. -/
theorem card_slotCoords (τ : BType k) (b : BCoord k hm) :
    (univ.filter fun b' : BCoord k hm => ∀ a ∈ coordPos τ, b' a = b a).card =
      hm ^ (k - 1 - τ.j) := by
  have h1 := τ.one_le_j
  have h2 := τ.j_le
  have h4 := card_filter_agree (coordPos τ) b
  rw [card_coordPos, Fintype.card_fin, Fintype.card_fin] at h4
  have h5 : (univ.filter fun b' : BCoord k hm => ∀ a ∈ coordPos τ, b' a = b a).card =
      hm ^ (k - 2 - (τ.j - 1)) := by
    convert h4
  rw [h5]
  congr 1
  omega

/-- "A slot with `j` anchors occurs in exactly `C (m/2)^{k-1-j}` reserved rows, once in each of
them, since it prescribes `j-1` of the coordinates in (5.2) and `z` labels one gap of each
row." -/
theorem card_slotRows (τ : BType k) (b : BCoord k hm) :
    (univ.filter fun r : Row k hm C => ∀ a ∈ coordPos τ, r.1 a = b a).card =
      C * hm ^ (k - 1 - τ.j) := by
  have h3 : (univ.filter fun r : Row k hm C => ∀ a ∈ coordPos τ, r.1 a = b a) =
      (univ.filter fun b' : BCoord k hm => ∀ a ∈ coordPos τ, b' a = b a) ×ˢ
        (univ : Finset (Fin C)) := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
  rw [h3, card_product, card_slotCoords, card_univ, Fintype.card_fin, mul_comm]

/-! ## Cells and lines

"we call a pair which consists of a reserved row `i` and a gap `z` a *cell*.  For a fixed pool,
a cell is given by the `k` coordinates `b_1, …, b_{k-2}, c, z`, and a *line of cells* consists
of the cells of the pool which agree in all but one of these coordinates." -/

/-- The `k` coordinates of a cell of a fixed pool. -/
abbrev CellC (k hm C m : ℕ) : Type := BCoord k hm × Fin C × ZMod m

/-- One of the `k` coordinates `b_1, …, b_{k-2}, c, z` of a cell. -/
inductive Dir (k : ℕ) : Type
  | b (a : Fin (k - 2)) : Dir k
  | c : Dir k
  | z : Dir k
  deriving DecidableEq

/-- The coordinates are `k - 2` coordinates `b_a`, the coordinate `c` and the coordinate `z`. -/
def Dir.equiv (k : ℕ) : Dir k ≃ Option (Option (Fin (k - 2))) where
  toFun := fun d => match d with
    | .b a => some (some a)
    | .c => some none
    | .z => none
  invFun := fun o => match o with
    | some (some a) => .b a
    | some none => .c
    | none => .z
  left_inv := by
    intro d
    cases d <;> rfl
  right_inv := by
    intro o
    rcases o with _ | _ | a <;> rfl

instance : Fintype (Dir k) := Fintype.ofEquiv _ (Dir.equiv k).symm

lemma card_dir (k : ℕ) : Fintype.card (Dir k) = k - 2 + 2 := by
  rw [Fintype.card_congr (Dir.equiv k), Fintype.card_option, Fintype.card_option,
    Fintype.card_fin]

/-- The number of values of a coordinate. -/
def dirSize (hm C m : ℕ) : Dir k → ℕ
  | .b _ => hm
  | .c => C
  | .z => m

/-- The cell which is obtained from the cell `x` when the coordinate `d` is replaced by its
`y`-th value.  The cells `cellAt d x y`, where `y` varies, form the line of cells through `x`
along which the coordinate `d` varies. -/
def cellAt : (d : Dir k) → CellC k hm C m → Fin (dirSize hm C m d) → CellC k hm C m
  | .b a, x, y => (Function.update x.1 a y, x.2.1, x.2.2)
  | .c, x, y => (x.1, y, x.2.2)
  | .z, x, y => (x.1, x.2.1, ((y : ℕ) : ZMod m))

lemma cellAt_injective (d : Dir k) (x : CellC k hm C m) : Function.Injective (cellAt d x) := by
  intro y y' h
  cases d with
  | b a =>
    change Fin hm at y y'
    have h1 : Function.update x.1 a y a = Function.update x.1 a y' a :=
      congrFun (congrArg Prod.fst h) a
    rwa [Function.update_self, Function.update_self] at h1
  | c => exact congrArg (fun p : CellC k hm C m => p.2.1) h
  | z =>
    have h1 : (((y : ℕ) : ZMod m)) = ((y' : ℕ) : ZMod m) :=
      congrArg (fun p : CellC k hm C m => p.2.2) h
    exact Fin.ext (natCast_inj_of_lt y.2 y'.2 h1)

/-- Cells of two lines along which the same coordinate varies can only agree if they belong to
the same value of this coordinate. -/
lemma cellAt_eq_imp (d : Dir k) {x x' : CellC k hm C m} {y y' : Fin (dirSize hm C m d)}
    (h : cellAt d x y = cellAt d x' y') : y = y' := by
  cases d with
  | b a =>
    change Fin hm at y y'
    have h1 : Function.update x.1 a y a = Function.update x'.1 a y' a :=
      congrFun (congrArg Prod.fst h) a
    rwa [Function.update_self, Function.update_self] at h1
  | c => exact congrArg (fun p : CellC k hm C m => p.2.1) h
  | z =>
    have h1 : (((y : ℕ) : ZMod m)) = ((y' : ℕ) : ZMod m) :=
      congrArg (fun p : CellC k hm C m => p.2.2) h
    exact Fin.ext (natCast_inj_of_lt y.2 y'.2 h1)

/-- The reserved row of the cell with the coordinates `x` of the pool `g`. -/
def cellRow (g : Pool k J) (x : CellC k hm C m) : RRow k J hm C :=
  (g, (x.1, x.2.1))

/-- A cell is determined by its row and its gap. -/
lemma cellRow_gap_injective (g : Pool k J) {x x' : CellC k hm C m}
    (h1 : cellRow g x = cellRow g x') (h2 : x.2.2 = x'.2.2) : x = x' := by
  have h3 : x.1 = x'.1 := congrArg (fun r : RRow k J hm C => r.2.1) h1
  have h4 : x.2.1 = x'.2.1 := congrArg (fun r : RRow k J hm C => r.2.2) h1
  exact Prod.ext h3 (Prod.ext h4 h2)

/-- Along a line of cells on which a coordinate other than `z` varies, the gap is constant and
the cells lie in distinct rows. -/
lemma gap_cellAt {d : Dir k} (hd : d ≠ Dir.z) (x : CellC k hm C m)
    (y : Fin (dirSize hm C m d)) : (cellAt d x y).2.2 = x.2.2 := by
  cases d with
  | b a => rfl
  | c => rfl
  | z => exact absurd rfl hd

lemma cellRow_cellAt_injective (g : Pool k J) {d : Dir k} (hd : d ≠ Dir.z)
    (x : CellC k hm C m) : Function.Injective fun y => cellRow g (cellAt d x y) := by
  intro y y' h
  exact cellAt_injective d x
    (cellRow_gap_injective g h (by rw [gap_cellAt hd, gap_cellAt hd]))

/-- Along a line of cells on which the coordinate `z` varies, the row is constant, and the gaps
are all the gaps of the row. -/
lemma cellRow_cellAt_z (g : Pool k J) (x : CellC k hm C m)
    (y : Fin (dirSize hm C m (Dir.z : Dir k))) : cellRow g (cellAt Dir.z x y) = cellRow g x :=
  rfl

lemma gap_cellAt_z (x : CellC k hm C m) (y : Fin (dirSize hm C m (Dir.z : Dir k))) :
    (cellAt Dir.z x y).2.2 = ((y : ℕ) : ZMod m) :=
  rfl

/-! ## The anchor classes in `V` and the interiors of the pools -/

section Interior

variable {V : Type*} [Fintype V] [DecidableEq V] [NeZero m]

/-- The interior `I_g = V ∖ (A_1 ∪ ⋯ ∪ A_{k-1})` of the pool `g = (A_1, …, A_{k-1})`, where
`α (A, x)` is the vertex of the anchor class `A` with label `x`. -/
def interior (α : Fin J × ZMod m ↪ V) (g : Pool k J) : Finset V :=
  univ \ (univ.filter fun p : Fin J × ZMod m => ∃ a, g a = p.1).map α

lemma mem_interior {α : Fin J × ZMod m ↪ V} {g : Pool k J} {v : V} :
    v ∈ interior α g ↔ ∀ p : Fin J × ZMod m, α p = v → ∀ a, g a ≠ p.1 := by
  unfold interior
  simp only [mem_sdiff, mem_univ, true_and, mem_map, mem_filter, not_exists, not_and]
  constructor
  · intro h p hp a ha
    exact h p ⟨a, ha⟩ hp
  · rintro h p ⟨a, ha⟩ hp
    exact h p hp a ha

/-- The vertices outside the interior of a pool are its anchors. -/
lemma notMem_interior {α : Fin J × ZMod m ↪ V} {g : Pool k J} {v : V} :
    v ∉ interior α g ↔ ∃ a x, α (g a, x) = v := by
  rw [mem_interior]
  push Not
  constructor
  · rintro ⟨p, hp, a, ha⟩
    exact ⟨a, p.2, by rw [ha]; exact hp⟩
  · rintro ⟨a, x, h⟩
    exact ⟨(g a, x), h, a, rfl⟩

/-- The interior of a pool has `s = n - (k-1)m` vertices. -/
theorem card_interior (α : Fin J × ZMod m ↪ V) (g : Pool k J) :
    (interior α g).card = Fintype.card V - (k - 1) * m := by
  unfold interior
  rw [card_sdiff_of_subset (subset_univ _), card_univ, card_map]
  congr 1
  have h1 : (univ.filter fun p : Fin J × ZMod m => ∃ a, g a = p.1) =
      (univ.image g) ×ˢ (univ : Finset (ZMod m)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_image, and_true]
  rw [h1, card_product, card_image_of_injective _ g.injective, card_univ, card_univ,
    Fintype.card_fin, ZMod.card]

/-- "A given vertex lies in the interiors of all but a proportion of at most `(k-1)/J` of the
pools, so every set of at most `2k` vertices is contained in the interiors of all but a
proportion `O_k(1/J)` of the pools": a set `S` of vertices is not contained in the interior of
a proportion of at most `|S|(k-1)/J` of the pools. -/
theorem card_pools_not_interior (α : Fin J × ZMod m ↪ V) (S : Finset V) :
    J * (univ.filter fun g : Pool k J => ¬ S ⊆ interior α g).card ≤
      S.card * ((k - 1) * J.descFactorial (k - 1)) := by
  classical
  have h1 : (univ.filter fun g : Pool k J => ¬ S ⊆ interior α g) ⊆
      S.biUnion fun v => univ.filter fun g : Pool k J => v ∉ interior α g := by
    intro g hg
    rw [mem_filter, not_subset] at hg
    obtain ⟨v, hv, hvg⟩ := hg.2
    exact mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨mem_univ _, hvg⟩⟩
  have h2 : ∀ v : V, J * (univ.filter fun g : Pool k J => v ∉ interior α g).card ≤
      (k - 1) * J.descFactorial (k - 1) := by
    intro v
    by_cases hv : ∃ p : Fin J × ZMod m, α p = v
    · obtain ⟨p, rfl⟩ := hv
      rw [← card_pools_through (k := k) p.1]
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro g hg
      rw [mem_filter, notMem_interior] at hg
      obtain ⟨a, x, hax⟩ := hg.2
      rw [mem_filter]
      exact ⟨mem_univ _, a, congrArg Prod.fst (α.injective hax)⟩
    · have h3 : (univ.filter fun g : Pool k J => v ∉ interior α g) = ∅ := by
        apply filter_false_of_mem
        intro g _
        rw [notMem_interior]
        rintro ⟨a, x, hax⟩
        exact hv ⟨_, hax⟩
      rw [h3, card_empty, mul_zero]
      exact Nat.zero_le _
  calc J * (univ.filter fun g : Pool k J => ¬ S ⊆ interior α g).card
      ≤ J * (S.biUnion fun v => univ.filter fun g : Pool k J => v ∉ interior α g).card :=
        Nat.mul_le_mul_left _ (card_le_card h1)
    _ ≤ J * ∑ v ∈ S, (univ.filter fun g : Pool k J => v ∉ interior α g).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ v ∈ S, J * (univ.filter fun g : Pool k J => v ∉ interior α g).card := mul_sum _ _ _
    _ ≤ ∑ _v ∈ S, (k - 1) * J.descFactorial (k - 1) := sum_le_sum fun v _ => h2 v
    _ = S.card * ((k - 1) * J.descFactorial (k - 1)) := by rw [sum_const, smul_eq_mul]

end Interior

end TCF.Section5
