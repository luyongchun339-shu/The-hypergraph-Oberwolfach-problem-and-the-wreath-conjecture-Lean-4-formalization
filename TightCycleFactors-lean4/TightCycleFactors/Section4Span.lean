/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section4Span.lean`: Section 4 of the paper, "Proof of Lemma 3.1" — the verification of
the integer span condition.

"It remains to verify the integer span condition.  In every chosen row `r`, we partition `I(r)`
arbitrarily into sets of size `b`, and we place the template on each of them.  The sum of the
edge vectors of these placements is congruent to `0`, and it agrees with the edge vector of the
host in colour `X`.  Let `E₁` be the family of the windows of these placements, and let
`E₂ = (R ∩ H) ∪ L`.  In colour `P`, the two vectors are the sums of `χ(e)` over the members `e`
of `E₁` and of `E₂`, respectively.  Every vertex lies in equally many members of `E₁` and of
`E₂`.  …  By Lemma 2.3(iv), it therefore suffices to show that `Q ≡ 0` for every swap `Q` of
overlap `r₀ = max{0, 2k - b}`.  Here, `r₀ ≤ k - 2`, since `b ≥ k + 2`.

Consider a placement of the template and two vertices `x` and `y` which are consecutive in its
cyclic order.  If `x` and `y` are exchanged, then the edges of colour `X` do not change.  By
(2.4), the edge vectors of the two placements therefore differ by the swap `Q(A, x, y, A')`,
where `A` is the set of the `k - 1` vertices before `x` and `A'` is the set of the `k - 1`
vertices after `y`, and so this swap is congruent to `0`.  …  Conversely, every swap of overlap
`r₀` arises in this way, since all placements may be used, whether they are allowed or not.
Indeed, given `x`, `y`, `A` and `A'`, we arrange along this sequence the vertices of
`A' ∖ A`, then those of `A ∩ A'` or, if this set is empty, `b - 2k` further vertices, and then
the vertices of `A ∖ A'`.  Hence, the host satisfies the integer span condition."

* `edgeVec_place`, `edgeVec_host4`: the edge vectors of a placement and of the host.
* `swap_mem_of_list`, `swap_mem_lattice`: every swap of overlap `r₀` is congruent to `0`.
* `integerSpan_host4`: the host satisfies the integer span condition.
-/
module

public import TightCycleFactors.Section4Design
public import TightCycleFactors.Exchange
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section4

open Design

/-! ## Edge vectors -/

section EdgeVec

variable {k : ℕ} (T : TemplateSystem k) {U : Type*} [DecidableEq U]

lemma edgeVec_union (A B : Finset (T.CEdge U)) (h : Disjoint A B) :
    T.edgeVec (A ∪ B) = T.edgeVec A + T.edgeVec B := by
  funext f
  simp only [TemplateSystem.edgeVec, Pi.add_apply, mem_union]
  by_cases hA : f ∈ A <;> by_cases hB : f ∈ B
  · exact absurd hB (disjoint_left.1 h hA)
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

lemma edgeVec_image {α : Type*} (S : Finset α) (g : α → T.CEdge U)
    (hg : Set.InjOn g (S : Set α)) :
    T.edgeVec (S.image g) = ∑ a ∈ S, Pi.single (g a) (1 : ℤ) := by
  funext f
  rw [Finset.sum_apply]
  simp only [TemplateSystem.edgeVec, Pi.single_apply]
  by_cases h : f ∈ S.image g
  · obtain ⟨a₀, ha₀, rfl⟩ := mem_image.1 h
    rw [ite_eq_left h, Finset.sum_eq_single a₀]
    · simp
    · intro a ha hne
      rw [ite_eq_right]
      intro h'
      exact hne (hg ha ha₀ h'.symm)
    · intro h'
      exact absurd ha₀ h'
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    rw [ite_eq_right]
    intro h'
    exact h (h' ▸ mem_image_of_mem g ha)

end EdgeVec

variable {V : Type*} [DecidableEq V] {k m : ℕ}

/-- `χ(e)`: "the coordinate vector of the edge of colour `P` on `e`". -/
def χ4 (k b m : ℕ) [NeZero b] (e : Finset V) : (T4 k b).CEdge (U4 V k m) → ℤ :=
  Pi.single (pE k b m e) 1

/-- The coordinate vector of the edge of colour `X` on `{v} ∪ r`. -/
def ξ4 (b : ℕ) [NeZero b] (v : V) (r : Fin (k - 1) → Fin m) : (T4 k b).CEdge (U4 V k m) → ℤ :=
  Pi.single (xE b v r) 1

section Vectors

variable (b : ℕ) [NeZero b]

lemma pEdges_place_eq (hk : 2 ≤ k) (hkb : k ≤ b) {c : ZMod b → V} (hc : Function.Injective c)
    (r : Fin (k - 1) → Fin m) :
    (T4 k b).pEdges (cl4 V k b m) (place b c hc r) =
      (univ.image fun z : ZMod b => pE k b m (cycWindow k c z)) ∪
        (univ.image fun y : ZMod b => xE b (c y) r) := by
  ext f
  rw [mem_pEdges_place b hk hkb hc r f, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨z, rfl⟩ | ⟨y, rfl⟩)
    · exact Or.inl ⟨z, mem_univ _, rfl⟩
    · exact Or.inr ⟨y, mem_univ _, rfl⟩
  · rintro (⟨z, -, rfl⟩ | ⟨y, -, rfl⟩)
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr ⟨y, rfl⟩

/-- The edge vector of a placement: the sum of `χ(e)` over its windows `e`, plus the coordinate
vectors of its edges of colour `X`. -/
lemma edgeVec_place (hk : 2 ≤ k) (hkb : k < b) {c : ZMod b → V} (hc : Function.Injective c)
    (r : Fin (k - 1) → Fin m) :
    (T4 k b).edgeVec ((T4 k b).pEdges (cl4 V k b m) (place b c hc r)) =
      ∑ z : ZMod b, χ4 k b m (cycWindow k c z) + ∑ y : ZMod b, ξ4 b (c y) r := by
  have hdisj : Disjoint (univ.image fun z : ZMod b => pE k b m (cycWindow k c z))
      (univ.image fun y : ZMod b => xE b (c y) r) := by
    rw [disjoint_left]
    intro f hf hf'
    obtain ⟨z, -, rfl⟩ := mem_image.1 hf
    obtain ⟨y, -, hy⟩ := mem_image.1 hf'
    exact pE_ne_xE b _ _ _ hy.symm
  have hinj1 : Set.InjOn (fun z : ZMod b => pE k b m (cycWindow k c z))
      ((univ : Finset (ZMod b)) : Set (ZMod b)) := by
    intro z _ z' _ h
    exact cycWindow_injective hc (by omega) hkb (pE_injective b h)
  have hinj2 : Set.InjOn (fun y : ZMod b => xE b (c y) r)
      ((univ : Finset (ZMod b)) : Set (ZMod b)) := by
    intro y _ y' _ h
    exact hc (xE_inj b h).1
  rw [pEdges_place_eq b hk hkb.le hc r, edgeVec_union _ _ _ hdisj, edgeVec_image _ _ _ hinj1,
    edgeVec_image _ _ _ hinj2]
  rfl

/-- The edge vector of the host. -/
lemma edgeVec_host4 (I : (Fin (k - 1) → Fin m) → Finset V) (Hrem : Finset (Finset V)) :
    (T4 k b).edgeVec (host4 b I Hrem) =
      ∑ e ∈ Hrem, χ4 k b m e + ∑ r, ∑ v ∈ I r, ξ4 b v r := by
  have h1 : host4 b I Hrem = Hrem.image (pE k b m) ∪
      ((univ : Finset (Fin (k - 1) → Fin m)).sigma I).image (fun p => xE b p.2 p.1) := by
    unfold host4
    congr 1
    ext f
    simp only [mem_biUnion, mem_image, mem_sigma, mem_univ, true_and]
    constructor
    · rintro ⟨r, v, hv, rfl⟩
      exact ⟨⟨r, v⟩, hv, rfl⟩
    · rintro ⟨⟨r, v⟩, hv, rfl⟩
      exact ⟨r, v, hv, rfl⟩
  have hdisj : Disjoint (Hrem.image (pE k b m))
      (((univ : Finset (Fin (k - 1) → Fin m)).sigma I).image (fun p => xE b p.2 p.1)) := by
    rw [disjoint_left]
    intro f hf hf'
    obtain ⟨e, -, rfl⟩ := mem_image.1 hf
    obtain ⟨p, -, hp⟩ := mem_image.1 hf'
    exact pE_ne_xE b _ _ _ hp.symm
  have hinj1 : Set.InjOn (pE (V := V) k b m) (Hrem : Set (Finset V)) :=
    (pE_injective b).injOn
  have hinj2 : Set.InjOn (fun p : (_ : Fin (k - 1) → Fin m) × V => xE b p.2 p.1)
      (((univ : Finset (Fin (k - 1) → Fin m)).sigma I : Finset _) : Set _) := by
    rintro ⟨r, v⟩ _ ⟨r', v'⟩ _ h
    obtain ⟨rfl, rfl⟩ := xE_inj b h
    rfl
  rw [h1, edgeVec_union _ _ _ hdisj, edgeVec_image _ _ _ hinj1, edgeVec_image _ _ _ hinj2,
    Finset.sum_sigma]
  rfl

end Vectors

/-! ## Sequences of vertices -/

/-- A sequence of distinct vertices which consists of the vertices of three pairwise disjoint
sets `Y₁`, `Y₂`, `Y₃`, in this order. -/
lemma exists_list_blocks (Y₁ Y₂ Y₃ : Finset V) (h12 : Disjoint Y₁ Y₂) (h13 : Disjoint Y₁ Y₃)
    (h23 : Disjoint Y₂ Y₃) :
    ∃ L : List V, L.Nodup ∧ L.length = Y₁.card + Y₂.card + Y₃.card ∧
      (∀ v, v ∈ L ↔ v ∈ Y₁ ∨ v ∈ Y₂ ∨ v ∈ Y₃) ∧
      (L.take Y₁.card).toFinset = Y₁ ∧ (L.take (Y₁.card + Y₂.card)).toFinset = Y₁ ∪ Y₂ ∧
      (L.drop Y₁.card).toFinset = Y₂ ∪ Y₃ ∧ (L.drop (Y₁.card + Y₂.card)).toFinset = Y₃ := by
  refine ⟨Y₁.toList ++ (Y₂.toList ++ Y₃.toList), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨Y₁.nodup_toList, ⟨Y₂.nodup_toList, Y₃.nodup_toList, ?_⟩, ?_⟩
    · intro a ha c hc hac
      rw [Finset.mem_toList] at ha hc
      exact (disjoint_left.1 h23) ha (hac ▸ hc)
    · intro a ha c hc hac
      rw [Finset.mem_toList] at ha
      rw [List.mem_append, Finset.mem_toList, Finset.mem_toList] at hc
      rcases hc with hc | hc
      · exact (disjoint_left.1 h12) ha (hac ▸ hc)
      · exact (disjoint_left.1 h13) ha (hac ▸ hc)
  · simp only [List.length_append, Finset.length_toList]
    omega
  · intro v
    simp only [List.mem_append, Finset.mem_toList]
  · rw [List.take_left' (Y₁.length_toList), Finset.toList_toFinset]
  · rw [← List.append_assoc, List.take_left' (by
      rw [List.length_append, Finset.length_toList, Finset.length_toList]),
      List.toFinset_append, Finset.toList_toFinset, Finset.toList_toFinset]
  · rw [List.drop_left' (Y₁.length_toList), List.toFinset_append, Finset.toList_toFinset,
      Finset.toList_toFinset]
  · rw [← List.append_assoc, List.drop_left' (by
      rw [List.length_append, Finset.length_toList, Finset.length_toList]),
      Finset.toList_toFinset]

/-! ## Every swap of overlap `r₀` is congruent to `0` -/

section Swap

variable (b : ℕ) [NeZero b]

/-- "Consider a placement of the template and two vertices `x` and `y` which are consecutive in
its cyclic order.  If `x` and `y` are exchanged, then the edges of colour `X` do not change.  By
(2.4), the edge vectors of the two placements therefore differ by the swap `Q(A, x, y, A')`,
where `A` is the set of the `k - 1` vertices before `x` and `A'` is the set of the `k - 1`
vertices after `y`, and so this swap is congruent to `0`."

Here the cyclic order is `x, y, L'`, where `L'` is a sequence of `b - 2` further distinct
vertices; the set `B = A'` consists of the first `k - 1` vertices of `L'`, and `A` consists of
its last `k - 1` vertices. -/
lemma swap_mem_of_list (hk : 2 ≤ k) (hkb : k + 2 ≤ b) (r : Fin (k - 1) → Fin m) {x y : V}
    (hxy : x ≠ y) {A B : Finset V} (L' : List V) (hnd : L'.Nodup) (hlen : L'.length = b - 2)
    (hx : x ∉ L') (hy : y ∉ L') (hB : (L'.take (k - 1)).toFinset = B)
    (hA : (L'.drop (b - 2 - (k - 1))).toFinset = A) :
    χ4 k b m (insert x A) + χ4 k b m (insert y B) - χ4 k b m (insert y A) -
        χ4 k b m (insert x B) ∈ (T4 k b).placementLattice (cl4 V k b m) := by
  -- the cyclic order `x, y, L'`
  have hLlen : (x :: y :: L').length = b := by
    simp only [List.length_cons, hlen]
    omega
  have hLnd : (x :: y :: L').Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, hy, hnd⟩
    rw [List.mem_cons, not_or]
    exact ⟨hxy, hx⟩
  let c : ZMod b → V := fun z => (x :: y :: L')[z.val]'(by rw [hLlen]; exact ZMod.val_lt z)
  have hcj : ∀ (j : ℕ) (hj : j < b),
      c (j : ZMod b) = (x :: y :: L')[j]'(by rw [hLlen]; exact hj) := by
    intro j hj
    have hv : ((j : ℕ) : ZMod b).val = j := ZMod.val_natCast_of_lt hj
    simp only [c, hv]
  have hc : Function.Injective c := by
    intro z z' h
    exact ZMod.val_injective b ((hLnd.getElem_inj_iff).1 h)
  have hc0 : c ((0 : ℕ) : ZMod b) = x := by
    rw [hcj 0 (by omega)]
    rfl
  have hc1 : c ((1 : ℕ) : ZMod b) = y := by
    rw [hcj 1 (by omega)]
    rfl
  have hc2 : ∀ (j : ℕ) (hj : j < b - 2),
      c ((2 + j : ℕ) : ZMod b) = L'[j]'(by rw [hlen]; exact hj) := by
    intro j hj
    rw [hcj (2 + j) (by omega)]
    simp only [show 2 + j = j + 1 + 1 by omega, List.getElem_cons_succ]
  -- the vertices after `y` and the vertices before `x`
  have wB : ∀ v, v ∈ B ↔ ∃ j, j < k - 1 ∧ c ((2 + j : ℕ) : ZMod b) = v := by
    intro v
    rw [← hB, List.mem_toFinset, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨j, hm, rfl⟩
      have h1 : j < k - 1 := lt_of_lt_of_le hm (min_le_left _ _)
      have h2 : j < b - 2 := by
        have := lt_of_lt_of_le hm (min_le_right _ _)
        omega
      exact ⟨j, h1, hc2 j h2⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, lt_min hj (by omega), (hc2 j (by omega)).symm⟩
  have wA : ∀ v, v ∈ A ↔ ∃ j, j < k - 1 ∧ c ((b - (k - 1) + j : ℕ) : ZMod b) = v := by
    intro v
    rw [← hA, List.mem_toFinset, List.mem_drop_iff_getElem]
    constructor
    · rintro ⟨j, hm, rfl⟩
      have h1 : j < k - 1 := by omega
      refine ⟨j, h1, ?_⟩
      have h2 : b - (k - 1) + j = 2 + (b - 2 - (k - 1) + j) := by omega
      rw [h2, hc2 _ (by omega)]
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, by omega, ?_⟩
      have h2 : b - (k - 1) + j = 2 + (b - 2 - (k - 1) + j) := by omega
      rw [h2, hc2 _ (by omega)]
  -- the two windows which contain exactly one of `x` and `y`
  have hne01 : ((0 : ℕ) : ZMod b) ≠ ((1 : ℕ) : ZMod b) := fun h => by
    have := natCast_inj_of_lt (by omega) (by omega) h
    omega
  have W1 : cycWindow k c ((1 : ℕ) : ZMod b) = insert y B := by
    ext v
    rw [mem_cycWindow, mem_insert, wB]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · left
        rw [h0, Nat.cast_zero, add_zero, hc1]
      · right
        refine ⟨j - 1, by omega, ?_⟩
        congr 1
        have : 2 + (j - 1) = 1 + j := by omega
        rw [this]
        push_cast
        rfl
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, by omega, by rw [Nat.cast_zero, add_zero, hc1]⟩
      · refine ⟨j + 1, by omega, ?_⟩
        congr 1
        have : 2 + j = 1 + (j + 1) := by omega
        rw [this]
        push_cast
        rfl
  have hzA : ((b - (k - 1) : ℕ) : ZMod b) + ((k - 1 : ℕ) : ZMod b) = ((0 : ℕ) : ZMod b) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self, Nat.cast_zero]
  have WA : cycWindow k c ((b - (k - 1) : ℕ) : ZMod b) = insert x A := by
    ext v
    rw [mem_cycWindow, mem_insert, wA]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge j (k - 1) with h0 | h0
      · right
        refine ⟨j, h0, ?_⟩
        congr 1
        push_cast
        rfl
      · left
        have : j = k - 1 := by omega
        rw [this, hzA, hc0]
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k - 1, by omega, by rw [hzA, hc0]⟩
      · refine ⟨j, by omega, ?_⟩
        congr 1
        push_cast
        rfl
  -- the cyclic order in which `x` and `y` are exchanged
  let s : Equiv.Perm (ZMod b) := Equiv.swap ((0 : ℕ) : ZMod b) ((1 : ℕ) : ZMod b)
  have hs0 : s ((0 : ℕ) : ZMod b) = ((1 : ℕ) : ZMod b) := Equiv.swap_apply_left _ _
  have hs1 : s ((1 : ℕ) : ZMod b) = ((0 : ℕ) : ZMod b) := Equiv.swap_apply_right _ _
  have hsfix : ∀ j : ℕ, 2 ≤ j → j < b → s (j : ZMod b) = (j : ZMod b) := by
    intro j hj2 hjb
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      have := natCast_inj_of_lt hjb (by omega) h
      omega
    · intro h
      have := natCast_inj_of_lt hjb (by omega) h
      omega
  have hc' : Function.Injective fun z => c (s z) := hc.comp s.injective
  have W1' : cycWindow k (fun z => c (s z)) ((1 : ℕ) : ZMod b) = insert x B := by
    ext v
    rw [mem_cycWindow, mem_insert, wB]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · left
        show c (s _) = x
        rw [h0, Nat.cast_zero, add_zero, hs1, hc0]
      · right
        refine ⟨j - 1, by omega, ?_⟩
        show _ = c (s _)
        have h1 : ((1 : ℕ) : ZMod b) + (j : ZMod b) = ((2 + (j - 1) : ℕ) : ZMod b) := by
          have : 2 + (j - 1) = 1 + j := by omega
          rw [this]
          push_cast
          rfl
        rw [h1, hsfix _ (by omega) (by omega)]
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · refine ⟨0, by omega, ?_⟩
        show c (s _) = _
        rw [Nat.cast_zero, add_zero, hs1, hc0]
      · refine ⟨j + 1, by omega, ?_⟩
        show c (s _) = _
        have h1 : ((1 : ℕ) : ZMod b) + ((j + 1 : ℕ) : ZMod b) = ((2 + j : ℕ) : ZMod b) := by
          have : 2 + j = 1 + (j + 1) := by omega
          rw [this]
          push_cast
          rfl
        rw [h1, hsfix _ (by omega) (by omega)]
  have WA' : cycWindow k (fun z => c (s z)) ((b - (k - 1) : ℕ) : ZMod b) = insert y A := by
    ext v
    rw [mem_cycWindow, mem_insert, wA]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge j (k - 1) with h0 | h0
      · right
        refine ⟨j, h0, ?_⟩
        show _ = c (s _)
        rw [← Nat.cast_add, hsfix _ (by omega) (by omega)]
      · left
        have : j = k - 1 := by omega
        show c (s _) = y
        rw [this, hzA, hs0, hc1]
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · refine ⟨k - 1, by omega, ?_⟩
        show c (s _) = _
        rw [hzA, hs0, hc1]
      · refine ⟨j, by omega, ?_⟩
        show c (s _) = _
        rw [← Nat.cast_add, hsfix _ (by omega) (by omega)]
  -- "A window which contains both `a` and `b` or neither of them is the same set after `a`
  -- and `b` are exchanged."
  have Wsame : ∀ z : ZMod b, z ≠ ((1 : ℕ) : ZMod b) ∧ z ≠ ((b - (k - 1) : ℕ) : ZMod b) →
      χ4 k b m (cycWindow k c z) - χ4 k b m (cycWindow k (fun z => c (s z)) z) = 0 := by
    rintro z ⟨hz1, hzA'⟩
    have hmove : ∀ j : ℕ, j < k → ∃ j' : ℕ, j' < k ∧ z + (j' : ZMod b) = s (z + (j : ZMod b)) := by
      intro j hj
      by_cases h0 : z + (j : ZMod b) = ((0 : ℕ) : ZMod b)
      · rw [h0, hs0]
        by_cases hj1 : j + 1 < k
        · refine ⟨j + 1, hj1, ?_⟩
          push_cast
          rw [← add_assoc, h0]
          push_cast
          ring
        · exfalso
          have hjk : j = k - 1 := by omega
          rw [hjk, ← hzA] at h0
          exact hzA' (add_right_cancel h0)
      · by_cases h1 : z + (j : ZMod b) = ((1 : ℕ) : ZMod b)
        · rw [h1, hs1]
          rcases Nat.eq_zero_or_pos j with hj0 | hj0
          · exfalso
            rw [hj0, Nat.cast_zero, add_zero] at h1
            exact hz1 h1
          · refine ⟨j - 1, by omega, ?_⟩
            have h2 : ((j : ℕ) : ZMod b) = ((j - 1 : ℕ) : ZMod b) + 1 := by
              have : j = j - 1 + 1 := by omega
              conv_lhs => rw [this]
              push_cast
              rfl
            rw [h2, ← add_assoc] at h1
            have h3 : z + ((j - 1 : ℕ) : ZMod b) + 1 = ((0 : ℕ) : ZMod b) + 1 := by
              rw [h1]
              push_cast
              ring
            exact add_right_cancel h3
        · exact ⟨j, hj, (Equiv.swap_apply_of_ne_of_ne h0 h1).symm⟩
    have hW : cycWindow k (fun z => c (s z)) z = cycWindow k c z := by
      ext v
      rw [mem_cycWindow, mem_cycWindow]
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨j', hj', h⟩ := hmove j hj
        exact ⟨j', hj', by rw [h]⟩
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨j', hj', h⟩ := hmove j hj
        refine ⟨j', hj', ?_⟩
        show c (s _) = _
        rw [h]
        congr 1
        exact Equiv.swap_apply_self _ _ _
    rw [hW, sub_self]
  have hne1A : ((1 : ℕ) : ZMod b) ≠ ((b - (k - 1) : ℕ) : ZMod b) := fun h => by
    have := natCast_inj_of_lt (by omega) (by omega) h
    omega
  have hsum : ∑ z : ZMod b, χ4 k b m (cycWindow k c z) -
      ∑ z : ZMod b, χ4 k b m (cycWindow k (fun z => c (s z)) z) =
      (χ4 k b m (insert y B) - χ4 k b m (insert x B)) +
        (χ4 k b m (insert x A) - χ4 k b m (insert y A)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add _ _ hne1A Wsame, W1, W1', WA, WA']
  -- the edges of colour `X` do not change
  have hX : ∑ z : ZMod b, ξ4 b (c (s z)) r = ∑ z : ZMod b, ξ4 b (c z) r :=
    Equiv.sum_comp s (fun z => ξ4 b (c z) r)
  -- both placements belong to the lattice
  have hgen : ∀ (c₀ : ZMod b → V) (hc₀ : Function.Injective c₀),
      (T4 k b).edgeVec ((T4 k b).pEdges (cl4 V k b m) (place b c₀ hc₀ r)) ∈
        (T4 k b).placementLattice (cl4 V k b m) :=
    fun c₀ hc₀ => AddSubgroup.subset_closure ⟨(), place b c₀ hc₀ r, rfl⟩
  have hdiff := AddSubgroup.sub_mem _ (hgen c hc) (hgen _ hc')
  rw [edgeVec_place b hk (by omega) hc r, edgeVec_place b hk (by omega) hc' r, hX,
    add_sub_add_right_eq_sub, hsum] at hdiff
  have heq : χ4 k b m (insert x A) + χ4 k b m (insert y B) - χ4 k b m (insert y A) -
      χ4 k b m (insert x B) =
      (χ4 k b m (insert y B) - χ4 k b m (insert x B)) +
        (χ4 k b m (insert x A) - χ4 k b m (insert y A)) := by
    abel
  rw [heq]
  exact hdiff

/-- "Conversely, every swap of overlap `r₀` arises in this way, since all placements may be used,
whether they are allowed or not.  Indeed, given `x`, `y`, `A` and `A'`, we arrange along this
sequence the vertices of `A' ∖ A`, then those of `A ∩ A'` or, if this set is empty, `b - 2k`
further vertices, and then the vertices of `A ∖ A'`."

Here `r₀ = max{0, 2k - b}` is the (truncated) difference `2 * k - b` of natural numbers. -/
lemma swap_mem_lattice [Fintype V] (hk : 2 ≤ k) (hkb : k + 2 ≤ b) (hV : b ≤ Fintype.card V)
    (r : Fin (k - 1) → Fin m) (q : Exchange.Quad V) (hq : q.IsValid k (2 * k - b)) :
    q.swap (χ4 k b m) ∈ (T4 k b).placementLattice (cl4 V k b m) := by
  obtain ⟨hab, hA, hB, haA, hbA, haB, hbB, hAB⟩ := hq
  show χ4 k b m (insert q.a q.A) + χ4 k b m (insert q.b q.B) - χ4 k b m (insert q.b q.A) -
    χ4 k b m (insert q.a q.B) ∈ _
  have hBA := card_sdiff_add_card_inter q.B q.A
  have hAB' := card_sdiff_add_card_inter q.A q.B
  rw [inter_comm] at hBA
  rcases Nat.lt_or_ge b (2 * k) with hlt | hge
  · -- `b < 2k`: the vertices of `A' ∖ A`, then those of `A ∩ A'`, then those of `A ∖ A'`
    obtain ⟨L', hnd, hlen, hmem, -, htake, hdrop, -⟩ :=
      exists_list_blocks (q.B \ q.A) (q.A ∩ q.B) (q.A \ q.B)
        (by
          rw [disjoint_left]
          intro v hv hv'
          exact (mem_sdiff.1 hv).2 (mem_inter.1 hv').1)
        (by
          rw [disjoint_left]
          intro v hv hv'
          exact (mem_sdiff.1 hv).2 (mem_sdiff.1 hv').1)
        (by
          rw [disjoint_left]
          intro v hv hv'
          exact (mem_sdiff.1 hv').2 (mem_inter.1 hv).2)
    refine swap_mem_of_list b hk hkb r hab L' hnd (by rw [hlen]; omega) ?_ ?_ ?_ ?_
    · intro h
      rcases (hmem _).1 h with h | h | h
      · exact haB (mem_sdiff.1 h).1
      · exact haA (mem_inter.1 h).1
      · exact haA (mem_sdiff.1 h).1
    · intro h
      rcases (hmem _).1 h with h | h | h
      · exact hbB (mem_sdiff.1 h).1
      · exact hbA (mem_inter.1 h).1
      · exact hbA (mem_sdiff.1 h).1
    · have h1 : k - 1 = (q.B \ q.A).card + (q.A ∩ q.B).card := by omega
      rw [h1, htake]
      ext v
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    · have h1 : b - 2 - (k - 1) = (q.B \ q.A).card := by omega
      rw [h1, hdrop]
      ext v
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
  · -- `b ≥ 2k`: the vertices of `A'`, then `b - 2k` further vertices, then those of `A`
    have hAB0 : q.A ∩ q.B = ∅ := card_eq_zero.1 (by rw [hAB]; omega)
    have hdisjBA : Disjoint q.B q.A := by
      rw [disjoint_iff_inter_eq_empty, inter_comm]
      exact hAB0
    have hScard : (q.A ∪ q.B ∪ {q.a, q.b}).card ≤ 2 * k := by
      calc (q.A ∪ q.B ∪ {q.a, q.b}).card ≤ (q.A ∪ q.B).card + ({q.a, q.b} : Finset V).card :=
            card_union_le _ _
        _ ≤ q.A.card + q.B.card + 2 :=
            Nat.add_le_add (card_union_le _ _) (card_insert_le _ _)
        _ = 2 * k := by omega
    obtain ⟨Extra, hEsub, hEcard⟩ := exists_subset_card_eq
      (s := (univ : Finset V) \ (q.A ∪ q.B ∪ {q.a, q.b})) (n := b - 2 * k) (by
        rw [card_sdiff_of_subset (subset_univ _), card_univ]
        omega)
    have hE : ∀ v ∈ Extra, v ∉ q.A ∧ v ∉ q.B ∧ v ≠ q.a ∧ v ≠ q.b := by
      intro v hv
      have h1 := (mem_sdiff.1 (hEsub hv)).2
      simp only [mem_union, mem_insert, mem_singleton, not_or] at h1
      exact ⟨h1.1.1, h1.1.2, h1.2.1, h1.2.2⟩
    obtain ⟨L', hnd, hlen, hmem, htake, -, -, hdrop⟩ :=
      exists_list_blocks q.B Extra q.A
        (by
          rw [disjoint_left]
          intro v hv hv'
          exact (hE v hv').2.1 hv)
        hdisjBA
        (by
          rw [disjoint_left]
          intro v hv hv'
          exact (hE v hv).1 hv')
    refine swap_mem_of_list b hk hkb r hab L' hnd (by rw [hlen]; omega) ?_ ?_ ?_ ?_
    · intro h
      rcases (hmem _).1 h with h | h | h
      · exact haB h
      · exact (hE _ h).2.2.1 rfl
      · exact haA h
    · intro h
      rcases (hmem _).1 h with h | h | h
      · exact hbB h
      · exact (hE _ h).2.2.2 rfl
      · exact hbA h
    · rw [← hB, htake]
    · have h1 : b - 2 - (k - 1) = q.B.card + Extra.card := by omega
      rw [h1, hdrop]

end Swap

/-! ## The integer span condition -/

/-- **The host satisfies the integer span condition.**

Let `I r` be a set of `u` vertices for every row `r`, where `b` divides `u`, and let `Hrem` be a
`k`-graph on `V` such that every vertex `v` lies in exactly `k` edges of `Hrem` for each row `r`
with `v ∈ I r`.  (In the proof of Lemma 3.1, `Hrem = (R ∩ H) ∪ L` is the set of the edges of `H`
outside the packings; see `Section4.lean`.)  Then the host whose edges of colour `X` are those on
the sets `{v} ∪ r` with `v ∈ I r` and whose edges of colour `P` are those on the members of
`Hrem` satisfies the integer span condition. -/
theorem integerSpan_host4 [Fintype V] (b : ℕ) [NeZero b] {u : ℕ} (hk : 2 ≤ k)
    (hkb : k + 2 ≤ b) (hV1 : 2 * k + 1 ≤ Fintype.card V) (hV2 : b ≤ Fintype.card V)
    (hm : 0 < m) (I : (Fin (k - 1) → Fin m) → Finset V) (hI : ∀ r, (I r).card = u)
    (hub : b ∣ u) (Hrem : Finset (Finset V)) (hHrem : IsKGraph k Hrem)
    (hdeg : ∀ v : V, degree Hrem {v} = k * (univ.filter fun r => v ∈ I r).card) :
    (T4 k b).IntegerSpan (cl4 V k b m) (host4 b I Hrem) := by
  classical
  have hb : 0 < b := by omega
  -- every swap of overlap `r₀` is congruent to `0`
  have hswap : ∀ q : Exchange.Quad V, q.IsValid k (2 * k - b) →
      q.swap (χ4 k b m) ∈ (T4 k b).placementLattice (cl4 V k b m) :=
    fun q hq => swap_mem_lattice b hk hkb hV2 (fun _ => ⟨0, hm⟩) q hq
  -- "we partition `I(r)` arbitrarily into sets of size `b`, and we place the template on each"
  obtain ⟨w, hw⟩ := hub
  have hσ : ∀ r, Nonempty (Fin w × ZMod b ≃ {v // v ∈ I r}) := fun r =>
    ⟨Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_coe, hI r, hw, mul_comm])⟩
  let σ : ∀ r, Fin w × ZMod b ≃ {v // v ∈ I r} := fun r => (hσ r).some
  let cc : (Fin (k - 1) → Fin m) → Fin w → ZMod b → V := fun r a z => (σ r (a, z)).1
  have hcc : ∀ r a, Function.Injective (cc r a) := by
    intro r a z z' h
    exact (Prod.mk.inj ((σ r).injective (Subtype.ext h))).2
  have hccI : ∀ r a z, cc r a z ∈ I r := fun r a z => (σ r (a, z)).2
  -- "The sum of the edge vectors of these placements is congruent to `0`"
  have hSum : ∑ r, ∑ a, (T4 k b).edgeVec
      ((T4 k b).pEdges (cl4 V k b m) (place b (cc r a) (hcc r a) r)) ∈
        (T4 k b).placementLattice (cl4 V k b m) :=
    AddSubgroup.sum_mem _ fun r _ => AddSubgroup.sum_mem _ fun a _ =>
      AddSubgroup.subset_closure ⟨(), place b (cc r a) (hcc r a) r, rfl⟩
  -- "and it agrees with the edge vector of the host in colour `X`"
  have hXpart : ∀ r, ∑ a, ∑ y, ξ4 b (cc r a y) r = ∑ v ∈ I r, ξ4 b v r := by
    intro r
    calc ∑ a, ∑ y, ξ4 b (cc r a y) r
        = ∑ p : Fin w × ZMod b, ξ4 b ((σ r p).1) r :=
          (Fintype.sum_prod_type' (fun a y => ξ4 b (cc r a y) r)).symm
      _ = ∑ x : {v // v ∈ I r}, ξ4 b x.1 r := Equiv.sum_comp (σ r) (fun x => ξ4 b x.1 r)
      _ = ∑ v ∈ I r, ξ4 b v r := Finset.sum_coe_sort (I r) (fun v => ξ4 b v r)
  -- the families `E₁` and `E₂`
  let E₁ : (Fin (k - 1) → Fin m) × Fin w × ZMod b → Finset V :=
    fun p => cycWindow k (cc p.1 p.2.1) p.2.2
  let E₂ : {e // e ∈ Hrem} → Finset V := fun e => e.1
  have hE₁card : ∀ p, (E₁ p).card = k := fun p => card_cycWindow (hcc _ _) (by omega) _
  have hE₂card : ∀ e, (E₂ e).card = k := fun e => hHrem e.1 e.2
  -- "Every vertex lies in equally many members of `E₁` and of `E₂`."
  have hdeg12 : ∀ v : V, (univ.filter fun p => v ∈ E₁ p).card =
      (univ.filter fun e => v ∈ E₂ e).card := by
    intro v
    have h2 : (univ.filter fun e : {e // e ∈ Hrem} => v ∈ E₂ e).card = degree Hrem {v} := by
      unfold degree
      rw [← card_image_of_injective _ Subtype.val_injective]
      congr 1
      ext e
      simp only [mem_image, mem_filter, mem_univ, true_and, singleton_subset_iff]
      constructor
      · rintro ⟨⟨e', he'⟩, hv, rfl⟩
        exact ⟨he', hv⟩
      · rintro ⟨he, hv⟩
        exact ⟨⟨e, he⟩, hv, rfl⟩
    have h1 : ∀ r, (univ.filter fun q : Fin w × ZMod b =>
        v ∈ cycWindow k (cc r q.1) q.2).card = if v ∈ I r then k else 0 := by
      intro r
      by_cases hv : v ∈ I r
      · rw [ite_eq_left hv]
        obtain ⟨⟨a₀, z₀⟩, hq₀⟩ : ∃ q₀, σ r q₀ = ⟨v, hv⟩ := (σ r).surjective _
        have hset : (univ.filter fun q : Fin w × ZMod b => v ∈ cycWindow k (cc r q.1) q.2) =
            (range k).image fun j : ℕ => (a₀, z₀ - (j : ZMod b)) := by
          ext ⟨a, z⟩
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_range, mem_cycWindow,
            Prod.mk.injEq]
          constructor
          · rintro ⟨j, hj, hjv⟩
            have h3 : σ r (a, z + (j : ZMod b)) = σ r (a₀, z₀) := by
              rw [hq₀]
              exact Subtype.ext hjv
            have h4 := (σ r).injective h3
            rw [Prod.mk.injEq] at h4
            refine ⟨j, hj, h4.1.symm, ?_⟩
            rw [← h4.2]
            ring
          · rintro ⟨j, hj, rfl, rfl⟩
            refine ⟨j, hj, ?_⟩
            show (σ r (a₀, z₀ - (j : ZMod b) + (j : ZMod b))).1 = v
            rw [sub_add_cancel, hq₀]
        rw [hset, card_image_of_injOn, card_range]
        intro j hj j' hj' hjj'
        rw [mem_coe, mem_range] at hj hj'
        simp only [Prod.mk.injEq, true_and] at hjj'
        exact natCast_inj_of_lt (by omega) (by omega) (sub_right_injective hjj')
      · rw [ite_eq_right hv]
        apply card_eq_zero.2
        apply filter_eq_empty_iff.2
        rintro ⟨a, z⟩ - hmem
        obtain ⟨j, -, hjv⟩ := mem_cycWindow.1 hmem
        exact hv (hjv ▸ hccI r a _)
    rw [h2, hdeg v, card_filter, Fintype.sum_prod_type]
    have h3 : ∀ r, (∑ q : Fin w × ZMod b, if v ∈ E₁ (r, q) then 1 else 0) =
        if v ∈ I r then k else 0 := by
      intro r
      rw [← card_filter]
      exact h1 r
    simp only [h3]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
  -- Lemma 2.3(iv)
  have h23 := Exchange.lemma_2_3_iv (V := V) (k := k) (r := 2 * k - b) hV1 (by omega)
    (χ4 k b m) ((T4 k b).placementLattice (cl4 V k b m)) hswap E₁ E₂ hE₁card hE₂card hdeg12
  -- the edge vector of the host
  have hA1 : ∑ r, ∑ a, ∑ z, χ4 k b m (cycWindow k (cc r a) z) = ∑ p, χ4 k b m (E₁ p) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro r _
    rw [Fintype.sum_prod_type]
  have hB2 : ∑ e, χ4 k b m (E₂ e) = ∑ e ∈ Hrem, χ4 k b m e :=
    Finset.sum_coe_sort Hrem (fun e => χ4 k b m e)
  have hsplit : ∑ r, ∑ a, (T4 k b).edgeVec
      ((T4 k b).pEdges (cl4 V k b m) (place b (cc r a) (hcc r a) r)) =
      ∑ r, ∑ a, ∑ z, χ4 k b m (cycWindow k (cc r a) z) + ∑ r, ∑ v ∈ I r, ξ4 b v r := by
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro r _
    rw [← hXpart r, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro a _
    exact edgeVec_place b hk (by omega) (hcc r a) r
  have heq : (T4 k b).edgeVec (host4 b I Hrem) =
      (∑ r, ∑ a, (T4 k b).edgeVec
        ((T4 k b).pEdges (cl4 V k b m) (place b (cc r a) (hcc r a) r))) -
      (∑ p, χ4 k b m (E₁ p) - ∑ e, χ4 k b m (E₂ e)) := by
    rw [edgeVec_host4, hsplit, hA1, hB2]
    abel
  unfold TemplateSystem.IntegerSpan
  rw [heq]
  exact AddSubgroup.sub_mem _ hSum h23

end TCF.Section4
