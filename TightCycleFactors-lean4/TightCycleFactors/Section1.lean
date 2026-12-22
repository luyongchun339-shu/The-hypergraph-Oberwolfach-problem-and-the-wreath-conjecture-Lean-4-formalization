/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section1.lean`: the facts of the Introduction that are stated with (short) proofs.

* The necessary condition for a decomposition: "every factor on `n` vertices has `n` edges,
  [so] such a decomposition consists of exactly `M₀` factors; in particular, such a
  decomposition exists only if `M₀` is an integer" (text around equation (1.1)).
* The example with `k = 3` showing that the assumption on the cycle lengths in Theorem 1.1
  cannot simply be dropped: the parity obstruction.  If one factor of a list contains a single
  cycle of length eight and all other cycles of all factors have length four, then `K_n^{(3)}`
  with `n` even has no decomposition into this list.  (In the paper, `n = 2^d` and the list is
  obtained from the decomposition of `K_n^{(3)}` into the factors `F_U` by replacing two cycles
  of length four in one factor by a single cycle of length eight; the factors `F_U` and the
  complete example are in `Section1Example.lean`.)
-/
module

public import TightCycleFactors.Statements
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.IntervalCases

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF

variable {V : Type*} [DecidableEq V]

/-! ## The necessary divisibility condition -/

/-- "Since every factor on `n` vertices has `n` edges, such a decomposition consists of exactly
`M₀ = \frac1n\binom nk` factors.  In particular, such a decomposition exists only if `M₀` is an
integer."  (Text around equation (1.1).) -/
theorem admissible_of_hasFactorDecomposition [Fintype V] {k : ℕ} (hk : 0 < k) {ι : Type*}
    [Fintype ι] (F : ι → TightCycleFactor k V)
    (h : HasFactorDecomposition (completeKGraph k V) F) :
    Fintype.card ι * Fintype.card V = (Fintype.card V).choose k ∧
      Admissible k (Fintype.card V) := by
  classical
  obtain ⟨P, ⟨hsub, hcopy, hdisj⟩, hcover⟩ := h
  have hK : completeKGraph k V = univ.biUnion P := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨fun he => hcover e he, fun ⟨i, hi⟩ => hsub i hi⟩
  have hcardP : ∀ i, (P i).card = Fintype.card V := by
    intro i
    obtain ⟨φ, hφ⟩ := (hcopy i).exists_map
    rw [hφ, TightCycleFactor.card_edges _ hk]
  have hcard : (Fintype.card V).choose k = Fintype.card ι * Fintype.card V := by
    have h1 : (completeKGraph k V).card = (Fintype.card V).choose k := by
      rw [completeKGraph, card_powersetCard, card_univ]
    rw [← h1, hK, card_biUnion (fun i _ j _ hij => hdisj i j hij),
      sum_congr rfl (fun i _ => hcardP i), sum_const, card_univ, smul_eq_mul]
  exact ⟨hcard.symm, ⟨Fintype.card ι, by rw [hcard, mul_comm]⟩⟩

/-! ## Degrees of pairs in tight cycles of a factor -/

namespace TightCycleFactor

variable {k : ℕ} (F : TightCycleFactor k V)

/-- Distinct cycles of a factor are edge-disjoint. -/
lemma disjoint_cycEdges (hk : 0 < k) {j j' : Fin F.numCycles} (hne : j ≠ j') :
    Disjoint (cycEdges k (F.cyc j)) (cycEdges k (F.cyc j')) := by
  rw [disjoint_left]
  intro e he he'
  obtain ⟨x, rfl⟩ := mem_cycEdges.1 he
  obtain ⟨x', hx'⟩ := mem_cycEdges.1 he'
  have h1 : F.cyc j x ∈ cycWindow k (F.cyc j') x' := by
    rw [hx']
    exact mem_cycWindow.2 ⟨0, hk, by simp⟩
  obtain ⟨t, -, ht⟩ := mem_cycWindow.1 h1
  exact hne (Sigma.mk.inj_iff.1 (F.cyc_inj ht)).1.symm

/-- The degree of a set in a factor is the sum of its degrees in the cycles of the factor. -/
lemma degree_edges_eq_sum (hk : 0 < k) (S : Finset V) :
    degree F.edges S = ∑ j, degree (cycEdges k (F.cyc j)) S :=
  degree_biUnion univ _ (fun _ _ _ _ hne => F.disjoint_cycEdges hk hne) S

end TightCycleFactor

section Cyclic

variable {t : ℕ}

/-- The degree of a set in a tight cycle: the number of windows that contain it. -/
lemma degree_cycEdges [NeZero t] {k : ℕ} {c : ZMod t → V} (hc : Function.Injective c)
    (hk0 : 0 < k) (hk : k < t) (S : Finset V) :
    degree (cycEdges k c) S = (univ.filter fun x : ZMod t => S ⊆ cycWindow k c x).card := by
  unfold degree
  rw [cycEdges_eq_image_univ, filter_image,
    card_image_of_injective _ (cycWindow_injective hc hk0 hk)]

/-- A set which contains a vertex outside a tight cycle lies in no edge of the cycle. -/
lemma degree_cycEdges_eq_zero [NeZero t] {k : ℕ} {c : ZMod t → V} {S : Finset V} {u : V}
    (hu : u ∈ S) (hrange : ∀ x, c x ≠ u) : degree (cycEdges k c) S = 0 := by
  unfold degree
  rw [card_eq_zero, filter_eq_empty_iff]
  intro e he hSe
  obtain ⟨x, rfl⟩ := mem_cycEdges.1 he
  obtain ⟨j, -, hj⟩ := mem_cycWindow.1 (hSe hu)
  exact hrange _ hj

lemma mem_cycWindow_three {c : ZMod t → V} (hc : Function.Injective c) (x y : ZMod t) :
    c y ∈ cycWindow 3 c x ↔ x = y ∨ x + 1 = y ∨ x + 2 = y := by
  rw [mem_cycWindow]
  constructor
  · rintro ⟨j, hj, hjy⟩
    have h := hc hjy
    interval_cases j
    · exact Or.inl (by simpa using h)
    · exact Or.inr (Or.inl (by simpa using h))
    · exact Or.inr (Or.inr (by simpa using h))
  · rintro (h | h | h)
    · exact ⟨0, by norm_num, by rw [← h]; simp⟩
    · exact ⟨1, by norm_num, by rw [← h]; simp⟩
    · exact ⟨2, by norm_num, by rw [← h]; simp⟩

/-- "All other cycles of the decomposition have length four and are therefore complete, so
each of them has either two edges containing `v₁` and `v₃` or none." -/
lemma even_degree_cycEdges_four (ht : t = 4) {c : ZMod t → V} (hc : Function.Injective c)
    {u v : V} (huv : u ≠ v) : Even (degree (cycEdges 3 c) {u, v}) := by
  subst ht
  by_cases hu : ∃ x, c x = u
  · by_cases hv : ∃ y, c y = v
    · obtain ⟨x₁, rfl⟩ := hu
      obtain ⟨x₂, rfl⟩ := hv
      have hx : x₁ ≠ x₂ := fun h => huv (by rw [h])
      have hcount : ∀ x₁ x₂ : ZMod 4, x₁ ≠ x₂ →
          (univ.filter fun x : ZMod 4 => (x = x₁ ∨ x + 1 = x₁ ∨ x + 2 = x₁) ∧
            (x = x₂ ∨ x + 1 = x₂ ∨ x + 2 = x₂)).card = 2 := by decide
      rw [degree_cycEdges hc (by norm_num) (by norm_num)]
      have hfil : (univ.filter fun x : ZMod 4 => ({c x₁, c x₂} : Finset V) ⊆ cycWindow 3 c x) =
          univ.filter fun x : ZMod 4 => (x = x₁ ∨ x + 1 = x₁ ∨ x + 2 = x₁) ∧
            (x = x₂ ∨ x + 1 = x₂ ∨ x + 2 = x₂) := by
        ext x
        simp only [mem_filter, mem_univ, true_and, insert_subset_iff, singleton_subset_iff,
          mem_cycWindow_three hc]
      rw [hfil, hcount x₁ x₂ hx]
      exact ⟨1, rfl⟩
    · rw [degree_cycEdges_eq_zero (u := v) (by simp) (fun x hx => hv ⟨x, hx⟩)]
      exact ⟨0, rfl⟩
  · rw [degree_cycEdges_eq_zero (u := u) (by simp) (fun x hx => hu ⟨x, hx⟩)]
    exact ⟨0, rfl⟩

/-- "Let `v₁, …, v₈` be the vertices of the cycle of length eight, in cyclic order.  The only
edge of this cycle containing both `v₁` and `v₃` is `{v₁, v₂, v₃}`." -/
lemma degree_cycEdges_eight (ht : t = 8) {c : ZMod t → V} (hc : Function.Injective c) :
    degree (cycEdges 3 c) {c 0, c 2} = 1 := by
  subst ht
  have hcount : (univ.filter fun x : ZMod 8 => (x = 0 ∨ x + 1 = 0 ∨ x + 2 = 0) ∧
      (x = 2 ∨ x + 1 = 2 ∨ x + 2 = 2)).card = 1 := by decide
  rw [degree_cycEdges hc (by norm_num) (by norm_num)]
  have hfil : (univ.filter fun x : ZMod 8 => ({c 0, c 2} : Finset V) ⊆ cycWindow 3 c x) =
      univ.filter fun x : ZMod 8 => (x = 0 ∨ x + 1 = 0 ∨ x + 2 = 0) ∧
        (x = 2 ∨ x + 1 = 2 ∨ x + 2 = 2) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, insert_subset_iff, singleton_subset_iff,
      mem_cycWindow_three hc]
  rw [hfil, hcount]

end Cyclic

/-! ## The example of Section 1 -/

/-- The parity argument of the example of Section 1, for a family of pairwise edge-disjoint
factors `F' i` on the vertex set of `K_n^{(3)}` which cover all triples. -/
theorem example_aux {V : Type*} [Fintype V] [DecidableEq V]
    (hn : Even (Fintype.card V)) {ι : Type*} [Fintype ι] (F' : ι → TightCycleFactor 3 V) (i₀ : ι)
    (j₀ : Fin (F' i₀).numCycles) (h8 : (F' i₀).len j₀ = 8)
    (h4 : ∀ j, j ≠ j₀ → (F' i₀).len j = 4) (h4' : ∀ i, i ≠ i₀ → (F' i).AllCyclesEq 4)
    (hdisj : ∀ i j, i ≠ j → Disjoint (F' i).edges (F' j).edges)
    (hcover : completeKGraph 3 V = univ.biUnion fun i => (F' i).edges) : False := by
  classical
  -- the cycle of length eight in the decomposition and its vertices `v₁`, `v₃`
  have hc : Function.Injective ((F' i₀).cyc j₀) := (F' i₀).cyc_injective j₀
  have h02 : (0 : ZMod ((F' i₀).len j₀)) ≠ 2 := by
    rw [h8]
    decide
  have hne : (F' i₀).cyc j₀ 0 ≠ (F' i₀).cyc j₀ 2 := fun h => h02 (hc h)
  -- the edges containing `v₁` and `v₃` are exactly the `n - 2` triples containing them
  have hK : degree (completeKGraph 3 V) {(F' i₀).cyc j₀ 0, (F' i₀).cyc j₀ 2} =
      Fintype.card V - 2 := by
    rw [degree_completeKGraph 3 _ (by rw [card_pair hne]; norm_num), card_pair hne,
      Nat.choose_one_right]
  have hsum : degree (completeKGraph 3 V) {(F' i₀).cyc j₀ 0, (F' i₀).cyc j₀ 2} =
      ∑ i, degree (F' i).edges {(F' i₀).cyc j₀ 0, (F' i₀).cyc j₀ 2} := by
    rw [hcover]
    exact degree_biUnion univ _ (fun i _ j _ hij => hdisj i j hij) _
  -- an odd number of edges of the decomposition contain both `v₁` and `v₃`
  have key : ((∑ i, degree (F' i).edges {(F' i₀).cyc j₀ 0, (F' i₀).cyc j₀ 2} : ℕ) : ZMod 2) =
      1 := by
    rw [Nat.cast_sum, Finset.sum_eq_single i₀]
    · rw [TightCycleFactor.degree_edges_eq_sum _ (by norm_num), Nat.cast_sum,
        Finset.sum_eq_single j₀]
      · rw [degree_cycEdges_eight h8 hc]
        simp
      · intro j _ hj
        exact ZMod.natCast_eq_zero_iff_even.2
          (even_degree_cycEdges_four (h4 j hj) ((F' i₀).cyc_injective j) hne)
      · intro h
        exact (h (mem_univ _)).elim
    · intro i _ hi
      rw [TightCycleFactor.degree_edges_eq_sum _ (by norm_num), Nat.cast_sum]
      apply Finset.sum_eq_zero
      intro j _
      exact ZMod.natCast_eq_zero_iff_even.2
        (even_degree_cycEdges_four (h4' i hi j) ((F' i).cyc_injective j) hne)
    · intro h
      exact (h (mem_univ _)).elim
  rw [← hsum, hK] at key
  -- but `n - 2` is even
  have heven : Even (Fintype.card V - 2) := by
    obtain ⟨m, hm⟩ := hn
    exact ⟨m - 1, by omega⟩
  rw [ZMod.natCast_eq_zero_iff_even.2 heven] at key
  exact zero_ne_one key

/-- **The example of Section 1** (parity obstruction).

Let `n` be even.  Let `F` be a list of factors on `n` vertices (for `k = 3`) such that one factor
`F i₀` contains a cycle of length eight and all other cycles of all the factors have length
four.  Then `K_n^{(3)}` has no decomposition into this list.

Proof, as in the paper: let `v₁, …, v₈` be the vertices of the cycle of length eight in this
decomposition, in cyclic order.  The only edge of this cycle containing both `v₁` and `v₃` is
`{v₁, v₂, v₃}`.  All other cycles of the decomposition have length four and are therefore
complete, so each of them has either two edges containing `v₁` and `v₃` or none.
Consequently, an odd number of edges of the decomposition contain both `v₁` and `v₃`.  This is
impossible, since these edges are exactly the `n - 2` triples containing `v₁` and `v₃`, and
`n - 2` is even. -/
theorem example_no_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    (hn : Even (Fintype.card V)) {ι : Type*} [Fintype ι] (F : ι → TightCycleFactor 3 V) (i₀ : ι)
    (j₀ : Fin (F i₀).numCycles) (h8 : (F i₀).len j₀ = 8)
    (h4 : ∀ j, j ≠ j₀ → (F i₀).len j = 4) (h4' : ∀ i, i ≠ i₀ → (F i).AllCyclesEq 4) :
    ¬ HasFactorDecomposition (completeKGraph 3 V) F := by
  classical
  rintro ⟨P, ⟨hsub, hcopy, hdisj⟩, hcover⟩
  have hex : ∀ i, ∃ φ : V ≃ V, P i = ((F i).map φ).edges := fun i => (hcopy i).exists_map
  choose φ hφ using hex
  refine example_aux hn (fun i => (F i).map (φ i)) i₀ j₀ h8 h4 h4' ?_ ?_
  · intro i j hij
    rw [← hφ i, ← hφ j]
    exact hdisj i j hij
  · ext e
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · intro he
      obtain ⟨i, hi⟩ := hcover e he
      exact ⟨i, by rw [← hφ i]; exact hi⟩
    · rintro ⟨i, hi⟩
      rw [← hφ i] at hi
      exact hsub i hi

/-- A variant of `example_no_decomposition` in which the cycle of length eight is not named. -/
theorem example_no_decomposition' {V : Type*} [Fintype V] [DecidableEq V]
    (hn : Even (Fintype.card V)) {ι : Type*} [Fintype ι] (F : ι → TightCycleFactor 3 V) (i₀ : ι)
    (h8 : ∃ j₀ : Fin (F i₀).numCycles, (F i₀).len j₀ = 8 ∧ ∀ j, j ≠ j₀ → (F i₀).len j = 4)
    (h4' : ∀ i, i ≠ i₀ → (F i).AllCyclesEq 4) :
    ¬ HasFactorDecomposition (completeKGraph 3 V) F := by
  obtain ⟨j₀, h8, h4⟩ := h8
  exact example_no_decomposition hn F i₀ j₀ h8 h4 h4'

end TCF
