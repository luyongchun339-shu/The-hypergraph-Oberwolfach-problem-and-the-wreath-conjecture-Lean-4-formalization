/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section8c.lean`: Section 8 of the paper, "Proof of Proposition 1.4" — the construction
of the factors (the second and third paragraphs of the proof, and the fourth one, which extends
the cycles to factors).

The file follows the proof of the paper step by step.

* `exists_cyclic_order`, `window_zero_eq`, `exists_two_outside`:
  the shape of the cycle `Q_{S,x}`: "in its cyclic order the vertices of `S ∪ {x}` are
  consecutive and `x` is neither the first nor the last of them … every other window of
  `Q_{S,x}` … has at least two vertices outside `e`."
* `exists_further_step`, `exists_further_sets`:
  the greedy choice of the further vertices, which gives property (8.1).
* `exists_cycles`: the cycles `Q_{S,x}` are pairwise edge-disjoint.
* `exists_good_partition`: "Among all partitions of `V'` into sets of size `t`, we take one
  which has as few parts as possible that contain a forbidden `k`-set.  We claim that no part
  contains a forbidden `k`-set."
* `exists_blocking_factors`: "We next extend the cycles to factors, one cycle at a time."
* `prop14Construction : Prop14Construction` and `proposition_1_4 : Proposition_1_4`.
-/
module

public import TightCycleFactors.Section8a
public import TightCycleFactors.Section1
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF

variable {V : Type*} [DecidableEq V]

/-! ## Factors all of whose cycles have the same length -/

/-- A factor all of whose cycles have the same length `t`, given by `m` cyclic orders
`c i : ZMod t → V` which together enumerate every vertex exactly once. -/
def TightCycleFactor.ofUniform {k t m : ℕ} (ht : k + 1 ≤ t) (c : Fin m → ZMod t → V)
    (hc : Function.Bijective fun p : Fin m × ZMod t => c p.1 p.2) : TightCycleFactor k V where
  numCycles := m
  len := fun _ => t
  le_len := fun _ => ht
  cyc := c
  bijective := hc.comp (Equiv.sigmaEquivProd (Fin m) (ZMod t)).bijective

lemma TightCycleFactor.ofUniform_edges {k t m : ℕ} (ht : k + 1 ≤ t) (c : Fin m → ZMod t → V)
    (hc : Function.Bijective fun p : Fin m × ZMod t => c p.1 p.2) :
    (TightCycleFactor.ofUniform ht c hc).edges = univ.biUnion fun i => cycEdges k (c i) := rfl

lemma TightCycleFactor.ofUniform_allCyclesEq {k t m : ℕ} (ht : k + 1 ≤ t)
    (c : Fin m → ZMod t → V)
    (hc : Function.Bijective fun p : Fin m × ZMod t => c p.1 p.2) :
    (TightCycleFactor.ofUniform ht c hc).AllCyclesEq t := fun _ => rfl

/-! ## The shape of the cycle `Q_{S,x}` -/

section Shape

variable {k t : ℕ} [NeZero t]

/-- A cyclic order of length `t` whose first `k` vertices are the vertices of a given `k`-set
`Y`, with a given vertex `x ∈ Y` in the second place, and whose other `t - k` vertices are the
vertices of a given set `F`.

In the paper, `Y = S ∪ {x}` and `F` is the set of the further vertices of `Q_{S,x}`:
"The cycle `Q_{S,x}` for the set `S ∪ {x}` has `t - k` further vertices, which lie outside
`e`, and in its cyclic order the vertices of `S ∪ {x}` are consecutive and `x` is neither the
first nor the last of them." -/
lemma exists_cyclic_order (hk : 2 ≤ k) (hkt : k ≤ t) (Y F : Finset V) (x : V)
    (hY : Y.card = k) (hx : x ∈ Y) (hF : F.card = t - k) (hdisj : Disjoint Y F) :
    ∃ c : ZMod t → V, Function.Injective c ∧ (∀ j : ℕ, j < k → c (j : ZMod t) ∈ Y) ∧
      (∀ v ∈ Y, ∃ j : ℕ, j < k ∧ c (j : ZMod t) = v) ∧ c ((1 : ℕ) : ZMod t) = x ∧
      (∀ p : ℕ, k ≤ p → p < t → c (p : ZMod t) ∈ F) := by
  classical
  let g₁ : {v // v ∈ Y} ≃ Fin k := Y.equivFinOfCardEq hY
  let e₁ : Fin k ≃ {v // v ∈ Y} := (Equiv.swap (⟨1, by omega⟩ : Fin k) (g₁ ⟨x, hx⟩)).trans g₁.symm
  let g₂ : {v // v ∈ F} ≃ Fin (t - k) := F.equivFinOfCardEq hF
  have he₁ : e₁ ⟨1, by omega⟩ = ⟨x, hx⟩ := by
    simp only [e₁, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.symm_apply_apply]
  let c : ZMod t → V := fun y =>
    if h : y.val < k then (e₁ ⟨y.val, h⟩ : V)
    else (g₂.symm ⟨y.val - k, by have := ZMod.val_lt y; omega⟩ : V)
  have hc_lt : ∀ j : ℕ, ∀ h : j < k, c (j : ZMod t) = (e₁ ⟨j, h⟩ : V) := by
    intro j h
    have hv : ((j : ℕ) : ZMod t).val = j := ZMod.val_natCast_of_lt (by omega)
    simp only [c, hv, h, ↓reduceDIte]
  have hc_ge : ∀ (p : ℕ) (hp : k ≤ p) (h : p < t),
      c (p : ZMod t) = (g₂.symm ⟨p - k, by omega⟩ : V) := by
    intro p hp h
    have hv : ((p : ℕ) : ZMod t).val = p := ZMod.val_natCast_of_lt h
    have hnot : ¬ p < k := by omega
    simp only [c, hv, hnot, ↓reduceDIte]
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
  · intro y y' h
    apply ZMod.val_injective t
    by_cases h1 : y.val < k <;> by_cases h2 : y'.val < k
    · simp only [c, h1, h2, ↓reduceDIte] at h
      have h3 := e₁.injective (Subtype.ext h)
      exact congrArg Fin.val h3
    · simp only [c, h1, h2, ↓reduceDIte] at h
      exfalso
      have ha : (e₁ ⟨y.val, h1⟩ : V) ∈ Y := (e₁ ⟨y.val, h1⟩).2
      have hb : (g₂.symm ⟨y'.val - k, by have := ZMod.val_lt y'; omega⟩ : V) ∈ F :=
        (g₂.symm ⟨y'.val - k, by have := ZMod.val_lt y'; omega⟩).2
      rw [h] at ha
      exact (disjoint_left.1 hdisj) ha hb
    · simp only [c, h1, h2, ↓reduceDIte] at h
      exfalso
      have ha : (e₁ ⟨y'.val, h2⟩ : V) ∈ Y := (e₁ ⟨y'.val, h2⟩).2
      have hb : (g₂.symm ⟨y.val - k, by have := ZMod.val_lt y; omega⟩ : V) ∈ F :=
        (g₂.symm ⟨y.val - k, by have := ZMod.val_lt y; omega⟩).2
      rw [← h] at ha
      exact (disjoint_left.1 hdisj) ha hb
    · simp only [c, h1, h2, ↓reduceDIte] at h
      have h3 := g₂.symm.injective (Subtype.ext h)
      have h4 := congrArg Fin.val h3
      simp only at h4
      omega
  · intro j hj
    rw [hc_lt j hj]
    exact (e₁ ⟨j, hj⟩).2
  · intro v hv
    refine ⟨(e₁.symm ⟨v, hv⟩).val, (e₁.symm ⟨v, hv⟩).2, ?_⟩
    rw [hc_lt _ (e₁.symm ⟨v, hv⟩).2]
    simp
  · rw [hc_lt 1 (by omega), he₁]
  · intro p hp hpt
    rw [hc_ge p hp hpt]
    exact (g₂.symm ⟨p - k, by omega⟩).2

/-- The first window of the cyclic order of `exists_cyclic_order` is the set `Y`. -/
lemma window_zero_eq {c : ZMod t → V} {Y : Finset V}
    (h1 : ∀ j : ℕ, j < k → c (j : ZMod t) ∈ Y)
    (h2 : ∀ v ∈ Y, ∃ j : ℕ, j < k ∧ c (j : ZMod t) = v) :
    cycWindow k c 0 = Y := by
  ext v
  rw [mem_cycWindow]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [zero_add]
    exact h1 j hj
  · intro hv
    obtain ⟨j, hj, rfl⟩ := h2 v hv
    exact ⟨j, hj, by rw [zero_add]⟩

/-- Every vertex of the cyclic order of `exists_cyclic_order` lies in `Y` or in `F`. -/
lemma cyclic_order_mem {c : ZMod t → V} {Y F : Finset V}
    (h1 : ∀ j : ℕ, j < k → c (j : ZMod t) ∈ Y)
    (h4 : ∀ p : ℕ, k ≤ p → p < t → c (p : ZMod t) ∈ F) (y : ZMod t) : c y ∈ Y ∪ F := by
  rw [← ZMod.natCast_zmod_val y, mem_union]
  rcases Nat.lt_or_ge y.val k with h | h
  · exact Or.inl (h1 _ h)
  · exact Or.inr (h4 _ h (ZMod.val_lt y))

/-- "Since `t ≥ 2k`, the set `S ∪ {x}` is the only window of `Q_{S,x}` which contains both the
first and the last of these `k` vertices.  Every other window of `Q_{S,x}` therefore contains
`x` and one of the further vertices, or two of the further vertices, so it has at least two
vertices outside `e`."

Here `x` is the second vertex of the cyclic order and `F` is the set of the further vertices;
the two vertices which are found lie in `{x} ∪ F`. -/
lemma exists_two_outside (hk : 3 ≤ k) (hkt : 2 * k ≤ t) {c : ZMod t → V} {F : Finset V} {x : V}
    (hc : Function.Injective c) (h3 : c ((1 : ℕ) : ZMod t) = x)
    (h4 : ∀ p : ℕ, k ≤ p → p < t → c (p : ZMod t) ∈ F) {y : ZMod t} (hy : y ≠ 0) :
    ∃ u w, u ≠ w ∧ u ∈ cycWindow k c y ∧ w ∈ cycWindow k c y ∧
      u ∈ insert x F ∧ w ∈ insert x F := by
  have hs0 : y.val ≠ 0 := fun h => hy ((ZMod.val_eq_zero y).1 h)
  have hst : y.val < t := ZMod.val_lt y
  obtain ⟨s, hs⟩ : ∃ s, s = y.val := ⟨_, rfl⟩
  have hys : y = (s : ZMod t) := by rw [hs, ZMod.natCast_zmod_val]
  rw [← hs] at hs0 hst
  -- the vertex at offset `j` of the window
  have hmem : ∀ j : ℕ, j < k → c (((s + j : ℕ)) : ZMod t) ∈ cycWindow k c y := by
    intro j hj
    rw [mem_cycWindow]
    exact ⟨j, hj, by rw [hys]; push_cast; rfl⟩
  have hne : ∀ a b : ℕ, a < t → b < t → a ≠ b → c (a : ZMod t) ≠ c (b : ZMod t) :=
    fun a b ha hb hab h => hab (natCast_inj_of_lt ha hb (hc h))
  rcases Nat.lt_or_ge s 2 with h1 | h2
  · -- `s = 1`: the window contains `x` and the first further vertex
    have hs1 : s = 1 := by omega
    refine ⟨c ((s + 0 : ℕ) : ZMod t), c ((s + (k - 1) : ℕ) : ZMod t), ?_, hmem 0 (by omega),
      hmem (k - 1) (by omega), ?_, ?_⟩
    · exact hne _ _ (by omega) (by omega) (by omega)
    · rw [hs1, mem_insert]
      exact Or.inl h3
    · rw [mem_insert]
      exact Or.inr (h4 _ (by omega) (by omega))
  · rcases Nat.lt_or_ge (t - k) s with h3' | h3'
    · rcases Nat.lt_or_ge s (t - 1) with h5 | h5
      · -- `t - k < s ≤ t - 2`: the first two vertices of the window are further vertices
        refine ⟨c ((s + 0 : ℕ) : ZMod t), c ((s + 1 : ℕ) : ZMod t), ?_, hmem 0 (by omega),
          hmem 1 (by omega), ?_, ?_⟩
        · exact hne _ _ (by omega) (by omega) (by omega)
        · rw [mem_insert]
          exact Or.inr (h4 _ (by omega) (by omega))
        · rw [mem_insert]
          exact Or.inr (h4 _ (by omega) (by omega))
      · -- `s = t - 1`: the window contains the last further vertex and `x`
        have hst1 : s = t - 1 := by omega
        have hx2 : c ((s + 2 : ℕ) : ZMod t) = x := by
          have : ((s + 2 : ℕ) : ZMod t) = ((1 : ℕ) : ZMod t) := by
            have h6 : s + 2 = t + 1 := by omega
            rw [h6]
            push_cast
            rw [ZMod.natCast_self, zero_add]
          rw [this, h3]
        refine ⟨c ((s + 0 : ℕ) : ZMod t), c ((s + 2 : ℕ) : ZMod t), ?_, hmem 0 (by omega),
          hmem 2 (by omega), ?_, ?_⟩
        · have h7 : ((s + 2 : ℕ) : ZMod t) = ((1 : ℕ) : ZMod t) := by
            have h6 : s + 2 = t + 1 := by omega
            rw [h6]
            push_cast
            rw [ZMod.natCast_self, zero_add]
          rw [h7]
          exact hne _ _ (by omega) (by omega) (by omega)
        · rw [mem_insert]
          exact Or.inr (h4 _ (by omega) (by omega))
        · rw [hx2, mem_insert]
          exact Or.inl rfl
    · -- `2 ≤ s ≤ t - k`: the last two vertices of the window are further vertices
      refine ⟨c ((s + (k - 2) : ℕ) : ZMod t), c ((s + (k - 1) : ℕ) : ZMod t), ?_,
        hmem (k - 2) (by omega), hmem (k - 1) (by omega), ?_, ?_⟩
      · exact hne _ _ (by omega) (by omega) (by omega)
      · rw [mem_insert]
        exact Or.inr (h4 _ (by omega) (by omega))
      · rw [mem_insert]
        exact Or.inr (h4 _ (by omega) (by omega))

end Shape

/-! ## The greedy choice of the further vertices: property (8.1) -/

section Greedy

variable [Fintype V] {ι : Type*} [DecidableEq ι]

/-- The choice of one cycle `Q_{S,x}`, one further vertex at a time.

Here `I` is the set of the cycles constructed before, `F i` is the set of the further vertices
of the cycle `i ∈ I`, so that `{x i} ∪ F i` is the set of the vertices of this cycle outside
`e`, and `x₀` is the vertex `x` of the new cycle.  The set `F'` consists of the further vertices
of the new cycle which have been chosen so far.

"We never choose a vertex which is already a further vertex of `D` cycles.  This rule excludes
at most half of the `n - k` vertices outside `e` … When we choose a further vertex of
`Q_{S,x}`, we also exclude `x`, the further vertices of `Q_{S,x}` chosen before, and all
vertices which lie together with one of these in a cycle constructed before.  These are at
most `(t-k)(1+t(D+k-1))` vertices, which is less than `(n-k)/2` when `q` is large.  Hence, a
choice is always possible". -/
lemma exists_further_step {k t D : ℕ} (hk : 2 ≤ k) (hkt : k < t) (e : Finset V)
    (he : e.card = k) (x : ι → V) (I : Finset ι) (F : ι → Finset V) (x₀ : V)
    (hD : D = 2 * (k - 1) * (t - k))
    (hI : I.card ≤ (k - 1) * (Fintype.card V - k))
    (hfib : ∀ w, (I.filter fun i => x i = w).card ≤ k - 1)
    (hN1 : 2 * ((t - k) * (1 + t * (D + k - 1))) < Fintype.card V - k)
    (hFcard : ∀ i ∈ I, (F i).card = t - k)
    (hload : ∀ v, (I.filter fun i => v ∈ F i).card ≤ D) :
    ∀ j ≤ t - k, ∃ F' : Finset V, F'.card = j ∧ Disjoint F' e ∧ x₀ ∉ F' ∧
      (∀ v ∈ F', (I.filter fun i => v ∈ F i).card < D) ∧
      (∀ i ∈ I, ((insert (x i) (F i)) ∩ (insert x₀ F')).card ≤ 1) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨∅, card_empty, disjoint_empty_left _, notMem_empty _,
      fun v hv => absurd hv (notMem_empty v), ?_⟩
    intro i _
    calc ((insert (x i) (F i)) ∩ (insert x₀ ∅)).card
        ≤ (insert x₀ (∅ : Finset V)).card := card_le_card inter_subset_right
      _ ≤ 1 := by simp
  | succ j ih =>
    intro hj
    obtain ⟨F', hcard, hdisj, hx₀, hlt, hint⟩ := ih (by omega)
    -- the excluded vertices
    set E2 : Finset V := univ.filter fun v => D ≤ (I.filter fun i => v ∈ F i).card with hE2
    set It : Finset ι :=
      I.filter fun i => ¬ Disjoint (insert (x i) (F i)) (insert x₀ F') with hIt
    set E3 : Finset V := insert x₀ F' ∪ It.biUnion fun i => insert (x i) (F i) with hE3
    -- the vertices which are further vertices of `D` cycles: at most half of the `n - k`
    have hsum : ∑ v : V, (I.filter fun i => v ∈ F i).card = ∑ i ∈ I, (F i).card := by
      have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V))
        (t := I) (r := fun v i => v ∈ F i)
      simp only [bipartiteAbove, bipartiteBelow] at h
      rw [h]
      apply sum_congr rfl
      intro i _
      congr 1
      ext v
      simp
    have hE2a : E2.card * D ≤ I.card * (t - k) := by
      calc E2.card * D = ∑ _v ∈ E2, D := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ E2, (I.filter fun i => v ∈ F i).card :=
            sum_le_sum (fun v hv => (mem_filter.1 hv).2)
        _ ≤ ∑ v : V, (I.filter fun i => v ∈ F i).card :=
            sum_le_sum_of_subset (subset_univ _)
        _ = ∑ i ∈ I, (F i).card := hsum
        _ = ∑ _i ∈ I, (t - k) := sum_congr rfl hFcard
        _ = I.card * (t - k) := by rw [sum_const, smul_eq_mul]
    have hE2b : 2 * E2.card ≤ Fintype.card V - k := by
      have h1 : E2.card * D ≤ (k - 1) * (Fintype.card V - k) * (t - k) :=
        hE2a.trans (Nat.mul_le_mul_right _ hI)
      rw [hD] at h1
      have h2 : (2 * E2.card) * ((k - 1) * (t - k)) ≤
          (Fintype.card V - k) * ((k - 1) * (t - k)) := by
        calc (2 * E2.card) * ((k - 1) * (t - k)) = E2.card * (2 * (k - 1) * (t - k)) := by ring
          _ ≤ (k - 1) * (Fintype.card V - k) * (t - k) := h1
          _ = (Fintype.card V - k) * ((k - 1) * (t - k)) := by ring
      exact Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos (by omega) (by omega))
    -- the vertices which lie together with `x₀` or a chosen vertex in an earlier cycle
    have hO : ∀ i ∈ I, (insert (x i) (F i)).card ≤ t := by
      intro i hi
      calc (insert (x i) (F i)).card ≤ (F i).card + 1 := card_insert_le _ _
        _ = t - k + 1 := by rw [hFcard i hi]
        _ ≤ t := by omega
    have hIt1 : ∀ w, (I.filter fun i => w ∈ insert (x i) (F i)).card ≤ D + k - 1 := by
      intro w
      calc (I.filter fun i => w ∈ insert (x i) (F i)).card
          ≤ ((I.filter fun i => x i = w) ∪ (I.filter fun i => w ∈ F i)).card := by
            apply card_le_card
            intro i hi
            rw [mem_filter, mem_insert] at hi
            rw [mem_union, mem_filter, mem_filter]
            rcases hi.2 with h | h
            · exact Or.inl ⟨hi.1, h.symm⟩
            · exact Or.inr ⟨hi.1, h⟩
        _ ≤ (I.filter fun i => x i = w).card + (I.filter fun i => w ∈ F i).card :=
            card_union_le _ _
        _ ≤ (k - 1) + D := Nat.add_le_add (hfib w) (hload w)
        _ = D + k - 1 := by omega
    have hIt2 : It.card ≤ (j + 1) * (D + k - 1) := by
      calc It.card
          ≤ ((insert x₀ F').biUnion fun w => I.filter fun i => w ∈ insert (x i) (F i)).card := by
            apply card_le_card
            intro i hi
            rw [hIt, mem_filter, not_disjoint_iff] at hi
            obtain ⟨hiI, w, hw1, hw2⟩ := hi
            rw [mem_biUnion]
            exact ⟨w, hw2, mem_filter.2 ⟨hiI, hw1⟩⟩
        _ ≤ ∑ w ∈ insert x₀ F', (I.filter fun i => w ∈ insert (x i) (F i)).card :=
            card_biUnion_le
        _ ≤ ∑ _w ∈ insert x₀ F', (D + k - 1) := sum_le_sum (fun w _ => hIt1 w)
        _ = (insert x₀ F').card * (D + k - 1) := by rw [sum_const, smul_eq_mul]
        _ = (j + 1) * (D + k - 1) := by rw [card_insert_of_notMem hx₀, hcard]
    have hE3a : E3.card ≤ (t - k) * (1 + t * (D + k - 1)) := by
      calc E3.card
          ≤ (insert x₀ F').card + (It.biUnion fun i => insert (x i) (F i)).card :=
            card_union_le _ _
        _ ≤ (j + 1) + ∑ i ∈ It, (insert (x i) (F i)).card := by
            rw [card_insert_of_notMem hx₀, hcard]
            exact Nat.add_le_add_left card_biUnion_le _
        _ ≤ (j + 1) + ∑ _i ∈ It, t :=
            Nat.add_le_add_left (sum_le_sum fun i hi => hO i (mem_filter.1 hi).1) _
        _ = (j + 1) + It.card * t := by rw [sum_const, smul_eq_mul]
        _ ≤ (j + 1) + ((j + 1) * (D + k - 1)) * t :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hIt2) _
        _ = (j + 1) * (1 + t * (D + k - 1)) := by ring
        _ ≤ (t - k) * (1 + t * (D + k - 1)) := Nat.mul_le_mul_right _ hj
    -- a vertex which is not excluded
    have hbad : (e ∪ E2 ∪ E3).card < (univ : Finset V).card := by
      have hkV : k ≤ Fintype.card V := by rw [← he]; exact card_le_univ e
      rw [card_univ]
      calc (e ∪ E2 ∪ E3).card ≤ (e ∪ E2).card + E3.card := card_union_le _ _
        _ ≤ e.card + E2.card + E3.card := Nat.add_le_add_right (card_union_le _ _) _
        _ < Fintype.card V := by rw [he]; omega
    obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_card_lt_card hbad
    have hve : v ∉ e := fun h => hv (mem_union_left _ (mem_union_left _ h))
    have hvE2 : v ∉ E2 := fun h => hv (mem_union_left _ (mem_union_right _ h))
    have hvE3 : v ∉ E3 := fun h => hv (mem_union_right _ h)
    have hvI : v ∉ insert x₀ F' := fun h => hvE3 (mem_union_left _ h)
    rw [mem_insert, not_or] at hvI
    have hvload : (I.filter fun i => v ∈ F i).card < D := by
      by_contra hcon
      exact hvE2 (mem_filter.2 ⟨mem_univ _, by omega⟩)
    refine ⟨insert v F', ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hvI.2, hcard]
    · rw [disjoint_insert_left]
      exact ⟨hve, hdisj⟩
    · rw [mem_insert, not_or]
      exact ⟨fun h => hvI.1 h.symm, hx₀⟩
    · intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact hvload
      · exact hlt w hw
    · intro i hi
      by_cases hd : Disjoint (insert (x i) (F i)) (insert x₀ F')
      · -- the new cycle met the cycle `i` in no vertex outside `e` so far
        calc ((insert (x i) (F i)) ∩ (insert x₀ (insert v F'))).card
            ≤ ({v} : Finset V).card := by
              apply card_le_card
              intro w hw
              rw [mem_inter] at hw
              rw [mem_singleton]
              by_contra hne
              have hw2 : w ∈ insert x₀ F' := by
                rcases mem_insert.1 hw.2 with h | h
                · exact mem_insert.2 (Or.inl h)
                · rcases mem_insert.1 h with h | h
                  · exact absurd h hne
                  · exact mem_insert.2 (Or.inr h)
              exact (disjoint_left.1 hd) hw.1 hw2
          _ = 1 := card_singleton v
      · -- the vertex `v` does not lie in the cycle `i`
        have hvO : v ∉ insert (x i) (F i) := by
          intro h
          exact hvE3 (mem_union_right _ (mem_biUnion.2 ⟨i, mem_filter.2 ⟨hi, hd⟩, h⟩))
        calc ((insert (x i) (F i)) ∩ (insert x₀ (insert v F'))).card
            ≤ ((insert (x i) (F i)) ∩ (insert x₀ F')).card := by
              apply card_le_card
              intro w hw
              rw [mem_inter] at hw ⊢
              refine ⟨hw.1, ?_⟩
              rcases mem_insert.1 hw.2 with h | h
              · exact mem_insert.2 (Or.inl h)
              · rcases mem_insert.1 h with h | h
                · exact absurd (h ▸ hw.1) hvO
                · exact mem_insert.2 (Or.inr h)
          _ ≤ 1 := hint i hi

/-- The greedy construction of the cycles: the sets `F i` of the further vertices of the
cycles `Q_{S,x}`, constructed one cycle at a time.  The third property is (8.1):
"no two vertices outside `e` lie together in two of the cycles", since `{x i} ∪ F i` is the
set of the vertices of the cycle `i` outside `e`. -/
lemma exists_further_sets [Fintype ι] {k t D : ℕ} (hk : 2 ≤ k) (hkt : k < t) (e : Finset V)
    (he : e.card = k) (x : ι → V)
    (hD : D = 2 * (k - 1) * (t - k))
    (hι : Fintype.card ι ≤ (k - 1) * (Fintype.card V - k))
    (hfib : ∀ w, (univ.filter fun i => x i = w).card ≤ k - 1)
    (hN1 : 2 * ((t - k) * (1 + t * (D + k - 1))) < Fintype.card V - k) :
    ∀ I : Finset ι, ∃ F : ι → Finset V,
      (∀ i ∈ I, Disjoint (F i) e ∧ x i ∉ F i ∧ (F i).card = t - k) ∧
      (∀ v, (I.filter fun i => v ∈ F i).card ≤ D) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        ((insert (x i) (F i)) ∩ (insert (x j) (F j))).card ≤ 1) := by
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
  | insert i₀ I hi₀ ih =>
    obtain ⟨F, hF1, hF2, hF3⟩ := ih
    have hIcard : I.card ≤ (k - 1) * (Fintype.card V - k) := (card_le_univ I).trans hι
    have hfibI : ∀ w, (I.filter fun i => x i = w).card ≤ k - 1 := fun w =>
      (card_le_card (filter_subset_filter _ (subset_univ I))).trans (hfib w)
    obtain ⟨F₀, hcard, hdisj, hx₀, hlt, hint⟩ :=
      exists_further_step hk hkt e he x I F (x i₀) hD hIcard hfibI hN1
        (fun i hi => (hF1 i hi).2.2) hF2 (t - k) le_rfl
    have hupd : ∀ i ∈ I, Function.update F i₀ F₀ i = F i := fun i hi =>
      Function.update_of_ne (ne_of_mem_of_not_mem hi hi₀) _ _
    refine ⟨Function.update F i₀ F₀, ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.1 hi with hi' | hi'
      · rw [hi', Function.update_self]
        exact ⟨hdisj, hx₀, hcard⟩
      · rw [hupd i hi']
        exact hF1 i hi'
    · intro v
      have hcongr : (I.filter fun i => v ∈ Function.update F i₀ F₀ i) =
          I.filter fun i => v ∈ F i :=
        filter_congr (fun i hi => by rw [hupd i hi])
      rw [filter_insert, hcongr]
      split_ifs with h
      · rw [Function.update_self] at h
        have := hlt v h
        calc (insert i₀ (I.filter fun i => v ∈ F i)).card
            ≤ (I.filter fun i => v ∈ F i).card + 1 := card_insert_le _ _
          _ ≤ D := by omega
      · exact hF2 v
    · intro i hi j hj hij
      rcases mem_insert.1 hi with hi' | hi'
      · rcases mem_insert.1 hj with hj' | hj'
        · exact absurd (hi'.trans hj'.symm) hij
        · rw [hi', Function.update_self, hupd j hj', inter_comm]
          exact hint j hj'
      · rcases mem_insert.1 hj with hj' | hj'
        · rw [hj', Function.update_self, hupd i hi']
          exact hint i hi'
        · rw [hupd i hi', hupd j hj']
          exact hF3 i hi' j hj' hij

/-- **The cycles `Q_{S,x}`.**  For every index `i`, with its chosen set `S i ⊆ e` and its
vertex `x i ∉ e`, there is a cyclic order `c i` of `t` distinct vertices whose first window is
`S i ∪ {x i}`, such that the tight cycles with these cyclic orders are pairwise edge-disjoint
and `e` is not an edge of any of them.

"Then the cycles are pairwise edge-disjoint.  Indeed, the windows `S ∪ {x}` of distinct cycles
are distinct, each of them has only one vertex outside `e`, and no two cycles have a common
window with two vertices outside `e`." -/
lemma exists_cycles [Fintype ι] {k t D : ℕ} [NeZero t] (hk : 3 ≤ k) (hkt : 2 * k ≤ t)
    (e : Finset V) (he : e.card = k) (S : ι → Finset V) (x : ι → V)
    (hS : ∀ i, S i ⊆ e) (hScard : ∀ i, (S i).card = k - 1) (hx : ∀ i, x i ∉ e)
    (hinj : ∀ i j, S i = S j → x i = x j → i = j)
    (hD : D = 2 * (k - 1) * (t - k))
    (hι : Fintype.card ι ≤ (k - 1) * (Fintype.card V - k))
    (hfib : ∀ w, (univ.filter fun i => x i = w).card ≤ k - 1)
    (hN1 : 2 * ((t - k) * (1 + t * (D + k - 1))) < Fintype.card V - k) :
    ∃ c : ι → ZMod t → V, (∀ i, Function.Injective (c i)) ∧
      (∀ i, cycWindow k (c i) 0 = insert (x i) (S i)) ∧
      (∀ i j, i ≠ j → Disjoint (cycEdges k (c i)) (cycEdges k (c j))) ∧
      (∀ i, e ∉ cycEdges k (c i)) ∧
      (∀ i, ∀ v ∈ S i, ∃ y, c i y = v) := by
  obtain ⟨F, hF1, -, hF3⟩ :=
    exists_further_sets (by omega) (by omega) e he x hD hι hfib hN1 univ
  have hY : ∀ i, (insert (x i) (S i)).card = k := fun i => by
    rw [card_insert_of_notMem (fun h => hx i (hS i h)), hScard]
    omega
  have hYF : ∀ i, Disjoint (insert (x i) (S i)) (F i) := by
    intro i
    rw [disjoint_insert_left]
    exact ⟨(hF1 i (mem_univ _)).2.1,
      disjoint_of_subset_left (hS i) (hF1 i (mem_univ _)).1.symm⟩
  choose c hc1 hc2 hc3 hc4 hc5 using fun i =>
    exists_cyclic_order (t := t) (by omega : 2 ≤ k) (by omega : k ≤ t) (insert (x i) (S i))
      (F i) (x i) (hY i) (mem_insert_self _ _) (hF1 i (mem_univ _)).2.2 (hYF i)
  have hw0 : ∀ i, cycWindow k (c i) 0 = insert (x i) (S i) :=
    fun i => window_zero_eq (hc2 i) (hc3 i)
  -- the vertices of the cycle `i` outside `e` lie in `{x i} ∪ F i`
  have hout : ∀ i y, c i y ∉ e → c i y ∈ insert (x i) (F i) := by
    intro i y hy
    have h := cyclic_order_mem (hc2 i) (hc5 i) y
    rw [mem_union, mem_insert] at h
    rw [mem_insert]
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact absurd (hS i h) hy
    · exact Or.inr h
  have hOe : ∀ i, ∀ v ∈ insert (x i) (F i), v ∉ e := by
    intro i v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact hx i
    · exact fun h => (disjoint_left.1 (hF1 i (mem_univ _)).1) hv h
  -- a window other than the first one has two vertices outside `e`
  have htwo : ∀ i (y : ZMod t), y ≠ 0 → ∃ u w, u ≠ w ∧ u ∈ cycWindow k (c i) y ∧
      w ∈ cycWindow k (c i) y ∧ u ∈ insert (x i) (F i) ∧ w ∈ insert (x i) (F i) :=
    fun i y hy => exists_two_outside hk hkt (hc1 i) (hc4 i) (hc5 i) hy
  -- the first window has only one vertex outside `e`
  have hone : ∀ i, ∀ u ∈ insert (x i) (S i), ∀ w ∈ insert (x i) (S i),
      u ∉ e → w ∉ e → u = w := by
    intro i u hu w hw hue hwe
    rcases mem_insert.1 hu with rfl | hu
    · rcases mem_insert.1 hw with rfl | hw
      · rfl
      · exact absurd (hS i hw) hwe
    · exact absurd (hS i hu) hue
  refine ⟨c, hc1, hw0, ?_, ?_, ?_⟩
  · -- the cycles are pairwise edge-disjoint
    intro i j hij
    rw [disjoint_left]
    intro g hgi hgj
    obtain ⟨y, rfl⟩ := mem_cycEdges.1 hgi
    obtain ⟨y', hy'⟩ := mem_cycEdges.1 hgj
    by_cases hy0 : y = 0
    · subst hy0
      by_cases hy0' : y' = 0
      · -- "the windows `S ∪ {x}` of distinct cycles are distinct"
        subst hy0'
        rw [hw0 i, hw0 j] at hy'
        have hxx : x i = x j := by
          have h1 : x i ∈ insert (x j) (S j) := by rw [hy']; exact mem_insert_self _ _
          rcases mem_insert.1 h1 with h | h
          · exact h
          · exact absurd (hS j h) (hx i)
        have hSS : S i = S j := by
          ext v
          constructor
          · intro hv
            have h1 : v ∈ insert (x j) (S j) := by rw [hy']; exact mem_insert_of_mem hv
            rcases mem_insert.1 h1 with h | h
            · exact absurd (h ▸ hS i hv) (hx j)
            · exact h
          · intro hv
            have h1 : v ∈ insert (x i) (S i) := by rw [← hy']; exact mem_insert_of_mem hv
            rcases mem_insert.1 h1 with h | h
            · exact absurd (h ▸ hS j hv) (hx i)
            · exact h
        exact hij (hinj i j hSS hxx)
      · -- "each of them has only one vertex outside `e`"
        obtain ⟨u, w, huw, hu, hw, hu', hw'⟩ := htwo j y' hy0'
        rw [hy', hw0 i] at hu hw
        exact huw (hone i u hu w hw (hOe j u hu') (hOe j w hw'))
    · obtain ⟨u, w, huw, hu, hw, hu', hw'⟩ := htwo i y hy0
      by_cases hy0' : y' = 0
      · subst hy0'
        rw [← hy', hw0 j] at hu hw
        exact huw (hone j u hu w hw (hOe i u hu') (hOe i w hw'))
      · -- "no two cycles have a common window with two vertices outside `e`", by (8.1)
        have hu2 : u ∈ insert (x j) (F j) := by
          have hu3 := hu
          rw [← hy'] at hu3
          obtain ⟨a, _, ha⟩ := mem_cycWindow.1 hu3
          rw [← ha]
          exact hout j _ (ha ▸ hOe i _ hu')
        have hw2 : w ∈ insert (x j) (F j) := by
          have hw3 := hw
          rw [← hy'] at hw3
          obtain ⟨a, _, ha⟩ := mem_cycWindow.1 hw3
          rw [← ha]
          exact hout j _ (ha ▸ hOe i _ hw')
        have h2 : 1 < ((insert (x i) (F i)) ∩ (insert (x j) (F j))).card :=
          one_lt_card.2 ⟨u, mem_inter.2 ⟨hu', hu2⟩, w, mem_inter.2 ⟨hw', hw2⟩, huw⟩
        have := hF3 i (mem_univ _) j (mem_univ _) hij
        omega
  · -- `e` is not an edge of the cycle `i`
    intro i hei
    obtain ⟨y, hy⟩ := mem_cycEdges.1 hei
    by_cases hy0 : y = 0
    · subst hy0
      rw [hw0 i] at hy
      exact hx i (hy ▸ mem_insert_self _ _)
    · obtain ⟨u, w, huw, hu, hw, hu', hw'⟩ := htwo i y hy0
      rw [hy] at hu
      exact hOe i u hu' hu
  · intro i v hv
    obtain ⟨j, _, hjv⟩ := hc3 i v (mem_insert_of_mem hv)
    exact ⟨_, hjv⟩

end Greedy

/-! ## Partitions into sets of size `t` without forbidden `k`-sets -/

section Partition

variable {W R C : Type*} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
  [Fintype C] [DecidableEq C]

/-!
A partition of `W` into sets of size `t = |C|` is described by a bijection `σ : W ≃ R × C`:
the parts are the "rows" `{v | (σ v).1 = r}` for `r : R`.
-/

open Classical in
/-- The parts ("rows") of the partition `σ` which contain a forbidden `k`-set. -/
noncomputable def badRows (𝔽 : Finset (Finset W)) (σ : W ≃ R × C) : Finset R :=
  univ.filter fun r => ∃ f ∈ 𝔽, ∀ v ∈ f, (σ v).1 = r

/-- The forbidden set `f` can be contained in a new part when the `t - 1` parts in `𝒬` are
chosen together with the part `z`: "A forbidden `k`-set which is contained in a new part has
its vertices in `k` distinct rows", and these rows are `z` or belong to `𝒬`. -/
def Captured (σ : W ≃ R × C) (z : R) (f : Finset W) (𝒬 : Finset R) : Prop :=
  (∀ v ∈ f, (σ v).1 ∈ insert z 𝒬) ∧ Set.InjOn (fun v => (σ v).1) (f : Set W)

/-- "Among all partitions of `V'` into sets of size `t`, we take one which has as few parts as
possible that contain a forbidden `k`-set.  We claim that no part contains a forbidden
`k`-set.  Suppose that some part `Z` does.  We choose `t - 1` further parts uniformly at
random, and we write the vertices of each of these `t` parts as a row of an array with `t`
rows and `t` columns.  The columns of the array are `t` new parts.  …  Hence, the expected
number of forbidden `k`-sets contained in new parts is `O_k(n^{2-k}) = o(1)`, and, for some
choice of the `t - 1` parts, no new part contains a forbidden `k`-set.  Replacing the `t` old
parts by the new ones then gives a partition which contradicts the choice of the original
one."

Here `|R| = N₀ + 4` is the number of parts, `|C| = r₀ + 4 = t` is their size, every vertex lies
in at most `a` forbidden `k`-sets, and there are at most `A` forbidden `k`-sets.  The
hypothesis `hnum` says that the expected number of forbidden `k`-sets contained in new parts
is less than `1`:  a forbidden `k`-set which meets `Z` is contained in a new part with
probability at most `\binom{N-2}{r-2} / \binom{N}{r} = r(r-1)/(N(N-1))`, and any other one
with probability at most `\binom{N-3}{r-3} / \binom{N}{r} = r(r-1)(r-2)/(N(N-1)(N-2))`, where
`N = N₀ + 3` is the number of the other parts and `r = r₀ + 3 = t - 1`. -/
theorem exists_good_partition (k N₀ r₀ a A : ℕ) (hk : 3 ≤ k)
    (hR : Fintype.card R = N₀ + 4) (hC : Fintype.card C = r₀ + 4) (hrN : r₀ ≤ N₀)
    (hW : Fintype.card W = Fintype.card R * Fintype.card C)
    (𝔽 : Finset (Finset W)) (h𝔽 : ∀ f ∈ 𝔽, f.card = k)
    (hdeg : ∀ v : W, (𝔽.filter fun f => v ∈ f).card ≤ a) (hA : 𝔽.card ≤ A)
    (hnum : (r₀ + 4) * a * ((r₀ + 3) * (r₀ + 2) * (N₀ + 1)) +
        A * ((r₀ + 3) * (r₀ + 2) * (r₀ + 1)) < (N₀ + 3) * (N₀ + 2) * (N₀ + 1)) :
    ∃ σ : W ≃ R × C, ∀ f ∈ 𝔽, ∀ r : R, ¬ ∀ v ∈ f, (σ v).1 = r := by
  classical
  have hne : (univ : Finset (W ≃ R × C)).Nonempty :=
    ⟨Fintype.equivOfCardEq (by rw [hW, Fintype.card_prod]), mem_univ _⟩
  -- a partition with as few parts as possible that contain a forbidden `k`-set
  obtain ⟨σ, -, hmin⟩ :=
    exists_min_image univ (fun σ : W ≃ R × C => (badRows 𝔽 σ).card) hne
  refine ⟨σ, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨f₀, hf₀, z, hz⟩ := hcon
  have hzbad : z ∈ badRows 𝔽 σ := mem_filter.2 ⟨mem_univ _, f₀, hf₀, hz⟩
  -- the other parts, and the choices of `t - 1` of them
  set X : Finset R := univ.erase z with hX
  have hXcard : X.card = N₀ + 3 := by
    rw [hX, card_erase_of_mem (mem_univ _), card_univ, hR]
    rfl
  set choices : Finset (Finset R) := powersetCard (r₀ + 3) X with hch
  have hchcard : choices.card = (N₀ + 3).choose (r₀ + 3) := by
    rw [hch, card_powersetCard, hXcard]
  -- for some choice of the `t - 1` parts, no new part contains a forbidden `k`-set
  have hclaim : ∃ 𝒬 ∈ choices, ∀ f ∈ 𝔽, ¬ Captured σ z f 𝒬 := by
    by_contra hno
    push Not at hno
    have h1 : choices.card ≤ ∑ f ∈ 𝔽, (choices.filter fun 𝒬 => Captured σ z f 𝒬).card := by
      calc choices.card
          ≤ (𝔽.biUnion fun f => choices.filter fun 𝒬 => Captured σ z f 𝒬).card := by
            apply card_le_card
            intro 𝒬 h𝒬
            obtain ⟨f, hf, hcap⟩ := hno 𝒬 h𝒬
            exact mem_biUnion.2 ⟨f, hf, mem_filter.2 ⟨h𝒬, hcap⟩⟩
        _ ≤ _ := card_biUnion_le
    -- the number of choices for which a given forbidden `k`-set lies in a new part
    have h2 : ∀ f ∈ 𝔽, (choices.filter fun 𝒬 => Captured σ z f 𝒬).card ≤
        if ∃ v ∈ f, (σ v).1 = z then (N₀ + 1).choose (r₀ + 1) else N₀.choose r₀ := by
      intro f hf
      by_cases hinj : Set.InjOn (fun v => (σ v).1) (f : Set W)
      · have himg : (f.image fun v => (σ v).1).card = k := by
          rw [card_image_of_injOn hinj, h𝔽 f hf]
        set J : Finset R := (f.image fun v => (σ v).1).erase z with hJ
        have hJX : J ⊆ X := erase_subset_erase _ (subset_univ _)
        have hsub : (choices.filter fun 𝒬 => Captured σ z f 𝒬) ⊆
            choices.filter fun 𝒬 => J ⊆ 𝒬 := by
          intro 𝒬 h𝒬
          rw [mem_filter] at h𝒬 ⊢
          refine ⟨h𝒬.1, ?_⟩
          intro r hr
          rw [hJ, mem_erase, mem_image] at hr
          obtain ⟨hrz, v, hv, rfl⟩ := hr
          have := h𝒬.2.1 v hv
          rw [mem_insert] at this
          exact this.resolve_left hrz
        have hmono : ∀ J' : Finset R, J' ⊆ J →
            (choices.filter fun 𝒬 => Captured σ z f 𝒬).card ≤
              (choices.filter fun 𝒬 => J' ⊆ 𝒬).card := by
          intro J' hJ'
          refine (card_le_card hsub).trans (card_le_card ?_)
          intro 𝒬 h𝒬
          rw [mem_filter] at h𝒬 ⊢
          exact ⟨h𝒬.1, hJ'.trans h𝒬.2⟩
        split_ifs with hmeet
        · -- the set meets `Z`: the parts of its other `k - 1 ≥ 2` vertices are chosen
          have hJcard : 2 ≤ J.card := by
            have := pred_card_le_card_erase (s := f.image fun v => (σ v).1) (a := z)
            rw [← hJ] at this
            omega
          obtain ⟨J₂, hJ₂, hJ₂card⟩ := exists_subset_card_eq hJcard
          calc (choices.filter fun 𝒬 => Captured σ z f 𝒬).card
              ≤ (choices.filter fun 𝒬 => J₂ ⊆ 𝒬).card := hmono J₂ hJ₂
            _ = (X.card - J₂.card).choose (r₀ + 3 - J₂.card) :=
                card_filter_powersetCard_subset J₂ X (r₀ + 3) (hJ₂.trans hJX) (by omega)
            _ = (N₀ + 1).choose (r₀ + 1) := by
                rw [hXcard, hJ₂card]
                rfl
        · -- the set does not meet `Z`: the parts of its `k ≥ 3` vertices are chosen
          have hJcard : 3 ≤ J.card := by
            have hzn : z ∉ f.image fun v => (σ v).1 := by
              intro h
              obtain ⟨v, hv, hvz⟩ := mem_image.1 h
              exact hmeet ⟨v, hv, hvz⟩
            rw [hJ, erase_eq_of_notMem hzn, himg]
            exact hk
          obtain ⟨J₃, hJ₃, hJ₃card⟩ := exists_subset_card_eq hJcard
          calc (choices.filter fun 𝒬 => Captured σ z f 𝒬).card
              ≤ (choices.filter fun 𝒬 => J₃ ⊆ 𝒬).card := hmono J₃ hJ₃
            _ = (X.card - J₃.card).choose (r₀ + 3 - J₃.card) :=
                card_filter_powersetCard_subset J₃ X (r₀ + 3) (hJ₃.trans hJX) (by omega)
            _ = N₀.choose r₀ := by
                rw [hXcard, hJ₃card]
                rfl
      · -- two vertices of the set lie in the same part
        have hempty : (choices.filter fun 𝒬 => Captured σ z f 𝒬) = ∅ := by
          apply filter_eq_empty_iff.2
          intro 𝒬 _ hcap
          exact hinj hcap.2
        rw [hempty, card_empty]
        exact Nat.zero_le _
    -- "`O_k(n)` forbidden `k`-sets meet `Z`"
    have hZ : (𝔽.filter fun f => ∃ v ∈ f, (σ v).1 = z).card ≤ (r₀ + 4) * a := by
      set Z : Finset W := univ.filter fun v => (σ v).1 = z with hZdef
      have hZcard : Z.card = r₀ + 4 := by
        rw [← hC, ← card_univ (α := C)]
        refine card_nbij' (fun v => (σ v).2) (fun c => σ.symm (z, c)) ?_ ?_ ?_ ?_
        · intro v _
          exact mem_coe.2 (mem_univ _)
        · intro c _
          rw [mem_coe, hZdef, mem_filter]
          exact ⟨mem_univ _, by simp⟩
        · intro v hv
          rw [mem_coe, hZdef, mem_filter] at hv
          rw [Equiv.symm_apply_eq]
          exact Prod.ext hv.2.symm rfl
        · intro c _
          simp
      calc (𝔽.filter fun f => ∃ v ∈ f, (σ v).1 = z).card
          ≤ (Z.biUnion fun v => 𝔽.filter fun f => v ∈ f).card := by
            apply card_le_card
            intro f hf
            rw [mem_filter] at hf
            obtain ⟨hf1, v, hv, hvz⟩ := hf
            exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ _, hvz⟩, mem_filter.2 ⟨hf1, hv⟩⟩
        _ ≤ ∑ v ∈ Z, (𝔽.filter fun f => v ∈ f).card := card_biUnion_le
        _ ≤ ∑ _v ∈ Z, a := sum_le_sum fun v _ => hdeg v
        _ = (r₀ + 4) * a := by rw [sum_const, smul_eq_mul, hZcard]
    have h3 : (N₀ + 3).choose (r₀ + 3) ≤
        (r₀ + 4) * a * (N₀ + 1).choose (r₀ + 1) + A * N₀.choose r₀ := by
      rw [← hchcard]
      calc choices.card
          ≤ ∑ f ∈ 𝔽, (if ∃ v ∈ f, (σ v).1 = z then (N₀ + 1).choose (r₀ + 1)
              else N₀.choose r₀) := h1.trans (sum_le_sum h2)
        _ = (𝔽.filter fun f => ∃ v ∈ f, (σ v).1 = z).card * (N₀ + 1).choose (r₀ + 1) +
            (𝔽.filter fun f => ¬ ∃ v ∈ f, (σ v).1 = z).card * N₀.choose r₀ := by
            rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
        _ ≤ (r₀ + 4) * a * (N₀ + 1).choose (r₀ + 1) + A * N₀.choose r₀ :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hZ)
              (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hA))
    -- the probabilities: `\binom{N-2}{r-2} N (N-1) = \binom Nr r (r-1)` and so on
    have e1 := Nat.add_one_mul_choose_eq N₀ r₀
    have e2 := Nat.add_one_mul_choose_eq (N₀ + 1) (r₀ + 1)
    have e3 := Nat.add_one_mul_choose_eq (N₀ + 2) (r₀ + 2)
    have hpos : 0 < (N₀ + 3).choose (r₀ + 3) := Nat.choose_pos (by omega)
    have i1 : (N₀ + 3) * (N₀ + 2) * (N₀ + 1).choose (r₀ + 1) =
        (N₀ + 3).choose (r₀ + 3) * ((r₀ + 3) * (r₀ + 2)) := by
      calc (N₀ + 3) * (N₀ + 2) * (N₀ + 1).choose (r₀ + 1)
          = (N₀ + 3) * ((N₀ + 1 + 1) * (N₀ + 1).choose (r₀ + 1)) := by ring
        _ = (N₀ + 3) * ((N₀ + 1 + 1).choose (r₀ + 1 + 1) * (r₀ + 1 + 1)) := by rw [e2]
        _ = ((N₀ + 2 + 1) * (N₀ + 2).choose (r₀ + 2)) * (r₀ + 2) := by ring
        _ = (N₀ + 2 + 1).choose (r₀ + 2 + 1) * (r₀ + 2 + 1) * (r₀ + 2) := by rw [e3]
        _ = (N₀ + 3).choose (r₀ + 3) * ((r₀ + 3) * (r₀ + 2)) := by ring
    have i0 : (N₀ + 3) * (N₀ + 2) * (N₀ + 1) * N₀.choose r₀ =
        (N₀ + 3).choose (r₀ + 3) * ((r₀ + 3) * (r₀ + 2) * (r₀ + 1)) := by
      calc (N₀ + 3) * (N₀ + 2) * (N₀ + 1) * N₀.choose r₀
          = (N₀ + 3) * (N₀ + 2) * ((N₀ + 1) * N₀.choose r₀) := by ring
        _ = (N₀ + 3) * (N₀ + 2) * ((N₀ + 1).choose (r₀ + 1) * (r₀ + 1)) := by rw [e1]
        _ = ((N₀ + 3) * (N₀ + 2) * (N₀ + 1).choose (r₀ + 1)) * (r₀ + 1) := by ring
        _ = (N₀ + 3).choose (r₀ + 3) * ((r₀ + 3) * (r₀ + 2)) * (r₀ + 1) := by rw [i1]
        _ = (N₀ + 3).choose (r₀ + 3) * ((r₀ + 3) * (r₀ + 2) * (r₀ + 1)) := by ring
    have h4 : (N₀ + 3).choose (r₀ + 3) * ((N₀ + 3) * (N₀ + 2) * (N₀ + 1)) ≤
        (N₀ + 3).choose (r₀ + 3) * ((r₀ + 4) * a * ((r₀ + 3) * (r₀ + 2) * (N₀ + 1)) +
          A * ((r₀ + 3) * (r₀ + 2) * (r₀ + 1))) := by
      calc (N₀ + 3).choose (r₀ + 3) * ((N₀ + 3) * (N₀ + 2) * (N₀ + 1))
          ≤ ((r₀ + 4) * a * (N₀ + 1).choose (r₀ + 1) + A * N₀.choose r₀) *
              ((N₀ + 3) * (N₀ + 2) * (N₀ + 1)) := Nat.mul_le_mul_right _ h3
        _ = (r₀ + 4) * a * (N₀ + 1) * ((N₀ + 3) * (N₀ + 2) * (N₀ + 1).choose (r₀ + 1)) +
            A * ((N₀ + 3) * (N₀ + 2) * (N₀ + 1) * N₀.choose r₀) := by ring
        _ = (N₀ + 3).choose (r₀ + 3) * ((r₀ + 4) * a * ((r₀ + 3) * (r₀ + 2) * (N₀ + 1)) +
              A * ((r₀ + 3) * (r₀ + 2) * (r₀ + 1))) := by
            rw [i1, i0]
            ring
    have h5 := Nat.le_of_mul_le_mul_left h4 hpos
    omega
  obtain ⟨𝒬, h𝒬, hgood⟩ := hclaim
  -- "Replacing the `t` old parts by the new ones"
  rw [hch, mem_powersetCard] at h𝒬
  obtain ⟨h𝒬X, h𝒬card⟩ := h𝒬
  have hz𝒬 : z ∉ 𝒬 := fun h => (notMem_erase z univ) (h𝒬X h)
  set 𝒬' : Finset R := insert z 𝒬 with h𝒬'
  have h𝒬'card : 𝒬'.card = Fintype.card C := by
    rw [h𝒬', card_insert_of_notMem hz𝒬, h𝒬card, hC]
  let ρ : C ≃ {r // r ∈ 𝒬'} := Fintype.equivOfCardEq (by rw [Fintype.card_coe, h𝒬'card])
  let τfun : R × C → R × C := fun p =>
    if h : p.1 ∈ 𝒬' then ((ρ p.2 : R), ρ.symm ⟨p.1, h⟩) else p
  have hτ1 : ∀ p : R × C, ∀ h : p.1 ∈ 𝒬', τfun p = ((ρ p.2 : R), ρ.symm ⟨p.1, h⟩) := by
    intro p h
    simp only [τfun, h, ↓reduceDIte]
  have hτ2 : ∀ p : R × C, p.1 ∉ 𝒬' → τfun p = p := by
    intro p h
    simp only [τfun, h, ↓reduceDIte]
  have hτ : Function.Involutive τfun := by
    intro p
    by_cases h : p.1 ∈ 𝒬'
    · rw [hτ1 p h, hτ1 _ (ρ p.2).2]
      simp
    · rw [hτ2 p h, hτ2 p h]
  have hσ' : ∀ v, (σ.trans hτ.toPerm) v = τfun (σ v) := fun v => rfl
  have hsub : badRows 𝔽 (σ.trans hτ.toPerm) ⊆ (badRows 𝔽 σ).erase z := by
    intro r hr
    rw [badRows, mem_filter] at hr
    obtain ⟨-, f, hf, hfr⟩ := hr
    by_cases hr𝒬 : r ∈ 𝒬'
    · -- a new part contains a forbidden `k`-set: impossible by the choice of `𝒬`
      exfalso
      apply hgood f hf
      have hall : ∀ v ∈ f, (σ v).1 ∈ 𝒬' ∧ (σ v).2 = ρ.symm ⟨r, hr𝒬⟩ := by
        intro v hv
        have h1 := hfr v hv
        rw [hσ'] at h1
        by_cases h : (σ v).1 ∈ 𝒬'
        · rw [hτ1 _ h] at h1
          refine ⟨h, ?_⟩
          rw [Equiv.eq_symm_apply]
          exact Subtype.ext h1
        · rw [hτ2 _ h] at h1
          exact absurd (h1 ▸ hr𝒬) h
      refine ⟨fun v hv => (hall v hv).1, ?_⟩
      intro v hv v' hv' hvv'
      apply σ.injective
      exact Prod.ext hvv' ((hall v hv).2.trans (hall v' hv').2.symm)
    · -- an old part which is not replaced
      rw [mem_erase]
      refine ⟨fun h => hr𝒬 (h ▸ mem_insert_self z 𝒬), ?_⟩
      rw [badRows, mem_filter]
      refine ⟨mem_univ _, f, hf, ?_⟩
      intro v hv
      have h1 := hfr v hv
      rw [hσ'] at h1
      by_cases h : (σ v).1 ∈ 𝒬'
      · rw [hτ1 _ h] at h1
        exact absurd (h1 ▸ (ρ (σ v).2).2) hr𝒬
      · rw [hτ2 _ h] at h1
        exact h1
  have hlt : (badRows 𝔽 (σ.trans hτ.toPerm)).card < (badRows 𝔽 σ).card :=
    (card_le_card hsub).trans_lt (card_erase_lt_of_mem hzbad)
  have := hmin (σ.trans hτ.toPerm) (mem_univ _)
  omega

end Partition

/-! ## The extension of the cycles to factors -/

lemma degree_le_card (H : Finset (Finset V)) (S : Finset V) : degree H S ≤ H.card :=
  card_filter_le _ _

lemma degree_union_le (H H' : Finset (Finset V)) (S : Finset V) :
    degree (H ∪ H') S ≤ degree H S + degree H' S := by
  unfold degree
  rw [filter_union]
  exact card_union_le _ _

lemma degree_biUnion_le {ι : Type*} (I : Finset ι) (P : ι → Finset (Finset V)) (S : Finset V) :
    degree (I.biUnion P) S ≤ ∑ i ∈ I, degree (P i) S := by
  unfold degree
  rw [filter_biUnion]
  exact card_biUnion_le

lemma card_cycEdges_le {k t : ℕ} (c : ZMod t → V) : (cycEdges k c).card ≤ t := by
  unfold cycEdges
  exact card_image_le.trans (by rw [card_range])

lemma cycWindow_comp {W : Type*} [DecidableEq W] {k t : ℕ} (g : W → V) (c : ZMod t → W)
    (x : ZMod t) : cycWindow k (fun y => g (c y)) x = (cycWindow k c x).image g := by
  unfold cycWindow
  rw [image_image]
  rfl

section Extension

variable [Fintype V]

/-- "We next extend the cycles to factors, one cycle at a time.  Consider a cycle `Q_{S,x}`,
and let `V'` be the set of the `n - t` vertices outside it. … We place a tight cycle of length
`t` on every part.  Together with `Q_{S,x}`, these cycles form a factor".

Here `c₀` is the cyclic order of the cycle `Q_{S,x}` and `𝔽` is the set of the forbidden
`k`-sets: every vertex lies in at most `a` of them, and there are at most `A` of them.  Every
edge of the factor `G` which is not an edge of `Q_{S,x}` is a `k`-set of vertices outside
`Q_{S,x}` which is not forbidden. -/
lemma exists_extension {k t : ℕ} [NeZero t] (hk : 3 ≤ k) (hkt : k + 1 ≤ t) (N₀ r₀ a A : ℕ)
    (ht : t = r₀ + 4) (hrN : r₀ ≤ N₀) (hV : Fintype.card V = t * (N₀ + 5))
    (c₀ : ZMod t → V) (hc₀ : Function.Injective c₀)
    (𝔽 : Finset (Finset V)) (h𝔽 : IsKGraph k 𝔽)
    (hdeg : ∀ v : V, degree 𝔽 {v} ≤ a) (hA : 𝔽.card ≤ A)
    (hnum : (r₀ + 4) * a * ((r₀ + 3) * (r₀ + 2) * (N₀ + 1)) +
        A * ((r₀ + 3) * (r₀ + 2) * (r₀ + 1)) < (N₀ + 3) * (N₀ + 2) * (N₀ + 1)) :
    ∃ G : TightCycleFactor k V, G.AllCyclesEq t ∧ cycEdges k c₀ ⊆ G.edges ∧
      ∀ g ∈ G.edges, g ∈ cycEdges k c₀ ∨ (g ∉ 𝔽 ∧ ∀ v ∈ g, ∀ y, c₀ y ≠ v) := by
  classical
  -- the set `V'` of the vertices outside the cycle
  set Y : Finset V := (univ.image c₀)ᶜ with hY
  have hmemY : ∀ v, v ∈ Y ↔ ∀ y, c₀ y ≠ v := by
    intro v
    rw [hY, mem_compl, mem_image]
    constructor
    · intro h y hy
      exact h ⟨y, mem_univ _, hy⟩
    · rintro h ⟨y, -, hy⟩
      exact h y hy
  have hYcard : Fintype.card {v // v ∈ Y} =
      Fintype.card (Fin (N₀ + 4)) * Fintype.card (ZMod t) := by
    rw [Fintype.card_coe, hY, card_compl, card_image_of_injective _ hc₀, card_univ, hV,
      ZMod.card, Fintype.card_fin]
    have : t * (N₀ + 5) = (N₀ + 4) * t + t := by ring
    rw [this, Nat.add_sub_cancel]
  -- the forbidden `k`-subsets of `V'`
  set 𝔽' : Finset (Finset {v // v ∈ Y}) :=
    univ.filter fun f => f.image Subtype.val ∈ 𝔽 with h𝔽'
  have hinjimg : Function.Injective (Finset.image (Subtype.val : {v // v ∈ Y} → V)) :=
    Finset.image_injective Subtype.val_injective
  have h1 : ∀ f ∈ 𝔽', f.card = k := by
    intro f hf
    rw [h𝔽', mem_filter] at hf
    rw [← h𝔽 _ hf.2, card_image_of_injective _ Subtype.val_injective]
  have h2 : ∀ v : {v // v ∈ Y}, (𝔽'.filter fun f => v ∈ f).card ≤ a := by
    intro v
    refine le_trans ?_ (hdeg v)
    unfold degree
    apply card_le_card_of_injOn (Finset.image Subtype.val)
    · intro f hf
      rw [mem_coe, mem_filter, h𝔽', mem_filter] at hf
      rw [mem_coe, mem_filter, singleton_subset_iff]
      exact ⟨hf.1.2, mem_image_of_mem _ hf.2⟩
    · exact hinjimg.injOn
  have h3 : 𝔽'.card ≤ A := by
    refine le_trans ?_ hA
    apply card_le_card_of_injOn (Finset.image Subtype.val)
    · intro f hf
      rw [mem_coe, h𝔽', mem_filter] at hf
      exact hf.2
    · exact hinjimg.injOn
  -- a partition of `V'` into sets of size `t` none of which contains a forbidden `k`-set
  obtain ⟨σ, hσ⟩ := exists_good_partition (W := {v // v ∈ Y}) (R := Fin (N₀ + 4))
    (C := ZMod t) k N₀ r₀ a A hk (Fintype.card_fin _) (by rw [ZMod.card, ht]) hrN hYcard 𝔽' h1
    h2 h3 hnum
  -- the factor: the cycle `c₀` and a tight cycle on every part
  let c : Fin (N₀ + 5) → ZMod t → V :=
    Fin.cases c₀ (fun j y => ((σ.symm (j, y) : {v // v ∈ Y}) : V))
  have hc0 : c 0 = c₀ := rfl
  have hcs : ∀ j : Fin (N₀ + 4), c j.succ = fun y => ((σ.symm (j, y) : {v // v ∈ Y}) : V) :=
    fun j => rfl
  have hbij : Function.Bijective fun p : Fin (N₀ + 5) × ZMod t => c p.1 p.2 := by
    constructor
    · rintro ⟨i, y⟩ ⟨i', y'⟩ h
      simp only at h
      induction i using Fin.cases with
      | zero =>
        induction i' using Fin.cases with
        | zero =>
          rw [hc0] at h
          rw [hc₀ h]
        | succ j' =>
          exfalso
          rw [hc0, hcs] at h
          exact (hmemY _).1 (σ.symm (j', y')).2 y h
      | succ j =>
        induction i' using Fin.cases with
        | zero =>
          exfalso
          rw [hc0, hcs] at h
          exact (hmemY _).1 (σ.symm (j, y)).2 y' h.symm
        | succ j' =>
          rw [hcs, hcs] at h
          have h4 := σ.symm.injective (Subtype.ext h)
          rw [Prod.mk.injEq] at h4
          rw [h4.1, h4.2]
    · intro v
      by_cases hv : v ∈ Y
      · refine ⟨((σ ⟨v, hv⟩).1.succ, (σ ⟨v, hv⟩).2), ?_⟩
        simp only [hcs]
        simp
      · rw [hmemY] at hv
        push Not at hv
        obtain ⟨y, hy⟩ := hv
        exact ⟨(0, y), hy⟩
  refine ⟨TightCycleFactor.ofUniform hkt c hbij, TightCycleFactor.ofUniform_allCyclesEq hkt c hbij,
    ?_, ?_⟩
  · rw [TightCycleFactor.ofUniform_edges, ← hc0]
    exact subset_biUnion_of_mem (fun i => cycEdges k (c i)) (mem_univ 0)
  · intro g hg
    rw [TightCycleFactor.ofUniform_edges, mem_biUnion] at hg
    obtain ⟨i, -, hgi⟩ := hg
    induction i using Fin.cases with
    | zero => exact Or.inl hgi
    | succ j =>
      right
      rw [hcs] at hgi
      obtain ⟨y, rfl⟩ := mem_cycEdges.1 hgi
      rw [cycWindow_comp (fun w : {v // v ∈ Y} => (w : V)) (fun y => σ.symm (j, y)) y]
      constructor
      · intro hmem
        have hf : cycWindow k (fun y => σ.symm (j, y)) y ∈ 𝔽' := by
          rw [h𝔽', mem_filter]
          exact ⟨mem_univ _, hmem⟩
        apply hσ _ hf j
        intro v hv
        obtain ⟨b, -, rfl⟩ := mem_cycWindow.1 hv
        simp
      · intro v hv
        obtain ⟨w, -, rfl⟩ := mem_image.1 hv
        exact (hmemY _).1 w.2

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **The construction in the proof of Proposition 1.4**, for an abstract vertex set.

Let `e` be a `k`-set of vertices.  For every index `i`, let `S i` be a `(k-1)`-subset of `e`
and let `x i` be a vertex outside `e`, where distinct indices have distinct pairs
`(S i, x i)` and every vertex is `x i` for at most `k - 1` indices `i`.  If the number of
vertices is large enough (hypotheses `hN1` and `hN2`), then there are pairwise edge-disjoint
factors `G i`, all of whose cycles have length `t`, such that `S i ∪ {x i}` is an edge of
`G i` and `e` is not an edge of any of these factors. -/
theorem exists_blocking_factors {k t : ℕ} [NeZero t] (hk : 3 ≤ k) (hkt : 2 * k ≤ t)
    (N₀ r₀ D : ℕ) (ht : t = r₀ + 4) (hrN : r₀ ≤ N₀) (hV : Fintype.card V = t * (N₀ + 5))
    (e : Finset V) (he : e.card = k) (S : ι → Finset V) (x : ι → V)
    (hS : ∀ i, S i ⊆ e) (hScard : ∀ i, (S i).card = k - 1) (hx : ∀ i, x i ∉ e)
    (hinj : ∀ i j, S i = S j → x i = x j → i = j)
    (hD : D = 2 * (k - 1) * (t - k))
    (hι : Fintype.card ι ≤ (k - 1) * (Fintype.card V - k))
    (hfib : ∀ w, (univ.filter fun i => x i = w).card ≤ k - 1)
    (hN1 : 2 * ((t - k) * (1 + t * (D + k - 1))) < Fintype.card V - k)
    (hN2 : (r₀ + 4) * (2 * Fintype.card ι * t) * ((r₀ + 3) * (r₀ + 2) * (N₀ + 1)) +
        (2 * Fintype.card ι * Fintype.card V) * ((r₀ + 3) * (r₀ + 2) * (r₀ + 1)) <
        (N₀ + 3) * (N₀ + 2) * (N₀ + 1)) :
    ∃ G : ι → TightCycleFactor k V, (∀ i, (G i).AllCyclesEq t) ∧
      (∀ i j, i ≠ j → Disjoint (G i).edges (G j).edges) ∧
      (∀ i, insert (x i) (S i) ∈ (G i).edges) ∧ (∀ i, e ∉ (G i).edges) := by
  classical
  -- the cycles `Q_{S,x}`
  obtain ⟨c, hc1, hw0, hcdisj, hce, hcS⟩ :=
    exists_cycles hk hkt e he S x hS hScard hx hinj hD hι hfib hN1
  have htV : t ≤ Fintype.card V := by
    rw [hV]
    exact Nat.le_mul_of_pos_right _ (by omega)
  -- the factors, one cycle at a time
  have key : ∀ I : Finset ι, ∃ E : ι → Finset (Finset V), ∀ i ∈ I,
      (∃ G : TightCycleFactor k V, G.AllCyclesEq t ∧ G.edges = E i) ∧
      cycEdges k (c i) ⊆ E i ∧ e ∉ E i ∧
      (∀ j, j ≠ i → Disjoint (E i) (cycEdges k (c j))) ∧
      (∀ j ∈ I, j ≠ i → Disjoint (E i) (E j)) := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, fun i hi => absurd hi (notMem_empty i)⟩
    | insert i₀ I hi₀ ih =>
      obtain ⟨E, hE⟩ := ih
      -- the forbidden `k`-sets
      set 𝔽 : Finset (Finset V) :=
        ((univ.erase i₀).biUnion fun j => cycEdges k (c j)) ∪ I.biUnion E with h𝔽
      have hK : IsKGraph k 𝔽 := by
        intro g hg
        rw [h𝔽, mem_union, mem_biUnion, mem_biUnion] at hg
        rcases hg with ⟨j, -, hj⟩ | ⟨i, hi, hgi⟩
        · exact isKGraph_cycEdges (hc1 j) (by omega) g hj
        · obtain ⟨⟨G, -, hG⟩, -⟩ := hE i hi
          rw [← hG] at hgi
          exact G.isKGraph_edges g hgi
      have hEcard : ∀ i ∈ I, (E i).card = Fintype.card V := by
        intro i hi
        obtain ⟨⟨G, -, hG⟩, -⟩ := hE i hi
        rw [← hG]
        exact G.card_edges (by omega)
      have hdeg : ∀ v : V, degree 𝔽 {v} ≤ 2 * Fintype.card ι * t := by
        intro v
        have hk0 : 0 < k := by omega
        calc degree 𝔽 {v}
            ≤ degree ((univ.erase i₀).biUnion fun j => cycEdges k (c j)) {v} +
                degree (I.biUnion E) {v} := degree_union_le _ _ _
          _ ≤ ∑ j ∈ univ.erase i₀, degree (cycEdges k (c j)) {v} + ∑ i ∈ I, degree (E i) {v} :=
              Nat.add_le_add (degree_biUnion_le _ _ _) (degree_biUnion_le _ _ _)
          _ ≤ ∑ _j ∈ univ.erase i₀, t + ∑ _i ∈ I, k := by
              apply Nat.add_le_add
              · exact sum_le_sum fun j _ => (degree_le_card _ _).trans (card_cycEdges_le _)
              · apply sum_le_sum
                intro i hi
                obtain ⟨⟨G, -, hG⟩, -⟩ := hE i hi
                rw [← hG]
                exact (G.degree_edges_singleton hk0 v).le
          _ = (univ.erase i₀).card * t + I.card * k := by
              rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul]
          _ ≤ Fintype.card ι * t + Fintype.card ι * t :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_univ _))
                (Nat.mul_le_mul (card_le_univ _) (by omega))
          _ = 2 * Fintype.card ι * t := by ring
      have hA : 𝔽.card ≤ 2 * Fintype.card ι * Fintype.card V := by
        calc 𝔽.card
            ≤ ((univ.erase i₀).biUnion fun j => cycEdges k (c j)).card + (I.biUnion E).card :=
              card_union_le _ _
          _ ≤ ∑ j ∈ univ.erase i₀, (cycEdges k (c j)).card + ∑ i ∈ I, (E i).card :=
              Nat.add_le_add card_biUnion_le card_biUnion_le
          _ ≤ ∑ _j ∈ univ.erase i₀, Fintype.card V + ∑ _i ∈ I, Fintype.card V := by
              apply Nat.add_le_add
              · exact sum_le_sum fun j _ => (card_cycEdges_le _).trans htV
              · exact sum_le_sum fun i hi => (hEcard i hi).le
          _ = (univ.erase i₀).card * Fintype.card V + I.card * Fintype.card V := by
              rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul]
          _ ≤ Fintype.card ι * Fintype.card V + Fintype.card ι * Fintype.card V :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_univ _))
                (Nat.mul_le_mul_right _ (card_le_univ _))
          _ = 2 * Fintype.card ι * Fintype.card V := by ring
      obtain ⟨G₀, hG₀len, hG₀sub, hG₀⟩ := exists_extension hk (by omega) N₀ r₀
        (2 * Fintype.card ι * t) (2 * Fintype.card ι * Fintype.card V) ht hrN hV (c i₀)
        (hc1 i₀) 𝔽 hK hdeg hA hN2
      have hupd : ∀ i ∈ I, Function.update E i₀ G₀.edges i = E i := fun i hi =>
        Function.update_of_ne (ne_of_mem_of_not_mem hi hi₀) _ _
      -- the new factor is edge-disjoint from the other cycles and from the earlier factors
      have hnew1 : ∀ j, j ≠ i₀ → Disjoint G₀.edges (cycEdges k (c j)) := by
        intro j hj
        rw [disjoint_left]
        intro g hg hgj
        rcases hG₀ g hg with h | h
        · exact (disjoint_left.1 (hcdisj i₀ j hj.symm)) h hgj
        · apply h.1
          rw [h𝔽, mem_union, mem_biUnion]
          exact Or.inl ⟨j, mem_erase.2 ⟨hj, mem_univ _⟩, hgj⟩
      have hnew2 : ∀ j ∈ I, Disjoint G₀.edges (E j) := by
        intro j hj
        rw [disjoint_left]
        intro g hg hgj
        rcases hG₀ g hg with h | h
        · exact (disjoint_left.1 ((hE j hj).2.2.2.1 i₀ (ne_of_mem_of_not_mem hj hi₀).symm))
            hgj h
        · apply h.1
          rw [h𝔽, mem_union, mem_biUnion (s := I)]
          exact Or.inr ⟨j, hj, hgj⟩
      refine ⟨Function.update E i₀ G₀.edges, ?_⟩
      intro i hi
      rcases mem_insert.1 hi with hi' | hi'
      · rw [hi', Function.update_self]
        refine ⟨⟨G₀, hG₀len, rfl⟩, hG₀sub, ?_, hnew1, ?_⟩
        · -- `e` is not an edge of the new factor
          intro heG
          rcases hG₀ e heG with h | h
          · exact hce i₀ h
          · have hne : (S i₀).Nonempty := by
              rw [← card_pos, hScard]
              omega
            obtain ⟨v, hv⟩ := hne
            obtain ⟨y, hy⟩ := hcS i₀ v hv
            exact h.2 v (hS i₀ hv) y hy
        · intro j hj hji
          rcases mem_insert.1 hj with hj' | hj'
          · exact absurd hj' hji
          · rw [hupd j hj']
            exact hnew2 j hj'
      · rw [hupd i hi']
        obtain ⟨h1, h2, h3, h4, h5⟩ := hE i hi'
        refine ⟨h1, h2, h3, h4, ?_⟩
        intro j hj hji
        rcases mem_insert.1 hj with hj' | hj'
        · rw [hj', Function.update_self]
          exact (hnew2 i hi').symm
        · rw [hupd j hj']
          exact h5 j hj' hji
  obtain ⟨E, hE⟩ := key univ
  choose G hG1 hG2 using fun i => (hE i (mem_univ i)).1
  refine ⟨G, hG1, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hG2 i, hG2 j]
    exact (hE i (mem_univ i)).2.2.2.2 j (mem_univ j) hij.symm
  · intro i
    rw [hG2 i, ← hw0 i]
    exact (hE i (mem_univ i)).2.1 (mem_cycEdges.2 ⟨0, rfl⟩)
  · intro i
    rw [hG2 i]
    exact (hE i (mem_univ i)).2.2.1

end Extension

/-! ## "when `q` is large": the two numerical conditions -/

/-- The numerical condition `hN2` of `exists_blocking_factors` (the expected number of
forbidden `k`-sets contained in new parts is less than `1`) holds when the number `N₀ + 4` of
parts is large. -/
lemma prop14_numeric (k r₀ N₀ ιc : ℕ) (hι : ιc ≤ k * ((r₀ + 4) * (N₀ + 5)))
    (hN : 60 * k * (r₀ + 4) ^ 5 ≤ N₀) :
    (r₀ + 4) * (2 * ιc * (r₀ + 4)) * ((r₀ + 3) * (r₀ + 2) * (N₀ + 1)) +
      (2 * ιc * ((r₀ + 4) * (N₀ + 5))) * ((r₀ + 3) * (r₀ + 2) * (r₀ + 1)) <
      (N₀ + 3) * (N₀ + 2) * (N₀ + 1) := by
  obtain ⟨t, ht⟩ : ∃ t, t = r₀ + 4 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = N₀ + 1 := ⟨_, rfl⟩
  have h3 : r₀ + 3 ≤ t := by omega
  have h2 : r₀ + 2 ≤ t := by omega
  have h1 : r₀ + 1 ≤ t := by omega
  have h5 : N₀ + 5 ≤ 5 * m := by omega
  have hι' : ιc ≤ 5 * k * t * m := by
    calc ιc ≤ k * ((r₀ + 4) * (N₀ + 5)) := hι
      _ ≤ k * (t * (5 * m)) := by rw [← ht]; gcongr
      _ = 5 * k * t * m := by ring
  rw [← ht, ← hm]
  have hA : t * (2 * ιc * t) * ((r₀ + 3) * (r₀ + 2) * m) ≤ 10 * k * t ^ 5 * m ^ 2 := by
    calc t * (2 * ιc * t) * ((r₀ + 3) * (r₀ + 2) * m)
        ≤ t * (2 * (5 * k * t * m) * t) * (t * t * m) := by gcongr
      _ = 10 * k * t ^ 5 * m ^ 2 := by ring
  have hB : (2 * ιc * (t * (N₀ + 5))) * ((r₀ + 3) * (r₀ + 2) * (r₀ + 1)) ≤
      50 * k * t ^ 5 * m ^ 2 := by
    calc (2 * ιc * (t * (N₀ + 5))) * ((r₀ + 3) * (r₀ + 2) * (r₀ + 1))
        ≤ (2 * (5 * k * t * m) * (t * (5 * m))) * (t * t * t) := by gcongr
      _ = 50 * k * t ^ 5 * m ^ 2 := by ring
  have hC : m * m * m ≤ (N₀ + 3) * (N₀ + 2) * m := by
    gcongr <;> omega
  have hlt : 60 * k * t ^ 5 < m := by
    rw [ht]
    omega
  have hmpos : 0 < m ^ 2 := by
    have : 0 < m := by omega
    positivity
  calc t * (2 * ιc * t) * ((r₀ + 3) * (r₀ + 2) * m) +
        (2 * ιc * (t * (N₀ + 5))) * ((r₀ + 3) * (r₀ + 2) * (r₀ + 1))
      ≤ 10 * k * t ^ 5 * m ^ 2 + 50 * k * t ^ 5 * m ^ 2 := Nat.add_le_add hA hB
    _ = (60 * k * t ^ 5) * m ^ 2 := by ring
    _ < m * m ^ 2 := Nat.mul_lt_mul_of_pos_right hlt hmpos
    _ = m * m * m := by ring
    _ ≤ (N₀ + 3) * (N₀ + 2) * m := hC

/-- `k! ≥ 2k` for `k ≥ 3`, so that `t = k! + 1 ≥ 2k`. -/
lemma two_mul_le_factorial {k : ℕ} (hk : 3 ≤ k) : 2 * k ≤ k.factorial := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.factorial_succ]
  have h2 : 2 ≤ j.factorial := by
    calc 2 = Nat.factorial 2 := rfl
      _ ≤ j.factorial := Nat.factorial_le (by omega)
  calc 2 * (j + 1) = (j + 1) * 2 := by ring
    _ ≤ (j + 1) * j.factorial := Nat.mul_le_mul_left _ h2

/-! ## The construction, and Proposition 1.4 -/

/-- **The construction in the proof of Proposition 1.4** (the statement `Prop14Construction`
of `Section8a.lean`). -/
theorem prop14Construction : Prop14Construction := by
  classical
  intro k hk
  -- `t = k! + 1`, `D = 2(k-1)(t-k)`, and `q` is sufficiently large
  obtain ⟨f, hf⟩ : ∃ f, f = k.factorial := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * (k - 1) * (f + 1 - k) := ⟨_, rfl⟩
  refine ⟨60 * k * (f + 1) ^ 5 + 4 + 2 * ((f + 1 - k) * (1 + (f + 1) * (D + k - 1))) + k + 2, ?_⟩
  intro q hq
  rw [← hf]
  have hf6 : 6 ≤ f := by
    rw [hf]
    calc 6 = Nat.factorial 3 := rfl
      _ ≤ k.factorial := Nat.factorial_le hk
  have hf2k : 2 * k ≤ f := hf ▸ two_mul_le_factorial hk
  have hqf : q ≤ q * f := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, f = r₀ + 3 := ⟨f - 3, by omega⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, q * f = N₀ + 4 := ⟨q * f - 4, by omega⟩
  have h2f : 2 * f ≤ q * f := Nat.mul_le_mul_right _ (by omega)
  have hn : (f + 1) * (1 + q * f) = (f + 1) * (N₀ + 5) := by
    rw [hN₀]
    ring
  have hcardV : Fintype.card (Fin ((f + 1) * (1 + q * f))) = (f + 1) * (N₀ + 5) := by
    rw [Fintype.card_fin, hn]
  have hnq : q + 1 ≤ (f + 1) * (N₀ + 5) := by
    calc q + 1 ≤ N₀ + 5 := by omega
      _ ≤ (f + 1) * (N₀ + 5) := Nat.le_mul_of_pos_left _ (by omega)
  have hkn : k ≤ (f + 1) * (1 + q * f) := by
    rw [hn]
    omega
  -- the `k`-set `e` and its `(k-1)`-subset which is not chosen
  obtain ⟨e, -, he⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin ((f + 1) * (1 + q * f))))) (n := k)
    (by rw [card_univ, Fintype.card_fin]; exact hkn)
  obtain ⟨S₀, hS₀, hS₀card⟩ := exists_subset_card_eq (s := e) (n := k - 1) (by omega)
  refine ⟨e, S₀, he, hS₀, hS₀card, ?_⟩
  have hιcard := card_prop14Index (n := (f + 1) * (1 + q * f)) (by omega : 1 ≤ k) he hS₀
    hS₀card
  -- every vertex outside `e` plays the role of `x` for at most `k - 1` cycles
  have hfib : ∀ w : Fin ((f + 1) * (1 + q * f)),
      (univ.filter fun i : Prop14Index k e S₀ => i.1.2 = w).card ≤ k - 1 := by
    intro w
    have hcard : ((powersetCard (k - 1) e).erase S₀).card = k - 1 := by
      rw [card_erase_of_mem (mem_powersetCard.2 ⟨hS₀, hS₀card⟩), card_powersetCard, he]
      have h2 : k.choose (k - 1) = k := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.choose_succ_self_right]
      rw [h2]
    refine le_of_le_of_eq ?_ hcard
    apply card_le_card_of_injOn (fun i : Prop14Index k e S₀ => i.1.1)
    · intro i _
      rw [mem_coe, mem_erase, mem_powersetCard]
      exact ⟨i.2.2.2.1, i.2.1, i.2.2.1⟩
    · intro i hi j hj hij
      rw [mem_coe, mem_filter] at hi hj
      exact Subtype.ext (Prod.ext hij (hi.2.trans hj.2.symm))
  have e4 : r₀ + 4 = f + 1 := by omega
  have hιle : Fintype.card (Prop14Index k e S₀) ≤ k * ((r₀ + 4) * (N₀ + 5)) := by
    rw [hιcard, e4, ← hn]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hNle : 60 * k * (r₀ + 4) ^ 5 ≤ N₀ := by
    rw [e4]
    omega
  have hnum := prop14_numeric k r₀ N₀ (Fintype.card (Prop14Index k e S₀)) hιle hNle
  rw [e4] at hnum
  have hN1 : 2 * ((f + 1 - k) * (1 + (f + 1) * (D + k - 1))) <
      Fintype.card (Fin ((f + 1) * (1 + q * f))) - k := by
    rw [hcardV]
    omega
  have hN2 : (r₀ + 4) * (2 * Fintype.card (Prop14Index k e S₀) * (f + 1)) *
        ((r₀ + 3) * (r₀ + 2) * (N₀ + 1)) +
      (2 * Fintype.card (Prop14Index k e S₀) * Fintype.card (Fin ((f + 1) * (1 + q * f)))) *
        ((r₀ + 3) * (r₀ + 2) * (r₀ + 1)) < (N₀ + 3) * (N₀ + 2) * (N₀ + 1) := by
    rw [hcardV, e4]
    exact hnum
  have hιle2 : Fintype.card (Prop14Index k e S₀) ≤
      (k - 1) * (Fintype.card (Fin ((f + 1) * (1 + q * f))) - k) := by
    rw [hιcard, Fintype.card_fin]
  have ht2k : 2 * k ≤ f + 1 := by omega
  exact exists_blocking_factors (V := Fin ((f + 1) * (1 + q * f))) (ι := Prop14Index k e S₀)
    (t := f + 1) hk ht2k N₀ r₀ D e4.symm (by omega) hcardV e he
    (fun i => i.1.1) (fun i => i.1.2) (fun i => i.2.1) (fun i => i.2.2.1) (fun i => i.2.2.2.2)
    (fun i j h1 h2 => Subtype.ext (Prod.ext h1 h2)) hD hιle2 hfib hN1 hN2

/-- **Proposition 1.4.**  For every `k ≥ 3`, there are infinitely many admissible `n` for which
there are `(k-1)(n-k)` pairwise edge-disjoint factors on `n` vertices, all of whose cycles have
length `k! + 1`, such that no decomposition of `K_n^{(k)}` into factors contains all of
them. -/
theorem proposition_1_4 : Proposition_1_4 :=
  proposition_1_4_of_construction prop14Construction

end TCF
