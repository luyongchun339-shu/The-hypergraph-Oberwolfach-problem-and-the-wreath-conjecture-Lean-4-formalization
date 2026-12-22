/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section6Swaps.lean`: equations (6.3), (6.4) and (6.5) of Section 6.

"We next express the deviation in terms of swaps.  We apply Lemma 2.3 with `r = 0` …, and we
allow real coefficients.  We multiply (2.5) by `D(e)` and add over all `k`-subsets `e` of `V`.
This gives
`∑_e D(e) χ(e) = ∑_e D(e) ∑_{(A,a,b,A') ∈ 𝒮_e} Q(A,a,b,A')`.   (6.3)
…
The right-hand side of (6.3) depends on the linear order of `V` which determines the sequences
`𝒮_e`, and we average it over all linear orders.  …
`∑_e D(e) χ(e) = ∑_T ζ'(T) C(T)`, `ζ'(τT) = -ζ'(T)`, `|ζ'(T)| ≤ a(T) max_e |D(e)|`,   (6.4)
…
`∑_e D(e) χ(e) = ∑_T ζ(T) C(T)`, `ζ(τT) = -ζ(T)`, `|ζ(T)| = O_k(1/(J n^{2k}))`.   (6.5)"

* `sortBy σ A`: "the elements of `A` in the linear order of `V`"; a linear order of `V` is a
  bijection `σ : V ≃ Fin n`, as in `Exchange.lemma_2_3_i_ii_iii`.
* `rep k σ q`: "the sequence which consists of the elements of `A` in the linear order of `V`,
  then `a` and `b`, and then the elements of `A'` in the linear order", for a quadruple
  `q = (A, a, b, A')`.
* `swap_eq_halves`: "By (2.3), we have `Q(A,a,b,A') = C(T) - C(τT)`."
* `zetaOrd`: the coefficients `ζ'(T)` of (6.4) for a given linear order.
* `exists_zeta`: equation (6.5).  The function `χ` is an arbitrary real function on the
  `k`-subsets (this is the identity between formal linear combinations of the symbols `χ(e)`),
  and the bound on `ζ` is explicit:
  `|ζ(T)| ≤ max_e |D(e)| · 8k \binom nk / (n)_{2k}` ("the expectation of `a(T)` … is at most
  `8k \binom nk/(n)_{2k}`").
-/
module

public import TightCycleFactors.Exchange
public import TightCycleFactors.Section6Bias
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section6

open Exchange

variable {V : Type*} [Fintype V] [DecidableEq V] {k n : ℕ}

/-! ## Auxiliary lemmas on sums over lists -/

lemma list_sum_indicator {Q X : Type*} [Fintype X] [DecidableEq X] (l : List Q) (r r' : Q → X)
    (C : X → ℝ) :
    ∑ T : X, (l.map fun q => (if r q = T then (1 : ℝ) else 0) -
        (if r' q = T then 1 else 0)).sum * C T =
      (l.map fun q => C (r q) - C (r' q)).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ih]
    congr 1
    simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ,
      ite_true]

lemma list_sum_map_neg {Q : Type*} (l : List Q) (g : Q → ℝ) :
    (l.map fun q => - g q).sum = - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

lemma abs_list_sum_sub_le {Q : Type*} (l : List Q) (x y : Q → ℝ) (hx : ∀ q, 0 ≤ x q)
    (hy : ∀ q, 0 ≤ y q) :
    |(l.map fun q => x q - y q).sum| ≤ (l.map fun q => x q + y q).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := abs_le.1 ih
    rw [abs_le]
    constructor <;> linarith [hx q, hy q, h1.1, h1.2]

lemma sum_list_sum_comm {Q X : Type*} (s : Finset X) (l : List Q) (g : X → Q → ℝ) :
    ∑ x ∈ s, (l.map (g x)).sum = (l.map fun q => ∑ x ∈ s, g x q).sum := by
  induction l with
  | nil => simp
  | cons q l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

lemma list_sum_le_length_mul {Q : Type*} (l : List Q) (g : Q → ℝ) (c : ℝ)
    (h : ∀ q ∈ l, g q ≤ c) : (l.map g).sum ≤ (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := h q (List.mem_cons.2 (Or.inl rfl))
    have h2 := ih (fun q' hq' => h q' (List.mem_cons.2 (Or.inr hq')))
    rw [add_mul, one_mul]
    linarith

lemma list_sum_map_zero {Q : Type*} (l : List Q) (g : Q → ℝ) (h : ∀ q ∈ l, g q = 0) :
    (l.map g).sum = 0 := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h q (List.mem_cons.2 (Or.inl rfl)), ih (fun q' hq' => h q' (List.mem_cons.2 (Or.inr hq'))),
      add_zero]

/-! ## The positions `k` and `k+1` -/

lemma tauIdx_val_of_eq_pred {j : Fin (2 * k)} (h : (j : ℕ) = k - 1) :
    ((tauIdx k j : Fin (2 * k)) : ℕ) = k := by
  have hj := j.2
  rw [tauIdx_val]
  split_ifs
  rfl

lemma tauIdx_val_of_eq {j : Fin (2 * k)} (h : (j : ℕ) = k) :
    ((tauIdx k j : Fin (2 * k)) : ℕ) = k - 1 := by
  have hj := j.2
  rw [tauIdx_val]
  split_ifs <;> omega

lemma tauIdx_of_ne {j : Fin (2 * k)} (h1 : (j : ℕ) ≠ k - 1) (h2 : (j : ℕ) ≠ k) :
    tauIdx k j = j := by
  apply Fin.ext
  rw [tauIdx_val]
  split_ifs <;> omega

lemma mem_firstHalf {T : Fin (2 * k) → V} {v : V} :
    v ∈ firstHalf T ↔ ∃ j : Fin (2 * k), (j : ℕ) < k ∧ T j = v := by
  unfold firstHalf
  simp only [mem_image, mem_filter, mem_univ, true_and]

lemma mem_lastHalf {T : Fin (2 * k) → V} {v : V} :
    v ∈ lastHalf T ↔ ∃ j : Fin (2 * k), k ≤ (j : ℕ) ∧ T j = v := by
  unfold lastHalf
  simp only [mem_image, mem_filter, mem_univ, true_and]

/-! ## The sequence of a quadruple -/

/-- "the elements of `A` in the linear order of `V`": the linear order is given by the bijection
`σ : V ≃ Fin n` which sends every vertex to its position. -/
noncomputable def sortBy (σ : V ≃ Fin n) (A : Finset V) : List V :=
  ((A.map σ.toEmbedding).sort (· ≤ ·)).map σ.symm

lemma length_sortBy (σ : V ≃ Fin n) (A : Finset V) : (sortBy σ A).length = A.card := by
  unfold sortBy
  rw [List.length_map, Finset.length_sort, card_map]

lemma mem_sortBy (σ : V ≃ Fin n) (A : Finset V) {v : V} : v ∈ sortBy σ A ↔ v ∈ A := by
  unfold sortBy
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_sort, mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    simpa using ha
  · intro hv
    exact ⟨σ v, by rw [Finset.mem_sort]; exact mem_map_of_mem _ hv, by simp⟩

lemma nodup_sortBy (σ : V ≃ Fin n) (A : Finset V) : (sortBy σ A).Nodup :=
  (Finset.sort_nodup _ _).map σ.symm.injective

/-- "a permutation of `V` which is applied to the linear order permutes the sequences of the
terms accordingly": the elements of `π(A)` in the order `π·σ` are the images of the elements of
`A` in the order `σ`. -/
lemma sortBy_map (σ : V ≃ Fin n) (π : Equiv.Perm V) (A : Finset V) :
    sortBy (π.symm.trans σ) (A.map π.toEmbedding) = (sortBy σ A).map π := by
  unfold sortBy
  have h1 : (A.map π.toEmbedding).map (π.symm.trans σ).toEmbedding = A.map σ.toEmbedding := by
    rw [Finset.map_map]
    congr 1
    ext v
    simp
  rw [h1, List.map_map]
  apply List.map_congr_left
  intro x _
  simp

/-- The list which consists of the elements of `A` in the linear order, then `a` and `b`, and
then the elements of `A'` in the linear order. -/
noncomputable def repList (σ : V ≃ Fin n) (q : Quad V) : List V :=
  sortBy σ q.A ++ q.a :: q.b :: sortBy σ q.B

/-- "let `T` be the sequence which consists of the elements of `A` in the linear order of `V`,
then `a` and `b`, and then the elements of `A'` in the linear order." -/
noncomputable def rep (k : ℕ) (σ : V ≃ Fin n) (q : Quad V) : Fin (2 * k) → V :=
  fun j => (repList σ q).getD j q.a

lemma repList_map (σ : V ≃ Fin n) (π : Equiv.Perm V) (q : Quad V) :
    repList (π.symm.trans σ) (q.map π.toEmbedding) = (repList σ q).map π := by
  unfold repList
  simp only [Quad.map]
  rw [sortBy_map, sortBy_map, List.map_append, List.map_cons, List.map_cons]
  rfl

lemma rep_map (σ : V ≃ Fin n) (π : Equiv.Perm V) (q : Quad V) :
    rep k (π.symm.trans σ) (q.map π.toEmbedding) = fun j => π (rep k σ q j) := by
  funext j
  unfold rep
  rw [repList_map]
  exact List.getD_map _ _ _

section RepValid

variable {σ : V ≃ Fin n} {q : Quad V}

lemma length_repList (hA : q.A.card = k - 1) (hB : q.B.card = k - 1) (hk : 0 < k) :
    (repList σ q).length = 2 * k := by
  unfold repList
  rw [List.length_append, List.length_cons, List.length_cons, length_sortBy, length_sortBy, hA,
    hB]
  omega

lemma rep_of_lt (hA : q.A.card = k - 1) {j : Fin (2 * k)} (hj : (j : ℕ) < k - 1) :
    rep k σ q j ∈ q.A := by
  have h1 : (j : ℕ) < (sortBy σ q.A).length := by rw [length_sortBy, hA]; exact hj
  unfold rep repList
  rw [List.getD_append _ _ _ _ h1, List.getD_eq_getElem _ _ h1]
  exact (mem_sortBy σ q.A).1 (List.getElem_mem h1)

lemma exists_rep_of_mem_A (hA : q.A.card = k - 1) {v : V} (hv : v ∈ q.A) :
    ∃ j : Fin (2 * k), (j : ℕ) < k - 1 ∧ rep k σ q j = v := by
  obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.1 ((mem_sortBy σ q.A).2 hv)
  have hi' : i < k - 1 := by
    have h := hi
    rw [length_sortBy, hA] at h
    exact h
  refine ⟨⟨i, by omega⟩, hi', ?_⟩
  unfold rep repList
  show (sortBy σ q.A ++ q.a :: q.b :: sortBy σ q.B).getD i q.a = v
  rw [List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]
  exact hiv

lemma rep_eq_a (hA : q.A.card = k - 1) {j : Fin (2 * k)} (hj : (j : ℕ) = k - 1) :
    rep k σ q j = q.a := by
  unfold rep repList
  rw [List.getD_append_right _ _ _ _ (by rw [length_sortBy, hA, hj]), length_sortBy, hA, hj,
    Nat.sub_self, List.getD_cons_zero]

lemma rep_eq_b (hA : q.A.card = k - 1) (hk : 0 < k) {j : Fin (2 * k)} (hj : (j : ℕ) = k) :
    rep k σ q j = q.b := by
  unfold rep repList
  rw [List.getD_append_right _ _ _ _ (by rw [length_sortBy, hA, hj]; omega), length_sortBy, hA,
    hj]
  have h1 : k - (k - 1) = 0 + 1 := by omega
  rw [h1, List.getD_cons_succ, List.getD_cons_zero]

lemma rep_of_gt (hA : q.A.card = k - 1) (hB : q.B.card = k - 1) (hk : 0 < k) {j : Fin (2 * k)}
    (hj : k < (j : ℕ)) : rep k σ q j ∈ q.B := by
  have hj2 := j.2
  unfold rep repList
  rw [List.getD_append_right _ _ _ _ (by rw [length_sortBy, hA]; omega), length_sortBy, hA]
  have h1 : (j : ℕ) - (k - 1) = ((j : ℕ) - (k + 1)) + 1 + 1 := by omega
  have h2 : (j : ℕ) - (k + 1) < (sortBy σ q.B).length := by rw [length_sortBy, hB]; omega
  rw [h1, List.getD_cons_succ, List.getD_cons_succ, List.getD_eq_getElem _ _ h2]
  exact (mem_sortBy σ q.B).1 (List.getElem_mem h2)

lemma exists_rep_of_mem_B (hA : q.A.card = k - 1) (hB : q.B.card = k - 1) (hk : 0 < k) {v : V}
    (hv : v ∈ q.B) : ∃ j : Fin (2 * k), k < (j : ℕ) ∧ rep k σ q j = v := by
  obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.1 ((mem_sortBy σ q.B).2 hv)
  have hi' : i < k - 1 := by
    have h := hi
    rw [length_sortBy, hB] at h
    exact h
  refine ⟨⟨i + (k + 1), by omega⟩, by show k < i + (k + 1); omega, ?_⟩
  unfold rep repList
  show (sortBy σ q.A ++ q.a :: q.b :: sortBy σ q.B).getD (i + (k + 1)) q.a = v
  rw [List.getD_append_right _ _ _ _ (by rw [length_sortBy, hA]; omega), length_sortBy, hA]
  have h1 : i + (k + 1) - (k - 1) = i + 1 + 1 := by omega
  rw [h1, List.getD_cons_succ, List.getD_cons_succ, List.getD_eq_getElem _ _ hi]
  exact hiv

lemma nodup_repList (hq : q.IsValid k 0) : (repList σ q).Nodup := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq
  have hAB : ∀ v, v ∈ q.A → v ∈ q.B → False := by
    intro v hvA hvB
    have h9 : v ∈ q.A ∩ q.B := mem_inter.2 ⟨hvA, hvB⟩
    rw [card_eq_zero.1 h8] at h9
    exact absurd h9 (notMem_empty v)
  unfold repList
  apply List.Nodup.append (nodup_sortBy σ q.A)
  · rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, nodup_sortBy σ q.B⟩
    · rw [List.mem_cons, mem_sortBy]
      rintro (h | h)
      · exact h1 h
      · exact h6 h
    · rw [mem_sortBy]
      exact h7
  · intro v hvA hv
    rw [mem_sortBy] at hvA
    rw [List.mem_cons, List.mem_cons, mem_sortBy] at hv
    rcases hv with rfl | rfl | hvB
    · exact h4 hvA
    · exact h5 hvA
    · exact hAB v hvA hvB

lemma rep_injective (hq : q.IsValid k 0) (hk : 0 < k) : Function.Injective (rep k σ q) := by
  have hlen : (repList σ q).length = 2 * k := length_repList (σ := σ) hq.2.1 hq.2.2.1 hk
  intro j j' h
  unfold rep at h
  have hj : (j : ℕ) < (repList σ q).length := by rw [hlen]; exact j.2
  have hj' : (j' : ℕ) < (repList σ q).length := by rw [hlen]; exact j'.2
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at h
  exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_repList hq)).1 h)

lemma firstHalf_rep (hq : q.IsValid k 0) (hk : 0 < k) :
    firstHalf (rep k σ q) = insert q.a q.A := by
  have hA := hq.2.1
  ext v
  rw [mem_firstHalf, mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases h : (j : ℕ) < k - 1
    · exact Or.inr (rep_of_lt hA h)
    · exact Or.inl (rep_eq_a hA (by omega))
  · rintro (rfl | hv)
    · exact ⟨⟨k - 1, by omega⟩, by show k - 1 < k; omega, rep_eq_a hA rfl⟩
    · obtain ⟨j, hj, rfl⟩ := exists_rep_of_mem_A (σ := σ) hA hv
      exact ⟨j, by omega, rfl⟩

lemma lastHalf_rep (hq : q.IsValid k 0) (hk : 0 < k) :
    lastHalf (rep k σ q) = insert q.b q.B := by
  have hA := hq.2.1
  have hB := hq.2.2.1
  ext v
  rw [mem_lastHalf, mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases h : (j : ℕ) = k
    · exact Or.inl (rep_eq_b hA hk h)
    · exact Or.inr (rep_of_gt hA hB hk (by omega))
  · rintro (rfl | hv)
    · exact ⟨⟨k, by omega⟩, le_rfl, rep_eq_b hA hk rfl⟩
    · obtain ⟨j, hj, rfl⟩ := exists_rep_of_mem_B (σ := σ) hA hB hk hv
      exact ⟨j, by omega, rfl⟩

lemma firstHalf_tau_rep (hq : q.IsValid k 0) (hk : 0 < k) :
    firstHalf (tau (rep k σ q)) = insert q.b q.A := by
  have hA := hq.2.1
  ext v
  rw [mem_firstHalf, mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases h : (j : ℕ) < k - 1
    · right
      show rep k σ q (tauIdx k j) ∈ q.A
      rw [tauIdx_of_ne (by omega) (by omega)]
      exact rep_of_lt hA h
    · left
      show rep k σ q (tauIdx k j) = q.b
      exact rep_eq_b hA hk (tauIdx_val_of_eq_pred (by omega))
  · rintro (rfl | hv)
    · refine ⟨⟨k - 1, by omega⟩, by show k - 1 < k; omega, ?_⟩
      show rep k σ q (tauIdx k _) = q.b
      exact rep_eq_b hA hk (tauIdx_val_of_eq_pred rfl)
    · obtain ⟨j, hj, rfl⟩ := exists_rep_of_mem_A (σ := σ) hA hv
      refine ⟨j, by omega, ?_⟩
      show rep k σ q (tauIdx k j) = _
      rw [tauIdx_of_ne (by omega) (by omega)]

lemma lastHalf_tau_rep (hq : q.IsValid k 0) (hk : 0 < k) :
    lastHalf (tau (rep k σ q)) = insert q.a q.B := by
  have hA := hq.2.1
  have hB := hq.2.2.1
  ext v
  rw [mem_lastHalf, mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases h : (j : ℕ) = k
    · left
      show rep k σ q (tauIdx k j) = q.a
      exact rep_eq_a hA (tauIdx_val_of_eq h)
    · right
      show rep k σ q (tauIdx k j) ∈ q.B
      rw [tauIdx_of_ne (by omega) h]
      exact rep_of_gt hA hB hk (by omega)
  · rintro (rfl | hv)
    · refine ⟨⟨k, by omega⟩, le_rfl, ?_⟩
      show rep k σ q (tauIdx k _) = q.a
      exact rep_eq_a hA (tauIdx_val_of_eq rfl)
    · obtain ⟨j, hj, rfl⟩ := exists_rep_of_mem_B (σ := σ) hA hB hk hv
      refine ⟨j, by omega, ?_⟩
      show rep k σ q (tauIdx k j) = _
      rw [tauIdx_of_ne (by omega) (by omega)]

/-- "By (2.3), we have `Q(A,a,b,A') = C(T) - C(τT)`", where
`C(T) = χ({x_1, …, x_k}) + χ({x_{k+1}, …, x_{2k}})`. -/
lemma swap_eq_halves (σ : V ≃ Fin n) (χ : Finset V → ℝ) (hq : q.IsValid k 0) (hk : 0 < k) :
    Quad.swap χ q =
      (χ (firstHalf (rep k σ q)) + χ (lastHalf (rep k σ q))) -
        (χ (firstHalf (tau (rep k σ q))) + χ (lastHalf (tau (rep k σ q)))) := by
  rw [firstHalf_rep hq hk, lastHalf_rep hq hk, firstHalf_tau_rep hq hk, lastHalf_tau_rep hq hk]
  unfold Quad.swap
  ring

end RepValid

/-! ## Equations (6.4) and (6.5) -/

/-- The number of the permutations which map a sequence of `2k` distinct vertices to a given
sequence. -/
lemma card_perm_comp_le (T' T : Fin (2 * k) → V) (hT' : Function.Injective T') :
    (univ.filter fun π : Equiv.Perm V => (fun j => π (T' j)) = T).card ≤
      (Fintype.card V - 2 * k).factorial := by
  by_cases hT : Function.Injective T
  · have h := PermCount.card_perm_tuple (∅ : Finset V) id (by simp) T' T hT' hT (by simp)
      (by simp)
    rw [card_empty, Nat.sub_zero, Fintype.card_fin] at h
    rw [← h]
    apply le_of_eq
    congr 1
    ext π
    simp only [mem_filter, mem_univ, true_and, notMem_empty, IsEmpty.forall_iff, implies_true]
    exact ⟨fun h => congrFun h, fun h => funext h⟩
  · have h : (univ.filter fun π : Equiv.Perm V => (fun j => π (T' j)) = T) = ∅ := by
      rw [filter_eq_empty_iff]
      intro π _ h
      apply hT
      rw [← h]
      exact π.injective.comp hT'
    rw [h, card_empty]
    exact Nat.zero_le _

/-- The coefficients `ζ'(T)` of equation (6.4) for the linear order `σ`: "the sum of the
coefficients of the terms with sequence `T`", where every quadruple of `𝒮_e` "yields two terms
with opposite coefficients and with sequences `T` and `τT`". -/
noncomputable def zetaOrd (k : ℕ) (S : (V ≃ Fin n) → Finset V → List (Quad V))
    (D : Finset V → ℝ) (σ : V ≃ Fin n) (T : Fin (2 * k) → V) : ℝ :=
  ∑ e ∈ powersetCard k (univ : Finset V), D e *
    ((S σ e).map fun q => (if rep k σ q = T then (1 : ℝ) else 0) -
      (if tau (rep k σ q) = T then 1 else 0)).sum

lemma sum_zetaOrd_mul (k : ℕ) (S : (V ≃ Fin n) → Finset V → List (Quad V)) (D : Finset V → ℝ)
    (σ : V ≃ Fin n) (C : (Fin (2 * k) → V) → ℝ) :
    ∑ T, zetaOrd k S D σ T * C T =
      ∑ e ∈ powersetCard k (univ : Finset V), D e *
        ((S σ e).map fun q => C (rep k σ q) - C (tau (rep k σ q))).sum := by
  unfold zetaOrd
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [mul_assoc]
  rw [← mul_sum, list_sum_indicator]

lemma zetaOrd_tau (k : ℕ) (S : (V ≃ Fin n) → Finset V → List (Quad V)) (D : Finset V → ℝ)
    (σ : V ≃ Fin n) (T : Fin (2 * k) → V) : zetaOrd k S D σ (tau T) = - zetaOrd k S D σ T := by
  unfold zetaOrd
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  rw [← mul_neg, ← list_sum_map_neg]
  congr 2
  apply List.map_congr_left
  intro q _
  have h1 : (rep k σ q = tau T) ↔ (tau (rep k σ q) = T) :=
    ⟨fun h => by rw [h, tau_tau], fun h => by rw [← h, tau_tau]⟩
  have h2 : (tau (rep k σ q) = tau T) ↔ (rep k σ q = T) :=
    ⟨fun h => by rw [← tau_tau (rep k σ q), h, tau_tau], fun h => by rw [h]⟩
  simp only [h1, h2]
  ring

/-- **Equation (6.5).**  Let `D` be a real function on the `k`-subsets of `V` with
`∑_{e ∋ v} D(e) = 0` for every vertex `v` (the first part of (6.2)) and `|D(e)| ≤ D_max`.  Then
there are coefficients `ζ(T)` with `∑_e D(e) χ(e) = ∑_T ζ(T) C(T)`, `ζ(τT) = -ζ(T)` and
`|ζ(T)| ≤ D_max · 8k \binom nk/(n)_{2k}`; moreover `ζ(T) = 0` unless `T` is a sequence of `2k`
distinct vertices.  Here `C(T) = χ({x_1, …, x_k}) + χ({x_{k+1}, …, x_{2k}})`. -/
theorem exists_zeta (hk : 2 ≤ k) (hn : 3 * k ≤ Fintype.card V) (D : Finset V → ℝ) (Dmax : ℝ)
    (hD1 : ∀ v : V, ∑ e ∈ (powersetCard k (univ : Finset V)).filter (fun e => v ∈ e), D e = 0)
    (hD2 : ∀ e ∈ powersetCard k (univ : Finset V), |D e| ≤ Dmax) :
    ∃ ζ : (Fin (2 * k) → V) → ℝ,
      (∀ T, ζ (tau T) = - ζ T) ∧
      (∀ T, ¬ Function.Injective T → ζ T = 0) ∧
      (∀ T, |ζ T| ≤ Dmax * (8 * k * (Fintype.card V).choose k) *
        (Fintype.card V - 2 * k).factorial / (Fintype.card V).factorial) ∧
      ∀ χ : Finset V → ℝ, ∑ e ∈ powersetCard k (univ : Finset V), D e * χ e =
        ∑ T, ζ T * (χ (firstHalf T) + χ (lastHalf T)) := by
  obtain ⟨S, hS1, -, hS3, hS4, hS5⟩ := Exchange.lemma_2_3_i_ii_iii (V := V) (k := k) (r := 0)
    (n := Fintype.card V) (by omega) (by omega)
  have hk0 : 0 < k := by omega
  have hlen : ∀ σ (e : Finset V), e.card = k → (S σ e).length ≤ 4 * k := hS3 rfl (by omega)
  have σ₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hfact : (0 : ℝ) < ((Fintype.card V).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  -- the numbers `D(e)` add up to `0`
  have hD0 : ∑ e ∈ powersetCard k (univ : Finset V), D e = 0 := by
    have h1 : ∑ v : V, ∑ e ∈ (powersetCard k (univ : Finset V)).filter (fun e => v ∈ e), D e =
        0 := sum_eq_zero (fun v _ => hD1 v)
    have h2 : ∑ v : V, ∑ e ∈ (powersetCard k (univ : Finset V)).filter (fun e => v ∈ e), D e =
        (k : ℝ) * ∑ e ∈ powersetCard k (univ : Finset V), D e := by
      simp only [sum_filter]
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro e he
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 2
      rw [filter_mem_eq_inter, univ_inter]
      exact mem_powersetCard_univ.1 he
    rw [h2] at h1
    rcases mul_eq_zero.1 h1 with h3 | h3
    · have h4 : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
      exact absurd h3 h4
    · exact h3
  -- equations (6.3) and (6.4) for every linear order
  have key : ∀ (σ : V ≃ Fin (Fintype.card V)) (χ : Finset V → ℝ),
      ∑ e ∈ powersetCard k (univ : Finset V), D e * χ e =
        ∑ T, zetaOrd k S D σ T * (χ (firstHalf T) + χ (lastHalf T)) := by
    intro σ χ
    obtain ⟨c, d, hcd⟩ := hS4 σ ℝ χ
    rw [sum_zetaOrd_mul k S D σ (fun T => χ (firstHalf T) + χ (lastHalf T))]
    have hmid : ∑ e ∈ powersetCard k (univ : Finset V), D e * ∑ v ∈ e, d v = 0 := by
      have h1 : ∀ e ∈ powersetCard k (univ : Finset V),
          D e * ∑ v ∈ e, d v = ∑ v : V, if v ∈ e then D e * d v else 0 := by
        intro e _
        rw [mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [sum_congr rfl h1, sum_comm]
      apply sum_eq_zero
      intro v _
      rw [← sum_filter, ← sum_mul, hD1 v, zero_mul]
    have h1 : ∀ e ∈ powersetCard k (univ : Finset V), D e * χ e =
        D e * c + D e * ∑ v ∈ e, d v +
          D e * ((S σ e).map fun q => (χ (firstHalf (rep k σ q)) + χ (lastHalf (rep k σ q))) -
            (χ (firstHalf (tau (rep k σ q))) + χ (lastHalf (tau (rep k σ q))))).sum := by
      intro e he
      have hek := mem_powersetCard_univ.1 he
      rw [hcd e hek]
      have h2 : (S σ e).map (Quad.swap χ) =
          (S σ e).map fun q => (χ (firstHalf (rep k σ q)) + χ (lastHalf (rep k σ q))) -
            (χ (firstHalf (tau (rep k σ q))) + χ (lastHalf (tau (rep k σ q)))) := by
        apply List.map_congr_left
        intro q hq
        exact swap_eq_halves σ χ (hS1 σ e hek q hq) hk0
      rw [h2]
      ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, ← sum_mul, hD0, zero_mul, hmid,
      zero_add, zero_add]
  have hDmax : 0 ≤ Dmax := by
    obtain ⟨e, he⟩ := powersetCard_nonempty.2 (show k ≤ (univ : Finset V).card by
      rw [card_univ]; omega)
    exact le_trans (abs_nonneg _) (hD2 e he)
  have hcardσ : (Fintype.card (V ≃ Fin (Fintype.card V)) : ℝ) = ((Fintype.card V).factorial : ℝ) := by
    rw [Fintype.card_equiv σ₀]
  refine ⟨fun T => (1 / ((Fintype.card V).factorial : ℝ)) *
    ∑ σ : V ≃ Fin (Fintype.card V), zetaOrd k S D σ T, ?_, ?_, ?_, ?_⟩
  · intro T
    show (1 / ((Fintype.card V).factorial : ℝ)) * ∑ σ, zetaOrd k S D σ (tau T) =
      - ((1 / ((Fintype.card V).factorial : ℝ)) * ∑ σ, zetaOrd k S D σ T)
    simp only [zetaOrd_tau]
    rw [sum_neg_distrib, mul_neg]
  · intro T hT
    show (1 / ((Fintype.card V).factorial : ℝ)) * ∑ σ, zetaOrd k S D σ T = 0
    have h1 : ∀ σ : V ≃ Fin (Fintype.card V), zetaOrd k S D σ T = 0 := by
      intro σ
      unfold zetaOrd
      apply sum_eq_zero
      intro e he
      have hek := mem_powersetCard_univ.1 he
      rw [list_sum_map_zero, mul_zero]
      intro q hq
      have hinj := rep_injective (σ := σ) (hS1 σ e hek q hq) hk0
      have h2 : rep k σ q ≠ T := fun h => hT (h ▸ hinj)
      have h3 : tau (rep k σ q) ≠ T := fun h => hT (h ▸ tau_injective hinj)
      simp only [h2, h3, ite_false, sub_zero]
    simp only [h1, sum_const_zero, mul_zero]
  · intro T
    show |(1 / ((Fintype.card V).factorial : ℝ)) * ∑ σ, zetaOrd k S D σ T| ≤ _
    -- the number of the terms with the sequence `T`
    set cnt : (V ≃ Fin (Fintype.card V)) → Finset V → ℝ := fun σ e =>
      ((S σ e).map fun q => (if rep k σ q = T then (1 : ℝ) else 0) +
        (if tau (rep k σ q) = T then 1 else 0)).sum with hcnt
    have h1 : ∀ σ : V ≃ Fin (Fintype.card V), |zetaOrd k S D σ T| ≤
        Dmax * ∑ e ∈ powersetCard k (univ : Finset V), cnt σ e := by
      intro σ
      unfold zetaOrd
      rw [mul_sum]
      refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
      intro e he
      rw [abs_mul]
      have h2 : |((S σ e).map fun q => (if rep k σ q = T then (1 : ℝ) else 0) -
          (if tau (rep k σ q) = T then 1 else 0)).sum| ≤ cnt σ e :=
        abs_list_sum_sub_le _ _ _ (fun q => by split_ifs <;> norm_num)
          (fun q => by split_ifs <;> norm_num)
      exact mul_le_mul (hD2 e he) h2 (abs_nonneg _) hDmax
    -- the expectation of the number of these terms for a uniformly random linear order
    have h2 : ∑ σ : V ≃ Fin (Fintype.card V), ∑ e ∈ powersetCard k (univ : Finset V), cnt σ e ≤
        ((Fintype.card V).choose k : ℝ) * ((4 * k : ℕ) : ℝ) *
          (2 * ((Fintype.card V - 2 * k).factorial : ℝ)) := by
      -- every linear order is the image of `σ₀` under a permutation
      let E : Equiv.Perm V ≃ (V ≃ Fin (Fintype.card V)) :=
        { toFun := fun π => π.symm.trans σ₀
          invFun := fun σ => (σ.trans σ₀.symm).symm
          left_inv := fun π => by
            ext v
            simp
          right_inv := fun σ => by
            ext v
            simp }
      have h3 : ∑ σ : V ≃ Fin (Fintype.card V),
            ∑ e ∈ powersetCard k (univ : Finset V), cnt σ e =
          ∑ π : Equiv.Perm V, ∑ e ∈ powersetCard k (univ : Finset V),
            cnt (π.symm.trans σ₀) (e.map π.toEmbedding) := by
        rw [← Fintype.sum_equiv E (fun π => ∑ e ∈ powersetCard k (univ : Finset V),
          cnt (π.symm.trans σ₀) e) (fun σ => ∑ e ∈ powersetCard k (univ : Finset V), cnt σ e)
          (fun π => rfl)]
        apply sum_congr rfl
        intro π _
        symm
        exact Finset.sum_equiv (Equiv.finsetCongr π)
          (fun e => by
            rw [mem_powersetCard_univ, mem_powersetCard_univ]
            show e.card = k ↔ (e.map π.toEmbedding).card = k
            rw [card_map])
          (fun e _ => rfl)
      have h4 : ∀ (π : Equiv.Perm V) (e : Finset V),
          cnt (π.symm.trans σ₀) (e.map π.toEmbedding) =
            ((S σ₀ e).map fun q => (if (fun j => π (rep k σ₀ q j)) = T then (1 : ℝ) else 0) +
              (if (fun j => π (rep k σ₀ q j)) = tau T then 1 else 0)).sum := by
        intro π e
        rw [hcnt]
        show ((S (π.symm.trans σ₀) (e.map π.toEmbedding)).map _).sum = _
        rw [hS5 σ₀ π e, List.map_map]
        congr 1
        apply List.map_congr_left
        intro q _
        show (if rep k (π.symm.trans σ₀) (q.map π.toEmbedding) = T then (1 : ℝ) else 0) +
          (if tau (rep k (π.symm.trans σ₀) (q.map π.toEmbedding)) = T then 1 else 0) = _
        rw [rep_map]
        have h5 : (tau (fun j => π (rep k σ₀ q j)) = T) ↔ ((fun j => π (rep k σ₀ q j)) = tau T) :=
          tau_eq_iff
        simp only [h5]
      rw [h3]
      simp only [h4]
      rw [sum_comm]
      have h6 : ∀ e ∈ powersetCard k (univ : Finset V),
          ∑ π : Equiv.Perm V, ((S σ₀ e).map fun q =>
            (if (fun j => π (rep k σ₀ q j)) = T then (1 : ℝ) else 0) +
              (if (fun j => π (rep k σ₀ q j)) = tau T then 1 else 0)).sum ≤
            ((4 * k : ℕ) : ℝ) * (2 * ((Fintype.card V - 2 * k).factorial : ℝ)) := by
        intro e he
        have hek := mem_powersetCard_univ.1 he
        rw [sum_list_sum_comm univ (S σ₀ e) (fun (π : Equiv.Perm V) q =>
          (if (fun j => π (rep k σ₀ q j)) = T then (1 : ℝ) else 0) +
            (if (fun j => π (rep k σ₀ q j)) = tau T then 1 else 0))]
        refine le_trans (list_sum_le_length_mul _ _
          (2 * ((Fintype.card V - 2 * k).factorial : ℝ)) ?_) ?_
        · intro q hq
          have hinj := rep_injective (σ := σ₀) (hS1 σ₀ e hek q hq) hk0
          rw [sum_add_distrib, ← card_filter_cast, ← card_filter_cast]
          have h7 : ((univ.filter fun π : Equiv.Perm V =>
              (fun j => π (rep k σ₀ q j)) = T).card : ℝ) ≤
              ((Fintype.card V - 2 * k).factorial : ℝ) := by
            exact_mod_cast card_perm_comp_le (rep k σ₀ q) T hinj
          have h8 : ((univ.filter fun π : Equiv.Perm V =>
              (fun j => π (rep k σ₀ q j)) = tau T).card : ℝ) ≤
              ((Fintype.card V - 2 * k).factorial : ℝ) := by
            exact_mod_cast card_perm_comp_le (rep k σ₀ q) (tau T) hinj
          linarith
        · apply mul_le_mul_of_nonneg_right
          · exact_mod_cast hlen σ₀ e hek
          · positivity
      refine le_trans (sum_le_sum h6) ?_
      rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
      apply le_of_eq
      ring
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((Fintype.card V).factorial : ℝ))]
    have h3 : |∑ σ : V ≃ Fin (Fintype.card V), zetaOrd k S D σ T| ≤
        Dmax * (((Fintype.card V).choose k : ℝ) * ((4 * k : ℕ) : ℝ) *
          (2 * ((Fintype.card V - 2 * k).factorial : ℝ))) := by
      refine le_trans (abs_sum_le_sum_abs _ _) ?_
      refine le_trans (sum_le_sum (fun σ _ => h1 σ)) ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left h2 hDmax
    have h4 : 1 / ((Fintype.card V).factorial : ℝ) *
        |∑ σ : V ≃ Fin (Fintype.card V), zetaOrd k S D σ T| ≤
        1 / ((Fintype.card V).factorial : ℝ) * (Dmax * (((Fintype.card V).choose k : ℝ) *
          ((4 * k : ℕ) : ℝ) * (2 * ((Fintype.card V - 2 * k).factorial : ℝ)))) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    refine le_trans h4 (le_of_eq ?_)
    push_cast
    field_simp
    ring
  · intro χ
    show _ = ∑ T, (1 / ((Fintype.card V).factorial : ℝ)) *
      (∑ σ : V ≃ Fin (Fintype.card V), zetaOrd k S D σ T) * (χ (firstHalf T) + χ (lastHalf T))
    have h1 : ∑ T, (1 / ((Fintype.card V).factorial : ℝ)) *
        (∑ σ : V ≃ Fin (Fintype.card V), zetaOrd k S D σ T) *
          (χ (firstHalf T) + χ (lastHalf T)) =
        (1 / ((Fintype.card V).factorial : ℝ)) * ∑ σ : V ≃ Fin (Fintype.card V),
          ∑ T, zetaOrd k S D σ T * (χ (firstHalf T) + χ (lastHalf T)) := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro T _
      rw [mul_assoc, sum_mul]
    rw [h1]
    simp only [← key]
    rw [sum_const, card_univ, nsmul_eq_mul, hcardσ]
    field_simp

end TCF.Section6
