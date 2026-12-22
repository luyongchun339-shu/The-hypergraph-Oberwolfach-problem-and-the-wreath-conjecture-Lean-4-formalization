/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section4Assign.lean`: Section 4 of the paper, "Proof of Lemma 3.1" — the random
assignment.

"We next choose the host at random and pack all the cycles that are not reserved.  Let
`V_* = V` and `B_* = M - B`, and let `B_j = B/T` for `j ∈ Z_T`, so that the index `*` stands for
the rows that are not chosen.  Independently for each `k`-subset `e` of `V`, we assign `e` to at
most one index `j ∈ Z_T ∪ {*}` with `e ⊆ V_j`, where each such index is taken with probability
`p_j = (1 + ξ) B_j w_{|V_j|}` …  Let `R` be the set of `k`-subsets of `V` which are assigned to
no index.  …  In the random host, the edges of colour `P` are those on the members of `R`.  …
For every index `j`, the edges of `H` which are assigned to `j` form a random subgraph of the
subgraph of `H` induced by `V_j`, in which every edge is retained with probability `p_j`."

The indices are the elements of `Option (ZMod T)` (`none` is the index `*`), and the assignment
of a `k`-subset is an element of `Option (Option (ZMod T))` (`none`: assigned to no index).  The
random assignment is a random element `ω` of the sample space `FunΩ (Finset V) _` of
`FinProb.lean`, in which the assignments of different sets are independent (`asgDist`); `pS` is
the probability `p_*` and `pL` is the common value of the probabilities `p_j`, `j ∈ Z_T`.

* `isRandomSubgraph_XS`, `isRandomSubgraph_XL`: the edges of `H` which are assigned to an index
  form a random subgraph in the sense of Lemma 2.1 (`IsRandomSubgraph`).  For `j ∈ Z_T`, the
  subgraph of `H` induced by `V_j` is regarded as a `k`-graph on the vertex set
  `{v // v ∉ I j}` (`GL`).
* `isRandomSelection_sel4`: the sets which are assigned to no index form a random selection in
  the sense of Lemma 2.2 (`IsRandomSelection`), and the random host is described by
  `mem_randomHost`.
-/
module

public import TightCycleFactors.Section4Conditions
public import TightCycleFactors.Section2Statements

@[expose] public section

set_option linter.unusedSectionVars false

open Finset MeasureTheory

namespace TCF.Section4

open Design FinProb

variable {V : Type} [Fintype V] [DecidableEq V] {k b m T : ℕ} [NeZero b] [NeZero T]

/-! ## The distribution of the assignment -/

/-- The probability that the `k`-subset `e` of `V` is assigned to the index `i`: "we assign `e`
to at most one index `j ∈ Z_T ∪ {*}` with `e ⊆ V_j`, where each such index is taken with
probability `p_j`".  (Sets which are not `k`-subsets are assigned to no index.) -/
def asgP (k : ℕ) (I : ZMod T → Finset V) (pS pL : ℝ) (e : Finset V) (i : Option (ZMod T)) : ℝ :=
  if e.card = k then Option.elim i pS (fun j => if Disjoint e (I j) then pL else 0) else 0

lemma asgP_none (I : ZMod T → Finset V) (pS pL : ℝ) (e : Finset V) (he : e.card = k) :
    asgP k I pS pL e none = pS := by
  unfold asgP
  rw [ite_eq_left he]
  rfl

lemma asgP_some (I : ZMod T → Finset V) (pS pL : ℝ) (e : Finset V) (he : e.card = k)
    (j : ZMod T) : asgP k I pS pL e (some j) = if Disjoint e (I j) then pL else 0 := by
  unfold asgP
  rw [ite_eq_left he]
  rfl

lemma asgP_nonneg {I : ZMod T → Finset V} {pS pL : ℝ} (hpS : 0 ≤ pS) (hpL : 0 ≤ pL)
    (e : Finset V) (i : Option (ZMod T)) : 0 ≤ asgP k I pS pL e i := by
  by_cases he : e.card = k
  · cases i with
    | none =>
      rw [asgP_none I pS pL e he]
      exact hpS
    | some j =>
      rw [asgP_some I pS pL e he j]
      split_ifs
      · exact hpL
      · exact le_rfl
  · unfold asgP
    rw [ite_eq_right he]

/-- "the probabilities of the indices `j` with `e ⊆ V_j` sum to" `p_* + a'_e p_j`. -/
lemma sum_asgP (I : ZMod T → Finset V) (pS pL : ℝ) (e : Finset V) (he : e.card = k) :
    ∑ i, asgP k I pS pL e i =
      pS + ((univ.filter fun j : ZMod T => Disjoint e (I j)).card : ℝ) * pL := by
  rw [Fintype.sum_option, asgP_none I pS pL e he,
    sum_congr rfl (fun j _ => asgP_some I pS pL e he j), sum_ite, sum_const_zero, add_zero,
    sum_const, nsmul_eq_mul]

lemma sum_asgP_of_ne (I : ZMod T → Finset V) (pS pL : ℝ) (e : Finset V) (he : e.card ≠ k) :
    ∑ i, asgP k I pS pL e i = 0 := by
  apply sum_eq_zero
  intro i _
  unfold asgP
  rw [ite_eq_right he]

/-- The distribution of the assignment of the set `e`.  "Since `W(e) = Ω(1)`, this sum is less
than `1` when `n` is large, so the random assignment is well defined" — this is the hypothesis
`hsum`. -/
noncomputable def asgDist (k : ℕ) (I : ZMod T → Finset V) (pS pL : ℝ) (hpS : 0 ≤ pS)
    (hpL : 0 ≤ pL)
    (hsum : ∀ e : Finset V, e.card = k →
      pS + ((univ.filter fun j : ZMod T => Disjoint e (I j)).card : ℝ) * pL ≤ 1)
    (e : Finset V) : PDist (Option (Option (ZMod T))) :=
  PDist.ofSub (asgP k I pS pL e) (asgP_nonneg hpS hpL e) (by
    by_cases he : e.card = k
    · rw [sum_asgP I pS pL e he]
      exact hsum e he
    · rw [sum_asgP_of_ne I pS pL e he]
      exact zero_le_one)

/-- "`e` belongs to `R` with probability" `1 - (p_* + a'_e p_j)`. -/
lemma asgDist_none (I : ZMod T → Finset V) (pS pL : ℝ) (hpS : 0 ≤ pS) (hpL : 0 ≤ pL)
    (hsum : ∀ e : Finset V, e.card = k →
      pS + ((univ.filter fun j : ZMod T => Disjoint e (I j)).card : ℝ) * pL ≤ 1)
    (e : Finset V) (he : e.card = k) :
    (asgDist k I pS pL hpS hpL hsum e).p none =
      1 - (pS + ((univ.filter fun j : ZMod T => Disjoint e (I j)).card : ℝ) * pL) := by
  show 1 - ∑ i, asgP k I pS pL e i = _
  rw [sum_asgP I pS pL e he]

/-! ## The sets assigned to a given index form a random subgraph -/

/-- For independent assignments `ω e`, if every member of `G` is assigned to the index `i₀`
with probability `ρ`, then the members of `G` which are assigned to `i₀` form a random subset of
`G` in which every member is retained independently with probability `ρ`. -/
lemma prob_value_eq {X : Type} [Fintype X] [DecidableEq X]
    (q : Finset V → PDist X) (i₀ : X) (ρ : ℝ) (G A : Finset (Finset V)) (hAG : A ⊆ G)
    (hρ : ∀ e ∈ G, (q e).p i₀ = ρ) :
    μ q {ω : FunΩ (Finset V) X | G.filter (fun e => ω e = i₀) = A} =
      ENNReal.ofReal (ρ ^ A.card * (1 - ρ) ^ (G.card - A.card)) := by
  classical
  have hset : {ω : FunΩ (Finset V) X | G.filter (fun e => ω e = i₀) = A} =
      {ω | ∀ e, (e ∈ A → ω e = i₀) ∧ (e ∈ G → e ∉ A → ω e ≠ i₀)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h e
      constructor
      · intro he
        rw [← h, mem_filter] at he
        exact he.2
      · intro heG heA hω
        apply heA
        rw [← h, mem_filter]
        exact ⟨heG, hω⟩
    · intro h
      ext e
      rw [mem_filter]
      constructor
      · rintro ⟨heG, hω⟩
        by_contra heA
        exact (h e).2 heG heA hω
      · intro heA
        exact ⟨hAG heA, (h e).1 heA⟩
  rw [hset, μ_box q (fun e x => (e ∈ A → x = i₀) ∧ (e ∈ G → e ∉ A → x ≠ i₀))]
  congr 1
  have hfac : ∀ e : Finset V, ∑ x ∈ univ.filter (fun x : X =>
      (e ∈ A → x = i₀) ∧ (e ∈ G → e ∉ A → x ≠ i₀)), (q e).p x =
      (if e ∈ A then ρ else 1) * (if e ∈ G \ A then 1 - ρ else 1) := by
    intro e
    by_cases heA : e ∈ A
    · have h1 : (univ.filter fun x : X =>
          (e ∈ A → x = i₀) ∧ (e ∈ G → e ∉ A → x ≠ i₀)) = {i₀} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h
          exact h.1 heA
        · intro h
          exact ⟨fun _ => h, fun _ h2 => absurd heA h2⟩
      rw [h1, sum_singleton, ite_eq_left heA, ite_eq_right (fun h => (mem_sdiff.1 h).2 heA),
        mul_one, hρ e (hAG heA)]
    · by_cases heG : e ∈ G
      · have h1 : (univ.filter fun x : X =>
            (e ∈ A → x = i₀) ∧ (e ∈ G → e ∉ A → x ≠ i₀)) = univ.erase i₀ := by
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
          constructor
          · intro h
            exact h.2 heG heA
          · intro h
            exact ⟨fun h2 => absurd h2 heA, fun _ _ => h⟩
        rw [h1, sum_erase_eq_sub (mem_univ _), (q e).sum_one, hρ e heG, ite_eq_right heA,
          ite_eq_left (mem_sdiff.2 ⟨heG, heA⟩), one_mul]
      · have h1 : (univ.filter fun x : X =>
            (e ∈ A → x = i₀) ∧ (e ∈ G → e ∉ A → x ≠ i₀)) = univ := by
          apply filter_true_of_mem
          intro x _
          exact ⟨fun h2 => absurd h2 heA, fun h2 => absurd h2 heG⟩
        rw [h1, (q e).sum_one, ite_eq_right heA,
          ite_eq_right (fun h => heG (mem_sdiff.1 h).1), mul_one]
  rw [prod_congr rfl (fun e _ => hfac e), prod_mul_distrib, prod_ite_mem, prod_ite_mem,
    univ_inter, univ_inter, prod_const, prod_const, card_sdiff_of_subset hAG]

/-- Version for an optional assignment. -/
lemma prob_assigned_eq {X : Type} [Fintype X] [DecidableEq X]
    (q : Finset V → PDist (Option X)) (i₀ : X) (ρ : ℝ) (G A : Finset (Finset V)) (hAG : A ⊆ G)
    (hρ : ∀ e ∈ G, (q e).p (some i₀) = ρ) :
    μ q {ω : FunΩ (Finset V) (Option X) | G.filter (fun e => ω e = some i₀) = A} =
      ENNReal.ofReal (ρ ^ A.card * (1 - ρ) ^ (G.card - A.card)) :=
  prob_value_eq q (some i₀) ρ G A hAG hρ

/-- The edges of `H` which are assigned to the index `*`. -/
def XS (H : Finset (Finset V)) (ω : FunΩ (Finset V) (Option (Option (ZMod T)))) :
    Finset (Finset V) :=
  H.filter fun e => ω e = some none

/-- "the subgraph of `H` induced by `V_j`", as a `k`-graph on the vertex set `V_j = V ∖ I_j`
(the type `{v // v ∉ I j}`). -/
def GL (H : Finset (Finset V)) (I : ZMod T → Finset V) (j : ZMod T) :
    Finset (Finset {v // v ∉ I j}) :=
  univ.filter fun e => e.map (Function.Embedding.subtype _) ∈ H

/-- The edges of the subgraph of `H` induced by `V_j` which are assigned to the index
`j ∈ Z_T`. -/
def XL (H : Finset (Finset V)) (I : ZMod T → Finset V) (j : ZMod T)
    (ω : FunΩ (Finset V) (Option (Option (ZMod T)))) : Finset (Finset {v // v ∉ I j}) :=
  (GL H I j).filter fun e => ω (e.map (Function.Embedding.subtype _)) = some (some j)

lemma disjoint_map_subtype (I : Finset V) (e₀ : Finset {v // v ∉ I}) :
    Disjoint (e₀.map (Function.Embedding.subtype _)) I := by
  rw [disjoint_left]
  intro v hv hvI
  obtain ⟨w, -, rfl⟩ := mem_map.1 hv
  exact w.2 hvI

/-- "For every index `j`, the edges of `H` which are assigned to `j` form a random subgraph of
the subgraph of `H` induced by `V_j`, in which every edge is retained with probability `p_j`"
— for the index `*`. -/
theorem isRandomSubgraph_XS {H : Finset (Finset V)} (hH : IsKGraph k H)
    (I : ZMod T → Finset V) (pS pL : ℝ) (hpS : 0 ≤ pS) (hpL : 0 ≤ pL)
    (hsum : ∀ e : Finset V, e.card = k →
      pS + ((univ.filter fun j : ZMod T => Disjoint e (I j)).card : ℝ) * pL ≤ 1) :
    @IsRandomSubgraph (FunΩ (Finset V) (Option (Option (ZMod T)))) ⊤
      (μ (asgDist k I pS pL hpS hpL hsum)) _ H pS (XS H) := by
  intro A
  refine ⟨MeasurableSpace.measurableSet_top, ?_⟩
  intro hA
  refine prob_assigned_eq _ none pS H A hA ?_
  intro e he
  exact asgP_none I pS pL e (hH e he)

/-- "For every index `j`, the edges of `H` which are assigned to `j` form a random subgraph of
the subgraph of `H` induced by `V_j`, in which every edge is retained with probability `p_j`"
— for the indices `j ∈ Z_T`. -/
theorem isRandomSubgraph_XL {H : Finset (Finset V)} (hH : IsKGraph k H)
    (I : ZMod T → Finset V) (pS pL : ℝ) (hpS : 0 ≤ pS) (hpL : 0 ≤ pL)
    (hsum : ∀ e : Finset V, e.card = k →
      pS + ((univ.filter fun j : ZMod T => Disjoint e (I j)).card : ℝ) * pL ≤ 1)
    (j : ZMod T) :
    @IsRandomSubgraph (FunΩ (Finset V) (Option (Option (ZMod T)))) ⊤
      (μ (asgDist k I pS pL hpS hpL hsum)) _ (GL H I j) pL (XL H I j) := by
  classical
  intro A
  refine ⟨MeasurableSpace.measurableSet_top, ?_⟩
  intro hA
  set φ : Finset {v // v ∉ I j} → Finset V := Finset.map (Function.Embedding.subtype _) with hφ
  have hφinj : Function.Injective φ := map_injective _
  have hset : {ω : FunΩ (Finset V) (Option (Option (ZMod T))) | XL H I j ω = A} =
      {ω | ((GL H I j).image φ).filter (fun e => ω e = some (some j)) = A.image φ} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [filter_image]
    constructor
    · intro h
      rw [← h]
      rfl
    · intro h
      exact image_injective hφinj h
  rw [hset, prob_assigned_eq _ (some j) pL ((GL H I j).image φ) (A.image φ)
    (image_subset_image hA) ?_, card_image_of_injective _ hφinj,
    card_image_of_injective _ hφinj]
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := mem_image.1 he
  have h1 : (φ e₀).card = k := hH _ (mem_filter.1 he₀).2
  show asgP k I pS pL (φ e₀) (some j) = pL
  rw [asgP_some I pS pL _ h1 j, ite_eq_left (disjoint_map_subtype (I j) e₀)]

/-! ## The sets assigned to no index form a random selection -/

/-- The random selection: "In the random host, the edges of colour `P` are those on the members
of `R`", where `R` is "the set of `k`-subsets of `V` which are assigned to no index". -/
def sel4 (ω : FunΩ (Finset V) (Option (Option (ZMod T)))) (e' : Finset (U4 V k m)) :
    Option ((T4 k b).CEdge (U4 V k m)) :=
  if ω (unInl e') = none then some (e', false) else none

lemma map_unInl {e' : Finset (U4 V k m)}
    (h : e' ⊆ univ.map Function.Embedding.inl) :
    (unInl e').map Function.Embedding.inl = e' := by
  ext w
  rw [mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_filter.1 hv).2
  · intro hw
    obtain ⟨v, -, rfl⟩ := mem_map.1 (h hw)
    exact ⟨v, mem_filter.2 ⟨mem_univ _, hw⟩, rfl⟩

/-- "Every `k`-subset of `V` has a single encoding, namely the edge of colour `P` on it." -/
lemma encodings_map (hk : 2 ≤ k) (hkb : k ≤ b) (hbn : b ≤ Fintype.card V) (hm : 0 < m)
    (e : Finset V) (he : e.card = k) :
    (T4 k b).encodings (cl4 V k b m) (fun f => f.1) (e.map Function.Embedding.inl) =
      {pE k b m e} := by
  ext f
  unfold TemplateSystem.encodings
  rw [mem_filter' _, mem_singleton]
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact Prod.ext h2 h1
  · rintro rfl
    exact ⟨mem_univ _, possible_pE hk hkb hbn hm e he, rfl, rfl⟩

/-- "Independently for each `k`-subset of `V`, we select at most one of its encodings": the
`k`-subsets of `V` which are assigned to no index form a random selection in the sense of
Lemma 2.2, in which the edge of colour `P` on `e` is selected with the probability that `e` is
assigned to no index. -/
theorem isRandomSelection_sel4 (hk : 2 ≤ k) (hkb : k ≤ b) (hbn : b ≤ Fintype.card V)
    (hm : 0 < m) (q : Finset V → PDist (Option (Option (ZMod T)))) :
    @TemplateSystem.IsRandomSelection k (T4 k b) (U4 V k m) _ _ (cl4 V k b m)
      (univ.map Function.Embedding.inl) (fun f => f.1) (fun f => (q (unInl f.1)).p none)
      (FunΩ (Finset V) (Option (Option (ZMod T)))) ⊤ (μ q) sel4 := by
  classical
  intro s
  refine ⟨MeasurableSpace.measurableSet_top, ?_⟩
  have hset : {ω : FunΩ (Finset V) (Option (Option (ZMod T))) |
      ∀ e' ∈ powersetCard k (univ.map Function.Embedding.inl : Finset (U4 V k m)),
        sel4 (k := k) (b := b) ω e' = s e'} =
      {ω | ∀ e : Finset V, e.card = k →
        (if ω e = none then some (pE k b m e) else none) =
          s (e.map Function.Embedding.inl)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h e he
      have h1 := h (e.map Function.Embedding.inl)
        (mem_powersetCard.2 ⟨map_subset_map.2 (subset_univ e), by rw [card_map, he]⟩)
      unfold sel4 at h1
      rw [unInl_map] at h1
      exact h1
    · intro h e' he'
      obtain ⟨h1, h2⟩ := mem_powersetCard.1 he'
      have h3 := map_unInl h1
      have h4 : (unInl e').card = k := by
        have h5 := congrArg Finset.card h3
        rw [card_map] at h5
        omega
      have h5 := h (unInl e') h4
      have h6 : pE k b m (unInl e') = (e', false) := by
        unfold pE
        rw [h3]
      rw [h3, h6] at h5
      exact h5
  rw [hset, μ_box q (fun e x => e.card = k →
    (if x = none then some (pE k b m e) else none) = s (e.map Function.Embedding.inl))]
  congr 1
  have hfac : ∀ e : Finset V, ∑ x ∈ univ.filter (fun x : Option (Option (ZMod T)) =>
      e.card = k → (if x = none then some (pE k b m e) else none) =
        s (e.map Function.Embedding.inl)), (q e).p x =
      if e.card = k then (T4 k b).selProb (cl4 V k b m) (fun f => f.1)
        (fun f => (q (unInl f.1)).p none) (e.map Function.Embedding.inl)
        (s (e.map Function.Embedding.inl)) else 1 := by
    intro e
    by_cases he : e.card = k
    · rw [ite_eq_left he]
      have henc := encodings_map (b := b) (m := m) hk hkb hbn hm e he
      have hπ : (q (unInl (pE k b m e).1)).p none = (q e).p none := by
        show (q (unInl (e.map Function.Embedding.inl))).p none = _
        rw [unInl_map]
      rcases hs : s (e.map Function.Embedding.inl) with _ | f
      · -- no encoding is selected
        have h1 : ∀ inst : DecidablePred fun x : Option (Option (ZMod T)) => e.card = k →
            (if x = none then some (pE k b m e) else none) = none,
            @Finset.filter _ _ inst univ = univ.erase none := by
          intro inst
          ext x
          rw [mem_filter' inst]
          cases x <;> simp [he]
        rw [h1, sum_erase_eq_sub (mem_univ _), (q e).sum_one]
        simp only [TemplateSystem.selProb]
        rw [henc, sum_singleton, hπ]
      · by_cases hf : f = pE k b m e
        · have h1 : ∀ inst : DecidablePred fun x : Option (Option (ZMod T)) => e.card = k →
              (if x = none then some (pE k b m e) else none) = some f,
              @Finset.filter _ _ inst univ = {none} := by
            intro inst
            ext x
            rw [mem_filter' inst]
            cases x <;> simp [he, hf]
          rw [h1, sum_singleton]
          simp only [TemplateSystem.selProb]
          rw [henc, ite_eq_left (mem_singleton.2 hf), hf, hπ]
        · have h1 : ∀ inst : DecidablePred fun x : Option (Option (ZMod T)) => e.card = k →
              (if x = none then some (pE k b m e) else none) = some f,
              @Finset.filter _ _ inst univ = ∅ := by
            intro inst
            ext x
            rw [mem_filter' inst]
            cases x <;> simp [he, Ne.symm hf]
          rw [h1, sum_empty]
          simp only [TemplateSystem.selProb]
          rw [henc, ite_eq_right (fun h => hf (mem_singleton.1 h))]
    · rw [ite_eq_right he]
      have h1 : (univ.filter fun x : Option (Option (ZMod T)) => e.card = k →
          (if x = none then some (pE k b m e) else none) =
            s (e.map Function.Embedding.inl)) = univ := by
        apply filter_true_of_mem
        intro x _ h2
        exact absurd h2 he
      rw [h1, (q e).sum_one]
  rw [prod_congr rfl (fun e _ => hfac e), ← prod_filter]
  apply prod_nbij' (fun e => e.map Function.Embedding.inl) unInl
  · intro e he
    rw [mem_filter] at he
    exact mem_powersetCard.2 ⟨map_subset_map.2 (subset_univ e), by rw [card_map, he.2]⟩
  · intro e' he'
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 he'
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have h5 := congrArg Finset.card (map_unInl h1)
    rw [card_map] at h5
    omega
  · intro e _
    exact unInl_map e
  · intro e' he'
    exact map_unInl (mem_powersetCard.1 he').1
  · intro e _
    rfl

/-- The random host: "the fixed edges of auxiliary colours and … all selected encodings", that
is, the edges of colour `X` of the host and the edges of colour `P` on the `k`-subsets of `V`
which are assigned to no index. -/
lemma mem_randomHost (hk : 2 ≤ k) (hkb : k ≤ b) (hbn : b ≤ Fintype.card V) (hm : 0 < m)
    (IR : (Fin (k - 1) → Fin m) → Finset V)
    (ω : FunΩ (Finset V) (Option (Option (ZMod T)))) (f : (T4 k b).CEdge (U4 V k m)) :
    f ∈ (T4 k b).randomHost (cl4 V k b m) (host4 b IR ∅) (fun f => f.1) (sel4 ω) ↔
      f ∈ host4 b IR ∅ ∨ ∃ e : Finset V, e.card = k ∧ ω e = none ∧ f = pE k b m e := by
  unfold TemplateSystem.randomHost
  rw [mem_union, mem_filter' _]
  constructor
  · rintro (h | ⟨-, hposs, hcol, hsel⟩)
    · exact Or.inl h
    · obtain ⟨e, he, rfl⟩ := possible_false hk hkb hposs hcol
      refine Or.inr ⟨e, he, ?_, rfl⟩
      have h1 : sel4 (k := k) (b := b) ω (e.map Function.Embedding.inl) =
          some (pE k b m e) := hsel
      unfold sel4 at h1
      rw [unInl_map] at h1
      by_contra hne
      rw [ite_eq_right hne] at h1
      cases h1
  · rintro (h | ⟨e, he, hω, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨mem_univ _, possible_pE hk hkb hbn hm e he, rfl, ?_⟩
      show sel4 (k := k) (b := b) ω (e.map Function.Embedding.inl) = some (pE k b m e)
      unfold sel4
      rw [unInl_map, ite_eq_left hω]
      rfl

end TCF.Section4
