/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Lemmas.lean`: elementary facts about degrees, complete `k`-graphs, tight cycles and
tight cycle factors that are used (mostly without comment) throughout the paper, e.g.

* "every factor on `n` vertices has `n` edges" and "every factor is `k`-regular";
* "a set of `k-1` vertices lies in at most `k` edges of a factor";
* equation (2.1): `δ_{k-1}(H) + Δ_{k-1}(\overline H) = n - k + 1`;
* equation (1.1): `M₀ = \frac1n\binom nk = \frac1k\binom{n-1}{k-1}`.
-/
module

public import TightCycleFactors.Basic

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF

variable {V : Type*} [DecidableEq V]

/-! ## Degrees -/

lemma degree_mono {H H' : Finset (Finset V)} (h : H ⊆ H') (S : Finset V) :
    degree H S ≤ degree H' S :=
  card_le_card (filter_subset_filter _ h)

lemma degree_anti (H : Finset (Finset V)) {S T : Finset V} (h : S ⊆ T) :
    degree H T ≤ degree H S := by
  apply card_le_card
  intro e he
  rw [mem_filter] at he ⊢
  exact ⟨he.1, h.trans he.2⟩

lemma degree_sdiff {H H' : Finset (Finset V)} (h : H' ⊆ H) (S : Finset V) :
    degree (H \ H') S = degree H S - degree H' S := by
  unfold degree
  have : (H \ H').filter (fun e => S ⊆ e) =
      H.filter (fun e => S ⊆ e) \ H'.filter (fun e => S ⊆ e) := by
    ext e
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [this, card_sdiff_of_subset (filter_subset_filter _ h)]

lemma degree_biUnion {ι : Type*} (I : Finset ι) (P : ι → Finset (Finset V))
    (hP : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (P i) (P j)) (S : Finset V) :
    degree (I.biUnion P) S = ∑ i ∈ I, degree (P i) S := by
  unfold degree
  rw [filter_biUnion, card_biUnion]
  intro i hi j hj hij
  exact disjoint_filter_filter (hP i hi j hj hij)

lemma degree_empty (S : Finset V) : degree (∅ : Finset (Finset V)) S = 0 := by
  simp [degree]

lemma degree_image_map {W : Type*} [DecidableEq W] (φ : V ≃ W) (G : Finset (Finset V))
    (S : Finset V) :
    degree (G.image (Finset.map φ.toEmbedding)) (S.map φ.toEmbedding) = degree G S := by
  unfold degree
  rw [← card_image_of_injective (G.filter fun e => S ⊆ e) (Finset.map_injective φ.toEmbedding)]
  congr 1
  ext e
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨e', he', rfl⟩, hS⟩
    exact ⟨e', ⟨he', Finset.map_subset_map.1 hS⟩, rfl⟩
  · rintro ⟨e', ⟨he', hS⟩, rfl⟩
    exact ⟨⟨e', he', rfl⟩, Finset.map_subset_map.2 hS⟩

lemma degree_image_map' {W : Type*} [DecidableEq W] (φ : V ≃ W) (G : Finset (Finset V))
    (T : Finset W) :
    degree (G.image (Finset.map φ.toEmbedding)) T = degree G (T.map φ.symm.toEmbedding) := by
  have hT : T = (T.map φ.symm.toEmbedding).map φ.toEmbedding := by
    ext w
    simp
  conv_lhs => rw [hT]
  exact degree_image_map φ G _

lemma degree_image_map_singleton {W : Type*} [DecidableEq W] (φ : V ≃ W)
    (G : Finset (Finset V)) (w : W) :
    degree (G.image (Finset.map φ.toEmbedding)) {w} = degree G {φ.symm w} := by
  rw [degree_image_map', Finset.map_singleton]
  rfl

/-! ## `k`-graphs -/

lemma isKGraph_completeKGraph [Fintype V] (k : ℕ) : IsKGraph k (completeKGraph k V) := by
  intro e he
  exact (mem_powersetCard.1 he).2

lemma IsKGraph.subset_complete [Fintype V] {k : ℕ} {H : Finset (Finset V)} (hH : IsKGraph k H) :
    H ⊆ completeKGraph k V := by
  intro e he
  exact mem_powersetCard.2 ⟨subset_univ e, hH e he⟩

lemma mem_completeKGraph [Fintype V] {k : ℕ} {e : Finset V} :
    e ∈ completeKGraph k V ↔ e.card = k := by
  simp [completeKGraph, mem_powersetCard]

lemma IsKGraph.mono {k : ℕ} {H H' : Finset (Finset V)} (hH : IsKGraph k H) (h : H' ⊆ H) :
    IsKGraph k H' :=
  fun e he => hH e (h he)

lemma IsKGraph.image_map {W : Type*} [DecidableEq W] {k : ℕ} {H : Finset (Finset V)}
    (hH : IsKGraph k H) (φ : V ≃ W) : IsKGraph k (H.image (Finset.map φ.toEmbedding)) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_image.1 he
  rw [card_map]
  exact hH e' he'

lemma isKGraph_biUnion {ι : Type*} {k : ℕ} (I : Finset ι) (P : ι → Finset (Finset V))
    (hP : ∀ i ∈ I, IsKGraph k (P i)) : IsKGraph k (I.biUnion P) := by
  intro e he
  obtain ⟨i, hi, hei⟩ := mem_biUnion.1 he
  exact hP i hi e hei

/-- The degree of a set `S` with `|S| ≤ k` in the complete `k`-graph on `n` vertices is
`\binom{n-|S|}{k-|S|}`. -/
lemma degree_completeKGraph [Fintype V] (k : ℕ) (S : Finset V) (hS : S.card ≤ k) :
    degree (completeKGraph k V) S = (Fintype.card V - S.card).choose (k - S.card) := by
  unfold degree completeKGraph
  have key : ((powersetCard k (univ : Finset V)).filter fun e => S ⊆ e) =
      (powersetCard (k - S.card) (univ \ S)).image (fun f => f ∪ S) := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨he, hSe⟩
      refine ⟨e \ S, ⟨sdiff_subset_sdiff (subset_univ e) (subset_refl S), ?_⟩,
        sdiff_union_of_subset hSe⟩
      rw [card_sdiff_of_subset hSe, he]
    · rintro ⟨f, ⟨hf, hfc⟩, rfl⟩
      have hdisj : Disjoint f S := disjoint_of_subset_left hf sdiff_disjoint
      refine ⟨?_, subset_union_right⟩
      rw [card_union_of_disjoint hdisj, hfc]
      omega
  rw [key, card_image_of_injOn, card_powersetCard, card_sdiff_of_subset (subset_univ S),
    card_univ]
  intro f hf f' hf' h
  rw [mem_coe, mem_powersetCard] at hf hf'
  have hd : Disjoint f S := disjoint_of_subset_left hf.1 sdiff_disjoint
  have hd' : Disjoint f' S := disjoint_of_subset_left hf'.1 sdiff_disjoint
  have h' : f ∪ S = f' ∪ S := h
  calc f = (f ∪ S) \ S := (union_sdiff_cancel_right hd).symm
    _ = (f' ∪ S) \ S := by rw [h']
    _ = f' := union_sdiff_cancel_right hd'

lemma degree_completeKGraph_singleton [Fintype V] {k : ℕ} (hk : 1 ≤ k) (v : V) :
    degree (completeKGraph k V) {v} = (Fintype.card V - 1).choose (k - 1) := by
  simpa using degree_completeKGraph k {v} (by simpa using hk)

/-- In `K_n^{(k)}`, every `(k-1)`-set of vertices lies in exactly `n-k+1` edges
(used for equation (2.1)). -/
lemma degree_completeKGraph_of_card [Fintype V] {k : ℕ} (hk : 1 ≤ k) {S : Finset V}
    (hS : S.card = k - 1) :
    degree (completeKGraph k V) S = Fintype.card V + 1 - k := by
  rw [degree_completeKGraph k S (by omega), hS]
  have h1 : k - (k - 1) = 1 := by omega
  rw [h1, Nat.choose_one_right]
  omega

/-- Double counting: the vertex degrees of a `k`-graph sum to `k` times its number of edges. -/
lemma sum_degree_singleton [Fintype V] {k : ℕ} {H : Finset (Finset V)} (hH : IsKGraph k H) :
    ∑ v : V, degree H {v} = k * H.card := by
  have h1 : ∀ v : V, degree H {v} = (H.filter fun e => v ∈ e).card := by
    intro v
    unfold degree
    simp only [singleton_subset_iff]
  simp only [h1]
  have h3 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V))
    (t := H) (r := fun v e => v ∈ e)
  simp only [bipartiteAbove, bipartiteBelow] at h3
  rw [h3]
  have h2 : ∀ e ∈ H, ((univ : Finset V).filter fun v => v ∈ e).card = k := by
    intro e he
    rw [← hH e he]
    congr 1
    ext v
    simp
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

/-- If `H` is an `r`-regular `k`-graph on `n` vertices then `n r = k e(H)`. -/
lemma IsRegular.card_mul_eq [Fintype V] {k r : ℕ} {H : Finset (Finset V)}
    (hr : IsRegular H r) (hH : IsKGraph k H) : Fintype.card V * r = k * H.card := by
  rw [← sum_degree_singleton hH, sum_congr rfl (fun v _ => hr v), sum_const, smul_eq_mul,
    card_univ]

/-- A `0`-regular `k`-graph with `k ≥ 1` has no edges. -/
lemma IsRegular.eq_empty_of_zero {k : ℕ} (hk : 1 ≤ k) {H : Finset (Finset V)}
    (hr : IsRegular H 0) (hH : IsKGraph k H) : H = ∅ := by
  by_contra hne
  obtain ⟨e, he⟩ := nonempty_of_ne_empty hne
  have hcard : 0 < e.card := by rw [hH e he]; omega
  obtain ⟨v, hv⟩ := card_pos.1 hcard
  have h0 := hr v
  unfold degree at h0
  rw [card_eq_zero] at h0
  have : e ∈ H.filter (fun e => {v} ⊆ e) := mem_filter.2 ⟨he, singleton_subset_iff.2 hv⟩
  rw [h0] at this
  exact notMem_empty _ this

/-- Equation (2.1) of the paper, pointwise: for every `(k-1)`-set `S` of vertices,
`d_H(S) + d_{\overline H}(S) = n - k + 1`. -/
lemma degree_add_degree_kCompl [Fintype V] {k : ℕ} (hk : 1 ≤ k) {H : Finset (Finset V)}
    (hH : IsKGraph k H) {S : Finset V} (hS : S.card = k - 1) :
    degree H S + degree (kCompl k H) S = Fintype.card V + 1 - k := by
  unfold kCompl
  have h1 := degree_mono hH.subset_complete S
  rw [degree_sdiff hH.subset_complete, degree_completeKGraph_of_card hk hS]
  rw [degree_completeKGraph_of_card hk hS] at h1
  omega

/-- For a `k`-graph `G` and a `(k-1)`-set `S`, the degree `d_G(S)` is the number of vertices
`w ∉ S` such that `S ∪ {w}` is an edge of `G`. -/
lemma degree_eq_card_filter_insert [Fintype V] {k : ℕ} (hk : 1 ≤ k) {G : Finset (Finset V)}
    (hG : IsKGraph k G) {S : Finset V} (hS : S.card = k - 1) :
    degree G S = (univ.filter fun w => w ∉ S ∧ insert w S ∈ G).card := by
  have key : G.filter (fun e => S ⊆ e) =
      (univ.filter fun w => w ∉ S ∧ insert w S ∈ G).image (fun w => insert w S) := by
    ext e
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨he, hSe⟩
      have hcard : (e \ S).card = 1 := by
        rw [card_sdiff_of_subset hSe, hG e he, hS]
        omega
      obtain ⟨w, hw⟩ := card_eq_one.1 hcard
      have hwe : w ∈ e \ S := by
        rw [hw]
        exact mem_singleton_self w
      rw [mem_sdiff] at hwe
      have heq : insert w S = e := by
        rw [← sdiff_union_of_subset hSe, hw, insert_eq]
      exact ⟨w, ⟨hwe.2, heq ▸ he⟩, heq⟩
    · rintro ⟨w, ⟨_, hin⟩, rfl⟩
      exact ⟨hin, subset_insert w S⟩
  unfold degree
  rw [key, card_image_of_injOn]
  intro w hw w' hw' h
  rw [mem_coe, mem_filter] at hw hw'
  have h' : insert w S = insert w' S := h
  have hmem : w ∈ insert w' S := by
    rw [← h']
    exact mem_insert_self w S
  rcases mem_insert.1 hmem with h1 | h1
  · exact h1
  · exact (hw.2.1 h1).elim

/-- Double counting in a `3`-graph: the codegrees of the pairs containing `v` sum to twice
the degree of `v`. -/
lemma sum_degree_pair [Fintype V] {G : Finset (Finset V)} (hG : IsKGraph 3 G) (v : V) :
    ∑ u ∈ univ.erase v, degree G {u, v} = 2 * degree G {v} := by
  have h1 : ∀ u, degree G {u, v} =
      ((G.filter fun e => v ∈ e).filter fun e => u ∈ e).card := by
    intro u
    unfold degree
    congr 1
    ext e
    simp only [mem_filter, insert_subset_iff, singleton_subset_iff]
    tauto
  simp only [h1]
  have h3 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ.erase v)
    (t := G.filter fun e => v ∈ e) (r := fun u e => u ∈ e)
  simp only [bipartiteAbove, bipartiteBelow] at h3
  rw [h3]
  have h2 : ∀ e ∈ G.filter (fun e => v ∈ e),
      ((univ.erase v).filter fun u => u ∈ e).card = 2 := by
    intro e he
    rw [mem_filter] at he
    have hfe : (univ.erase v).filter (fun u => u ∈ e) = e.erase v := by
      ext u
      simp only [mem_filter, mem_erase, mem_univ, and_true]
    rw [hfe, card_erase_of_mem he.2, hG e he.1]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  congr 1
  unfold degree
  simp only [singleton_subset_iff]

/-! ## Minimum and maximum codegree -/

lemma minCodegree_le {k : ℕ} (H : Finset (Finset V)) {S : Finset V} (hS : S.card = k - 1) :
    minCodegree k H ≤ degree H S :=
  Nat.sInf_le ⟨S, hS, rfl⟩

lemma exists_finset_card_eq [Fintype V] {m : ℕ} (hm : m ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = m := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset V)) (by simpa using hm)
  exact ⟨S, hS⟩

lemma exists_minCodegree_eq [Fintype V] {k : ℕ} (hk : k - 1 ≤ Fintype.card V)
    (H : Finset (Finset V)) : ∃ S : Finset V, S.card = k - 1 ∧ degree H S = minCodegree k H := by
  obtain ⟨S₀, hS₀⟩ := exists_finset_card_eq (V := V) hk
  have hne : (degree H '' {S : Finset V | S.card = k - 1}).Nonempty := ⟨_, S₀, hS₀, rfl⟩
  obtain ⟨S, hS, hSd⟩ := Nat.sInf_mem hne
  exact ⟨S, hS, hSd⟩

lemma le_minCodegree [Fintype V] {k x : ℕ} (hk : k - 1 ≤ Fintype.card V)
    {H : Finset (Finset V)} (h : ∀ S : Finset V, S.card = k - 1 → x ≤ degree H S) :
    x ≤ minCodegree k H := by
  obtain ⟨S, hS, hSd⟩ := exists_minCodegree_eq hk H
  rw [← hSd]
  exact h S hS

lemma degree_le_maxCodegree [Fintype V] {k : ℕ} (H : Finset (Finset V)) {S : Finset V}
    (hS : S.card = k - 1) : degree H S ≤ maxCodegree k H :=
  Finset.le_sup (f := degree H) (mem_powersetCard.2 ⟨subset_univ S, hS⟩)

lemma maxCodegree_le [Fintype V] {k x : ℕ} {H : Finset (Finset V)}
    (h : ∀ S : Finset V, S.card = k - 1 → degree H S ≤ x) : maxCodegree k H ≤ x :=
  Finset.sup_le fun S hS => h S (mem_powersetCard.1 hS).2

/-- Equation (2.1) of the paper: `δ_{k-1}(H) + Δ_{k-1}(\overline H) = n - k + 1`
for a `k`-graph `H` on `n` vertices (`n ≥ k - 1`, `k ≥ 1`). -/
theorem minCodegree_add_maxCodegree_kCompl [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (hn : k - 1 ≤ Fintype.card V) {H : Finset (Finset V)} (hH : IsKGraph k H) :
    minCodegree k H + maxCodegree k (kCompl k H) = Fintype.card V + 1 - k := by
  obtain ⟨S, hS, hSd⟩ := exists_minCodegree_eq hn H
  apply le_antisymm
  · have hmax : maxCodegree k (kCompl k H) ≤ Fintype.card V + 1 - k - minCodegree k H := by
      apply maxCodegree_le
      intro T hT
      have h1 := degree_add_degree_kCompl hk hH hT
      have h2 := minCodegree_le H hT
      omega
    have h3 := degree_add_degree_kCompl hk hH hS
    omega
  · have h1 := degree_add_degree_kCompl hk hH hS
    have h2 := degree_le_maxCodegree (kCompl k H) hS
    omega

/-! ## Equation (1.1) -/

/-- Equation (1.1): `n * \binom{n-1}{k-1} = k * \binom nk`. -/
lemma mul_choose_pred (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n * (n - 1).choose (k - 1) = k * n.choose k := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nat.add_one_mul_choose_eq, mul_comm]

/-- Equation (1.1): if `n` is admissible, then
`M₀ = \frac1n\binom nk = \frac1k\binom{n-1}{k-1}`, i.e. `k M₀ = \binom{n-1}{k-1}`
and `n M₀ = \binom nk`. -/
theorem Admissible.mul_M₀ {k n : ℕ} (h : Admissible k n) : n * M₀ k n = n.choose k :=
  Nat.mul_div_cancel' h

theorem Admissible.k_mul_M₀ {k n : ℕ} (h : Admissible k n) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k * M₀ k n = (n - 1).choose (k - 1) := by
  have h1 := mul_choose_pred n k hn hk
  rw [← h.mul_M₀, ← mul_assoc, mul_comm k n, mul_assoc] at h1
  exact (Nat.eq_of_mul_eq_mul_left (by omega) h1).symm

/-! ## Cyclic orders and their windows -/

section Cyclic

variable {t : ℕ}

lemma natCast_inj_of_lt {a b : ℕ} (ha : a < t) (hb : b < t)
    (h : (a : ZMod t) = (b : ZMod t)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

lemma mem_cycWindow {k : ℕ} {c : ZMod t → V} {x : ZMod t} {v : V} :
    v ∈ cycWindow k c x ↔ ∃ j < k, c (x + (j : ZMod t)) = v := by
  simp [cycWindow]

/-- A window of a cyclic order of `t ≥ k` distinct vertices has exactly `k` elements. -/
lemma card_cycWindow {k : ℕ} {c : ZMod t → V} (hc : Function.Injective c) (hk : k ≤ t)
    (x : ZMod t) : (cycWindow k c x).card = k := by
  unfold cycWindow
  rw [card_image_of_injOn, card_range]
  intro a ha b hb hab
  rw [mem_coe, mem_range] at ha hb
  exact natCast_inj_of_lt (ha.trans_le hk) (hb.trans_le hk) (add_left_cancel (hc hab))

/-- In a cyclic order of `t ≥ k+1` distinct vertices, distinct positions have distinct
windows.  (This is why a tight cycle on `t` vertices has `t` edges.) -/
lemma cycWindow_injective {k : ℕ} {c : ZMod t → V} (hc : Function.Injective c) (hk0 : 0 < k)
    (hk : k < t) : Function.Injective (cycWindow k c) := by
  intro x x' h
  have h1 : c x' ∈ cycWindow k c x := by
    rw [h]
    exact mem_cycWindow.2 ⟨0, hk0, by simp⟩
  obtain ⟨a, ha, hax⟩ := mem_cycWindow.1 h1
  have hx' : x' = x + (a : ZMod t) := (hc hax).symm
  by_cases ha0 : a = 0
  · subst ha0
    simpa using hx'.symm
  · exfalso
    have h2 : c (x + (k : ZMod t)) ∈ cycWindow k c x' := by
      refine mem_cycWindow.2 ⟨k - a, by omega, ?_⟩
      rw [hx']
      congr 1
      have hka : (k : ZMod t) = (a : ZMod t) + ((k - a : ℕ) : ZMod t) := by
        rw [← Nat.cast_add]
        congr 1
        omega
      rw [hka, add_assoc]
    rw [← h] at h2
    obtain ⟨j, hj, hjx⟩ := mem_cycWindow.1 h2
    have h3 := natCast_inj_of_lt (hj.trans hk) hk (add_left_cancel (hc hjx))
    omega

lemma mem_cycEdges [NeZero t] {k : ℕ} {c : ZMod t → V} {e : Finset V} :
    e ∈ cycEdges k c ↔ ∃ x : ZMod t, cycWindow k c x = e := by
  simp only [cycEdges, mem_image, mem_range]
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, ZMod.val_lt x, by rw [ZMod.natCast_zmod_val]⟩

lemma cycEdges_eq_image_univ [NeZero t] (k : ℕ) (c : ZMod t → V) :
    cycEdges k c = univ.image (cycWindow k c) := by
  ext e
  simp only [mem_cycEdges, mem_image, mem_univ, true_and]

/-- A tight cycle on `t` vertices has exactly `t` edges. -/
lemma card_cycEdges {k : ℕ} {c : ZMod t → V} (hc : Function.Injective c) (hk0 : 0 < k)
    (hk : k < t) : (cycEdges k c).card = t := by
  unfold cycEdges
  rw [card_image_of_injOn, card_range]
  intro a ha b hb hab
  rw [mem_coe, mem_range] at ha hb
  exact natCast_inj_of_lt ha hb (cycWindow_injective hc hk0 hk hab)

lemma isKGraph_cycEdges {k : ℕ} {c : ZMod t → V} (hc : Function.Injective c) (hk : k ≤ t) :
    IsKGraph k (cycEdges k c) := by
  intro e he
  obtain ⟨x, -, rfl⟩ := mem_image.1 he
  exact card_cycWindow hc hk _

lemma cycWindow_map {W : Type*} [DecidableEq W] (φ : V ≃ W) (k : ℕ) (c : ZMod t → V)
    (x : ZMod t) :
    cycWindow k (fun y => φ (c y)) x = (cycWindow k c x).map φ.toEmbedding := by
  ext w
  simp only [mem_cycWindow, mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, rfl⟩

lemma cycEdges_map {W : Type*} [DecidableEq W] (φ : V ≃ W) (k : ℕ) (c : ZMod t → V) :
    cycEdges k (fun y => φ (c y)) = (cycEdges k c).image (Finset.map φ.toEmbedding) := by
  unfold cycEdges
  rw [image_image]
  apply image_congr
  intro x _
  exact cycWindow_map φ k c _

end Cyclic

/-! ## Tight cycle factors -/

namespace TightCycleFactor

variable {k : ℕ} (F : TightCycleFactor k V)

lemma cyc_inj {i j : Fin F.numCycles} {x : ZMod (F.len i)} {y : ZMod (F.len j)}
    (h : F.cyc i x = F.cyc j y) :
    (⟨i, x⟩ : (i : Fin F.numCycles) × ZMod (F.len i)) = ⟨j, y⟩ :=
  F.bijective.1 h

lemma cyc_injective (i : Fin F.numCycles) : Function.Injective (F.cyc i) := by
  intro x y h
  have h1 := F.cyc_inj h
  simpa using h1

lemma exists_cyc_eq (v : V) : ∃ i, ∃ x : ZMod (F.len i), F.cyc i x = v := by
  obtain ⟨⟨i, x⟩, h⟩ := F.bijective.2 v
  exact ⟨i, x, h⟩

lemma mem_edges {e : Finset V} :
    e ∈ F.edges ↔ ∃ i, ∃ x : ZMod (F.len i), cycWindow k (F.cyc i) x = e := by
  simp [edges, mem_cycEdges]

/-- A factor is a `k`-graph. -/
lemma isKGraph_edges : IsKGraph k F.edges := by
  intro e he
  obtain ⟨i, x, rfl⟩ := F.mem_edges.1 he
  exact card_cycWindow (F.cyc_injective i) (by have := F.le_len i; omega) x

/-- "Every factor is `k`-regular": every vertex lies in exactly `k` edges of a factor. -/
lemma degree_edges_singleton (hk : 0 < k) (v : V) : degree F.edges {v} = k := by
  obtain ⟨i, y, rfl⟩ := F.exists_cyc_eq v
  have hlt : k < F.len i := F.le_len i
  have key : (F.edges.filter fun e => {F.cyc i y} ⊆ e) =
      (range k).image fun j : ℕ => cycWindow k (F.cyc i) (y - (j : ZMod (F.len i))) := by
    ext e
    simp only [mem_filter, singleton_subset_iff, mem_image, mem_range, F.mem_edges]
    constructor
    · rintro ⟨⟨i', x, rfl⟩, hv⟩
      obtain ⟨j, hj, hjx⟩ := mem_cycWindow.1 hv
      obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 (F.cyc_inj hjx)
      have hxy : x + (j : ZMod (F.len i')) = y := eq_of_heq hh
      refine ⟨j, hj, ?_⟩
      rw [← hxy]
      simp
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨i, _, rfl⟩, mem_cycWindow.2 ⟨j, hj, by simp⟩⟩
  unfold degree
  rw [key, card_image_of_injOn, card_range]
  intro a ha b hb hab
  rw [mem_coe, mem_range] at ha hb
  have h1 := cycWindow_injective (F.cyc_injective i) hk hlt hab
  have h2 : (a : ZMod (F.len i)) = b := by simpa using h1
  exact natCast_inj_of_lt (ha.trans hlt) (hb.trans hlt) h2

lemma isRegular_edges (hk : 0 < k) : IsRegular F.edges k :=
  fun v => F.degree_edges_singleton hk v

/-- "A set of `k-1` vertices lies in at most `k` edges of a factor" (indeed any nonempty
set of vertices does). -/
lemma degree_edges_le (hk : 0 < k) {S : Finset V} (hS : S.Nonempty) : degree F.edges S ≤ k := by
  obtain ⟨v, hv⟩ := hS
  calc degree F.edges S ≤ degree F.edges {v} := degree_anti _ (singleton_subset_iff.2 hv)
    _ = k := F.degree_edges_singleton hk v

/-- The cycle lengths of a factor on `n` vertices sum to `n`. -/
lemma sum_len [Fintype V] : ∑ i, F.len i = Fintype.card V := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ F.bijective), Fintype.card_sigma]
  simp [ZMod.card]

/-- "Every factor on `n` vertices has `n` edges." -/
lemma card_edges [Fintype V] (hk : 0 < k) : F.edges.card = Fintype.card V := by
  have h1 := sum_degree_singleton F.isKGraph_edges
  rw [sum_congr rfl (fun v _ => F.degree_edges_singleton hk v), sum_const, smul_eq_mul,
    card_univ, mul_comm] at h1
  exact (Nat.eq_of_mul_eq_mul_left hk h1).symm

lemma h_le [Fintype V] : F.h ≤ Fintype.card V := by
  rw [← F.sum_len]
  unfold h
  apply sum_le_sum
  intro i _
  split_ifs <;> omega

lemma vertsOnLength_le [Fintype V] (b : ℕ) : F.vertsOnLength b ≤ Fintype.card V := by
  rw [← F.sum_len]
  unfold vertsOnLength
  apply sum_le_sum
  intro i _
  split_ifs <;> omega

/-- If all cycles of `F` have length at least `k+2`, then `h(F) = n`. -/
lemma h_eq_card [Fintype V] (hF : F.AllCyclesGE (k + 2)) : F.h = Fintype.card V := by
  rw [← F.sum_len]
  unfold h
  apply sum_congr rfl
  intro i _
  simp [hF i]

lemma vertsOnLength_eq (b : ℕ) :
    F.vertsOnLength b = b * (univ.filter fun i => F.len i = b).card := by
  unfold vertsOnLength
  rw [← sum_filter, sum_congr rfl (fun i hi => (mem_filter.1 hi).2), sum_const, smul_eq_mul,
    mul_comm]

/-! ### `h(F)` counts vertices -/

/-- The bijection between the positions on the cycles of `F` and the vertices. -/
noncomputable def vertexEquiv : ((i : Fin F.numCycles) × ZMod (F.len i)) ≃ V :=
  Equiv.ofBijective _ F.bijective

@[simp] lemma vertexEquiv_apply (p : (i : Fin F.numCycles) × ZMod (F.len i)) :
    F.vertexEquiv p = F.cyc p.1 p.2 := rfl

/-- The index of the cycle of `F` on which the vertex `v` lies. -/
noncomputable def cycleIndex (v : V) : Fin F.numCycles :=
  (F.vertexEquiv.symm v).1

lemma cycleIndex_cyc (i : Fin F.numCycles) (x : ZMod (F.len i)) :
    F.cycleIndex (F.cyc i x) = i := by
  unfold cycleIndex
  have h : F.vertexEquiv.symm (F.cyc i x) = ⟨i, x⟩ := by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [h]

/-- The definition of `h(F)` agrees with the paper's: `h(F)` is the number of vertices of `F`
that lie on cycles of length at least `k+2`. -/
lemma h_eq_card_filter [Fintype V] :
    F.h = (univ.filter fun v => k + 2 ≤ F.len (F.cycleIndex v)).card := by
  rw [card_filter, ← Equiv.sum_comp F.vertexEquiv, Fintype.sum_sigma]
  unfold h
  apply sum_congr rfl
  intro i _
  simp only [vertexEquiv_apply, cycleIndex_cyc]
  split_ifs
  · simp [ZMod.card]
  · simp

/-- `vertsOnLength b` is the number of vertices of `F` that lie on cycles of length `b`. -/
lemma vertsOnLength_eq_card_filter [Fintype V] (b : ℕ) :
    F.vertsOnLength b = (univ.filter fun v => F.len (F.cycleIndex v) = b).card := by
  rw [card_filter, ← Equiv.sum_comp F.vertexEquiv, Fintype.sum_sigma]
  unfold vertsOnLength
  apply sum_congr rfl
  intro i _
  simp only [vertexEquiv_apply, cycleIndex_cyc]
  split_ifs
  · simp [ZMod.card]
  · simp

/-! ### Images of factors -/

@[simp] lemma map_len {W : Type*} (φ : V ≃ W) : (F.map φ).len = F.len := rfl

@[simp] lemma map_numCycles {W : Type*} (φ : V ≃ W) : (F.map φ).numCycles = F.numCycles := rfl

@[simp] lemma map_h {W : Type*} (φ : V ≃ W) : (F.map φ).h = F.h := rfl

lemma edges_map {W : Type*} [DecidableEq W] (φ : V ≃ W) :
    (F.map φ).edges = F.edges.image (Finset.map φ.toEmbedding) := by
  unfold edges
  rw [biUnion_image]
  apply biUnion_congr rfl
  intro i _
  exact cycEdges_map φ k (F.cyc i)

end TightCycleFactor

/-! ## Copies of factors -/

lemma IsCopy.exists_map {k : ℕ} {P : Finset (Finset V)} {F : TightCycleFactor k V}
    (h : IsCopy P F.edges) : ∃ φ : V ≃ V, P = (F.map φ).edges := by
  obtain ⟨φ, rfl⟩ := h
  exact ⟨φ, (F.edges_map φ).symm⟩

lemma IsCopy.isKGraph {k : ℕ} {P : Finset (Finset V)} {F : TightCycleFactor k V}
    (h : IsCopy P F.edges) : IsKGraph k P := by
  obtain ⟨φ, rfl⟩ := h.exists_map
  exact (F.map φ).isKGraph_edges

lemma IsCopy.degree_singleton {k : ℕ} (hk : 0 < k) {P : Finset (Finset V)}
    {F : TightCycleFactor k V} (h : IsCopy P F.edges) (v : V) : degree P {v} = k := by
  obtain ⟨φ, rfl⟩ := h.exists_map
  exact (F.map φ).degree_edges_singleton hk v

lemma IsCopy.degree_le {k : ℕ} (hk : 0 < k) {P : Finset (Finset V)}
    {F : TightCycleFactor k V} (h : IsCopy P F.edges) {S : Finset V} (hS : S.Nonempty) :
    degree P S ≤ k := by
  obtain ⟨φ, rfl⟩ := h.exists_map
  exact (F.map φ).degree_edges_le hk hS

end TCF
