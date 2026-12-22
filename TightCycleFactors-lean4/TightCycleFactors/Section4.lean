/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section4.lean`: Section 4 of the paper, "Proof of Lemma 3.1" — the reduction of
Lemma 3.1 to the random construction.

The proof of Lemma 3.1 in the paper has a probabilistic part and a deterministic part.

**The probabilistic part** (`Section4Construction` below; it is proved in
`Section4Proof.lean` from Lemmas 2.1, 2.2 and 2.4, `section4Construction_of_tools`) consists
of the choice of the rows and of the random sets `I_j` with the properties (R1)–(R3), the
verification of the conditions (i)–(iii) of Lemma 2.2, the random choice of the host, the
packings given by Lemma 2.1, and the application of Lemma 2.2.  Its outcome is:

* the chosen rows `rows r` (indexed by `r ∈ Z_m^{k-1}`), with the set `I r = I(r)` of `u`
  vertices of each of them, where `b` divides `u`;
* the packings: pairwise edge-disjoint subgraphs `P i` of `H` such that `P i` is a copy of
  `F_i` for every row `i` which is not chosen, and `P (rows r)` is a copy of `F'_r` on
  `V ∖ I(r)` for every chosen row `r`;
* the conclusion of Lemma 2.2 for the host whose edges of colour `P` are "precisely the edges
  of `H` outside the packings": if this host satisfies the integer span condition, then it has
  a decomposition into the template.

**The deterministic part** is fully proved:

* the host satisfies the integer span condition (`integerSpan_host4` in `Section4Span.lean`;
  the hypothesis that "every vertex lies in equally many members of `E₁` and of `E₂`" is
  verified here, `degree_remaining`), and
* the decomposition of the host yields the decomposition of `H` into `F_1, …, F_M`
  (`hasFactorDecomposition_of_design` in `Section4Assembly.lean`).

The result is `lemma_3_1_of_construction : Section4Construction → Lemma_3_1`.

A remark on what this reduction verifies.  The two theorems `integerSpan_host4` (with
`degree_remaining`) and `hasFactorDecomposition_of_design` are unconditional: they hold for
*all* data `(m, u, rows, I, P)` with the structural properties listed above, and they are the
arguments of the last three paragraphs of Section 4.  The statement `Section4Construction` is
exactly what the probabilistic part of the paper's proof establishes.  As a bare statement it is
of course not weaker than Lemma 3.1 (given a decomposition of `H`, it holds with `m = 1` and
`u = 0`); the point is that it separates the two parts of the proof.  Both parts are
formalized: the probabilistic part in `Section4Proof.lean`, the deterministic part here.
-/
module

public import TightCycleFactors.Statements
public import TightCycleFactors.Section4Span
public import TightCycleFactors.Section4Assembly

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section4

open Design

variable {V : Type*} [DecidableEq V] {k b : ℕ}

/-! ## The degrees of the copy of `F'_r` -/

/-- The copy of `F'_r` on `V ∖ I(r)` is `k`-regular on `V ∖ I(r)`, and it has no edge at the
vertices of `I(r)`. -/
lemma IsPartialCopy.degree_singleton [Fintype V] {u : ℕ} (hk0 : 0 < k)
    {F : TightCycleFactor k V} {I : Finset V} {P : Finset (Finset V)} (hI : I.card = u)
    (hP : IsPartialCopy k b u F I P) (v : V) : degree P {v} = if v ∈ I then 0 else k := by
  classical
  obtain ⟨Res, hRes, hlen, ψ, hψinj, hψI, rfl⟩ := hP
  -- the vertices of the cycles which are not reserved
  set N : Finset V := univ.filter fun w => F.cycleIndex w ∉ Res with hN
  have hNcard : N.card + u = Fintype.card V := by
    have h1 : N.card = ∑ ρ, if ρ ∉ Res then F.len ρ else 0 := by
      rw [hN, card_filter, ← Equiv.sum_comp F.vertexEquiv, Fintype.sum_sigma]
      apply sum_congr rfl
      intro ρ _
      simp only [TightCycleFactor.vertexEquiv_apply, F.cycleIndex_cyc]
      split_ifs
      · simp
      · simp
    have h2 : u = ∑ ρ, if ρ ∈ Res then F.len ρ else 0 := by
      rw [← hRes, sum_ite_mem, univ_inter, sum_congr rfl hlen, sum_const, smul_eq_mul]
    rw [h1, h2, ← sum_add_distrib, ← F.sum_len]
    apply sum_congr rfl
    intro ρ _
    split_ifs <;> simp
  -- the edges of `F'` consist of such vertices
  have hEN : ∀ e₀ ∈ Resᶜ.biUnion (fun ρ => cycEdges k (F.cyc ρ)), ∀ w ∈ e₀, w ∈ N := by
    intro e₀ he₀ w hw
    obtain ⟨ρ, hρ, he₀ρ⟩ := mem_biUnion.1 he₀
    obtain ⟨x, rfl⟩ := mem_cycEdges.1 he₀ρ
    obtain ⟨j, -, rfl⟩ := mem_cycWindow.1 hw
    rw [hN, mem_filter]
    exact ⟨mem_univ _, by rw [F.cycleIndex_cyc]; exact mem_compl.1 hρ⟩
  have hψN : ∀ w ∈ N, ψ w ∉ I := fun w hw => hψI w (mem_filter.1 hw).2
  have hψinj' : Set.InjOn ψ (N : Set V) := by
    intro w hw w' hw' h
    exact hψinj (mem_filter.1 hw).2 (mem_filter.1 hw').2 h
  by_cases hv : v ∈ I
  · -- no edge of the copy contains a vertex of `I`
    rw [ite_eq_left hv]
    unfold degree
    apply card_eq_zero.2
    apply filter_eq_empty_iff.2
    intro e he hve
    obtain ⟨e₀, he₀, rfl⟩ := mem_image.1 he
    obtain ⟨w, hw, rfl⟩ := mem_image.1 (singleton_subset_iff.1 hve)
    exact hψN w (hEN e₀ he₀ w hw) hv
  · rw [ite_eq_right hv]
    -- `ψ` maps the vertices of `F'` onto `V ∖ I`
    have himg : N.image ψ = univ \ I := by
      apply eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨w', hw', rfl⟩ := mem_image.1 hw
        exact mem_sdiff.2 ⟨mem_univ _, hψN w' hw'⟩
      · rw [card_image_of_injOn hψinj', card_sdiff_of_subset (subset_univ _), card_univ]
        omega
    obtain ⟨w, hw, rfl⟩ : ∃ w ∈ N, ψ w = v := by
      have h1 : v ∈ N.image ψ := by
        rw [himg]
        exact mem_sdiff.2 ⟨mem_univ _, hv⟩
      obtain ⟨w, hw, hwv⟩ := mem_image.1 h1
      exact ⟨w, hw, hwv⟩
    -- the edges at `ψ w` are the images of the edges of `F` at `w`
    have h1 : degree ((Resᶜ.biUnion fun ρ => cycEdges k (F.cyc ρ)).image (Finset.image ψ))
        {ψ w} = degree (Resᶜ.biUnion fun ρ => cycEdges k (F.cyc ρ)) {w} := by
      unfold degree
      have hset : ((Resᶜ.biUnion fun ρ => cycEdges k (F.cyc ρ)).image (Finset.image ψ)).filter
          (fun e => {ψ w} ⊆ e) =
          ((Resᶜ.biUnion fun ρ => cycEdges k (F.cyc ρ)).filter fun e => {w} ⊆ e).image
            (Finset.image ψ) := by
        ext e
        simp only [mem_filter, mem_image, singleton_subset_iff]
        constructor
        · rintro ⟨⟨e₀, he₀, rfl⟩, hmem⟩
          obtain ⟨w', hw', hww'⟩ := mem_image.1 hmem
          have : w' = w := hψinj' (hEN e₀ he₀ w' hw') hw hww'
          exact ⟨e₀, ⟨he₀, this ▸ hw'⟩, rfl⟩
        · rintro ⟨e₀, ⟨he₀, hw'⟩, rfl⟩
          exact ⟨⟨e₀, he₀, rfl⟩, mem_image_of_mem _ hw'⟩
      rw [hset, card_image_of_injOn]
      intro e₀ he₀ e₀' he₀' h
      rw [mem_coe, mem_filter] at he₀ he₀'
      ext x
      constructor
      · intro hx
        have h3 : ψ x ∈ Finset.image ψ e₀' := by
          rw [← h]
          exact mem_image_of_mem _ hx
        obtain ⟨x', hx', hxx'⟩ := mem_image.1 h3
        have : x' = x := hψinj' (hEN e₀' he₀'.1 x' hx') (hEN e₀ he₀.1 x hx) hxx'
        exact this ▸ hx'
      · intro hx
        have h3 : ψ x ∈ Finset.image ψ e₀ := by
          rw [h]
          exact mem_image_of_mem _ hx
        obtain ⟨x', hx', hxx'⟩ := mem_image.1 h3
        have : x' = x := hψinj' (hEN e₀ he₀.1 x' hx') (hEN e₀' he₀'.1 x hx) hxx'
        exact this ▸ hx'
    have h2 : degree (Resᶜ.biUnion fun ρ => cycEdges k (F.cyc ρ)) {w} = degree F.edges {w} := by
      unfold degree
      congr 1
      ext e
      simp only [mem_filter, singleton_subset_iff]
      constructor
      · rintro ⟨he, hwe⟩
        obtain ⟨ρ, -, heρ⟩ := mem_biUnion.1 he
        obtain ⟨x, hx⟩ := mem_cycEdges.1 heρ
        exact ⟨F.mem_edges.2 ⟨ρ, x, hx⟩, hwe⟩
      · rintro ⟨he, hwe⟩
        obtain ⟨ρ, x, rfl⟩ := F.mem_edges.1 he
        refine ⟨mem_biUnion.2 ⟨ρ, ?_, mem_cycEdges.2 ⟨x, rfl⟩⟩, hwe⟩
        obtain ⟨j, -, hj⟩ := mem_cycWindow.1 hwe
        rw [mem_compl]
        have h3 := (mem_filter.1 hw).2
        rw [← hj, F.cycleIndex_cyc] at h3
        exact h3
    rw [h1, h2, F.degree_edges_singleton hk0 w]

/-! ## The probabilistic part of the proof -/

/-- **The outcome of the random construction of Section 4** (the probabilistic part of the
proof of Lemma 3.1; see the header of this file).  This statement is proved in
`Section4Proof.lean` from Lemmas 2.1, 2.2 and 2.4 (`section4Construction_of_tools`).

For all sufficiently large `n` (and `ε` sufficiently small), in the setting of Lemma 3.1, there
are a positive integer `m`, an integer `u` which is divisible by `b`, and

* an injective map `rows` from `Z_m^{k-1}` (here `Fin (k-1) → Fin m`) to the rows — the
  *chosen rows* —, and a set `I r` of `u` vertices for every `r`;
* pairwise edge-disjoint subgraphs `P i` of `H`, one for each row `i`, such that `P i` is a
  copy of `F i` if the row `i` is not chosen, and `P (rows r)` is a copy on `V ∖ I r` of the
  factor `F'_r` which consists of the cycles of `F (rows r)` other than `u/b` reserved cycles
  of length `b` (`IsPartialCopy`);

such that the following holds for the host whose edges of colour `X` are those on the sets
`{v} ∪ r` with `v ∈ I r` and whose edges of colour `P` are those on the edges of `H` outside
the packings (`host4`): if this host satisfies the integer span condition, then it has a
decomposition into the template. -/
def Section4Construction : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ b : ℕ, ∀ hb : k + 2 ≤ b, haveI : NeZero b := ⟨by omega⟩
    ∀ η : ℝ, 0 < η →
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (ι : Type) [Fintype ι], 0 < Fintype.card ι →
      ∀ H : Finset (Finset V), IsKGraph k H → IsRegular H (k * Fintype.card ι) →
        (maxCodegree k (kCompl k H) : ℝ) ≤ ε * (Fintype.card V : ℝ) →
      ∀ F : ι → TightCycleFactor k V,
        η * (Fintype.card ι : ℝ) ≤
          ((univ.filter fun i =>
            η * (Fintype.card V : ℝ) ≤ ((F i).vertsOnLength b : ℝ)).card : ℝ) →
        ∃ m u : ℕ, 0 < m ∧ b ∣ u ∧
          ∃ (rows : (Fin (k - 1) → Fin m) → ι) (I : (Fin (k - 1) → Fin m) → Finset V)
            (P : ι → Finset (Finset V)),
            Function.Injective rows ∧ (∀ r, (I r).card = u) ∧
            (∀ i, P i ⊆ H) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
            (∀ i, (∀ r, rows r ≠ i) → IsCopy (P i) (F i).edges) ∧
            (∀ r, IsPartialCopy k b u (F (rows r)) (I r) (P (rows r))) ∧
            ((T4 k b).IntegerSpan (cl4 V k b m) (host4 b I (H \ univ.biUnion P)) →
              (T4 k b).HasDecomposition (cl4 V k b m) (host4 b I (H \ univ.biUnion P)))

/-! ## The deterministic part of the proof -/

/-- "Every vertex lies in equally many members of `E₁` and of `E₂`.  Indeed, add the edges of
the packings to both families.  Then `E₂` becomes the set of edges of `H`, which is
`kM`-regular, and `E₁` becomes the family of the windows of `M` factors on `V`, one for each
row, each of which is `k`-regular."

In other words: every vertex `v` lies in exactly `k` edges of `H` outside the packings for each
chosen row `r` with `v ∈ I r`. -/
lemma degree_remaining [Fintype V] {ι : Type*} [Fintype ι] {m u : ℕ} (hk0 : 0 < k)
    (H : Finset (Finset V)) (hreg : IsRegular H (k * Fintype.card ι))
    (F : ι → TightCycleFactor k V) (rows : (Fin (k - 1) → Fin m) → ι)
    (hrows : Function.Injective rows) (I : (Fin (k - 1) → Fin m) → Finset V)
    (hI : ∀ r, (I r).card = u) (P : ι → Finset (Finset V)) (hPH : ∀ i, P i ⊆ H)
    (hPdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hcopy : ∀ i, (∀ r, rows r ≠ i) → IsCopy (P i) (F i).edges)
    (hpart : ∀ r, IsPartialCopy k b u (F (rows r)) (I r) (P (rows r))) (v : V) :
    degree (H \ univ.biUnion P) {v} = k * (univ.filter fun r => v ∈ I r).card := by
  classical
  have hsub : univ.biUnion P ⊆ H := by
    intro e he
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    exact hPH i hi
  rw [degree_sdiff hsub, hreg v,
    degree_biUnion univ P (fun i _ j _ hij => hPdisj i j hij)]
  -- the degrees of the packings at `v`
  have hd : ∀ i, degree (P i) {v} +
      (if ∃ r, rows r = i ∧ v ∈ I r then k else 0) = k := by
    intro i
    by_cases hi : ∃ r, rows r = i
    · obtain ⟨r, rfl⟩ := hi
      rw [(hpart r).degree_singleton hk0 (hI r) v]
      have hiff : (∃ r', rows r' = rows r ∧ v ∈ I r') ↔ v ∈ I r := by
        constructor
        · rintro ⟨r', hr', hv⟩
          rwa [← hrows hr']
        · intro hv
          exact ⟨r, rfl, hv⟩
      simp only [hiff]
      split_ifs <;> simp
    · have hi' : ∀ r, rows r ≠ i := fun r hr => hi ⟨r, hr⟩
      have hno : ¬ ∃ r, rows r = i ∧ v ∈ I r := fun ⟨r, hr, _⟩ => hi ⟨r, hr⟩
      rw [(hcopy i hi').degree_singleton hk0 v, ite_eq_right hno, add_zero]
  have hsum : ∑ i, degree (P i) {v} + k * (univ.filter fun r => v ∈ I r).card =
      k * Fintype.card ι := by
    have h1 : ∑ i : ι, (if ∃ r, rows r = i ∧ v ∈ I r then k else 0) =
        k * (univ.filter fun r => v ∈ I r).card := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
      congr 1
      rw [← card_image_of_injective (univ.filter fun r => v ∈ I r) hrows]
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨r, hr, hv⟩
        exact ⟨r, hv, hr⟩
      · rintro ⟨r, hv, hr⟩
        exact ⟨r, hr, hv⟩
    rw [← h1, ← sum_add_distrib, sum_congr rfl (fun i _ => hd i), sum_const, card_univ,
      smul_eq_mul, mul_comm]
  omega

/-- **Lemma 3.1, assuming the outcome of the random construction of Section 4**
(`Section4Construction`): the integer span condition holds, so the host has a decomposition
into the template, and this decomposition yields the decomposition of `H` into the factors. -/
theorem lemma_3_1_of_construction (h : Section4Construction) : Lemma_3_1 := by
  intro k hk b hb η hη
  have : NeZero b := ⟨by omega⟩
  obtain ⟨ε, hε, n₀, hn₀⟩ := h k hk b hb η hη
  refine ⟨ε, hε, max n₀ (2 * k + 1 + b), ?_⟩
  intro V _ _ hV ι _ hι H hH hreg hcodeg F hF
  obtain ⟨m, u, hm, hub, rows, I, P, hrows, hI, hPH, hPdisj, hcopy, hpart, himp⟩ :=
    hn₀ V (le_trans (le_max_left _ _) hV) ι hι H hH hreg hcodeg F hF
  have hV' : 2 * k + 1 + b ≤ Fintype.card V := le_trans (le_max_right _ _) hV
  -- "It remains to verify the integer span condition."
  have hspan : (T4 k b).IntegerSpan (cl4 V k b m) (host4 b I (H \ univ.biUnion P)) :=
    integerSpan_host4 b (by omega) hb (by omega) (by omega) hm I hI hub (H \ univ.biUnion P)
      (hH.mono sdiff_subset)
      (degree_remaining (by omega) H hreg F rows hrows I hI P hPH hPdisj hcopy hpart)
  -- "Lemma 2.2 now yields a decomposition of the host into the template. …"
  exact hasFactorDecomposition_of_design (by omega) (by omega) H F rows hrows I hI P hPH hPdisj
    hcopy hpart (himp hspan)

end TCF.Section4
