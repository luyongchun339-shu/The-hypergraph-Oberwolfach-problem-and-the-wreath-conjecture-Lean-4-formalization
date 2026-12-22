/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section4Outcome.lean`: Section 4 of the paper, "Proof of Lemma 3.1" — the outcome of the
random assignment.

"We fix an outcome of the random assignment for which these packings exist and for which the
conclusion of Lemma 2.2 holds.  The host is obtained from the random host by deleting the edges
of colour `P` on `k`-sets outside `H` and adding those on the members of `L`.  This changes
`o(n)` edges on every line, since `Δ_{k-1}(\overline H) = o(n)` and `Δ_{k-1}(L) = o(n)`.  The
edges of colour `P` of the host are now those on the members of `(R ∩ H) ∪ L`, which are
precisely the edges of `H` outside the packings."

The theorem `construction_of_outcome` is this step: for a fixed outcome `ω` of the random
assignment, from

* a packing of the factors of the rows which are not chosen in the edges of `H` assigned to `*`,
* for every `j ∈ Z_T`, a packing of the factors `F'_r` of the chosen rows `r` with label `j` in
  the edges of the subgraph of `H` induced by `V_j` which are assigned to `j`,
* bounds for the codegrees of the edges outside these packings and of `\overline H`, and
* the conclusion of Lemma 2.2 for the random host of `ω`,

it derives the data of `Section4Construction`: subgraphs `P i` of `H`, one for each row, such
that the host whose edges of colour `P` are the edges of `H` outside these packings has a
decomposition into the template as soon as it satisfies the integer span condition.

Also in this file: the factor `F'_r` ("the factor on `n - u` vertices which consists of the
other cycles") on a given set of `n - u` vertices (`exists_subfactor`).
-/
module

public import TightCycleFactors.Section4Assign

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section4

open Design FinProb

variable {V : Type} [Fintype V] [DecidableEq V] {k b m T : ℕ} [NeZero b] [NeZero T]

/-! ## The factor `F'_r` -/

/-- "we write `F'_r` for the factor on `n - u` vertices which consists of the other cycles":
for a set `Res` of cycles of the factor `F` and a set `W` with as many elements as there are
vertices on the other cycles, there is a factor `F'` on `W` which consists of copies of the
other cycles; the map `g` identifies the vertices of the other cycles with the elements of
`W`. -/
lemma exists_subfactor {W : Type} [Fintype W] [DecidableEq W] (hW : Nonempty W)
    (F : TightCycleFactor k V) (Res : Finset (Fin F.numCycles))
    (hcard : Fintype.card W + ∑ ρ ∈ Res, F.len ρ = Fintype.card V) :
    ∃ (F' : TightCycleFactor k W) (g : V → W), Set.InjOn g {v | F.cycleIndex v ∉ Res} ∧
      F'.edges = (Resᶜ.biUnion fun ρ => cycEdges k (F.cyc ρ)).image (Finset.image g) := by
  classical
  have hA : Fintype.card {v // F.cycleIndex v ∉ Res} = Fintype.card W := by
    have h1 : Fintype.card {v // F.cycleIndex v ∉ Res} =
        ∑ ρ, if ρ ∉ Res then F.len ρ else 0 := by
      rw [Fintype.card_subtype, card_filter, ← Equiv.sum_comp F.vertexEquiv, Fintype.sum_sigma]
      apply sum_congr rfl
      intro ρ _
      simp only [TightCycleFactor.vertexEquiv_apply, F.cycleIndex_cyc]
      split_ifs
      · simp
      · simp
    have h2 : ∑ ρ ∈ Res, F.len ρ = ∑ ρ, if ρ ∈ Res then F.len ρ else 0 := by
      rw [sum_ite_mem, univ_inter]
    have h3 : (∑ ρ, if ρ ∉ Res then F.len ρ else 0) + (∑ ρ, if ρ ∈ Res then F.len ρ else 0) =
        Fintype.card V := by
      rw [← sum_add_distrib, ← F.sum_len]
      apply sum_congr rfl
      intro ρ _
      split_ifs <;> simp
    omega
  let e : {v // F.cycleIndex v ∉ Res} ≃ W := Fintype.equivOfCardEq hA
  obtain ⟨w₀⟩ := hW
  let g : V → W := fun v => if h : F.cycleIndex v ∉ Res then e ⟨v, h⟩ else w₀
  have hgv : ∀ (v : V) (hv : F.cycleIndex v ∉ Res), g v = e ⟨v, hv⟩ := fun v hv =>
    dite_eq_left hv
  have hg : Set.InjOn g {v | F.cycleIndex v ∉ Res} := by
    intro v hv v' hv' h
    rw [hgv v hv, hgv v' hv'] at h
    exact congrArg Subtype.val (e.injective h)
  let idx : Fin Resᶜ.card ≃ {ρ // ρ ∈ Resᶜ} := (Resᶜ.equivFin).symm
  have hmem : ∀ (i : Fin Resᶜ.card) (x : ZMod (F.len (idx i).1)),
      F.cycleIndex (F.cyc (idx i).1 x) ∉ Res := by
    intro i x
    rw [F.cycleIndex_cyc]
    exact mem_compl.1 (idx i).2
  refine ⟨{ numCycles := Resᶜ.card
            len := fun i => F.len (idx i).1
            le_len := fun i => F.le_len _
            cyc := fun i x => g (F.cyc (idx i).1 x)
            bijective := ?_ }, g, hg, ?_⟩
  · constructor
    · rintro ⟨i, x⟩ ⟨i', x'⟩ h
      have h1 : F.cyc (idx i).1 x = F.cyc (idx i').1 x' := hg (hmem i x) (hmem i' x') h
      have h3 : (idx i).1 = (idx i').1 := congrArg Sigma.fst (F.cyc_inj h1)
      have h4 : i = i' := idx.injective (Subtype.ext h3)
      subst h4
      have h5 : x = x' := F.cyc_injective _ h1
      rw [h5]
    · intro w
      have hv := (e.symm w).2
      obtain ⟨ρ, x, hx⟩ := F.exists_cyc_eq (e.symm w).1
      have hρ : ρ ∉ Res := by
        have h1 := hv
        rw [← hx, F.cycleIndex_cyc] at h1
        exact h1
      have key : ∀ (ρ' : {ρ // ρ ∈ Resᶜ}) (x : ZMod (F.len ρ'.1)),
          ∃ p : (i : Fin Resᶜ.card) × ZMod (F.len (idx i).1),
            g (F.cyc (idx p.1).1 p.2) = g (F.cyc ρ'.1 x) := by
        intro ρ' x
        obtain ⟨i, rfl⟩ := idx.surjective ρ'
        exact ⟨⟨i, x⟩, rfl⟩
      obtain ⟨p, hp⟩ := key ⟨ρ, mem_compl.2 hρ⟩ x
      refine ⟨p, ?_⟩
      show g (F.cyc (idx p.1).1 p.2) = w
      rw [hp]
      show g (F.cyc ρ x) = w
      rw [hx, hgv _ hv]
      simp
  · show (univ.biUnion fun i : Fin Resᶜ.card =>
      cycEdges k (fun x => g (F.cyc (idx i).1 x))) = _
    rw [biUnion_image]
    ext e'
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨(idx i).1, (idx i).2, ?_⟩
      rw [← cycEdges_comp g (F.cyc (idx i).1)]
      exact hi
    · rintro ⟨ρ, hρ, hi⟩
      obtain ⟨i, hi'⟩ := idx.surjective ⟨ρ, hρ⟩
      refine ⟨i, ?_⟩
      rw [cycEdges_comp g (F.cyc (idx i).1), hi']
      exact hi

/-! ## Subgraphs induced by `V_j` -/

lemma mem_host4 {IR : (Fin (k - 1) → Fin m) → Finset V} {Hrem : Finset (Finset V)}
    {f : (T4 k b).CEdge (U4 V k m)} :
    f ∈ host4 b IR Hrem ↔
      (∃ e ∈ Hrem, f = pE k b m e) ∨ (∃ r v, v ∈ IR r ∧ f = xE b v r) := by
  unfold host4
  rw [mem_union, mem_image, mem_biUnion]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨r, -, hf⟩)
    · exact Or.inl ⟨e, he, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hf
      exact Or.inr ⟨r, v, hv, rfl⟩
  · rintro (⟨e, he, rfl⟩ | ⟨r, v, hv, rfl⟩)
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr ⟨r, mem_univ _, mem_image_of_mem _ hv⟩

/-- The degree of a `(k-1)`-set of vertices of `V` in a `k`-graph on a subset of `V`. -/
lemma degree_image_map_subtype_le {p : V → Prop} [DecidablePred p]
    (G : Finset (Finset {v // p v})) (S : Finset V) (hS : S.card = k - 1) :
    degree (G.image (Finset.map (Function.Embedding.subtype p))) S ≤ maxCodegree k G := by
  classical
  by_cases hp : ∀ v ∈ S, p v
  · have hS' : (S.subtype p).map (Function.Embedding.subtype p) = S := by
      rw [subtype_map, filter_true_of_mem hp]
    have hcard : (S.subtype p).card = k - 1 := by
      have h1 := congrArg Finset.card hS'
      rw [card_map] at h1
      omega
    have h1 : degree (G.image (Finset.map (Function.Embedding.subtype p))) S =
        degree G (S.subtype p) := by
      unfold degree
      rw [← card_image_of_injective (G.filter fun e => S.subtype p ⊆ e)
        (Finset.map_injective (Function.Embedding.subtype p))]
      congr 1
      ext e
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨e₀, he₀, rfl⟩, hSe⟩
        refine ⟨e₀, ⟨he₀, ?_⟩, rfl⟩
        have h2 : (S.subtype p).map (Function.Embedding.subtype p) ⊆
            e₀.map (Function.Embedding.subtype p) := by
          rw [hS']
          exact hSe
        exact map_subset_map.1 h2
      · rintro ⟨e₀, ⟨he₀, hSe⟩, rfl⟩
        refine ⟨⟨e₀, he₀, rfl⟩, ?_⟩
        have h2 := map_subset_map (f := Function.Embedding.subtype p).2 hSe
        rw [hS'] at h2
        exact h2
    rw [h1]
    exact degree_le_maxCodegree G hcard
  · push Not at hp
    obtain ⟨v, hvS, hv⟩ := hp
    have h1 : degree (G.image (Finset.map (Function.Embedding.subtype p))) S = 0 := by
      unfold degree
      apply card_eq_zero.2
      apply filter_eq_empty_iff.2
      intro e he hSe
      obtain ⟨e₀, -, rfl⟩ := mem_image.1 he
      obtain ⟨w, -, hw⟩ := mem_map.1 (hSe hvS)
      exact hv (hw ▸ w.2)
    rw [h1]
    exact Nat.zero_le _

lemma isKGraph_GL {H : Finset (Finset V)} (hH : IsKGraph k H) (I : ZMod T → Finset V)
    (j : ZMod T) : IsKGraph k (GL H I j) := by
  intro e he
  have h1 := hH _ (mem_filter.1 he).2
  rwa [card_map] at h1

/-- "the complement of the subgraph of `H` induced by `V_j` has maximum codegree `o(n)`". -/
lemma maxCodegree_kCompl_GL_le (H : Finset (Finset V)) (I : ZMod T → Finset V) (j : ZMod T) :
    maxCodegree k (kCompl k (GL H I j)) ≤ maxCodegree k (kCompl k H) := by
  classical
  apply maxCodegree_le
  intro S₀ hS₀
  have hcard : (S₀.map (Function.Embedding.subtype fun v => v ∉ I j)).card = k - 1 := by
    rw [card_map, hS₀]
  refine le_trans ?_ (degree_le_maxCodegree (kCompl k H) hcard)
  unfold degree
  apply card_le_card_of_injOn (Finset.map (Function.Embedding.subtype fun v => v ∉ I j))
  · intro e₀ he₀
    rw [mem_coe, mem_filter] at he₀ ⊢
    obtain ⟨h1, h2⟩ := he₀
    unfold kCompl at h1 ⊢
    rw [mem_sdiff] at h1 ⊢
    refine ⟨⟨mem_completeKGraph.2 ?_, ?_⟩, map_subset_map.2 h2⟩
    · rw [card_map]
      exact mem_completeKGraph.1 h1.1
    · intro h3
      exact h1.2 (mem_filter.2 ⟨mem_univ _, h3⟩)
  · exact (Finset.map_injective _).injOn

/-! ## The outcome of the random assignment -/

/-- **From the packings and the conclusion of Lemma 2.2 to the data of
`Section4Construction`** (see the header of this file).

Here `ω` is the outcome of the random assignment, `Pstar` is the packing for the index `*`,
`Pk j` is the packing for the index `j ∈ Z_T` (on the vertex set `{v // v ∉ I j}`), and
`subF j r` is the factor `F'_r` on this vertex set, with the identification `g j r` of its
vertices with the vertices of the cycles of `F_r` which are not reserved.  The numbers `βS`,
`βL` and `βH` bound the codegrees of the edges outside the packings and of `\overline H`, and
the hypothesis `hdisj` says that every set is assigned to an index `j` with `e ⊆ V_j`. -/
theorem construction_of_outcome {ι : Type} [Fintype ι] [DecidableEq ι] {u : ℕ} (hk : 2 ≤ k)
    (hkb : k ≤ b)
    (hbn : b ≤ Fintype.card V) (hm : 0 < m)
    (H : Finset (Finset V)) (hH : IsKGraph k H) (F : ι → TightCycleFactor k V)
    (I : ZMod T → Finset V)
    (rows : (Fin (k - 1) → Fin m) → ι) (hrows : Function.Injective rows)
    (Res : ∀ r, Finset (Fin (F (rows r)).numCycles)) (hRes : ∀ r, (Res r).card * b = u)
    (hlen : ∀ r, ∀ ρ ∈ Res r, (F (rows r)).len ρ = b)
    (subF : ∀ (j : ZMod T) (_ : Fin (k - 1) → Fin m), TightCycleFactor k {v // v ∉ I j})
    (g : ∀ (j : ZMod T) (_ : Fin (k - 1) → Fin m), V → {v // v ∉ I j})
    (hg : ∀ j r, Set.InjOn (g j r) {v | (F (rows r)).cycleIndex v ∉ Res r})
    (hsubF : ∀ j r, (subF j r).edges =
      ((Res r)ᶜ.biUnion fun ρ => cycEdges k ((F (rows r)).cyc ρ)).image (Finset.image (g j r)))
    (ω : FunΩ (Finset V) (Option (Option (ZMod T))))
    (hdisj : ∀ (e : Finset V) (j : ZMod T), e.card = k → ω e = some (some j) →
      Disjoint e (I j))
    (Pstar : {i // ∀ r, rows r ≠ i} → Finset (Finset V))
    (hPstar : IsPacking (XS H ω) (fun i : {i // ∀ r, rows r ≠ i} => (F i.1).edges) Pstar)
    (Pk : ∀ j : ZMod T, {r : Fin (k - 1) → Fin m // label T r = j} →
      Finset (Finset {v // v ∉ I j}))
    (hPk : ∀ j, IsPacking (XL H I j ω)
      (fun r : {r : Fin (k - 1) → Fin m // label T r = j} => (subF j r.1).edges) (Pk j))
    (ε βS βL βH : ℝ)
    (hLS : (maxCodegree k (XS H ω \ univ.biUnion Pstar) : ℝ) ≤ βS)
    (hLL : ∀ j, (maxCodegree k (XL H I j ω \ univ.biUnion (Pk j)) : ℝ) ≤ βL)
    (hLH : (maxCodegree k (kCompl k H) : ℝ) ≤ βH)
    (hβ : βS + (T : ℝ) * βL + βH ≤ ε * (Fintype.card V : ℝ))
    (hdec : ∀ H' : Finset ((T4 k b).CEdge (U4 V k m)),
      (T4 k b).Perturbed (cl4 V k b m) ε (Fintype.card V)
        ((T4 k b).randomHost (cl4 V k b m) (host4 b (Irow (k := k) (m := m) I) ∅)
          (fun f => f.1) (sel4 ω)) H' →
      (T4 k b).IntegerSpan (cl4 V k b m) H' → (T4 k b).HasDecomposition (cl4 V k b m) H') :
    ∃ P : ι → Finset (Finset V), (∀ i, P i ⊆ H) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i, (∀ r, rows r ≠ i) → IsCopy (P i) (F i).edges) ∧
      (∀ r, IsPartialCopy k b u (F (rows r)) (Irow I r) (P (rows r))) ∧
      ((T4 k b).IntegerSpan (cl4 V k b m)
          (host4 b (Irow (k := k) (m := m) I) (H \ univ.biUnion P)) →
        (T4 k b).HasDecomposition (cl4 V k b m)
          (host4 b (Irow (k := k) (m := m) I) (H \ univ.biUnion P))) := by
  classical
  -- the packings of the chosen rows, as subgraphs of `H`
  let PV : ∀ j : ZMod T, {r : Fin (k - 1) → Fin m // label T r = j} → Finset (Finset V) :=
    fun j r => (Pk j r).image (Finset.map (Function.Embedding.subtype _))
  let Pch : (Fin (k - 1) → Fin m) → Finset (Finset V) := fun r => PV (label T r) ⟨r, rfl⟩
  have hPch : ∀ (r : Fin (k - 1) → Fin m) (j : ZMod T) (hr : label T r = j),
      Pch r = PV j ⟨r, hr⟩ := by
    intro r j hr
    subst hr
    rfl
  let P : ι → Finset (Finset V) := fun i =>
    if h : ∃ r, rows r = i then Pch (Classical.choose h)
    else Pstar ⟨i, fun r hr => h ⟨r, hr⟩⟩
  have hP1 : ∀ r, P (rows r) = Pch r := by
    intro r
    have h : ∃ r', rows r' = rows r := ⟨r, rfl⟩
    show (if h : ∃ r', rows r' = rows r then Pch (Classical.choose h)
      else Pstar ⟨rows r, fun r' hr => h ⟨r', hr⟩⟩) = Pch r
    rw [dite_eq_left h, hrows (Classical.choose_spec h)]
  have hP2 : ∀ (i : ι) (hi : ∀ r, rows r ≠ i), P i = Pstar ⟨i, hi⟩ := by
    intro i hi
    have h : ¬ ∃ r, rows r = i := fun ⟨r, hr⟩ => hi r hr
    show (if h : ∃ r, rows r = i then Pch (Classical.choose h)
      else Pstar ⟨i, fun r hr => h ⟨r, hr⟩⟩) = Pstar ⟨i, hi⟩
    rw [dite_eq_right h]
  -- the members of the packings are edges of `H` which are assigned to an index
  have hPVmem : ∀ (j : ZMod T) (r : {r : Fin (k - 1) → Fin m // label T r = j})
      (e : Finset V), e ∈ PV j r → e ∈ H ∧ ω e = some (some j) := by
    intro j r e he
    obtain ⟨e₀, he₀, rfl⟩ := mem_image.1 he
    have h1 := (hPk j).1 r he₀
    unfold XL at h1
    rw [mem_filter] at h1
    exact ⟨(mem_filter.1 h1.1).2, h1.2⟩
  have hPstarmem : ∀ (i : {i // ∀ r, rows r ≠ i}) (e : Finset V), e ∈ Pstar i →
      e ∈ H ∧ ω e = some none := by
    intro i e he
    have h1 := hPstar.1 i he
    unfold XS at h1
    exact mem_filter.1 h1
  have hPmem : ∀ (i : ι) (e : Finset V), e ∈ P i → e ∈ H ∧ ω e ≠ none := by
    intro i e he
    by_cases hi : ∃ r, rows r = i
    · obtain ⟨r, rfl⟩ := hi
      rw [hP1 r] at he
      obtain ⟨h1, h2⟩ := hPVmem _ _ e he
      exact ⟨h1, by rw [h2]; simp⟩
    · have hi' : ∀ r, rows r ≠ i := fun r hr => hi ⟨r, hr⟩
      rw [hP2 i hi'] at he
      obtain ⟨h1, h2⟩ := hPstarmem _ e he
      exact ⟨h1, by rw [h2]; simp⟩
  -- the packings are pairwise edge-disjoint
  have hPdisj : ∀ i i', i ≠ i' → Disjoint (P i) (P i') := by
    intro i i' hii'
    rw [disjoint_left]
    intro e he he'
    by_cases hi : ∃ r, rows r = i
    · obtain ⟨r, rfl⟩ := hi
      by_cases hi' : ∃ r', rows r' = i'
      · obtain ⟨r', rfl⟩ := hi'
        rw [hP1 r] at he
        rw [hP1 r'] at he'
        obtain ⟨-, h2⟩ := hPVmem _ _ e he
        obtain ⟨-, h2'⟩ := hPVmem _ _ e he'
        have h6 : label T r = label T r' := by
          rw [h2] at h2'
          simpa using h2'
        rw [hPch r' (label T r) h6.symm] at he'
        have he1 : e ∈ PV (label T r) ⟨r, rfl⟩ := he
        obtain ⟨e₀, he₀, h3⟩ := mem_image.1 he1
        obtain ⟨e₀', he₀', h3'⟩ := mem_image.1 he'
        have h4 : e₀ = e₀' := Finset.map_injective _ (h3.trans h3'.symm)
        have hne : (⟨r, rfl⟩ : {r₁ : Fin (k - 1) → Fin m // label T r₁ = label T r}) ≠
            ⟨r', h6.symm⟩ := by
          intro h5
          apply hii'
          have h7 : r = r' := congrArg Subtype.val h5
          rw [h7]
        exact disjoint_left.1 ((hPk (label T r)).2.2 _ _ hne) he₀ (h4 ▸ he₀')
      · have hi'' : ∀ r', rows r' ≠ i' := fun r' hr => hi' ⟨r', hr⟩
        rw [hP1 r] at he
        rw [hP2 i' hi''] at he'
        obtain ⟨-, h2⟩ := hPVmem _ _ e he
        obtain ⟨-, h2'⟩ := hPstarmem _ e he'
        rw [h2] at h2'
        simp at h2'
    · have hi'' : ∀ r, rows r ≠ i := fun r hr => hi ⟨r, hr⟩
      rw [hP2 i hi''] at he
      by_cases hi' : ∃ r', rows r' = i'
      · obtain ⟨r', rfl⟩ := hi'
        rw [hP1 r'] at he'
        obtain ⟨-, h2⟩ := hPstarmem _ e he
        obtain ⟨-, h2'⟩ := hPVmem _ _ e he'
        rw [h2] at h2'
        simp at h2'
      · have hi''' : ∀ r', rows r' ≠ i' := fun r' hr => hi' ⟨r', hr⟩
        rw [hP2 i' hi'''] at he'
        have hne : (⟨i, hi''⟩ : {i // ∀ r, rows r ≠ i}) ≠ ⟨i', hi'''⟩ := by
          intro h5
          exact hii' (congrArg Subtype.val h5)
        exact disjoint_left.1 (hPstar.2.2 _ _ hne) he he'
  -- the copies
  have hcopy : ∀ i, (∀ r, rows r ≠ i) → IsCopy (P i) (F i).edges := by
    intro i hi
    rw [hP2 i hi]
    exact hPstar.2.1 ⟨i, hi⟩
  have hpart : ∀ r, IsPartialCopy k b u (F (rows r)) (Irow I r) (P (rows r)) := by
    intro r
    obtain ⟨φ, hφ⟩ := (hPk (label T r)).2.1 ⟨r, rfl⟩
    have hφ' : Pk (label T r) ⟨r, rfl⟩ =
        (subF (label T r) r).edges.image (Finset.map φ.toEmbedding) := hφ
    refine ⟨Res r, hRes r, hlen r,
      fun v => ((φ (g (label T r) r v) : {v // v ∉ I (label T r)}) : V), ?_, ?_, ?_⟩
    · intro v hv v' hv' h
      have h1 : φ (g (label T r) r v) = φ (g (label T r) r v') := Subtype.ext h
      exact hg _ r hv hv' (φ.injective h1)
    · intro v _
      exact (φ (g (label T r) r v)).2
    · rw [hP1 r]
      show (Pk (label T r) ⟨r, rfl⟩).image (Finset.map (Function.Embedding.subtype _)) = _
      rw [hφ', hsubF, image_image, image_image]
      apply image_congr
      intro e _
      show ((e.image (g (label T r) r)).map φ.toEmbedding).map
        (Function.Embedding.subtype _) = e.image _
      rw [map_eq_image, map_eq_image, image_image, image_image]
      rfl
  refine ⟨P, fun i e he => (hPmem i e he).1, hPdisj, hcopy, hpart, ?_⟩
  refine hdec _ ?_
  -- "This changes `o(n)` edges on every line"
  set IR : (Fin (k - 1) → Fin m) → Finset V := Irow I with hIR
  set H₀ := (T4 k b).randomHost (cl4 V k b m) (host4 b IR ∅) (fun f => f.1) (sel4 ω) with hH₀
  set H' := host4 b IR (H \ univ.biUnion P) with hH'
  -- the edges outside the packings, and the `k`-sets outside `H`
  set LS : Finset (Finset V) := XS H ω \ univ.biUnion Pstar with hLSdef
  set LL : ZMod T → Finset (Finset V) := fun j =>
    (XL H I j ω \ univ.biUnion (Pk j)).image (Finset.map (Function.Embedding.subtype _))
    with hLLdef
  set D : Finset (Finset V) := LS ∪ univ.biUnion LL ∪ kCompl k H with hD
  have hβS : 0 ≤ βS := le_trans (Nat.cast_nonneg _) hLS
  have hβL : 0 ≤ βL := le_trans (Nat.cast_nonneg _) (hLL 0)
  have hβH : 0 ≤ βH := le_trans (Nat.cast_nonneg _) hLH
  have hεn : 0 ≤ ε * (Fintype.card V : ℝ) :=
    le_trans (add_nonneg (add_nonneg hβS (mul_nonneg (Nat.cast_nonneg _) hβL)) hβH) hβ
  -- every edge in which the host and the random host differ is the edge of colour `P` on a
  -- member of `L` or on a `k`-set outside `H`
  have hA : ∀ f ∈ (H' \ H₀) ∪ (H₀ \ H'), ∃ e ∈ D, f = pE k b m e := by
    intro f hf
    rcases mem_union.1 hf with hf | hf
    · obtain ⟨hf1, hf2⟩ := mem_sdiff.1 hf
      rcases mem_host4.1 hf1 with ⟨e, he, rfl⟩ | ⟨r, v, hv, rfl⟩
      · obtain ⟨heH, heP⟩ := mem_sdiff.1 he
        have hek : e.card = k := hH e heH
        have hω : ω e ≠ none := by
          intro h1
          exact hf2 ((mem_randomHost hk hkb hbn hm IR ω _).2 (Or.inr ⟨e, hek, h1, rfl⟩))
        refine ⟨e, ?_, rfl⟩
        rcases hωe : ω e with _ | i
        · exact absurd hωe hω
        · rcases i with _ | j
          · refine mem_union_left _ (mem_union_left _
              (mem_sdiff.2 ⟨mem_filter.2 ⟨heH, hωe⟩, ?_⟩))
            intro h1
            obtain ⟨i₁, -, hi₁⟩ := mem_biUnion.1 h1
            apply heP
            refine mem_biUnion.2 ⟨i₁.1, mem_univ _, ?_⟩
            rw [hP2 i₁.1 i₁.2]
            exact hi₁
          · have hdj := hdisj e j hek hωe
            set e₀ : Finset {v // v ∉ I j} := e.subtype (fun v => v ∉ I j) with he₀
            have he₀map : e₀.map (Function.Embedding.subtype _) = e := by
              rw [he₀, subtype_map]
              apply filter_true_of_mem
              intro v hv hvI
              exact disjoint_left.1 hdj hv hvI
            refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ _, ?_⟩))
            refine mem_image.2 ⟨e₀, mem_sdiff.2 ⟨?_, ?_⟩, he₀map⟩
            · unfold XL GL
              rw [mem_filter, mem_filter, he₀map]
              exact ⟨⟨mem_univ _, heH⟩, hωe⟩
            · intro h1
              obtain ⟨r₁, -, hr₁⟩ := mem_biUnion.1 h1
              apply heP
              refine mem_biUnion.2 ⟨rows r₁.1, mem_univ _, ?_⟩
              rw [hP1 r₁.1, hPch r₁.1 j r₁.2]
              exact mem_image.2 ⟨e₀, hr₁, he₀map⟩
      · exact absurd ((mem_randomHost hk hkb hbn hm IR ω _).2
          (Or.inl ((xE_mem_host4 b).2 hv))) hf2
    · obtain ⟨hf1, hf2⟩ := mem_sdiff.1 hf
      rcases (mem_randomHost hk hkb hbn hm IR ω f).1 hf1 with h1 | ⟨e, hek, hωe, rfl⟩
      · obtain ⟨r, v, hv, rfl⟩ := mem_host4_empty.1 h1
        exact absurd ((xE_mem_host4 b).2 hv) hf2
      · refine ⟨e, mem_union_right _ (mem_sdiff.2 ⟨mem_completeKGraph.2 hek, ?_⟩), rfl⟩
        intro heH
        apply hf2
        refine (pE_mem_host4 b).2 (mem_sdiff.2 ⟨heH, ?_⟩)
        intro h1
        obtain ⟨i₁, -, hi₁⟩ := mem_biUnion.1 h1
        exact (hPmem i₁ e hi₁).2 hωe
  refine ⟨?_, ?_⟩
  · -- "only possible edges of main colours are added"
    intro f hf
    obtain ⟨hf1, hf2⟩ := mem_sdiff.1 hf
    rcases mem_host4.1 hf1 with ⟨e, he, rfl⟩ | ⟨r, v, hv, rfl⟩
    · exact ⟨possible_pE hk hkb hbn hm e (hH e (mem_sdiff.1 he).1), rfl⟩
    · exact absurd ((mem_randomHost hk hkb hbn hm IR ω _).2
        (Or.inl ((xE_mem_host4 b).2 hv))) hf2
  · intro s₀ κ c
    set S : Finset V := unInl s₀ with hS
    refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn
      (t := D.filter fun e => S ⊆ e ∧ S.card = k - 1) (fun f => unInl f.1) ?_ ?_)) ?_
    · intro f hf
      obtain ⟨hfSym, hfline⟩ := (mem_filter' _).1 (mem_coe.1 hf)
      obtain ⟨e, heD, rfl⟩ := hA f hfSym
      obtain ⟨hposs, -, u', hu', -, hins⟩ := hfline
      have hek : e.card = k := by
        obtain ⟨e'', he'', h⟩ := possible_false hk hkb hposs rfl
        rw [pE_injective b h]
        exact he''
      have hins' : e.map Function.Embedding.inl = insert u' s₀ := hins
      have hsub : s₀ ⊆ univ.map Function.Embedding.inl := by
        intro w hw
        have h1 : w ∈ e.map Function.Embedding.inl := by
          rw [hins']
          exact mem_insert_of_mem hw
        obtain ⟨v, -, rfl⟩ := mem_map.1 h1
        exact mem_map_of_mem _ (mem_univ v)
      refine mem_coe.2 (mem_filter.2 ⟨?_, ?_, ?_⟩)
      · show unInl (e.map Function.Embedding.inl) ∈ D
        rw [unInl_map]
        exact heD
      · show S ⊆ unInl (e.map Function.Embedding.inl)
        rw [unInl_map]
        intro v hv
        have h1 : (Sum.inl v : U4 V k m) ∈ s₀ := (mem_filter.1 hv).2
        have h2 : (Function.Embedding.inl v : U4 V k m) ∈ e.map Function.Embedding.inl := by
          rw [hins']
          exact mem_insert_of_mem h1
        exact (mem_map' _).1 h2
      · have h1 := congrArg Finset.card (map_unInl hsub)
        rw [card_map, ← hS] at h1
        have h2 := congrArg Finset.card hins'
        rw [card_map, card_insert_of_notMem hu', hek] at h2
        omega
    · intro f hf f' hf' h
      obtain ⟨hfSym, -⟩ := (mem_filter' _).1 (mem_coe.1 hf)
      obtain ⟨hfSym', -⟩ := (mem_filter' _).1 (mem_coe.1 hf')
      obtain ⟨e, -, rfl⟩ := hA f hfSym
      obtain ⟨e', -, rfl⟩ := hA f' hfSym'
      have h1 : unInl (e.map Function.Embedding.inl) =
          unInl (e'.map Function.Embedding.inl) := h
      rw [unInl_map, unInl_map] at h1
      rw [h1]
    · by_cases hSk : S.card = k - 1
      · have h1 : (D.filter fun e => S ⊆ e ∧ S.card = k - 1) = D.filter fun e => S ⊆ e := by
          apply filter_congr
          intro e _
          exact ⟨fun h => h.1, fun h => ⟨h, hSk⟩⟩
        rw [h1]
        have h2 : (D.filter fun e => S ⊆ e).card = degree D S := rfl
        rw [h2]
        have h3 : degree D S ≤ maxCodegree k LS +
            ∑ j : ZMod T, maxCodegree k (XL H I j ω \ univ.biUnion (Pk j)) +
            maxCodegree k (kCompl k H) := by
          refine (degree_union_le _ _ S).trans (add_le_add ((degree_union_le _ _ S).trans
            (add_le_add (degree_le_maxCodegree _ hSk) ?_)) (degree_le_maxCodegree _ hSk))
          refine (degree_biUnion_le _ _ S).trans (sum_le_sum ?_)
          intro j _
          exact degree_image_map_subtype_le _ S hSk
        have h4 : (degree D S : ℝ) ≤ (maxCodegree k LS : ℝ) +
            ∑ j : ZMod T, (maxCodegree k (XL H I j ω \ univ.biUnion (Pk j)) : ℝ) +
            (maxCodegree k (kCompl k H) : ℝ) := by
          exact_mod_cast h3
        have h5 : ∑ j : ZMod T, (maxCodegree k (XL H I j ω \ univ.biUnion (Pk j)) : ℝ) ≤
            (T : ℝ) * βL := by
          calc ∑ j : ZMod T, (maxCodegree k (XL H I j ω \ univ.biUnion (Pk j)) : ℝ)
              ≤ ∑ _j : ZMod T, βL := sum_le_sum fun j _ => hLL j
            _ = (T : ℝ) * βL := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        linarith
      · have h1 : (D.filter fun e => S ⊆ e ∧ S.card = k - 1) = ∅ := by
          apply filter_eq_empty_iff.2
          intro e _ h
          exact hSk h.2
        rw [h1, card_empty, Nat.cast_zero]
        exact hεn

end TCF.Section4
