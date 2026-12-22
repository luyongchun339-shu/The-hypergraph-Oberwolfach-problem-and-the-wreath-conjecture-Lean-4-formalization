/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section4Conditions.lean`: Section 4 of the paper, "Proof of Lemma 3.1" — the conditions
of Lemma 2.2 for the design of Section 4.

"We verify conditions (i) and (ii) of Lemma 2.2 and prepare condition (iii).  For (i), consider
first a clone of a position in `V`.  The requirements of colour `X` which it completes involve a
bounded number of chosen rows, and they are satisfied by every vertex which lies in the sets
`I_j` of the labels `j` of these rows.  By (R2), there are `Ω(n)` such vertices.  Consider now a
clone of the position in one of the row classes.  Each requirement of colour `X` which it
completes consists of a vertex `v ∈ V` and of elements of the other row classes, and an element
`x` of the row class satisfies it if and only if `v ∈ I_{x+d}`, where `d` is the residue of the
sum of these elements modulo `T` and `x` is reduced modulo `T`.  By (R3), this holds for all
these requirements for `Ω(T)` residues of `x`, each of which belongs to `m/T` elements of the
row class.  In both cases, only a bounded number of the `Ω(n)` vertices found have been used
before.  Condition (ii) holds, since distinct windows of injectively placed clones are distinct
subsets of `V`.  For (iii), every placement whose edges of colour `X` belong to the host
receives the weight `u/(b(u)_b)`.  …  An edge of colour `X` lies in `b(u-1)_{b-1}` such
placements, so the weights of the placements which contain it sum to `1`.  Now let `e` be a
`k`-subset of `V`, and let `r` be a chosen row with `e ⊆ I(r)`.  The edge of colour `P` on `e`
lies in `b k! (u-k)_{b-k}` such placements with row `r`, whose weights sum to
`u k!/(u)_k = w_u`.  There are `(B/T) a_e` such rows `r`.  Hence, the weights of all placements
which contain the edge of colour `P` on `e` sum to `W(e)`".

In this file, `I : ZMod T → Finset V` are the sets `I_j`, and `Irow I r = I (label T r)` is the
set `I(r) = I_{ℓ(r)}` of the row `r`.  The host edges of colour `X` are `host4 b (Irow I) ∅`.

* `auxExtension_T4`: condition (i), from (R2) and (R3);
* `decodeInjective_T4`: condition (ii);
* `weightCondition_T4`: condition (iii), where the probability `π` of the edge of colour `P` on
  `e` is given and assumed to be close to `W(e)`;
* `randomHostSetting_T4`: the design is an instance of the setting of Lemma 2.2.
-/
module

public import TightCycleFactors.Section4Design
public import TightCycleFactors.Section4Assembly
public import TightCycleFactors.Section4Count
public import TightCycleFactors.FinProb

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section4

open Design FinProb

/-- If `f` is injective, then all but at most `|S|` elements `a` of `G` satisfy `f a ∉ S`. -/
lemma card_filter_notMem_ge {α β : Type*} [DecidableEq β] (G : Finset α) (S : Finset β)
    (f : α → β) (hf : Function.Injective f) :
    G.card ≤ (G.filter fun a => f a ∉ S).card + S.card := by
  classical
  have h := card_filter_add_card_filter_not (s := G) (fun a => f a ∉ S)
  have h2 : (G.filter fun a => ¬ f a ∉ S).card ≤ S.card := by
    apply card_le_card_of_injOn f
    · intro a ha
      rw [mem_coe, mem_filter] at ha
      exact mem_coe.2 (not_not.1 ha.2)
    · exact hf.injOn
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {k b m T : ℕ} [NeZero b] [NeZero T]

/-- "We shall embed the reserved cycles of row `r` on `I(r) = I_{ℓ(r)}`". -/
def Irow (I : ZMod T → Finset V) (r : Fin (k - 1) → Fin m) : Finset V :=
  I (label T r)

/-- The set of the vertices of `V` in a set of vertices of the design. -/
def unInl (s : Finset (U4 V k m)) : Finset V :=
  univ.filter fun v => (Sum.inl v : U4 V k m) ∈ s

lemma unInl_map (e : Finset V) :
    unInl (e.map Function.Embedding.inl : Finset (U4 V k m)) = e := by
  ext v
  simp [unInl]

/-! ## The possible edges -/

lemma exists_cyc_window (hk : 2 ≤ k) (hkb : k ≤ b) (hbn : b ≤ Fintype.card V) (e : Finset V)
    (he : e.card = k) (x : V) (hx : x ∈ e) :
    ∃ c : ZMod b → V, Function.Injective c ∧ cycWindow k c 0 = e ∧
      c ((1 : ℕ) : ZMod b) = x := by
  have hcard : b - k ≤ (univ \ e).card := by
    rw [card_sdiff_of_subset (subset_univ e), card_univ, he]
    omega
  obtain ⟨F, hFsub, hFcard⟩ := exists_subset_card_eq hcard
  have hdisj : Disjoint e F := by
    rw [disjoint_left]
    intro v hv hvF
    exact (mem_sdiff.1 (hFsub hvF)).2 hv
  obtain ⟨c, hc, h1, h2, h3, -⟩ := exists_cyclic_order hk hkb e F x he hx hFcard hdisj
  exact ⟨c, hc, window_zero_eq h1 h2, h3⟩

/-- Every edge of colour `P` on a `k`-subset of `V` is possible. -/
lemma possible_pE (hk : 2 ≤ k) (hkb : k ≤ b) (hbn : b ≤ Fintype.card V) (hm : 0 < m)
    (e : Finset V) (he : e.card = k) : (T4 k b).Possible (cl4 V k b m) (pE k b m e) := by
  obtain ⟨x, hx⟩ : e.Nonempty := card_pos.1 (by omega)
  obtain ⟨c, hc, hwin, -⟩ := exists_cyc_window hk hkb hbn e he x hx
  refine ⟨(), place b c hc (fun _ => ⟨0, hm⟩), ?_⟩
  rw [mem_pEdges_place b hk hkb hc]
  exact Or.inl ⟨0, by rw [hwin]⟩

/-- Every edge of colour `X` on a set `{v} ∪ r` is possible. -/
lemma possible_xE (hk : 2 ≤ k) (hkb : k ≤ b) (hbn : b ≤ Fintype.card V) (v : V)
    (r : Fin (k - 1) → Fin m) : (T4 k b).Possible (cl4 V k b m) (xE b v r) := by
  obtain ⟨e, hve, -, he⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.2 (mem_univ v) : ({v} : Finset V) ⊆ univ)
    (by rw [card_singleton]; omega) (by rw [card_univ]; omega : k ≤ (univ : Finset V).card)
  obtain ⟨c, hc, -, hx⟩ := exists_cyc_window hk hkb hbn e he v (singleton_subset_iff.1 hve)
  refine ⟨(), place b c hc r, ?_⟩
  rw [mem_pEdges_place b hk hkb hc]
  exact Or.inr ⟨((1 : ℕ) : ZMod b), by rw [hx]⟩

/-- "Every `k`-subset of `V` has a single encoding, namely the edge of colour `P` on it": the
possible edges of the main colour `P` are the edges of colour `P` on the `k`-subsets of `V`. -/
lemma possible_false (hk : 2 ≤ k) (hkb : k ≤ b) {f : (T4 k b).CEdge (U4 V k m)}
    (hf : (T4 k b).Possible (cl4 V k b m) f) (hc : f.2 = false) :
    ∃ e : Finset V, e.card = k ∧ f = pE k b m e := by
  obtain ⟨τ, φ, hφ⟩ := hf
  obtain ⟨c, hcinj, r, rfl⟩ := placement_eq_place b φ
  rw [mem_pEdges_place b hk hkb hcinj] at hφ
  rcases hφ with ⟨z, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨_, card_cycWindow hcinj hkb z, rfl⟩
  · have h1 : true = false := hc
    cases h1

lemma mem_host4_empty {IR : (Fin (k - 1) → Fin m) → Finset V}
    {f : (T4 k b).CEdge (U4 V k m)} :
    f ∈ host4 b IR ∅ ↔ ∃ r v, v ∈ IR r ∧ f = xE b v r := by
  unfold host4
  rw [image_empty, empty_union, mem_biUnion]
  constructor
  · rintro ⟨r, -, hf⟩
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hf
    exact ⟨r, v, hv, rfl⟩
  · rintro ⟨r, v, hv, rfl⟩
    exact ⟨r, mem_univ _, mem_image_of_mem _ hv⟩

lemma cl4_eq_none {w : U4 V k m} (h : cl4 V k b m w = none) : ∃ v : V, w = Sum.inl v := by
  rcases w with v | p
  · exact ⟨v, rfl⟩
  · simp [cl4] at h

lemma cl4_eq_some {w : U4 V k m} {i : Fin (k - 1)} (h : cl4 V k b m w = some i) :
    ∃ t : Fin m, w = Sum.inr (i, t) := by
  rcases w with v | ⟨i', t⟩
  · simp [cl4] at h
  · simp only [cl4, Sum.elim_inr, Option.some.injEq] at h
    rw [← h]
    exact ⟨t, rfl⟩

/-! ## The setting of Lemma 2.2 -/

/-- The design of Section 4 is an instance of the setting of the random host of Lemma 2.2: the
set `V` is a class, every possible edge of the main colour `P` decodes to its `k`-subset of `V`,
and "every `k`-subset of `V` has a single encoding".  Here `πR e` is the probability with which
the edge of colour `P` on `e` is selected. -/
theorem randomHostSetting_T4 (hk : 2 ≤ k) (hkb : k ≤ b) (hbn : b ≤ Fintype.card V)
    (IR : (Fin (k - 1) → Fin m) → Finset V) (πR : Finset V → ℝ) (c₀ C₀ cπ : ℝ)
    (hc₀ : c₀ ≤ 1) (hC₀ : 1 ≤ C₀) (hm1 : c₀ * (Fintype.card V : ℝ) ≤ (m : ℝ))
    (hm2 : (m : ℝ) ≤ C₀ * (Fintype.card V : ℝ))
    (hπ : ∀ e : Finset V, e.card = k → cπ ≤ πR e)
    (hπ1 : ∀ e : Finset V, e.card = k → πR e ≤ 1) :
    (T4 k b).RandomHostSetting (cl4 V k b m) (Fintype.card V)
      (univ.map Function.Embedding.inl) (host4 b IR ∅) (fun f => f.1)
      (fun f => πR (unInl f.1)) c₀ C₀ cπ 1 where
  V_union := by
    intro w w' h hw
    rw [mem_map] at hw ⊢
    obtain ⟨v, -, rfl⟩ := hw
    rcases w' with v' | p
    · exact ⟨v', mem_univ _, rfl⟩
    · simp [cl4] at h
  card_V := by rw [card_map, card_univ]
  class_size := by
    classical
    have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    intro κ
    rcases κ with _ | i
    · have h1 : (univ.filter fun w : U4 V k m => cl4 V k b m w = none) =
          univ.map Function.Embedding.inl := by
        ext w
        rw [mem_filter, mem_map]
        constructor
        · rintro ⟨-, hw⟩
          obtain ⟨v, rfl⟩ := cl4_eq_none hw
          exact ⟨v, mem_univ _, rfl⟩
        · rintro ⟨v, -, rfl⟩
          exact ⟨mem_univ _, rfl⟩
      have h2 : ((univ.filter fun w : U4 V k m => cl4 V k b m w = none).card : ℝ) =
          (Fintype.card V : ℝ) := by rw [h1, card_map, card_univ]
      constructor
      · refine le_trans ?_ (le_of_eq_of_le h2.symm (Nat.cast_le.2 (card_le_card ?_)))
        · calc c₀ * (Fintype.card V : ℝ) ≤ 1 * (Fintype.card V : ℝ) :=
                mul_le_mul_of_nonneg_right hc₀ hn0
            _ = (Fintype.card V : ℝ) := one_mul _
        · intro w hw
          exact (mem_filter' _).2 ⟨mem_univ _, (mem_filter.1 hw).2⟩
      · refine le_trans (le_of_le_of_eq (Nat.cast_le.2 (card_le_card ?_)) h2) ?_
        · intro w hw
          exact mem_filter.2 ⟨mem_univ _, ((mem_filter' _).1 hw).2⟩
        · calc (Fintype.card V : ℝ) = 1 * (Fintype.card V : ℝ) := (one_mul _).symm
            _ ≤ C₀ * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_right hC₀ hn0
    · have h1 : (univ.filter fun w : U4 V k m => cl4 V k b m w = some i) =
          univ.image fun t : Fin m => (Sum.inr (i, t) : U4 V k m) := by
        ext w
        rw [mem_filter, mem_image]
        constructor
        · rintro ⟨-, hw⟩
          obtain ⟨t, rfl⟩ := cl4_eq_some hw
          exact ⟨t, mem_univ _, rfl⟩
        · rintro ⟨t, -, rfl⟩
          exact ⟨mem_univ _, rfl⟩
      have h2 : ((univ.filter fun w : U4 V k m => cl4 V k b m w = some i).card : ℝ) =
          (m : ℝ) := by
        rw [h1, card_image_of_injective, card_univ, Fintype.card_fin]
        intro t t' h
        simpa using h
      constructor
      · refine le_trans hm1 (le_of_eq_of_le h2.symm (Nat.cast_le.2 (card_le_card ?_)))
        intro w hw
        exact (mem_filter' _).2 ⟨mem_univ _, (mem_filter.1 hw).2⟩
      · refine le_trans (le_of_le_of_eq (Nat.cast_le.2 (card_le_card ?_)) h2) hm2
        intro w hw
        exact mem_filter.2 ⟨mem_univ _, ((mem_filter' _).1 hw).2⟩
  aux_host := by
    intro f hf
    obtain ⟨r, v, -, rfl⟩ := mem_host4_empty.1 hf
    exact ⟨possible_xE hk hkb hbn v r, rfl⟩
  dec_spec := by
    intro f hf hc
    obtain ⟨e, he, rfl⟩ := possible_false hk hkb hf hc
    refine ⟨map_subset_map.2 (subset_univ e), ?_⟩
    show (e.map Function.Embedding.inl).card = k
    rw [card_map, he]
  enc_bounded := by
    intro e
    apply Finset.card_le_one.2
    intro f hf f' hf'
    unfold TemplateSystem.encodings at hf hf'
    obtain ⟨-, -, h1, h2⟩ := (mem_filter' _).1 hf
    obtain ⟨-, -, h1', h2'⟩ := (mem_filter' _).1 hf'
    exact Prod.ext (h2.trans h2'.symm) (h1.trans h1'.symm)
  π_lower := by
    intro f hf hc
    obtain ⟨e, he, rfl⟩ := possible_false hk hkb hf hc
    show cπ ≤ πR (unInl (e.map Function.Embedding.inl))
    rw [unInl_map]
    exact hπ e he
  π_sum := by
    intro e
    have h1 : ∀ f ∈ (T4 k b).encodings (cl4 V k b m) (fun f => f.1) e,
        πR (unInl f.1) ≤ 1 := by
      intro f hf
      unfold TemplateSystem.encodings at hf
      obtain ⟨-, hposs, hcol, -⟩ := (mem_filter' _).1 hf
      obtain ⟨e', he', rfl⟩ := possible_false hk hkb hposs hcol
      show πR (unInl (e'.map Function.Embedding.inl)) ≤ 1
      rw [unInl_map]
      exact hπ1 e' he'
    have h2 : ((T4 k b).encodings (cl4 V k b m) (fun f => f.1) e).card ≤ 1 := by
      apply Finset.card_le_one.2
      intro f hf f' hf'
      unfold TemplateSystem.encodings at hf hf'
      obtain ⟨-, -, h3, h4⟩ := (mem_filter' _).1 hf
      obtain ⟨-, -, h3', h4'⟩ := (mem_filter' _).1 hf'
      exact Prod.ext (h4.trans h4'.symm) (h3.trans h3'.symm)
    calc ∑ f ∈ (T4 k b).encodings (cl4 V k b m) (fun f => f.1) e, πR (unInl f.1)
        ≤ ∑ _f ∈ (T4 k b).encodings (cl4 V k b m) (fun f => f.1) e, (1 : ℝ) := sum_le_sum h1
      _ = (((T4 k b).encodings (cl4 V k b m) (fun f => f.1) e).card : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 1 := by exact_mod_cast h2

/-! ## Condition (i) -/

/-- The clones of a requirement of colour `X`: a clone of a position in `V` and one clone of
the position in each row class. -/
lemma xReq_clones {h : ℕ} (r : (T4 k b).Requirement () h) (hr : r.colour = true) :
    ∃ (y : ZMod b) (i : Fin h) (c : Fin (k - 1) → Fin h),
      r.clones = insert ((Sum.inl y, i) : (ZMod b ⊕ Fin (k - 1)) × Fin h)
        (univ.image fun i' : Fin (k - 1) =>
          ((Sum.inr i', c i') : (ZMod b ⊕ Fin (k - 1)) × Fin h)) := by
  classical
  have hcol : tCol k b (r.clones.image Prod.fst) = some true := by
    have h1 := r.col_eq
    rw [hr] at h1
    exact h1
  unfold tCol at hcol
  split_ifs at hcol with h1 h2
  · simp at hcol
  · obtain ⟨-, y, hy⟩ := h2
    have hmem : ∀ p : ZMod b ⊕ Fin (k - 1),
        p ∈ insert (Sum.inl y) (univ.map Function.Embedding.inr) →
        ∃ j : Fin h, (p, j) ∈ r.clones := by
      intro p hp
      rw [← hy] at hp
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      exact ⟨q.2, hq⟩
    obtain ⟨i, hi⟩ := hmem (Sum.inl y) (mem_insert_self _ _)
    have hc : ∀ i' : Fin (k - 1), ∃ j : Fin h,
        ((Sum.inr i' : ZMod b ⊕ Fin (k - 1)), j) ∈ r.clones :=
      fun i' => hmem _ (mem_insert_of_mem (mem_map_of_mem _ (mem_univ i')))
    choose c hc using hc
    refine ⟨y, i, c, ?_⟩
    ext q
    rw [mem_insert, mem_image]
    constructor
    · intro hq
      have hq1 : q.1 ∈ insert (Sum.inl y) (univ.map Function.Embedding.inr) := by
        rw [← hy]
        exact mem_image_of_mem _ hq
      rcases mem_insert.1 hq1 with h3 | h3
      · left
        exact r.inj hq hi h3
      · right
        obtain ⟨i', -, hi'⟩ := mem_map.1 h3
        exact ⟨i', mem_univ _, r.inj (hc i') hq hi'⟩
    · rintro (rfl | ⟨i', -, rfl⟩)
      · exact hi
      · exact hc i'

/-- The edge of a requirement of colour `X` whose clones are placed at the vertex `v` and at
the row `ρ`: the edge of colour `X` on `{v} ∪ ρ`. -/
lemma xReq_edge {h : ℕ} (r : (T4 k b).Requirement () h) (hr : r.colour = true) {y : ZMod b}
    {i : Fin h} {c : Fin (k - 1) → Fin h}
    (hcl : r.clones = insert ((Sum.inl y, i) : (ZMod b ⊕ Fin (k - 1)) × Fin h)
      (univ.image fun i' : Fin (k - 1) =>
        ((Sum.inr i', c i') : (ZMod b ⊕ Fin (k - 1)) × Fin h)))
    (ψ : (T4 k b).Clone () h → U4 V k m) (v : V) (ρ : Fin (k - 1) → Fin m)
    (hv : ψ (Sum.inl y, i) = Sum.inl v)
    (hρ : ∀ i', ψ (Sum.inr i', c i') = Sum.inr (i', ρ i')) :
    r.edge ψ = xE b v ρ := by
  show (r.clones.image ψ, r.colour) = (insert (Sum.inl v) (rowSet ρ), true)
  rw [hr, hcl, image_insert, image_image, hv]
  refine Prod.ext ?_ rfl
  show insert _ _ = insert _ _
  congr 1
  unfold rowSet
  apply image_congr
  intro i' _
  exact hρ i'

/-- **Condition (i) of Lemma 2.2** for the design of Section 4, from (R2) and (R3).

The requirements of colour `X` which a clone completes involve at most `h^{k-1}` rows (if it is
a clone of a position in `V`) or at most `b h^k` pairs `(v, d)` (if it is a clone of the position
in a row class), where `h` is the number of clones of each position; at most `(b + k - 1) h`
vertices "have been used before". -/
theorem auxExtension_T4 (hTm : T ∣ m) (hm : 0 < m) (hV : Nonempty V) (h : ℕ)
    (c c₃ : ℝ) (I : ZMod T → Finset V)
    (hR2 : ∀ J : Finset (ZMod T), J.card ≤ h ^ (k - 1) →
      c * (Fintype.card V : ℝ) ≤ ((univ.filter fun v => ∀ x ∈ J, v ∈ I x).card : ℝ))
    (hR3 : ∀ Q : Finset (V × ZMod T), Q.card ≤ b * (h * h ^ (k - 1)) →
      c * (T : ℝ) ≤ ((univ.filter fun x : ZMod T => ∀ q ∈ Q, q.1 ∈ I (x + q.2)).card : ℝ))
    (h1 : c₃ * (Fintype.card V : ℝ) ≤
      c * (Fintype.card V : ℝ) - (((b + (k - 1)) * h : ℕ) : ℝ))
    (h2 : c₃ * (Fintype.card V : ℝ) ≤ c * (m : ℝ) - (((b + (k - 1)) * h : ℕ) : ℝ)) :
    (T4 k b).AuxExtension (cl4 V k b m) h c₃ (Fintype.card V)
      (host4 b (Irow (k := k) (m := m) I) ∅) := by
  classical
  intro τ Z ψ hψinj hψcl x hxZ
  -- at most `(b + k - 1) h` vertices have been used before
  have hZcard : Z.card ≤ (b + (k - 1)) * h := by
    refine (card_le_univ Z).trans (le_of_eq ?_)
    show Fintype.card ((ZMod b ⊕ Fin (k - 1)) × Fin h) = _
    rw [Fintype.card_prod, Fintype.card_sum, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  have hZimg : (Z.image ψ).card ≤ (b + (k - 1)) * h := card_image_le.trans hZcard
  let proj : U4 V k m → Fin m := Sum.elim (fun _ => ⟨0, hm⟩) (fun p => p.2)
  obtain ⟨p, i⟩ := x
  rcases p with z | i₀
  · -- "consider first a clone of a position in `V`"
    let ρ : (Fin (k - 1) → Fin h) → (Fin (k - 1) → Fin m) :=
      fun cc i' => proj (ψ (Sum.inr i', cc i'))
    let J : Finset (ZMod T) := univ.image fun cc => label T (ρ cc)
    have hJ : J.card ≤ h ^ (k - 1) := by
      refine card_image_le.trans (le_of_eq ?_)
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    set Good : Finset V := univ.filter fun v => ∀ x' ∈ J, v ∈ I x' with hGood
    have hGoodcard := hR2 J hJ
    set G : Finset V := Good.filter fun v => (Sum.inl v : U4 V k m) ∉ Z.image ψ with hG
    have hGcard : Good.card ≤ G.card + (Z.image ψ).card :=
      card_filter_notMem_ge Good (Z.image ψ) Sum.inl Sum.inl_injective
    refine le_trans ?_ (Nat.cast_le.2 (card_le_card
      (s := G.image (Sum.inl : V → U4 V k m)) ?_))
    · rw [card_image_of_injective _ Sum.inl_injective]
      have h3 : (Good.card : ℝ) ≤ (G.card : ℝ) + (((b + (k - 1)) * h : ℕ) : ℝ) := by
        exact_mod_cast hGcard.trans (Nat.add_le_add_left hZimg _)
      linarith
    · intro w hw
      obtain ⟨v, hvG, rfl⟩ := mem_image.1 hw
      rw [hG, mem_filter, hGood, mem_filter] at hvG
      obtain ⟨⟨-, hvJ⟩, hvZ⟩ := hvG
      refine (mem_filter' _).2 ⟨mem_univ _, rfl, hvZ, ?_⟩
      intro r hr hxr hrZ
      have hr' : r.colour = true := hr
      obtain ⟨y, i₁, cc, hcl⟩ := xReq_clones r hr'
      have hne : ∀ i' : Fin (k - 1),
          ((Sum.inr i', cc i') : (ZMod b ⊕ Fin (k - 1)) × Fin h) ≠ (Sum.inl z, i) := by
        intro i' h3
        simp at h3
      have hx1 : ((Sum.inl y, i₁) : (ZMod b ⊕ Fin (k - 1)) × Fin h) = (Sum.inl z, i) := by
        rw [hcl, mem_insert, mem_image] at hxr
        rcases hxr with h3 | ⟨i', -, h3⟩
        · exact h3.symm
        · exact absurd h3 (hne i')
      have hinZ : ∀ i' : Fin (k - 1),
          ((Sum.inr i', cc i') : (ZMod b ⊕ Fin (k - 1)) × Fin h) ∈ Z := by
        intro i'
        have h3 : ((Sum.inr i', cc i') : (ZMod b ⊕ Fin (k - 1)) × Fin h) ∈ r.clones := by
          rw [hcl]
          exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i'))
        rcases mem_insert.1 (hrZ h3) with h4 | h4
        · exact absurd h4 (hne i')
        · exact h4
      have hρ : ∀ i', Function.update ψ (Sum.inl z, i) (Sum.inl v) (Sum.inr i', cc i') =
          Sum.inr (i', ρ cc i') := by
        intro i'
        rw [Function.update_of_ne (hne i')]
        obtain ⟨t, ht⟩ := cl4_eq_some (hψcl _ (hinZ i'))
        show ψ (Sum.inr i', cc i') = Sum.inr (i', proj (ψ (Sum.inr i', cc i')))
        rw [ht]
        rfl
      have hv' : Function.update ψ (Sum.inl z, i) (Sum.inl v) (Sum.inl y, i₁) = Sum.inl v := by
        rw [hx1, Function.update_self]
      rw [xReq_edge r hr' hcl _ v (ρ cc) hv' hρ, xE_mem_host4 b]
      exact hvJ _ (mem_image_of_mem _ (mem_univ cc))
  · -- "Consider now a clone of the position in one of the row classes."
    obtain ⟨v₀⟩ := hV
    let vproj : U4 V k m → V := Sum.elim id (fun _ => v₀)
    let dd : (Fin (k - 1) → Fin h) → ZMod T := fun cc =>
      ((∑ i' : {i' // i' ≠ i₀}, ((proj (ψ (Sum.inr (i' : Fin (k - 1)), cc i')) : Fin m) : ℕ) :
        ℕ) : ZMod T)
    let Q : Finset (V × ZMod T) :=
      univ.image fun p : ZMod b × Fin h × (Fin (k - 1) → Fin h) =>
        (vproj (ψ (Sum.inl p.1, p.2.1)), dd p.2.2)
    have hQ : Q.card ≤ b * (h * h ^ (k - 1)) := by
      refine card_image_le.trans (le_of_eq ?_)
      rw [card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    set GoodX : Finset (ZMod T) := univ.filter fun x' : ZMod T => ∀ q ∈ Q, q.1 ∈ I (x' + q.2)
      with hGoodX
    have hGoodXcard := hR3 Q hQ
    set Gt : Finset (Fin m) := univ.filter fun t : Fin m => ((t : ℕ) : ZMod T) ∈ GoodX
      with hGt
    have hGtcard : Gt.card = GoodX.card * (m / T) := by
      rw [hGt, card_eq_sum_card_fiberwise (f := fun t : Fin m => ((t : ℕ) : ZMod T))
        (t := GoodX) (fun t ht => by
          rw [mem_coe, mem_filter] at ht
          exact ht.2)]
      have h3 : ∀ x' ∈ GoodX, ((univ.filter fun t : Fin m => ((t : ℕ) : ZMod T) ∈ GoodX).filter
          fun t : Fin m => ((t : ℕ) : ZMod T) = x').card = m / T := by
        intro x' hx'
        rw [← card_filter_natCast_eq hTm x']
        congr 1
        ext t
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨-, h4⟩
          exact h4
        · intro h4
          exact ⟨h4 ▸ hx', h4⟩
      rw [sum_congr rfl h3, sum_const, smul_eq_mul]
    set G : Finset (Fin m) := Gt.filter fun t => (Sum.inr (i₀, t) : U4 V k m) ∉ Z.image ψ
      with hG
    have hinj : Function.Injective (fun t : Fin m => (Sum.inr (i₀, t) : U4 V k m)) := by
      intro t t' h3
      simpa using h3
    have hGcard : Gt.card ≤ G.card + (Z.image ψ).card :=
      card_filter_notMem_ge Gt (Z.image ψ) _ hinj
    refine le_trans ?_ (Nat.cast_le.2 (card_le_card
      (s := G.image fun t : Fin m => (Sum.inr (i₀, t) : U4 V k m)) ?_))
    · rw [card_image_of_injective _ hinj]
      have h3 : (Gt.card : ℝ) ≤ (G.card : ℝ) + (((b + (k - 1)) * h : ℕ) : ℝ) := by
        exact_mod_cast hGcard.trans (Nat.add_le_add_left hZimg _)
      have h4 : c * (m : ℝ) ≤ (Gt.card : ℝ) := by
        rw [hGtcard, Nat.cast_mul]
        have h5 : (T : ℝ) * ((m / T : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hTm
        calc c * (m : ℝ) = c * (T : ℝ) * ((m / T : ℕ) : ℝ) := by rw [mul_assoc, h5]
          _ ≤ (GoodX.card : ℝ) * ((m / T : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hGoodXcard (Nat.cast_nonneg _)
      linarith
    · intro w hw
      obtain ⟨t, htG, rfl⟩ := mem_image.1 hw
      rw [hG, mem_filter, hGt, mem_filter] at htG
      obtain ⟨⟨-, htX⟩, htZ⟩ := htG
      refine (mem_filter' _).2 ⟨mem_univ _, rfl, htZ, ?_⟩
      intro r hr hxr hrZ
      have hr' : r.colour = true := hr
      obtain ⟨y, j, cc, hcl⟩ := xReq_clones r hr'
      have hx1 : cc i₀ = i := by
        rw [hcl, mem_insert, mem_image] at hxr
        rcases hxr with h3 | ⟨i', -, h3⟩
        · simp at h3
        · simp only [Prod.mk.injEq, Sum.inr.injEq] at h3
          rw [← h3.1]
          exact h3.2
      have hyZ : ((Sum.inl y, j) : (ZMod b ⊕ Fin (k - 1)) × Fin h) ∈ Z := by
        have h3 : ((Sum.inl y, j) : (ZMod b ⊕ Fin (k - 1)) × Fin h) ∈ r.clones := by
          rw [hcl]
          exact mem_insert_self _ _
        rcases mem_insert.1 (hrZ h3) with h4 | h4
        · simp at h4
        · exact h4
      have hinZ : ∀ i' : Fin (k - 1), i' ≠ i₀ →
          ((Sum.inr i', cc i') : (ZMod b ⊕ Fin (k - 1)) × Fin h) ∈ Z := by
        intro i' hi'
        have h3 : ((Sum.inr i', cc i') : (ZMod b ⊕ Fin (k - 1)) × Fin h) ∈ r.clones := by
          rw [hcl]
          exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i'))
        rcases mem_insert.1 (hrZ h3) with h4 | h4
        · simp only [Prod.mk.injEq, Sum.inr.injEq] at h4
          exact absurd h4.1 hi'
        · exact h4
      obtain ⟨v, hv⟩ := cl4_eq_none (hψcl _ hyZ)
      set ρ' : Fin (k - 1) → Fin m :=
        Function.update (fun i' => proj (ψ (Sum.inr i', cc i'))) i₀ t with hρ'
      have hv' : Function.update ψ (Sum.inr i₀, i) (Sum.inr (i₀, t)) (Sum.inl y, j) =
          Sum.inl v := by
        rw [Function.update_of_ne (by simp), hv]
      have hρ : ∀ i', Function.update ψ (Sum.inr i₀, i) (Sum.inr (i₀, t)) (Sum.inr i', cc i') =
          Sum.inr (i', ρ' i') := by
        intro i'
        by_cases hi' : i' = i₀
        · rw [hi', hx1, Function.update_self, hρ', Function.update_self]
        · rw [Function.update_of_ne (by simp [hi']), hρ', Function.update_of_ne hi']
          obtain ⟨t', ht'⟩ := cl4_eq_some (hψcl _ (hinZ i' hi'))
          show ψ (Sum.inr i', cc i') = Sum.inr (i', proj (ψ (Sum.inr i', cc i')))
          rw [ht']
          rfl
      rw [xReq_edge r hr' hcl _ v ρ' hv' hρ, xE_mem_host4 b]
      show v ∈ I (label T ρ')
      rw [hρ', label_update]
      have hvQ : (v, dd cc) ∈ Q := by
        refine mem_image.2 ⟨(y, j, cc), mem_univ _, ?_⟩
        show (vproj (ψ (Sum.inl y, j)), dd cc) = (v, dd cc)
        rw [hv]
        rfl
      exact (mem_filter.1 htX).2 (v, dd cc) hvQ

/-! ## Condition (ii) -/

/-- **Condition (ii) of Lemma 2.2** for the design of Section 4: "distinct windows of
injectively placed clones are distinct subsets of `V`". -/
theorem decodeInjective_T4 (h : ℕ) :
    (T4 k b).DecodeInjective (cl4 V k b m) h (fun f => f.1) := by
  intro τ ψ r₁ r₂ _ _ hinj _ hne heq
  apply hne
  have h1 : r₁.clones.image ψ = r₂.clones.image ψ := heq
  ext x
  constructor
  · intro hx
    have h2 : ψ x ∈ r₂.clones.image ψ := h1 ▸ mem_image_of_mem ψ hx
    obtain ⟨x', hx', hxx'⟩ := mem_image.1 h2
    have h3 : x' = x :=
      hinj (mem_coe.2 (mem_union_right _ hx')) (mem_coe.2 (mem_union_left _ hx)) hxx'
    exact h3 ▸ hx'
  · intro hx
    have h2 : ψ x ∈ r₁.clones.image ψ := h1 ▸ mem_image_of_mem ψ hx
    obtain ⟨x', hx', hxx'⟩ := mem_image.1 h2
    have h3 : x' = x :=
      hinj (mem_coe.2 (mem_union_left _ hx')) (mem_coe.2 (mem_union_right _ hx)) hxx'
    exact h3 ▸ hx'

/-! ## Condition (iii) -/

/-- The placements of the template are given by the cyclic orders of `b` distinct vertices of
`V` and the rows. -/
noncomputable def placeEquiv (V : Type) [Fintype V] [DecidableEq V] (k b m : ℕ) [NeZero b] :
    (ZMod b ↪ V) × (Fin (k - 1) → Fin m) ≃ (T4 k b).Placement (cl4 V k b m) () :=
  Equiv.ofBijective (fun p => place b p.1 p.1.injective p.2) ⟨by
    rintro ⟨c, r⟩ ⟨c', r'⟩ h
    obtain ⟨h1, h2⟩ := place_inj (congrArg (Sigma.mk
      (β := fun τ : (T4 k b).Tmpl => (T4 k b).Placement (cl4 V k b m) τ) ()) h)
    exact Prod.ext (DFunLike.coe_injective h1) h2, by
    intro φ
    obtain ⟨c, hc, r, rfl⟩ := placement_eq_place b φ
    exact ⟨(⟨c, hc⟩, r), rfl⟩⟩

/-- "A placement whose edges of colour `X` belong to the host thus describes a copy of
`C^{(k)}_b` on vertices of `I(r)` for a chosen row `r`." -/
lemma auxAllowed_place (hk : 2 ≤ k) (hkb : k ≤ b) (IR : (Fin (k - 1) → Fin m) → Finset V)
    {c : ZMod b → V} (hc : Function.Injective c) (r : Fin (k - 1) → Fin m) :
    (T4 k b).AuxAllowed (cl4 V k b m) (host4 b IR ∅) (place b c hc r) ↔ ∀ y, c y ∈ IR r := by
  constructor
  · intro h y
    have h1 := h (xE b (c y) r) ((mem_pEdges_place b hk hkb hc r _).2 (Or.inr ⟨y, rfl⟩)) rfl
    exact (xE_mem_host4 b).1 h1
  · intro h f hf hcol
    rcases (mem_pEdges_place b hk hkb hc r f).1 hf with ⟨z, rfl⟩ | ⟨y, rfl⟩
    · have h1 : false = true := hcol
      cases h1
    · exact (xE_mem_host4 b).2 (h y)

/-- The sum of the weights of the placements which contain the coloured edge `f`, when every
placement has the weight `wt`: `wt` times the number of the cyclic orders `c` and rows `r` such
that the vertices of `c` lie in `I(r)` and `f` is an edge of the placement. -/
lemma auxWeightSum_T4 (hk : 2 ≤ k) (hkb : k ≤ b) (IR : (Fin (k - 1) → Fin m) → Finset V)
    (wt : ℝ) (f : (T4 k b).CEdge (U4 V k m))
    (Pr : (ZMod b ↪ V) × (Fin (k - 1) → Fin m) → Prop) [DecidablePred Pr]
    (hPr : ∀ p : (ZMod b ↪ V) × (Fin (k - 1) → Fin m),
      f ∈ (T4 k b).pEdges (cl4 V k b m) (place b p.1 p.1.injective p.2) ↔ Pr p) :
    (T4 k b).auxWeightSum (cl4 V k b m) (host4 b IR ∅) (fun _ _ => wt) f =
      wt * ((univ.filter fun p : (ZMod b ↪ V) × (Fin (k - 1) → Fin m) =>
        (∀ y, p.1 y ∈ IR p.2) ∧ Pr p).card : ℝ) := by
  classical
  have key : ∑ p : (ZMod b ↪ V) × (Fin (k - 1) → Fin m),
      (if (∀ y, p.1 y ∈ IR p.2) ∧ Pr p then wt else 0) =
      wt * ((univ.filter fun p : (ZMod b ↪ V) × (Fin (k - 1) → Fin m) =>
        (∀ y, p.1 y ∈ IR p.2) ∧ Pr p).card : ℝ) := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  rw [← key]
  unfold TemplateSystem.auxWeightSum
  rw [Fintype.sum_unique, ← Equiv.sum_comp (placeEquiv V k b m)]
  apply sum_congr rfl
  intro p _
  refine ite_congr' _ _ ?_ wt 0
  show (T4 k b).AuxAllowed (cl4 V k b m) (host4 b IR ∅) (place b p.1 p.1.injective p.2) ∧
    f ∈ (T4 k b).pEdges (cl4 V k b m) (place b p.1 p.1.injective p.2) ↔ _
  rw [auxAllowed_place hk hkb IR p.1.injective p.2, hPr p]

/-- "An edge of colour `X` lies in `b(u-1)_{b-1}` such placements, so the weights of the
placements which contain it sum to `1`." -/
lemma auxWeightSum_xE {u : ℕ} (hk : 2 ≤ k) (hkb : k ≤ b) (hbu : b ≤ u)
    (IR : (Fin (k - 1) → Fin m) → Finset V) (hIR : ∀ r, (IR r).card = u) (v : V)
    (r₀ : Fin (k - 1) → Fin m) (hv : v ∈ IR r₀) :
    (T4 k b).auxWeightSum (cl4 V k b m) (host4 b IR ∅) (fun _ _ => wt4 b u) (xE b v r₀) = 1 := by
  rw [auxWeightSum_T4 hk hkb IR (wt4 b u) (xE b v r₀) (fun p => p.2 = r₀ ∧ ∃ y, p.1 y = v) ?hPr]
  · have hcount : (univ.filter fun p : (ZMod b ↪ V) × (Fin (k - 1) → Fin m) =>
        (∀ y, p.1 y ∈ IR p.2) ∧ p.2 = r₀ ∧ ∃ y, p.1 y = v).card =
        (univ.filter fun c : ZMod b ↪ V => (∀ y, c y ∈ IR r₀) ∧ ∃ y, c y = v).card := by
      apply card_nbij' (fun p => p.1) (fun c => (c, r₀))
      · intro p hp
        rw [mem_coe, mem_filter] at hp ⊢
        obtain ⟨-, h1, h2, h3⟩ := hp
        exact ⟨mem_univ _, h2 ▸ h1, h3⟩
      · intro c hc
        rw [mem_coe, mem_filter] at hc ⊢
        exact ⟨mem_univ _, hc.2.1, rfl, hc.2.2⟩
      · intro p hp
        rw [mem_coe, mem_filter] at hp
        exact Prod.ext rfl hp.2.2.1.symm
      · intro c _
        rfl
    rw [hcount, wt4_mul_through hbu (IR r₀) (hIR r₀) v hv]
  · intro p
    rw [mem_pEdges_place b hk hkb p.1.injective p.2]
    constructor
    · rintro (⟨z, h⟩ | ⟨y, h⟩)
      · exact absurd h.symm (pE_ne_xE b _ v r₀)
      · obtain ⟨h1, h2⟩ := xE_inj b h
        exact ⟨h2.symm, y, h1.symm⟩
    · rintro ⟨h1, y, h2⟩
      exact Or.inr ⟨y, by rw [h1, h2]⟩

/-- "The edge of colour `P` on `e` lies in `b k! (u-k)_{b-k}` such placements with row `r`,
whose weights sum to `u k!/(u)_k = w_u`.  There are `(B/T) a_e` such rows `r`.  Hence, the
weights of all placements which contain the edge of colour `P` on `e` sum to `W(e)`", where
`W(e) = (B/T) w_u a_e` and `B/T = m^{k-2} · (m/T)`. -/
lemma auxWeightSum_pE {u : ℕ} (hk : 2 ≤ k) (hkb : k < b) (hbu : b ≤ u) (hTm : T ∣ m)
    (I : ZMod T → Finset V) (hI : ∀ x, (I x).card = u) (e : Finset V) (he : e.card = k) :
    (T4 k b).auxWeightSum (cl4 V k b m) (host4 b (Irow (k := k) (m := m) I) ∅)
        (fun _ _ => wt4 b u) (pE k b m e) =
      ((m ^ (k - 2) * (m / T) * (univ.filter fun x : ZMod T => e ⊆ I x).card : ℕ) : ℝ) *
        wN k u := by
  classical
  rw [auxWeightSum_T4 hk hkb.le (Irow I) (wt4 b u) (pE k b m e)
    (fun p => ∃ z, cycWindow k p.1 z = e) ?hPr]
  · have hfib : ((univ.filter fun p : (ZMod b ↪ V) × (Fin (k - 1) → Fin m) =>
        (∀ y, p.1 y ∈ Irow I p.2) ∧ ∃ z, cycWindow k p.1 z = e).card : ℝ) =
        ∑ r : Fin (k - 1) → Fin m, ((univ.filter fun c : ZMod b ↪ V =>
          (∀ y, c y ∈ Irow I r) ∧ ∃ z, cycWindow k c z = e).card : ℝ) := by
      rw [card_filter, Fintype.sum_prod_type, sum_comm, Nat.cast_sum]
      apply sum_congr rfl
      intro r _
      rw [card_filter]
    rw [hfib, mul_sum]
    have hterm : ∀ r : Fin (k - 1) → Fin m, wt4 b u * ((univ.filter fun c : ZMod b ↪ V =>
        (∀ y, c y ∈ Irow I r) ∧ ∃ z, cycWindow k c z = e).card : ℝ) =
        if e ⊆ I (label T r) then wN k u else 0 := by
      intro r
      by_cases hr : e ⊆ I (label T r)
      · rw [ite_eq_left hr]
        exact wt4_mul_window (by omega) hkb hbu (Irow I r) e (hI _) hr he
      · rw [ite_eq_right hr, card_cycles_window_eq_zero (Irow I r) e hr, Nat.cast_zero,
          mul_zero]
    have hrows : (univ.filter fun r : Fin (k - 1) → Fin m => e ⊆ I (label T r)).card =
        m ^ (k - 2) * (m / T) * (univ.filter fun x : ZMod T => e ⊆ I x).card :=
      card_rows_label hk hTm (fun x => e ⊆ I x)
    rw [sum_congr rfl (fun r _ => hterm r), sum_ite, sum_const_zero, add_zero, sum_const,
      nsmul_eq_mul, hrows]
  · intro p
    rw [mem_pEdges_place b hk hkb.le p.1.injective p.2]
    constructor
    · rintro (⟨z, h⟩ | ⟨y, h⟩)
      · exact ⟨z, (pE_injective b h).symm⟩
      · exact absurd h (pE_ne_xE b _ _ _)
    · rintro ⟨z, h⟩
      exact Or.inl ⟨z, by rw [h]⟩

/-- **Condition (iii) of Lemma 2.2** for the design of Section 4, where "every placement whose
edges of colour `X` belong to the host receives the weight `u/(b(u)_b)`".

The weights of the placements which contain an edge of colour `X` of the host sum to `1`, and
those of the placements which contain the edge of colour `P` on `e` sum to
`W(e) = (B/T) w_u a_e`.  The hypothesis `hw` is "[the weight] is of the required order
`n^{1-b}`, as the template has `b + k - 1` positions", and the hypothesis `hπ` is "condition
(iii) requires that this edge is selected with probability `W(e) + o(1)`". -/
theorem weightCondition_T4 {u : ℕ} (hk : 2 ≤ k) (hkb : k < b) (hbu : b ≤ u) (hTm : T ∣ m)
    (I : ZMod T → Finset V) (hI : ∀ x, (I x).card = u) (ε c₄ C₄ : ℝ) (hε : 0 ≤ ε)
    (πR : Finset V → ℝ)
    (hw : ∀ τ : (T4 k b).Tmpl,
      c₄ * (Fintype.card V : ℝ) ^ ((k : ℤ) - (Fintype.card ((T4 k b).Pos τ) : ℤ)) ≤ wt4 b u ∧
      wt4 b u ≤ C₄ * (Fintype.card V : ℝ) ^ ((k : ℤ) - (Fintype.card ((T4 k b).Pos τ) : ℤ)))
    (hπ : ∀ e : Finset V, e.card = k →
      |((m ^ (k - 2) * (m / T) * (univ.filter fun x : ZMod T => e ⊆ I x).card : ℕ) : ℝ) *
        wN k u - πR e| ≤ ε) :
    (T4 k b).WeightCondition (cl4 V k b m) ε c₄ C₄ (Fintype.card V)
      (host4 b (Irow (k := k) (m := m) I) ∅) (fun f => πR (unInl f.1))
      (fun _ _ => wt4 b u) := by
  refine ⟨fun τ φ _ => hw τ, ?_, ?_⟩
  · intro f hf
    obtain ⟨r, v, hv, rfl⟩ := mem_host4_empty.1 hf
    rw [auxWeightSum_xE hk hkb.le hbu (Irow I) (fun r => hI _) v r hv, sub_self, abs_zero]
    exact hε
  · intro f hf hcol
    obtain ⟨e, he, rfl⟩ := possible_false hk hkb.le hf hcol
    rw [auxWeightSum_pE hk hkb hbu hTm I hI e he]
    show |_ - πR (unInl (e.map Function.Embedding.inl))| ≤ ε
    rw [unInl_map]
    exact hπ e he

end TCF.Section4
