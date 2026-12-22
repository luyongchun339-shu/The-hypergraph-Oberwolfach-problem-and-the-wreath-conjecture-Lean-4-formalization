/-
Stage 5. Converting the pairwise intersection criterion to a common
core, and reading the physical and slot coordinates of a design line.
-/
module

public import TightCycleFactors.StageLineAnchor

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TCF.Section5.Sparse

variable {V : Type} [DecidableEq V] {k : ℕ}

/-- The core condition needed by the simultaneous sparsity theorem. -/
def HasCore (k : ℕ) (A : Finset V) (M : Finset (Finset V)) : Prop :=
  ∃ L : Line k V, L.members = M ∧ (L.core.card = k-1 ∨ L.InAnchors A)

variable {M : Finset (Finset V)}

lemma core_empty (hk : 0 < k) (A : Finset V) (h : ¬ M.Nonempty) : HasCore k A M := by
  refine ⟨⟨M,∅, by simpa, ?_, ?_, ?_⟩, rfl, Or.inr ?_⟩ <;>
    exact fun e he => (h ⟨e,he⟩).elim

/-- A fixed (k−1)-subset forces all the petals to be singletons. -/
lemma core_physical (hk : 0 < k) (A : Finset V) (hu : IsKGraph k M)
    (hf : ∀ e ∈ M, ∃ v ∈ e, ∀ f ∈ M, e.erase v ⊆ f) : HasCore k A M := by
  by_cases h : M.Nonempty
  · obtain ⟨e, he⟩ := h
    obtain ⟨v,hv,hcore⟩ := hf e he
    have hc : (e.erase v).card = k-1 := by rw [card_erase_of_mem hv,hu _ he]
    refine ⟨⟨M,e.erase v, by omega, hu,hcore,?_⟩, rfl, Or.inl hc⟩
    intro f hf' g hg hne
    rw [disjoint_left]
    intro w hw hw'
    have hcard : (insert w (e.erase v)).card = k := by
      rw [card_insert_of_notMem (mem_sdiff.mp hw).2,hc]; omega
    exact hne ((eq_of_subset_of_card_le
      (insert_subset (mem_sdiff.mp hw).1 (hcore f hf')) (by rw [hcard, hu _ hf'])).symm.trans
      (eq_of_subset_of_card_le (insert_subset (mem_sdiff.mp hw').1 (hcore g hg))
        (by rw [hcard, hu _ hg])))
  exact core_empty hk A h

lemma core_anchor (hk : 0 < k) (A : Finset V) (hu : IsKGraph k M)
    (hd : ∀ e ∈ M, ∀ f ∈ M, e \ f ⊆ A)
    (hi : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ t ∈ M, e ∩ f ⊆ t) : HasCore k A M := by
  by_cases h : ∃ e ∈ M, ∃ f ∈ M, e ≠ f
  · obtain ⟨e, he, f, hf, hne⟩ := h
    have hc : (e ∩ f).card < k := by
      by_contra! hge
      exact hne ((eq_of_subset_of_card_le inter_subset_left (by rw [hu _ he]; exact hge)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by rw [hu _ hf]; exact hge)))
    refine ⟨⟨M,e ∩ f,hc,hu,hi e he f hf hne,?_⟩,rfl,Or.inr ?_⟩
    · intro t ht r hr hne'
      rw [disjoint_left]
      intro v hv hv'
      have hvtr := mem_inter.mpr ⟨(mem_sdiff.mp hv).1, (mem_sdiff.mp hv').1⟩
      exact (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨hi t ht r hr hne' e he hvtr,
        hi t ht r hr hne' f hf hvtr⟩)
    · intro t ht v hv
      obtain ⟨hvt, hn⟩ := mem_sdiff.mp hv
      by_cases hv' : v ∈ e
      · exact hd t ht f hf (mem_sdiff.mpr ⟨hvt, fun h => hn (mem_inter.mpr ⟨hv', h⟩)⟩)
      exact hd t ht e he (mem_sdiff.mpr ⟨hvt, hv'⟩)
  apply core_physical hk A hu
  intro e he
  obtain ⟨v,hv⟩ := card_pos.mp (hk.trans_eq (hu e he).symm)
  refine ⟨v,hv,?_⟩
  intro f hf
  have heq : e = f := by_contra fun hne => h ⟨e,he,f,hf,hne⟩
  rw [← heq]
  exact erase_subset _ _

variable [Fintype V] {J hm C m : ℕ} [NeZero m] {simp : Bool}
  {α : Fin J × ZMod m ↪ V} {s : Finset (U5 V k hm C m)} {κ : Cls5 k J}
  {τ : BType k} {x y : CellC k hm C m} {E F : Finset V}

/-- The underlying uncoloured set of a boundary encoding. -/
def boundary (τ : BType k) (x : CellC k hm C m) (E : Finset V) :=
  (slotCoords τ x : Finset (U5 V k hm C m)) ∪ E.map Function.Embedding.inl

/-- The varying vertex of a design line. -/
def Varies (α : Fin J × ZMod m ↪ V) (s : Finset (U5 V k hm C m)) (κ : Cls5 k J)
    (S : Finset (U5 V k hm C m)) :=
  ∃ u, cl5 α u = κ ∧ S = insert u s

omit [Fintype V] [NeZero m] in
lemma Varies.move {S S' : Finset (U5 V k hm C m)}
    (ha : Varies α s κ S) (hb : Varies α s κ S') {u} (hu : u ∈ S) (hne : cl5 α u ≠ κ) :
    u ∈ S' := by
  obtain ⟨a,hac,rfl⟩ := ha
  obtain ⟨b,-,rfl⟩ := hb
  exact mem_insert_of_mem ((mem_insert.mp hu).resolve_left (fun h => hne (h.symm ▸ hac)))

omit [Fintype V] in
lemma inl_boundary (v : V) : Sum.inl v ∈ boundary τ x E ↔ v ∈ E := by
  simp [boundary,slotCoords,cvert]

lemma boundary_coord {d : Dir k}
    (hu : cvert x d ∈ boundary τ y E) : coord x d = coord y d := by
  rcases mem_union.mp hu with hv | hv
  · obtain ⟨d', -, he⟩ := mem_image.mp hv
    have he' := cvert_dir he
    subst d'
    exact (cvert_eq_iff.mp he).symm
  obtain ⟨v, -, hv⟩ := mem_map.mp hv
  exact (cvert_ne_inl x d v hv.symm).elim

lemma boundary_move (ha : Varies α s κ (boundary τ x E))
    (hb : Varies α s κ (boundary τ y F)) {j : Dir k}
    (hj : j ∈ insert Dir.z ((coordPos τ).image Dir.b)) (hne : Sum.inr j ≠ κ) :
    coord x j = coord y j :=
  boundary_coord (ha.move hb (mem_union_left _ (mem_image_of_mem _ hj)) hne)

lemma boundary_align {d : Dir k} (ha : Varies α s (.inr d) (boundary τ x E))
    (hb : Varies α s (.inr d) (boundary τ y F)) : aligned τ d x y :=
  fun _ hj hne => boundary_move ha hb hj (fun he => hne (Sum.inr.inj he))

omit [Fintype V] in
lemma boundary_const {d : Dir k} (ha : Varies α s (.inr d) (boundary τ x E))
    (hb : Varies α s (.inr d) (boundary τ y F)) : E = F := by
  ext v
  rw [← inl_boundary (τ := τ) (x := x) (E := E), ← inl_boundary (τ := τ) (x := y) (E := F)]
  exact ⟨fun h => ha.move hb h (by simp [cl5]),fun h => hb.move ha h (by simp [cl5])⟩

/-- A line decoded in the original vertex type. -/
def line5 (simp : Bool) (α : Fin J × ZMod m ↪ V) (s : Finset (U5 V k hm C m))
    (κ : Cls5 k J) (c : Col5 k J) :=
  decodedLine (T := T5 k J simp) (cl5 α) (physicalEdge α) s κ c

lemma uniform_line5 (hk : 3 ≤ k) (hJ : 2*k ≤ 5*J) {c : Col5 k J} (hc : c.aux = false) :
    IsKGraph k (line5 simp α s κ c) := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  obtain ⟨-,hp,hcol,-⟩ := (FinProb.mem_filter' _).mp hf
  exact card_physicalEdge α hk hJ (simp := simp) ⟨hp,by rw [hcol]; exact hc⟩

lemma read_P (hk : 3 ≤ k) (hJ : 2*k ≤ 5*J) {e : Finset V}
    (he : e ∈ line5 simp α s κ .P) : Varies α s κ (e.map Function.Embedding.inl) := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  obtain ⟨-,hp,hcol,u,-,hu,heq⟩ := (FinProb.mem_filter' _).mp hf
  rcases possible_main hk hJ α hp (by rw [hcol]; rfl) with ⟨E,-,rfl⟩ | ⟨g,τ,x,E,-,-,rfl⟩
  · rw [physicalEdge_pE]
    exact ⟨u,hu,heq⟩
  exact absurd hcol nofun

lemma read_B (hk : 3 ≤ k) (hJ : 2*k ≤ 5*J) {g : Pool k J} {e : Finset V}
    (he : e ∈ line5 simp α s κ (.B g τ)) :
    ∃ x : CellC k hm C m, ∃ E : Finset V, Varies α s κ (boundary τ x E) ∧
      e = E ∪ anchorVerts α g τ x := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  obtain ⟨-,hp,hcol,u,-,hu,heq⟩ := (FinProb.mem_filter' _).mp hf
  rcases possible_main hk hJ α hp (by rw [hcol]; rfl) with ⟨E,-,rfl⟩ | ⟨g',τ',x,E,-,-,rfl⟩
  · exact absurd hcol nofun
  obtain ⟨rfl,rfl⟩ := Col5.B.inj hcol
  exact ⟨x,E,⟨u,hu,heq⟩,physicalEdge_bE _ _ _ _ _⟩

end TCF.Section5.Sparse
