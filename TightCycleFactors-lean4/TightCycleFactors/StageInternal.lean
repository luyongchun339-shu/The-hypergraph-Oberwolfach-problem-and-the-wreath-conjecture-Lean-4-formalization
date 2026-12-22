/-
Formalization of L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

Section 5, Stage 4. Partition the nonexceptional, anchor-free windows of a
reserved row into the windows of its unmarked words and its set-aside cycles.
-/
module

public import TightCycleFactors.StagePlacements

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

open Section6 UnitData

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k ℓ : ℕ}

namespace UnitData

variable {R : UnitData k V}

/-- The source windows counted by `Section6.intWin`. -/
def inside (R : UnitData k V) : Finset (Finset V) :=
  R.F.edges \ (bdEdges R ∪ excWins R)

/-- A window lies in the interior part exactly when it avoids both
the anchors and the exceptional pieces. -/
lemma mem_inside_iff (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 0 < k)
    {w : Finset V} (hw : w ∈ R.F.edges) :
    w ∈ inside R ↔ Disjoint w (ancSrc R) ∧ Disjoint w R.excVerts := by
  rw [inside, mem_sdiff, mem_union, not_or, excWins, mem_filter]
  simp only [hw, true_and, not_not]
  refine and_congr_left' ⟨disjoint_ancSrc_of_notMem_bdEdges hR hu hk hw, ?_⟩
  intro hd hb
  obtain ⟨⟨q, τ⟩, hq, rfl⟩ := mem_image.mp hb
  have hq' : q < R.M := mem_range.mp (mem_product.mp hq).1
  obtain ⟨v, hv⟩ := bwAnc_nonempty (R := R) τ q
  apply disjoint_left.mp hd _ (bwAnc_subset hR hq' τ hv)
  rw [bwin_eq hR hu hq']
  exact mem_union_left _ hv

/-- A unit contributes precisely the windows wholly inside its unmarked word. -/
lemma uwin_inside_iff (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 3 ≤ k)
    {q a : ℕ} (hq : q < R.M) (ha : a < R.D.ulen q) :
    R.uwin q a ∈ inside R ↔ ¬ R.D.IsLast q ∧ k - 1 ≤ a ∧ a + k ≤ R.D.ulen q := by
  have hu' : ∀ q, k - 1 ≤ R.u q := fun q => by have := hu q; omega
  rw [mem_inside_iff hR hu (by omega) (uwin_mem_edges hR hq ha)]
  constructor
  · rintro ⟨hd, hx⟩
    have h0 : R.upos q a ∈ R.uwin q a := mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
    have ha' : k - 1 ≤ a := le_of_not_gt fun hl =>
      disjoint_left.mp hd h0 ((upos_mem_ancSrc_iff hR hu' hq ha).mpr hl)
    refine ⟨fun hl => disjoint_left.mp hx h0
      ((upos_mem_excVerts_iff hR hq ha).mpr ⟨hl, ha'⟩), ha', ?_⟩
    by_contra! hover
    have hn := Distr.next_lt hR hq
    have hn0 : 0 < R.D.ulen (R.D.next q) := by have := le_ulen hR hu hn; omega
    exact disjoint_left.mp hd
      ((upos_mem_uwin hR hu' hq ha hn hn0).mpr (.inr ⟨rfl, by omega⟩))
      ((upos_mem_ancSrc_iff hR hu' hn hn0).mpr (by omega))
  · rintro ⟨hl, hlb, hub⟩
    constructor <;> rw [disjoint_left] <;> intro v hv hv'
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      rw [mem_range] at hj
      rw [upos_mem_ancSrc_iff hR hu' hq (by omega)] at hv'
      omega
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      rw [mem_range] at hj
      exact hl ((upos_mem_excVerts_iff hR hq (by omega)).mp hv').1

/-- All cycles set aside in Stage 1 have zero capacity for units. -/
lemma no_units_of_set_aside (hR : R.D.Valid ℓ) {ρ : Fin R.F.numCycles} (hρ : ρ ∈ R.SA) :
    R.D.start ρ = R.D.start (ρ + 1) := by
  exact (R.D.start_mono (Nat.le_add_right _ 1)).eq_or_lt.resolve_right
    fun hlt => (cap_of_start_lt hR ρ hlt).1 hρ

lemma vertex_of_cycle_edge (F : TightCycleFactor k V) {ρ : Fin F.numCycles}
    {w : Finset V} (hw : w ∈ cycEdges k (F.cyc ρ)) {v : V} (hv : v ∈ w) :
    ∃ p < F.len ρ, vert F ρ p = v := by
  obtain ⟨a, -, rfl⟩ := (mem_cycEdges_iff_vert F ρ w).mp hw
  obtain ⟨j, -, rfl⟩ := mem_image.mp hv
  exact ⟨_, Nat.mod_lt _ (by have := F.le_len ρ; omega), vert_mod F ρ (a + j)⟩

/-- A cycle without units contributes internal edges if and only if it
was set aside. All other such cycles are exceptional in their entirety. -/
lemma free_inside_iff (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 3 ≤ k)
    {ρ : Fin R.F.numCycles} (hρ : R.D.start ρ = R.D.start (ρ + 1))
    {w : Finset V} (hw : w ∈ cycEdges k (R.F.cyc ρ)) :
    w ∈ inside R ↔ ρ ∈ R.SA := by
  have hfree : w ∈ freeEdges R := mem_biUnion.mpr ⟨ρ, mem_filter.mpr ⟨mem_univ _, hρ⟩, hw⟩
  have hw' : w ∈ R.F.edges := mem_biUnion.mpr ⟨ρ, mem_univ _, hw⟩
  rw [mem_inside_iff hR hu (by omega) hw']
  constructor
  · rintro ⟨-, hd⟩
    by_contra hsa
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < w.card by rw [R.F.isKGraph_edges w hw']; omega)
    obtain ⟨p, hp, rfl⟩ := vertex_of_cycle_edge R.F hw hv
    exact disjoint_left.mp hd hv (mem_union_right _ (mem_biUnion.mpr
      ⟨ρ, mem_filter.mpr ⟨mem_univ _, hsa, hρ⟩, mem_image.mpr ⟨p, mem_range.mpr hp, rfl⟩⟩))
  · intro hsa
    refine ⟨freeEdge_disjoint_ancSrc hR (fun q => by have := hu q; omega) hfree, ?_⟩
    rw [disjoint_left]
    intro v hv he
    rcases mem_union.mp he with he | he
    · obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp he
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hvq
      exact upos_notMem_freeEdge hR (mem_range.mp (mem_filter.mp hq).1)
        (mem_Ico.mp ha).2 hfree hv
    · obtain ⟨ρ', hρ', hv'⟩ := mem_biUnion.mp he
      obtain ⟨p', hp', rfl⟩ := mem_image.mp hv'
      obtain ⟨p, hp, heq⟩ := vertex_of_cycle_edge R.F hw hv
      have he := (vert_inj _ hp (mem_range.mp hp') heq).1
      exact (mem_filter.mp hρ').2.1 (he ▸ hsa)

/-- Windows of the unmarked word in one unit. -/
def insideWord (R : UnitData k V) (q : ℕ) : Finset (Finset V) :=
  ((range (R.D.ulen q)).filter fun a =>
    ¬ R.D.IsLast q ∧ k - 1 ≤ a ∧ a + k ≤ R.D.ulen q).image (R.uwin q)

lemma mem_insideWord (hk : 0 < k) {q : ℕ} {w : Finset V} :
    w ∈ insideWord R q ↔
      ¬ R.D.IsLast q ∧ ∃ a, k - 1 ≤ a ∧ a + k ≤ R.D.ulen q ∧ R.uwin q a = w := by
  simp only [insideWord, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨a, ⟨-, hl, ha, ha'⟩, rfl⟩
    exact ⟨hl, a, ha, ha', rfl⟩
  · rintro ⟨hl, a, ha, ha', rfl⟩
    exact ⟨a, ⟨by omega, hl, ha, ha'⟩, rfl⟩

/-- The internal windows split into the windows of words and of simplices.
This additive identity keeps multiplicities for later expectations. -/
theorem sum_inside {A : Type*} [AddCommMonoid A] (hR : R.D.Valid ℓ)
    (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 3 ≤ k) (g : Finset V → A) :
    ∑ w ∈ inside R, g w =
      (∑ q ∈ range R.M, ∑ w ∈ insideWord R q, g w) +
        ∑ ρ ∈ R.SA, ∑ w ∈ cycEdges k (R.F.cyc ρ), g w := by
  have hk' : 0 < k := by omega
  have hfilter : inside R = R.F.edges.filter (· ∈ inside R) := by
    ext w
    exact (mem_filter.trans (and_iff_right_of_imp (fun hw => (mem_sdiff.mp hw).1))).symm
  rw [hfilter, sum_filter, sum_edges hR hk']
  congr 1
  · apply sum_congr rfl
    intro q hq
    rw [mem_range] at hq
    unfold insideWord
    rw [sum_image]
    · rw [sum_filter]
      apply sum_congr rfl
      intro a ha
      simp only [uwin_inside_iff hR hu hk hq (mem_range.mp ha)]
    · intro a ha a' ha' he
      exact (uwin_inj hR hk' hq hq (mem_range.mp (mem_filter.mp ha).1)
        (mem_range.mp (mem_filter.mp ha').1) he).2
  · have hsa : (freeEdges R).filter (· ∈ inside R) =
        R.SA.biUnion (fun ρ => cycEdges k (R.F.cyc ρ)) := by
      ext w
      rw [mem_filter, freeEdges, mem_biUnion, mem_biUnion]
      constructor
      · rintro ⟨⟨ρ, hρ, hw⟩, hi⟩
        exact ⟨ρ, (free_inside_iff hR hu hk (mem_filter.mp hρ).2 hw).mp hi, hw⟩
      · rintro ⟨ρ, hρ, hw⟩
        have he := no_units_of_set_aside hR hρ
        exact ⟨⟨ρ, mem_filter.mpr ⟨mem_univ _, he⟩, hw⟩, (free_inside_iff hR hu hk he hw).mpr hρ⟩
    rw [← sum_filter, hsa, sum_biUnion]
    intro ρ _ ρ' _ hne
    apply disjoint_left.mpr
    intro w hw hw'
    have he : w ∈ R.F.edges := mem_biUnion.mpr ⟨ρ, mem_univ _, hw⟩
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < w.card by rw [R.F.isKGraph_edges w he]; omega)
    obtain ⟨p, hp, rfl⟩ := vertex_of_cycle_edge R.F hw hv
    obtain ⟨p', hp', heq⟩ := vertex_of_cycle_edge R.F hw' hv
    exact hne (vert_inj R.F hp' hp heq).1.symm

end UnitData

variable {J hm C m : ℕ} [NeZero m]
variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m}

/-- The internal encodings of a word placement correspond exactly to its
nonexceptional windows without anchors. -/
theorem pE_mem_trialWordEdges (simp : Bool) (h : RowsOK F SA ω ℓ) {i : RRow k J hm C}
    {φ : Equiv.Perm V} (hφ : φ ∈ rowFills α F SA ω i) (q : Fin m) (e : Finset V) :
    pE e ∈ trialWordEdges α simp h i φ q ↔
      ∃ w ∈ insideWord (rowData F SA i (ω i)) q, w.image φ = e := by
  have hk := h.hk
  unfold trialWordEdges
  rw [dite_eq_left hφ]
  simp only [mem_insideWord (show 0 < k by omega)]
  by_cases hl : ¬(rowData F SA i (ω i)).D.IsLast q
  · rw [dite_eq_left hl]
    unfold plOf
    erw [mem_pEdges_mkPl (J := J) h.hk (by have := h.hJ; omega)]
    constructor
    · rintro (⟨_, _, he⟩ | ⟨_, he⟩ | ⟨L, hL, he⟩ | ⟨_, _, he⟩)
      · exact absurd (congrArg Prod.snd he) nofun
      · exact absurd (congrArg Prod.snd he) nofun
      · have he' := map_injective _ (Prod.mk.inj he).1
        have hf := image_trialWord (F := F) (SA := SA) (ω := ω) i φ q (L := L) hL.lt
        obtain ⟨a, ha, rfl⟩ := hL
        change a + k ≤ wlen k J (longWord ω i q) at ha
        refine ⟨_, ⟨hl, k - 1 + a, by omega, by rw [ulen_word hl]; omega, rfl⟩, ?_⟩
        rw [uwin_internal _ (Nat.le_add_right (k - 1) a), Nat.add_sub_cancel_left]
        exact hf.symm.trans he'.symm
      · exact absurd (congrArg Prod.snd he) nofun
    · rintro ⟨w, ⟨-, a, ha, ha', rfl⟩, rfl⟩
      rw [ulen_word hl] at ha'
      let L := Ico (a - (k - 1)) (a - (k - 1) + k)
      have hL : IsPWindow k J (.word (longWord ω i q)) L :=
        ⟨a - (k - 1), by omega, rfl⟩
      refine .inr (.inr (.inl ⟨L, hL, ?_⟩))
      rw [uwin_internal _ ha]
      exact congrArg pE (image_trialWord (F := F) (SA := SA) (ω := ω) i φ q (L := L) hL.lt).symm
  · rw [dite_eq_right hl]
    simp [hl]

/-- An image count in a permutation is the indicator of existence. -/
lemma sum_window_indicator (φ : Equiv.Perm V) (W : Finset (Finset V)) (e : Finset V) :
    ∑ w ∈ W, (if w.image φ = e then (1 : ℝ) else 0) =
      if ∃ w ∈ W, w.image φ = e then 1 else 0 := by
  split_ifs with he
  · obtain ⟨w, hw, rfl⟩ := he
    rw [sum_eq_single_of_mem w hw]
    · simp
    · intro w' _ hne
      exact ite_eq_right (fun h => hne (Finset.image_injective φ.injective h))
  · apply sum_eq_zero
    intro w hw
    exact ite_eq_right (fun h => he ⟨w, hw, h⟩)

theorem wordIncidence_pE (simp : Bool) (h : RowsOK F SA ω ℓ) {i : RRow k J hm C}
    {φ : Equiv.Perm V} (hφ : φ ∈ rowFills α F SA ω i) (e : Finset V) :
    wordIncidence α simp h i φ (pE e) =
      ∑ q ∈ range m, ∑ w ∈ insideWord (rowData F SA i (ω i)) q,
        if w.image φ = e then (1 : ℝ) else 0 := by
  rw [← Fin.sum_univ_eq_sum_range, wordIncidence]
  apply sum_congr rfl
  intro q _
  rw [sum_window_indicator]
  simp only [pE_mem_trialWordEdges α simp h hφ]

end

end TCF.Section5
