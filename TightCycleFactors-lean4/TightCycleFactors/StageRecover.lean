/- Recovery of the reserved rows from the design (end of Stage 7). -/
module

public import TightCycleFactors.StageRecoverTrial
public import TightCycleFactors.StageCompareIncidence

@[expose] public section
noncomputable section

open Finset Classical

namespace TCF.Section5

open Section6 UnitData Recover

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ}
  [NeZero m] {simp : Bool} {ℓ : ℕ}

/-- A window meeting the exceptional pieces contains only exceptional
vertices and anchors. This includes crossings into the next anchor block. -/
theorem excWins_vertices {R : UnitData k V} (hR : R.D.Valid ℓ)
    (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 3 ≤ k) {w : Finset V}
    (hw : w ∈ excWins R) {v : V} (hv : v ∈ w) : v ∈ ancSrc R ∨ v ∈ R.excVerts := by
  obtain ⟨hw', hnd⟩ := mem_filter.mp hw
  rcases mem_edges_cases hR hw' with ⟨q, a, hq, ha, rfl⟩ | hf
  · have hu' : ∀ q, k - 1 ≤ R.u q := fun q => by have := hu q; omega
    have hrole : ∀ u ∈ R.uwin q a, (u ∈ ancSrc R ∧ u ∉ R.excVerts) ∨
        (u ∈ R.excVerts ↔ R.D.IsLast q) := by
      intro u hu₀
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hu₀
      rw [mem_range] at hj
      by_cases hb : a + j < R.D.ulen q
      · rw [upos_mem_ancSrc_iff hR hu' hq hb, upos_mem_excVerts_iff hR hq hb]
        by_cases hlt : a + j < k - 1
        · exact .inl ⟨hlt, fun h => (not_lt_of_ge h.2) hlt⟩
        · exact .inr (and_iff_left (le_of_not_gt hlt))
      · have hh : a + j = R.D.ulen q + (a + j - R.D.ulen q) := by omega
        have hn := Distr.next_lt hR hq
        have hlt : a + j - R.D.ulen q < k - 1 := by omega
        have hlt' := hlt.trans_le (le_ulen hR hu' hn)
        rw [hh, upos_ulen_add hR hq, upos_mem_ancSrc_iff hR hu' hn hlt',
          upos_mem_excVerts_iff hR hn hlt']
        exact .inl ⟨hlt, fun h => (not_lt_of_ge h.2) hlt⟩
    obtain ⟨u, huw, hue⟩ := not_disjoint_iff.mp hnd
    have hl := ((hrole u huw).resolve_left (fun h => h.2 hue)).mp hue
    exact (hrole v hv).imp And.left (fun h => h.mpr hl)
  · obtain ⟨ρ, hρ, hwρ⟩ := mem_biUnion.mp hf
    have hstart := (mem_filter.mp hρ).2
    have hn : ρ ∉ R.SA := by
      intro he
      have hinside := (free_inside_iff hR hu hk hstart hwρ).mpr he
      exact hnd ((mem_inside_iff hR hu (by omega) hw').mp hinside).2
    obtain ⟨p, hp, rfl⟩ := vertex_of_cycle_edge R.F hwρ hv
    exact .inr (mem_union_right _ (mem_biUnion.mpr ⟨ρ, mem_filter.mpr ⟨mem_univ _, hn, hstart⟩,
      mem_image.mpr ⟨p, mem_range.mpr hp, rfl⟩⟩))

variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m}

/-- Realize the templates chosen by the design by changing the filling
of each reserved row away from the anchors and exceptional pieces. -/
theorem recover_filling (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i)
    (H : Finset (Edge5 V k J hm C m)) (hH : ∀ f ∈ H, Main5 α simp f)
    (hd : (T5 k J simp).HasDecomposition (cl5 α) (auxAfter α F SA ω Φ ∪ H)) :
    ∃ Ψ : RRow k J hm C → Equiv.Perm V,
      (∀ i, Ψ i ∈ rowFills α F SA ω i) ∧
      (∀ i, ∀ w ∈ excWins (rowData F SA i (ω i)), w.image (Ψ i) = w.image (Φ i)) ∧
      ∀ f : Edge5 V k J hm C m, Col5.aux f.2 = false →
        (univ.filter fun j => f ∈ trialPieces α h hs Ψ j).card = if f ∈ H then 1 else 0 := by
  obtain ⟨D, hd⟩ := hd
  let a := fun j : Live F SA ω => trialPieces α h hs Φ j.val
  let b := fun j : ↥D => (T5 k J simp).pEdges (cl5 α) j.val.2
  choose p hp hmove using trial_blocks α h hs Φ hΦ
  have hJ : 2 * k ≤ 5 * J := by have := h.hJ; omega
  choose q hq using fun j : ↥D => exists_describes h.hk hJ α j.val.2
  have ha : ∀ f : Edge5 V k J hm C m, Col5.aux f.2 = true →
      (univ.filter fun i => f ∈ a i).card = if f ∈ auxAfter α F SA ω Φ then 1 else 0 := by
    intro f hf
    exact (card_live α h hs Φ f).trans (comparison_aux α h hs Φ hΦ f hf)
  have hb : ∀ f : Edge5 V k J hm C m, Col5.aux f.2 = true →
      (univ.filter fun i => f ∈ b i).card = if f ∈ auxAfter α F SA ω Φ then 1 else 0 := by
    intro f hf
    have hn : f ∉ H := fun he => Bool.noConfusion (hf.symm.trans (hH f he).2)
    simpa only [mem_union, hn, or_false] using count_design hd f
  obtain ⟨e, σ, he, hfix⟩ := align_blocks hp hq (auxAfter α F SA ω Φ) ha hb
  let Ψ := fun i => (Φ i).trans (σ i)
  have fixed (i) (v : V) (hv : v ∈ ancSrc (rowData F SA i (ω i)) ∨
      v ∈ (rowData F SA i (ω i)).excVerts) : Ψ i v = Φ i v :=
    hfix _ _ (xE_notMem_auxAfter α h Φ hΦ i v hv)
  have hΨ (i) : Ψ i ∈ rowFills α F SA ω i :=
    mem_fills.mpr (fun v hv => (fixed i v (.inl hv)).trans (mem_fills.mp (hΦ i) v hv))
  refine ⟨Ψ, hΨ, ?_, ?_⟩
  · intro i w hw
    exact image_congr fun v hv => fixed i v (excWins_vertices (h.valid i) (h.hu i) h.hk hw hv)
  · intro f hf
    have hn : f ∉ auxAfter α F SA ω Φ :=
      fun he => Bool.noConfusion (hf.symm.trans (auxAfter_aux α Φ f he))
    have hcnt : (univ.filter fun i => f ∈ b i).card = if f ∈ H then 1 else 0 := by
      simpa only [mem_union, hn, false_or] using count_design hd f
    rw [← card_live α h hs Ψ f, ← hcnt, card_filter, card_filter,
      ← Equiv.sum_comp e (fun j => if f ∈ b j then (1 : ℕ) else 0)]
    apply sum_congr rfl
    intro j _
    have hdesc := hmove j σ hΨ
    rw [he j] at hdesc
    rw [hdesc.unique (hq (e j))]

/-- The nonexceptional windows decode the prescribed main edges, with
multiplicities retained. All exceptional windows are unchanged. -/
theorem recover_windows (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i)
    (H : Finset (Edge5 V k J hm C m)) (hH : ∀ f ∈ H, Main5 α simp f)
    (hd : (T5 k J simp).HasDecomposition (cl5 α) (auxAfter α F SA ω Φ ∪ H)) :
    ∃ Ψ : RRow k J hm C → Equiv.Perm V,
      (∀ i, ∀ w ∈ excWins (rowData F SA i (ω i)), w.image (Ψ i) = w.image (Φ i)) ∧
      ∀ e : Finset V,
        ∑ i, (((F i).edges \ excWins (rowData F SA i (ω i))).filter
          fun w => w.image (Ψ i) = e).card = (H.filter fun f => physicalEdge α f = e).card := by
  obtain ⟨Ψ, hΨ, he, hmain⟩ := recover_filling α h hs Φ hΦ H hH hd
  refine ⟨Ψ, he, ?_⟩
  intro e
  let Y := univ.filter fun f : Edge5 V k J hm C m =>
    Col5.aux f.2 = false ∧ physicalEdge α f = e
  have hy (f) (hf : f ∈ Y) : Col5.aux f.2 = false := (mem_filter.mp hf).2.1
  have hiff : ∀ j, physicalEdge α (comparisonEdges (trialPieces α h hs Ψ) j) = e ↔
      comparisonEdges (trialPieces α h hs Ψ) j ∈ Y := by
    intro j
    rw [mem_filter, and_iff_right (mem_univ _), and_iff_right (trialPieces_main α h hs Ψ j).2]
  rw [← comparison_multiplicity α h hs Ψ hΨ, filter_congr (fun j _ => hiff j),
    comparison_count _ _ hy, sum_congr rfl (fun f hf => hmain f (hy f hf)), ← sum_filter,
    sum_const, smul_eq_mul, mul_one]
  apply congrArg Finset.card
  ext f
  simp only [Y, mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(hH _ h.1).2, h.2⟩, h.1⟩⟩

end TCF.Section5
