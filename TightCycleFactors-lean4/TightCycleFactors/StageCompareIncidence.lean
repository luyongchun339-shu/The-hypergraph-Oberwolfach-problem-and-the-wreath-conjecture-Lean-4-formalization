/-
Stage 6. Count auxiliary edges of the comparison placements.
-/
module

public import TightCycleFactors.StageCompareAux

@[expose] public section
set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace TCF.Section5
open Section6 UnitData

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ} [NeZero m]
variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ} {simp : Bool}

namespace AuxIncidence

/-- The three possible origins of a comparison edge of auxiliary colour. -/
inductive Present (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m)
    (Φ : RRow k J hm C → Equiv.Perm V) :
    ((RRow k J hm C × Fin m) ⊕ (Σ i, ↥(SA i))) → Edge5 V k J hm C m → Prop where
  | gap (i : RRow k J hm C) (q : Fin m)
      (hl : ¬(rowData F SA i (ω i)).D.IsLast q) :
      Present F SA ω Φ (.inl (i,q)) (sE i.1 (longWord ω i q) (wordCell ω i q))
  | letter (i : RRow k J hm C) (q : Fin m)
      (hl : ¬(rowData F SA i (ω i)).D.IsLast q) (a : Fin (wlen k J (longWord ω i q))) :
      Present F SA ω Φ (.inl (i,q)) (rowX m i (trialWord F SA ω i (Φ i) q a))
  | cycle (i : RRow k J hm C) (ρ : Fin (F i).numCycles) (hr : ρ ∈ SA i)
      (a : Fin (k + 1)) :
      Present F SA ω Φ (.inr ⟨i,ρ,hr⟩) (rowX m i (trialSimplex (F i) (Φ i) ρ a))

variable {Φ : RRow k J hm C → Equiv.Perm V}

set_option maxHeartbeats 900000 in
lemma of_mem (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i)
    {f : Edge5 V k J hm C m} (ha : Col5.aux f.2 = true) :
    ∀ j, f ∈ trialPieces α h hs Φ j → Present F SA ω Φ j f := by
  rintro (⟨i,q⟩ | ⟨i,ρ,hr⟩) hf
  · simp only [trialPieces, Sum.elim_inl, trialWordEdges, dite_eq_left (hΦ i)] at hf
    by_cases hl : ¬(rowData F SA i (ω i)).D.IsLast q
    case neg => rw [dite_eq_right hl] at hf; exact absurd hf (notMem_empty _)
    rw [dite_eq_left hl] at hf
    unfold plOf at hf
    erw [mem_pEdges_mkPl (J := J) h.hk (by have := h.hJ; omega)] at hf
    rcases hf with ⟨b,hb,rfl⟩ | ⟨a,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
    · change TKind.word (longWord ω i q) = TKind.word b at hb
      obtain rfl := TKind.word.inj hb
      exact .gap i q hl
    · rw [xE_row]
      exact .letter i q hl a
    · exact absurd ha nofun
    · exact absurd ha nofun
  · simp only [trialPieces, Sum.elim_inr, trialSimplexEdges, dite_eq_left (hΦ i), dite_eq_left hr] at hf
    unfold plOf at hf
    erw [mem_pEdges_mkPl (J := J) h.hk (by have := h.hJ; omega)] at hf
    rcases hf with ⟨_,hb,-⟩ | ⟨a,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
    · exact absurd hb nofun
    · exact .cycle i ρ hr a
    · exact absurd ha nofun
    · exact absurd ha nofun

lemma mem_of_present (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i)
    {j f} (hp : Present F SA ω Φ j f) : f ∈ trialPieces α h hs Φ j := by
  cases hp with
  | gap i q hl =>
    simp only [trialPieces, Sum.elim_inl, trialWordEdges, dite_eq_left (hΦ i), dite_eq_left hl]
    unfold plOf
    erw [mem_pEdges_mkPl (J := J) h.hk (by have := h.hJ; omega)]
    exact .inl ⟨_, rfl, rfl⟩
  | letter i q hl a =>
    simp only [trialPieces, Sum.elim_inl, trialWordEdges, dite_eq_left (hΦ i), dite_eq_left hl]
    unfold plOf
    erw [mem_pEdges_mkPl (J := J) h.hk (by have := h.hJ; omega)]
    refine .inr (.inl ⟨a, ?_⟩)
    rw [xE_row]
    rfl
  | cycle i ρ hr a =>
    simp only [trialPieces, Sum.elim_inr, trialSimplexEdges, dite_eq_left (hΦ i), dite_eq_left hr]
    unfold plOf
    erw [mem_pEdges_mkPl (J := J) h.hk (by have := h.hJ; omega)]
    exact .inr (.inl ⟨a, rfl⟩)

lemma gap_inj (h : RowsOK F SA ω ℓ) {i j : RRow k J hm C} {q r : Fin m}
    (he : (sE i.1 (longWord ω i q) (wordCell ω i q) : Edge5 V k J hm C m) =
      sE j.1 (longWord ω j r) (wordCell ω j r)) : (i,q) = (j,r) := by
  have hi := (Col5.S.inj (Prod.mk.inj he).2).1
  have hc := cellSet_injective (Prod.mk.inj he).1
  have hij : i = j := by
    change cellRow i.1 (wordCell ω i q) = cellRow j.1 (wordCell ω j r)
    rw [hi,hc]
  subst j
  have heq : unitBlock (bsum m i.2.1) (ω i).2 (q + 1) =
      unitBlock (bsum m i.2.1) (ω i).2 (r + 1) :=
    congrArg (fun x => x.2.2) hc
  rw [unitBlock_succ, unitBlock_succ] at heq
  exact Prod.ext rfl (Fin.ext (unitBlock_injOn (h.unit _) _ q.2 r.2 (add_right_cancel heq)))

lemma letter_bound {i : RRow k J hm C} {q : Fin m}
    (hl : ¬(rowData F SA i (ω i)).D.IsLast q) (a : Fin (wlen k J (longWord ω i q))) :
    k - 1 + a.val < (rowData F SA i (ω i)).D.ulen q := by
  rw [ulen_word hl]
  omega

/-- Each X edge identifies a unique row and vertex. The unit-position
injection and the disjointness of the set-aside cycles then identify the
placement uniquely. S edges identify a gap directly. -/
theorem unique (h : RowsOK F SA ω ℓ)
    {j j' f f'} (hp : Present F SA ω Φ j f) (hp' : Present F SA ω Φ j' f')
    (he : f = f') : j = j' := by
  cases hp with
  | gap i q hl =>
    cases hp' with
    | gap i' q' hl' => exact congrArg Sum.inl (gap_inj h he)
    | _ => exact absurd (congrArg Prod.snd he) nofun
  | letter i q hl a =>
    cases hp' with
    | gap i' q' hl' => exact absurd (congrArg Prod.snd he) nofun
    | letter i' q' hl' a' =>
      obtain ⟨hii,hv⟩ := rowX_eq_iff.mp he
      subst i'
      have hq := (upos_inj (h.valid i) q.2 q'.2 (letter_bound hl a) (letter_bound hl' a')
        ((Φ i).injective hv)).1
      exact congrArg Sum.inl (Prod.ext rfl (Fin.ext hq))
    | cycle i' ρ hr b =>
      obtain ⟨hii,hv⟩ := rowX_eq_iff.mp he
      subst i'
      exact absurd ((Φ i).injective hv) (upos_ne_vert (h.valid i) q.2 (letter_bound hl a)
        (no_units_of_set_aside (h.valid i) (ρ := ρ) hr) (b.isLt.trans_le ((F i).le_len ρ)))
  | cycle i ρ hr b =>
    cases hp' with
    | gap i' q' hl' => exact absurd (congrArg Prod.snd he) nofun
    | letter i' q' hl' a' =>
      obtain ⟨hii,hv⟩ := rowX_eq_iff.mp he
      subst i'
      exact absurd ((Φ i).injective hv.symm) (upos_ne_vert (h.valid i) q'.2 (letter_bound hl' a')
        (no_units_of_set_aside (h.valid i) (ρ := ρ) hr) (b.isLt.trans_le ((F i).le_len ρ)))
    | cycle i' ρ' hr' b' =>
      obtain ⟨hii,hv⟩ := rowX_eq_iff.mp he
      subst i'
      have hρ := (vert_inj (F i) (b.isLt.trans_le ((F i).le_len ρ))
        (b'.isLt.trans_le ((F i).le_len ρ')) ((Φ i).injective hv)).1
      subst ρ'
      rfl

lemma set_aside_not_exceptional {R : UnitData k V} (hR : R.D.Valid ℓ)
    {ρ : Fin R.F.numCycles} (hr : ρ ∈ R.SA) {a : ℕ} (ha : a < R.F.len ρ) :
    vert R.F ρ a ∉ R.excVerts := by
  intro he
  rcases mem_union.mp he with he | he
  · obtain ⟨q,hq,he⟩ := mem_biUnion.mp he
    obtain ⟨b,hb,he⟩ := mem_image.mp he
    exact upos_ne_vert hR (mem_range.mp (mem_filter.mp hq).1) (mem_Ico.mp hb).2
      (no_units_of_set_aside hR hr) ha he
  · obtain ⟨ρ',hr',he⟩ := mem_biUnion.mp he
    obtain ⟨b,hb,he⟩ := mem_image.mp he
    have hρ := (vert_inj _ (mem_range.mp hb) ha he).1
    subst ρ'
    exact (mem_filter.mp hr').2.1 hr

lemma in_auxAfter (h : RowsOK F SA ω ℓ)
    (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i)
    {j f} (hp : Present F SA ω Φ j f) : f ∈ auxAfter α F SA ω Φ := by
  cases hp with
  | gap i q hl =>
    rw [sE_mem_auxAfter, sE_mem_haux5]
    exact ⟨(word_unmarked h i q.2).mpr hl, decide_eq_true_iff.symm⟩
  | letter i q hl a =>
    rw [rowX_mem_auxAfter]
    refine ⟨trialWord_interior α h (hΦ i) q.2 hl a, ?_⟩
    intro he
    obtain ⟨v,hv,he⟩ := mem_image.mp he
    have hv' : v = (rowData F SA i (ω i)).letterV q a := (Φ i).injective he
    subst v
    exact hl ((upos_mem_excVerts_iff (h.valid i) q.2 (letter_bound hl a)).mp hv).1
  | cycle i ρ hr a =>
    rw [rowX_mem_auxAfter]
    refine ⟨trialSimplex_interior α h (hΦ i) hr a, ?_⟩
    intro he
    obtain ⟨v,hv,he⟩ := mem_image.mp he
    have hv' : v = vert (F i) ρ a := (Φ i).injective he
    subst v
    exact set_aside_not_exceptional (h.valid i) (ρ := ρ) hr
      (a.isLt.trans_le ((F i).le_len ρ)) hv

lemma covers_gap (h : RowsOK F SA ω ℓ) (g : Pool k J) (x : CellC k hm C m)
    (hx : ¬ MarkedAt (markOf F SA) ω g x) :
    ∃ j, Present F SA ω Φ j (sE g (decide (ChosenAt ω g x)) x) := by
  let i := cellRow g x
  let β := bsum m i.2.1
  let q : Fin m := ⟨unitIdx β (ω i).2 (x.2.2 - β), unitIdx_lt _ _ _⟩
  have hz : (wordCell ω i q).2.2 = x.2.2 := by
    change unitBlock β (ω i).2 (unitIdx β (ω i).2 (x.2.2 - β) + 1) = x.2.2
    rw [unitBlock_succ, unitBlock_unitIdx (h.unit _), sub_add_cancel]
  have he : wordCell ω i q = x := cellRow_gap_injective g rfl hz
  have hl : ¬(rowData F SA i (ω i)).D.IsLast q :=
    (word_unmarked h i q.2).mp (by rw [hz]; exact hx)
  have hlong : longWord ω i q = decide (ChosenAt ω g x) := by
    unfold longWord
    rw [hz]
    rfl
  refine ⟨.inl (i,q), ?_⟩
  have hq := Present.gap (Φ := Φ) i q hl
  rw [hlong,he] at hq
  exact hq

lemma covers_X (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i) (i : RRow k J hm C) (v : V)
    (hv : rowX m i v ∈ auxAfter α F SA ω Φ) :
    ∃ j, Present F SA ω Φ j (rowX m i v) := by
  obtain ⟨u,rfl⟩ := (Φ i).surjective v
  have hna (ha : u ∈ ancSrc (rowData F SA i (ω i))) : False :=
    xE_notMem_auxAfter α h Φ hΦ i u (.inl ha) hv
  have hne (he : u ∈ (rowData F SA i (ω i)).excVerts) : False :=
    xE_notMem_auxAfter α h Φ hΦ i u (.inr he) hv
  rcases exists_role (h.valid i) u with ⟨q,a,hq,ha,rfl⟩ | ⟨ρ,hρ,a,ha,rfl⟩
  · have hlow : k - 1 ≤ a := le_of_not_gt fun hlt =>
      hna ((upos_mem_ancSrc_iff (h.valid i) (h.hu' i) hq ha).mpr hlt)
    have hl : ¬(rowData F SA i (ω i)).D.IsLast q := fun hl =>
      hne ((upos_mem_excVerts_iff (h.valid i) hq ha).mpr ⟨hl,hlow⟩)
    rw [ulen_word hl] at ha
    let b : Fin (wlen k J (longWord ω i q)) := ⟨a - (k-1), by omega⟩
    have he : (rowData F SA i (ω i)).upos q a = (rowData F SA i (ω i)).letterV q b := by
      unfold letterV
      rw [show b.val = a - (k-1) from rfl, Nat.add_sub_of_le hlow]
    rw [he]
    exact ⟨_, .letter i (⟨q,hq⟩ : Fin m) hl b⟩
  · have hr : ρ ∈ SA i := by
      by_contra hn
      exact hne (mem_union_right _ (mem_biUnion.mpr
        ⟨ρ, mem_filter.mpr ⟨mem_univ _,hn,hρ⟩,mem_image.mpr ⟨a,mem_range.mpr ha,rfl⟩⟩))
    exact ⟨_, .cycle i ρ hr ⟨a,ha.trans_eq (hs i ρ hr).1⟩⟩

end AuxIncidence

/-- Every auxiliary edge left after the exceptional embedding appears once
in the comparison family, and no other auxiliary edge appears. -/
theorem comparison_aux (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (Φ : RRow k J hm C → Equiv.Perm V) (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i)
    (f : Edge5 V k J hm C m) (ha : Col5.aux f.2 = true) :
    (univ.filter fun i => f ∈ trialPieces α h hs Φ i).card =
      if f ∈ auxAfter α F SA ω Φ then 1 else 0 := by
  by_cases hf : f ∈ auxAfter α F SA ω Φ
  · have hex : ∃ j, AuxIncidence.Present F SA ω Φ j f := by
      rcases auxAfter_cases α Φ hf with ⟨g,x,hx,rfl⟩ | ⟨i,v,rfl⟩
      · exact AuxIncidence.covers_gap h g x hx
      · exact AuxIncidence.covers_X α h hs hΦ i v hf
    obtain ⟨j,hj⟩ := hex
    rw [ite_eq_left hf, card_eq_one]
    refine ⟨j, ?_⟩
    ext j'
    rw [mem_filter, mem_singleton, and_iff_right (mem_univ _)]
    constructor
    · intro hmem
      exact AuxIncidence.unique h (AuxIncidence.of_mem α h hs hΦ ha j' hmem) hj rfl
    · rintro rfl
      exact AuxIncidence.mem_of_present α h hs hΦ hj
  · rw [ite_eq_right hf, card_eq_zero, filter_eq_empty_iff]
    exact fun j _ hmem => hf (AuxIncidence.in_auxAfter α h hΦ
      (AuxIncidence.of_mem α h hs hΦ ha j hmem))

end
end TCF.Section5
