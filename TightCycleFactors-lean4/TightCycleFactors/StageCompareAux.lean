/-
Auxiliary edges left in Stage 6 of the proof of Lemma 3.2.
-/
module

public import TightCycleFactors.StageComparison
public import TightCycleFactors.Section5Conditions

@[expose] public section

set_option linter.unusedSectionVars false
open Finset
open scoped Classical

namespace TCF.Section5

open Section6 UnitData

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ} [NeZero m]

theorem xE_eq_iff {g g' : Pool k J} {v v' : V} {x x' : CellC k hm C m} :
    xE g v x = xE g' v' x' ↔ g = g' ∧ v = v' ∧ x.1 = x'.1 ∧ x.2.1 = x'.2.1 := by
  unfold xE
  rw [Prod.mk.injEq, Col5.X.injEq]
  constructor
  · rintro ⟨he,hg⟩
    have hmem : Sum.inl v ∈ insert (Sum.inl v') (rowSet x') := he ▸ mem_insert_self _ _
    have hv : v = v' := by
      rcases mem_insert.mp hmem with heq | h
      · exact Sum.inl.inj heq
      obtain ⟨d, -, hd⟩ := mem_image.mp h
      exact absurd hd (cvert_ne_inl _ _ _)
    subst v'
    have hr : (rowSet x : Finset (U5 V k hm C m)) = rowSet x' := by
      have hn (y : CellC k hm C m) : Sum.inl v ∉ rowSet y := by
        intro h
        obtain ⟨d, -, hd⟩ := mem_image.mp h
        exact absurd hd (cvert_ne_inl _ _ _)
      simpa only [erase_insert (hn x), erase_insert (hn x')] using
        congrArg (fun s => Finset.erase s (Sum.inl v)) he
    exact ⟨hg, rfl, funext fun a => (rowSet_eq_iff.mp hr) (.b a) nofun,
      (rowSet_eq_iff.mp hr) .c nofun⟩
  · rintro ⟨hg, rfl, hb, hc⟩
    refine ⟨congrArg (insert (Sum.inl v)) (rowSet_eq_iff.mpr ?_),hg⟩
    rintro (a|_|_) hd
    · exact congrFun hb a
    · exact hc
    · exact absurd rfl hd

/-- Canonical X edge of a row. Its gap coordinate is immaterial. -/
def rowX (m : ℕ) [NeZero m] (i : RRow k J hm C) (v : V) : Edge5 V k J hm C m :=
  xE i.1 v (i.2.1,i.2.2,0)

lemma xE_row (g : Pool k J) (v : V) (x : CellC k hm C m) :
    xE g v x = rowX m (cellRow g x) v := by
  unfold rowX
  rw [xE_eq_iff]
  exact ⟨rfl,rfl,rfl,rfl⟩

lemma rowX_eq_iff {i j : RRow k J hm C} {v w : V} :
    rowX m i v = rowX m j w ↔ i = j ∧ v = w := by
  unfold rowX
  rw [xE_eq_iff]
  constructor
  · rintro ⟨hg,hv,hb,hc⟩
    exact ⟨Prod.ext hg (Prod.ext hb hc), hv⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl⟩

variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ}

/-- The only auxiliary edges removed from the Stage 3 host are the X edges
of vertices already used in exceptional pieces. -/
def auxAfter (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (Φ : RRow k J hm C → Equiv.Perm V) :
    Finset (Edge5 V k J hm C m) :=
  haux5 α (markOf F SA) ω \ univ.biUnion fun i =>
    (rowData F SA i (ω i)).excVerts.image fun v => rowX m i (Φ i v)

lemma rowX_mem_auxAfter (Φ : RRow k J hm C → Equiv.Perm V)
    (i : RRow k J hm C) (v : V) :
    rowX m i v ∈ auxAfter α F SA ω Φ ↔
      v ∈ interior α i.1 ∧ v ∉ (rowData F SA i (ω i)).excVerts.image (Φ i) := by
  unfold auxAfter
  rw [mem_sdiff, show rowX m i v ∈ haux5 α (markOf F SA) ω ↔ _ from xE_mem_haux5,
    mem_biUnion, mem_image]
  refine and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨j, -, hj⟩
    obtain ⟨w, hw, he⟩ := mem_image.mp hj
    obtain ⟨hij, hv⟩ := rowX_eq_iff.mp he
    subst j
    exact ⟨w, hw, hv⟩
  · rintro ⟨w,hw,hv⟩
    exact ⟨i, mem_univ _, mem_image.mpr ⟨w, hw, congrArg (rowX m i) hv⟩⟩

lemma sE_mem_auxAfter (Φ : RRow k J hm C → Equiv.Perm V)
    (g : Pool k J) (long : Bool) (x : CellC k hm C m) :
    sE g long x ∈ auxAfter α F SA ω Φ ↔ sE g long x ∈ haux5 α (markOf F SA) ω := by
  unfold auxAfter
  rw [mem_sdiff]
  apply and_iff_left
  intro he
  obtain ⟨j, -, hj⟩ := mem_biUnion.mp he
  obtain ⟨_, -, he⟩ := mem_image.mp hj
  exact absurd (congrArg Prod.snd he) nofun

lemma xE_notMem_auxAfter (h : RowsOK F SA ω ℓ)
    (Φ : RRow k J hm C → Equiv.Perm V) (hΦ : ∀ i, Φ i ∈ rowFills α F SA ω i)
    (i : RRow k J hm C) (v : V)
    (hv : v ∈ ancSrc (rowData F SA i (ω i)) ∨ v ∈ (rowData F SA i (ω i)).excVerts) :
    xE i.1 (Φ i v) (i.2.1,i.2.2,(0 : ZMod m)) ∉ auxAfter α F SA ω Φ := by
  intro he
  obtain ⟨hint, hn⟩ := (rowX_mem_auxAfter α Φ i (Φ i v)).mp he
  rcases hv with ha | hexc
  · have ha' := mem_image_of_mem (ancMap (rowData F SA i (ω i)) (rowAnc α i (ω i).2)) ha
    rw [h.image_ancMap α i, ← mem_fills.mp (hΦ i) v ha] at ha'
    exact (mem_sdiff.mp ha').2 hint
  exact hn (mem_image_of_mem _ hexc)

lemma auxAfter_cases (Φ : RRow k J hm C → Equiv.Perm V)
    {f : Edge5 V k J hm C m} (hf : f ∈ auxAfter α F SA ω Φ) :
    (∃ g x, ¬ MarkedAt (markOf F SA) ω g x ∧ f = sE g (decide (ChosenAt ω g x)) x) ∨
    ∃ i v, f = rowX m i v := by
  rcases mem_union.mp (mem_sdiff.mp hf).1 with hs | hx
  · obtain ⟨⟨g,x⟩, hm, rfl⟩ := mem_image.mp hs
    exact .inl ⟨g,x,(mem_filter.mp hm).2, rfl⟩
  · obtain ⟨⟨g,x,v⟩, -, rfl⟩ := mem_image.mp hx
    exact .inr ⟨_, _, xE_row g v x⟩

lemma auxAfter_aux (Φ : RRow k J hm C → Equiv.Perm V)
    (f : Edge5 V k J hm C m) (hf : f ∈ auxAfter α F SA ω Φ) : Col5.aux f.2 = true := by
  rcases auxAfter_cases α Φ hf with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

end

end TCF.Section5
