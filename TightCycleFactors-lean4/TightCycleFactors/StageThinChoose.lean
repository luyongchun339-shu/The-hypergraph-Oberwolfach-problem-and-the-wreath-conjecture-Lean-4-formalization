/-
Stage 7. Choose one rounded family for each boundary slot. Use the
internal encoding on all remaining physical edges outside the packing.
-/
module

public import TightCycleFactors.StageThinRates

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TCF.Section5.Thin
open Section6 Sparse FinProb

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {k J hm C m : ℕ} [NeZero m] {simp : Bool} (α : Fin J × ZMod m ↪ V)

variable {ι : Type} [Fintype ι] {c c₃ δ₀ δ : ℝ} {a : ℕ}
  {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m}
  {β : (Fin (2*k) → V) → ℝ} {H : Finset (Finset V)} {G : ι → TightCycleFactor k V}
  {Φ : RRow k J hm C → Equiv.Perm V}

omit [Nonempty V] [Fintype V] [DecidableEq V] [NeZero m] in
private theorem slot_card (S : Finset (Edge5 V k J hm C m)) (l : Slot5 V k J hm C m) :
    slotCount (members5 S) l = (S.filter fun f => key5 f = some l).card := by
  unfold slotCount
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_filter.mpr ⟨i.property, (mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro f hf
    obtain ⟨hf,he⟩ := mem_filter.mp hf
    exact ⟨⟨f,hf⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

set_option maxHeartbeats 1200000 in
/-- Choose all encodings, with exact slot counts and a bound on where
changes to the initial draw can occur. -/
theorem choose_main (R : Ready simp c c₃ δ₀ δ a α F SA ω β H G Φ)
    (hc : 0 < c) (hδ : δ ≤ c/8)
    (x : Trial V k J hm C m)
    (hx : ∀ e f b, x e = some (f,b) → f ∈ enc5 α k hm C simp e)
    (hround : ∀ i : Index k J hm C m, ∃ b : Finset (Edge5 V k J hm C m),
      b.card = target F SA ω i ∧
      (outcome (choices α i) (physicalEdge α) keep x).filter
        (fun f => physicalEdge α f ∈ H \ excUnion5 F SA ω Φ) ⊆ b ∧
      b ⊆ (outcome (choices α i) (physicalEdge α) chose x).filter
        (fun f => physicalEdge α f ∈ H \ excUnion5 F SA ω Φ))
    (P : ι → Finset (Finset V))
    (hpack : IsPacking (pack (H \ excUnion5 F SA ω Φ) x) (fun i => (G i).edges) P) :
    ∃ S : Finset (Edge5 V k J hm C m),
      (∀ f ∈ S, Main5 α simp f) ∧
      Set.BijOn (physicalEdge α) (↑S : Set (Edge5 V k J hm C m))
        ↑((H \ excUnion5 F SA ω Φ) \ univ.biUnion P) ∧
      (∀ (g : Pool k J) (τ : BType k) (y : CellC k hm C m),
        slotCount (members5 S) (g,τ,slotCoords τ y) = mslot (markOf F SA) ω g τ y.1 y.2.2) ∧
      (∀ f, Main5 α simp f → chose f (x (physicalEdge α f)) →
        physicalEdge α f ∈ H \ excUnion5 F SA ω Φ → ¬ marked (x (physicalEdge α f)) → f ∈ S) ∧
      (∀ f ∈ S, ¬ chose f (x (physicalEdge α f)) →
        marked (x (physicalEdge α f)) ∨ ∃ e ∈ pack (H \ excUnion5 F SA ω Φ) x \ univ.biUnion P,
          f = pE e) := by
  have hk := R.rows.hk
  have hj : 2*k ≤ 5*J := by have := R.rows.hJ; omega
  let T := H \ excUnion5 F SA ω Φ
  let U := T \ univ.biUnion P
  have hx' (f) (h : chose f (x (physicalEdge α f))) : Main5 α simp f := by
    unfold chose at h
    cases he : x (physicalEdge α f) with
    | none => simp [he] at h
    | some p =>
      obtain ⟨g,b⟩ := p
      rw [he] at h
      have hfg : g = f := Option.some.inj h
      exact hfg ▸ ((enc_iff α hk hj).mp (hx _ g b he)).1
  have hsurv (f) (h : chose f (x (physicalEdge α f)))
      (ht : physicalEdge α f ∈ T) : physicalEdge α f ∈ U := by
    refine mem_sdiff.mpr ⟨ht,fun hp => ?_⟩
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    have he := (mem_filter.mp (hpack.1 i hi)).2
    unfold chose at h
    rw [he] at h
    contradiction
  have huniq (f g) (hf : chose f (x (physicalEdge α f))) (hg : chose g (x (physicalEdge α g)))
      (he : physicalEdge α f = physicalEdge α g) : f = g := by
    rw [he] at hf
    exact Option.some.inj (Eq.trans (Eq.symm hf) hg)
  -- Several full indices can have the same restricted label.
  let l : Index k J hm C m → Slot5 V k J hm C m := label
  let r : Set.range l → Index k J hm C m := fun s => s.property.choose
  let rep := fun i => r ⟨l i,i,rfl⟩
  have hrep (i) : l (rep i) = l i := (show l i ∈ Set.range l from ⟨i,rfl⟩).choose_spec
  have heq (i j) (h : l i = l j) : rep i = rep j := congrArg r (Subtype.ext h)
  have htar (i) : slotCount (comparisonEdges (trialPieces α R.rows R.sa Φ)) (l i) =
      target F SA ω i := comparison_slotCount α R.rows R.sa Φ R.filling _ _ _
  choose b hb using hround
  let B := univ.biUnion fun i => b (rep i)
  have hbmem (i f) (h : f ∈ b (rep i)) :
      key5 f = some (l i) ∧ chose f (x (physicalEdge α f)) ∧ physicalEdge α f ∈ T := by
    obtain ⟨h,ht⟩ := mem_filter.mp ((hb (rep i)).2.2 h)
    obtain ⟨h,hc⟩ := (mem_filter' _).mp h
    exact ⟨(choices_spec α h).trans (congrArg some (hrep i)),hc,ht⟩
  have hB (f) (hf : f ∈ B) : chose f (x (physicalEdge α f)) ∧ physicalEdge α f ∈ U := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
    obtain ⟨-,hc,ht⟩ := hbmem i f hi
    exact ⟨hc,hsurv f hc ht⟩
  let D := U \ B.image (physicalEdge α)
  let S := B ∪ D.image (pE : Finset V → Edge5 V k J hm C m)
  have main (f) (hf : f ∈ S) : Main5 α simp f := by
    rcases mem_union.mp hf with hb | hi
    · exact hx' f (hB f hb).1
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact internal α R hc hδ e (R.graph e (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp he).1).1).1)
  have hmix (f) (hf : f ∈ B) (g) (hg : g ∈ D.image (pE : Finset V → Edge5 V k J hm C m))
      (he : physicalEdge α f = physicalEdge α g) : False := by
    obtain ⟨e,he',rfl⟩ := mem_image.mp hg
    rw [physicalEdge_pE] at he
    exact (mem_sdiff.mp he').2 (mem_image.mpr ⟨f,hf,he⟩)
  have hi : Set.InjOn (physicalEdge α) (↑S : Set (Edge5 V k J hm C m)) := by
    intro f hf g hg he
    rcases mem_union.mp hf with hf | hf <;> rcases mem_union.mp hg with hg | hg
    · exact huniq _ _ (hB f hf).1 (hB g hg).1 he
    · exact False.elim (hmix f hf g hg he)
    · exact False.elim (hmix g hg f hf he.symm)
    obtain ⟨e,h1,rfl⟩ := mem_image.mp hf
    obtain ⟨e',h2,rfl⟩ := mem_image.mp hg
    rw [physicalEdge_pE,physicalEdge_pE] at he
    rw [he]
  have hminus (f) (hf : Main5 α simp f) (hc : chose f (x (physicalEdge α f)))
      (ht : physicalEdge α f ∈ T) (hn : ¬ marked (x (physicalEdge α f))) : f ∈ S := by
    have hkeep : keep f (x (physicalEdge α f)) := by
      unfold chose at hc
      cases he : x (physicalEdge α f) with
      | none => simp [he] at hc
      | some p =>
        obtain ⟨g,b⟩ := p
        rw [he] at hc
        have heq : g = f := Option.some.inj hc
        cases b with
        | true => exact False.elim (hn ⟨g,he⟩)
        | false => rw [heq]; rfl
    rcases possible_main hk hj α hf.1 hf.2 with ⟨e,-,rfl⟩ | ⟨g,τ,y,E,-,-,rfl⟩
    · have hu := hsurv _ hc ht
      rw [physicalEdge_pE] at hu
      by_cases hb : e ∈ B.image (physicalEdge α)
      · obtain ⟨f,hf,he⟩ := mem_image.mp hb
        have heq := huniq _ _ (hB f hf).1 hc (he.trans (physicalEdge_pE α _).symm)
        exact mem_union_left _ (heq ▸ hf)
      exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hu,hb⟩))
    let i := (g,τ,y)
    apply mem_union_left
    refine mem_biUnion.mpr ⟨i,mem_univ _,(hb (rep i)).2.1 (mem_filter.mpr ⟨?_,ht⟩)⟩
    refine (mem_filter' _).mpr ⟨choices_of_key α hk hj hf ?_,hkeep⟩
    exact (key5_bE g τ y E).trans (congrArg some (hrep i).symm)
  refine ⟨S,main,⟨?_,hi,?_⟩,?_,hminus,?_⟩
  · intro f hf
    rcases mem_union.mp hf with hf | hf
    · exact (hB f hf).2
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    rw [physicalEdge_pE]
    exact (mem_sdiff.mp he).1
  · intro e he
    by_cases hb : e ∈ B.image (physicalEdge α)
    · obtain ⟨f,hf,he⟩ := mem_image.mp hb
      exact ⟨f,mem_union_left _ hf,he⟩
    exact ⟨pE e,mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨he,hb⟩)),physicalEdge_pE α e⟩
  · intro g τ y
    let i := (g,τ,y)
    have h : S.filter (fun f => key5 f = some (l i)) = b (rep i) := by
      ext f
      rw [mem_filter]
      constructor
      · rintro ⟨hf,hf'⟩
        rcases mem_union.mp hf with hf | hf
        · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hf
          have hr := heq j i (Option.some.inj ((hbmem j f hj).1.symm.trans hf'))
          rwa [hr] at hj
        obtain ⟨e,_,rfl⟩ := mem_image.mp hf
        exact absurd hf' nofun
      intro hf
      exact ⟨mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,hf⟩),(hbmem i f hf).1⟩
    rw [slot_card]
    change (S.filter fun f => key5 f = some (l i)).card = target F SA ω i
    rw [h,(hb (rep i)).1,← htar,← htar,hrep]
  intro f hf hn
  rcases mem_union.mp hf with hb | hi'
  · exact False.elim (hn (hB f hb).1)
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi'
  have hu := (mem_sdiff.mp he).1
  obtain ⟨ht,hp⟩ := mem_sdiff.mp hu
  rw [physicalEdge_pE] at hn ⊢
  cases heq : x e with
  | none => exact Or.inr ⟨e,mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,heq⟩,hp⟩,rfl⟩
  | some p =>
    obtain ⟨g,b⟩ := p
    by_cases h : marked (x e)
    · rw [heq] at h
      exact Or.inl h
    obtain ⟨hg,hge⟩ := (enc_iff α hk hj).mp (hx e g b heq)
    have hc : chose g (x (physicalEdge α g)) := by rw [hge,heq]; rfl
    have hgs := hminus g hg hc (hge.symm ▸ ht) (hge.symm ▸ h)
    have hfg := hi hf hgs ((physicalEdge_pE α e).trans hge.symm)
    rw [hge] at hc
    exact False.elim (hn (hfg.symm ▸ hc))

end TCF.Section5.Thin
