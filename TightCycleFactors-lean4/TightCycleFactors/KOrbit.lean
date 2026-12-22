/- The orbit and coordinate identities used in the proof of the design criterion. -/
module

public import TightCycleFactors.KBase

@[expose] public section
noncomputable section

open Finset TCF.Keevash

namespace TCF.Design.TemplateSystem

set_option linter.unusedSectionVars false

variable {k q : ℕ} (T : TemplateSystem k) (P : T.Pad q)
  {U : Type} [Fintype U] [DecidableEq U] (cl : U → T.Cls)

/-- Relabelling by a class-preserving permutation preserves the complex. -/
theorem adapted : (T.cx P cl).IsAdapted (T.sg P) := by
  intro σ hσ B ψ he hψ
  change ∀ i, P.cls (σ i) = P.cls i at hσ
  let g : B → ψ.1 := fun b => ⟨σ b.val, by rw [he]; exact mem_map_of_mem _ b.property⟩
  refine ⟨?_, fun i => (hψ.2 (g i)).trans (hσ i.val)⟩
  intro i j hij
  exact Subtype.ext (σ.injective (congrArg Subtype.val
    (hψ.1 (show ψ.2 (g i) = ψ.2 (g j) from hij))))

/-- A class-preserving partial bijection extends to a permutation. Add one
constraint at a time by swapping the present image and its intended value. -/
private theorem extendPartial {ι : Type} [Fintype ι] (f g : ι → Fin q)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hc : ∀ i, P.cls (f i) = P.cls (g i)) :
    ∃ σ ∈ T.sg P, ∀ i, g i = σ (f i) := by
  classical
  suffices ∀ s : Finset ι, ∃ σ ∈ T.sg P, ∀ i ∈ s, g i = σ (f i) by
    obtain ⟨σ, hσ, he⟩ := this univ
    exact ⟨σ, hσ, fun i => he i (mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, (T.sg P).one_mem, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨σ, hσ, he⟩ := ih
    have hs : ∀ i, P.cls (σ i) = P.cls i := hσ
    have heq := (hs (f a)).trans (hc a)
    refine ⟨Equiv.swap (σ (f a)) (g a) * σ, (T.sg P).mul_mem ?_ hσ, ?_⟩
    · change ∀ i, P.cls (Equiv.swap (σ (f a)) (g a) i) = P.cls i
      intro i
      by_cases h₁ : i = σ (f a)
      · rw [h₁, Equiv.swap_apply_left, heq]
      by_cases h₂ : i = g a
      · rw [h₂, Equiv.swap_apply_right, heq]
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · intro i hi
      rw [Equiv.Perm.mul_apply]
      rcases mem_insert.mp hi with rfl | hi
      · rw [Equiv.swap_apply_left]
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      have h₁ : σ (f i) ≠ σ (f a) := fun h => hia (hf (σ.injective h))
      have h₂ : σ (f i) ≠ g a := fun h => hia (hg ((he i hi).trans h))
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, he i hi]

/-- Factor the labelled map through any embedding that contains its image. -/
private theorem factor_labels {ι : Type} (ψ : LMap q U) (h : ψ ∈ (T.cx P cl).mem)
    (l : ι → Fin q) (f : ι → U) (hl : Function.Injective l)
    (hf : ∀ i, cl (f i) = P.cls (l i))
    (he : ∀ i, ∃ j, f j = ψ.2 i) :
    ∃ g : ψ.1 → ι, (∀ i, f (g i) = ψ.2 i) ∧
      IsRestriction (T.sg P) ⟨ψ.1, fun i => l (g i)⟩ := by
  choose g hg using he
  have hlg : Function.Injective (fun i => l (g i)) := by
    intro i j hij
    apply h.1
    rw [← hg i, ← hg j, hl hij]
  have hc : ∀ i, P.cls (i.val) = P.cls (l (g i)) := by
    intro i
    rw [← h.2 i, ← hf (g i), hg i]
  exact ⟨g, hg, T.extendPartial P Subtype.val _ Subtype.val_injective hlg hc⟩

/-- The quantifiers in the definition of `vecAt` describe exactly the orbit. -/
private theorem vec_condition (ψ₀ ψ : LMap q U) :
    (∃ κ : ψ.1 → Fin q, IsRestriction (T.sg P) ⟨ψ.1, κ⟩ ∧
      ∃ hm : ∀ i, κ i ∈ ψ₀.1, (∀ j ∈ ψ₀.1, ∃ i, κ i = j) ∧
        ∀ i, ψ₀.2 ⟨κ i, hm i⟩ = ψ.2 i) ↔ ψ ∈ orbit (T.sg P) ψ₀ := by
  constructor
  · rintro ⟨κ, ⟨σ, hσ, he⟩, hm, hs, hf⟩
    change ∀ i, κ i = σ i.val at he
    have hb : ψ₀.1 = ψ.1.map σ.toEmbedding := by
      ext j
      constructor
      · intro hj
        obtain ⟨i, rfl⟩ := hs j hj
        exact mem_map.mpr ⟨i.val, i.property, (he i).symm⟩
      · intro hj
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
        exact he ⟨i, hi⟩ ▸ hm ⟨i, hi⟩
    refine ⟨σ, hσ, ψ.1, hb, ?_⟩
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    funext i
    exact (hf i).symm.trans (congrArg ψ₀.2 (Subtype.ext (he i)))
  · rintro ⟨σ, hσ, B, hb, rfl⟩
    refine ⟨fun i => σ i.val, ⟨σ, hσ, fun _ => rfl⟩, ?_, ?_, fun _ => rfl⟩
    · intro i
      rw [hb]
      exact mem_map_of_mem _ i.property
    · intro j hj
      rw [hb] at hj
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      exact ⟨⟨i, hi⟩, rfl⟩

/-- Two admissible `k`-maps lie in the same orbit precisely when they
label the same set of vertices. -/
theorem orbit_iff (ψ₀ ψ : LMap q U) (h : ψ₀ ∈ (T.cx P cl).level k) :
    ψ ∈ orbit (T.sg P) ψ₀ ↔
      ψ ∈ (T.cx P cl).level k ∧ univ.image ψ.2 = univ.image ψ₀.2 := by
  constructor
  · intro ho
    obtain ⟨κ, _, hm, hs, he⟩ := (T.vec_condition P ψ₀ ψ).mpr ho
    refine ⟨?_, ?_⟩
    · obtain ⟨σ, hσ, B, hb, rfl⟩ := ho
      refine ⟨T.adapted P cl σ hσ B ψ₀ hb h.1, ?_⟩
      change B.card = k
      exact (card_map (s := B) σ.toEmbedding).symm.trans ((congrArg card hb).symm.trans h.2)
    · ext u
      constructor
      · intro hu
        obtain ⟨i, _, rfl⟩ := mem_image.mp hu
        exact mem_image.mpr ⟨⟨κ i, hm i⟩, mem_univ _, he i⟩
      · intro hu
        obtain ⟨j, _, rfl⟩ := mem_image.mp hu
        obtain ⟨i, hi⟩ := hs j.val j.property
        exact mem_image.mpr ⟨i, mem_univ _, (he i).symm.trans
          (congrArg ψ₀.2 (Subtype.ext hi))⟩
  · rintro ⟨hψ, him⟩
    have hp : ∀ i, ∃ j, ψ₀.2 j = ψ.2 i := by
      intro i
      have hi := mem_image_of_mem ψ.2 (mem_univ i)
      rw [him] at hi
      obtain ⟨j, _, hj⟩ := mem_image.mp hi
      exact ⟨j, hj⟩
    obtain ⟨g, hg, hr⟩ := T.factor_labels P cl ψ hψ.1 Subtype.val ψ₀.2
      Subtype.val_injective h.1.2 hp
    apply (T.vec_condition P ψ₀ ψ).mp
    refine ⟨fun i => (g i).val, hr, fun i => (g i).property, ?_, hg⟩
    intro j hj
    have hj' := mem_image_of_mem ψ₀.2 (mem_univ (⟨j, hj⟩ : ψ₀.1))
    rw [← him] at hj'
    obtain ⟨i, _, hi⟩ := mem_image.mp hj'
    exact ⟨i, congrArg Subtype.val (h.1.1 ((hg i).trans hi))⟩

open Classical in
private theorem gamma_coord (A : T.Active) (κ : LMap q (Fin q)) (d : Fin (Fintype.card T.Col)) :
    T.gamma P A κ d =
      if ∃ s, T.col A.val s = some ((Fintype.equivFin T.Col).symm d) ∧
        s.map (P.emb A.val) = univ.image κ.2 then 1 else 0 := by
  unfold gamma
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨s, c, hc, hs, rfl⟩
    exact ⟨s, by rw [Equiv.symm_apply_apply]; exact hc, hs⟩
  · rintro ⟨s, hc, hs⟩
    exact ⟨s, _, hc, hs, Equiv.apply_symm_apply _ _⟩

private theorem cut_mem_iff (A : T.Active) (φ : T.Top P cl) (S : Finset U) (c : T.Col) :
    (S, c) ∈ T.pEdges cl (T.cut P cl A.val φ) ↔
      ∃ s, T.col A.val s = some c ∧ (s.map (P.emb A.val)).image φ.val = S := by
  have hm (s : Finset (T.Pos A.val)) :
      (s.map (P.emb A.val)).image φ.val = s.image (T.cut P cl A.val φ).val := by
    rw [map_eq_image, image_image]
    rfl
  constructor
  · intro h
    obtain ⟨⟨s, c'⟩, hs, he⟩ := mem_image.mp h
    obtain ⟨he', rfl⟩ := Prod.mk.inj he
    exact ⟨s, (mem_filter.mp hs).2, (hm s).trans he'⟩
  · rintro ⟨s, hc, hs⟩
    rw [hm] at hs
    exact mem_image.mpr ⟨(s, c), mem_filter.mpr ⟨mem_univ _, hc⟩, Prod.ext hs rfl⟩

/-- The molecule of a padded placement is the lift of its ordinary edge vector. -/
theorem molecule_eq (A : T.Active) (φ : T.Top P cl) :
    molecule k (T.sg P) (T.gamma P) A φ.val =
      T.liftVec P cl (T.edgeVec (T.pEdges cl (T.cut P cl A.val φ))) := by
  classical
  funext ψ d
  rw [T.liftVec_apply]
  unfold molecule
  by_cases hm : ψ.1.card = k ∧ ∃ κ : ψ.1 → Fin q, IsRestriction (T.sg P) ⟨ψ.1, κ⟩ ∧
      ∀ b, φ.val (κ b) = ψ.2 b
  · let κ := hm.2.choose
    have hk : ∀ b, φ.val (κ b) = ψ.2 b := hm.2.choose_spec.2
    obtain ⟨σ, hσ, he⟩ := hm.2.choose_spec.1
    change ∀ i, P.cls (σ i) = P.cls i at hσ
    change ∀ b, κ b = σ b.val at he
    have hψ : ψ ∈ (T.cx P cl).level k := by
      refine ⟨⟨?_, ?_⟩, hm.1⟩
      · intro i j hij
        rw [← hk i, ← hk j, he i, he j] at hij
        exact Subtype.ext (σ.injective (φ.property.1 hij))
      · intro i
        rw [← hk i, φ.property.2, he i, hσ]
    have him : (univ.image κ).image φ.val = univ.image ψ.2 := by
      rw [image_image, show φ.val ∘ κ = ψ.2 from funext hk]
    rw [dite_eq_left hm, ite_eq_left hψ, T.gamma_coord]
    unfold edgeVec
    refine if_congr ?_ rfl rfl
    rw [T.cut_mem_iff, ← him]
    simp only [(image_injective φ.property.1).eq_iff]
    rfl
  · rw [dite_eq_right hm]
    by_cases hψ : ψ ∈ (T.cx P cl).level k
    · have hn : (univ.image ψ.2, (Fintype.equivFin T.Col).symm d) ∉
          T.pEdges cl (T.cut P cl A.val φ) := by
        intro he
        obtain ⟨s, _, hs⟩ := (T.cut_mem_iff P cl A φ _ _).mp he
        have hp : ∀ i, ∃ j, φ.val j = ψ.2 i := by
          intro i
          have hi := mem_image_of_mem ψ.2 (mem_univ i)
          rw [← hs] at hi
          obtain ⟨j, _, hj⟩ := mem_image.mp hi
          exact ⟨j, hj⟩
        obtain ⟨g, hg, hr⟩ := T.factor_labels P cl ψ hψ.1 id φ.val
          Function.injective_id φ.property.2 hp
        exact hm ⟨hψ.2, g, hr, hg⟩
      simp only [Pi.zero_apply, ite_eq_left hψ, edgeVec, ite_eq_right hn]
    · simp only [Pi.zero_apply, ite_eq_right hψ]

open Classical in
private theorem vecAt_coord (A : T.Active) (ψ₀ ψ : LMap q U) (d : Fin (Fintype.card T.Col)) :
    vecAt (T.sg P) (T.gamma P) A ψ₀ ψ d =
      if ψ ∈ orbit (T.sg P) ψ₀ ∧ ∃ s, T.col A.val s = some ((Fintype.equivFin T.Col).symm d) ∧
        s.map (P.emb A.val) = ψ₀.1 then 1 else 0 := by
  unfold vecAt
  by_cases ho : ψ ∈ orbit (T.sg P) ψ₀
  · have h := (T.vec_condition P ψ₀ ψ).mpr ho
    let κ := h.choose
    obtain ⟨hm, hs, _⟩ := h.choose_spec.2
    have him : univ.image κ = ψ₀.1 := by
      ext j
      constructor
      · intro hj
        obtain ⟨i, _, rfl⟩ := mem_image.mp hj
        exact hm i
      · intro hj
        obtain ⟨i, hi⟩ := hs j hj
        exact mem_image.mpr ⟨i, mem_univ _, hi⟩
    rw [dite_eq_left h, T.gamma_coord]
    refine if_congr ?_ rfl rfl
    simp only [ho, true_and]
    exact exists_congr fun s => and_congr_right fun _ => (congrArg (s.map (P.emb A.val) = ·) him).to_iff
  · have h := mt (T.vec_condition P ψ₀ ψ).mp ho
    rw [dite_eq_right h]
    simp [ho]

/-- At a coloured label set, the vector imposed by the extension condition
is exactly the atom of the corresponding coloured edge. -/
theorem vecAt_eq (A : T.Active) (ψ : LMap q U) (h : ψ ∈ (T.cx P cl).level k)
    (s : Finset (T.Pos A.val)) (c : T.Col) (hc : T.col A.val s = some c)
    (hs : s.map (P.emb A.val) = ψ.1) :
    vecAt (T.sg P) (T.gamma P) A ψ = T.liftVec P cl (T.edgeVec {(univ.image ψ.2, c)}) := by
  classical
  funext ψ' d
  have he : (∃ s', T.col A.val s' = some ((Fintype.equivFin T.Col).symm d) ∧
      s'.map (P.emb A.val) = ψ.1) ↔ (Fintype.equivFin T.Col).symm d = c := by
    constructor
    · rintro ⟨s', hc', hs'⟩
      obtain rfl := map_injective (P.emb A.val) (hs'.trans hs.symm)
      exact Option.some.inj (hc'.symm.trans hc)
    · intro he
      exact ⟨s, he.symm ▸ hc, hs⟩
  rw [T.vecAt_coord, T.liftVec_apply, T.orbit_iff P cl ψ ψ' h]
  by_cases h' : ψ' ∈ (T.cx P cl).level k <;> simp [he, h', edgeVec]

/-- No condition is imposed at an uncoloured label set. -/
theorem vecAt_zero (A : T.Active) (ψ : LMap q U) (_h : ψ ∈ (T.cx P cl).level k)
    (hn : ¬ ∃ s c, T.col A.val s = some c ∧ s.map (P.emb A.val) = ψ.1) :
    vecAt (T.sg P) (T.gamma P) A ψ = 0 := by
  classical
  funext ψ' d
  rw [T.vecAt_coord]
  apply ite_eq_right
  rintro ⟨_, s, hc, hs⟩
  exact hn ⟨s, _, hc, hs⟩

end TCF.Design.TemplateSystem
