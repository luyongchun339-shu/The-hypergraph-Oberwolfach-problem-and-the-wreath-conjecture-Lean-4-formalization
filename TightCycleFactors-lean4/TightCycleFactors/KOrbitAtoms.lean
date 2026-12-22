/- Identifying the atoms in the labelled design with single coloured edges. -/
module

public import TightCycleFactors.KOrbit
public import TightCycleFactors.KLabels

@[expose] public section
noncomputable section

open Finset TCF.Keevash

namespace TCF.Design.TemplateSystem

set_option linter.unusedSectionVars false

variable {k q : ℕ} (T : TemplateSystem k) (P : T.Pad q)
  {U : Type} [Fintype U] [DecidableEq U] (cl : U → T.Cls)

/-- A placement cannot assign two colours to the same set. -/
theorem pEdges_unique {τ : T.Tmpl} (φ : T.Placement cl τ) {f g : T.CEdge U}
    (hf : f ∈ T.pEdges cl φ) (hg : g ∈ T.pEdges cl φ) (he : f.1 = g.1) : f = g := by
  obtain ⟨⟨s, c⟩, hs, rfl⟩ := mem_image.mp hf
  obtain ⟨⟨s', c'⟩, hs', rfl⟩ := mem_image.mp hg
  have hc : T.col τ s = some c := (mem_filter.mp hs).2
  have hc' : T.col τ s' = some c' := (mem_filter.mp hs').2
  obtain rfl := image_injective φ.property.1 (show s.image φ.val = s'.image φ.val from he)
  exact Prod.ext rfl (Option.some.inj (hc.symm.trans hc'))

open Classical in
/-- On one orbit the molecule remembers exactly the colour of that vertex set. -/
theorem molecule_orbit (A : T.Active) (φ : T.Top P cl)
    (ψ₀ : LMap q U) (h₀ : ψ₀ ∈ (T.cx P cl).level k)
    (f : T.CEdge U) (hf : f ∈ T.pEdges cl (T.cut P cl A.val φ))
    (he : univ.image ψ₀.2 = f.1) :
    (fun ψ => if ψ ∈ orbit (T.sg P) ψ₀ then
      molecule k (T.sg P) (T.gamma P) A φ.val ψ else 0) = T.liftVec P cl (T.edgeVec {f}) := by
  rw [T.molecule_eq]
  funext ψ d
  rw [T.liftVec_apply]
  by_cases ho : ψ ∈ orbit (T.sg P) ψ₀
  · obtain ⟨hψ, him⟩ := (T.orbit_iff P cl ψ₀ ψ h₀).mp ho
    rw [ite_eq_left ho, T.liftVec_apply, ite_eq_left hψ, ite_eq_left hψ]
    unfold edgeVec
    refine if_congr ?_ rfl rfl
    rw [mem_singleton]
    constructor
    · intro hg
      exact T.pEdges_unique cl _ hg hf (him.trans he)
    · intro heq
      rw [heq]
      exact hf
  · rw [ite_eq_right ho]
    by_cases hψ : ψ ∈ (T.cx P cl).level k
    · rw [ite_eq_left hψ]
      symm
      apply ite_eq_right
      intro hg
      have him := congrArg Prod.fst (mem_singleton.mp hg)
      exact ho ((T.orbit_iff P cl ψ₀ ψ h₀).mpr ⟨hψ, him.trans he.symm⟩)
    · rw [ite_eq_right hψ]
      rfl

/-- A nonzero truncation of a molecule to one orbit is precisely the lifted
indicator of one of the edges of the corresponding placement. -/
theorem atomOf_iff (A : T.Active) (φ : T.Top P cl)
    (x : Vec q U (Fintype.card T.Col)) :
    IsAtomOf k (T.cx P cl) (T.sg P) (T.gamma P) x A φ.val ↔
      ∃ f ∈ T.pEdges cl (T.cut P cl A.val φ), x = T.liftVec P cl (T.edgeVec {f}) := by
  classical
  constructor
  · rintro ⟨hne, ψ₀, h₀, hx⟩
    by_cases hex : ∃ f ∈ T.pEdges cl (T.cut P cl A.val φ), univ.image ψ₀.2 = f.1
    · obtain ⟨f, hf, he⟩ := hex
      exact ⟨f, hf, hx.trans (T.molecule_orbit P cl A φ ψ₀ h₀ f hf he)⟩
    exfalso
    apply hne
    rw [hx, T.molecule_eq]
    funext ψ d
    by_cases ho : ψ ∈ orbit (T.sg P) ψ₀
    · obtain ⟨hψ, him⟩ := (T.orbit_iff P cl ψ₀ ψ h₀).mp ho
      rw [ite_eq_left ho, T.liftVec_apply, ite_eq_left hψ]
      exact ite_eq_right fun hg => hex ⟨_, hg, him.symm⟩
    · simp only [ite_eq_right ho, Pi.zero_apply]
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨ψ₀, h₀, he⟩ := T.edge_coord P cl A φ f hf
    exact ⟨T.edge_atom_ne P cl A φ f hf, ψ₀, h₀,
      (T.molecule_orbit P cl A φ ψ₀ h₀ f hf he).symm⟩

end TCF.Design.TemplateSystem
