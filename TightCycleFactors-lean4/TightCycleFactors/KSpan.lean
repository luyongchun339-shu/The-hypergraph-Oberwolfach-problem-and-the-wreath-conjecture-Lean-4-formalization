/- Integer span and recovery of a template decomposition from molecules. -/
module

public import TightCycleFactors.KLabels
public import TightCycleFactors.KOrbit

@[expose] public section
noncomputable section

open Finset TCF.Keevash
set_option linter.unusedSectionVars false

namespace TCF.Design.TemplateSystem

variable {k q : ℕ} (T : TemplateSystem k) (P : T.Pad q)
  {U : Type} [Fintype U] [DecidableEq U] (cl : U → T.Cls)


def ExtendsAll : Prop :=
  ∀ τ (φ : T.Placement cl τ), ∃ ψ : T.Top P cl, T.cut P cl τ ψ = φ

theorem active_of_edge {τ : T.Tmpl} (φ : T.Placement cl τ)
    {f : T.CEdge U} (hf : f ∈ T.pEdges cl φ) : ∃ s c, T.col τ s = some c := by
  obtain ⟨⟨s,c⟩, hs, _⟩ := mem_image.mp hf
  exact ⟨s, c, (mem_filter.mp hs).2⟩

theorem possible_top (he : T.ExtendsAll P cl) {f : T.CEdge U}
    (hf : T.Possible cl f) :
    ∃ A : T.Active, ∃ φ : T.Top P cl, f ∈ T.pEdges cl (T.cut P cl A.val φ) := by
  obtain ⟨τ, φ, hf⟩ := hf
  obtain ⟨ψ, hψ⟩ := he τ φ
  exact ⟨⟨τ, T.active_of_edge cl φ hf⟩, ψ, hψ.symm ▸ hf⟩

theorem top_mem (φ : T.Top P cl) : φ.val ∈ (T.cx P cl).top :=
  (T.mem_cx_top P cl φ.val).mpr φ.property

theorem intCombination (he : T.ExtendsAll P cl) (H : Finset (T.CEdge U))
    (hi : T.IntegerSpan cl H) :
    IsIntCombinationOfMolecules k (T.cx P cl) (T.sg P) (T.gamma P)
      (T.liftVec P cl (T.edgeVec H)) := by
  let L := AddSubgroup.closure {x : Vec q U (Fintype.card T.Col) |
    ∃ (A : T.Active) (φ : Fin q → U), φ ∈ (T.cx P cl).top ∧
      x = molecule k (T.sg P) (T.gamma P) A φ}
  suffices h : T.placementLattice cl ≤ L.comap (T.liftVec P cl) from h hi
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨τ, φ, rfl⟩
  change T.liftVec P cl (T.edgeVec (T.pEdges cl φ)) ∈ L
  by_cases hτ : ∃ s c, T.col τ s = some c
  · obtain ⟨ψ, hψ⟩ := he τ φ
    apply AddSubgroup.subset_closure
    exact ⟨⟨τ, hτ⟩, ψ.val, T.top_mem P cl ψ, by rw [molecule_eq]; simp [hψ]⟩
  · have hz : T.edgeVec (T.pEdges cl φ) = 0 := by
      funext f
      exact ite_eq_right fun hf => hτ (T.active_of_edge cl φ hf)
    rw [hz, map_zero]
    exact L.zero_mem

/-- The selected molecules are indexed by their original labelled placements.
Two different extensions of the same nonempty placement cannot both be used. -/
theorem recover_host (he : T.ExtendsAll P cl) (H : Finset (T.CEdge U))
    (hH : T.IsHost cl H)
    (hd : HasMoleculeDecomposition k (T.cx P cl) (T.sg P) (T.gamma P)
      (T.liftVec P cl (T.edgeVec H))) : T.HasDecomposition cl H := by
  classical
  obtain ⟨S, htop, hsum⟩ := hd
  let φ (p : S) : T.Top P cl := ⟨p.val.2, (T.mem_cx_top P cl _).mp (htop _ p.property)⟩
  let cutP (p : S) : Σ τ, T.Placement cl τ :=
    ⟨p.val.1.val, T.cut P cl p.val.1.val (φ p)⟩
  let E (p : S) := T.pEdges cl (cutP p).2
  have hs : (∑ p : S, T.liftVec P cl (T.edgeVec (E p))) =
      T.liftVec P cl (T.edgeVec H) := by
    rw [← hsum, ← sum_attach S]
    change (∑ p ∈ S.attach, T.liftVec P cl (T.edgeVec (E p))) = _
    exact sum_congr rfl fun p _ => (T.molecule_eq P cl p.val.1 (φ p)).symm
  have count (f : T.CEdge U) (hf : T.Possible cl f) :
      ((univ.filter fun p : S => f ∈ E p).card : ℤ) = T.edgeVec H f := by
    obtain ⟨A, ψ, hm⟩ := T.possible_top P cl he hf
    obtain ⟨κ, hκ, him⟩ := T.edge_coord P cl A ψ f hm
    have r := congrArg (fun v : Vec q U (Fintype.card T.Col) =>
      v κ (Fintype.equivFin T.Col f.2)) hs
    simpa [T.lift_at P cl hκ him, edgeVec, ← sum_filter] using r
  refine ⟨Set.range cutP, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩ f hf
    have hpos : 0 < (univ.filter fun j => f ∈ E j).card :=
      card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hf⟩⟩
    by_contra h
    have hc := count f ⟨_, _, hf⟩
    rw [edgeVec, ite_eq_right h] at hc
    omega
  · intro f hf
    have hc := count f (hH f hf)
    rw [edgeVec, ite_eq_left hf] at hc
    have hu : (univ.filter fun p => f ∈ E p).card = 1 := by omega
    obtain ⟨p, hp⟩ := card_eq_one.mp hu
    have heq (j : S) : f ∈ E j ↔ j = p := by
      simpa using (show j ∈ univ.filter (fun p => f ∈ E p) ↔ j ∈ ({p} : Finset S) by rw [hp])
    refine ⟨cutP p, ⟨⟨p, rfl⟩, (heq p).mpr rfl⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    exact congrArg cutP ((heq j).mp hj)

end TCF.Design.TemplateSystem
