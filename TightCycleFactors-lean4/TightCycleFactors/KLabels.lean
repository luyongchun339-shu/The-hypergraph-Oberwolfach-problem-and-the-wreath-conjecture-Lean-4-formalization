/- The common label set and coordinates of a coloured edge. -/
module

public import TightCycleFactors.KBase

@[expose] public section
noncomputable section

open Finset TCF.Keevash
set_option linter.unusedSectionVars false

namespace TCF.Design.TemplateSystem

variable {k q : ℕ} (T : TemplateSystem k) (P : T.Pad q)
  {U : Type} [Fintype U] [DecidableEq U] (cl : U → T.Cls)


/-- Use a fresh block for the positions of each template. Extra isolated
labels ensure that q > k and every class is represented, even if no template
uses the class. -/
theorem exists_pad (b : T.Cls) : ∃ q > k, Nonempty (T.Pad q) := by
  let L := (Σ τ, T.Pos τ) ⊕ (Fin (k + 1) ⊕ T.Cls)
  let e := Fintype.equivFin L
  let c : L → T.Cls := Sum.elim (fun p => T.cls p.1 p.2) (Sum.elim (fun _ => b) id)
  let emb : ∀ τ, T.Pos τ ↪ Fin (Fintype.card L) := fun τ =>
    ⟨fun i => e (.inl ⟨τ,i⟩), by
      intro i j h
      have he := Sum.inl.inj (e.injective h)
      exact eq_of_heq (Sigma.mk.inj he).2⟩
  refine ⟨Fintype.card L, ?_, ⟨⟨fun i => c (e.symm i), ?_, emb, ?_, ?_⟩⟩⟩
  · simp only [L, Fintype.card_sum, Fintype.card_fin]; omega
  · intro a
    refine ⟨e (.inr (.inr a)), ?_⟩
    change c (e.symm (e (.inr (.inr a)))) = a
    rw [Equiv.symm_apply_apply]
    rfl
  · intro τ i
    change c (e.symm (e (.inl ⟨τ,i⟩))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · intro τ τ' i j h
    exact (Sigma.mk.inj (Sum.inl.inj (e.injective h))).1

theorem gamma_separate (hk : 0 < k) (A B : T.Active) (hne : A ≠ B) :
    ∃ κ : LMap q (Fin q), κ.1.card = k ∧ IsRestriction (T.sg P) κ ∧
      T.gamma P A κ ≠ T.gamma P B κ := by
  classical
  obtain ⟨s, c, hc⟩ := A.property
  let S := s.map (P.emb A.val)
  let κ : LMap q (Fin q) := ⟨S, fun x => x.val⟩
  have hS : univ.image κ.2 = S := by
    change univ.image (fun i : S => i.val) = S
    ext i
    simp
  have hcard : s.card = k := T.col_card _ _ _ hc
  refine ⟨κ, by simpa [κ, S], ⟨1, (T.sg P).one_mem, fun _ => rfl⟩, ?_⟩
  let d := Fintype.equivFin T.Col c
  have hA : T.gamma P A κ d = 1 :=
    ite_eq_left ⟨s, c, hc, hS.symm, rfl⟩
  have hB : T.gamma P B κ d = 0 := by
    apply ite_eq_right
    rintro ⟨s', c', _, he, _⟩
    obtain ⟨i, hi⟩ := card_pos.mp (hk.trans_eq hcard.symm)
    have hmem : P.emb A.val i ∈ s'.map (P.emb B.val) :=
      he.symm ▸ (show P.emb A.val i ∈ univ.image κ.2 from hS.symm ▸ mem_map_of_mem _ hi)
    obtain ⟨j, _, hj⟩ := mem_map.mp hmem
    exact hne (Subtype.ext (P.separate _ _ i j hj.symm))
  intro he
  exact one_ne_zero (hA.symm.trans ((congrFun he d).trans hB))

theorem edge_coord (A : T.Active) (φ : T.Top P cl) (f : T.CEdge U)
    (hf : f ∈ T.pEdges cl (T.cut P cl A.val φ)) :
    ∃ ψ ∈ (T.cx P cl).level k, univ.image ψ.2 = f.1 := by
  obtain ⟨⟨s,c⟩, hs, rfl⟩ := mem_image.mp hf
  have hc : T.col A.val s = some c := (mem_filter.mp hs).2
  let S := s.map (P.emb A.val)
  let ψ : LMap q U := ⟨S, fun i => φ.val i.val⟩
  refine ⟨ψ, ⟨⟨fun _ _ h => Subtype.ext (φ.property.1 h), fun i => φ.property.2 _⟩,
    by simp [ψ, S, T.col_card _ _ _ hc]⟩, ?_⟩
  change univ.image (fun i : S => φ.val i.val) = s.image (φ.val ∘ P.emb A.val)
  ext x
  simp [S, mem_map]

theorem lift_at {ψ : LMap q U} (hψ : ψ ∈ (T.cx P cl).level k)
    {f : T.CEdge U} (hf : univ.image ψ.2 = f.1) (v : T.CEdge U → ℤ) :
    T.liftVec P cl v ψ (Fintype.equivFin T.Col f.2) = v f := by
  rw [liftVec_apply, ite_eq_left hψ, hf, Equiv.symm_apply_apply]

theorem edge_atom_ne (A : T.Active) (φ : T.Top P cl) (f : T.CEdge U)
    (hf : f ∈ T.pEdges cl (T.cut P cl A.val φ)) :
    T.liftVec P cl (T.edgeVec {f}) ≠ 0 := by
  obtain ⟨ψ, hψ, he⟩ := T.edge_coord P cl A φ f hf
  intro hz
  have ht := T.lift_at P cl hψ he (T.edgeVec {f})
  simp [hz, edgeVec] at ht

end TCF.Design.TemplateSystem
