/- Regularity in the edge basis for the padded complex. -/
module

public import TightCycleFactors.KAtoms

@[expose] public section
noncomputable section

open Finset TCF.Keevash
set_option linter.unusedSectionVars false

namespace TCF.Design.TemplateSystem

variable {k q : ℕ} (T : TemplateSystem k) (P : T.Pad q)
  {U : Type} [Fintype U] [DecidableEq U] (cl : U → T.Cls)


open Classical

/-- The coefficients in the atom expansion of the host are its indicators. -/
theorem host_coeff (he : T.ExtendsAll P cl) (H : Finset (T.CEdge U)) (hH : T.IsHost cl H) :
    ∃ a : T.KAtom P cl →₀ ℤ,
      T.liftVec P cl (T.edgeVec H) = a.sum (fun x m => m • x.val) ∧
      ∀ x : T.KAtom P cl, ∀ (f : T.CEdge U) (ψ : LMap q U), ψ ∈ (T.cx P cl).level k →
        univ.image ψ.2 = f.1 → x.val = T.liftVec P cl (T.edgeVec {f}) →
        a x = T.edgeVec H f := by
  let j (f : H) : T.KAtom P cl :=
    ⟨_, T.edge_atom P cl he f.val (hH f.val f.property)⟩
  have hinj : Function.Injective j := by
    intro f g hfg
    obtain ⟨A,φ,hf⟩ := T.possible_top P cl he (hH _ f.property)
    obtain ⟨ψ,hψ,hm⟩ := T.edge_coord P cl A φ f.val hf
    exact Subtype.ext (T.unit_inj P cl hψ hm (congrArg Subtype.val hfg))
  let s := H.attach.image j
  let a : T.KAtom P cl →₀ ℤ := Finsupp.onFinset s (fun x => if x ∈ s then 1 else 0)
    (by intro x hx; by_contra h; simp [h] at hx)
  refine ⟨a, ?_, ?_⟩
  · have hsup : a.support ⊆ s := by
      intro x hx
      have h := Finsupp.mem_support_iff.mp hx
      by_contra hn
      simp [a, hn] at h
    rw [Finsupp.sum_of_support_subset a hsup (fun x m => m • x.val) (fun _ _ => zero_smul _ _)]
    have h1 : ∀ x ∈ s, a x = 1 := fun x hx => ite_eq_left hx
    rw [sum_congr rfl (show ∀ x ∈ s, a x • x.val = x.val by
      intro x hx; rw [h1 x hx, one_smul])]
    unfold s
    rw [sum_image hinj.injOn, T.lift_sum, ← sum_attach H]
  · intro x f ψ hψ hm hx
    have hmem : x ∈ s ↔ f ∈ H := by
      constructor
      · intro hh
        obtain ⟨g,_,rfl⟩ := mem_image.mp hh
        have hfg : f = g.val := T.unit_inj P cl hψ hm hx.symm
        exact hfg.symm ▸ g.property
      · intro hf
        exact mem_image.mpr ⟨⟨f,hf⟩,mem_attach _ _,Subtype.ext hx.symm⟩
    simp [a,hmem,edgeVec]

/-- Pass from functions in the top level to the subtype of placements, without
counting a map outside the complex or duplicating a labelled copy. -/
theorem sum_top (g : T.Active × (Fin q → U) → ℝ)
    (hz : ∀ p, p.2 ∉ (T.cx P cl).top → g p = 0) :
    ∑ p, g p = ∑ p : T.Active × T.Top P cl, g (p.1,p.2.val) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro A _
  let s := univ.filter (fun φ => φ ∈ (T.cx P cl).top)
  rw [← sum_subset (subset_univ s) (fun φ _ h => hz (A,φ)
    (fun ht => h (mem_filter.mpr ⟨mem_univ _,ht⟩)))]
  exact sum_subtype s (fun φ => (mem_filter.trans (and_iff_right (mem_univ _))).trans
    (T.mem_cx_top P cl φ)) (fun φ => g (A,φ))

theorem regular (he : T.ExtendsAll P cl) (H : Finset (T.CEdge U)) (hH : T.IsHost cl H)
    (c ω : ℝ) (y : T.Active × T.Top P cl → ℝ)
    (hb : ∀ p : T.Active × T.Top P cl, T.Allowed cl H (T.cut P cl p.1.val p.2) →
      ω * (Fintype.card U : ℝ) ^ ((k : ℤ) - q) ≤ y p ∧
      y p ≤ ω⁻¹ * (Fintype.card U : ℝ) ^ ((k : ℤ) - q))
    (hw : ∀ f ∈ H, |(∑ p : T.Active × T.Top P cl,
      if T.Allowed cl H (T.cut P cl p.1.val p.2) ∧ f ∈ T.pEdges cl (T.cut P cl p.1.val p.2)
        then y p else 0) - 1| ≤ c) :
    Keevash.IsRegular k (T.cx P cl) (T.sg P) (T.gamma P) c ω (T.liftVec P cl (T.edgeVec H)) := by
  obtain ⟨a,hs,ha⟩ := T.host_coeff P cl he H hH
  let Y (p : T.Active × (Fin q → U)) : ℝ :=
    if h : p.2 ∈ (T.cx P cl).top then y (p.1,⟨p.2,(T.mem_cx_top P cl _).mp h⟩) else 0
  have hy (p : T.Active × T.Top P cl) : Y (p.1,p.2.val) = y p := by
    unfold Y
    exact dite_eq_left (T.top_mem P cl p.2)
  refine ⟨a,hs,Y,?_,?_⟩
  · rintro ⟨A,φ⟩ hφ hle
    let t : T.Top P cl := ⟨φ,(T.mem_cx_top P cl _).mp hφ⟩
    rw [show Y (A,φ) = y (A,t) from hy (A,t)]
    exact hb (A,t) ((T.le_molecule_iff P cl he H hH A t).mp hle)
  · intro x
    obtain ⟨f,ψ,hψ,hm,hx⟩ := T.atom_rep P cl x
    rw [ha x f ψ hψ hm hx]
    let g (p : T.Active × (Fin q → U)) : ℝ :=
      if p.2 ∈ (T.cx P cl).top ∧ LeGamma k (T.cx P cl) (T.sg P) (T.gamma P)
        (molecule k (T.sg P) (T.gamma P) p.1 p.2) (T.liftVec P cl (T.edgeVec H)) ∧
        IsAtomOf k (T.cx P cl) (T.sg P) (T.gamma P) x.val p.1 p.2 then Y p else 0
    have hsum : (∑ p, g p) = ∑ p : T.Active × T.Top P cl,
        if T.Allowed cl H (T.cut P cl p.1.val p.2) ∧ f ∈ T.pEdges cl (T.cut P cl p.1.val p.2)
          then y p else 0 := by
      rw [T.sum_top P cl g (fun p hp => by simp [g,hp])]
      apply sum_congr rfl
      intro p _
      have hat : IsAtomOf k (T.cx P cl) (T.sg P) (T.gamma P) x.val p.1 p.2.val ↔
          f ∈ T.pEdges cl (T.cut P cl p.1.val p.2) := by
        rw [T.atomOf_iff P cl p.1 p.2 x.val]
        refine ⟨?_, fun h => ⟨f,h,hx⟩⟩
        rintro ⟨e,hm',he'⟩
        exact (T.unit_inj P cl hψ hm (hx.symm.trans he')).symm ▸ hm'
      simp only [g, T.top_mem P cl p.2, true_and, T.le_molecule_iff P cl he H hH p.1 p.2,
        hat, hy p]
    change (1-c) * (T.edgeVec H f : ℝ) ≤ (∑ p, g p) ∧
      (∑ p, g p) ≤ (1+c) * (T.edgeVec H f : ℝ)
    rw [hsum]
    by_cases hf : f ∈ H
    · simp only [edgeVec, ite_eq_left hf, Int.cast_one, mul_one]
      exact ⟨by linarith [(abs_le.mp (hw f hf)).1], by linarith [(abs_le.mp (hw f hf)).2]⟩
    · have hno (p : T.Active × T.Top P cl) :
          ¬ (T.Allowed cl H (T.cut P cl p.1.val p.2) ∧ f ∈ T.pEdges cl (T.cut P cl p.1.val p.2)) :=
        fun h => hf (h.1 h.2)
      simp [edgeVec,hf,hno]

end TCF.Design.TemplateSystem
