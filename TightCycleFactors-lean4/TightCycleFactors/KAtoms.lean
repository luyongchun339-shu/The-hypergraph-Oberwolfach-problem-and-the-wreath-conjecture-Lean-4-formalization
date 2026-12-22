/- The edge coordinates of atoms and the order on molecules. -/
module

public import TightCycleFactors.KOrbitAtoms
public import TightCycleFactors.KSpan

@[expose] public section
noncomputable section

open Finset TCF.Keevash
set_option linter.unusedSectionVars false

namespace TCF.Design.TemplateSystem

variable {k q : ℕ} (T : TemplateSystem k) (P : T.Pad q)
  {U : Type} [Fintype U] [DecidableEq U] (cl : U → T.Cls)


abbrev KAtom := {x : Vec q U (Fintype.card T.Col) //
  IsAtom k (T.cx P cl) (T.sg P) (T.gamma P) x}

theorem atom_rep (x : T.KAtom P cl) :
    ∃ (f : T.CEdge U) (ψ : LMap q U), ψ ∈ (T.cx P cl).level k ∧
      univ.image ψ.2 = f.1 ∧ x.val = T.liftVec P cl (T.edgeVec {f}) := by
  obtain ⟨hne,A,φ,hφ,hx⟩ := x.property
  let p : T.Top P cl := ⟨φ, (T.mem_cx_top P cl φ).mp hφ⟩
  obtain ⟨f,hf,he⟩ := (T.atomOf_iff P cl A p x.val).mp ⟨hne,hx⟩
  obtain ⟨ψ,hψ,hm⟩ := T.edge_coord P cl A p f hf
  exact ⟨f,ψ,hψ,hm,he⟩

theorem edge_atom (he : T.ExtendsAll P cl) (f : T.CEdge U) (hf : T.Possible cl f) :
    IsAtom k (T.cx P cl) (T.sg P) (T.gamma P) (T.liftVec P cl (T.edgeVec {f})) := by
  obtain ⟨A,φ,hm⟩ := T.possible_top P cl he hf
  obtain ⟨hne,h⟩ := (T.atomOf_iff P cl A φ _).mpr ⟨f,hm,rfl⟩
  exact ⟨hne,A,φ.val,T.top_mem P cl φ,h⟩

theorem unit_inj {f g : T.CEdge U} {ψ : LMap q U}
    (hψ : ψ ∈ (T.cx P cl).level k) (hm : univ.image ψ.2 = f.1)
    (he : T.liftVec P cl (T.edgeVec {f}) = T.liftVec P cl (T.edgeVec {g})) : f = g := by
  have h := T.lift_at P cl hψ hm (T.edgeVec {f})
  rw [he, T.lift_at P cl hψ hm] at h
  by_contra hn
  simp [edgeVec, hn] at h

theorem elementary : IsElementary k (T.cx P cl) (T.sg P) (T.gamma P) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s g hs x hx
  obtain ⟨f,ψ,hψ,hm,he⟩ := T.atom_rep P cl x
  let d := Fintype.equivFin T.Col f.2
  have hx1 : x.val ψ d = 1 := by
    rw [he, T.lift_at P cl hψ hm]
    simp [edgeVec]
  have hy0 (y : T.KAtom P cl) (hne : y ≠ x) : y.val ψ d = 0 := by
    obtain ⟨e,_,_,_,hy⟩ := T.atom_rep P cl y
    have hn : f ≠ e := by
      intro h
      exact hne (Subtype.ext (hy.trans (h ▸ he.symm : T.liftVec P cl (T.edgeVec {e}) = x.val)))
    rw [hy, T.lift_at P cl hψ hm]
    simp [edgeVec,hn]
  have hr := congrFun (congrFun hs ψ) d
  simp only [Vec, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hr
  rw [sum_eq_single_of_mem x hx (fun y _ hn => by rw [hy0 y hn, smul_zero]), hx1] at hr
  simpa using hr

theorem lift_sum (H : Finset (T.CEdge U)) :
    T.liftVec P cl (T.edgeVec H) = ∑ f ∈ H, T.liftVec P cl (T.edgeVec {f}) := by
  rw [← map_sum]
  congr 1
  funext f
  simp [edgeVec]

theorem le_of_subset (he : T.ExtendsAll P cl) (H : Finset (T.CEdge U))
    (hH : T.IsHost cl H) (S : Finset (T.CEdge U)) (hS : S ⊆ H) :
    LeGamma k (T.cx P cl) (T.sg P) (T.gamma P)
      (T.liftVec P cl (T.edgeVec S)) (T.liftVec P cl (T.edgeVec H)) := by
  let u := fun f : T.CEdge U => T.liftVec P cl (T.edgeVec {f})
  refine ⟨(H \ S).toList.map u, ?_, ?_⟩
  · intro x hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    exact T.edge_atom P cl he f (hH f (mem_sdiff.mp (mem_toList.mp hf)).1)
  · rw [T.lift_sum, T.lift_sum, sub_eq_iff_eq_add]
    have hd : ((H \ S).toList.map u).sum = ∑ f ∈ H \ S, u f := by
      exact sum_map_toList _ _
    rw [hd]
    exact (sum_sdiff hS).symm

theorem le_nonneg {G G' : Vec q U (Fintype.card T.Col)}
    (hle : LeGamma k (T.cx P cl) (T.sg P) (T.gamma P) G' G)
    (ψ : LMap q U) (d : Fin (Fintype.card T.Col)) : G' ψ d ≤ G ψ d := by
  obtain ⟨l,hl,he⟩ := hle
  apply sub_nonneg.mp
  change 0 ≤ (G - G') ψ d
  rw [he]
  clear he
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨f,_,_,_,hx⟩ := T.atom_rep P cl ⟨x,hl _ (List.mem_cons_self ..)⟩
    rw [List.sum_cons, Pi.add_apply, Pi.add_apply]
    apply add_nonneg _ (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
    change x = _ at hx
    rw [hx, liftVec_apply]
    unfold edgeVec
    split_ifs <;> norm_num

theorem le_molecule_iff (he : T.ExtendsAll P cl) (H : Finset (T.CEdge U))
    (hH : T.IsHost cl H) (A : T.Active) (φ : T.Top P cl) :
    LeGamma k (T.cx P cl) (T.sg P) (T.gamma P)
      (molecule k (T.sg P) (T.gamma P) A φ.val) (T.liftVec P cl (T.edgeVec H)) ↔
      T.Allowed cl H (T.cut P cl A.val φ) := by
  rw [T.molecule_eq]
  refine ⟨?_, T.le_of_subset P cl he H hH _⟩
  intro h f hf
  obtain ⟨ψ,hψ,hm⟩ := T.edge_coord P cl A φ f hf
  have hl := T.le_nonneg P cl h ψ (Fintype.equivFin T.Col f.2)
  rw [T.lift_at P cl hψ hm, T.lift_at P cl hψ hm] at hl
  by_contra hn
  simp [edgeVec, hf, hn] at hl

theorem le_vecAt (he : T.ExtendsAll P cl) (H : Finset (T.CEdge U))
    (hH : T.IsHost cl H) (A : T.Active) (ψ : LMap q U)
    (hψ : ψ ∈ (T.cx P cl).level k)
    (h : ∀ s c, T.col A.val s = some c → s.map (P.emb A.val) = ψ.1 →
      (univ.image ψ.2, c) ∈ H) :
    LeGamma k (T.cx P cl) (T.sg P) (T.gamma P) (vecAt (T.sg P) (T.gamma P) A ψ)
      (T.liftVec P cl (T.edgeVec H)) := by
  by_cases ht : ∃ s c, T.col A.val s = some c ∧ s.map (P.emb A.val) = ψ.1
  · obtain ⟨s,c,hc,hs⟩ := ht
    rw [T.vecAt_eq P cl A ψ hψ s c hc hs]
    exact T.le_of_subset P cl he H hH _ (singleton_subset_iff.mpr (h s c hc hs))
  · rw [T.vecAt_zero P cl A ψ hψ ht]
    have hz : T.liftVec P cl (T.edgeVec (∅ : Finset (T.CEdge U))) = 0 := by
      rw [T.lift_sum, sum_empty]
    exact hz ▸ T.le_of_subset P cl he H hH ∅ (empty_subset _)

end TCF.Design.TemplateSystem
