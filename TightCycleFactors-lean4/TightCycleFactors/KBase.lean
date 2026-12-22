/- Shared definitions for the reduction of the design criterion to Theorem 9.2. -/
module

public import TightCycleFactors.Section9
public import TightCycleFactors.Design
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false
open Finset
open TCF.Keevash

namespace TCF.Design.TemplateSystem

variable {k q : ℕ} (T : TemplateSystem k)

/-- All templates use one label set. Different templates use disjoint sets of
active labels. The remaining labels in each template are isolated positions. -/
structure Pad (q : ℕ) where
  cls : Fin q → T.Cls
  covers : Function.Surjective cls
  emb : ∀ τ, T.Pos τ ↪ Fin q
  same : ∀ τ i, cls (emb τ i) = T.cls τ i
  separate : ∀ τ τ' i j, emb τ i = emb τ' j → τ = τ'

/-- Edgeless templates contribute no terms to the host vector. -/
abbrev Active := {τ : T.Tmpl // ∃ s c, T.col τ s = some c}

variable (P : T.Pad q) {U : Type} [Fintype U] [DecidableEq U] (cl : U → T.Cls)

/-- All class-respecting embeddings of the padded positions. -/
abbrev Top := {φ : Fin q → U // Function.Injective φ ∧ ∀ i, cl (φ i) = P.cls i}

/-- Forget the isolated labels added to one template. -/
def cut (τ : T.Tmpl) (φ : T.Top P cl) : T.Placement cl τ :=
  ⟨φ.val ∘ P.emb τ, φ.property.1.comp (P.emb τ).injective,
    fun i => (φ.property.2 _).trans (P.same τ i)⟩

/-- The labelled complex of all class-respecting injections. -/
def cx : LabelledComplex q U where
  mem := {ψ | Function.Injective ψ.2 ∧ ∀ i, cl (ψ.2 i) = P.cls i.val}
  injective := fun _ h => h.1
  restrict_mem := by
    intro ψ h B hB
    refine ⟨?_, fun i => h.2 ⟨i.val, hB i.property⟩⟩
    intro i j hij
    exact Subtype.ext (congrArg (fun x : ψ.1 => x.val) (h.1
      (show ψ.2 ⟨i.val, hB i.property⟩ = ψ.2 ⟨j.val, hB j.property⟩ from hij)))

theorem mem_cx_top (φ : Fin q → U) :
    φ ∈ (T.cx P cl).top ↔ Function.Injective φ ∧ ∀ i, cl (φ i) = P.cls i := by
  constructor
  · intro h
    refine ⟨fun i j he => ?_, fun i => h.2 ⟨i, mem_univ i⟩⟩
    exact congrArg Subtype.val (h.1 (a₁ := ⟨i, mem_univ i⟩) (a₂ := ⟨j, mem_univ j⟩) he)
  · intro h
    exact ⟨fun _ _ he => Subtype.ext (h.1 he), fun i => h.2 i.val⟩

/-- Permutations preserving the class of each label. -/
def sg : Subgroup (Equiv.Perm (Fin q)) where
  carrier := {σ | ∀ i, P.cls (σ i) = P.cls i}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb i => (ha (b i)).trans (hb i)
  inv_mem' := by
    intro σ h i
    exact (h (σ.symm i)).symm.trans (congrArg P.cls (σ.apply_symm_apply i))

/-- Colour unit vectors at labelled restrictions. -/
def gamma : Gamma q T.Active (Fintype.card T.Col) := by
  classical
  exact fun A κ d => if ∃ s c, T.col A.val s = some c ∧
    s.map (P.emb A.val) = univ.image κ.2 ∧ Fintype.equivFin T.Col c = d then 1 else 0

/-- Pull the edge coordinates back along the labelled image map. -/
def liftVec : (T.CEdge U → ℤ) →+ Vec q U (Fintype.card T.Col) := by
  classical
  refine { toFun := fun v ψ d => if ψ ∈ (T.cx P cl).level k then
                v (univ.image ψ.2, (Fintype.equivFin T.Col).symm d) else 0
           map_zero' := ?_
           map_add' := ?_ }
  · funext ψ d
    simp
  · intro x y
    funext ψ d
    simp only [Pi.add_apply]
    split <;> simp

open Classical in
theorem liftVec_apply (v : T.CEdge U → ℤ) (ψ : LMap q U) d :
    T.liftVec P cl v ψ d = if ψ ∈ (T.cx P cl).level k then
      v (univ.image ψ.2, (Fintype.equivFin T.Col).symm d) else 0 := rfl

end TCF.Design.TemplateSystem
