/- Inputs to the last randomized step in Section 5, after the exceptional
pieces have been embedded. -/
module

public import TightCycleFactors.StageRecoverAssembly
public import TightCycleFactors.StageLine

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TCF.Section5
open Section6 UnitData Sparse

def capC (k J : ℕ) : ℕ := (8 * J) ^ (k - 2)

/-- All constants except the tolerance δ are fixed before n is chosen. -/
structure Ready {V ι : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι]
    {k J hm C m : ℕ} [NeZero m] (simp : Bool) (c c₃ δ₀ δ : ℝ) (h : ℕ)
    (α : Fin J × ZMod m ↪ V) (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (β : (Fin (2*k) → V) → ℝ)
    (H : Finset (Finset V)) (G : ι → TightCycleFactor k V)
    (Φ : RRow k J hm C → Equiv.Perm V) : Prop where
  rows : RowsOK F SA ω (5*J+k-1)
  sa : SimplexOK simp F SA
  many : ∀ i, simp = true → δ₀ * Fintype.card V ≤ ((SA i).card : ℝ)
  small : 2*J*m ≤ Fintype.card V
  large : Fintype.card V < 4*J*m
  size : 20*J ≤ Fintype.card V
  clo : c * Fintype.card V ≤ (C : ℝ)
  chi : C ≤ capC k J * Fintype.card V
  classes : ∀ κ, c * Fintype.card V ≤
      ((univ.filter fun u : U5 V k hm C m => cl5 α u = κ).card : ℝ) ∧
      (univ.filter fun u : U5 V k hm C m => cl5 α u = κ).card ≤
        capC k J * Fintype.card V
  aux : (T5 k J simp).AuxExtension (cl5 α : U5 V k hm C m → _) h c₃
    (Fintype.card V) (haux5 α (markOf F SA) ω)
  dec : (T5 k J simp).DecodeInjective (cl5 α : U5 V k hm C m → _) h (dec5 α)
  half : Fintype.card (RRow k J hm C) ≤ Fintype.card ι
  blo : c ≤ (Fintype.card (RRow k J hm C) : ℝ) * Fintype.card V /
    ((Fintype.card V).choose k : ℝ)
  marked : ∀ (g : Pool k J) (b : BCoord k hm) (z : ZMod m),
    ((univ.filter fun c' : Fin C => z ∈ markOf F SA (g,(b,c')) (ω (g,(b,c')))).card : ℝ)
      ≤ (C : ℝ) / 2
  skew : ∀ T, β (tau T) = - β T
  bias : ∀ T, |β T| ≤ 1 / 2
  mass : ∀ e : Finset V, e.card = k →
    expWin α F SA ω β e = (Fintype.card (RRow k J hm C) : ℝ) * Fintype.card V /
      ((Fintype.card V).choose k : ℝ) ∧ excWin α F SA ω β e ≤ δ ∧
    bdWin α F SA ω β e ≤ (Fintype.card (RRow k J hm C) : ℝ) * Fintype.card V /
      ((Fintype.card V).choose k : ℝ) / 4
  hex : ∀ i, ((rowData F SA i (ω i)).excVerts.card : ℝ) ≤ δ * Fintype.card V
  graph : IsKGraph k H
  regular : IsRegular H (k * (Fintype.card (RRow k J hm C) + Fintype.card ι))
  dense : (maxCodegree k (kCompl k H) : ℝ) ≤ δ * Fintype.card V
  filling : ∀ i, Φ i ∈ rowFills α F SA ω i
  unique : ∀ i w, w ∈ excWins (rowData F SA i (ω i)) → ∀ j t,
    t ∈ excWins (rowData F SA j (ω j)) → w.image (Φ i) = t.image (Φ j) → i = j
  sub : excUnion5 F SA ω Φ ⊆ H
  residual : (maxCodegree k (kCompl k (H \ excUnion5 F SA ω Φ)) : ℝ) ≤ δ * Fintype.card V
  mainLines : ∀ (s : Finset (U5 V k hm C m)) (κ : Cls5 k J) (b : Col5 k J),
    s.card = k-1 → b.aux = false →
    (((line5 simp α s κ b).filter fun e => e ∉ H \ excUnion5 F SA ω Φ).card : ℝ) ≤
      δ * Fintype.card V
  auxLines : ∀ (s : Finset (U5 V k hm C m)) (κ : Cls5 k J) (b : Col5 k J), s.card = k-1 →
    (((haux5 α (markOf F SA) ω \ auxAfter α F SA ω Φ).filter fun f =>
      f ∈ (T5 k J simp).line (cl5 α) s κ b).card : ℝ) ≤ δ * Fintype.card V

/-- The remaining uniform random selection, packing and completion step. -/
def FinalStage : Prop :=
  ∀ (k J : ℕ) (simp : Bool) (c δ₀ : ℝ), 3 ≤ k → 4*k*(k-1) ≤ J → 0 < c → 0 < δ₀ →
    ∃ h : ℕ, 0 < h ∧ ∀ c₃ : ℝ, 0 < c₃ →
      ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ,
      ∀ (V ι : Type) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι],
        n₀ ≤ Fintype.card V →
      ∀ (hm C m : ℕ) [NeZero hm] [NeZero C] [NeZero m]
        (α : Fin J × ZMod m ↪ V) (F : RRow k J hm C → TightCycleFactor k V)
        (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
        (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (β : (Fin (2*k) → V) → ℝ)
        (H : Finset (Finset V)) (G : ι → TightCycleFactor k V)
        (Φ : RRow k J hm C → Equiv.Perm V),
        Ready simp c c₃ δ₀ δ h α F SA ω β H G Φ →
        HasFactorDecomposition H (Sum.elim F G)

end TCF.Section5
