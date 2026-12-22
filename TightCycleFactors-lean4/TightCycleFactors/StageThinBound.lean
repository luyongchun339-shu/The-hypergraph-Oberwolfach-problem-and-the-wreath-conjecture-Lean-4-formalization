/- Uniform estimates for a slot and the packing density. -/
module

public import TightCycleFactors.StageRecoverTransport
public import TightCycleFactors.StageThinSlots

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace TCF.Section5.Thin
open FinProb

set_option linter.unusedSectionVars false


open Section6 Sparse
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {k J hm C m : ℕ} [NeZero m] {simp : Bool} (α : Fin J × ZMod m ↪ V)

variable {ι : Type} [Fintype ι] {c c₃ δ₀ δ : ℝ} {a : ℕ}
  {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m}
  {β : (Fin (2*k) → V) → ℝ} {H : Finset (Finset V)} {G : ι → TightCycleFactor k V}
  {Φ : RRow k J hm C → Equiv.Perm V}

variable (R : Ready simp c c₃ δ₀ δ a α F SA ω β H G Φ)

def target (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (i : Index k J hm C m) :=
  mslot (markOf F SA) ω i.1 i.2.1 i.2.2.1 i.2.2.2.2

def ratio (V : Type) [Fintype V] (k J hm C : ℕ) :=
  (Fintype.card (RRow k J hm C) : ℝ) * Fintype.card V / ((Fintype.card V).choose k : ℝ)

def rho (V ι : Type) [Fintype V] [Fintype ι] (k : ℕ) (ξ : ℝ) :=
  (1+ξ) * (Fintype.card ι : ℝ) * wN k (Fintype.card V)

include R

theorem sizes : 2*k+1 ≤ Fintype.card V ∧ m ≤ Fintype.card V ∧
    5*J ≤ Fintype.card V - (k-1)*m := by
  have hJ := R.rows.hJ
  have hk := R.rows.hk
  have hs := R.size
  have hm := R.small
  have h := Nat.mul_le_mul_right m (show k-1 ≤ J by omega)
  have hm' := Nat.mul_le_mul_right m (show 1 ≤ 2*J by omega)
  rw [mul_assoc] at hm hm'
  omega

theorem density (_hc : 0 < c) {ξ : ℝ} (hx : 0 < ξ) (hxc : ξ ≤ c/8) :
    c ≤ rho V ι k ξ ∧ rho V ι k ξ ≤ 1 ∧ ratio V k J hm C ≤ 1 ∧
      |1 - rho V ι k ξ - ratio V k J hm C| ≤ 2*δ + ξ := by
  have hk := R.rows.hk
  have hn := (sizes α R).1
  obtain ⟨h1,h2⟩ := Section4.edge_count_bounds (by omega : 2 ≤ k) (by omega)
    H R.graph R.regular δ R.dense
  rw [Nat.cast_add,add_mul] at h1 h2
  let n := Fintype.card V
  let X := ratio V k J hm C
  let Y := (Fintype.card ι : ℝ) * n / (n.choose k : ℝ)
  have hp : (0:ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos (by unfold n;omega))
  have hy : X ≤ Y := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr R.half) (by positivity)) hp.le
  have hup : X + Y ≤ 1 := by
    unfold X Y ratio
    rw [← add_div]
    exact (div_le_one hp).mpr h1
  have hlo : 1 - 2*δ ≤ X + Y := by
    unfold X Y ratio
    rw [← add_div]
    apply (le_div_iff₀ hp).mpr
    unfold n at *
    linarith only [h2]
  have hx' : c ≤ X := R.blo
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hξ : 0 ≤ ξ*Y := by positivity
  have hξ' : ξ*Y ≤ ξ := mul_le_of_le_one_right hx.le (by linarith)
  have he : rho V ι k ξ = Y + ξ*Y := by unfold rho Y n wN;ring
  rw [he,abs_le]
  change _ ∧ _ ∧ X ≤ 1 ∧ _ ≤ 1 - _ - X ∧ 1 - _ - X ≤ _
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem target_bound (hc : 0 < c) (i : Index k J hm C m) :
    slotLo k J c * max ((choices α i).card : ℝ) (Fintype.card V) ≤ target F SA ω i := by
  have hJ := R.rows.hJ
  have hk := R.rows.hk
  have hj := i.2.1.j_le
  apply le_trans _ (R.mslot_ge hc i.1 i.2.1 i.2.2.1 i.2.2.2.2)
  apply mul_le_mul_of_nonneg_left _ (by unfold slotLo; positivity)
  rw [choices_card]
  apply max_le
  · exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  · exact_mod_cast Nat.le_self_pow (by omega : k-i.2.1.j ≠ 0) (Fintype.card V)

theorem loss_bound (hc : 0 < c) {d : ℝ} (hd : 0 < d) (he : δ ≤ d * slotLo k J c / 2)
    (i : Index k J hm C m) :
    (((choices α i).filter fun f => physicalEdge α f ∉ H \ excUnion5 F SA ω Φ).card : ℝ) ≤
      d * target F SA ω i / 2 := by
  have hj := i.2.1.j_le
  have hk := R.rows.hk
  apply le_trans (Nat.cast_le.mpr (choices_loss α hk i _))
  rw [Nat.cast_mul,Nat.cast_pow]
  apply le_trans (mul_le_mul_of_nonneg_left R.residual (by positivity))
  have hm := mul_le_mul_of_nonneg_left
    (R.mslot_ge hc i.1 i.2.1 i.2.2.1 i.2.2.2.2) hd.le
  have hx : k-i.2.1.j = (k-i.2.1.j-1)+1 := by omega
  rw [hx,pow_succ] at hm
  unfold target
  linarith only [hm,mul_le_mul_of_nonneg_left he (show 0 ≤
    (Fintype.card V : ℝ) ^ (k-i.2.1.j-1) * Fintype.card V by positivity)]

theorem mass_pos (hc : 0 < c) (i : Index k J hm C m)
    {f : Edge5 V k J hm C m} (hf : f ∈ choices α i) :
    0 < placementMass α R.rows R.sa β f ∧
    placementMass α R.rows R.sa β f = (target F SA ω i : ℝ) * (1 / (choices α i).card) := by
  have hk := R.rows.hk
  have hj := R.rows.hJ
  have hJ : 0 < J := by omega
  have hs := (sizes α R).2.2
  obtain ⟨E,hE,rfl⟩ := mem_image.mp hf
  obtain ⟨hi,hc'⟩ := mem_powersetCard.mp hE
  rw [placementMass_bE α R.rows R.sa R.skew _ _ _ E hi hc' (by omega),choices_card]
  have ht := R.mslot_ge hc i.1 i.2.1 i.2.2.1 i.2.2.2.2
  have ht' := lt_of_lt_of_le (by unfold slotLo; positivity) ht
  have hp := Nat.choose_pos (show k-i.2.1.j ≤ Fintype.card V - (k-1)*m by omega)
  exact ⟨by positivity,rfl⟩

end TCF.Section5.Thin
