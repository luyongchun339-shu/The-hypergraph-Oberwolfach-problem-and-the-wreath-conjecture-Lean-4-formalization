/- Stage 7. Bias boundary probabilities, using the residual mass for internal encodings. -/
module

public import TightCycleFactors.StageThinTrial
public import TightCycleFactors.StageThinBound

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

def lower (k J : ℕ) (c : ℝ) := min (c/4) (slotLo k J c)
def mu (R : Ready simp c c₃ δ₀ δ a α F SA ω β H G Φ) := placementMass α R.rows R.sa β
def bd (R : Ready simp c c₃ δ₀ δ a α F SA ω β H G Φ) (e : Finset V) :=
  ∑ f ∈ (enc5 α k hm C simp e).erase (pE e), mu α R f

def rate (R : Ready simp c c₃ δ₀ δ a α F SA ω β H G Φ) (ξ d : ℝ)
    (f : Edge5 V k J hm C m) :=
  if key5 f = none then 1 - rho V ι k ξ - (1+d)*bd α R (physicalEdge α f)
  else (1+d)*mu α R f

theorem lower_pos (hc : 0 < c) (hj : 0 < J) : 0 < lower k J c := by
  unfold lower slotLo
  positivity

variable {ξ d : ℝ} (hc : 0 < c) (hδ : δ ≤ c/8)

theorem lower_mu [NeZero C] {f : Edge5 V k J hm C m} (hc : 0 < c) (hδ : δ ≤ c/8)
    (hf : Main5 α simp f) : lower k J c ≤ mu α R f := by
  have hk := R.rows.hk
  have hj := R.rows.hJ
  have hs := (sizes α R).2.2
  apply le_trans _ (placementMass_ge α R.rows R.sa R.skew
    (fun T => (R.bias T).trans (by norm_num)) R.mass (NeZero.pos C) R.large
    (by omega) hc.le R.clo ((C:ℝ)/2) le_rfl R.marked hf.1 hf.2)
  exact min_le_min (by have hb := R.blo; linarith) le_rfl

include R hc hδ in
theorem internal (e : Finset V) (he : e.card = k) :
    Main5 α simp (pE e : Edge5 V k J hm C m) := by
  obtain ⟨hw,hx,hb⟩ := R.mass e he
  have h := intWin_ge α (fun T => (R.bias T).trans (by norm_num)) e hw hb hx
  refine ⟨possible_mass α R.rows R.sa β ?_,rfl⟩
  rw [placementMass_pE]
  linarith [R.blo]

include R hc hδ in
theorem rate_sum (ξ d : ℝ) (e : Finset V) (he : e.card = k) :
    ∑ f ∈ enc5 α k hm C simp e, rate α R ξ d f = 1-rho V ι k ξ := by
  have hJ : 2*k ≤ 5*J := by have := R.rows.hJ;omega
  have hp := (enc_iff α R.rows.hk hJ).mpr ⟨internal α R hc hδ e he,physicalEdge_pE α e⟩
  rw [← add_sum_erase _ _ hp]
  have hsum : (∑ f ∈ (enc5 α k hm C simp e).erase (pE e), rate α R ξ d f) =
      (1+d)*bd α R e := by
    unfold bd
    rw [mul_sum]
    apply sum_congr rfl
    intro f hf
    obtain ⟨g,τ,x,E,rfl⟩ := exists_bE_of_mem_erase α R.rows.hk hJ hf
    simp [rate,key5_bE]
  rw [hsum]
  change (1 - rho V ι k ξ - (1+d)*bd α R (physicalEdge α (pE e : Edge5 V k J hm C m))) +
    (1+d)*bd α R e = _
  rw [physicalEdge_pE, sub_add_cancel]

theorem rate_bounds [NeZero C] (hc : 0 < c) (hδ : δ ≤ c/8) (hδ0 : 0 < δ)
    (hx : 0 < ξ) (hxc : ξ ≤ c/8) (hd : 0 < d) (hd' : 2*d ≤ 1)
    (f : Edge5 V k J hm C m) (hf : Main5 α simp f) :
    lower k J c ≤ rate α R ξ d f ∧
    |rate α R ξ d f - mu α R f| ≤ 3*δ + ξ + d := by
  let X := ratio V k J hm C
  have hj := R.rows.hJ
  have hk := R.rows.hk
  have hJ : 2*k ≤ 5*J := by omega
  have hJ0 : 0 < J := by omega
  have hlo := lower_mu α R hc hδ hf
  have hpos : 0 < mu α R f := (lower_pos hc hJ0).trans_le hlo
  obtain ⟨-, -, hX, hr⟩ := density α R hc hx hxc
  have hb0 : c ≤ X := R.blo
  let e := physicalEdge α f
  have he := card_physicalEdge α hk hJ hf
  obtain ⟨hw,hxw,hb⟩ := R.mass e he
  have hb1 : ∀ T, |β T| ≤ 1 := fun T => (R.bias T).trans (by norm_num)
  obtain ⟨hmb, hbd⟩ := mass_estimates α R.rows R.sa hb1 e
  have hx0 : 0 ≤ excWin α F SA ω β e := sum_nonneg fun i _ =>
    sum_nonneg fun φ _ => mul_nonneg (fillP_nonneg α hb1 i φ) (Nat.cast_nonneg _)
  have hbd0 : 0 ≤ bd α R e := sum_nonneg fun g hg =>
    (lower_pos hc hJ0).le.trans (lower_mu α R hc hδ
      ((enc_iff α hk hJ).mp (mem_erase.mp hg).2).1)
  change mu α R (pE e) + bd α R e = _ at hmb
  have hbd1 : bd α R e ≤ X/4 := hbd.trans hb
  have hbd2 : d * bd α R e ≤ X/8 := by
    linarith only [mul_le_mul_of_nonneg_right hd' hbd0, hbd1]
  have hbd3 : d * bd α R e ≤ d := mul_le_of_le_one_right hd.le
    (show bd α R e ≤ 1 by change X ≤ 1 at hX; linarith)
  rw [hw] at hmb
  change mu α R (pE e) + bd α R e = X - _ at hmb
  have hr' : 1 - rho V ι k ξ ≥ X - ξ := by
    have h₁ := Section4.edge_count_bounds (show 2 ≤ k by omega)
      (by have := (sizes α R).1; omega) H R.graph R.regular δ R.dense
    have hp := Nat.cast_pos (α := ℝ) |>.mpr
      (Nat.choose_pos (show k ≤ Fintype.card V by have := (sizes α R).1;omega))
    let Y := (Fintype.card ι : ℝ) * Fintype.card V / ((Fintype.card V).choose k : ℝ)
    have hxy : X + Y ≤ 1 := by
      unfold X ratio Y
      rw [← add_div]
      apply (div_le_one hp).mpr
      simpa [Nat.cast_add,add_mul] using h₁.1
    have hρ : rho V ι k ξ = Y + ξ*Y := by unfold rho wN Y; ring
    linarith [mul_le_of_le_one_right hx.le (show Y ≤ 1 by linarith)]
  by_cases hkey : key5 f = none
  · have hfe : pE e = f := by
      rcases possible_main hk hJ α hf.1 hf.2 with ⟨e',-,h⟩ | ⟨g,τ,x,E,_,_,h⟩
      · unfold e
        rw [h,physicalEdge_pE]
      · simp [h,key5_bE] at hkey
    rw [hfe] at hmb
    rw [rate,ite_eq_left hkey,abs_le]
    change _ ≤ 1 - _ - (1+d)*bd α R e ∧ _
    refine ⟨(min_le_left _ _).trans (by linarith only [hr',hb0,hbd2,hbd1,hxc,hc]),?_⟩
    change |1 - rho V ι k ξ - X| ≤ _ at hr
    rw [abs_le] at hr
    change _ ≤ 1 - _ - (1+d)*bd α R e - _ ∧ 1 - _ - (1+d)*bd α R e - _ ≤ _
    constructor <;> linarith only [hr,hmb,hxw,hx0,hδ0,hd,hbd3,mul_nonneg hd.le hbd0]
  · have hf' : f ∈ (enc5 α k hm C simp e).erase (pE e) := by
      refine mem_erase.mpr ⟨fun heq => hkey (heq.symm ▸ (rfl : key5
        (pE e : Edge5 V k J hm C m) = none)),(enc_iff α hk hJ).mpr ⟨hf,rfl⟩⟩
    have hfbd : mu α R f ≤ bd α R e := single_le_sum (fun g hg =>
      (lower_pos hc hJ0).le.trans (lower_mu α R hc hδ
        ((enc_iff α hk hJ).mp (mem_erase.mp hg).2).1)) hf'
    rw [rate,ite_eq_right hkey,abs_le]
    have hh := mul_le_mul_of_nonneg_left hfbd hd.le
    have h' := mul_pos hd hpos
    exact ⟨by linarith,by linarith,by linarith⟩

end TCF.Section5.Thin
