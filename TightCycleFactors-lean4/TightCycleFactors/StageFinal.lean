/- Stage 7 of Fan and Lu. Closing the long-cycle branch. -/
module

public import TightCycleFactors.StageThinFamily
public import TightCycleFactors.StageThinChoose
public import TightCycleFactors.StageThinPerturb
public import TightCycleFactors.StageThinSetting
public import TightCycleFactors.StageThinPack
public import TightCycleFactors.StageRecoverSetup

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace TCF.Section5.Thin
open FinProb

set_option linter.unusedSectionVars false


open Section6 UnitData
set_option maxHeartbeats 1600000 in
/-- Choose all tolerances in dependency order. The packing, completion,
slot and line conditions hold on one common finite sample space. -/
theorem finalStage_of_tools (h21 : Lemma_2_1) (h22 : Design.Lemma_2_2) : FinalStage := by
  intro k J simp c δ₀ hk hJ hc hc₀
  have h2k : 0 < 2*k*(k-1) := by
    have : 0 < k-1 := by omega
    positivity
  have hj : 2*k*(k-1) < J := by
    rw [show 4*k*(k-1) = 2*(2*k*(k-1)) by ring] at hJ
    omega
  have hJ0 : 0 < J := by omega
  obtain ⟨a,ha,hcomp⟩ := h22 k hk (T5 k J simp)
  refine ⟨a,ha,?_⟩
  intro c₃ hc₃
  obtain ⟨ε,hε,n₁,hcomp⟩ := hcomp c (capC k J) (lower k J c) c₃
    (min ((1/2:ℝ)^(5*J)) δ₀) (max ((6:ℝ)^(5*J)) (4^(k+1)))
    (Fintype.card (Option (Pool k J × BType k)))
    hc (lower_pos hc hJ0) hc₃ (by positivity) (1/8) (by norm_num)
  let d := min (ε/16) (1/8)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/8 := min_le_right _ _
  have hdε : d ≤ ε/16 := min_le_left _ _
  obtain ⟨ξ₀,hξ₀,hpack⟩ := pack_whp h21 k hk c d hc hd hd'
  let ξ := min ξ₀ (min (c/8) d)
  have hx : 0 < ξ := by unfold ξ; positivity
  have hxc : ξ ≤ c/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hxd : ξ ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δp,hp,n₂,hpack⟩ := hpack ξ hx (min_le_left _ _)
  obtain ⟨n₃,hjoint⟩ := joint k J simp c d hc hd hJ0
  let δ := min (min (c/8) d) (min δp (d * slotLo k J c / 2))
  have hδ : 0 < δ := by unfold δ slotLo; positivity
  obtain ⟨hδc,hδd⟩ := le_min_iff.mp (show δ ≤ min (c/8) d from min_le_left _ _)
  obtain ⟨hδp,hδr⟩ := le_min_iff.mp
    (show δ ≤ min δp (d * slotLo k J c / 2) from min_le_right _ _)
  have hε₁ : 3*δ + ξ + d ≤ ε := by linarith only [hδd,hxd,hdε,hd]
  have hε₂ : 3*δ + 6*d + d ≤ ε := by linarith only [hδd,hdε,hd]
  refine ⟨δ,hδ,max (max n₁ n₂) n₃,?_⟩
  intro V ι _ _ _ _ hn hm C m _ _ _ α F SA ω β H G Φ R
  obtain ⟨hv,hset,w,hw⟩ := setting α R hc hc₀ hδ hδc hx hxc hd (by linarith only [hd']) hε₁
  let H' := H \ excUnion5 F SA ω Φ
  have hg : IsKGraph k H' := fun e he => R.graph e (mem_sdiff.mp he).1
  have hΔ : (maxCodegree k (kCompl k H') : ℝ) ≤ δp * Fintype.card V :=
    R.residual.trans (mul_le_mul_of_nonneg_right hδp (Nat.cast_nonneg _))
  let q := law _ _ _ hv
  let ν := μ q
  have hsel := selection_law α _ _ hv
  have hpr := pack_law α _ _ hv H' (rho V ι k ξ)
    (fun e he => rate_sum α R hc hδc ξ d e (hg e he))
  obtain ⟨hr0,hr1,_,_⟩ := density α R hc hx hxc
  have hA := @hpack V ι _ _ _ (by omega) H' G hg hΔ hr0 hr1
    (Trial V k J hm C m) ⊤ ν _ (pack H') hpr
  have hB := @hcomp (Fintype.card V) (by omega) (U5 V k hm C m) _ _ (cl5 α)
    (univ.map Function.Embedding.inl) (haux5 α (markOf F SA) ω)
    (dec5 α) (rate α R ξ d) w (Trial V k J hm C m) ⊤ ν _ select hset hsel R.aux R.dec hw
  obtain ⟨x,⟨P,hP,hL⟩,hrob,hxs,hround,hflag⟩ :=
    hjoint V ι (by omega) α R ξ hv hδr _ _ hA hB
  obtain ⟨S,hS,hdec,hslots,hminus,hplus⟩ :=
    choose_main α R hc hδc x hxs hround P hP
  have hpert := perturb α R x S (pack H' x \ univ.biUnion P) d d ε hd hd hδ hε₂
    hS hdec.2.1 hL hflag hminus hplus
  have hexc : ∀ i w, w ∈ excWins (rowData F SA i (ω i)) → w.image (Φ i) ∈ H :=
    fun i w hw => R.sub (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hw⟩)
  have hP' : IsPacking H' (fun i => (G i).edges) P :=
    ⟨fun i => (hP.1 i).trans (filter_subset _ _),hP.2⟩
  obtain ⟨hnV,_,hsize⟩ := sizes α R
  have hi (g : Pool k J) : 2*k ≤ (interior α g).card := by
    rw [card_interior]
    have := R.rows.hJ
    omega
  have hint := integerSpan_after_packing α R.rows R.sa Φ R.filling hj hi hnV cell₀
    S hS hslots H G P R.regular hexc R.unique hP' hdec
  exact hasFactorDecomposition_of_T5 α R.rows R.sa Φ R.filling S hS H G P
    hexc R.unique hP' hdec (hrob _ hpert hint)

end TCF.Section5.Thin

namespace TCF.Section5

/-- The long-cycle lemma, with just the two tools from Section 2. -/
theorem lemma_3_2_of_tools (h21 : Lemma_2_1) (h22 : Design.Lemma_2_2) : Lemma_3_2 :=
  lemma_3_2_of_finalStage (Thin.finalStage_of_tools h21 h22)

end TCF.Section5
