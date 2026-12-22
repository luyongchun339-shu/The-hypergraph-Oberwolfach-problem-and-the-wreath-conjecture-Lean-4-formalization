/- Stage 7. Host hypotheses for random thinning and the placement weight estimates. -/
module

public import TightCycleFactors.StageThinRates
public import TightCycleFactors.StageWeight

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

include R in
/-- The thinning probabilities are a valid selection law for Lemma 2.2.
The expected placement weights cover main and auxiliary edges to tolerance ε. -/
theorem setting [NeZero C] (hc : 0 < c) (hc₀ : 0 < δ₀) (hδ : 0 < δ) (hδ' : δ ≤ c/8)
    {ξ d ε : ℝ} (hx : 0 < ξ) (hxc : ξ ≤ c/8) (hd : 0 < d) (hd' : 2*d ≤ 1)
    (he : 3*δ + ξ + d ≤ ε) :
    Valid (enc5 α k hm C simp) (rate α R ξ d) d ∧
    (T5 k J simp).RandomHostSetting (cl5 α) (Fintype.card V) (univ.map Function.Embedding.inl)
      (haux5 α (markOf F SA) ω) (dec5 α) (rate α R ξ d) c (capC k J) (lower k J c)
      (Fintype.card (Option (Pool k J × BType k))) ∧
    ∃ w, (T5 k J simp).WeightCondition (cl5 α) ε (min ((1/2:ℝ)^(5*J)) δ₀)
      (max ((6:ℝ)^(5*J)) (4^(k+1))) (Fintype.card V)
      (haux5 α (markOf F SA) ω) (rate α R ξ d) w := by
  have hk := R.rows.hk
  have hj := R.rows.hJ
  have hJ : 2*k ≤ 5*J := by omega
  have hh := rate_bounds α R hc hδ' hδ hx hxc hd hd'
  have hsum (e : Finset V) : ∑ f ∈ enc5 α k hm C simp e, rate α R ξ d f ≤ 1 := by
    by_cases he : e.card = k
    · rw [rate_sum α R hc hδ' ξ d e he]
      exact sub_le_self _ (hc.le.trans (density α R hc hx hxc).1)
    · have hem : enc5 α k hm C simp e = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro f hf
        obtain ⟨hmain,rfl⟩ := (enc_iff α hk hJ).mp hf
        exact he (card_physicalEdge α hk hJ hmain)
      rw [hem,sum_empty]
      exact zero_le_one
  refine ⟨⟨hd,hd',?_,hsum⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro e f hf
    exact (lower_pos hc (by omega : 0 < J)).le.trans (hh f ((enc_iff α hk hJ).mp hf).1).1
  · intro u v huv hu
    obtain ⟨x,_,rfl⟩ := mem_map.mp hu
    cases v with
    | inl y => exact mem_map.mpr ⟨y,mem_univ _,rfl⟩
    | inr z => exact absurd huv nofun
  · rw [card_map,card_univ]
  · intro κ
    exact ⟨(R.classes κ).1,by exact_mod_cast (R.classes κ).2⟩
  · intro f hf
    exact haux5_possible hk hJ α _ _ (fun g => by rw [card_interior]; exact (sizes α R).2.2) hf
  · exact fun _ hf ha => dec5_spec hk hJ α hf ha
  · exact card_encodings_le hk hJ R.rows.hm2 α
  · exact fun f hf ha => (hh f ⟨hf,ha⟩).1
  · intro e
    by_cases hsub : e ⊆ univ.map Function.Embedding.inl
    · have h := hsum (raw e)
      unfold enc5 at h
      rwa [map_raw hsub] at h
    · have hem : (T5 k J simp).encodings (cl5 α) (dec5 α) e = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro f hf
        obtain ⟨_,hp,ha,rfl⟩ := mem_filter.mp hf
        exact hsub (dec5_spec hk hJ α hp ha).1
      rw [hem,sum_empty]
      exact zero_le_one
  · refine weightCondition_T5 α R.rows R.sa R.skew R.bias R.small R.size hc₀
      (fun hs i => R.many i hs) (by linarith) ?_ _ (fun f hf => (hh f hf).2.trans he)
    intro i
    have hsize : (Fintype.card V:ℝ) ≤ 2 * ((Fintype.card V - (k-1)*m : ℕ) : ℝ) := by
      have h := R.small
      rw [mul_assoc] at h
      have := Nat.mul_le_mul_right m (show k-1 ≤ J by omega)
      exact_mod_cast (show Fintype.card V ≤ 2 * (Fintype.card V - (k-1)*m) by omega)
    refine (R.hex i).trans ((mul_le_mul_of_nonneg_left hsize hδ.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end TCF.Section5.Thin
