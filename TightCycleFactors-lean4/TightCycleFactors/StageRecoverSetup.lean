/- Assemble the grid, the choice of marks, the trial and the sparse
exceptional embedding with one choice of all the constants. -/
module

public import TightCycleFactors.StageRecoverParams
public import TightCycleFactors.StageExcAssemble
public import TightCycleFactors.Concentration
public import TightCycleFactors.RandomTests

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TCF.Section5
open Section6 UnitData Recover

private theorem anchor_budget {k J m n E : ℕ} {η : ℝ}
    (hk : 3 ≤ k) (hη : 0 < η) (hg : GridSize k J η)
    (h1 : 2*J*m ≤ n) (he : (E:ℝ) ≤ η*n/4) :
    (((k-1)*m + E:ℕ):ℝ) ≤ η * n / 2 := by
  have h1' : 2 * (J:ℝ) * m ≤ n := by exact_mod_cast h1
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  linarith [mul_le_mul_of_nonneg_right hg.large (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left h1' hη.le, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) E]

set_option maxHeartbeats 1800000 in
/-- In the grid form of Lemma 3.2, provide every input of the final step.
The tolerance governing the marked gaps and exceptional pieces is chosen
after fixing the number of clones and the density of auxiliary extensions. -/
theorem grid_of_finalStage (late : FinalStage) : GridStep := by
  intro k J η hk hη hg simp c δ₀ hc hd
  have hj := hg.twice
  have hp : 0 < J := by omega
  have hJ : 2*k ≤ 5*J := by omega
  obtain ⟨a, _, ha⟩ := late k J simp c δ₀ hk hg.big hc hd
  let K := a*(3*k+5*J+1)
  let A := 2^K
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨c₂,hc₂,n₂,h₂⟩ := stage2 lemma_2_4_i (lemma_2_4_iii_of_i lemma_2_4_i)
    k hk η hη J hg.large A hA
  let c₃ := auxDensity c c₂
  have hc₃ : 0 < c₃ := by unfold c₃ auxDensity; positivity
  obtain ⟨δ,hδ,n₇,h₇⟩ := ha c₃ hc₃
  obtain ⟨ξ,hξ,n₅,h₅⟩ := sparse_stage k J simp hk hJ hδ
  obtain ⟨ε,hε,he,N,hparams⟩ := choose_budget (k := k) (K := K) hp hA hη hc hc₂
    (lt_min hδ hξ)
  refine ⟨ε,hε,n₂+n₅+n₇+N,?_⟩
  intro V ι _ _ _ _ hn e hm C m _ _ _ hpow hm2 h1 h2 hlo hclo hchi hhalf hb hb₀
    H F G SA hH hreg hco hs hmany hh hnum
  let n := Fintype.card V
  let ν := ⌊ε * n⌋₊
  have hν (i) : numRemaining (F i) (SA i) ≤ ν := Nat.le_floor (hnum i)
  obtain ⟨Λ,E,b⟩ := hparams n (by unfold n; omega) ν (Nat.floor_le (by positivity))
  have h1' : 2*(J*m) ≤ n := by rwa [← mul_assoc]
  have hmm : m ≤ J*m := Nat.le_mul_of_pos_left _ hp
  have hmn : m ≤ n := by omega
  obtain ⟨α⟩ := exists_anchors (V := V) (show J*m ≤ Fintype.card V by unfold n at *; omega)
  have hC2 : C ≤ n^2 := hchi.trans ((Nat.mul_le_mul_right n b.cap).trans_eq (sq _).symm)
  obtain ⟨ω,_,_,hvalid,hexc,hM₁,hM₂⟩ := h₂ V (by omega) e hm C m hpow hm2 h1 h2
    (b.log.trans hclo) hC2 F SA ν hh hν b.units
  have rows : RowsOK F SA ω (5*J+k-1) :=
    ⟨hk,hj,hm2,fun u => isUnit_bsum hk hpow u,hvalid⟩
  have hmlo : c*n ≤ (m:ℝ) := hlo.trans (Nat.cast_le.mpr (by omega))
  have hcap : n ≤ capC k J*n := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hdir (d : Dir k) :
      c*n ≤ (dirSize hm C m d:ℝ) ∧ dirSize hm C m d ≤ capC k J*n := by
    cases d with
    | b _ => exact ⟨hlo,(show hm ≤ m by omega).trans (hmn.trans hcap)⟩
    | c => exact ⟨hclo,hchi⟩
    | z => exact ⟨hmlo,hmn.trans hcap⟩
  have hmark (g : Pool k J) (u : BCoord k hm) (z : ZMod m) :
      ((univ.filter fun y : Fin C => z ∈ markOf F SA (g,(u,y)) (ω (g,(u,y)))).card : ℝ) ≤ Λ :=
    (hM₁ g .c (u,⟨0,NeZero.pos C⟩,z)).trans (b.err C m hclo hchi hmlo)
  have htests : ∀ (g : Pool k J) (d : Dir k) (pos : Bool)
      (base : Fin A → CellC k hm C m),
      c₃*n + K ≤ ((univ.filter fun y : Fin (dirSize hm C m d) => ∀ i : Fin A,
        (ChosenAt ω g (cellAt d (base i) y) ↔ pos = true) ∧
        ¬ MarkedAt (markOf F SA) ω g (cellAt d (base i) y)).card : ℝ) := by
    intro g d pos base
    refine b.aux.trans (le_trans ?_ (hM₂ g d pos base))
    exact sub_le_sub (mul_le_mul_of_nonneg_left (hdir d).1 hc₂.le)
      (mul_le_mul_of_nonneg_left (b.err _ _ (hdir d).1 (hdir d).2 hmlo) (Nat.cast_nonneg _))
  obtain ⟨hcls,haux,hdec⟩ := template_stage simp α (markOf F SA) ω a c c₃ hk hj hm2 h1
    hlo hclo hchi b.cls htests
  have hE (i) : (rowData F SA i (ω i)).excVerts.card ≤ E := by
    rw [b.exc]
    exact (hexc i).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hν i)) _)
  have hE' (i) : ((rowData F SA i (ω i)).excVerts.card:ℝ) ≤ min δ ξ * n :=
    (Nat.cast_le.mpr (hE i)).trans b.smallexc
  have hwin (β : (Fin (2*k) → V) → ℝ) (hβ : ∀ T, β (tau T) = -β T)
      (w : Finset V) (hw : w.card = k) : excWin α F SA ω β w ≤ min δ ξ := by
    have hn4 : 4*k ≤ n := by have := b.large; omega
    exact (excWin_le α rows h1 hn4 (by exact_mod_cast hb) E hE Λ b.marks hmark hβ w hw).trans
      b.window
  obtain ⟨β,hskew,hbias,hexp,hbd,_⟩ := exists_biased_filling α rows (NeZero.pos C)
    h1 h2 b.large hη hg.big hg.bias hg.bd E hh hE (anchor_budget hk hη hg h1 b.biasexc)
  have ht := mul_le_mul_of_nonneg_right (min_le_right δ ξ) (Nat.cast_nonneg n)
  have hdens := hco.trans ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)).trans ht)
  obtain ⟨σ,Φ,hden,hΦ,hinj,hsub,hres,hmain,hauxline⟩ := h₅ V (by omega) hm C m hm2 h1 hchi
    α H hdens F SA ω _ rows (fun i => (hE' i).trans ht)
      (fun w hw => (hwin 0 (by simp) w hw).trans (min_le_right _ _))
  apply undo_pull σ H
  refine h₇ V ι (by omega) hm C m α F SA ω β (pull σ H) G Φ
    ⟨rows,hs,hmany,h1,h2,b.large,hclo,hchi,hcls,haux,hdec,hhalf,hb₀,?_,hskew,hbias,
      ?_,?_,hH.image_map σ.symm,?_,hden,hΦ,hinj,hsub,hres,hmain,hauxline⟩
  · exact fun g u z => (hmark g u z).trans
      (b.half.trans (div_le_div_of_nonneg_right hclo (by norm_num)))
  · exact fun w hw => ⟨hexp w hw,(hwin β hskew w hw).trans (min_le_left _ _),hbd w hw⟩
  · exact fun i => (hE' i).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
  · intro v
    unfold pull
    rw [degree_image_map_singleton, hreg]

/-- Lemma 3.2 reduced to the final packing, selection and completion step. -/
theorem lemma_3_2_of_finalStage (late : FinalStage) : Lemma_3_2 :=
  lemma_3_2_of_grid (grid_of_finalStage late)

end TCF.Section5
