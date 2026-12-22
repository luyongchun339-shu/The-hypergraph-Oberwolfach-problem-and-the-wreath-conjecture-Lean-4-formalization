/- The split between rows with many and few short cycles, in uniform form. -/
module

public import TightCycleFactors.StageRecoverTransport
public import TightCycleFactors.Statements

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TCF.Section5.Recover

open Section6

structure GridSize (k J : ℕ) (η : ℝ) : Prop where
  big : 4*k*(k-1) ≤ J
  twice : 2*k ≤ J
  large : 6*(k:ℝ) ≤ η*J
  bias : 256*(k:ℝ)^2*Kbal k ≤ η*J*(k.factorial:ℝ)
  bd : 8*((k:ℝ)-1)*Kbd k ≤ J*(k.factorial:ℝ)

theorem choose_grid (k : ℕ) {η : ℝ} (hη : 0 < η) : ∃ J, GridSize k J η := by
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  obtain ⟨j,hj⟩ := exists_nat_gt (max (6*(k:ℝ)/η)
    (max (256*(k:ℝ)^2*Kbal k / (η*k.factorial)) (8*((k:ℝ)-1)*Kbd k / k.factorial)))
  let J := 4*k*(k-1)+2*k+j
  have hu : (j:ℝ) ≤ J := by exact_mod_cast (by unfold J; omega : j ≤ J)
  obtain ⟨h1,h2,h3⟩ := (show _ ∧ _ ∧ _ from by
    have h := hj.le.trans hu
    rw [max_le_iff,max_le_iff] at h
    exact h)
  refine ⟨J,by unfold J; omega,by unfold J; omega,?_,?_,?_⟩
  · exact ((div_le_iff₀ hη).mp h1).trans_eq (mul_comm _ _)
  · exact ((div_le_iff₀ (mul_pos hη hf)).mp h2).trans_eq (by ring)
  · exact (div_le_iff₀ hf).mp h3

/-- The input after choosing the grid and relabelling the rows. No
parameters need to be chosen using the order of the original list. -/
def GridStep : Prop :=
  ∀ (k J : ℕ) (η : ℝ), 3 ≤ k → 0 < η → GridSize k J η →
    ∀ (simp : Bool) (c δ₀ : ℝ), 0 < c → 0 < δ₀ →
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
    ∀ (V ι : Type) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι],
      n₀ ≤ Fintype.card V →
    ∀ (e hm C m : ℕ) [NeZero hm] [NeZero C] [NeZero m],
      m = 2^e → m = 2*hm → 2*J*m ≤ Fintype.card V → Fintype.card V < 4*J*m →
      c * Fintype.card V ≤ (hm:ℝ) → c * Fintype.card V ≤ (C:ℝ) →
      C ≤ capC k J * Fintype.card V →
      Fintype.card (RRow k J hm C) ≤ Fintype.card ι →
      Fintype.card (RRow k J hm C) ≤ Fintype.card V ^ (k-1) →
      c ≤ (Fintype.card (RRow k J hm C) : ℝ) * Fintype.card V /
        ((Fintype.card V).choose k : ℝ) →
    ∀ (H : Finset (Finset V)) (F : RRow k J hm C → TightCycleFactor k V)
      (G : ι → TightCycleFactor k V)
      (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)),
      IsKGraph k H → IsRegular H (k * (Fintype.card (RRow k J hm C) + Fintype.card ι)) →
      (maxCodegree k (kCompl k H) : ℝ) ≤ ε * Fintype.card V →
      SimplexOK simp F SA →
      (∀ i, simp = true → δ₀ * Fintype.card V ≤ ((SA i).card : ℝ)) →
      (∀ i, η * Fintype.card V ≤ (vertsRemaining (F i) (SA i) : ℝ)) →
      (∀ i, (numRemaining (F i) (SA i) : ℝ) ≤ ε * Fintype.card V) →
      HasFactorDecomposition H (Sum.elim F G)

def RetainedStep (k : ℕ) (η : ℝ) (simp : Bool) (δ₀ ε : ℝ) (n₀ : ℕ) : Prop :=
  ∀ (V ι : Type) [Fintype V] [DecidableEq V] [Fintype ι],
    n₀ ≤ Fintype.card V →
    ∀ (H : Finset (Finset V)) (F : ι → TightCycleFactor k V) (R : Finset ι)
      (SA : (i : ι) → Finset (Fin (F i).numCycles)),
      IsKGraph k H → IsRegular H (k * Fintype.card ι) →
      (maxCodegree k (kCompl k H) : ℝ) ≤ ε * Fintype.card V →
      η * (Fintype.card ι : ℝ) / 2 ≤ (R.card : ℝ) →
      (∀ i ∈ R, ∀ ρ ∈ SA i, (F i).len ρ = k + 1 ∧ simp = true) →
      (∀ i ∈ R, simp = true → δ₀ * Fintype.card V ≤ ((SA i).card : ℝ)) →
      (∀ i ∈ R, η * Fintype.card V ≤ (vertsRemaining (F i) (SA i) : ℝ)) →
      (∀ i ∈ R, (numRemaining (F i) (SA i) : ℝ) ≤ ε * Fintype.card V) →
      HasFactorDecomposition H F

set_option maxHeartbeats 900000 in
theorem retained_of_grid (late : GridStep) (k : ℕ) (hk : 3 ≤ k) (η : ℝ) (hη : 0 < η)
    (simp : Bool) (δ₀ : ℝ) (hd : 0 < δ₀) : ∃ ε : ℝ, 0 < ε ∧ ∃ n₀, RetainedStep k η simp δ₀ ε n₀ := by
  obtain ⟨J,g⟩ := choose_grid k hη
  have hj := g.twice
  have hj' : 0 < J := by omega
  let r := η / (2 ^ (k + 2) * (k.factorial : ℝ))
  have hr : 0 < r := by unfold r; positivity
  let c := min (1 / (8 * (J:ℝ))) (min (r / (4 * J)) (η/16))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨ε,hε,N,hl⟩ := late k J η hk hη g simp c δ₀ hc hd
  let ε' := min ε (1/4)
  refine ⟨ε',by unfold ε'; positivity,N + 4*J + ⌈4*(J:ℝ)/r⌉₊,?_⟩
  intro V ι _ _ _ hn H F R SA hH hreg hco hR hsa hmany hverts hnum
  classical
  let n := Fintype.card V
  have hn' : 4*J ≤ n := by unfold n; omega
  have hnp : 0 < n := by omega
  let : Nonempty V := Fintype.card_pos_iff.mp hnp
  have hnℝ : (0:ℝ) < n := by positivity
  obtain ⟨hup,hlo⟩ := Section4.edge_count_bounds (by omega : 2 ≤ k) (by omega) H hH hreg ε' hco
  have hlo' : (n.choose k:ℝ) / 2 ≤ Fintype.card ι * (n:ℝ) := by
    have hq : 2 * ε' * (n.choose k:ℝ) ≤ 2 * (1/4) * (n.choose k:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
        (by positivity)
    change _ - _ ≤ 2 * ε' * (n.choose k:ℝ) at hlo
    unfold n at *
    linarith
  have hr1 : r * (n:ℝ)^(k-1) ≤ R.card :=
    (Section4.c₁_bound (by omega : 1 ≤ k) (by omega) hη.le (le_refl r) hlo').trans hR
  have hr2 : R.card ≤ n^(k-1) := by
    apply (card_le_univ R).trans
    apply le_of_mul_le_mul_right _ hnp
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact le_trans (by exact_mod_cast hup : Fintype.card ι * n ≤ n.choose k)
      (Nat.choose_le_pow n k)
  obtain ⟨e,hm,m,hpow,hm2,h1,_,h2⟩ := exists_m hj' hn'
  have hmp : 0 < m := by rw [hpow]; positivity
  have : NeZero m := ⟨by omega⟩
  have : NeZero hm := ⟨by omega⟩
  let C := Cof k J hm R.card
  have h3 : 4 * J * hm ≤ n := by nlinarith
  have h4 : n < 8 * J * hm := by nlinarith
  have hnr : 4*(J:ℝ)/r ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by unfold n; omega : ⌈4*(J:ℝ)/r⌉₊ ≤ n))
  obtain ⟨hc1,hc2,hb⟩ := Cof_bounds hk (by omega) hr hnr h3 h4 hr1 hr2
  have hC : c * n ≤ (C:ℝ) :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hnℝ.le).trans hc1
  have : NeZero C := ⟨Nat.ne_of_gt (by exact_mod_cast (mul_pos hc hnℝ).trans_le hC)⟩
  have hhm : c * n ≤ (hm:ℝ) := by
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) hnℝ.le).trans
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast h4.le
  let B := Fintype.card (RRow k J hm C)
  have hB : 2*B ≤ R.card := two_mul_card_rrow_le _ _ _ _
  have hbn : c ≤ (B:ℝ) * n / (n.choose k:ℝ) := by
    have hpos : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
    rw [le_div_iff₀ hpos]
    have hcm : c ≤ η/16 := (min_le_right _ _).trans (min_le_right _ _)
    have hbr : η * (Fintype.card ι : ℝ) / 8 ≤ B := by
      change (R.card:ℝ)/4 ≤ B at hb
      linarith
    apply (mul_le_mul_of_nonneg_right hcm hpos.le).trans
    linarith [mul_le_mul_of_nonneg_left hlo' hη.le, mul_le_mul_of_nonneg_right hbr hnℝ.le]
  obtain ⟨ρ,hρ⟩ := exists_reserved (k := k) (J := J) (hm := hm) (C := C) R (by omega)
  let I := {j // j ∉ Set.range ρ}
  let E : RRow k J hm C ⊕ I ≃ ι := splitRows ρ
  have hcard : B + Fintype.card I = Fintype.card ι := by
    simpa only [Fintype.card_sum] using Fintype.card_congr E
  have hhalf : B ≤ Fintype.card I := by have := card_le_univ R; omega
  apply undo_rows E H F
  have heq : F ∘ E = Sum.elim (F ∘ ρ) (fun i : I => F i.val) := by
    funext i
    cases i <;> rfl
  rw [heq]
  refine hl V I (by omega) e hm C m hpow hm2 h1 h2 hhm hC hc2 hhalf (show B ≤ n^(k-1) by omega) hbn H
    (F ∘ ρ) (fun i => F i.val) (fun i => SA (ρ i)) hH ?_ ?_
    (fun i => hsa _ (hρ i)) (fun i => hmany _ (hρ i)) (fun i => hverts _ (hρ i)) ?_
  · rw [← hcard] at hreg
    exact hreg
  · exact hco.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnℝ.le)
  · exact fun i => (hnum _ (hρ i)).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnℝ.le)

/-- Take the tolerance for the case without simplex templates first. This
provides the positive density threshold required in the other case. -/
theorem lemma_3_2_of_grid (late : GridStep) : Lemma_3_2 := by
  intro k hk η hη
  obtain ⟨ε₁,h₁,N₁,L₁⟩ := retained_of_grid late k hk η hη false 1 one_pos
  let δ₀ := ε₁ / 2
  obtain ⟨ε₂,h₂,N₂,L₂⟩ := retained_of_grid late k hk η hη true δ₀ (by unfold δ₀; positivity)
  let ε := min δ₀ ε₂
  refine ⟨ε,by unfold ε δ₀; positivity, max N₁ N₂, ?_⟩
  intro V _ _ hn ι _ _ H hH hreg hco F hgood
  classical
  let G := univ.filter fun i => η * (Fintype.card V : ℝ) ≤ ((F i).h : ℝ) ∧
      ((F i).numCyclesGE (k + 2) : ℝ) ≤ ε * (Fintype.card V : ℝ)
  let G₁ := G.filter fun i => δ₀ * (Fintype.card V : ℝ) ≤ (aOf (F i) : ℝ)
  let G₂ := G.filter fun i => ¬δ₀ * (Fintype.card V : ℝ) ≤ (aOf (F i) : ℝ)
  have ht : (G₁.card : ℝ) + G₂.card = G.card := by
    exact_mod_cast (show G₁.card + G₂.card = G.card from card_filter_add_card_filter_not _)
  change η * (Fintype.card ι:ℝ) ≤ (G.card:ℝ) at hgood
  have hn0 : (0:ℝ) ≤ Fintype.card V := by positivity
  by_cases hcase : (G.card : ℝ) / 2 ≤ (G₁.card : ℝ)
  · have hb : ε * Fintype.card V ≤ ε₂ * (Fintype.card V:ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hn0
    refine L₂ V ι (by omega) H F G₁ (fun i => shortCycles (F i)) hH hreg
      (hco.trans hb) (by linarith) ?_ ?_ ?_ ?_
    · exact fun _ _ _ hr => ⟨(mem_filter.mp hr).2,rfl⟩
    · exact fun _ hi _ => (mem_filter.mp hi).2
    · intro i hi
      rw [vertsRemaining_shortCycles]
      exact (mem_filter.mp (mem_filter.mp hi).1).2.1
    · intro i hi
      rw [numRemaining_shortCycles]
      exact (mem_filter.mp (mem_filter.mp hi).1).2.2.trans hb
  · have hb : ε * Fintype.card V ≤ δ₀ * (Fintype.card V:ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hn0
    have h₀ : 0 ≤ δ₀ * Fintype.card V := by unfold δ₀; positivity
    have hd : ε₁ * Fintype.card V = 2 * (δ₀ * Fintype.card V) := by unfold δ₀; ring
    refine L₁ V ι (by omega) H F G₂ (fun _ => ∅) hH hreg
      (hco.trans (by linarith)) (by linarith) (by simp) (by simp) ?_ ?_
    · intro i hi
      rw [vertsRemaining_empty]
      exact (mem_filter.mp (mem_filter.mp hi).1).2.1.trans (by exact_mod_cast (F i).h_le)
    · intro i hi
      rw [numRemaining_empty, numCycles_eq, Nat.cast_add]
      have hnum := (mem_filter.mp (mem_filter.mp hi).1).2.2
      have ha := not_le.mp (mem_filter.mp hi).2
      linarith

end TCF.Section5.Recover
