/-
Section 9, deterministic part of the packing argument. Theorem 9.1 is a hypothesis.
-/
module

public import TightCycleFactors.PackingTesters

@[expose] public section

open Finset
namespace TCF.Packing
variable {k : ℕ} {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

lemma sum_codegrees (hk : 1 ≤ k) {G : Finset (Finset V)} (hG : IsKGraph k G) :
    ∑ S ∈ powersetCard (k-1) (univ : Finset V), (degree G S : ℝ) =
      (G.card : ℝ) * k := by
  classical
  simp only [degree, ← sum_boole]
  rw [sum_comm]
  have each : ∀ e ∈ G, (∑ S ∈ powersetCard (k-1) (univ : Finset V),
      if S ⊆ e then (1 : ℝ) else 0) = k := by
    intro e he
    have he' : (powersetCard (k-1) (univ : Finset V)).filter (· ⊆ e) =
        powersetCard (k-1) e := by
      ext S
      simp [and_comm]
    rw [sum_boole, he', card_powersetCard, hG e he, choose_pred_self hk]
  rw [sum_congr rfl each, sum_const, nsmul_eq_mul]

lemma typical_degree (hk : 1 ≤ k) {G : Finset (Finset V)} (hG : IsKGraph k G)
    {t : ℕ} (ht : 0 < t) {ρ ε : ℝ} (hT : EJ.IsTypical k ε t ρ G)
    {S : Finset V} (hS : S.card = k - 1) :
    (1-ε) * ρ * Fintype.card V ≤ (degree G S : ℝ) ∧
      (degree G S : ℝ) ≤ (1+ε) * ρ * Fintype.card V := by
  have eq : degree G S = (univ.filter (EJ.IsCommonNeighbour G {S})).card := by
    rw [degree_eq_card_filter_insert hk hG hS]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, EJ.IsCommonNeighbour, mem_singleton, forall_eq]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    intro hv
    rw [insert_eq_of_mem hv] at h
    have := hG S h
    omega
  rw [eq]
  simpa only [card_singleton, pow_one] using
    hT {S} (by simpa using hS) (by simp) (by rw [card_singleton]; exact ht)

lemma typical_size (hk : 1 ≤ k) {G : Finset (Finset V)} (hG : IsKGraph k G)
    {t : ℕ} (ht : 0 < t) {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : ε ≤ 1)
    (hT : EJ.IsTypical k ε t ρ G) :
    (1-ε) * ρ * ((Fintype.card V).choose k : ℝ) ≤ G.card := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  apply le_of_mul_le_mul_right _ hk'
  rw [← sum_codegrees hk hG]
  have hc := Nat.choose_succ_right_eq (Fintype.card V) (k-1)
  rw [show k-1+1 = k by omega] at hc
  have hc' : ((Fintype.card V).choose k : ℝ) * k ≤
      ((Fintype.card V).choose (k-1) : ℝ) * Fintype.card V := by
    exact_mod_cast hc.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  calc
    _ ≤ (1-ε) * ρ * (((Fintype.card V).choose (k-1) : ℝ) * Fintype.card V) := by
        rw [mul_assoc _ _ (k : ℝ)]
        exact mul_le_mul_of_nonneg_left hc' (mul_nonneg (sub_nonneg.mpr hε) hρ)
    _ = ∑ _S ∈ powersetCard (k-1) (univ : Finset V), (1-ε) * ρ * Fintype.card V := by
        rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := sum_le_sum fun S hS => (typical_degree hk hG ht hT (mem_powersetCard.mp hS).2).1

/-- An explicit lower bound on `(N)_k / N^k`. -/
lemma desc_lower {N : ℕ} (hk : 1 ≤ k) (hN : k ≤ N) {ξ : ℝ}
    (h : (k : ℝ)^2 ≤ ξ * N) :
    (1-ξ) * (N : ℝ)^k ≤ (k.factorial : ℝ) * (N.choose k : ℝ) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hk' : (k : ℝ) ≤ N := by exact_mod_cast hN
  have a : -2 ≤ -(k : ℝ) / N := by
    rw [le_div_iff₀ hN']
    linarith
  have b : 1 - ξ ≤ (1 + -(k : ℝ) / N)^k := by
    apply le_trans _ (one_add_mul_le_pow a k)
    rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hN']
    linarith
  calc
    _ ≤ (1 + -(k : ℝ) / N)^k * (N : ℝ)^k := by gcongr
    _ = ((N : ℝ) - k)^k := by
        rw [← mul_pow, add_mul, div_mul_cancel₀ _ hN'.ne', one_mul, sub_eq_add_neg]
    _ ≤ ((N + 1 - k : ℕ) : ℝ)^k := by
        rw [Nat.cast_sub (by omega : k ≤ N+1), Nat.cast_add, Nat.cast_one]
        gcongr; linarith
    _ ≤ _ := by
        have h' := Nat.pow_sub_le_descFactorial N k
        rw [Nat.descFactorial_eq_factorial_mul_choose] at h'
        exact_mod_cast h'

lemma residual_bound {M N L W R α ε ξ ρ : ℝ}
    (hN : 0 < N) (hρ : 0 ≤ ρ) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1/2)
    (hα : α ≤ ξ) (hε : ε ≤ ξ)
    (hL : L ≤ (1+ε) * ρ * N)
    (hW : (1-α) * M / R - N^α ≤ W)
    (hR : 0 < R) (hM : (1-ξ) * (N * R) * ρ ≤ (1+ξ) * M)
    (hsmall : N^α ≤ ξ * ρ * N) :
    L - W ≤ 5 * ξ * ρ * N := by
  have h1 : (1-2*ξ) * ρ * N * R ≤ M := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1+ξ)
    apply le_trans _ hM
    nlinarith only [show 0 ≤ ξ^2 * ρ * N * R by positivity]
  have h2 : (1-3*ξ) * ρ * N ≤ (1-α) * M / R := by
    rw [le_div_iff₀ hR]
    apply le_trans _ (mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1-α))
    have hh : (1-3*ξ) ≤ (1-α) * (1-2*ξ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hα) (show 0 ≤ 1-2*ξ by linarith)]
    convert mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ ρ*N*R) using 1 <;> ring
  linarith [mul_le_mul_of_nonneg_right hε (by positivity : 0 ≤ ρ*N)]


/-- Deterministic application of Theorem 9.1, simultaneously controlling all codegrees. -/
theorem pack_of_typical (hEJ : EhardJoos_Theorem) (hk : 3 ≤ k) {ξ : ℝ} (hξ : 0 < ξ)
    (hξ' : ξ ≤ 1/2) :
    ∃ (N₀ t : ℕ) (ε : ℝ), 0 < t ∧ 0 < ε ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      (k : ℝ) ≤ Real.log (Fintype.card V) →
      (k : ℝ)^2 ≤ ξ * Fintype.card V →
    ∀ (I : Type) [Fintype I] (F : I → TightCycleFactor k V) (ρ : ℝ),
      ρ = (1+ξ) * Fintype.card I * wN k (Fintype.card V) →
      (Fintype.card V : ℝ)^(-ε) ≤ ρ → ρ ≤ 1 →
      (Fintype.card V : ℝ)^(7/8:ℝ) ≤ ξ * ρ * Fintype.card V →
    ∀ G : Finset (Finset V), IsKGraph k G → EJ.IsTypical k ε t ρ G →
      ∃ P : I → Finset (Finset V), IsPacking G (fun i => (F i).edges) P ∧
        (maxCodegree k (G \ univ.biUnion P) : ℝ) ≤ 5 * ξ * ρ * Fintype.card V := by
  classical
  have hk0 : 0 < k := by omega
  let α : ℝ := min (ξ/8) (1/k)
  have hα : 0 < α := by unfold α; positivity
  have hαk : α ≤ 1/k := min_le_right _ _
  have hαξ : α ≤ ξ/8 := min_le_left _ _
  have hkα : (k:ℝ) ≤ 1/α := by
    rwa [le_div_iff₀ hα, mul_comm, ← le_div_iff₀ (by positivity : (0:ℝ) < k)]
  obtain ⟨N₀, t, δ, ht, hδ, hE⟩ := hEJ k hk α hα hαk
  let ε := min α δ
  have hε : 0 < ε := lt_min hα hδ
  have hεα : ε ≤ α := min_le_left _ _
  have hεδ : ε ≤ δ := min_le_right _ _
  refine ⟨max k N₀, t, ε, ht, hε, ?_⟩
  intro V _ _ hN hlog hs I _ F ρ hr hρlo hρhi hsmall G hG hT
  let N := Fintype.card V
  have hkN : k ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNp : (0:ℝ) < N := by linarith
  have hρ : 0 ≤ ρ := le_trans (by positivity) hρlo
  have hρ' : (N : ℝ)^(-δ) ≤ ρ :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg hεδ)).trans hρlo
  have hT' : EJ.IsTypical k δ t ρ G := by
    intro A hA hA1 hAt
    obtain ⟨h1, h2⟩ := hT A hA hA1 hAt
    constructor
    · exact le_trans (by gcongr) h1
    · exact le_trans h2 (by gcongr)
  have hch : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hkN
  have heq : ρ * (N.choose k : ℝ) = (1+ξ) * (Fintype.card I * (N : ℝ)) := by
    change ρ = (1+ξ) * Fintype.card I * ((N:ℝ) / (N.choose k : ℝ)) at hr
    rw [hr, mul_assoc, div_mul_cancel₀ _ hch.ne', mul_assoc]
  have hm : (Fintype.card I : ℝ) ≤ (N:ℝ)^k := by
    calc
      _ ≤ (1+ξ) * (Fintype.card I * (N : ℝ)) := by
          nth_rw 1 [← one_mul (Fintype.card I : ℝ)]
          apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
          exact le_mul_of_one_le_right (by positivity) hN1
      _ ≤ (N.choose k : ℝ) := by rw [← heq]; exact mul_le_of_le_one_left hch.le hρhi
      _ ≤ _ := by exact_mod_cast Nat.choose_le_pow N k
  have hsize : ∑ i, ((F i).edges.card : ℝ) ≤ (1-α) * G.card := by
    simp_rw [fun i => (F i).card_edges hk0, sum_const, card_univ, nsmul_eq_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (typical_size hk0 hG ht hρ (by linarith : ε ≤ 1) hT) (by linarith : 0 ≤ 1-α))
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1+ξ)
    rw [← heq]
    have h1 : 1 ≤ (1+ξ) * (1-α) * (1-ε) := by
      have h2 : 1-ξ/4 ≤ (1-α) * (1-ε) := by nlinarith [mul_pos hα hε]
      nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1+ξ)]
    convert le_mul_of_one_le_left (by positivity : 0 ≤ ρ * (N.choose k : ℝ)) h1 using 1
    ring
  have hidx : (Fintype.card (Idx k V) : ℝ) ≤ (N:ℝ)^Real.log (N:ℝ) := by
    unfold Idx
    rw [Fintype.card_coe, card_powersetCard, card_univ]
    calc
      _ ≤ (N:ℝ)^(k-1) := by exact_mod_cast Nat.choose_le_pow N (k-1)
      _ ≤ _ := by
          rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_le hN1
          exact le_trans (by exact_mod_cast Nat.sub_le k 1) hlog
  obtain ⟨φ, hsub, hdis, htest⟩ := hE V ((le_max_right _ _).trans hN) ρ hρ' hρhi
    G hG hT' I (fun i => (F i).edges) hm (fun i => (F i).isKGraph_edges)
    (fun i v => by rw [(F i).degree_edges_singleton hk0]; exact hkα) hsize
    (Idx k V) (tester hk F) hidx (tester_isFor hk F)
    (fun S i x => (tester_weight_le hk F S i x).trans hkα)
  refine ⟨mapped F φ, ⟨hsub, fun i => ⟨φ i, rfl⟩, hdis⟩, ?_⟩
  have hsub' : univ.biUnion (mapped F φ) ⊆ G :=
    biUnion_subset.mpr fun i _ => hsub i
  apply le_trans (Nat.cast_le.mpr (maxCodegree_le (x := ⌊5 * ξ * ρ * (N:ℝ)⌋₊) ?_))
    (Nat.floor_le (by positivity))
  intro S hS
  apply Nat.le_floor
  rw [degree_sdiff hsub', Nat.cast_sub (degree_mono hsub' S)]
  let s : Idx k V := ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS⟩⟩
  have hw := (htest s).1
  rw [tester_value hk F s φ hdis, tester_total] at hw
  refine residual_bound hNp hρ hξ hξ' (by linarith : α ≤ ξ) (by linarith : ε ≤ ξ)
    (typical_degree hk0 hG ht hT hS).2 hw (by positivity) ?_ ?_
  · change (1-ξ) * ((N:ℝ) * (N:ℝ)^(k-1)) * ρ ≤ _
    rw [← pow_succ', show k-1+1 = k by omega]
    apply le_trans (mul_le_mul_of_nonneg_right (desc_lower hk0 hkN hs) hρ)
    linear_combination (k.factorial : ℝ) * heq
  · exact le_trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) hsmall

end TCF.Packing
