/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section7b.lean`: Section 7 of the paper, second half:
"Proof of Corollary 1.3" (deduction of the wreath corollary from Theorem 1.2 with `β = 1`
and the theorem of Rödl, Ruciński and Szemerédi).
-/
module

public import TightCycleFactors.Statements
public import TightCycleFactors.Wreath
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF

/-- Corollary 1.3 (i), for one value of `k`, given the constants `ε, n₁` of Theorem 1.2
(with `β = 1`) and the constant `n₂` of the theorem of Rödl, Ruciński and Szemerédi
(with `γ = 1/4`).

As in the paper: write `r = k M + b · k/g` with `0 ≤ b < g`; choose a tight Hamilton cycle in
`H` and delete from `H` the edges of `b` of its `g` wreaths; the remaining `k`-graph `H'` is
`kM`-regular with `δ_{k-1}(H') ≥ (1-η) n - k ≥ (1-ε) n`, so by Theorem 1.2 (applied with `M`
tight Hamilton cycles as the factors) it has a tight Hamilton decomposition; the edges of each
of its cycles are distributed among `g` wreaths.

(The paper chooses the Hamilton cycle only if `b > 0`; if `b = 0` no wreath is deleted and
`H' = H`, exactly as below.) -/
theorem corollary_1_3_i_aux {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} {η : ℝ}
    (hη1 : η ≤ 1 / 4) (hη2 : η ≤ ε / 2) {n₁ n₂ : ℕ}
    (H12 : ∀ (V : Type) [Fintype V] [DecidableEq V], n₁ ≤ Fintype.card V →
      ∀ (ι : Type) [Fintype ι], 0 < Fintype.card ι →
      ∀ H : Finset (Finset V), IsKGraph k H → IsRegular H (k * Fintype.card ι) →
        (1 - ε) * (Fintype.card V : ℝ) ≤ (minCodegree k H : ℝ) →
      ∀ F : ι → TightCycleFactor k V,
        1 * (Fintype.card V : ℝ) * (Fintype.card ι : ℝ) ≤ ∑ i, ((F i).h : ℝ) →
        HasFactorDecomposition H F)
    (HRRS : ∀ (V : Type) [Fintype V] [DecidableEq V], n₂ ≤ Fintype.card V →
      ∀ H : Finset (Finset V), IsKGraph k H →
        (1 / 2 + 1 / 4) * (Fintype.card V : ℝ) ≤ (minCodegree k H : ℝ) →
        ∃ C : Finset (Finset V), C ⊆ H ∧ IsTightHamiltonCycle k C)
    (V : Type) [Fintype V] [DecidableEq V]
    (hn1 : n₁ ≤ Fintype.card V) (hn2 : n₂ ≤ Fintype.card V)
    (hn3 : 3 * k + 2 ≤ Fintype.card V) (hnε : 2 * (k : ℝ) ≤ ε * (Fintype.card V : ℝ))
    (H : Finset (Finset V)) (hH : IsKGraph k H) (hreg : ∃ r, IsRegular H r)
    (hcod : (1 - η) * (Fintype.card V : ℝ) ≤ (minCodegree k H : ℝ)) :
    HasWreathDecomposition k H := by
  classical
  obtain ⟨r, hr⟩ := hreg
  have hk0 : 0 < k := by omega
  have hnpos : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (by omega : 0 < Fintype.card V)
  have hgpos : 0 < Nat.gcd (Fintype.card V) k := Nat.gcd_pos_of_pos_right _ hk0
  obtain ⟨k', hk'⟩ := Nat.gcd_dvd_right (Fintype.card V) k
  obtain ⟨n', hn'⟩ := Nat.gcd_dvd_left (Fintype.card V) k
  have hk'pos : 0 < k' := by
    rcases Nat.eq_zero_or_pos k' with h0 | h0
    · rw [h0, mul_zero] at hk'
      omega
    · exact h0
  have hkdiv : k / Nat.gcd (Fintype.card V) k = k' := Nat.div_eq_of_eq_mul_right hgpos hk'
  have hndiv : Fintype.card V / Nat.gcd (Fintype.card V) k = n' :=
    Nat.div_eq_of_eq_mul_right hgpos hn'
  -- counting pairs (edge, vertex): `n r = k e(H)`, so `k/g` divides `r`
  have hcount := hr.card_mul_eq hH
  have hcop : Nat.Coprime k' n' := by
    have h := Nat.coprime_div_gcd_div_gcd (m := Fintype.card V) (n := k) hgpos
    rw [hkdiv, hndiv] at h
    exact h.symm
  have hk'r : k' ∣ r := by
    have h1 : n' * r = k' * H.card := by
      have h2 : Nat.gcd (Fintype.card V) k * (n' * r) =
          Nat.gcd (Fintype.card V) k * (k' * H.card) := by
        rw [← mul_assoc, ← mul_assoc, ← hn', ← hk']
        exact hcount
      exact Nat.eq_of_mul_eq_mul_left hgpos h2
    exact hcop.dvd_of_dvd_mul_left (Dvd.intro _ h1.symm)
  obtain ⟨q, hq⟩ := hk'r
  -- equation (7.1): `r = k M + b · k/g` with `0 ≤ b < g`
  have hb : q % Nat.gcd (Fintype.card V) k < Nat.gcd (Fintype.card V) k := Nat.mod_lt _ hgpos
  have hrM : r = k * (q / Nat.gcd (Fintype.card V) k) +
      q % Nat.gcd (Fintype.card V) k * k' := by
    have hqd := Nat.div_add_mod q (Nat.gcd (Fintype.card V) k)
    calc r = k' * q := hq
      _ = k' * (Nat.gcd (Fintype.card V) k * (q / Nat.gcd (Fintype.card V) k) +
            q % Nat.gcd (Fintype.card V) k) := by rw [hqd]
      _ = Nat.gcd (Fintype.card V) k * k' * (q / Nat.gcd (Fintype.card V) k) +
            q % Nat.gcd (Fintype.card V) k * k' := by ring
      _ = k * (q / Nat.gcd (Fintype.card V) k) + q % Nat.gcd (Fintype.card V) k * k' := by
            rw [← hk']
  -- `δ_{k-1}(H) ≥ 3n/4`
  have hδ : (3 / 4 : ℝ) * (Fintype.card V : ℝ) ≤ (minCodegree k H : ℝ) := by
    nlinarith
  -- "`M ≥ 1`, since `r ≥ 2k` when `n` is large, as the degree of a vertex is at least the
  -- degree of a `(k-1)`-set which contains it"
  have hr2k : 2 * k ≤ r := by
    obtain ⟨S, hS, hSeq⟩ :=
      exists_minCodegree_eq (k := k) (by omega : k - 1 ≤ Fintype.card V) H
    have hSne : S.Nonempty := card_pos.1 (by omega)
    obtain ⟨v, hv⟩ := hSne
    have h1 : degree H S ≤ r := by
      rw [← hr v]
      exact degree_anti H (singleton_subset_iff.2 hv)
    have h2 : (minCodegree k H : ℝ) ≤ r := by
      rw [← hSeq]
      exact_mod_cast h1
    have h3 : ((3 * k + 2 : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast hn3
    push_cast at h3
    have h4 : (2 * k : ℝ) ≤ r := by linarith
    exact_mod_cast h4
  have hM : 0 < q / Nat.gcd (Fintype.card V) k := by
    by_contra h0
    have hM0 : q / Nat.gcd (Fintype.card V) k = 0 := Nat.eq_zero_of_not_pos h0
    have hlt : r < k := by
      rw [hrM, hM0, mul_zero, zero_add]
      calc q % Nat.gcd (Fintype.card V) k * k' < Nat.gcd (Fintype.card V) k * k' :=
            Nat.mul_lt_mul_of_pos_right hb hk'pos
        _ = k := hk'.symm
    omega
  -- a tight Hamilton cycle in `H`, by the theorem of Rödl, Ruciński and Szemerédi
  obtain ⟨C, hCH, hC⟩ := HRRS V hn2 H hH (by linarith)
  obtain ⟨hkn, c, hc, rfl⟩ := hC.exists_bijective
  have hkn' : k < Fintype.card V := hkn
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  -- delete the edges of `b` of its `g` wreaths
  have hfam_del := isWreathFamily_shiftOrder hk0 hkn' hc hb.le
  have hUdel_sub : ((range (q % Nat.gcd (Fintype.card V) k)).biUnion fun ρ : ℕ =>
      wreathEdges k (shiftOrder c (ρ : ZMod (Fintype.card V)))) ⊆ cycEdges k c := by
    rw [← biUnion_wreathEdges_shiftOrder (k := k) c]
    exact biUnion_subset_biUnion_of_subset_left _ (range_subset_range.2 hb.le)
  set Udel := (range (q % Nat.gcd (Fintype.card V) k)).biUnion fun ρ : ℕ =>
    wreathEdges k (shiftOrder c (ρ : ZMod (Fintype.card V))) with hUdel
  have hUdelH : Udel ⊆ H := hUdel_sub.trans hCH
  have hH'k : IsKGraph k (H \ Udel) := hH.mono sdiff_subset
  -- "a wreath is `(k/g)`-regular, so `H'` is `kM`-regular by (7.1)"
  have hdeg_del : ∀ v : V, degree Udel {v} = q % Nat.gcd (Fintype.card V) k * k' := by
    intro v
    rw [hUdel, degree_biUnion _ _ (fun ρ hρ ρ' hρ' hne => disjoint_wreathEdges_shiftOrder hk0
      hkn' hc.1 ((mem_range.1 hρ).trans_le hb.le) ((mem_range.1 hρ').trans_le hb.le) hne)]
    rw [sum_congr rfl (fun ρ _ => IsWreath.degree_singleton hk0
      ⟨hkn'.le, _, shiftOrder_bijective hc _, rfl⟩ v), sum_const, card_range, smul_eq_mul,
      hkdiv]
  have hreg' : IsRegular (H \ Udel) (k * Fintype.card (Fin (q / Nat.gcd (Fintype.card V) k))) := by
    intro v
    rw [degree_sdiff hUdelH, hr v, hdeg_del v, Fintype.card_fin]
    omega
  -- "a set of `k-1` vertices lies in at most `k` edges of a tight Hamilton cycle, so
  -- `δ_{k-1}(H') ≥ (1-η) n - k ≥ (1-ε) n`"
  have hcod' : (1 - ε) * (Fintype.card V : ℝ) ≤ (minCodegree k (H \ Udel) : ℝ) := by
    obtain ⟨S, hS, hSeq⟩ :=
      exists_minCodegree_eq (k := k) (by omega : k - 1 ≤ Fintype.card V) (H \ Udel)
    rw [← hSeq]
    have hSne : S.Nonempty := card_pos.1 (by omega)
    have h1 : degree (H \ Udel) S = degree H S - degree Udel S := degree_sdiff hUdelH S
    have h2 : degree Udel S ≤ k := by
      refine (degree_mono hUdel_sub S).trans ?_
      rw [← hamFactor_edges hkn c hc]
      exact (hamFactor hkn c hc).degree_edges_le hk0 hSne
    have h3 : (minCodegree k H : ℝ) ≤ degree H S := by exact_mod_cast minCodegree_le H hS
    have h4 : degree H S ≤ degree (H \ Udel) S + k := by omega
    have h5 : (degree H S : ℝ) ≤ degree (H \ Udel) S + k := by exact_mod_cast h4
    nlinarith
  -- Theorem 1.2, applied with `M` tight Hamilton cycles as the factors
  have hsum : (1 : ℝ) * (Fintype.card V : ℝ) *
      (Fintype.card (Fin (q / Nat.gcd (Fintype.card V) k)) : ℝ) ≤
      ∑ _i : Fin (q / Nat.gcd (Fintype.card V) k), ((hamFactor hkn c hc).h : ℝ) := by
    rw [(hamFactor hkn c hc).h_eq_card (fun _ => by change k + 2 ≤ Fintype.card V; omega),
      sum_const, card_univ, nsmul_eq_mul]
    linarith
  obtain ⟨P, ⟨hsubP, hcopyP, hdisjP⟩, hcoverP⟩ :=
    H12 V hn1 (Fin (q / Nat.gcd (Fintype.card V) k)) (by rw [Fintype.card_fin]; exact hM)
      (H \ Udel) hH'k hreg' hcod' (fun _ => hamFactor hkn c hc) hsum
  -- "the edges of each of its cycles are distributed among `g` wreaths"
  have hPfam : ∀ i : Fin (q / Nat.gcd (Fintype.card V) k),
      ∃ 𝒲 : Finset (Finset (Finset V)), IsWreathFamily k 𝒲 (P i) := by
    intro i
    obtain ⟨c', hc', hPc'⟩ := (hcopyP i).exists_cycEdges_of_hamFactor hkn c hc
    rw [hPc']
    exact isWreathFamily_cycEdges hk0 hkn' hc'
  choose 𝒲P h𝒲P using hPfam
  have hfamH' : IsWreathFamily k (univ.biUnion 𝒲P) (univ.biUnion P) :=
    isWreathFamily_biUnion univ 𝒲P P (fun i _ => h𝒲P i) (fun i _ j _ hij => hdisjP i j hij)
  have hunion : univ.biUnion P = H \ Udel := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hsubP i hi, fun he => hcoverP e he⟩
  rw [hunion] at hfamH'
  -- "together with the `b` wreaths deleted before, we obtain a decomposition of `H` into
  -- wreaths"
  have hfinal := hfam_del.union hfamH' disjoint_sdiff
  rw [union_sdiff_of_subset hUdelH] at hfinal
  exact ⟨_, hfinal⟩

/-- **Section 7: Corollary 1.3 follows from Theorem 1.2** (and the theorem of Rödl, Ruciński
and Szemerédi quoted in the paper). -/
theorem corollary_1_3_of_theorem_1_2 (h12 : Theorem_1_2) (hRRS : RRS_Theorem) :
    Corollary_1_3 := by
  intro k hk
  obtain ⟨ε, hε, n₁, H12⟩ := h12 k hk 1 one_pos le_rfl
  obtain ⟨n₂, HRRS⟩ := hRRS k hk (1 / 4) (by norm_num)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hηpos : (0 : ℝ) < min (1 / 4) (ε / 2) := lt_min (by norm_num) (by positivity)
  have hη1 : min (1 / 4) (ε / 2) ≤ 1 / 4 := min_le_left _ _
  have hη2 : min (1 / 4) (ε / 2) ≤ ε / 2 := min_le_right _ _
  refine ⟨min (1 / 4) (ε / 2), hηpos,
    max (max n₁ n₂) (max (3 * k + 2)
      (max ⌈2 * k / ε⌉₊ ⌈2 * k / min (1 / 4) (ε / 2)⌉₊)), ?_⟩
  intro V _ _ hn
  classical
  have hn1 : n₁ ≤ Fintype.card V :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ Fintype.card V :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 3 * k + 2 ≤ Fintype.card V :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnε : 2 * (k : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
    have h1 : ⌈2 * (k : ℝ) / ε⌉₊ ≤ Fintype.card V :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hn
    have h2 : 2 * (k : ℝ) / ε ≤ (Fintype.card V : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hε] at h2
    linarith
  have hnη : 2 * (k : ℝ) ≤ min (1 / 4) (ε / 2) * (Fintype.card V : ℝ) := by
    have h1 : ⌈2 * (k : ℝ) / min (1 / 4) (ε / 2)⌉₊ ≤ Fintype.card V :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hn
    have h2 : 2 * (k : ℝ) / min (1 / 4) (ε / 2) ≤ (Fintype.card V : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hηpos] at h2
    linarith
  have hI : ∀ H : Finset (Finset V), IsKGraph k H → (∃ r, IsRegular H r) →
      (1 - min (1 / 4) (ε / 2)) * (Fintype.card V : ℝ) ≤ (minCodegree k H : ℝ) →
      HasWreathDecomposition k H :=
    fun H hH hreg hcod =>
      corollary_1_3_i_aux hk hη1 hη2 H12 HRRS V hn1 hn2 hn3 hnε H hH hreg hcod
  refine ⟨hI, ?_⟩
  -- (ii): delete from `K_n^{(k)}` the edges of the given wreaths and apply (i)
  intro 𝒲₀ hW₀ hdisj₀ hcard₀
  have hfam₀ : IsWreathFamily k 𝒲₀ (𝒲₀.biUnion id) := ⟨hW₀, hdisj₀, rfl⟩
  have hU₀sub : 𝒲₀.biUnion id ⊆ completeKGraph k V :=
    (isKGraph_biUnion 𝒲₀ id (fun W hW => (hW₀ W hW).isKGraph)).subset_complete
  have hHk : IsKGraph k (completeKGraph k V \ 𝒲₀.biUnion id) :=
    (isKGraph_completeKGraph k).mono sdiff_subset
  have hdegU : ∀ S : Finset V, degree (𝒲₀.biUnion id) S = ∑ W ∈ 𝒲₀, degree W S := fun S =>
    degree_biUnion 𝒲₀ id (fun W hW W' hW' hne => hdisj₀ (mem_coe.2 hW) (mem_coe.2 hW') hne) S
  -- "the remaining `k`-graph is regular"
  have hreg : ∃ r, IsRegular (completeKGraph k V \ 𝒲₀.biUnion id) r := by
    refine ⟨(Fintype.card V - 1).choose (k - 1) -
      𝒲₀.card * (k / Nat.gcd (Fintype.card V) k), fun v => ?_⟩
    rw [degree_sdiff hU₀sub, degree_completeKGraph_singleton (by omega), hdegU,
      sum_congr rfl (fun W hW => (hW₀ W hW).degree_singleton (by omega) v), sum_const,
      smul_eq_mul]
  -- "a set of `k-1` vertices lies in at most `k` edges of a wreath, so the minimum codegree
  -- of the remaining `k`-graph is at least `n - k + 1 - η n / 2 ≥ (1 - η) n`"
  have hcod : (1 - min (1 / 4) (ε / 2)) * (Fintype.card V : ℝ) ≤
      (minCodegree k (completeKGraph k V \ 𝒲₀.biUnion id) : ℝ) := by
    obtain ⟨S, hS, hSeq⟩ := exists_minCodegree_eq (k := k)
      (by omega : k - 1 ≤ Fintype.card V) (completeKGraph k V \ 𝒲₀.biUnion id)
    rw [← hSeq]
    have hSne : S.Nonempty := card_pos.1 (by omega)
    have h1 : degree (completeKGraph k V \ 𝒲₀.biUnion id) S =
        degree (completeKGraph k V) S - degree (𝒲₀.biUnion id) S := degree_sdiff hU₀sub S
    have h2 := degree_completeKGraph_of_card (V := V) (by omega : 1 ≤ k) hS
    have h3 : degree (𝒲₀.biUnion id) S ≤ 𝒲₀.card * k := by
      rw [hdegU]
      have h := sum_le_card_nsmul 𝒲₀ (fun W => degree W S) k
        (fun W hW => (hW₀ W hW).degree_le (by omega) hSne)
      rwa [smul_eq_mul] at h
    have h4 := degree_mono hU₀sub S
    have h5 : Fintype.card V + 1 ≤
        degree (completeKGraph k V \ 𝒲₀.biUnion id) S + 𝒲₀.card * k + k := by omega
    have h6 : (Fintype.card V : ℝ) + 1 ≤
        degree (completeKGraph k V \ 𝒲₀.biUnion id) S + 𝒲₀.card * k + k := by
      exact_mod_cast h5
    have h7 : (𝒲₀.card : ℝ) * k ≤ min (1 / 4) (ε / 2) * (Fintype.card V : ℝ) / 2 := by
      calc (𝒲₀.card : ℝ) * k
          ≤ min (1 / 4) (ε / 2) * (Fintype.card V : ℝ) / (2 * k) * k :=
            mul_le_mul_of_nonneg_right hcard₀ hkpos.le
        _ = min (1 / 4) (ε / 2) * (Fintype.card V : ℝ) / 2 := by
            field_simp
    nlinarith
  obtain ⟨𝒲₁, h𝒲₁⟩ := hI _ hHk hreg hcod
  have hfinal := hfam₀.union h𝒲₁ disjoint_sdiff
  rw [union_sdiff_of_subset hU₀sub] at hfinal
  exact ⟨𝒲₀ ∪ 𝒲₁, subset_union_left, hfinal.1, hfinal.2.1, hfinal.2.2⟩

end TCF
