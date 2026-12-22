/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Consequences.lean`: the remarks of Section 1 that accompany the definitions and the main
theorems.

* "`C^{(k)}_{k+1}` is the complete `k`-graph on `k+1` vertices."
* "A wreath is a perfect matching when `k` divides `n`, and a tight Hamilton cycle when `g = 1`
  and `n ≥ k+1`."
* "In Theorem 1.1(i), taking every `F_i` to be a tight Hamilton cycle gives the conjecture of
  Bailey and Stevens for all sufficiently large `n`, and taking all `F_i` to be copies of one
  factor gives the conjecture of Ehard and Joos."
* "For every fixed `β > 0` and all sufficiently large admissible `n`, such a decomposition
  [of `K_n^{(k)}` into copies of `F`] exists whenever `h(F) ≥ β n`."
-/
module

public import TightCycleFactors.Statements
public import TightCycleFactors.Wreath
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF

variable {V : Type*} [DecidableEq V]

/-! ## Remarks on tight cycles and factors -/

/-- Every cycle of a factor is a tight cycle (so a factor is indeed a union of vertex-disjoint
tight cycles covering all vertices). -/
lemma TightCycleFactor.isTightCycleOfLength_cyc {k : ℕ} (F : TightCycleFactor k V)
    (j : Fin F.numCycles) : IsTightCycleOfLength k (F.len j) (cycEdges k (F.cyc j)) :=
  ⟨F.le_len j, F.cyc j, F.cyc_injective j, rfl⟩

/-- "`C^{(k)}_{k+1}` is the complete `k`-graph on `k+1` vertices": the edges of a tight cycle
of length `k+1` are all the `k`-subsets of its vertex set. -/
theorem cycEdges_succ_eq_powersetCard {k : ℕ} (hk : 0 < k) {c : ZMod (k + 1) → V}
    (hc : Function.Injective c) :
    cycEdges k c = powersetCard k (univ.image c) := by
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨x, rfl⟩ := mem_cycEdges.1 he
    rw [mem_powersetCard]
    refine ⟨?_, card_cycWindow hc (by omega) x⟩
    intro v hv
    obtain ⟨j, -, rfl⟩ := mem_cycWindow.1 hv
    exact mem_image_of_mem c (mem_univ _)
  · rw [card_cycEdges hc hk (by omega), card_powersetCard, card_image_of_injective _ hc,
      card_univ, ZMod.card, Nat.choose_succ_self_right]

/-- A wreath on `n` vertices with `gcd(n, k) = 1` is a tight Hamilton cycle: "a wreath is … a
tight Hamilton cycle when `g = 1` and `n ≥ k+1`". -/
theorem wreathEdges_eq_cycEdges_of_coprime {n k : ℕ} [NeZero n] (hg : Nat.gcd n k = 1)
    (c : ZMod n → V) : wreathEdges k c = cycEdges k c := by
  have h := biUnion_wreathEdges_shiftOrder (k := k) c
  rw [hg] at h
  have h0 : shiftOrder c ((0 : ℕ) : ZMod n) = c := by
    funext x
    simp [shiftOrder]
  rw [show range 1 = {0} from rfl, singleton_biUnion, h0] at h
  exact h

/-- "A wreath is a perfect matching when `k` divides `n`": every vertex lies in exactly one
edge. -/
theorem IsWreath.isRegular_one_of_dvd [Fintype V] {k : ℕ} (hk : 0 < k)
    (hdvd : k ∣ Fintype.card V) {W : Finset (Finset V)} (hW : IsWreath k W) :
    IsRegular W 1 := by
  intro v
  rw [hW.degree_singleton hk v, Nat.gcd_eq_right hdvd, Nat.div_self hk]

/-! ## Consequences of Theorem 1.1 and Theorem 1.2 -/

/-- There is a cyclic order of all vertices. -/
lemma exists_bijective_cyclic_order (V : Type*) [Fintype V] (hV : 0 < Fintype.card V) :
    ∃ c : ZMod (Fintype.card V) → V, Function.Bijective c := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  have h : Fintype.card (ZMod (Fintype.card V)) = Fintype.card V := ZMod.card _
  exact ⟨Fintype.equivOfCardEq h, (Fintype.equivOfCardEq h).bijective⟩

/-- A decomposition into copies of a tight Hamilton cycle is a tight Hamilton
decomposition. -/
lemma hasTightHamiltonDecomposition_of_hamFactor {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hn : k + 1 ≤ Fintype.card V) (c : ZMod (Fintype.card V) → V)
    (hc : Function.Bijective c) {ι : Type*} [Fintype ι] {H : Finset (Finset V)}
    (h : HasFactorDecomposition H (fun _ : ι => hamFactor hn c hc)) :
    HasTightHamiltonDecomposition k H := by
  classical
  obtain ⟨P, ⟨hsub, hcopy, hdisj⟩, hcover⟩ := h
  refine ⟨univ.image P, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨i, -, rfl⟩ := mem_image.1 hC
    obtain ⟨c', hc', hPc'⟩ := (hcopy i).exists_cycEdges_of_hamFactor hn c hc
    exact ⟨hn, c', hc'.1, hPc'⟩
  · intro C hC C' hC' hne
    rw [mem_coe] at hC hC'
    obtain ⟨i, -, rfl⟩ := mem_image.1 hC
    obtain ⟨j, -, rfl⟩ := mem_image.1 hC'
    exact hdisj i j (fun hij => hne (by rw [hij]))
  · ext e
    simp only [mem_biUnion, mem_image, mem_univ, true_and, id]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, he⟩
      exact hsub i he
    · intro he
      obtain ⟨i, hi⟩ := hcover e he
      exact ⟨P i, ⟨i, rfl⟩, hi⟩

/-- **The conjecture of Bailey and Stevens for all sufficiently large `n`**, as a consequence
of Theorem 1.1(i): for every `k ≥ 3` and every sufficiently large admissible `n`, the complete
`k`-graph `K_n^{(k)}` has a tight Hamilton decomposition. -/
theorem bailey_stevens_of_theorem_1_1 (h11 : Theorem_1_1) :
    ∀ k : ℕ, 3 ≤ k → ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V → Admissible k (Fintype.card V) →
      HasTightHamiltonDecomposition k (completeKGraph k V) := by
  intro k hk
  obtain ⟨c, -, n₀, H11⟩ := h11 k hk
  refine ⟨max n₀ (k + 2), ?_⟩
  intro V _ _ hn hadm
  have hn1 : n₀ ≤ Fintype.card V := le_trans (le_max_left _ _) hn
  have hn2 : k + 2 ≤ Fintype.card V := le_trans (le_max_right _ _) hn
  obtain ⟨c₀, hc₀⟩ := exists_bijective_cyclic_order V (by omega)
  have h := (H11 V hn1 hadm (Fin (M₀ k (Fintype.card V))) (Fintype.card_fin _)
    (fun _ => hamFactor (by omega : k + 1 ≤ Fintype.card V) c₀ hc₀)
    (fun _ _ => hn2)).1
  exact hasTightHamiltonDecomposition_of_hamFactor (by omega) c₀ hc₀ h

/-- **The conjecture of Ehard and Joos for all sufficiently large `n`**, as a consequence of
Theorem 1.1(i): for every `k ≥ 3` and every sufficiently large admissible `n`, the complete
`k`-graph `K_n^{(k)}` can be decomposed into copies of any factor whose cycles all have length
at least `k+2`. -/
theorem ehard_joos_of_theorem_1_1 (h11 : Theorem_1_1) :
    ∀ k : ℕ, 3 ≤ k → ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V → Admissible k (Fintype.card V) →
      ∀ F : TightCycleFactor k V, F.AllCyclesGE (k + 2) →
        HasFactorDecomposition (completeKGraph k V)
          (fun _ : Fin (M₀ k (Fintype.card V)) => F) := by
  intro k hk
  obtain ⟨c, -, n₀, H11⟩ := h11 k hk
  refine ⟨n₀, ?_⟩
  intro V _ _ hn hadm F hF
  exact (H11 V hn hadm (Fin (M₀ k (Fintype.card V))) (Fintype.card_fin _) (fun _ => F)
    (fun _ => hF)).1

/-- The remark after Theorem 1.2: "for every fixed `β > 0` and all sufficiently large
admissible `n`, such a decomposition [of `K_n^{(k)}` into copies of `F`] exists whenever
`h(F) ≥ β n`." -/
theorem decomposition_into_copies_of_theorem_1_2 (h12 : Theorem_1_2) :
    ∀ k : ℕ, 3 ≤ k → ∀ β : ℝ, 0 < β → ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V → Admissible k (Fintype.card V) →
      ∀ F : TightCycleFactor k V, β * (Fintype.card V : ℝ) ≤ (F.h : ℝ) →
        HasFactorDecomposition (completeKGraph k V)
          (fun _ : Fin (M₀ k (Fintype.card V)) => F) := by
  intro k hk β hβ
  obtain ⟨ε, hε, n₁, H12⟩ := h12 k hk (min β 1) (lt_min hβ one_pos) (min_le_right _ _)
  refine ⟨max n₁ (max (k + 1) ⌈(k : ℝ) / ε⌉₊), ?_⟩
  intro V _ _ hn hadm F hF
  have hn1 : n₁ ≤ Fintype.card V := le_trans (le_max_left _ _) hn
  have hnk : k + 1 ≤ Fintype.card V :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnε : (k : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
    have h1 : ⌈(k : ℝ) / ε⌉₊ ≤ Fintype.card V :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have h2 : (k : ℝ) / ε ≤ (Fintype.card V : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hε] at h2
    linarith
  have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  -- `K_n^{(k)}` is `k M₀`-regular by (1.1)
  have hkM : k * M₀ k (Fintype.card V) = (Fintype.card V - 1).choose (k - 1) :=
    hadm.k_mul_M₀ (by omega) (by omega)
  have hreg : IsRegular (completeKGraph k V) (k * Fintype.card (Fin (M₀ k (Fintype.card V)))) := by
    intro v
    rw [degree_completeKGraph_singleton (by omega), Fintype.card_fin, hkM]
  have hMpos : 0 < Fintype.card (Fin (M₀ k (Fintype.card V))) := by
    rw [Fintype.card_fin]
    rcases Nat.eq_zero_or_pos (M₀ k (Fintype.card V)) with h0 | h0
    · rw [h0, mul_zero] at hkM
      have := Nat.choose_pos (by omega : k - 1 ≤ Fintype.card V - 1)
      omega
    · exact h0
  -- `δ_{k-1}(K_n^{(k)}) = n - k + 1 ≥ (1 - ε) n`
  have hcod : (1 - ε) * (Fintype.card V : ℝ) ≤ (minCodegree k (completeKGraph k V) : ℝ) := by
    obtain ⟨S, hS, hSeq⟩ :=
      exists_minCodegree_eq (k := k) (by omega : k - 1 ≤ Fintype.card V) (completeKGraph k V)
    rw [← hSeq, degree_completeKGraph_of_card (by omega) hS]
    have h1 : Fintype.card V + 1 - k + k = Fintype.card V + 1 := by omega
    have h2 : ((Fintype.card V + 1 - k : ℕ) : ℝ) + k = (Fintype.card V : ℝ) + 1 := by
      exact_mod_cast h1
    nlinarith
  have hsum : min β 1 * (Fintype.card V : ℝ) *
      (Fintype.card (Fin (M₀ k (Fintype.card V))) : ℝ) ≤
      ∑ _i : Fin (M₀ k (Fintype.card V)), (F.h : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have h1 : min β 1 * (Fintype.card V : ℝ) ≤ (F.h : ℝ) :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hnpos.le).trans hF
    have h2 : (0 : ℝ) ≤ (Fintype.card (Fin (M₀ k (Fintype.card V))) : ℝ) := by positivity
    nlinarith
  exact H12 V hn1 (Fin (M₀ k (Fintype.card V))) hMpos (completeKGraph k V)
    (isKGraph_completeKGraph k) hreg hcod (fun _ => F) hsum

end TCF
