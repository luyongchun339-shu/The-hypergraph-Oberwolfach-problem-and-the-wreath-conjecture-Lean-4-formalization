/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section7a.lean`: Section 7 of the paper, first half:
"Proof of Theorem 1.1" (deduction of Theorem 1.1 from Theorem 1.2 with `β = 1`).
-/
module

public import TightCycleFactors.Statements
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF

/-- **Section 7: Theorem 1.1 follows from Theorem 1.2.**

As in the paper: let `ε` be given by Theorem 1.2 with `β = 1` and let `c = ε / (2k)`.  It
suffices to prove (ii), since (i) is the case of an empty packing.  Deleting the edges of a
packing of `a ≤ c n` factors from `K_n^{(k)}` leaves a `k (M₀ - a)`-regular `k`-graph `H` with
`δ_{k-1}(H) ≥ n - k + 1 - k a ≥ (1 - ε) n`, to which Theorem 1.2 applies. -/
theorem theorem_1_1_of_theorem_1_2 (h12 : Theorem_1_2) : Theorem_1_1 := by
  intro k hk
  obtain ⟨ε, hε, n₁, H12⟩ := h12 k hk 1 one_pos le_rfl
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨ε / (2 * k), by positivity, max n₁ (max (k + 1) ⌈2 * k / ε⌉₊), ?_⟩
  intro V _ _ hn hadm ι _ hι F hF
  classical
  have hn1 : n₁ ≤ Fintype.card V := le_trans (le_max_left _ _) hn
  have hnk : k + 1 ≤ Fintype.card V :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnε : 2 * k / ε ≤ (Fintype.card V : ℝ) := by
    have h1 : ⌈2 * (k : ℝ) / ε⌉₊ ≤ Fintype.card V :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hεn : 2 * (k : ℝ) ≤ ε * Fintype.card V := by
    rw [div_le_iff₀ hε] at hnε
    linarith
  -- (ii)
  have hii : ∀ (I : Finset ι) (P₀ : I → Finset (Finset V)),
      (I.card : ℝ) ≤ ε / (2 * k) * (Fintype.card V : ℝ) →
      IsPacking (completeKGraph k V) (fun i : I => (F i).edges) P₀ →
      ∃ P : ι → Finset (Finset V),
        IsDecomposition (completeKGraph k V) (fun i => (F i).edges) P ∧
          ∀ i : I, P i = P₀ i := by
    intro I P₀ hI hpack
    obtain ⟨hsub, hcopy, hdisj⟩ := hpack
    have hcopy₀ : ∀ i : I, IsCopy (P₀ i) (F i).edges := hcopy
    -- `U`: the union of the given packing; `H`: what remains of `K_n^{(k)}`
    set U : Finset (Finset V) := I.attach.biUnion P₀ with hU
    have hUsub : U ⊆ completeKGraph k V := by
      intro e he
      obtain ⟨i, -, hei⟩ := mem_biUnion.1 he
      exact hsub i hei
    set H : Finset (Finset V) := completeKGraph k V \ U with hH
    have hHk : IsKGraph k H := (isKGraph_completeKGraph k).mono sdiff_subset
    have hdegU : ∀ S, degree U S = ∑ i ∈ I.attach, degree (P₀ i) S := fun S =>
      degree_biUnion _ _ (fun i _ j _ hij => hdisj i j hij) S
    -- "Every factor is `k`-regular"
    have hdegUv : ∀ v : V, degree U {v} = k * I.card := by
      intro v
      rw [hdegU, sum_congr rfl (fun i _ => (hcopy₀ i).degree_singleton (by omega) v),
        sum_const, card_attach, smul_eq_mul, mul_comm]
    -- "A set of `k-1` vertices lies in at most `k` edges of a factor"
    have hdegUS : ∀ S : Finset V, S.Nonempty → degree U S ≤ k * I.card := by
      intro S hS
      rw [hdegU]
      have h := sum_le_card_nsmul I.attach (fun i => degree (P₀ i) S) k
        (fun i _ => (hcopy₀ i).degree_le (by omega) hS)
      rwa [card_attach, smul_eq_mul, mul_comm] at h
    -- equation (1.1)
    have hkM : k * M₀ k (Fintype.card V) = (Fintype.card V - 1).choose (k - 1) :=
      hadm.k_mul_M₀ (by omega) (by omega)
    have hcardι' : Fintype.card {i : ι // i ∉ I} = M₀ k (Fintype.card V) - I.card := by
      rw [← hι, Fintype.card_subtype_compl, Fintype.card_coe]
    -- "so `H` is `k (M₀ - a)`-regular by (1.1)"
    have hreg : IsRegular H (k * Fintype.card {i : ι // i ∉ I}) := by
      intro v
      rw [hH, degree_sdiff hUsub, degree_completeKGraph_singleton (by omega), hdegUv, hcardι',
        ← hkM, Nat.mul_sub]
    by_cases hzero : Fintype.card {i : ι // i ∉ I} = 0
    · -- the packing already uses all factors: it is a decomposition
      have hall : ∀ i, i ∈ I := by
        intro i
        by_contra hi
        exact (Fintype.card_pos_iff.2 ⟨⟨i, hi⟩⟩).ne' hzero
      have hH0 : H = ∅ := by
        rw [hzero, mul_zero] at hreg
        exact IsRegular.eq_empty_of_zero (k := k) (by omega) hreg hHk
      refine ⟨fun i => P₀ ⟨i, hall i⟩, ⟨⟨fun i => hsub _, fun i => hcopy₀ _, ?_⟩, ?_⟩,
        fun i => rfl⟩
      · intro i j hij
        exact hdisj _ _ (fun h => hij (congrArg Subtype.val h))
      · intro e he
        have heU : e ∈ U := by
          by_contra heU
          have h1 : e ∈ H := mem_sdiff.2 ⟨he, heU⟩
          rw [hH0] at h1
          exact notMem_empty _ h1
        obtain ⟨i, -, hei⟩ := mem_biUnion.1 heU
        exact ⟨i.1, hei⟩
    · have hpos : 0 < Fintype.card {i : ι // i ∉ I} := Nat.pos_of_ne_zero hzero
      -- `δ_{k-1}(H) ≥ n - k + 1 - k a ≥ (1 - ε) n`
      have hcod : (1 - ε) * (Fintype.card V : ℝ) ≤ (minCodegree k H : ℝ) := by
        obtain ⟨S, hS, hSeq⟩ :=
          exists_minCodegree_eq (k := k) (by omega : k - 1 ≤ Fintype.card V) H
        rw [← hSeq]
        have hSne : S.Nonempty := card_pos.1 (by omega)
        have h1 : degree H S = degree (completeKGraph k V) S - degree U S :=
          degree_sdiff hUsub S
        have h2 := degree_completeKGraph_of_card (V := V) (by omega : 1 ≤ k) hS
        have h3 := hdegUS S hSne
        have h4 := degree_mono hUsub S
        have h5 : Fintype.card V + 1 ≤ degree H S + k * I.card + k := by omega
        have h6 : (Fintype.card V : ℝ) + 1 ≤ degree H S + k * I.card + k := by
          exact_mod_cast h5
        have h7 : (k : ℝ) * I.card ≤ ε * Fintype.card V / 2 := by
          calc (k : ℝ) * I.card ≤ k * (ε / (2 * k) * Fintype.card V) :=
                mul_le_mul_of_nonneg_left hI hkpos.le
            _ = ε * Fintype.card V / 2 := by
                field_simp
        nlinarith
      -- all cycles of the remaining factors have length at least `k+2`, so (1.2) holds
      -- with `β = 1`
      have hsum : (1 : ℝ) * (Fintype.card V : ℝ) * (Fintype.card {i : ι // i ∉ I} : ℝ) ≤
          ∑ i : {i : ι // i ∉ I}, ((F i).h : ℝ) := by
        rw [sum_congr rfl (fun (i : {i : ι // i ∉ I}) _ => by rw [(F i).h_eq_card (hF i)]),
          sum_const, card_univ, nsmul_eq_mul]
        linarith
      obtain ⟨P', ⟨hsub', hcopy', hdisj'⟩, hcover'⟩ :=
        H12 V hn1 {i : ι // i ∉ I} hpos H hHk hreg hcod (fun i => F i) hsum
      have hcopy'' : ∀ i : {i : ι // i ∉ I}, IsCopy (P' i) (F i).edges := hcopy'
      refine ⟨fun i => if h : i ∈ I then P₀ ⟨i, h⟩ else P' ⟨i, h⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · intro i
        by_cases h : i ∈ I
        · simp only [h, ↓reduceDIte]
          exact hsub _
        · simp only [h, ↓reduceDIte]
          exact (hsub' _).trans sdiff_subset
      · intro i
        by_cases h : i ∈ I
        · simp only [h, ↓reduceDIte]
          exact hcopy₀ ⟨i, h⟩
        · simp only [h, ↓reduceDIte]
          exact hcopy'' ⟨i, h⟩
      · intro i j hij
        by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
        · simp only [hi, hj, ↓reduceDIte]
          exact hdisj _ _ (fun h => hij (congrArg Subtype.val h))
        · simp only [hi, hj, ↓reduceDIte]
          exact disjoint_of_subset_left (subset_biUnion_of_mem P₀ (mem_attach I ⟨i, hi⟩))
            (disjoint_of_subset_right (hsub' _) disjoint_sdiff)
        · simp only [hi, hj, ↓reduceDIte]
          exact disjoint_of_subset_right (subset_biUnion_of_mem P₀ (mem_attach I ⟨j, hj⟩))
            (disjoint_of_subset_left (hsub' _) sdiff_disjoint)
        · simp only [hi, hj, ↓reduceDIte]
          exact hdisj' _ _ (fun h => hij (congrArg Subtype.val h))
      · intro e he
        by_cases heU : e ∈ U
        · obtain ⟨i, -, hei⟩ := mem_biUnion.1 heU
          refine ⟨i.1, ?_⟩
          simp only [i.2, ↓reduceDIte]
          exact hei
        · obtain ⟨j, hej⟩ := hcover' e (mem_sdiff.2 ⟨he, heU⟩)
          refine ⟨j.1, ?_⟩
          simp only [j.2, ↓reduceDIte]
          exact hej
      · intro i
        simp only [i.2, ↓reduceDIte]
  refine ⟨?_, hii⟩
  -- (i) is the case of an empty packing
  obtain ⟨P, hP, -⟩ := hii ∅ (fun _ => ∅)
    (by simp only [card_empty, Nat.cast_zero]; positivity)
    ⟨fun i => (notMem_empty _ i.2).elim, fun i => (notMem_empty _ i.2).elim,
      fun i => (notMem_empty _ i.2).elim⟩
  exact ⟨P, hP⟩

end TCF
