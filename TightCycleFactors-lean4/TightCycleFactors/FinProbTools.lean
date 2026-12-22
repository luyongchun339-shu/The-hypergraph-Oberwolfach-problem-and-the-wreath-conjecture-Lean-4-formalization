/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `FinProbTools.lean`: Lemma 2.4(i) and Lemma 2.4(iii) for the finite probability spaces of
`FinProb.lean`.

The random choices of Section 5 are families of independent choices `ω i ∈ A`, `i ∈ ι`
(`FinProb.lean`).  This file restates Lemma 2.4(i) and Lemma 2.4(iii) (`Lemma_2_4_i` and
`Lemma_2_4_iii` in `Section2Statements.lean`, which enter as hypotheses) for such spaces:

* `coord_events_concentration`: Lemma 2.4(i) for `N` events, each of which is determined by one
  of the choices, where distinct events are determined by distinct choices;
* `coord_tests_bound`: Lemma 2.4(iii) for random sets `Sf (ω i)` which are functions of the
  choices and are uniformly distributed.
-/
module

public import TightCycleFactors.FinProb
public import TightCycleFactors.Section2Statements

@[expose] public section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory

namespace TCF.FinProb

/-- Lemma 2.4(i) for independent choices `ω i`, `i ∈ ι`: consider `N` events, the `j`-th of
which is the event `Q j (ω (idx j))`, where the indices `idx j` are distinct.  Then the number
of events which occur differs from its expectation by at most `N^{7/8}`. -/
lemma coord_events_concentration (h24i : Lemma_2_4_i) (C : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (ι A : Type) [Fintype ι] [DecidableEq ι] [Fintype A]
      [DecidableEq A] (q : ι → PDist A) (N : ℕ), Real.log n ^ 2 ≤ (N : ℝ) →
      ∀ (idx : Fin N → ι), Function.Injective idx →
      ∀ (Q : Fin N → A → Prop) [∀ j, DecidablePred (Q j)],
      μ q {ω : FunΩ ι A | (N : ℝ) ^ (7 / 8 : ℝ) <
          |((univ.filter fun j : Fin N => Q j (ω (idx j))).card : ℝ) -
            ∑ j : Fin N, ∑ a ∈ univ.filter (Q j), (q (idx j)).p a|} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-C)) := by
  classical
  obtain ⟨n₀, hn₀⟩ := h24i 1 one_pos C
  refine ⟨n₀, ?_⟩
  intro n hn ι A _ _ _ _ q N hN idx hidx Q _
  let _inst : MeasurableSpace A := ⊤
  have key := @hn₀ n hn N hN (FunΩ ι A) ⊤ (μ q) _ ι (fun _ => A) (fun _ => _inst)
    (fun (i : ι) (ω : FunΩ ι A) => ω i)
    (fun i => measurable_from_top) (iIndepFun_coord q)
    (fun j : Fin N => ({idx j} : Finset ι))
    (fun j => (fun f : {i // i ∈ ({idx j} : Finset ι)} → A =>
      f ⟨idx j, mem_singleton_self _⟩) ⁻¹' {a : A | Q j a})
    (fun j => (card_singleton _).le)
    (fun j => measurable_pi_apply
      (⟨idx j, mem_singleton_self _⟩ : {i // i ∈ ({idx j} : Finset ι)})
      MeasurableSpace.measurableSet_top)
    (fun i => by
      apply Finset.card_le_one.2
      intro a ha b hb
      have h1 := mem_singleton.1 ((mem_filter' _).1 ha).2
      have h2 := mem_singleton.1 ((mem_filter' _).1 hb).2
      exact hidx (h1.symm.trans h2))
  refine le_trans (measure_mono ?_) key
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_lt_of_eq hω ?_
  congr 1
  congr 1
  · congr 1
    apply card_nbij' (fun j => j) (fun j => j)
    · intro j hj
      rw [mem_coe] at hj ⊢
      exact (mem_filter' _).2 ⟨mem_univ _, ((mem_filter' _).1 hj).2⟩
    · intro j hj
      rw [mem_coe] at hj ⊢
      exact (mem_filter' _).2 ⟨mem_univ _, ((mem_filter' _).1 hj).2⟩
    · intro j _
      rfl
    · intro j _
      rfl
  · apply sum_congr rfl
    intro j _
    have hmass : 0 ≤ ∑ a ∈ univ.filter (Q j), (q (idx j)).p a :=
      sum_nonneg fun a _ => (q (idx j)).nonneg a
    have h1 : (μ q {ω' : FunΩ ι A | Q j (ω' (idx j))}).toReal =
        ∑ a ∈ univ.filter (Q j), (q (idx j)).p a := by
      rw [μ_coord, ENNReal.toReal_ofReal hmass]
    exact h1.symm

/-- Lemma 2.4(iii) for independent choices `ω i`, `i ∈ ι`, such that the set `Sf (ω i)` is a
uniformly random subset of size `d i` of `X i`: among `N` tests, each of which consists of at
most `a` cells `(i, x)` and requires `x ∈ Sf (ω i)` for all its cells or `x ∉ Sf (ω i)` for all
of them, at least `c N` are passed. -/
lemma coord_tests_bound (h24iii : Lemma_2_4_iii) (a : ℕ) (ha : 0 < a) (γ : ℝ) (hγ : 0 < γ)
    (P₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ N : ℕ, Real.log n ^ 2 ≤ (N : ℝ) →
    ∀ (ι A β : Type) [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [DecidableEq β]
      (q : ι → PDist A) (Sf : A → Finset β) (X : ι → Finset β) (d : ι → ℕ),
      Fintype.card ι ≤ n ^ P₀ →
      (∀ i, Real.log n ^ 2 ≤ ((X i).card : ℝ) ∧ γ * (X i).card ≤ (d i : ℝ) ∧
        (d i : ℝ) ≤ (1 - γ) * (X i).card) →
      (∀ i, ∀ B ∈ powersetCard (d i) (X i),
        ∑ x ∈ univ.filter (fun x => Sf x = B), (q i).p x =
          (((X i).card.choose (d i) : ℕ) : ℝ)⁻¹) →
    ∀ (cells : Fin N → Finset (ι × β)) (pos : Fin N → Bool),
      (∀ j, (cells j).card ≤ a) → (∀ j, ∀ c ∈ cells j, c.2 ∈ X c.1) →
      (∀ c : ι × β, (univ.filter fun j => c ∈ cells j).card ≤ a) →
      μ q {ω : FunΩ ι A | ((univ.filter fun j : Fin N =>
            (pos j = true ∧ ∀ c ∈ cells j, c.2 ∈ Sf (ω c.1)) ∨
            (pos j = false ∧ ∀ c ∈ cells j, c.2 ∉ Sf (ω c.1))).card : ℝ) < c * N} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-C)) := by
  classical
  obtain ⟨c, hc, hC⟩ := h24iii a ha γ hγ P₀
  refine ⟨c, hc, ?_⟩
  intro C
  obtain ⟨n₀, hn₀⟩ := hC C
  refine ⟨n₀, ?_⟩
  intro n hn N hN ι A β _ _ _ _ _ q Sf X d hcard hX hunif cells pos hcells hcellsX hdeg
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hjoint : ∀ B : Fin (Fintype.card ι) → Finset β,
      MeasurableSet[⊤] {ω : FunΩ ι A | ∀ i, Sf (ω (e.symm i)) = B i} ∧
      ((∀ i, B i ∈ powersetCard (d (e.symm i)) (X (e.symm i))) →
        μ q {ω | ∀ i, Sf (ω (e.symm i)) = B i} =
          ENNReal.ofReal (∏ i : Fin (Fintype.card ι),
            (((X (e.symm i)).card.choose (d (e.symm i)) : ℕ) : ℝ)⁻¹)) := by
    intro B
    refine ⟨MeasurableSpace.measurableSet_top, ?_⟩
    intro hB
    have hset : {ω : FunΩ ι A | ∀ i, Sf (ω (e.symm i)) = B i} =
        {ω | ∀ x : ι, Sf (ω x) = B (e x)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h x
        have h1 := h (e x)
        rwa [Equiv.symm_apply_apply] at h1
      · intro h i
        have h1 := h (e.symm i)
        rwa [Equiv.apply_symm_apply] at h1
    rw [hset, μ_box q (fun x a => Sf a = B (e x))]
    congr 1
    have h1 : ∀ x : ι, ∑ a ∈ univ.filter (fun a => Sf a = B (e x)), (q x).p a =
        (((X x).card.choose (d x) : ℕ) : ℝ)⁻¹ := by
      intro x
      apply hunif x
      have h2 := hB (e x)
      rwa [Equiv.symm_apply_apply] at h2
    rw [prod_congr rfl (fun x _ => h1 x)]
    exact (Equiv.prod_comp e.symm
      (fun x => (((X x).card.choose (d x) : ℕ) : ℝ)⁻¹)).symm
  refine le_trans (measure_mono ?_)
    (@hn₀ n hn N hN (Fintype.card ι) hcard β _ (fun i => X (e.symm i)) (fun i => d (e.symm i))
      (fun i => hX (e.symm i)) (FunΩ ι A) ⊤ (μ q) _
      (fun (i : Fin (Fintype.card ι)) (ω : FunΩ ι A) => Sf (ω (e.symm i))) hjoint
      (fun j => (cells j).image fun c => (e c.1, c.2)) pos ?_ ?_ ?_)
  · intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    refine lt_of_eq_of_lt ?_ hω
    congr 2
    refine filter_congr' _ _ ?_
    intro j _
    simp only [forall_mem_image, Equiv.symm_apply_apply]
  · intro j
    exact card_image_le.trans (hcells j)
  · intro j c' hc'
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hc'
    show c.2 ∈ X (e.symm (e c.1))
    rw [Equiv.symm_apply_apply]
    exact hcellsX j c hc
  · intro c'
    refine le_trans (card_le_card ?_) (hdeg (e.symm c'.1, c'.2))
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨mem_univ _, ?_⟩
    obtain ⟨c, hc, hcc'⟩ := mem_image.1 hj.2
    have h1 : c = (e.symm c'.1, c'.2) := by
      rw [← hcc']
      simp
    rw [← h1]
    exact hc

end TCF.FinProb
