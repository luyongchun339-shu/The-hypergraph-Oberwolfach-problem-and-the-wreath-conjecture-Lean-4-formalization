/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section4Random.lean`: Section 4 of the paper, "Proof of Lemma 3.1" — the random sets
`I_j` and their properties (R1), (R2), (R3).

"For `j ∈ Z_T`, let `I_j` be a uniformly random `u`-subset of `V`, where these sets are
independent, and let `V_j = V ∖ I_j`.  …  For a `k`-subset `e` of `V`, let `a_e` be the number of
labels `j` with `e ⊆ I_j`, and let `a'_e` be the number of labels `j` with `e ⊆ V_j`.

The following properties hold with high probability.  The first one follows from
Lemma 2.4(i) and the other two from Lemma 2.4(iii), in each case together with a union bound
over polynomially many choices.
(R1) Every `k`-subset `e` of `V` satisfies `a_e = \binom uk \binom nk^{-1} T + o(T)` and
     `a'_e = \binom{n-u}k \binom nk^{-1} T + o(T)`.
(R2) For any bounded number of labels, `Ω(n)` vertices lie in the sets `I_j` of all these
     labels `j`.
(R3) For any bounded number of pairs, each of which consists of a vertex `v ∈ V` and an element
     `d ∈ Z_T`, there are `Ω(T)` elements `x ∈ Z_T` such that `v ∈ I_{x+d}` for all the pairs
     `(v, d)`.
…  We fix sets `I_j` with these three properties."

The result of this file is `exists_reserved_sets`: sets `I_j` with the three properties exist.
It is derived from Lemma 2.4(i) and Lemma 2.4(iii), which enter as the hypotheses `Lemma_2_4_i`
and `Lemma_2_4_iii` (their statements are in `Section2Statements.lean`).

The random sets are the coordinates of the sample space `FunΩ (ZMod T) (Finset V)` of
`FinProb.lean`, where every coordinate is uniformly distributed on the `u`-subsets of `V`
(`qU`).  In (R1), the error term `o(T)` is the explicit bound `T^{7/8}` of Lemma 2.4(i).  In
(R2) and (R3), "a bounded number" is "at most `a`", and `c` is the constant implicit in
`Ω(n)` and `Ω(T)`.
-/
module

public import TightCycleFactors.FinProb
public import TightCycleFactors.Section2Statements
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory

namespace TCF.Section4

open FinProb

/-! ## Auxiliary facts -/

/-- A nonempty set with at most `a` elements is the set of the values of an `a`-tuple. -/
lemma exists_tuple {X : Type*} {a : ℕ} (J : Finset X) (hJ : J.Nonempty) (h : J.card ≤ a) :
    ∃ f : Fin a → X, ∀ x, x ∈ J ↔ ∃ i, f i = x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hJ
  let e := J.equivFin
  refine ⟨fun i => if h' : (i : ℕ) < J.card then ((e.symm ⟨i, h'⟩ : J) : X) else x₀, ?_⟩
  intro x
  constructor
  · intro hx
    refine ⟨Fin.castLE h (e ⟨x, hx⟩), ?_⟩
    have h' : ((Fin.castLE h (e ⟨x, hx⟩) : Fin a) : ℕ) < J.card := (e ⟨x, hx⟩).2
    have h2 : (⟨((Fin.castLE h (e ⟨x, hx⟩) : Fin a) : ℕ), h'⟩ : Fin J.card) = e ⟨x, hx⟩ :=
      Fin.ext rfl
    show (if h'' : ((Fin.castLE h (e ⟨x, hx⟩) : Fin a) : ℕ) < J.card then
      ((e.symm ⟨_, h''⟩ : J) : X) else x₀) = x
    rw [dite_eq_left h', h2, Equiv.symm_apply_apply]
  · rintro ⟨i, rfl⟩
    by_cases h' : (i : ℕ) < J.card
    · show (if h'' : (i : ℕ) < J.card then ((e.symm ⟨_, h''⟩ : J) : X) else x₀) ∈ J
      rw [dite_eq_left h']
      exact (e.symm ⟨i, h'⟩).2
    · show (if h'' : (i : ℕ) < J.card then ((e.symm ⟨_, h''⟩ : J) : X) else x₀) ∈ J
      rw [dite_eq_right h']
      exact hx₀

/-- The union bound for finitely many events of probability at most `δ`. -/
lemma measure_biUnion_le_mul {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) {α : Type*}
    (S : Finset α) (E : α → Set Ω) (δ : ℝ) (h : ∀ e ∈ S, μ (E e) ≤ ENNReal.ofReal δ) :
    μ (⋃ e ∈ S, E e) ≤ ENNReal.ofReal (S.card * δ) := by
  calc μ (⋃ e ∈ S, E e) ≤ ∑ e ∈ S, μ (E e) := measure_biUnion_finset_le S E
    _ ≤ ∑ _e ∈ S, ENNReal.ofReal δ := sum_le_sum h
    _ = ENNReal.ofReal (S.card * δ) := by
        rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

/-! ## The uniform distribution on the `u`-subsets -/

section Uniform

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The distribution of "a uniformly random `u`-subset of `V`". -/
noncomputable def qU (V : Type) [Fintype V] [DecidableEq V] (u : ℕ)
    (hu : u ≤ Fintype.card V) : PDist (Finset V) :=
  PDist.uniformOn (powersetCard u univ) (powersetCard_nonempty.2 (by rwa [card_univ]))

lemma qU_mass {u : ℕ} (hu : u ≤ Fintype.card V) (Q : Finset V → Prop) [DecidablePred Q] :
    ∑ A ∈ univ.filter Q, (qU V u hu).p A =
      (((powersetCard u (univ : Finset V)).filter Q).card : ℝ) /
        ((Fintype.card V).choose u : ℝ) := by
  unfold qU
  rw [PDist.uniformOn_sum_filter, card_powersetCard, card_univ]

/-- A uniformly random `u`-subset of `V` contains a given `k`-set with probability
`\binom uk \binom nk^{-1}`. -/
lemma qU_mass_subset {k u : ℕ} (hu : u ≤ Fintype.card V) (hku : k ≤ u) (e : Finset V)
    (he : e.card = k) :
    ∑ A ∈ univ.filter (fun A => e ⊆ A), (qU V u hu).p A =
      (u.choose k : ℝ) / ((Fintype.card V).choose k : ℝ) := by
  rw [qU_mass, card_filter_powersetCard_subset e univ u (subset_univ e) (by omega), card_univ,
    he]
  have h := Nat.choose_mul (n := Fintype.card V) (k := u) (s := k) hku
  have h1 : (0 : ℝ) < ((Fintype.card V).choose u : ℝ) := by exact_mod_cast Nat.choose_pos hu
  have h2 : (0 : ℝ) < ((Fintype.card V).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (hku.trans hu)
  rw [div_eq_div_iff h1.ne' h2.ne']
  have h' : ((Fintype.card V).choose u : ℝ) * (u.choose k : ℝ) =
      ((Fintype.card V).choose k : ℝ) * ((Fintype.card V - k).choose (u - k) : ℝ) := by
    exact_mod_cast h
  linear_combination -h'

/-- A uniformly random `u`-subset of `V` is disjoint from a given `k`-set with probability
`\binom{n-u}k \binom nk^{-1}`. -/
lemma qU_mass_disjoint {k u : ℕ} (hu : u ≤ Fintype.card V) (hku : k + u ≤ Fintype.card V)
    (e : Finset V) (he : e.card = k) :
    ∑ A ∈ univ.filter (fun A => Disjoint e A), (qU V u hu).p A =
      ((Fintype.card V - u).choose k : ℝ) / ((Fintype.card V).choose k : ℝ) := by
  have hfilter : (powersetCard u (univ : Finset V)).filter (fun A => Disjoint e A) =
      powersetCard u (univ \ e) := by
    ext A
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2.symm, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1.symm⟩
  rw [qU_mass, hfilter, card_powersetCard, card_sdiff_of_subset (subset_univ e), card_univ, he]
  have h := Nat.choose_mul (n := Fintype.card V) (k := Fintype.card V - u) (s := k) (by omega)
  rw [Nat.choose_symm hu] at h
  have h3 : Fintype.card V - u - k = Fintype.card V - k - u := by omega
  rw [h3, Nat.choose_symm (by omega : u ≤ Fintype.card V - k)] at h
  have h1 : (0 : ℝ) < ((Fintype.card V).choose u : ℝ) := by exact_mod_cast Nat.choose_pos hu
  have h2 : (0 : ℝ) < ((Fintype.card V).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ Fintype.card V)
  rw [div_eq_div_iff h1.ne' h2.ne']
  have h' : ((Fintype.card V).choose u : ℝ) * ((Fintype.card V - u).choose k : ℝ) =
      ((Fintype.card V).choose k : ℝ) * ((Fintype.card V - k).choose u : ℝ) := by
    exact_mod_cast h
  linear_combination -h'

end Uniform

/-! ## Concentration for independent random sets -/

/-- Lemma 2.4(i), applied to the events `Q (ω x)`, `x ∈ Z_T`, for independent random sets
`ω x` with the same distribution `q`: the number of `x` for which the event occurs differs from
its expectation by at most `T^{7/8}`. -/
lemma count_concentration (h24i : Lemma_2_4_i) (C : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (V : Type) [Fintype V] [DecidableEq V] (T : ℕ) [NeZero T],
      Real.log n ^ 2 ≤ (T : ℝ) → ∀ (q : PDist (Finset V)) (Q : Finset V → Prop)
        [DecidablePred Q],
      μ (fun _ : ZMod T => q) {ω : FunΩ (ZMod T) (Finset V) | (T : ℝ) ^ (7 / 8 : ℝ) <
          |((univ.filter fun x : ZMod T => Q (ω x)).card : ℝ) -
            T * ∑ A ∈ univ.filter Q, q.p A|} ≤ ENNReal.ofReal ((n : ℝ) ^ (-C)) := by
  classical
  obtain ⟨n₀, hn₀⟩ := h24i 1 one_pos C
  refine ⟨n₀, ?_⟩
  intro n hn V _ _ T _ hT q Q _
  let _inst : MeasurableSpace (Finset V) := ⊤
  let ez : Fin T ≃ ZMod T := Fintype.equivOfCardEq (by rw [Fintype.card_fin, ZMod.card])
  have key := @hn₀ n hn T hT (FunΩ (ZMod T) (Finset V)) ⊤ (μ fun _ : ZMod T => q) _ (ZMod T)
    (fun _ => Finset V) (fun _ => _inst)
    (fun (i : ZMod T) (ω : FunΩ (ZMod T) (Finset V)) => ω i)
    (fun i => measurable_from_top) (iIndepFun_coord fun _ : ZMod T => q)
    (fun j : Fin T => ({ez j} : Finset (ZMod T)))
    (fun j => {f | Q (f ⟨ez j, mem_singleton_self _⟩)})
    (fun j => (card_singleton _).le)
    (fun j => measurable_pi_apply
      (⟨ez j, mem_singleton_self _⟩ : {i // i ∈ ({ez j} : Finset (ZMod T))})
      MeasurableSpace.measurableSet_top)
    (fun i => by
      apply Finset.card_le_one.2
      intro a ha b hb
      have h1 := mem_singleton.1 ((mem_filter' _).1 ha).2
      have h2 := mem_singleton.1 ((mem_filter' _).1 hb).2
      exact ez.injective (h1.symm.trans h2))
  refine le_trans (measure_mono ?_) key
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_lt_of_eq hω ?_
  congr 1
  congr 1
  · congr 1
    apply card_nbij' (fun x => ez.symm x) (fun j => ez j)
    · intro x hx
      rw [mem_coe] at hx ⊢
      have hx' := (mem_filter' _).1 hx
      refine (mem_filter' _).2 ⟨mem_univ _, ?_⟩
      show Q (ω (ez (ez.symm x)))
      rw [Equiv.apply_symm_apply]
      exact hx'.2
    · intro j hj
      rw [mem_coe] at hj ⊢
      exact (mem_filter' _).2 ⟨mem_univ _, ((mem_filter' _).1 hj).2⟩
    · intro x _
      exact ez.apply_symm_apply x
    · intro j _
      exact ez.symm_apply_apply j
  · have hmass : 0 ≤ ∑ A ∈ univ.filter Q, q.p A := sum_nonneg fun A _ => q.nonneg A
    have h1 : ∀ j : Fin T, (μ (fun _ : ZMod T => q)
        {ω' : FunΩ (ZMod T) (Finset V) | Q (ω' (ez j))}).toReal =
        ∑ A ∈ univ.filter Q, q.p A := by
      intro j
      rw [μ_coord, ENNReal.toReal_ofReal hmass]
    symm
    calc _ = ∑ _j : Fin T, ∑ A ∈ univ.filter Q, q.p A := sum_congr rfl fun j _ => h1 j
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Lemma 2.4(iii), applied to independent uniformly random `u`-subsets `ω x`, `x ∈ Z_T`, of
`V`: among `N` tests, each of which requires `v ∈ ω x` for all its at most `a` cells `(x, v)`,
at least `c N` are passed. -/
lemma tests_bound (h24iii : Lemma_2_4_iii) (a : ℕ) (ha : 0 < a) (γ : ℝ) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V →
      ∀ (T u : ℕ) [NeZero T] (hu : u ≤ Fintype.card V), T ≤ Fintype.card V →
        Real.log (Fintype.card V) ^ 2 ≤ (Fintype.card V : ℝ) →
        γ * (Fintype.card V : ℝ) ≤ (u : ℝ) → (u : ℝ) ≤ (1 - γ) * (Fintype.card V : ℝ) →
      ∀ (N : ℕ), Real.log (Fintype.card V) ^ 2 ≤ (N : ℝ) →
      ∀ (cells : Fin N → Finset (ZMod T × V)), (∀ t, (cells t).card ≤ a) →
        (∀ q : ZMod T × V, (univ.filter fun t => q ∈ cells t).card ≤ a) →
        μ (fun _ : ZMod T => qU V u hu)
          {ω : FunΩ (ZMod T) (Finset V) |
            ((univ.filter fun t : Fin N => ∀ q ∈ cells t, q.2 ∈ ω q.1).card : ℝ) < c * N} ≤
          ENNReal.ofReal ((Fintype.card V : ℝ) ^ (-C)) := by
  classical
  obtain ⟨c, hc, hC⟩ := h24iii a ha γ hγ 1
  refine ⟨c, hc, ?_⟩
  intro C
  obtain ⟨n₀, hn₀⟩ := hC C
  refine ⟨n₀, ?_⟩
  intro V _ _ hn T u _ hu hTn hlogn hγu huγ N hN cells hcells hdeg
  let ez : Fin T ≃ ZMod T := Fintype.equivOfCardEq (by rw [Fintype.card_fin, ZMod.card])
  have hjoint : ∀ A : Fin T → Finset V,
      MeasurableSet[⊤] {ω : FunΩ (ZMod T) (Finset V) | ∀ i, ω (ez i) = A i} ∧
      ((∀ i, A i ∈ powersetCard u (univ : Finset V)) →
        μ (fun _ : ZMod T => qU V u hu) {ω | ∀ i, ω (ez i) = A i} =
          ENNReal.ofReal (∏ _i : Fin T, (((univ : Finset V).card.choose u : ℕ) : ℝ)⁻¹)) := by
    intro A
    refine ⟨MeasurableSpace.measurableSet_top, ?_⟩
    intro hA
    have hset : {ω : FunΩ (ZMod T) (Finset V) | ∀ i, ω (ez i) = A i} =
        {ω | ∀ x : ZMod T, ω x = A (ez.symm x)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h x
        have h1 := h (ez.symm x)
        rwa [Equiv.apply_symm_apply] at h1
      · intro h i
        have h1 := h (ez i)
        rwa [Equiv.symm_apply_apply] at h1
    rw [hset, μ_box (fun _ : ZMod T => qU V u hu) (fun x a => a = A (ez.symm x))]
    congr 1
    have h1 : ∀ x : ZMod T, ∑ a ∈ univ.filter (fun a => a = A (ez.symm x)), (qU V u hu).p a =
        (((univ : Finset V).card.choose u : ℕ) : ℝ)⁻¹ := by
      intro x
      rw [filter_eq', ite_eq_left (mem_univ _), sum_singleton]
      show (if A (ez.symm x) ∈ powersetCard u univ then
        ((powersetCard u (univ : Finset V)).card : ℝ)⁻¹ else 0) = _
      rw [ite_eq_left (hA _), card_powersetCard]
    rw [prod_congr rfl (fun x _ => h1 x), prod_const, prod_const, card_univ (α := ZMod T),
      card_univ (α := Fin T), ZMod.card, Fintype.card_fin]
  refine le_trans (measure_mono ?_)
    (@hn₀ (Fintype.card V) hn N hN T (by simpa using hTn) V _ (fun _ => univ) (fun _ => u)
      (fun i => ⟨by rw [card_univ]; exact hlogn, by rw [card_univ]; exact hγu,
        by rw [card_univ]; exact huγ⟩)
      (FunΩ (ZMod T) (Finset V)) ⊤ (μ fun _ : ZMod T => qU V u hu) _
      (fun (i : Fin T) (ω : FunΩ (ZMod T) (Finset V)) => ω (ez i)) hjoint
      (fun t => (cells t).image fun q => (ez.symm q.1, q.2)) (fun _ => true) ?_ ?_ ?_)
  · intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    refine lt_of_eq_of_lt ?_ hω
    congr 2
    refine filter_congr' _ _ ?_
    intro t _
    simp only [true_and, Bool.true_eq_false, false_and, or_false, forall_mem_image,
      Equiv.apply_symm_apply]
  · intro t
    exact card_image_le.trans (hcells t)
  · intro t q _
    exact mem_univ _
  · intro q
    refine le_trans (card_le_card ?_) (hdeg (ez q.1, q.2))
    intro t ht
    rw [mem_filter] at ht ⊢
    refine ⟨mem_univ _, ?_⟩
    obtain ⟨q', hq', hqq'⟩ := mem_image.1 ht.2
    have h1 : q' = (ez q.1, q.2) := by
      rw [← hqq']
      simp
    rw [← h1]
    exact hq'

/-! ## The sets `I_j` -/

/-- **The reserved sets**: "We fix sets `I_j` with these three properties."

For all sufficiently large `n`, if `T ≥ log² n` and `γ n ≤ u ≤ (1 - γ) n`, then there are sets
`I x`, `x ∈ Z_T`, of `u` vertices each with the properties (R1), (R2) and (R3). -/
theorem exists_reserved_sets (h24i : Lemma_2_4_i) (h24iii : Lemma_2_4_iii) (k a : ℕ)
    (ha : 0 < a) (γ : ℝ) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V →
      ∀ (T u : ℕ) [NeZero T], Real.log (Fintype.card V) ^ 2 ≤ (T : ℝ) → T ≤ Fintype.card V →
        k ≤ u → k + u ≤ Fintype.card V →
        γ * (Fintype.card V : ℝ) ≤ (u : ℝ) → (u : ℝ) ≤ (1 - γ) * (Fintype.card V : ℝ) →
      ∃ I : ZMod T → Finset V, (∀ x, (I x).card = u) ∧
        -- (R1)
        (∀ e : Finset V, e.card = k →
          |((univ.filter fun x => e ⊆ I x).card : ℝ) -
            T * ((u.choose k : ℝ) / ((Fintype.card V).choose k : ℝ))| ≤
              (T : ℝ) ^ (7 / 8 : ℝ)) ∧
        (∀ e : Finset V, e.card = k →
          |((univ.filter fun x => Disjoint e (I x)).card : ℝ) -
            T * (((Fintype.card V - u).choose k : ℝ) / ((Fintype.card V).choose k : ℝ))| ≤
              (T : ℝ) ^ (7 / 8 : ℝ)) ∧
        -- (R2)
        (∀ J : Finset (ZMod T), J.card ≤ a →
          c * (Fintype.card V : ℝ) ≤ ((univ.filter fun v => ∀ x ∈ J, v ∈ I x).card : ℝ)) ∧
        -- (R3)
        (∀ Q : Finset (V × ZMod T), Q.card ≤ a →
          c * (T : ℝ) ≤
            ((univ.filter fun x : ZMod T => ∀ q ∈ Q, q.1 ∈ I (x + q.2)).card : ℝ)) := by
  classical
  obtain ⟨c₀, hc₀, hC⟩ := tests_bound h24iii a ha γ hγ
  obtain ⟨n₁, hn₁⟩ := count_concentration h24i ((k + 2 * a + 2 : ℕ) : ℝ)
  obtain ⟨n₂, hn₂⟩ := hC ((k + 2 * a + 2 : ℕ) : ℝ)
  refine ⟨min c₀ 1, lt_min hc₀ one_pos, min_le_right _ _, max (max n₁ n₂) 3, ?_⟩
  intro V _ _ hn T u _ hT hTn hku hkun hγu huγ
  have hn1 : n₁ ≤ Fintype.card V := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ Fintype.card V := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 3 ≤ Fintype.card V := le_trans (le_max_right _ _) hn
  have hu : u ≤ Fintype.card V := by omega
  have hn0 : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hlogn : Real.log (Fintype.card V) ^ 2 ≤ (Fintype.card V : ℝ) :=
    hT.trans (by exact_mod_cast hTn)
  set δ : ℝ := (Fintype.card V : ℝ) ^ (-((k + 2 * a + 2 : ℕ) : ℝ)) with hδ
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg hn0.le _
  -- the measure
  set P : @Measure (FunΩ (ZMod T) (Finset V)) ⊤ := μ (fun _ : ZMod T => qU V u hu) with hP
  -- (R1)
  have hE1 : ∀ e : Finset V, e.card = k → P {ω | (T : ℝ) ^ (7 / 8 : ℝ) <
      |((univ.filter fun x : ZMod T => e ⊆ ω x).card : ℝ) -
        T * ((u.choose k : ℝ) / ((Fintype.card V).choose k : ℝ))|} ≤ ENNReal.ofReal δ := by
    intro e he
    have h := hn₁ (Fintype.card V) hn1 V T hT (qU V u hu) (fun A => e ⊆ A)
    rw [qU_mass_subset hu hku e he] at h
    exact h
  have hE1' : ∀ e : Finset V, e.card = k → P {ω | (T : ℝ) ^ (7 / 8 : ℝ) <
      |((univ.filter fun x : ZMod T => Disjoint e (ω x)).card : ℝ) -
        T * (((Fintype.card V - u).choose k : ℝ) / ((Fintype.card V).choose k : ℝ))|} ≤
        ENNReal.ofReal δ := by
    intro e he
    have h := hn₁ (Fintype.card V) hn1 V T hT (qU V u hu) (fun A => Disjoint e A)
    rw [qU_mass_disjoint hu hkun e he] at h
    exact h
  -- (R2) for tuples of labels
  have hE2 : ∀ f : Fin a → ZMod T, P {ω |
      ((univ.filter fun v : V => ∀ i, v ∈ ω (f i)).card : ℝ) < c₀ * (Fintype.card V : ℝ)} ≤
        ENNReal.ofReal δ := by
    intro f
    let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let cells : Fin (Fintype.card V) → Finset (ZMod T × V) :=
      fun t => univ.image fun i : Fin a => (f i, eV t)
    have hcount : ∀ ω : FunΩ (ZMod T) (Finset V),
        (univ.filter fun t : Fin (Fintype.card V) => ∀ q ∈ cells t, q.2 ∈ ω q.1).card =
          (univ.filter fun v : V => ∀ i, v ∈ ω (f i)).card := by
      intro ω
      apply card_nbij' (fun t => eV t) (fun v => eV.symm v)
      · intro t ht
        rw [mem_coe, mem_filter] at ht ⊢
        refine ⟨mem_univ _, fun i => ?_⟩
        exact ht.2 (f i, eV t) (mem_image_of_mem _ (mem_univ i))
      · intro v hv
        rw [mem_coe, mem_filter] at hv ⊢
        refine ⟨mem_univ _, ?_⟩
        intro q hq
        obtain ⟨i, -, rfl⟩ := mem_image.1 hq
        show eV (eV.symm v) ∈ ω (f i)
        rw [Equiv.apply_symm_apply]
        exact hv.2 i
      · intro t _
        exact eV.symm_apply_apply t
      · intro v _
        exact eV.apply_symm_apply v
    refine le_trans (measure_mono ?_)
      (hn₂ V hn2 T u hu hTn hlogn hγu huγ (Fintype.card V) hlogn cells ?_ ?_)
    · intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [hcount ω]
      exact hω
    · intro t
      exact card_image_le.trans (le_of_eq (by rw [card_univ, Fintype.card_fin]))
    · intro q
      refine le_trans (Finset.card_le_one.2 ?_) ha
      intro t ht t' ht'
      obtain ⟨i, -, hi⟩ := mem_image.1 (mem_filter.1 ht).2
      obtain ⟨i', -, hi'⟩ := mem_image.1 (mem_filter.1 ht').2
      have h1 : eV t = q.2 := congrArg Prod.snd hi
      have h2 : eV t' = q.2 := congrArg Prod.snd hi'
      exact eV.injective (h1.trans h2.symm)
  -- (R3) for tuples of pairs
  have hE3 : ∀ g : Fin a → V × ZMod T, P {ω |
      ((univ.filter fun x : ZMod T => ∀ i, (g i).1 ∈ ω (x + (g i).2)).card : ℝ) <
        c₀ * (T : ℝ)} ≤ ENNReal.ofReal δ := by
    intro g
    let ez : Fin T ≃ ZMod T := Fintype.equivOfCardEq (by rw [Fintype.card_fin, ZMod.card])
    let cells : Fin T → Finset (ZMod T × V) :=
      fun t => univ.image fun i : Fin a => (ez t + (g i).2, (g i).1)
    have hcount : ∀ ω : FunΩ (ZMod T) (Finset V),
        (univ.filter fun t : Fin T => ∀ q ∈ cells t, q.2 ∈ ω q.1).card =
          (univ.filter fun x : ZMod T => ∀ i, (g i).1 ∈ ω (x + (g i).2)).card := by
      intro ω
      apply card_nbij' (fun t => ez t) (fun x => ez.symm x)
      · intro t ht
        rw [mem_coe, mem_filter] at ht ⊢
        refine ⟨mem_univ _, fun i => ?_⟩
        exact ht.2 (ez t + (g i).2, (g i).1) (mem_image_of_mem _ (mem_univ i))
      · intro x hx
        rw [mem_coe, mem_filter] at hx ⊢
        refine ⟨mem_univ _, ?_⟩
        intro q hq
        obtain ⟨i, -, rfl⟩ := mem_image.1 hq
        show (g i).1 ∈ ω (ez (ez.symm x) + (g i).2)
        rw [Equiv.apply_symm_apply]
        exact hx.2 i
      · intro t _
        exact ez.symm_apply_apply t
      · intro x _
        exact ez.apply_symm_apply x
    refine le_trans (measure_mono ?_)
      (hn₂ V hn2 T u hu hTn hlogn hγu huγ T hT cells ?_ ?_)
    · intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [hcount ω]
      exact hω
    · intro t
      exact card_image_le.trans (le_of_eq (by rw [card_univ, Fintype.card_fin]))
    · intro q
      refine le_trans (card_le_card
        (t := univ.image fun i : Fin a => ez.symm (q.1 - (g i).2)) ?_)
        (card_image_le.trans (le_of_eq (by rw [card_univ, Fintype.card_fin])))
      intro t ht
      obtain ⟨i, -, hi⟩ := mem_image.1 (mem_filter.1 ht).2
      rw [mem_image]
      refine ⟨i, mem_univ _, ?_⟩
      have h1 : ez t + (g i).2 = q.1 := congrArg Prod.fst hi
      rw [← h1, add_sub_cancel_right, Equiv.symm_apply_apply]
  -- the sets have `u` elements
  have hZ : P {ω | ¬ ∀ x, (ω x).card = u} = 0 := by
    have h1 : P {ω | ∀ x, (ω x).card = u} = 1 := by
      rw [hP, μ_box (fun _ : ZMod T => qU V u hu) (fun _ A => A.card = u)]
      have h2 : ∀ x : ZMod T,
          ∑ A ∈ univ.filter (fun A : Finset V => A.card = u), (qU V u hu).p A = 1 := by
        intro x
        rw [qU_mass]
        have h3 : (powersetCard u (univ : Finset V)).filter (fun A => A.card = u) =
            powersetCard u univ := by
          apply filter_true_of_mem
          intro A hA
          exact (mem_powersetCard.1 hA).2
        rw [h3, card_powersetCard, card_univ, div_self]
        exact_mod_cast (Nat.choose_pos hu).ne'
      rw [prod_congr rfl (fun x _ => h2 x), prod_const_one, ENNReal.ofReal_one]
    have h4 : {ω : FunΩ (ZMod T) (Finset V) | ¬ ∀ x, (ω x).card = u} =
        {ω | ∀ x, (ω x).card = u}ᶜ := rfl
    rw [h4, prob_compl_eq_one_sub MeasurableSpace.measurableSet_top, h1, tsub_self]
  -- the union bound
  set S₁ : Finset (Finset V) := powersetCard k univ with hS₁
  have hb1 := measure_biUnion_le_mul P S₁ _ δ
    (fun e he => hE1 e (mem_powersetCard.1 he).2)
  have hb1' := measure_biUnion_le_mul P S₁ _ δ
    (fun e he => hE1' e (mem_powersetCard.1 he).2)
  have hb2 := measure_biUnion_le_mul P (univ : Finset (Fin a → ZMod T)) _ δ
    (fun f _ => hE2 f)
  have hb3 := measure_biUnion_le_mul P (univ : Finset (Fin a → V × ZMod T)) _ δ
    (fun g _ => hE3 g)
  have hpw : (0 : ℝ) < (Fintype.card V : ℝ) ^ (k + 2 * a) := pow_pos hn0 _
  have hN1 : (S₁.card : ℝ) ≤ (Fintype.card V : ℝ) ^ (k + 2 * a) := by
    have h1 : S₁.card ≤ Fintype.card V ^ (k + 2 * a) := by
      rw [hS₁, card_powersetCard, card_univ]
      exact (Nat.choose_le_pow _ k).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast h1
  have hN2 : (((univ : Finset (Fin a → ZMod T)).card : ℕ) : ℝ) ≤
      (Fintype.card V : ℝ) ^ (k + 2 * a) := by
    have h1 : (univ : Finset (Fin a → ZMod T)).card ≤ Fintype.card V ^ (k + 2 * a) := by
      rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact (Nat.pow_le_pow_left hTn a).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast h1
  have hN3 : (((univ : Finset (Fin a → V × ZMod T)).card : ℕ) : ℝ) ≤
      (Fintype.card V : ℝ) ^ (k + 2 * a) := by
    have h1 : (univ : Finset (Fin a → V × ZMod T)).card ≤ Fintype.card V ^ (k + 2 * a) := by
      rw [card_univ, Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
      calc (Fintype.card V * T) ^ a ≤ (Fintype.card V * Fintype.card V) ^ a :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hTn) a
        _ = Fintype.card V ^ (2 * a) := by rw [← pow_two, ← pow_mul]
        _ ≤ Fintype.card V ^ (k + 2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h1
  have hfinal : (S₁.card : ℝ) * δ + (S₁.card : ℝ) * δ +
      (((univ : Finset (Fin a → ZMod T)).card : ℕ) : ℝ) * δ +
      (((univ : Finset (Fin a → V × ZMod T)).card : ℕ) : ℝ) * δ < 1 := by
    have h1 : (S₁.card : ℝ) * δ + (S₁.card : ℝ) * δ +
        (((univ : Finset (Fin a → ZMod T)).card : ℕ) : ℝ) * δ +
        (((univ : Finset (Fin a → V × ZMod T)).card : ℕ) : ℝ) * δ ≤
          4 * ((Fintype.card V : ℝ) ^ (k + 2 * a) * δ) := by
      nlinarith [mul_le_mul_of_nonneg_right hN1 hδ0, mul_le_mul_of_nonneg_right hN2 hδ0,
        mul_le_mul_of_nonneg_right hN3 hδ0]
    have h2 : (Fintype.card V : ℝ) ^ (k + 2 * a) * δ = ((Fintype.card V : ℝ) ^ 2)⁻¹ := by
      rw [hδ, Real.rpow_neg hn0.le, Real.rpow_natCast, pow_add (Fintype.card V : ℝ) (k + 2 * a) 2,
        mul_inv, ← mul_assoc, mul_inv_cancel₀ hpw.ne', one_mul]
    have h3 : (9 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      have h4 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn3
      nlinarith
    have h5 : ((Fintype.card V : ℝ) ^ 2)⁻¹ ≤ (9 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
    rw [h2] at h1
    have h6 : (9 : ℝ)⁻¹ = 1 / 9 := by norm_num
    linarith
  have hn1' : (0 : ℝ) ≤ (S₁.card : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0
  have hn2' : (0 : ℝ) ≤ (((univ : Finset (Fin a → ZMod T)).card : ℕ) : ℝ) * δ :=
    mul_nonneg (Nat.cast_nonneg _) hδ0
  have hn3' : (0 : ℝ) ≤ (((univ : Finset (Fin a → V × ZMod T)).card : ℕ) : ℝ) * δ :=
    mul_nonneg (Nat.cast_nonneg _) hδ0
  obtain ⟨ω, hω⟩ := exists_notMem_of_measure_lt_one P
    (({ω | ¬ ∀ x, (ω x).card = u} ∪
      (⋃ e ∈ S₁, {ω | (T : ℝ) ^ (7 / 8 : ℝ) <
        |((univ.filter fun x : ZMod T => e ⊆ ω x).card : ℝ) -
          T * ((u.choose k : ℝ) / ((Fintype.card V).choose k : ℝ))|}) ∪
      (⋃ e ∈ S₁, {ω | (T : ℝ) ^ (7 / 8 : ℝ) <
        |((univ.filter fun x : ZMod T => Disjoint e (ω x)).card : ℝ) -
          T * (((Fintype.card V - u).choose k : ℝ) / ((Fintype.card V).choose k : ℝ))|}) ∪
      (⋃ f ∈ (univ : Finset (Fin a → ZMod T)), {ω |
        ((univ.filter fun v : V => ∀ i, v ∈ ω (f i)).card : ℝ) <
          c₀ * (Fintype.card V : ℝ)})) ∪
      (⋃ g ∈ (univ : Finset (Fin a → V × ZMod T)), {ω |
        ((univ.filter fun x : ZMod T => ∀ i, (g i).1 ∈ ω (x + (g i).2)).card : ℝ) <
          c₀ * (T : ℝ)}))
    (by
      refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_one.2 hfinal)
      rw [ENNReal.ofReal_add (add_nonneg (add_nonneg hn1' hn1') hn2') hn3',
        ENNReal.ofReal_add (add_nonneg hn1' hn1') hn2', ENNReal.ofReal_add hn1' hn1']
      refine le_trans (measure_union_le _ _) (add_le_add ?_ hb3)
      refine le_trans (measure_union_le _ _) (add_le_add ?_ hb2)
      refine le_trans (measure_union_le _ _) (add_le_add ?_ hb1')
      refine le_trans (measure_union_le _ _) ?_
      rw [hZ, zero_add]
      exact hb1)
  -- the properties of the outcome `ω`
  have hω0 : ∀ x, (ω x).card = u := by
    by_contra h
    exact hω (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hω1 : ∀ e : Finset V, e.card = k → ¬ ((T : ℝ) ^ (7 / 8 : ℝ) <
      |((univ.filter fun x : ZMod T => e ⊆ ω x).card : ℝ) -
        T * ((u.choose k : ℝ) / ((Fintype.card V).choose k : ℝ))|) := by
    intro e he h
    exact hω (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.2
      ⟨e, mem_powersetCard.2 ⟨subset_univ _, he⟩, h⟩)))))
  have hω1' : ∀ e : Finset V, e.card = k → ¬ ((T : ℝ) ^ (7 / 8 : ℝ) <
      |((univ.filter fun x : ZMod T => Disjoint e (ω x)).card : ℝ) -
        T * (((Fintype.card V - u).choose k : ℝ) / ((Fintype.card V).choose k : ℝ))|) := by
    intro e he h
    exact hω (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.2
      ⟨e, mem_powersetCard.2 ⟨subset_univ _, he⟩, h⟩))))
  have hω2 : ∀ f : Fin a → ZMod T, ¬ (((univ.filter fun v : V => ∀ i, v ∈ ω (f i)).card : ℝ) <
      c₀ * (Fintype.card V : ℝ)) := by
    intro f h
    exact hω (Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨f, mem_univ _, h⟩)))
  have hω3 : ∀ g : Fin a → V × ZMod T,
      ¬ (((univ.filter fun x : ZMod T => ∀ i, (g i).1 ∈ ω (x + (g i).2)).card : ℝ) <
        c₀ * (T : ℝ)) := by
    intro g h
    exact hω (Or.inr (Set.mem_iUnion₂.2 ⟨g, mem_univ _, h⟩))
  refine ⟨ω, hω0, fun e he => not_lt.1 (hω1 e he), fun e he => not_lt.1 (hω1' e he),
    ?_, ?_⟩
  · intro J hJa
    by_cases hJ : J.Nonempty
    · obtain ⟨f, hf⟩ := exists_tuple J hJ hJa
      have hcount : (univ.filter fun v : V => ∀ x ∈ J, v ∈ ω x) =
          univ.filter fun v : V => ∀ i, v ∈ ω (f i) := by
        apply filter_congr
        intro v _
        constructor
        · intro h i
          exact h (f i) ((hf _).2 ⟨i, rfl⟩)
        · intro h x hx
          obtain ⟨i, rfl⟩ := (hf x).1 hx
          exact h i
      rw [hcount]
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le) (not_lt.1 (hω2 f))
    · rw [not_nonempty_iff_eq_empty] at hJ
      subst hJ
      have h1 : (univ.filter fun v : V => ∀ x ∈ (∅ : Finset (ZMod T)), v ∈ ω x) = univ := by
        apply filter_true_of_mem
        intro v _ x hx
        exact absurd hx (notMem_empty x)
      rw [h1, card_univ]
      calc min c₀ 1 * (Fintype.card V : ℝ) ≤ 1 * (Fintype.card V : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hn0.le
        _ = (Fintype.card V : ℝ) := one_mul _
  · intro Q hQa
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
    by_cases hQ : Q.Nonempty
    · obtain ⟨g, hg⟩ := exists_tuple Q hQ hQa
      have hcount : (univ.filter fun x : ZMod T => ∀ q ∈ Q, q.1 ∈ ω (x + q.2)) =
          univ.filter fun x : ZMod T => ∀ i, (g i).1 ∈ ω (x + (g i).2) := by
        apply filter_congr
        intro x _
        constructor
        · intro h i
          exact h (g i) ((hg _).2 ⟨i, rfl⟩)
        · intro h q hq
          obtain ⟨i, rfl⟩ := (hg q).1 hq
          exact h i
      rw [hcount]
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hT0) (not_lt.1 (hω3 g))
    · rw [not_nonempty_iff_eq_empty] at hQ
      subst hQ
      have h1 : (univ.filter fun x : ZMod T =>
          ∀ q ∈ (∅ : Finset (V × ZMod T)), q.1 ∈ ω (x + q.2)) = univ := by
        apply filter_true_of_mem
        intro x _ q hq
        exact absurd hq (notMem_empty q)
      rw [h1, card_univ, ZMod.card]
      calc min c₀ 1 * (T : ℝ) ≤ 1 * (T : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hT0
        _ = (T : ℝ) := one_mul _

end TCF.Section4
