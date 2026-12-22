/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `FinProb.lean`: finite probability spaces for the random choices of Section 4.

The random objects of Section 4 are families of finitely many *independent* choices: "For
`j ∈ Z_T`, let `I_j` be a uniformly random `u`-subset of `V`, where these sets are independent",
and "Independently for each `k`-subset `e` of `V`, we assign `e` to at most one index".  Such a
family is a random element `ω` of the product `ι → A` (`FunΩ ι A`), where the coordinate `ω i`
has a given distribution `q i` on the finite set `A` (`PDist A`) and the coordinates are
independent.  The probability measure is `μ q`; the probability of the outcome `ω` is the product
of the numbers `(q i).p (ω i)`.

The results of this file are the formula `μ_box` for the probability of an event which is given
by one condition for each coordinate, and the independence of the coordinates
(`iIndepFun_coord`), in the sense of Mathlib.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory

namespace TCF.FinProb

/-- A probability distribution on a finite set `A`: the outcome `a` has probability `p a`. -/
structure PDist (A : Type) [Fintype A] where
  /-- the probabilities of the outcomes -/
  p : A → ℝ
  /-- probabilities are nonnegative -/
  nonneg : ∀ a, 0 ≤ p a
  /-- the probabilities sum to `1` -/
  sum_one : ∑ a, p a = 1

/-- The sample space of a family of choices `ω i ∈ A`, one for each `i : ι`.  It is equipped
with the σ-algebra `⊤` in which every event is measurable. -/
abbrev FunΩ (ι A : Type) : Type := ι → A

/-! ## Lemmas about `Finset.filter` with an arbitrary decidability instance

Several statements of the project are formulated with classical decidability.  The following
versions of two basic lemmas take the decidability instances as explicit arguments, so that they
apply to every instance. -/

lemma mem_filter' {α : Type*} {s : Finset α} {p : α → Prop} (ip : DecidablePred p) {a : α} :
    a ∈ @Finset.filter α p ip s ↔ a ∈ s ∧ p a :=
  Finset.mem_filter

lemma filter_congr' {α : Type*} {s : Finset α} {p q : α → Prop} (ip : DecidablePred p)
    (iq : DecidablePred q) (h : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter α p ip s = @Finset.filter α q iq s :=
  Finset.filter_congr h

lemma ite_congr' {α : Type*} {p q : Prop} (ip : Decidable p) (iq : Decidable q) (h : p ↔ q)
    (x y : α) : @ite α p ip x y = @ite α q iq x y := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.2 hq))]

section

variable {ι A : Type}

variable [DecidableEq ι] [Fintype ι] [Fintype A] (q : ι → PDist A)

/-- The probability of the outcome `ω` when the choices are independent and `ω i` has the
distribution `q i`. -/
def weight (ω : FunΩ ι A) : ℝ := ∏ i, (q i).p (ω i)

lemma weight_nonneg (ω : FunΩ ι A) : 0 ≤ weight q ω :=
  prod_nonneg fun i _ => (q i).nonneg _

lemma sum_weight_box (S : ι → Finset A) :
    ∑ ω ∈ (Fintype.piFinset S : Finset (ι → A)), weight q ω = ∏ i, ∑ a ∈ S i, (q i).p a :=
  (prod_univ_sum S fun i a => (q i).p a).symm

lemma sum_weight : ∑ ω : FunΩ ι A, weight q ω = 1 := by
  have h := sum_weight_box q (fun _ => (univ : Finset A))
  rw [Fintype.piFinset_univ] at h
  have h2 : ∑ ω : FunΩ ι A, weight q ω = ∑ ω ∈ (univ : Finset (ι → A)), weight q ω := rfl
  rw [h2, h]
  simp only [PDist.sum_one, prod_const_one]

/-- The probability mass function of the independent choices. -/
noncomputable def pmf : PMF (FunΩ ι A) :=
  ⟨fun ω => ENNReal.ofReal (weight q ω), by
    have h := hasSum_fintype (fun ω : FunΩ ι A => ENNReal.ofReal (weight q ω))
    rwa [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => weight_nonneg q ω), sum_weight,
      ENNReal.ofReal_one] at h⟩

/-- The probability measure of the independent choices `ω i` with distributions `q i`. -/
noncomputable def μ : @Measure (FunΩ ι A) ⊤ := @PMF.toMeasure _ ⊤ (pmf q)

instance : @IsProbabilityMeasure (FunΩ ι A) ⊤ (μ q) :=
  @PMF.toMeasure.isProbabilityMeasure _ ⊤ (pmf q)

/-- The probability of an event is the sum of the probabilities of its outcomes. -/
theorem μ_apply (S : Set (FunΩ ι A)) [DecidablePred (· ∈ S)] :
    μ q S = ENNReal.ofReal (∑ ω ∈ univ.filter (· ∈ S), weight q ω) := by
  unfold μ
  rw [@PMF.toMeasure_apply_fintype _ ⊤ (pmf q)
    (@MeasurableSingletonClass.mk _ ⊤ fun _ => MeasurableSpace.measurableSet_top) S _,
    ENNReal.ofReal_sum_of_nonneg (fun ω _ => weight_nonneg q ω), sum_filter]
  apply sum_congr rfl
  intro ω _
  rw [Set.indicator_apply]
  rfl

/-- **Independence, in the form of a product formula**: an event which is given by one
condition `P i (ω i)` for each coordinate has the product of the probabilities of these
conditions. -/
theorem μ_box (P : ι → A → Prop) [∀ i, DecidablePred (P i)] :
    μ q {ω | ∀ i, P i (ω i)} = ENNReal.ofReal (∏ i, ∑ a ∈ univ.filter (P i), (q i).p a) := by
  classical
  have hset : (univ.filter (· ∈ {ω : FunΩ ι A | ∀ i, P i (ω i)})) =
      (Fintype.piFinset fun i => univ.filter (P i) : Finset (ι → A)) := by
    ext ω
    rw [mem_filter]
    constructor
    · intro h
      exact Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, h.2 i⟩
    · intro h
      exact ⟨mem_univ _, fun i => (mem_filter.1 (Fintype.mem_piFinset.1 h i)).2⟩
  rw [μ_apply, hset]
  exact congrArg ENNReal.ofReal (sum_weight_box q _)

/-- The distribution of one coordinate. -/
theorem μ_coord (i : ι) (P : A → Prop) [DecidablePred P] :
    μ q {ω | P (ω i)} = ENNReal.ofReal (∑ a ∈ univ.filter P, (q i).p a) := by
  classical
  have h := μ_box q (fun j a => j = i → P a)
  have hset : {ω : FunΩ ι A | ∀ j, j = i → P (ω j)} = {ω | P (ω i)} := by
    ext ω
    simp
  rw [hset] at h
  rw [h]
  congr 1
  rw [prod_eq_single i]
  · congr 1
    ext a
    simp
  · intro j _ hj
    have h1 : (univ.filter fun a : A => j = i → P a) = univ := by
      ext a
      simp [hj]
    rw [h1, (q j).sum_one]
  · intro h1
    exact absurd (mem_univ i) h1

/-- Almost surely, every coordinate takes a value of positive probability. -/
theorem μ_support : μ q {ω | ¬ ∀ i, (q i).p (ω i) ≠ 0} = 0 := by
  classical
  have h1 : μ q {ω | ∀ i, (q i).p (ω i) ≠ 0} = 1 := by
    rw [μ_box q (fun i a => (q i).p a ≠ 0)]
    have h2 : ∀ i : ι, ∑ a ∈ univ.filter (fun a => (q i).p a ≠ 0), (q i).p a = 1 := by
      intro i
      rw [sum_filter_ne_zero, (q i).sum_one]
    rw [prod_congr rfl (fun i _ => h2 i), prod_const_one, ENNReal.ofReal_one]
  have h3 : {ω : FunΩ ι A | ¬ ∀ i, (q i).p (ω i) ≠ 0} = {ω | ∀ i, (q i).p (ω i) ≠ 0}ᶜ := rfl
  rw [h3, prob_compl_eq_one_sub MeasurableSpace.measurableSet_top, h1, tsub_self]

/-- The coordinates are independent random variables. -/
theorem iIndepFun_coord [MeasurableSpace A] :
    iIndepFun (fun (i : ι) (ω : FunΩ ι A) => ω i) (μ q) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  have hset : (⋂ i ∈ S, (fun ω : FunΩ ι A => ω i) ⁻¹' sets i) =
      {ω | ∀ i, (i ∈ S → ω i ∈ sets i)} := by
    ext ω
    simp
  rw [hset, μ_box q (fun i a => i ∈ S → a ∈ sets i)]
  have h1 : ∀ i ∈ S, μ q ((fun ω : FunΩ ι A => ω i) ⁻¹' sets i) =
      ENNReal.ofReal (∑ a ∈ univ.filter (· ∈ sets i), (q i).p a) :=
    fun i _ => μ_coord q i (· ∈ sets i)
  rw [prod_congr rfl h1, ← ENNReal.ofReal_prod_of_nonneg]
  · congr 1
    have h2 : ∏ i ∈ S, (∑ a ∈ univ.filter (fun a => i ∈ S → a ∈ sets i), (q i).p a) =
        ∏ i, ∑ a ∈ univ.filter (fun a => i ∈ S → a ∈ sets i), (q i).p a := by
      apply prod_subset (subset_univ S)
      intro i _ hi
      have h3 : (univ.filter fun a : A => i ∈ S → a ∈ sets i) = univ := by
        ext a
        simp [hi]
      rw [h3, (q i).sum_one]
    rw [← h2]
    apply prod_congr rfl
    intro i hi
    congr 1
    ext a
    simp [hi]
  · intro i _
    exact sum_nonneg fun a _ => (q i).nonneg a

end

/-! ## Two distributions -/

/-- The uniform distribution on a nonempty subset `s` of `A`. -/
noncomputable def PDist.uniformOn {A : Type} [Fintype A] [DecidableEq A] (s : Finset A)
    (hs : s.Nonempty) : PDist A where
  p := fun a => if a ∈ s then (s.card : ℝ)⁻¹ else 0
  nonneg := by
    intro a
    split_ifs
    · positivity
    · exact le_rfl
  sum_one := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast hs.card_pos.ne'

lemma PDist.uniformOn_sum_filter {A : Type} [Fintype A] [DecidableEq A] (s : Finset A)
    (hs : s.Nonempty) (P : A → Prop) [DecidablePred P] :
    ∑ a ∈ univ.filter P, (PDist.uniformOn s hs).p a = ((s.filter P).card : ℝ) / s.card := by
  show ∑ a ∈ univ.filter P, (if a ∈ s then (s.card : ℝ)⁻¹ else 0) = _
  have h : univ.filter P ∩ s = s.filter P := by
    ext a
    simp [and_comm]
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, div_eq_mul_inv, h]

/-- The distribution on `Option X` in which `some x` has probability `p x` and `none` has the
remaining probability. -/
noncomputable def PDist.ofSub {X : Type} [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (h : ∑ x, p x ≤ 1) : PDist (Option X) where
  p := fun o => Option.elim o (1 - ∑ x, p x) p
  nonneg := by
    intro o
    cases o with
    | none => simpa using h
    | some x => exact hp x
  sum_one := by
    rw [Fintype.sum_option]
    simp

@[simp] lemma PDist.ofSub_none {X : Type} [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (h : ∑ x, p x ≤ 1) : (PDist.ofSub p hp h).p none = 1 - ∑ x, p x := rfl

@[simp] lemma PDist.ofSub_some {X : Type} [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (h : ∑ x, p x ≤ 1) (x : X) : (PDist.ofSub p hp h).p (some x) = p x := rfl

/-! ## Events of probability less than `1` -/

/-- An event of probability less than `1` does not contain all outcomes. -/
lemma exists_notMem_of_measure_lt_one {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Set Ω) (h : μ S < 1) : ∃ ω, ω ∉ S := by
  by_contra hcon
  push Not at hcon
  rw [Set.eq_univ_of_forall hcon, measure_univ] at h
  exact lt_irrefl _ h

end TCF.FinProb
