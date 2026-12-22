/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section2Statements.lean`: the **statements** of two tools of Section 2,

* Lemma 2.1 (Packing), `Lemma_2_1`, and
* Lemma 2.4 (Concentration), `Lemma_2_4_i`, `Lemma_2_4_ii`, `Lemma_2_4_iii`.

Lemma 2.4 is proved in Concentration.lean and RandomTests.lean.
Packing.lean derives Lemma 2.1 from Theorem 9.1 and Lemma 2.4(i).

## Probability

The statements are about arbitrary probability spaces `(Ω, μ)` (Mathlib's `Measure` with
`IsProbabilityMeasure`).  A statement "`𝓔` holds with probability `1 - n^{-ω(1)}`" is unwound
as: for every exponent `C` there is `n₀` such that, for all `n ≥ n₀` (and uniformly over all
the objects involved), the event `𝓔` fails with probability at most `n^{-C}`.  A statement
"`𝓔` holds with high probability" is unwound as: for every `γ > 0`, …, the event `𝓔` fails with
probability at most `γ`.
-/
module

public import TightCycleFactors.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace TCF

/-! ## Lemma 2.1 (Packing) -/

/-- `w_N = N \binom Nk^{-1}` (equation (2.2)), "the proportion of the `k`-sets of vertices that
are edges of the factor". -/
noncomputable def wN (k N : ℕ) : ℝ :=
  (N : ℝ) / (N.choose k : ℝ)

/-- "By (1.1), we have `w_n = 1/M₀`." -/
lemma wN_eq_one_div_M₀ {k n : ℕ} (hn : 0 < n) (h : Admissible k n) :
    wN k n = 1 / (M₀ k n : ℝ) := by
  unfold wN M₀
  rw [Nat.cast_div h (by exact_mod_cast hn.ne'), one_div_div]

/-- A triple `(G, ρ, 𝓕)` as in Lemma 2.1: "`G` is a `k`-graph on `N` … vertices", "`𝓕` is a
list of `m` factors on `N` vertices", and `ρ` is a real number.  The vertex set of `G` and of
the factors is the finite type `W`, and the list `𝓕` is indexed by the finite type `J`. -/
structure PackTriple (k : ℕ) where
  /-- the vertex set -/
  W : Type
  [instFintypeW : Fintype W]
  [instDecEqW : DecidableEq W]
  /-- the `k`-graph `G` -/
  G : Finset (Finset W)
  /-- the index set of the list `𝓕` -/
  J : Type
  [instFintypeJ : Fintype J]
  /-- the list `𝓕` of factors -/
  F : J → TightCycleFactor k W
  /-- the probability `ρ` -/
  ρ : ℝ

attribute [instance] PackTriple.instFintypeW PackTriple.instDecEqW PackTriple.instFintypeJ

/-- The number `N` of vertices of the triple. -/
def PackTriple.N {k : ℕ} (t : PackTriple k) : ℕ := Fintype.card t.W

/-- The number `m` of factors in the list of the triple. -/
def PackTriple.m {k : ℕ} (t : PackTriple k) : ℕ := Fintype.card t.J

/-- `X` is "the random subgraph of `G` in which every edge of `G` is retained independently
with probability `ρ`": every set `A` of edges of `G` is the outcome with probability
`ρ^{|A|} (1 - ρ)^{|G| - |A|}`. -/
def IsRandomSubgraph {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {W : Type*}
    (G : Finset (Finset W)) (ρ : ℝ) (X : Ω → Finset (Finset W)) : Prop :=
  ∀ A : Finset (Finset W), MeasurableSet {ω | X ω = A} ∧
    (A ⊆ G → μ {ω | X ω = A} = ENNReal.ofReal (ρ ^ A.card * (1 - ρ) ^ (G.card - A.card)))

/-- **Lemma 2.1 (Packing)** — statement.

"Consider `O(log² n)` triples `(G, ρ, 𝓕)` such that
(i) `G` is a `k`-graph on `N = Θ(n)` vertices with `Δ_{k-1}(\overline G) = o(n)`,
(ii) `𝓕` is a list of `m` factors on `N` vertices, and
(iii) `ρ = (1 + ξ) m w_N` satisfies `ρ = Ω((log n)^{-2})` and `ρ ≤ 1`, where `ξ = ξ(n) > 0`
tends to `0` sufficiently slowly.
For each triple, let `G_ρ` be the random subgraph of `G` in which every edge of `G` is retained
independently with probability `ρ`, where the random subgraphs of different triples need not
be independent.  Then, with high probability, for every triple, there is a packing of `𝓕` in
`G_ρ` such that the set `L` of edges of `G_ρ` outside the packing satisfies
`Δ_{k-1}(L) = o(ρ n)`."

The asymptotic notation is unwound as follows.  The constants `Ctr` (number of triples),
`c₀, C₀` (`N = Θ(n)`) and `cρ` (`ρ = Ω((log n)^{-2})`) are fixed first.  For every `γ > 0`,
which bounds both the probability of failure and the ratio `Δ_{k-1}(L) / (ρ n)`, every
sufficiently small `ξ > 0` works for all sufficiently large `n`, provided that
`Δ_{k-1}(\overline G) ≤ ε n` for a suitable `ε = ε(ξ) > 0`.  (For a sequence of families of
triples, this yields a function `ξ(n)` which tends to `0`, and every function which tends to
`0` more slowly works as well; this is the meaning of "sufficiently slowly", and it is what
the proof of the lemma in Section 9 establishes.)  The random subgraphs `X i` of the triples
are defined on a common probability space, and nothing is assumed about their joint
distribution. -/
def Lemma_2_1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ c₀ C₀ Ctr cρ : ℝ, 0 < c₀ → 0 < cρ → ∀ γ : ℝ, 0 < γ →
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ →
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (ι : Type) [Fintype ι] (Tr : ι → PackTriple k),
      (Fintype.card ι : ℝ) ≤ Ctr * Real.log n ^ 2 →
      (∀ i, IsKGraph k (Tr i).G ∧ c₀ * n ≤ ((Tr i).N : ℝ) ∧ ((Tr i).N : ℝ) ≤ C₀ * n ∧
        (maxCodegree k (kCompl k (Tr i).G) : ℝ) ≤ ε * n) →
      (∀ i, (Tr i).ρ = (1 + ξ) * (Tr i).m * wN k (Tr i).N ∧
        cρ / Real.log n ^ 2 ≤ (Tr i).ρ ∧ (Tr i).ρ ≤ 1) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : (i : ι) → Ω → Finset (Finset (Tr i).W)),
      (∀ i, IsRandomSubgraph μ (Tr i).G (Tr i).ρ (X i)) →
      μ {ω | ¬ ∀ i, ∃ P : (Tr i).J → Finset (Finset (Tr i).W),
          IsPacking (X i ω) (fun j => ((Tr i).F j).edges) P ∧
          (maxCodegree k (X i ω \ univ.biUnion P) : ℝ) ≤ γ * (Tr i).ρ * n} ≤
        ENNReal.ofReal γ

/-! ## Lemma 2.4 (Concentration) -/

open Classical in
/-- **Lemma 2.4(i)** — statement.

"Let `a` be a fixed positive integer … and let `N ≥ log² n`.  [The following statement holds]
with probability `1 - n^{-ω(1)}`.  (i) Consider `N` events, each of which is determined by at
most `a` members of a family of independent random variables, such that every variable is
involved in at most `a` of the events.  Then the number of events which occur differs from its
expectation by at most `N^{7/8}`."

The independent random variables are `Y i : Ω → β i`, `i : I`.  The `j`-th event is determined
by the variables `Y i` with `i ∈ D j`: it is the event that these variables take values in a
measurable set `B j`. -/
def Lemma_2_4_i : Prop :=
  ∀ a : ℕ, 0 < a → ∀ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ N : ℕ, Real.log n ^ 2 ≤ (N : ℝ) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (I : Type) (β : I → Type) [∀ i, MeasurableSpace (β i)] (Y : ∀ i, Ω → β i),
      (∀ i, Measurable (Y i)) → iIndepFun Y μ →
    ∀ (D : Fin N → Finset I) (B : (j : Fin N) → Set ((i : {i // i ∈ D j}) → β i)),
      (∀ j, (D j).card ≤ a) → (∀ j, MeasurableSet (B j)) →
      (∀ i, (univ.filter fun j => i ∈ D j).card ≤ a) →
      μ {ω | (N : ℝ) ^ (7 / 8 : ℝ) <
          |((univ.filter fun j => (fun i : {i // i ∈ D j} => Y i ω) ∈ B j).card : ℝ) -
            ∑ j, (μ {ω' | (fun i : {i // i ∈ D j} => Y i ω') ∈ B j}).toReal|} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-C))

open Classical in
/-- **Lemma 2.4(ii)** — statement.

"Let `x_1, …, x_N` be independent random numbers, each of which is uniformly distributed
between `0` and `1`.  Then, for every real number `y` between `0` and `1`, the number of
indices `i` with `x_i ≤ y` differs from `yN` by at most `2N^{7/8}`" (with probability
`1 - n^{-ω(1)}`, where `N ≥ log² n`).

That `x i` is uniformly distributed between `0` and `1` is expressed by its distribution
function: `x i ≤ y` has probability `y` for every `y` between `0` and `1`. -/
def Lemma_2_4_ii : Prop :=
  ∀ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ N : ℕ, Real.log n ^ 2 ≤ (N : ℝ) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (x : Fin N → Ω → ℝ),
      (∀ i, Measurable (x i)) → iIndepFun x μ →
      (∀ i, ∀ y : ℝ, 0 ≤ y → y ≤ 1 → μ {ω | x i ω ≤ y} = ENNReal.ofReal y) →
      μ {ω | ¬ ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
          |((univ.filter fun i => x i ω ≤ y).card : ℝ) - y * N| ≤ 2 * (N : ℝ) ^ (7 / 8 : ℝ)} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-C))

open Classical in
/-- **Lemma 2.4(iii)** — statement.

"Let `S_1, …, S_p` be independent random sets, where `p` is bounded by a fixed power of `n` and
`S_i` is a uniformly random subset of size `d_i` of a set `X_i` with `|X_i| ≥ log² n` and
`γ|X_i| ≤ d_i ≤ (1-γ)|X_i|`.  A *cell* is a pair `(i, x)` with `x ∈ X_i`.  Consider `N`
*tests*, each of which consists of at most `a` cells and either requires `x ∈ S_i` for all its
cells `(i, x)` or requires `x ∉ S_i` for all of them, such that every cell belongs to at most
`a` tests.  Then `Ω(N)` tests are passed" (with probability `1 - n^{-ω(1)}`, where
`N ≥ log² n`).

Here `p ≤ n^{P₀}`, the `j`-th test consists of the cells in `cells j`, and `pos j = true` if
it requires `x ∈ S_i` for all its cells and `pos j = false` if it requires `x ∉ S_i` for all
of them.  The constant `c` is the constant implicit in `Ω(N)`.  That the sets `S i` are
independent and uniformly random is expressed by their joint distribution. -/
def Lemma_2_4_iii : Prop :=
  ∀ a : ℕ, 0 < a → ∀ γ : ℝ, 0 < γ → ∀ P₀ : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ,
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ N : ℕ, Real.log n ^ 2 ≤ (N : ℝ) →
    ∀ (p : ℕ), p ≤ n ^ P₀ → ∀ (β : Type) [DecidableEq β] (X : Fin p → Finset β)
      (d : Fin p → ℕ),
      (∀ i, Real.log n ^ 2 ≤ ((X i).card : ℝ) ∧ γ * (X i).card ≤ (d i : ℝ) ∧
        (d i : ℝ) ≤ (1 - γ) * (X i).card) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (S : Fin p → Ω → Finset β),
      (∀ A : Fin p → Finset β, MeasurableSet {ω | ∀ i, S i ω = A i} ∧
        ((∀ i, A i ∈ powersetCard (d i) (X i)) → μ {ω | ∀ i, S i ω = A i} =
          ENNReal.ofReal (∏ i, (((X i).card.choose (d i) : ℕ) : ℝ)⁻¹))) →
    ∀ (cells : Fin N → Finset (Fin p × β)) (pos : Fin N → Bool),
      (∀ j, (cells j).card ≤ a) → (∀ j, ∀ q ∈ cells j, q.2 ∈ X q.1) →
      (∀ q : Fin p × β, (univ.filter fun j => q ∈ cells j).card ≤ a) →
      μ {ω | ((univ.filter fun j : Fin N =>
            (pos j = true ∧ ∀ q ∈ cells j, q.2 ∈ S q.1 ω) ∨
            (pos j = false ∧ ∀ q ∈ cells j, q.2 ∉ S q.1 ω)).card : ℝ) < c * N} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-C))

end TCF
