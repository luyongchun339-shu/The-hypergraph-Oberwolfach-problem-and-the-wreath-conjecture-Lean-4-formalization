/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Statements.lean`: the formal statements of the results of the paper
(Section 1 and Section 3), and of the theorem of Rödl, Ruciński and Szemerédi that the paper
quotes.  Each statement is a `def … : Prop`; the files `Section3.lean`, `Section7.lean`,
`Section8.lean` contain the proofs (see `README.md` for the status of every item).

Conventions used in all statements.

* "a `k`-graph on `n` vertices" is a `k`-graph on a finite type `V` with `n = Fintype.card V`;
* "for all sufficiently large `n`" is `∃ n₀, ∀ n ≥ n₀`;
* a list `F_1, …, F_M` of factors is a family `F : ι → TightCycleFactor k V` indexed by a
  finite type `ι` with `M = Fintype.card ι`.  (Copies are taken up to isomorphism, so nothing is
  lost by putting all factors on the vertex set `V` of the host `k`-graph.)
-/
module

public import TightCycleFactors.Lemmas

@[expose] public section

open Finset

namespace TCF

/-! ## Section 1: the main results -/

/-- **Theorem 1.1.**
For every `k ≥ 3`, there exists `c > 0` such that the following holds for all sufficiently
large admissible `n`.  Let `F_1, …, F_{M₀}` be factors on `n` vertices whose cycles all have
length at least `k+2`.

* (i) There is a decomposition of `K_n^{(k)}` into `F_1, …, F_{M₀}`.
* (ii) Every packing of at most `c n` of the factors `F_1, …, F_{M₀}` in `K_n^{(k)}` can be
  extended to a decomposition of `K_n^{(k)}` into `F_1, …, F_{M₀}`. -/
def Theorem_1_1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      Admissible k (Fintype.card V) →
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = M₀ k (Fintype.card V) →
    ∀ F : ι → TightCycleFactor k V, (∀ i, (F i).AllCyclesGE (k + 2)) →
      -- (i)
      HasFactorDecomposition (completeKGraph k V) F ∧
      -- (ii)
      ∀ (I : Finset ι) (P₀ : I → Finset (Finset V)),
        (I.card : ℝ) ≤ c * (Fintype.card V : ℝ) →
        IsPacking (completeKGraph k V) (fun i : I => (F i).edges) P₀ →
        ∃ P : ι → Finset (Finset V),
          IsDecomposition (completeKGraph k V) (fun i => (F i).edges) P ∧ ∀ i : I, P i = P₀ i

/-- **Theorem 1.2** (the main theorem).
For every `k ≥ 3` and `0 < β ≤ 1`, there exist `ε > 0` and `n₀` such that the following holds
for all `n ≥ n₀`.  Let `M` be a positive integer, let `H` be a `kM`-regular `k`-graph on `n`
vertices with `δ_{k-1}(H) ≥ (1-ε) n`, and let `F_1, …, F_M` be factors on `n` vertices such
that `∑_{i=1}^M h(F_i) ≥ β n M` (equation (1.2)).  Then `H` has a decomposition into
`F_1, …, F_M`. -/
def Theorem_1_2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ β : ℝ, 0 < β → β ≤ 1 →
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (ι : Type) [Fintype ι], 0 < Fintype.card ι →
      ∀ H : Finset (Finset V), IsKGraph k H → IsRegular H (k * Fintype.card ι) →
        (1 - ε) * (Fintype.card V : ℝ) ≤ (minCodegree k H : ℝ) →
      ∀ F : ι → TightCycleFactor k V,
        β * (Fintype.card V : ℝ) * (Fintype.card ι : ℝ) ≤ ∑ i, ((F i).h : ℝ) →
        HasFactorDecomposition H F

/-- **Corollary 1.3.**
For every `k ≥ 3`, there exists `η > 0` such that the following holds for all sufficiently
large `n`.

* (i) Every regular `k`-graph `H` on `n` vertices with `δ_{k-1}(H) ≥ (1-η) n` has a
  decomposition into wreaths.
* (ii) Every collection of at most `η n / (2k)` pairwise edge-disjoint wreaths in `K_n^{(k)}`
  can be extended to a decomposition of `K_n^{(k)}` into wreaths. -/
def Corollary_1_3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      -- (i)
      (∀ H : Finset (Finset V), IsKGraph k H → (∃ r, IsRegular H r) →
        (1 - η) * (Fintype.card V : ℝ) ≤ (minCodegree k H : ℝ) →
        HasWreathDecomposition k H) ∧
      -- (ii)
      (∀ 𝒲₀ : Finset (Finset (Finset V)), (∀ W ∈ 𝒲₀, IsWreath k W) →
        (𝒲₀ : Set (Finset (Finset V))).PairwiseDisjoint id →
        (𝒲₀.card : ℝ) ≤ η * (Fintype.card V : ℝ) / (2 * k) →
        ∃ 𝒲 : Finset (Finset (Finset V)), 𝒲₀ ⊆ 𝒲 ∧ (∀ W ∈ 𝒲, IsWreath k W) ∧
          (𝒲 : Set (Finset (Finset V))).PairwiseDisjoint id ∧
          𝒲.biUnion id = completeKGraph k V)

/-- **Proposition 1.4.**
For every `k ≥ 3`, there are infinitely many admissible `n` for which `K_n^{(k)}` contains
`(k-1)(n-k)` pairwise edge-disjoint factors with all cycles of length `k!+1` such that no
decomposition of `K_n^{(k)}` into factors contains all of them. -/
def Proposition_1_4 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Admissible k n ∧
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → TightCycleFactor k (Fin n)),
      Fintype.card ι = (k - 1) * (n - k) ∧
      (∀ i, (F i).AllCyclesEq (k.factorial + 1)) ∧
      (∀ i j, i ≠ j → Disjoint (F i).edges (F j).edges) ∧
      ¬ ∃ 𝒟 : Finset (Finset (Finset (Fin n))),
        (∀ D ∈ 𝒟, ∃ G : TightCycleFactor k (Fin n), D = G.edges) ∧
        (𝒟 : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id ∧
        𝒟.biUnion id = completeKGraph k (Fin n) ∧
        ∀ i, (F i).edges ∈ 𝒟

/-- **Proposition 1.5.**
Let `a ≥ 4` be an integer which is not divisible by `3`, and let `n = 3a`.  Then there exists
a regular `3`-graph `H` on `n` vertices with vertex degree `3a(a-1) - 3` and
`δ_2(H) = 2n/3 - 3` which has no decomposition into tight cycles. -/
def Proposition_1_5 : Prop :=
  ∀ a : ℕ, 4 ≤ a → ¬ 3 ∣ a →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : Finset (Finset V)),
      Fintype.card V = 3 * a ∧ IsKGraph 3 H ∧ IsRegular H (3 * a * (a - 1) - 3) ∧
      minCodegree 3 H = 2 * (3 * a) / 3 - 3 ∧ ¬ HasTightCycleDecomposition 3 H

/-! ## Section 3: the two lemmas to which Theorem 1.2 is reduced

In the paper, Lemmas 3.1 and 3.2 are stated in the *setting* of Section 3: a sequence of
`kM`-regular `k`-graphs `H` on `n` vertices with `n → ∞` and `Δ_{k-1}(\overline H) = o(n)`,
and the conclusion is asserted for all sufficiently large `n` (see the conventions on
asymptotic notation in Section 2).  Unwinding these conventions gives the following
equivalent `ε`–`n₀` statements: "`Δ_{k-1}(\overline H) = o(n)`" becomes
"`Δ_{k-1}(\overline H) ≤ ε n`" and, in Lemma 3.2, "`F_i` has `o(n)` cycles of length at least
`k+2`" (uniformly over the rows in question) becomes "`F_i` has at most `ε n` such cycles". -/

/-- **Lemma 3.1.**
Let `b ≥ k+2` and `η > 0` be fixed.  Suppose that there are at least `η M` rows `i` such that
`F_i` has at least `η n` vertices on cycles of length `b`.  Then `H` has a decomposition into
`F_1, …, F_M`.  (Here `H` is `kM`-regular on `n` vertices with
`Δ_{k-1}(\overline H) = o(n)`.) -/
def Lemma_3_1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ b : ℕ, k + 2 ≤ b → ∀ η : ℝ, 0 < η →
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (ι : Type) [Fintype ι], 0 < Fintype.card ι →
      ∀ H : Finset (Finset V), IsKGraph k H → IsRegular H (k * Fintype.card ι) →
        (maxCodegree k (kCompl k H) : ℝ) ≤ ε * (Fintype.card V : ℝ) →
      ∀ F : ι → TightCycleFactor k V,
        η * (Fintype.card ι : ℝ) ≤
          ((univ.filter fun i =>
            η * (Fintype.card V : ℝ) ≤ ((F i).vertsOnLength b : ℝ)).card : ℝ) →
        HasFactorDecomposition H F

/-- **Lemma 3.2.**
Let `η > 0` be fixed.  Suppose that there are at least `η M` rows `i` such that
`h(F_i) ≥ η n` and `F_i` has `o(n)` cycles of length at least `k+2`.  Then `H` has a
decomposition into `F_1, …, F_M`.  (Here `H` is `kM`-regular on `n` vertices with
`Δ_{k-1}(\overline H) = o(n)`.) -/
def Lemma_3_2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ η : ℝ, 0 < η →
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (ι : Type) [Fintype ι], 0 < Fintype.card ι →
      ∀ H : Finset (Finset V), IsKGraph k H → IsRegular H (k * Fintype.card ι) →
        (maxCodegree k (kCompl k H) : ℝ) ≤ ε * (Fintype.card V : ℝ) →
      ∀ F : ι → TightCycleFactor k V,
        η * (Fintype.card ι : ℝ) ≤
          ((univ.filter fun i =>
            η * (Fintype.card V : ℝ) ≤ ((F i).h : ℝ) ∧
            ((F i).numCyclesGE (k + 2) : ℝ) ≤ ε * (Fintype.card V : ℝ)).card : ℝ) →
        HasFactorDecomposition H F

/-! ## A quoted result -/

/-- The theorem of Rödl, Ruciński and Szemerédi [RRS] as quoted in Section 1 and used in the
proof of Corollary 1.3: for every fixed `γ > 0` and all sufficiently large `n`, a minimum
codegree of `(1/2 + γ) n` guarantees a tight Hamilton cycle. -/
def RRS_Theorem : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ γ : ℝ, 0 < γ → ∃ n₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
    ∀ H : Finset (Finset V), IsKGraph k H →
      (1 / 2 + γ) * (Fintype.card V : ℝ) ≤ (minCodegree k H : ℝ) →
      ∃ C : Finset (Finset V), C ⊆ H ∧ IsTightHamiltonCycle k C

end TCF
