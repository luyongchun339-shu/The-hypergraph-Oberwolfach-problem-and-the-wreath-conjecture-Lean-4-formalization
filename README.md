# The-hypergraph-Oberwolfach-problem-and-the-wreath-conjecture-Lean-4-formalization

A [Lean 4](https://lean-lang.org/) / [Mathlib](https://github.com/leanprover-community/mathlib4) formalization of the paper

> Liangdong Fan and Yongchun Lu, *The hypergraph Oberwolfach problem and the wreath conjecture*.

The paper settles the hypergraph Oberwolfach problem for large orders. For every fixed `k ≥ 3` and every sufficiently large `n` such that `n` divides `C(n, k)`, the complete `k`-uniform hypergraph on `n` vertices can be decomposed into any prescribed list of `C(n, k)/n` tight cycle factors whose cycles all have length at least `k + 2`. This confirms a conjecture of Ehard and Joos, and in particular the conjecture of Bailey and Stevens on decompositions into tight Hamilton cycles. The paper also proves the wreath conjecture of Baranyai and Katona for every fixed `k ≥ 3` and all sufficiently large `n`.

## Status

**Lean checks Theorem 1.1, Theorem 1.2 and Corollary 1.3 of the paper, assuming three published theorems which the paper quotes without proof.** Every argument of the paper itself is formalized, including Lemmas 3.1 and 3.2, Lemma 5.1 and the design criterion (Lemma 9.3). The project contains no `sorry` and no axioms of its own.

| Result of the paper | Lean theorem | Assumes |
| --- | --- | --- |
| Theorem 1.1: prescribed lists of factors in the complete `k`-graph, and extension of packings of at most `cn` factors | `TCF.theorem_1_1` | Ehard–Joos, Keevash |
| Theorem 1.2: the general theorem for regular `k`-graphs with minimum codegree at least `(1 - ε)n` | `TCF.theorem_1_2` | Ehard–Joos, Keevash |
| Corollary 1.3: decompositions into wreaths | `TCF.corollary_1_3` | Ehard–Joos, Keevash, Rödl–Ruciński–Szemerédi |
| Tight Hamilton decompositions of the complete `k`-graph for large admissible `n` (Bailey–Stevens) | `TCF.bailey_stevens` | Ehard–Joos, Keevash |
| Proposition 1.4, Proposition 1.5 and the example in the introduction | `TCF.proposition_1_4`, `TCF.proposition_1_5` | nothing |
| Lemma 2.1 (packing) | `TCF.lemma_2_1` | Ehard–Joos |
| Lemma 2.2 (completion) and Lemma 9.3 (design criterion) | `TCF.lemma_2_2`, `TCF.lemma_9_3` | Keevash |
| Lemma 2.3 (exchange), Lemma 2.4 (concentration), Lemma 2.5 (random greedy choice) | `Exchange.lean`, `TCF.lemma_2_4_i`, `TCF.lemma_2_4_ii`, `TCF.lemma_2_4_iii`, `Greedy.lean` | nothing |
| Lemma 3.1 and Lemma 3.2 | `TCF.lemma_3_1`, `TCF.lemma_3_2` | Ehard–Joos, Keevash |
| Lemma 5.1 (the biased filling) | `TCF.Section6.lemma_5_1` | nothing |

The main entry points are in [`TightCycleFactors/Main.lean`](TightCycleFactors/Main.lean). For example,

```lean
theorem TCF.theorem_1_2 : TCF.EhardJoos_Theorem → TCF.Keevash_Theorem → TCF.Theorem_1_2
```

## What is assumed

The three external results enter the proofs as explicit hypotheses. Each of them is a Lean proposition (`def … : Prop`), and a theorem which uses it takes it as an argument. They are not axioms, so they do not appear in the output of `#print axioms`; read the type of a theorem to see what it assumes.

| Lean proposition | Mathematical content | Used for |
| --- | --- | --- |
| [`TCF.EhardJoos_Theorem`](TightCycleFactors/Section9.lean) | Theorem 9.1 of the paper: the special case with vertex testers of Theorem 1.6 in S. Ehard and F. Joos, *Decompositions of quasirandom hypergraphs into hypergraphs of bounded degree*, Trans. Amer. Math. Soc. 375 (2022), 7035–7119 | Lemma 2.1 |
| [`TCF.Keevash_Theorem`](TightCycleFactors/Section9.lean) | Theorem 9.2 of the paper: Theorem 3.1 in P. Keevash, *The existence of designs II*, [arXiv:1802.05900v1](https://arxiv.org/abs/1802.05900v1), on decompositions of labelled complexes into molecules | Lemma 9.3, then Lemma 2.2 |
| [`TCF.RRS_Theorem`](TightCycleFactors/Statements.lean) | V. Rödl, A. Ruciński and E. Szemerédi, *An approximate Dirac-type theorem for k-uniform hypergraphs*, Combinatorica 28 (2008), 229–260: minimum codegree `(1/2 + γ)n` forces a tight Hamilton cycle | Corollary 1.3 only |

**These three statements are trusted, not checked.** The repository does not prove them, and Lean cannot check that their formal statements agree with the published ones. They were written to follow the statements in Section 9 and Section 1 of the paper. Anyone who relies on the main theorems should compare these three definitions with the sources.

## What you need to read to trust the result

The kernel checks the proofs, so only the statements need human review. They are short:

- [`Basic.lean`](TightCycleFactors/Basic.lean) (229 lines): `k`-graphs as `Finset (Finset V)`, degrees and codegrees, tight cycles, tight cycle factors, packings and decompositions, wreaths.
- [`Statements.lean`](TightCycleFactors/Statements.lean) (179 lines): Theorems 1.1 and 1.2, Corollary 1.3, Propositions 1.4 and 1.5, Lemmas 3.1 and 3.2, and the theorem of Rödl, Ruciński and Szemerédi.
- [`Section9.lean`](TightCycleFactors/Section9.lean) (369 lines): typicality, testers, labelled complexes and the two quoted theorems.

The statements of the paper are asymptotic. In Lean, "for all sufficiently large `n`" is an explicit `∃ n₀, ∀ …, n₀ ≤ Fintype.card V → …`, and the order of the quantifiers is the one in the paper. For instance:

```lean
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
```

Here `ι` indexes the list of `M` factors, and `(F i).h` is the number of vertices of `F i` on cycles of length at least `k + 2`.

The statements of the intermediate lemmas (Lemmas 2.1, 2.2, 2.4, 3.1, 3.2, 9.3 and so on) do not need to be trusted: each of them is proved, and only then used.

## Checking it yourself

You need [Git](https://git-scm.com/) and [elan](https://github.com/leanprover/elan). The project is pinned to Lean `v4.37.1` and Mathlib `v4.37.1` by [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

```sh
lake exe cache get      # download the compiled Mathlib
sh scripts/verify.sh    # build, then run the two check scripts
```

[`scripts/verify.sh`](scripts/verify.sh) does three things:

1. `lake --wfail build` compiles all 142 modules and fails on any warning, in particular on any `sorry`.
2. [`scripts/Check.lean`](scripts/Check.lean) checks that the main theorems have exactly the types listed above, and that no declaration of the project depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
3. [`scripts/Audit.lean`](scripts/Audit.lean) prints the axioms of the principal theorems, one by one.

The same checks run on GitHub Actions for every push and pull request ([`.github/workflows/lean.yml`](.github/workflows/lean.yml)).

To inspect a result by hand:

```lean
import TightCycleFactors

#check TCF.theorem_1_1          -- its type shows the hypotheses
#print TCF.Theorem_1_1          -- the statement
#print axioms TCF.theorem_1_1   -- propext, Classical.choice, Quot.sound
```

## Where things are

All Lean files are in [`TightCycleFactors/`](TightCycleFactors) (142 modules, about 41,500 lines).

| Paper | Files |
| --- | --- |
| Definitions, statements, basic facts | `Basic`, `Statements`, `Lemmas`, `Wreath` |
| §1: remarks, the example, consequences | `Section1`, `Section1Example`, `Consequences` |
| §2: statements of the tools and the design framework | `Section2Statements`, `Design` |
| §2: Lemma 2.3 (exchange), Lemma 2.5 (greedy choice) | `Exchange`, `Greedy` |
| §2: Lemma 2.4 (concentration) | `Concentration`, `Marking`, `RandomTests`, with `FinProb`, `FinProbTools` |
| §3: Theorem 1.2 from Lemmas 3.1 and 3.2 | `Section3` |
| §4: proof of Lemma 3.1 | `Section4*` |
| §5, Stages 1–4: grid, units, marked gaps, the design, fillings and masses | `Section5*`, `PermCount`, `StagePlacements`, `StageInternal`, `StageMass`, `StageTotalMass` |
| §6: proof of Lemma 5.1 | `Section6*` |
| §5, Stage 5: exceptional pieces | `StageExc*`, `StageSparse*`, `StageLine*` |
| §5, Stage 6: the integer span condition | `StageSwap`, `StageSlot`, `StageCut`, `StageSpan`, `StageComparison`, `StageCompare*` |
| §5, Stage 7: the random host and the end of the proof of Lemma 3.2 | `StageWeight*`, `StageNomination`, `StagePriority`, `StageThin*`, `StageAdjustment`, `StageRecover*`, `StageFinal` |
| §7: Theorem 1.1 and Corollary 1.3 | `Section7a`, `Section7b` |
| §8: Propositions 1.4 and 1.5 | `Section8a`, `Section8b`, `Section8c` |
| §9: the two quoted theorems | `Section9` |
| §9: Lemma 2.1 from the theorem of Ehard and Joos | `Packing*` |
| §9: Lemma 9.3 from the theorem of Keevash | `K*` |
| §9: Lemma 2.2 from Lemma 9.3 | `Completion*`, `BoundedDifferences` |
| Entry points | `Open` (the tools and Lemmas 3.1, 3.2), `Main` (the main theorems) |

## Relation to the written proof

The Lean theorems have the statements of the paper. The proofs follow the paper section by section, with two kinds of differences.

- Asymptotic notation is unfolded. Each `o(·)`, `Θ(·)`, "with high probability" and "sufficiently large" becomes explicit constants and quantifiers.
- A few arguments are organised differently. Lemma 2.4(iii) is proved with three-valued marks and a symmetry argument, and Stage 7 of Section 5 uses a finite random marking followed by a deterministic selection to reach the exact slot counts.

So Lean certifies the results, not each sentence of the manuscript. The notes in [`docs/`](docs) (in Chinese) describe these points in more detail and record a full local verification run.

## How this was produced

The Lean code was written with the help of large language models (Anthropic's Claude and OpenAI's GPT). Correctness does not depend on them: every proof is checked by the Lean kernel, and the scripts above confirm that nothing is left unproved or assumed apart from the three theorems listed.

## Citation

If you use this formalization, please cite the paper:

```bibtex
@unpublished{FanLu,
  author = {Fan, Liangdong and Lu, Yongchun},
  title  = {Decomposing complete hypergraphs into tight cycle factors},
  note   = {Manuscript}
}
```

## License

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
