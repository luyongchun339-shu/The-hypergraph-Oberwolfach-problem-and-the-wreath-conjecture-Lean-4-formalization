# Decomposing complete hypergraphs into tight cycle factors

Lean 4 formalization of the paper by **Liangdong Fan and Yongchun Lu**. [中文核验说明](docs/verification.zh-CN.md) · [Local build and audit](docs/verification.log)

Lean proves **Theorems 1.1 and 1.2 assuming the two external results quoted in Section 9**. Corollary 1.3 also uses the Hamilton cycle theorem of Rödl, Ruciński and Szemerédi. The proofs of Lemmas 3.2 and 9.3 are included. There are no proof placeholders or project-specific axioms.

## What is assumed

The following names denote Lean propositions. The cited theorems enter the proofs as explicit arguments. This repository does not prove these external results or mechanically verify the translation of their published statements into Lean.

| Formal hypothesis | Source and scope | Where used |
| --- | --- | --- |
| [`TCF.EhardJoos_Theorem`](TightCycleFactors/Section9.lean#L111) | The paper's Theorem 9.1, the vertex-tester case of [Ehard and Joos, Theorem 1.6](https://arxiv.org/pdf/2011.05359#page=5) | Packing lemma 2.1 |
| [`TCF.Keevash_Theorem`](TightCycleFactors/Section9.lean#L347) | The paper's Theorem 9.2 on labelled complexes, from [Keevash, *The existence of designs II*, Theorem 3.1](https://arxiv.org/pdf/1802.05900v1#page=18) | Design criterion 9.3, then completion lemma 2.2 |
| [`TCF.RRS_Theorem`](TightCycleFactors/Statements.lean#L172) | [Rödl, Ruciński and Szemerédi, *An approximate Dirac-type theorem for k-uniform hypergraphs*](https://rucinski.home.amu.edu.pl/papers/84.pdf#page=1) | Corollary 1.3 only |

For example, the type of `TCF.theorem_1_2` in [Main.lean](TightCycleFactors/Main.lean) is

```lean
TCF.EhardJoos_Theorem → TCF.Keevash_Theorem → TCF.Theorem_1_2
```

The conclusion quantifies over fixed `k ≥ 3` and `0 < β ≤ 1`. For all sufficiently large orders it gives the prescribed decomposition of a regular hypergraph under the minimum codegree and long-cycle mass conditions. See [Statements.lean](TightCycleFactors/Statements.lean) for the full quantifiers and [Basic.lean](TightCycleFactors/Basic.lean) for the definitions.

## Proof guide

| Paper | Lean proof |
| --- | --- |
| Introduction example and Propositions 1.4, 1.5 | [Example](TightCycleFactors/Section1Example.lean), [1.4](TightCycleFactors/Section8c.lean), [1.5](TightCycleFactors/Section8b.lean) are independent of all three inputs. |
| Lemmas 2.1 and 2.2 | [Packing](TightCycleFactors/Packing.lean) uses Theorem 9.1 and concentration. [Completion](TightCycleFactors/CompletionProof.lean) uses the [design criterion](TightCycleFactors/KProof.lean) proved from Theorem 9.2. |
| Lemmas 2.3–2.5 | [Exchange](TightCycleFactors/Exchange.lean), [concentration](TightCycleFactors/Concentration.lean), [random sets](TightCycleFactors/RandomTests.lean) and [greedy choice](TightCycleFactors/Greedy.lean) are proved internally. |
| Lemmas 3.1 and 3.2 | [Frequent lengths](TightCycleFactors/Section4Proof.lean) and [long cycles](TightCycleFactors/StageFinal.lean) use the Section 2 tools. [Open.lean](TightCycleFactors/Open.lean) supplies these tools. |
| Theorem 1.2 | [Section 3](TightCycleFactors/Section3.lean) combines the two branches. |
| Theorem 1.1, Corollary 1.3 and consequences | [Lists and extensions](TightCycleFactors/Section7a.lean), [wreaths](TightCycleFactors/Section7b.lean), [special cases](TightCycleFactors/Consequences.lean) and [main entry points](TightCycleFactors/Main.lean). |

Some arguments differ from the manuscript. Lemma 2.4(iii) uses three-valued marks and permutation symmetry. In Stage 7 of Section 5, [finite random marking](TightCycleFactors/StageThinLaw.lean) and [deterministic selection](TightCycleFactors/StageThinRound.lean) give the exact slot counts. The [joint event](TightCycleFactors/StageThinFamily.lean) controls line errors and guarantees packing and robust completion on the same outcome. These choices preserve the statements of the lemmas.

## Reproduce the verification

Install Git and [Elan](https://github.com/leanprover/elan), then run these commands in the repository root. Keep the supplied [manifest](lake-manifest.json) for Lean **4.37.1** and Mathlib **v4.37.1**.

```sh
lake exe cache get TightCycleFactors
sh scripts/verify.sh
```

The first command obtains the Mathlib cache for the imports. The [verification script](scripts/verify.sh) builds with warnings treated as errors, [type-checks the principal signatures and audits axiom dependencies](scripts/Check.lean), then [prints selected dependencies](scripts/Audit.lean). [GitHub Actions](.github/workflows/lean.yml) runs these checks on pushes and pull requests.

The only permitted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. **Explicit theorem parameters do not appear in `#print axioms`.** Inspect both the signature and the definitions it refers to.

```lean
import TightCycleFactors

#check TCF.lemma_9_3
#check TCF.lemma_3_2
#check TCF.theorem_1_2
#check TCF.corollary_1_3
#print TCF.Theorem_1_2
#print axioms TCF.theorem_1_2
```

For an additional kernel replay of the compiled project declarations, run this after the build. All 142 modules passed in the recorded local run. This step uses Lean's own kernel and is separate from the CI checks.

```sh
LEAN_NUM_THREADS=2 lake env leanchecker --verbose TightCycleFactors
```

The [original v7 notes](docs/v7-notes.zh-CN.md) are retained as a historical index. Current verification results are recorded in the [verification notes](docs/verification.zh-CN.md).
