/-
Run after lake build. Fail if a declaration in the imported project modules
depends on anything beyond the three usual foundational axioms.
The explicit hypotheses of the paper are tested separately below.
-/
import TightCycleFactors
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean TCF

example : Lemma_2_4_i := lemma_2_4_i
example : Lemma_2_4_ii := lemma_2_4_ii
example : Lemma_2_4_iii := lemma_2_4_iii
example : Proposition_1_4 := proposition_1_4
example : Proposition_1_5 := proposition_1_5
example : EhardJoos_Theorem → Lemma_2_1 := lemma_2_1
example : Keevash_Theorem → Design.Lemma_9_3 := lemma_9_3
example : Keevash_Theorem → Design.Lemma_2_2 := lemma_2_2
example : EhardJoos_Theorem → Keevash_Theorem → Lemma_3_1 := lemma_3_1
example : EhardJoos_Theorem → Keevash_Theorem → Lemma_3_2 := lemma_3_2
example : EhardJoos_Theorem → Keevash_Theorem → Theorem_1_2 := theorem_1_2
example : EhardJoos_Theorem → Keevash_Theorem → Theorem_1_1 := theorem_1_1
example : EhardJoos_Theorem → Keevash_Theorem → RRS_Theorem → Corollary_1_3 :=
  corollary_1_3

example : EhardJoos_Theorem → Keevash_Theorem →
    ∀ k : ℕ, 3 ≤ k → ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V → Admissible k (Fintype.card V) →
      HasTightHamiltonDecomposition k (completeKGraph k V) := bailey_stevens

run_cmd do
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  let mut files : Nat := 0
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let env ← getEnv
  for modName in env.header.moduleNames, modData in env.header.moduleData do
    if (`TightCycleFactors).isPrefixOf modName then
      files := files + 1
      for name in modData.constNames do
        let some info := env.find? name | continue
        total := total + 1
        if info.isTheorem then thms := thms + 1
        for ax in ← collectAxioms name do
          unless permitted.contains ax do
            throwError "{name} depends on unapproved axiom {ax}"
  if thms == 0 then throwError "No TCF theorems found"
  logInfo m!"Checked {files} modules and {total} declarations ({thms} theorem declarations, including generated ones)."

#check lemma_9_3
#check lemma_3_2
#check theorem_1_2
#check theorem_1_1
#check corollary_1_3
