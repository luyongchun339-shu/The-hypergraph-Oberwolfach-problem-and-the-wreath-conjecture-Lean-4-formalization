/-
Fan and Lu, Decomposing complete hypergraphs into tight cycle factors.
Conditional main theorems. Every unproved input is a visible argument.
See scripts/Audit.lean for the types and kernel dependencies.
-/
module

public import TightCycleFactors.Section1
public import TightCycleFactors.Section1Example
public import TightCycleFactors.Exchange
public import TightCycleFactors.Greedy
public import TightCycleFactors.Section3
public import TightCycleFactors.Section7a
public import TightCycleFactors.Section7b
public import TightCycleFactors.Section8a
public import TightCycleFactors.Section8b
public import TightCycleFactors.Section8c
public import TightCycleFactors.Consequences
public import TightCycleFactors.Open

@[expose] public section

namespace TCF

/-- **Theorem 1.2**, assuming the two quoted theorems of Section 9. -/
theorem theorem_1_2 (hEJ : EhardJoos_Theorem) (hK : Keevash_Theorem) : Theorem_1_2 :=
  theorem_1_2_of_lemmas (lemma_3_1 hEJ hK) (lemma_3_2 hEJ hK)

/-- **Theorem 1.1**, with the same two inputs. -/
theorem theorem_1_1 (hEJ : EhardJoos_Theorem) (hK : Keevash_Theorem) : Theorem_1_1 :=
  theorem_1_1_of_theorem_1_2 (theorem_1_2 hEJ hK)

/-- **Corollary 1.3** additionally uses the Hamilton cycle theorem of RRS. -/
theorem corollary_1_3 (hEJ : EhardJoos_Theorem) (hK : Keevash_Theorem)
    (hRRS : RRS_Theorem) : Corollary_1_3 :=
  corollary_1_3_of_theorem_1_2 (theorem_1_2 hEJ hK) hRRS

/-- Conditional Bailey–Stevens consequence for sufficiently large admissible orders. -/
theorem bailey_stevens (hEJ : EhardJoos_Theorem) (hK : Keevash_Theorem) :
    ∀ k : ℕ, 3 ≤ k → ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V → Admissible k (Fintype.card V) →
      HasTightHamiltonDecomposition k (completeKGraph k V) :=
  bailey_stevens_of_theorem_1_1 (theorem_1_1 hEJ hK)

end TCF
