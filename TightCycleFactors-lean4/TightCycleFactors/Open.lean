/-
Proofs of the Section 2 tools and both branches of Section 3.
The quoted Section 9 theorems are explicit arguments.
-/
module

public import TightCycleFactors.Statements
public import TightCycleFactors.Section4Proof
public import TightCycleFactors.Concentration
public import TightCycleFactors.RandomTests
public import TightCycleFactors.Packing
public import TightCycleFactors.CompletionProof
public import TightCycleFactors.KProof
public import TightCycleFactors.StageFinal

@[expose] public section

namespace TCF

/-- **Lemma 2.4(iii)**, for all polynomially many rows. -/
theorem lemma_2_4_iii : Lemma_2_4_iii :=
  lemma_2_4_iii_of_i lemma_2_4_i

/-- **Lemma 2.1**, assuming the Ehard–Joos theorem quoted in §9. -/
theorem lemma_2_1 (hEJ : EhardJoos_Theorem) : Lemma_2_1 :=
  Packing.lemma_2_1_of_tools hEJ lemma_2_4_i

/-- **Lemma 2.2**, using the labelled-complex theorem of Keevash. -/
theorem lemma_2_2 (hK : Keevash_Theorem) : Design.Lemma_2_2 :=
  lemma_2_2_of_lemma_9_3 (lemma_9_3 hK)

/-- **Lemma 3.1**, the branch with a frequently occurring cycle length. -/
theorem lemma_3_1 (hEJ : EhardJoos_Theorem) (hK : Keevash_Theorem) : Lemma_3_1 :=
  Section4.lemma_3_1_of_tools (lemma_2_1 hEJ) (lemma_2_2 hK) lemma_2_4_i lemma_2_4_iii

/-- **Lemma 3.2**, the branch with a linear number of vertices in long cycles. -/
theorem lemma_3_2 (hEJ : EhardJoos_Theorem) (hK : Keevash_Theorem) : Lemma_3_2 :=
  Section5.lemma_3_2_of_tools (lemma_2_1 hEJ) (lemma_2_2 hK)

end TCF
