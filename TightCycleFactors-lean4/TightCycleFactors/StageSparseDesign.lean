/-
Stage 5 of Fan and Lu. Specialization of the simultaneous sunflower
estimate to the lines of a template system.
-/
module

public import TightCycleFactors.StageSparse
public import TightCycleFactors.Design

@[expose] public section

open Finset
open scoped Classical

namespace TCF.Section5.Sparse
open Design

variable {k : ℕ}

/-- The distinct decoded k-sets along a line. The decoder takes values
in the physical vertex set, which can differ from the type of all classes. -/
noncomputable def decodedLine {T : TemplateSystem k}
    {U V : Type} [Fintype U] [DecidableEq U] [DecidableEq V] (cl : U → T.Cls)
    (d : T.CEdge U → Finset V) (s : Finset U) (κ : T.Cls) (c : T.Col) :=
  (univ.filter fun f => f ∈ T.line cl s κ c).image d

abbrev LineIndex (T : TemplateSystem k) (U : Type) [Fintype U] :=
  ↥(powersetCard (k-1) (univ : Finset U)) × T.Cls × {c : T.Col // T.aux c = false}

lemma line_index_card (T : TemplateSystem k) (U : Type) [Fintype U] {n : ℕ}
    (hu : Fintype.card U ≤ n^2) (hκ : Fintype.card T.Cls ≤ n)
    (hc : Fintype.card T.Col ≤ n) :
    Fintype.card (LineIndex T U) ≤ n ^ (2*(k-1)+2) := by
  have hcol : Fintype.card {c : T.Col // T.aux c = false} ≤ n :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hc
  unfold LineIndex
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
    card_powersetCard, card_univ, pow_add, pow_mul]
  apply Nat.mul_le_mul ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hu _))
  rw [sq]
  exact Nat.mul_le_mul hκ hcol

/-- It suffices to check the geometric description of the decoded lines:
the number of lines and the choice of a single relabelling are automatic.
`C` bounds the ratio of all design vertices to physical vertices. -/
theorem sparse_design (T : TemplateSystem k) (hk : 1 ≤ k) (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V →
    ∀ (A : Finset V), 2 * A.card ≤ Fintype.card V →
    ∀ (H : Finset (Finset V)), (maxCodegree k (kCompl k H) : ℝ) ≤ η * Fintype.card V →
    ∀ (U : Type) [Fintype U] [DecidableEq U] (cl : U → T.Cls) (d : T.CEdge U → Finset V),
      Fintype.card U ≤ C * Fintype.card V →
      (∀ (s : Finset U) (κ : T.Cls) (c : T.Col), s.card = k-1 → T.aux c = false →
        ∃ L : Line k V, L.members = decodedLine cl d s κ c ∧
          (L.core.card = k-1 ∨ L.InAnchors A)) →
      ∃ σ : Equiv.Perm V, ∀ (s : Finset U) (κ : T.Cls) (c : T.Col),
        s.card = k-1 → T.aux c = false →
        (((decodedLine cl d s κ c).filter fun e => e.map σ.toEmbedding ∉ H).card : ℝ) ≤
          ε * Fintype.card V := by
  obtain ⟨η, hη, N, h⟩ := sparse_host hk (2*(k-1)+2) hε
  refine ⟨η, hη, N + C + Fintype.card T.Cls + Fintype.card T.Col, ?_⟩
  intro V _ _ hn A ha H hΔ U _ _ cl d hu hL
  have hidx : Fintype.card (LineIndex T U) ≤ Fintype.card V ^ (2*(k-1)+2) := by
    apply line_index_card _ _ _ (by omega) (by omega)
    rw [sq]
    exact hu.trans (Nat.mul_le_mul_right _ (by omega))
  have hfamily (i : LineIndex T U) :
      ∃ L : Line k V, L.members = decodedLine cl d i.1.val i.2.1 i.2.2.val ∧
        (L.core.card = k-1 ∨ L.InAnchors A) :=
    hL _ _ _ (mem_powersetCard.mp i.1.property).2 i.2.2.property
  choose L hm hc using hfamily
  obtain ⟨σ, hσ⟩ := h V (by omega) A ha H hΔ _ L hidx hc
  refine ⟨σ, ?_⟩
  intro s κ c hs hc
  let i : LineIndex T U :=
    (⟨s, mem_powersetCard.mpr ⟨subset_univ _, hs⟩⟩, κ, ⟨c, hc⟩)
  have hi := hσ i
  rw [hm i] at hi
  exact hi

end TCF.Section5.Sparse
