/-
Section 5, Stage 5 of Fan and Lu. Sparse host placement for simultaneous
sunflower families, including lines varying in physical classes.
-/
module

public import TightCycleFactors.StageSparseEvents

@[expose] public section

set_option linter.unusedSectionVars false
open Finset
open scoped Classical

namespace TCF.Section5.Sparse
open Greedy

/-- A family of distinct k-sets with common core and nonempty disjoint petals.
Empty families are allowed as well. -/
structure Line (k : ℕ) (V : Type) [DecidableEq V] where
  members : Finset (Finset V)
  core : Finset V
  core_lt : core.card < k
  uniform : IsKGraph k members
  common : ∀ e ∈ members, core ⊆ e
  petals : ∀ e ∈ members, ∀ g ∈ members, e ≠ g → Disjoint (e \ core) (g \ core)

variable {V : Type} [Fintype V] [DecidableEq V] {k D : ℕ}

namespace Line
noncomputable section

def InAnchors (S : Line k V) (A : Finset V) : Prop :=
  ∀ e ∈ S.members, e \ S.core ⊆ A

lemma card_le (S : Line k V) : S.members.card ≤ Fintype.card V := by
  have h : (S.members : Set _).PairwiseDisjoint (fun e => e \ S.core) :=
    fun e he g hg => S.petals e he g hg
  apply le_trans _ (card_le_univ (S.members.biUnion fun e => e \ S.core))
  rw [card_biUnion h]
  calc
    _ = ∑ _e ∈ S.members, 1 := by simp
    _ ≤ _ := sum_le_sum fun e he => by
      rw [card_sdiff_of_subset (S.common e he), S.uniform e he]
      have := S.core_lt
      omega

/-- When the core has size k-1 every permutation works. -/
lemma physical (S : Line k V) (h : S.core.card = k-1)
    (σ : Equiv.Perm V) (B : Finset (Finset V)) :
    (S.members.filter fun e => e.map σ.toEmbedding ∈ B).card ≤ maxCodegree k B := by
  apply le_trans _ (degree_le_maxCodegree B (show (S.core.map σ.toEmbedding).card =
      k-1 by rw [card_map, h]))
  apply card_le_card_of_injOn (Finset.map σ.toEmbedding)
  · intro e he
    obtain ⟨he, hm⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hm, map_subset_map.mpr (S.common _ he)⟩
  · exact (Finset.map_injective _).injOn

def anchor (A : Finset V) (i : Fin A.card) := (A.equivFin.symm i).val

lemma anchor_inj (A : Finset V) : Function.Injective (anchor A) :=
  Subtype.val_injective.comp A.equivFin.symm.injective

def vars (S : Line k V) (A e : Finset V) : Finset (Fin A.card) :=
  univ.filter fun i => anchor A i ∈ e \ S.core

lemma image_vars (S : Line k V) {A : Finset V} (hs : S.InAnchors A)
    (e : S.members) : (S.vars A e).image (anchor A) = e.val \ S.core := by
  ext v
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2
  · intro h
    let i := A.equivFin ⟨v, hs _ e.property h⟩
    have he : anchor A i = v := by simp [anchor, i]
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, he.symm ▸ h⟩, he⟩

lemma vars_card (S : Line k V) {A : Finset V} (hs : S.InAnchors A)
    (e : S.members) : S.core.card + (S.vars A e).card = k := by
  rw [← card_image_of_injective _ (anchor_inj A), S.image_vars hs e,
    card_sdiff_of_subset (S.common _ e.property), S.uniform _ e.property]
  have := S.core_lt
  omega

lemma vars_disjoint (S : Line k V) (A : Finset V) (v : Fin A.card) :
    (univ.filter fun e : S.members => v ∈ S.vars A e).card ≤ k := by
  apply le_trans _ (by have := S.core_lt; omega : 1 ≤ k)
  apply card_le_one.mpr
  intro e he g hg
  apply Subtype.ext
  by_contra hn
  exact disjoint_left.mp (S.petals _ e.property _ g.property hn)
    (mem_filter.mp (mem_filter.mp he).2).2 (mem_filter.mp (mem_filter.mp hg).2).2

abbrev CoreImage (S : Line k V) := ↥(powersetCard S.core.card (univ : Finset V))

lemma card_coreImage (S : Line k V) (hn : 0 < Fintype.card V) :
    Fintype.card S.CoreImage ≤ Fintype.card V ^ k := by
  unfold CoreImage
  rw [Fintype.card_coe, card_powersetCard, card_univ]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hn S.core_lt.le)

/-- One event per petal for each candidate image of the core. -/
def test (S : Line k V) (A : Finset V) (B : Finset (Finset V))
    (C : S.CoreImage) (e : S.members) : GEvent A.card V :=
  petalEvent B C.val (S.vars A e)

lemma test_sum (S : Line k V) {A : Finset V} (hs : S.InAnchors A)
    {B : Finset (Finset V)} (hB : IsKGraph k B) (C : S.CoreImage)
    (hn : 0 < Fintype.card V) :
    (∑ e, ((S.test A B C e).asg.card : ℝ) *
      (3 / (Fintype.card V : ℝ)) ^ (S.test A B C e).vars.card) ≤
      3^k * (maxCodegree k B : ℝ) := by
  let r := 3^k * (maxCodegree k B : ℝ) / Fintype.card V
  apply le_trans (b := ∑ _e : S.members, r)
  · apply sum_le_sum
    intro e _
    have hd := S.vars_card hs e
    have hp : (S.vars A e).Nonempty := card_pos.mp (by have := S.core_lt; omega)
    exact event_weight hB hn hp (by rw [(mem_powersetCard.mp C.property).2]; exact hd)
  · rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr S.card_le)
      (by unfold r; positivity : 0 ≤ r))
    unfold r
    rw [mul_div_cancel₀ _ (by positivity : (Fintype.card V : ℝ) ≠ 0)]

def permCore (S : Line k V) (σ : Equiv.Perm V) : S.CoreImage :=
  ⟨S.core.map σ.toEmbedding, mem_powersetCard.mpr ⟨subset_univ _, card_map _⟩⟩

/-- Given the final image of the core, each forbidden edge is counted by
the corresponding event on its petal. -/
lemma transfer (S : Line k V) {A : Finset V} (hs : S.InAnchors A)
    (B : Finset (Finset V)) (x : Fin A.card → V) (σ : Equiv.Perm V)
    (hσ : ∀ i, σ (anchor A i) = x i) :
    (S.members.filter fun e => e.map σ.toEmbedding ∈ B).card ≤
      (univ.filter fun e : S.members => (S.test A B (S.permCore σ) e).Occurs x).card := by
  let F := univ.filter fun e : S.members => (S.test A B (S.permCore σ) e).Occurs x
  apply le_trans _ (show (F.image Subtype.val).card ≤ F.card from card_image_le)
  apply card_le_card
  intro e he
  obtain ⟨he, heB⟩ := mem_filter.mp he
  let g : S.members := ⟨e, he⟩
  let P := S.vars A g
  have heq : univ.image (fun i : ↥P => x i.val) = (e \ S.core).map σ.toEmbedding := by
    rw [← show P.image (anchor A) = e \ S.core from S.image_vars hs g,
      map_eq_image, image_image]
    ext v
    simp [Function.comp_def, Subtype.exists, hσ]
  have hmem : (S.test A B (S.permCore σ) g).Occurs x := by
    change (fun i : ↥P => x i.val) ∈
      univ.filter (fun z : ↥P → V => S.core.map σ.toEmbedding ∪ univ.image z ∈ B)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [heq, ← map_union, union_sdiff_of_subset (S.common e he)]
    exact heB
  exact mem_image.mpr ⟨g, (FinProb.mem_filter' _).mpr ⟨mem_univ _, hmem⟩, rfl⟩

end
end Line

/-- Relabel the vertices so that each of polynomially many lines has few
members in a given forbidden graph. On lines with petals of size greater
than one, every moving vertex must be one of the anchors. The core may
contain arbitrary vertices, including anchors. -/
theorem sparse_forbidden (hk : 1 ≤ k) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V →
    ∀ (A : Finset V), 2 * A.card ≤ Fintype.card V →
    ∀ (B : Finset (Finset V)), IsKGraph k B →
      (maxCodegree k B : ℝ) ≤ η * Fintype.card V →
    ∀ (I : Type) [Fintype I] (L : I → Line k V),
      Fintype.card I ≤ Fintype.card V ^ D →
      (∀ i, (L i).core.card = k-1 ∨ (L i).InAnchors A) →
      ∃ σ : Equiv.Perm V, ∀ i,
        (((L i).members.filter fun e => e.map σ.toEmbedding ∈ B).card : ℝ) ≤
          ε * Fintype.card V := by
  obtain ⟨δ, hδ, n₀, hgreedy⟩ := greedy_many hk (D+k) hε
  let η := min ε (δ / 3^k)
  refine ⟨η, by unfold η; positivity, max 1 n₀, ?_⟩
  intro V _ _ hn A ha B hB hΔ I _ L hI hL
  let n := Fintype.card V
  have hn' : 0 < n := (le_max_left _ _).trans hn
  let J := {i : I // (L i).core.card ≠ k-1}
  let S : J → Line k V := fun i => L i.val
  have hs : ∀ i : J, (S i).InAnchors A :=
    fun i => (hL i.val).resolve_left i.property
  let F := Σ i : J, (S i).CoreImage
  let events := fun (j : F) => (S j.1).test A B j.2
  have hF : Fintype.card F ≤ n ^ (D+k) := by
    have hJ : Fintype.card J ≤ n ^ D :=
      (Fintype.card_le_of_injective (fun i : J => i.val) Subtype.val_injective).trans hI
    unfold F
    rw [Fintype.card_sigma, pow_add]
    apply le_trans (sum_le_sum (fun i _ => (S i).card_coreImage hn'))
    rw [sum_const, card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hJ
  have hsize (j : F) (e : (S j.1).members) : (events j e).vars.card ≤ k := by
    change ((S j.1).vars A e).card ≤ k
    have := (S j.1).vars_card (hs j.1) e
    omega
  have hocc (j : F) (v : Fin A.card) :
      (univ.filter fun e => v ∈ (events j e).vars).card ≤ k :=
    (S j.1).vars_disjoint A v
  have hw (j : F) :
      (∑ e, ((events j e).asg.card : ℝ) * (3 / (n:ℝ)) ^ (events j e).vars.card) ≤ δ * n := by
    apply le_trans ((S j.1).test_sum (hs j.1) hB j.2 hn')
    have hη : 3^k * η ≤ δ := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : (0:ℝ) < 3^k)).mp (min_le_right _ _)
    apply le_trans (mul_le_mul_of_nonneg_left hΔ (by positivity : (0:ℝ) ≤ 3^k))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _)
  obtain ⟨x, hx, hg⟩ := hgreedy n ((le_max_right _ _).trans hn) V A.card available
    (available_size ha) F (fun j => ↥(S j.1).members) events hF hsize hocc hw
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Line.anchor A) x (Line.anchor_inj A)
    (injective_of_positive hx)
  refine ⟨σ, ?_⟩
  intro i
  by_cases h : (L i).core.card = k-1
  · exact (Nat.cast_le.mpr ((L i).physical h σ B)).trans (hΔ.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
  · let j : J := ⟨i, h⟩
    let a : F := ⟨j, (S j).permCore σ⟩
    apply le_trans (Nat.cast_le.mpr ((S j).transfer (hs j) B x σ hσ))
    exact (hg a).le

/-- Equation `eq-sparseH` of Stage 5, in its sunflower formulation. -/
theorem sparse_host (hk : 1 ≤ k) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V →
    ∀ (A : Finset V), 2 * A.card ≤ Fintype.card V →
    ∀ (H : Finset (Finset V)), (maxCodegree k (kCompl k H) : ℝ) ≤ η * Fintype.card V →
    ∀ (I : Type) [Fintype I] (L : I → Line k V),
      Fintype.card I ≤ Fintype.card V ^ D →
      (∀ i, (L i).core.card = k-1 ∨ (L i).InAnchors A) →
      ∃ σ : Equiv.Perm V, ∀ i,
        (((L i).members.filter fun e => e.map σ.toEmbedding ∉ H).card : ℝ) ≤
          ε * Fintype.card V := by
  obtain ⟨η, hη, n₀, h⟩ := sparse_forbidden hk D hε
  refine ⟨η,hη,n₀,?_⟩
  intro V _ _ hn A ha H hΔ I _ L hI hL
  have hB : IsKGraph k (kCompl k H) :=
    (isKGraph_completeKGraph (V := V) k).mono sdiff_subset
  obtain ⟨σ, hσ⟩ := h V hn A ha _ hB hΔ I L hI hL
  refine ⟨σ, fun i => le_trans ?_ (hσ i)⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  obtain ⟨he, hm⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he, mem_sdiff.mpr
    ⟨mem_completeKGraph.mpr (by rw [card_map, (L i).uniform _ he]), hm⟩⟩

end TCF.Section5.Sparse
