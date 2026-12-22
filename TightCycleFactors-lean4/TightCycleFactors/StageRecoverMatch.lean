/- Matching placements by their auxiliary edge incidences in Stage 7. -/
module

public import TightCycleFactors.StageComparison

@[expose] public section
noncomputable section

open Finset Classical

namespace TCF.Section5.Recover

set_option linter.unusedSectionVars false

/-- A word carries a gap identifier. A simplex carries no gap identifier.
The row and identifier determine the required length. -/
structure Piece (R Z V : Type*) (L : Option Z → ℕ) where
  key : R × Option Z
  word : Fin (L key.2) → V
  inj : Function.Injective word

namespace Piece

variable {R Z V : Type*} {L : Option Z → ℕ}

/-- Transport all letters of a piece by the permutation of its row. -/
def move (p : Piece R Z V L) (σ : R → Equiv.Perm V) : Piece R Z V L :=
  ⟨p.key, σ p.key.1 ∘ p.word, (σ p.key.1).injective.comp p.inj⟩

variable [Fintype V] [DecidableEq V] [Fintype Z]
  {I I' : Type*} [Fintype I] [Fintype I']

/-- The X-edge of row r and vertex v belongs to this piece. -/
def uses (p : Piece R Z V L) (r : R) (v : V) : Prop :=
  p.key.1 = r ∧ v ∈ univ.image p.word

/-- In a fixed row, count the X-edges first by vertex and then by piece. -/
theorem letter_count (p : I → Piece R Z V L) (r : R) :
    ∑ v, (univ.filter fun i => (p i).uses r v).card =
      ∑ z, (univ.filter fun i => (p i).key = (r, z)).card * L z := by
  simp only [card_filter, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset (Option Z)))]
  apply sum_congr rfl
  intro i _
  by_cases hr : (p i).key.1 = r
  · have he : ∀ z, (p i).key = (r,z) ↔ (p i).key.2 = z := by
      intro z
      rw [Prod.ext_iff]
      exact and_iff_right hr
    simp only [uses, hr, true_and, he]
    rw [sum_ite_eq, ite_eq_left (mem_univ _), ← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [show (univ.filter fun v => v ∈ univ.image (p i).word) = univ.image (p i).word by ext; simp,
      card_image_of_injective _ (p i).inj, card_univ, Fintype.card_fin]
  · have hn : ∀ z, (p i).key ≠ (r,z) := fun _ h => hr (congrArg Prod.fst h)
    simp [uses, hr, hn]

/-- S-edges already prescribe all words. The remaining X-count prescribes
the number of simplices because they all have the same positive length. -/
theorem match_keys (p : I → Piece R Z V L) (q : I' → Piece R Z V L)
    (hl : 0 < L none)
    (hs : ∀ r z, (univ.filter fun i => (p i).key = (r, some z)).card =
      (univ.filter fun i => (q i).key = (r, some z)).card)
    (hx : ∀ r v, (univ.filter fun i => (p i).uses r v).card =
      (univ.filter fun i => (q i).uses r v).card) :
    ∃ e : I ≃ I', ∀ i, (q (e i)).key = (p i).key := by
  have hc : ∀ c, Fintype.card {i // (p i).key = c} = Fintype.card {i // (q i).key = c} := by
    rintro ⟨r,z⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    cases z with
    | some z => exact hs r z
    | none =>
      have ht := sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => hx r v)
      rw [letter_count, letter_count, Fintype.sum_option, Fintype.sum_option] at ht
      simp_rw [hs] at ht
      exact Nat.eq_of_mul_eq_mul_right hl (Nat.add_right_cancel ht)
  let b := fun c => Fintype.equivOfCardEq (hc c)
  exact ⟨Equiv.ofFiberEquiv b, Equiv.ofFiberEquiv_map b⟩

/-- Once pieces have been paired, write both sequences using the same index type. -/
private lemma common_letters (p q : Piece R Z V L) (he : q.key = p.key) :
    ∃ w : Fin (L p.key.2) → V, ∃ h : Function.Injective w, q = ⟨p.key, w, h⟩ := by
  obtain ⟨a, w, h⟩ := p
  obtain ⟨b, y, h'⟩ := q
  change b = a at he
  subst b
  exact ⟨y, h', rfl⟩

private lemma letter_unique (p : I → Piece R Z V L) (r : R) (v : V)
    (hc : (univ.filter fun i => (p i).uses r v).card ≤ 1)
    {i j : I} (hi : (p i).key.1 = r) (hj : (p j).key.1 = r)
    (a : Fin (L (p i).key.2)) (b : Fin (L (p j).key.2))
    (ha : (p i).word a = v) (hb : (p j).word b = v) : i = j :=
  card_le_one.mp hc i (mem_filter.mpr ⟨mem_univ _, hi, mem_image.mpr ⟨a, mem_univ _, ha⟩⟩)
    j (mem_filter.mpr ⟨mem_univ _, hj, mem_image.mpr ⟨b, mem_univ _, hb⟩⟩)

private lemma build_perm (p : I → Piece R Z V L)
    (w : ∀ i, Fin (L (p i).key.2) → V)
    (occ : V → Prop) (r : R)
    (hp : ∀ v, (univ.filter fun i => (p i).uses r v).card = if occ v then 1 else 0)
    (hq : ∀ v, (univ.filter fun i => (p i).key.1 = r ∧ v ∈ univ.image (w i)).card =
      if occ v then 1 else 0) :
    ∃ σ : Equiv.Perm V, (∀ i, (p i).key.1 = r → ∀ a, σ ((p i).word a) = w i a) ∧
      ∀ v, ¬ occ v → σ v = v := by
  have hp' (v) : (univ.filter fun i => (p i).uses r v).card ≤ 1 := by
    rw [hp]; split <;> omega
  have hvp (v) : occ v ↔ ∃ i, (p i).key.1 = r ∧ ∃ a, (p i).word a = v := by
    have he := card_pos (s := univ.filter fun i => (p i).uses r v)
    rw [hp] at he
    by_cases h : occ v <;> simpa [h, Finset.Nonempty, uses, mem_image] using he
  have hvq (v) : occ v ↔ ∃ i, (p i).key.1 = r ∧ ∃ a, w i a = v := by
    have he := card_pos (s := univ.filter fun i => (p i).key.1 = r ∧ v ∈ univ.image (w i))
    rw [hq] at he
    by_cases h : occ v <;> simpa [h, Finset.Nonempty, mem_image] using he
  have hex (v : V) : ∃ v', (¬ occ v → v' = v) ∧
      ∀ i, (p i).key.1 = r → ∀ a, (p i).word a = v → v' = w i a := by
    by_cases hv : occ v
    · obtain ⟨i, hi, a, ha⟩ := (hvp v).mp hv
      refine ⟨w i a, fun hn => (hn hv).elim, ?_⟩
      intro j hj b hb
      obtain rfl := letter_unique p r v (hp' v) hi hj a b ha hb
      exact congrArg (w i) ((p i).inj (ha.trans hb.symm))
    · exact ⟨v, fun _ => rfl, fun i hi a ha => (hv ((hvp v).mpr ⟨i, hi, a, ha⟩)).elim⟩
  choose f hf hmap using hex
  have hs : Function.Surjective f := by
    intro v
    by_cases hv : occ v
    · obtain ⟨i, hi, a, rfl⟩ := (hvq v).mp hv
      exact ⟨_, hmap _ i hi a rfl⟩
    · exact ⟨_, hf v hv⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs, hs⟩,
    fun i hi a => hmap _ i hi a rfl, hf⟩

/-- Match a family with the design decomposition and read off the row
permutations. They fix every vertex not represented by an X-edge. -/
theorem match_pieces (p : I → Piece R Z V L) (q : I' → Piece R Z V L)
    (hl : 0 < L none) (occ : R → V → Prop)
    (hs : ∀ r z, (univ.filter fun i => (p i).key = (r, some z)).card =
      (univ.filter fun i => (q i).key = (r, some z)).card)
    (hp : ∀ r v, (univ.filter fun i => (p i).uses r v).card = if occ r v then 1 else 0)
    (hq : ∀ r v, (univ.filter fun i => (q i).uses r v).card = if occ r v then 1 else 0) :
    ∃ (e : I ≃ I') (σ : R → Equiv.Perm V), (∀ i, (p i).move σ = q (e i)) ∧
      ∀ r v, ¬ occ r v → σ r v = v := by
  obtain ⟨e, he⟩ := match_keys p q hl hs (fun r v => (hp r v).trans (hq r v).symm)
  choose w hw hq' using fun i => common_letters (p i) (q (e i)) (he i)
  have hq'' (r : R) (v : V) :
      (univ.filter fun i => (p i).key.1 = r ∧ v ∈ univ.image (w i)).card =
        if occ r v then 1 else 0 := by
    rw [← hq, card_filter, card_filter, ← Equiv.sum_comp e (fun j => if (q j).uses r v then
      (1 : ℕ) else 0)]
    apply sum_congr rfl
    intro i _
    refine if_congr ?_ rfl rfl
    rw [hq' i]
    rfl
  choose σ hσ hfix using fun r => build_perm p w (occ r) r (hp r) (hq'' r)
  refine ⟨e, σ, ?_, hfix⟩
  intro i
  rw [hq']
  have heq : σ (p i).key.1 ∘ (p i).word = w i := funext (hσ _ i rfl)
  unfold move
  congr 1

end Piece
end TCF.Section5.Recover
