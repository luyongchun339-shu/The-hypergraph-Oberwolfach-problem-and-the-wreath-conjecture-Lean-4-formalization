/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `PermCount.lean`: counting permutations with prescribed values.

These are the elementary facts about uniformly random bijections which are used, without
comment, in Stage 4 of Section 5 and in Section 6 of the paper ("these `s` vertices are mapped
to `I_g` by a uniformly random bijection"; "each of its other … windows is a uniformly random
`k`-subset of `I_g`"; "the letters of a segment … form every sequence of `2k` distinct vertices
of `I_g` with probability `1/(s)_{2k}`").

* `card_perm_extending`: the number of permutations of `V` with prescribed values on a set `S`
  is `(n - |S|)!`.
* `card_perm_tuple`: the number of permutations with prescribed values on a set `Anc` and on an
  injective family `u` is `(n - |Anc| - |ι|)!`.
* `exists_perm_image_eq`: two sets of the same size are exchanged by a permutation which fixes
  all other points.
* `card_fill_image`: among the permutations with prescribed values on `Anc`, the image of a set
  `E'` is every set `E` of the same size (outside the prescribed values) equally often.
-/
module

public import TightCycleFactors.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

open Finset

namespace TCF.PermCount

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of permutations which fix every element of `S` is `(n - |S|)!`. -/
theorem card_perm_fixing (S : Finset V) :
    (univ.filter fun φ : Equiv.Perm V => ∀ u ∈ S, φ u = u).card =
      (Fintype.card V - S.card).factorial := by
  have e := Equiv.Perm.subtypeEquivSubtypePerm (fun x : V => x ∉ S)
  have h1 : Fintype.card {f : Equiv.Perm V // ∀ a, ¬ (a ∉ S) → f a = a} =
      (Fintype.card V - S.card).factorial := by
    rw [← Fintype.card_congr e, Fintype.card_perm,
      Fintype.card_subtype_compl (fun x : V => x ∈ S), Fintype.card_coe]
  rw [← h1, Fintype.card_subtype]
  congr 1
  ext φ
  simp only [mem_filter, mem_univ, true_and, not_not]

/-- The number of permutations with prescribed values on `S` is `(n - |S|)!`. -/
theorem card_perm_extending (S : Finset V) (f : V → V) (hf : Set.InjOn f (S : Set V)) :
    (univ.filter fun φ : Equiv.Perm V => ∀ u ∈ S, φ u = f u).card =
      (Fintype.card V - S.card).factorial := by
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair (fun x : S => (x : V))
    (fun x : S => f x) Subtype.val_injective (fun x y h => Subtype.ext (hf x.2 y.2 h))
  rw [← card_perm_fixing S]
  apply card_bij (fun φ _ => ρ⁻¹ * φ)
  · intro φ hφ
    rw [mem_filter] at hφ ⊢
    refine ⟨mem_univ _, fun u hu => ?_⟩
    rw [Equiv.Perm.mul_apply, hφ.2 u hu, ← hρ ⟨u, hu⟩, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply]
  · intro φ _ φ' _ h
    exact mul_left_cancel h
  · intro ψ hψ
    rw [mem_filter] at hψ
    refine ⟨ρ * ψ, mem_filter.2 ⟨mem_univ _, fun u hu => ?_⟩, by rw [inv_mul_cancel_left]⟩
    rw [Equiv.Perm.mul_apply, hψ.2 u hu]
    exact hρ ⟨u, hu⟩

/-- The number of permutations with prescribed values on a set `Anc` and on an injective family
`u` outside `Anc`. -/
theorem card_perm_tuple {ι : Type*} [Fintype ι] [DecidableEq ι] (Anc : Finset V) (f : V → V)
    (hf : Set.InjOn f (Anc : Set V)) (u v : ι → V) (hu : Function.Injective u)
    (hv : Function.Injective v) (huA : ∀ i, u i ∉ Anc) (hvA : ∀ i, ∀ a ∈ Anc, v i ≠ f a) :
    (univ.filter fun φ : Equiv.Perm V => (∀ a ∈ Anc, φ a = f a) ∧ ∀ i, φ (u i) = v i).card =
      (Fintype.card V - Anc.card - Fintype.card ι).factorial := by
  classical
  let f' : V → V := fun x => if h : ∃ i, u i = x then v (Classical.choose h) else f x
  have hf'u : ∀ i, f' (u i) = v i := by
    intro i
    have h : ∃ i', u i' = u i := ⟨i, rfl⟩
    show (if h : ∃ i', u i' = u i then v (Classical.choose h) else f (u i)) = v i
    split_ifs
    rw [hu (Classical.choose_spec h)]
  have hf'A : ∀ a ∈ Anc, f' a = f a := by
    intro a ha
    show (if h : ∃ i, u i = a then v (Classical.choose h) else f a) = f a
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact absurd (hi ▸ ha) (huA i)
    · rfl
  have hS : (Anc ∪ univ.image u).card = Anc.card + Fintype.card ι := by
    rw [card_union_of_disjoint, card_image_of_injective _ hu, card_univ]
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx'
    exact huA i hx
  have hinj : Set.InjOn f' ((Anc ∪ univ.image u : Finset V) : Set V) := by
    intro x hx y hy hxy
    rw [mem_coe, mem_union, mem_image] at hx hy
    rcases hx with hx | ⟨i, -, rfl⟩
    · rcases hy with hy | ⟨j, -, rfl⟩
      · rw [hf'A x hx, hf'A y hy] at hxy
        exact hf hx hy hxy
      · rw [hf'A x hx, hf'u] at hxy
        exact absurd hxy.symm (hvA j x hx)
    · rcases hy with hy | ⟨j, -, rfl⟩
      · rw [hf'u, hf'A y hy] at hxy
        exact absurd hxy (hvA i y hy)
      · rw [hf'u, hf'u] at hxy
        rw [hv hxy]
  have h1 := card_perm_extending (Anc ∪ univ.image u) f' hinj
  rw [hS, ← Nat.sub_sub] at h1
  rw [← h1]
  congr 1
  ext φ
  simp only [mem_filter, mem_univ, true_and, mem_union, mem_image]
  constructor
  · rintro ⟨h2, h3⟩ x (hx | ⟨i, rfl⟩)
    · rw [h2 x hx, hf'A x hx]
    · rw [h3 i, hf'u]
  · intro h2
    exact ⟨fun a ha => by rw [h2 a (Or.inl ha), hf'A a ha],
      fun i => by rw [h2 (u i) (Or.inr ⟨i, rfl⟩), hf'u]⟩

omit [Fintype V] in
/-- Two sets of the same size are exchanged by a permutation which fixes all other points. -/
theorem exists_perm_image_eq : ∀ (n : ℕ) (A B : Finset V), (A \ B).card = n →
    A.card = B.card → ∃ ρ : Equiv.Perm V, A.image ρ = B ∧ ∀ x, x ∉ A ∪ B → ρ x = x := by
  intro n
  induction n with
  | zero =>
    intro A B h0 hcard
    have h1 : A ⊆ B := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h0)
    have h2 : A = B := eq_of_subset_of_card_le h1 hcard.ge
    exact ⟨1, by rw [h2]; simp, fun x _ => rfl⟩
  | succ n ih =>
    intro A B hn hcard
    have hA : (A \ B).Nonempty := by
      rw [← card_pos]
      omega
    obtain ⟨a, ha⟩ := hA
    have hBA : (B \ A).card = (A \ B).card := by
      have h1 := card_sdiff_add_card_inter A B
      have h2 := card_sdiff_add_card_inter B A
      rw [inter_comm] at h2
      omega
    have hB : (B \ A).Nonempty := by
      rw [← card_pos]
      omega
    obtain ⟨b, hb⟩ := hB
    rw [mem_sdiff] at ha hb
    have hab : a ≠ b := fun h => ha.2 (h ▸ hb.1)
    set A' := insert b (A.erase a) with hA'
    have hbA' : b ∉ A.erase a := fun h => hb.2 (mem_of_mem_erase h)
    have hcard' : A'.card = B.card := by
      rw [hA', card_insert_of_notMem hbA', card_erase_of_mem ha.1, ← hcard]
      have := card_pos.2 ⟨a, ha.1⟩
      omega
    have hsd : A' \ B = (A \ B).erase a := by
      ext x
      simp only [hA', mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨h1, h2⟩, h3⟩
        · exact absurd hb.1 h3
        · exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
    have hn' : (A' \ B).card = n := by
      rw [hsd, card_erase_of_mem (mem_sdiff.2 ha), hn]
      rfl
    obtain ⟨ρ', hρ', hfix'⟩ := ih A' B hn' hcard'
    refine ⟨ρ' * Equiv.swap a b, ?_, ?_⟩
    · have h1 : A.image (Equiv.swap a b) = A' := by
        ext x
        simp only [hA', mem_image, mem_insert, mem_erase]
        constructor
        · rintro ⟨y, hy, rfl⟩
          by_cases hya : y = a
          · left
            rw [hya, Equiv.swap_apply_left]
          · right
            have hyb : y ≠ b := fun h => hb.2 (h ▸ hy)
            rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
            exact ⟨hya, hy⟩
        · rintro (rfl | ⟨h2, h3⟩)
          · exact ⟨a, ha.1, Equiv.swap_apply_left a _⟩
          · have hxb : x ≠ b := fun h => hb.2 (h ▸ h3)
            exact ⟨x, h3, Equiv.swap_apply_of_ne_of_ne h2 hxb⟩
      rw [← hρ', ← h1, image_image]
      rfl
    · intro x hx
      rw [mem_union, not_or] at hx
      have hxa : x ≠ a := fun h => hx.1 (h ▸ ha.1)
      have hxb : x ≠ b := fun h => hx.2 (h ▸ hb.1)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      apply hfix'
      rw [mem_union, not_or]
      refine ⟨?_, hx.2⟩
      rw [hA', mem_insert, mem_erase]
      rintro (h | ⟨-, h⟩)
      · exact hxb h
      · exact hx.1 h

/-- **Uniformly random bijections map a set to a uniformly random set.**  Among the permutations
`φ` with prescribed values `f` on `Anc`, the image of a set `E'` which is disjoint from `Anc` is
every set `E` of the same size which is disjoint from `f(Anc)` equally often: the number of
these `φ` with `φ(E') = E`, multiplied by `\binom{s}{|E'|}`, is `s!`, where `s = n - |Anc|`. -/
theorem card_fill_image (Anc : Finset V) (f : V → V) (hf : Set.InjOn f (Anc : Set V))
    (E' E : Finset V) (hE' : Disjoint E' Anc) (hE : Disjoint E (Anc.image f))
    (hcard : E.card = E'.card) :
    (univ.filter fun φ : Equiv.Perm V => (∀ a ∈ Anc, φ a = f a) ∧ E'.image φ = E).card *
        (Fintype.card V - Anc.card).choose E'.card =
      (Fintype.card V - Anc.card).factorial := by
  classical
  set tgt : Finset V := univ \ Anc.image f with htgt
  have htgtcard : tgt.card = Fintype.card V - Anc.card := by
    rw [htgt, card_sdiff_of_subset (subset_univ _), card_univ, card_image_of_injOn hf]
  set cnt : Finset V → ℕ := fun E₁ =>
    (univ.filter fun φ : Equiv.Perm V => (∀ a ∈ Anc, φ a = f a) ∧ E'.image φ = E₁).card with hcnt
  -- every fill maps `E'` to a subset of `tgt` of the same size
  have hmaps : ∀ φ : Equiv.Perm V, (∀ a ∈ Anc, φ a = f a) →
      E'.image φ ∈ powersetCard E'.card tgt := by
    intro φ hφ
    rw [mem_powersetCard]
    refine ⟨?_, card_image_of_injective _ φ.injective⟩
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    rw [htgt, mem_sdiff]
    refine ⟨mem_univ _, fun h => ?_⟩
    obtain ⟨a, ha, hfa⟩ := mem_image.1 h
    rw [← hφ a ha] at hfa
    exact disjoint_left.1 hE' hu (φ.injective hfa ▸ ha)
  -- all sets of this size are the image equally often
  have hsymm : ∀ E₁ ∈ powersetCard E'.card tgt, ∀ E₂ ∈ powersetCard E'.card tgt,
      cnt E₁ ≤ cnt E₂ := by
    intro E₁ h1 E₂ h2
    rw [mem_powersetCard] at h1 h2
    obtain ⟨ρ, hρ, hfix⟩ := exists_perm_image_eq _ E₁ E₂ rfl (h1.2.trans h2.2.symm)
    apply card_le_card_of_injOn (fun φ => ρ * φ)
    · intro φ hφ
      rw [mem_coe, mem_filter] at hφ ⊢
      refine ⟨mem_univ _, fun a ha => ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, hφ.2.1 a ha]
        apply hfix
        rw [mem_union, not_or]
        have hfa : f a ∉ tgt := by
          rw [htgt, mem_sdiff, not_and, not_not]
          exact fun _ => mem_image_of_mem f ha
        exact ⟨fun h => hfa (h1.1 h), fun h => hfa (h2.1 h)⟩
      · rw [← hρ, ← hφ.2.2, image_image]
        rfl
    · intro φ _ φ' _ h
      exact mul_left_cancel h
  have hE₀ : E ∈ powersetCard E'.card tgt := by
    rw [mem_powersetCard]
    refine ⟨fun x hx => ?_, hcard⟩
    rw [htgt, mem_sdiff]
    exact ⟨mem_univ _, fun h => disjoint_left.1 hE hx h⟩
  have htotal : (univ.filter fun φ : Equiv.Perm V => ∀ a ∈ Anc, φ a = f a).card =
      ∑ E₁ ∈ powersetCard E'.card tgt, cnt E₁ := by
    rw [card_eq_sum_card_fiberwise (f := fun φ : Equiv.Perm V => E'.image φ)
      (t := powersetCard E'.card tgt)]
    · apply sum_congr rfl
      intro E₁ _
      rw [hcnt, filter_filter]
    · intro φ hφ
      rw [mem_coe, mem_filter] at hφ
      exact hmaps φ hφ.2
  rw [card_perm_extending Anc f hf] at htotal
  rw [htotal, sum_congr rfl (fun E₁ h1 => le_antisymm (hsymm E₁ h1 E hE₀) (hsymm E hE₀ E₁ h1)),
    sum_const, card_powersetCard, htgtcard, smul_eq_mul, mul_comm]

end TCF.PermCount
