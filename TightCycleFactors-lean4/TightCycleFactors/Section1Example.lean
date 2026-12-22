/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section1Example.lean`: the first half of the example of Section 1 (`k = 3`,
`n = 2^d`): the decomposition of `K_n^{(3)}` into the factors `F_U`.

"Let `k = 3` and `n = 2^d` with `d ≥ 3`, and identify the vertex set with `𝔽_2^d`.  We first
decompose `K_n^{(k)}` into factors whose cycles all have length four.  For each two-dimensional
subspace `U` of `𝔽_2^d`, the cosets of `U` partition the vertex set into sets of size four, and
placing a copy of `C^{(k)}_4` on each coset gives a factor `F_U`.  Three distinct vertices
`x, y, z` lie in a common coset of `U` if and only if `U` is spanned by `x + y` and `x + z`, and
this coset is then `{x, y, z, x + y + z}`.  As `C^{(k)}_4` is the complete `3`-graph on four
vertices, every triple is an edge of exactly one of the factors `F_U`.  Hence these factors form
a decomposition of `K_n^{(k)}`, and in particular `n` is admissible."

Here the vertex set is any finite abelian group `V` in which `x + x = 0` for all `x` (for
example `𝔽_2^d = Fin d → ZMod 2`); over `𝔽_2`, the two-dimensional subspaces are exactly the
subgroups with four elements.
-/
module

public import TightCycleFactors.Section1
public import TightCycleFactors.Consequences
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF

/-! ## Factors from partitions into classes of equal size -/

section Fibers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A cyclic order of a class of size `L`. -/
noncomputable def fiberEquiv {L m : ℕ} [NeZero L] (f : V → Fin m)
    (hf : ∀ j, (univ.filter fun v => f v = j).card = L) (j : Fin m) :
    ZMod L ≃ {v : V // f v = j} :=
  Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_subtype]; exact (hf j).symm)

/-- "Placing a copy of `C^{(k)}_L` on each [class] gives a factor": the factor obtained from a
partition of the vertex set into `m` classes of size `L ≥ k+1` (the classes are the fibres of
`f : V → Fin m`). -/
noncomputable def factorOfFibers {k L m : ℕ} (hL : k + 1 ≤ L) (f : V → Fin m)
    (hf : ∀ j, (univ.filter fun v => f v = j).card = L) : TightCycleFactor k V :=
  haveI : NeZero L := ⟨by omega⟩
  { numCycles := m
    len := fun _ => L
    le_len := fun _ => hL
    cyc := fun j x => (fiberEquiv f hf j x).1
    bijective := by
      constructor
      · rintro ⟨j, x⟩ ⟨j', x'⟩ h
        have h1 : (fiberEquiv f hf j x).1 = (fiberEquiv f hf j' x').1 := h
        have hj : j = j' := by
          rw [← (fiberEquiv f hf j x).2, ← (fiberEquiv f hf j' x').2, h1]
        subst hj
        have hx : x = x' := (fiberEquiv f hf j).injective (Subtype.ext h1)
        rw [hx]
      · intro v
        exact ⟨⟨f v, (fiberEquiv f hf (f v)).symm ⟨v, rfl⟩⟩, by simp⟩ }

lemma factorOfFibers_allCyclesEq {k L m : ℕ} (hL : k + 1 ≤ L) (f : V → Fin m)
    (hf : ∀ j, (univ.filter fun v => f v = j).card = L) :
    (factorOfFibers hL f hf).AllCyclesEq L :=
  fun _ => rfl

/-- "As `C^{(k)}_{k+1}` is the complete `k`-graph on `k+1` vertices": the edges of the factor
with all cycles of length `k+1` on the classes of a partition are the `k`-sets that lie in one
class. -/
lemma mem_edges_factorOfFibers {k m : ℕ} (hk : 0 < k) (f : V → Fin m)
    (hf : ∀ j, (univ.filter fun v => f v = j).card = k + 1) (e : Finset V) :
    e ∈ (factorOfFibers (le_refl (k + 1)) f hf).edges ↔
      e.card = k ∧ ∀ v ∈ e, ∀ w ∈ e, f v = f w := by
  have : NeZero (k + 1) := ⟨by omega⟩
  -- the edge set, with all types written out
  have hedges : (factorOfFibers (le_refl (k + 1)) f hf).edges =
      univ.biUnion fun j : Fin m =>
        cycEdges k (fun x : ZMod (k + 1) => ((fiberEquiv f hf j) x).1) := rfl
  have hcyc : ∀ j : Fin m, cycEdges k (fun x : ZMod (k + 1) => ((fiberEquiv f hf j) x).1) =
      powersetCard k (univ.filter fun v => f v = j) := by
    intro j
    have hinj : Function.Injective (fun x : ZMod (k + 1) => ((fiberEquiv f hf j) x).1) :=
      fun x y h => (fiberEquiv f hf j).injective (Subtype.ext h)
    have himg : (univ.image (fun x : ZMod (k + 1) => ((fiberEquiv f hf j) x).1)) =
        univ.filter fun v => f v = j := by
      ext v
      simp only [mem_image, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨x, rfl⟩
        exact (fiberEquiv f hf j x).2
      · intro hv
        exact ⟨(fiberEquiv f hf j).symm ⟨v, hv⟩, by rw [Equiv.apply_symm_apply]⟩
    rw [← himg]
    exact cycEdges_succ_eq_powersetCard hk hinj
  rw [hedges, mem_biUnion]
  constructor
  · rintro ⟨j, -, hj⟩
    rw [hcyc j, mem_powersetCard] at hj
    refine ⟨hj.2, fun v hv w hw => ?_⟩
    rw [(mem_filter.1 (hj.1 hv)).2, (mem_filter.1 (hj.1 hw)).2]
  · rintro ⟨hcard, hsame⟩
    obtain ⟨v₀, hv₀⟩ : e.Nonempty := card_pos.1 (by omega)
    refine ⟨f v₀, mem_univ _, ?_⟩
    rw [hcyc (f v₀), mem_powersetCard]
    exact ⟨fun v hv => mem_filter.2 ⟨mem_univ _, hsame v hv v₀ hv₀⟩, hcard⟩

end Fibers

/-! ## The factors `F_U` -/

namespace ExampleFU

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- The index of the coset of `U` that contains `v`. -/
noncomputable def cosetIndex (U : AddSubgroup V) : V → Fin (Nat.card (V ⧸ U)) :=
  fun v => Finite.equivFin (V ⧸ U) (QuotientAddGroup.mk v)

lemma cosetIndex_eq_iff (U : AddSubgroup V) (v w : V) :
    cosetIndex U v = cosetIndex U w ↔ -v + w ∈ U := by
  unfold cosetIndex
  rw [Equiv.apply_eq_iff_eq, QuotientAddGroup.eq]

/-- "The cosets of `U` partition the vertex set into sets of size `|U|`." -/
lemma card_fiber_cosetIndex (U : AddSubgroup V) (j : Fin (Nat.card (V ⧸ U))) :
    (univ.filter fun v => cosetIndex U v = j).card = Nat.card U := by
  obtain ⟨v₀, rfl⟩ : ∃ v₀, cosetIndex U v₀ = j := by
    obtain ⟨x, hx⟩ := (Finite.equivFin (V ⧸ U)).surjective j
    obtain ⟨v₀, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨v₀, hx⟩
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun w => ⟨-v₀ + w.1, (cosetIndex_eq_iff U v₀ w.1).1 w.2.symm⟩
      invFun := fun u => ⟨v₀ + u.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [eq_comm, cosetIndex_eq_iff, neg_add_cancel_left]
    exact u.2
  · intro w
    apply Subtype.ext
    simp
  · intro u
    apply Subtype.ext
    simp

/-- The factor `F_U`: a copy of `C^{(3)}_4` on each coset of the subgroup `U` with four
elements. -/
noncomputable def FU (U : AddSubgroup V) (hU : Nat.card U = 4) : TightCycleFactor 3 V :=
  factorOfFibers (k := 3) (L := 3 + 1) (le_refl _) (cosetIndex U)
    (fun j => by rw [card_fiber_cosetIndex, hU])

lemma FU_allCyclesEq (U : AddSubgroup V) (hU : Nat.card U = 4) : (FU U hU).AllCyclesEq 4 :=
  fun _ => rfl

/-- The edges of `F_U` are the triples which lie in a common coset of `U`. -/
lemma mem_edges_FU (U : AddSubgroup V) (hU : Nat.card U = 4) (e : Finset V) :
    e ∈ (FU U hU).edges ↔ e.card = 3 ∧ ∀ v ∈ e, ∀ w ∈ e, -v + w ∈ U := by
  unfold FU
  rw [mem_edges_factorOfFibers (by norm_num)]
  simp only [cosetIndex_eq_iff]

/-- In a group with `x + x = 0`, the subgroup `{0, a, b, a + b}` (the span of `a` and `b`). -/
def klein (h2 : ∀ x : V, x + x = 0) (a b : V) : AddSubgroup V where
  carrier := {v | v = 0 ∨ v = a ∨ v = b ∨ v = a + b}
  zero_mem' := Or.inl rfl
  add_mem' := by
    have e1 : a + (a + b) = b := by rw [← add_assoc, h2 a, zero_add]
    have e2 : a + b + a = b := by rw [add_comm, e1]
    have e3 : b + (a + b) = a := by rw [add_left_comm, h2 b, add_zero]
    have e4 : a + b + b = a := by rw [add_assoc, h2 b, add_zero]
    have e5 : b + a = a + b := add_comm b a
    have e6 : a + b + (a + b) = 0 := h2 (a + b)
    intro u v hu hv
    change u = 0 ∨ u = a ∨ u = b ∨ u = a + b at hu
    change v = 0 ∨ v = a ∨ v = b ∨ v = a + b at hv
    change u + v = 0 ∨ u + v = a ∨ u + v = b ∨ u + v = a + b
    rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;> rw [hu, hv]
    · exact Or.inl (zero_add 0)
    · exact Or.inr (Or.inl (zero_add a))
    · exact Or.inr (Or.inr (Or.inl (zero_add b)))
    · exact Or.inr (Or.inr (Or.inr (zero_add _)))
    · exact Or.inr (Or.inl (add_zero a))
    · exact Or.inl (h2 a)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl e1))
    · exact Or.inr (Or.inr (Or.inl (add_zero b)))
    · exact Or.inr (Or.inr (Or.inr e5))
    · exact Or.inl (h2 b)
    · exact Or.inr (Or.inl e3)
    · exact Or.inr (Or.inr (Or.inr (add_zero _)))
    · exact Or.inr (Or.inr (Or.inl e2))
    · exact Or.inr (Or.inl e4)
    · exact Or.inl e6
  neg_mem' := by
    intro u hu
    have hneg : -u = u := neg_eq_of_add_eq_zero_left (h2 u)
    rw [hneg]
    exact hu

lemma mem_klein (h2 : ∀ x : V, x + x = 0) (a b v : V) :
    v ∈ klein h2 a b ↔ v = 0 ∨ v = a ∨ v = b ∨ v = a + b :=
  Iff.rfl

lemma card_klein (h2 : ∀ x : V, x + x = 0) {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Nat.card (klein h2 a b) = 4 := by
  have hab0 : a + b ≠ 0 := by
    intro h
    have h1 : a + b = a + a := by rw [h, h2 a]
    exact hab (add_left_cancel h1).symm
  have e : (klein h2 a b) ≃ {v : V // v ∈ ({0, a, b, a + b} : Finset V)} :=
    Equiv.subtypeEquivRight (fun v => by
      rw [mem_klein]
      simp only [mem_insert, mem_singleton])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
  · intro h
    have h1 : b + 0 = b + a := by rw [add_zero, add_comm]; exact h
    exact ha (add_left_cancel h1).symm
  · simp only [mem_insert, mem_singleton, not_or]
    refine ⟨hab, ?_⟩
    intro h
    have h1 : a + 0 = a + b := by rw [add_zero]; exact h
    exact hb (add_left_cancel h1).symm
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ha.symm, hb.symm, hab0.symm⟩

/-- **The first half of the example of Section 1.**
Let `V` be a finite abelian group with `x + x = 0` for all `x` (such as `𝔽_2^d`).  The factors
`F_U`, where `U` ranges over the subgroups of `V` with four elements (the two-dimensional
subspaces), form a decomposition of `K_n^{(3)}` into factors whose cycles all have length
four: "every triple is an edge of exactly one of the factors `F_U`". -/
theorem isDecomposition_FU (h2 : ∀ x : V, x + x = 0) :
    IsDecomposition (completeKGraph 3 V)
      (fun U : {U : AddSubgroup V // Nat.card U = 4} => (FU U.1 U.2).edges)
      (fun U : {U : AddSubgroup V // Nat.card U = 4} => (FU U.1 U.2).edges) := by
  -- a subgroup with four elements is determined by a triple in one of its cosets
  have hdet : ∀ (U : AddSubgroup V) (hU : Nat.card U = 4) (x y z : V), x ≠ y → x ≠ z → y ≠ z →
      -x + y ∈ U → -x + z ∈ U → klein h2 (-x + y) (-x + z) = U := by
    intro U hU x y z hxy hxz hyz hy hz
    have ha : -x + y ≠ 0 := fun h => hxy (by rw [← add_right_inj (-x), h, neg_add_cancel])
    have hb : -x + z ≠ 0 := fun h => hxz (by rw [← add_right_inj (-x), h, neg_add_cancel])
    have hab : -x + y ≠ -x + z := fun h => hyz (add_left_cancel h)
    apply AddSubgroup.eq_of_le_of_card_ge
    · intro v hv
      rw [mem_klein] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact U.zero_mem
      · exact hy
      · exact hz
      · exact U.add_mem hy hz
    · rw [hU, card_klein h2 ha hb hab]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro U
    exact (FU U.1 U.2).isKGraph_edges.subset_complete
  · intro U
    refine ⟨Equiv.refl V, ?_⟩
    ext e
    simp only [mem_image]
    constructor
    · intro he
      exact ⟨e, he, by simp⟩
    · rintro ⟨e', he', rfl⟩
      simpa using he'
  · -- "every triple is an edge of [at most] one of the factors `F_U`"
    intro U U' hne
    rw [disjoint_left]
    intro e he he'
    rw [mem_edges_FU] at he he'
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 he.1
    have h1 := hdet U.1 U.2 x y z hxy hxz hyz (he.2 x (by simp) y (by simp))
      (he.2 x (by simp) z (by simp))
    have h2' := hdet U'.1 U'.2 x y z hxy hxz hyz (he'.2 x (by simp) y (by simp))
      (he'.2 x (by simp) z (by simp))
    exact hne (Subtype.ext (h1.symm.trans h2'))
  · -- "every triple is an edge of [at least] one of the factors `F_U`"
    intro e he
    rw [mem_completeKGraph] at he
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 he
    have ha : -x + y ≠ 0 := fun h => hxy (by rw [← add_right_inj (-x), h, neg_add_cancel])
    have hb : -x + z ≠ 0 := fun h => hxz (by rw [← add_right_inj (-x), h, neg_add_cancel])
    have hab : -x + y ≠ -x + z := fun h => hyz (add_left_cancel h)
    refine ⟨⟨klein h2 (-x + y) (-x + z), card_klein h2 ha hb hab⟩, ?_⟩
    rw [mem_edges_FU]
    refine ⟨he, ?_⟩
    -- `-v + w = -(-x + v) + (-x + w)`, and `-x + v` lies in the subgroup for `v ∈ {x, y, z}`
    have hmem : ∀ v ∈ ({x, y, z} : Finset V), -x + v ∈ klein h2 (-x + y) (-x + z) := by
      intro v hv
      rw [mem_insert, mem_insert, mem_singleton] at hv
      rw [mem_klein]
      rcases hv with rfl | rfl | rfl
      · exact Or.inl (neg_add_cancel v)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    intro v hv w hw
    have e1 : -v + w = -(-x + v) + (-x + w) := by abel
    rw [e1]
    exact (klein h2 (-x + y) (-x + z)).add_mem
      ((klein h2 (-x + y) (-x + z)).neg_mem (hmem v hv)) (hmem w hw)

/-- "Hence these factors form a decomposition of `K_n^{(k)}`" — in the form of
`HasFactorDecomposition`. -/
theorem hasFactorDecomposition_FU (h2 : ∀ x : V, x + x = 0) :
    HasFactorDecomposition (completeKGraph 3 V)
      (fun U : {U : AddSubgroup V // Nat.card U = 4} => FU U.1 U.2) :=
  ⟨_, isDecomposition_FU h2⟩

/-- "… and in particular `n` is admissible." -/
theorem admissible_of_char_two (h2 : ∀ x : V, x + x = 0) : Admissible 3 (Fintype.card V) := by
  classical
  have hfin : Finite {U : AddSubgroup V // Nat.card U = 4} :=
    Finite.of_injective (fun U : {U : AddSubgroup V // Nat.card U = 4} => (U.1 : Set V))
      (fun U U' h => Subtype.ext (SetLike.coe_injective h))
  have : Fintype {U : AddSubgroup V // Nat.card U = 4} := Fintype.ofFinite _
  exact (admissible_of_hasFactorDecomposition (by norm_num) _
    (hasFactorDecomposition_FU h2)).2

/-- The example for `V = 𝔽_2^d`: `n = 2^d` vertices. -/
theorem example_F2d (d : ℕ) :
    Fintype.card (Fin d → ZMod 2) = 2 ^ d ∧
      HasFactorDecomposition (completeKGraph 3 (Fin d → ZMod 2))
        (fun U : {U : AddSubgroup (Fin d → ZMod 2) // Nat.card U = 4} => FU U.1 U.2) ∧
      (∀ U : {U : AddSubgroup (Fin d → ZMod 2) // Nat.card U = 4}, (FU U.1 U.2).AllCyclesEq 4) ∧
      Admissible 3 (2 ^ d) := by
  have h2 : ∀ x : Fin d → ZMod 2, x + x = 0 := by
    intro x
    funext i
    have h : ∀ a : ZMod 2, a + a = 0 := by decide
    exact h (x i)
  have hcard : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨hcard, hasFactorDecomposition_FU h2, fun U => FU_allCyclesEq U.1 U.2, ?_⟩
  rw [← hcard]
  exact admissible_of_char_two h2

/-- **The example of Section 1, complete.**
Let `n = 2^d` (`d ≥ 1`; the paper takes `d ≥ 3`, which is needed for a cycle of length eight to
exist) and identify the vertex set with `𝔽_2^d`.  Take the decomposition of `K_n^{(3)}` into the
factors `F_U` and replace one of these factors, `F_{U₀}`, by a factor `F'` which has a single
cycle of length eight and whose other cycles have length four ("replace two cycles of length
four in one of these factors by a single cycle of length eight").  Then `K_n^{(3)}` has no
decomposition into the resulting list. -/
theorem example_F2d_no_decomposition (d : ℕ) (hd : 1 ≤ d)
    (U₀ : {U : AddSubgroup (Fin d → ZMod 2) // Nat.card U = 4})
    (F' : TightCycleFactor 3 (Fin d → ZMod 2))
    (hF' : ∃ j₀ : Fin F'.numCycles, F'.len j₀ = 8 ∧ ∀ j, j ≠ j₀ → F'.len j = 4) :
    open Classical in
    ¬ HasFactorDecomposition (completeKGraph 3 (Fin d → ZMod 2))
      (Function.update
        (fun U : {U : AddSubgroup (Fin d → ZMod 2) // Nat.card U = 4} => FU U.1 U.2) U₀ F') := by
  classical
  have hfin : Finite {U : AddSubgroup (Fin d → ZMod 2) // Nat.card U = 4} :=
    Finite.of_injective
      (fun U : {U : AddSubgroup (Fin d → ZMod 2) // Nat.card U = 4} =>
        (U.1 : Set (Fin d → ZMod 2)))
      (fun U U' h => Subtype.ext (SetLike.coe_injective h))
  have : Fintype {U : AddSubgroup (Fin d → ZMod 2) // Nat.card U = 4} := Fintype.ofFinite _
  have hcard : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have heven : Even (Fintype.card (Fin d → ZMod 2)) := by
    rw [hcard]
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    exact ⟨2 ^ d', by rw [pow_succ]; ring⟩
  apply example_no_decomposition' heven _ U₀
  · rw [Function.update_self]
    exact hF'
  · intro U hU
    rw [Function.update_of_ne hU]
    exact FU_allCyclesEq U.1 U.2

end ExampleFU

end TCF
