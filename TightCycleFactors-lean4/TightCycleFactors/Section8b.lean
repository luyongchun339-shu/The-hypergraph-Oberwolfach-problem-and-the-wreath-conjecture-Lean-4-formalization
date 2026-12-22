/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section8b.lean`: Section 8 of the paper, "Proof of Proposition 1.5".

The vertex set is `V_0 ∪ V_1 ∪ V_2` with `V_i = {v_{i,j} : j ∈ ℤ_a}`; we take
`V = ZMod 3 × ZMod a` with `v_{i,j} = (i, j)`.  The `3`-graph `H` is obtained from the set of
all triples that meet exactly two of the sets `V_0, V_1, V_2` by deleting the `3a` triples
`{v_{i,j}, v_{i,j+1}, v_{i+1,j}}` (equation (8.2)).
-/
module

public import TightCycleFactors.Statements
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF

namespace Prop15

variable {a : ℕ} [NeZero a]

/-- The vertex set `V_0 ∪ V_1 ∪ V_2`: the vertex `v_{i,j}` is the pair `(i, j)`. -/
abbrev Vtx (a : ℕ) := ZMod 3 × ZMod a

/-- The triple `e` meets exactly two of the sets `V_0, V_1, V_2`. -/
abbrev MeetsTwo (e : Finset (Vtx a)) : Prop :=
  (e.image Prod.fst).card = 2

/-- The set of all triples that meet exactly two of the sets `V_0, V_1, V_2`. -/
def allTriples (a : ℕ) [NeZero a] : Finset (Finset (Vtx a)) :=
  (powersetCard 3 univ).filter MeetsTwo

/-- The triple `{v_{i,j}, v_{i,j+1}, v_{i+1,j}}` of equation (8.2), for `p = (i, j)`. -/
def delTriple (p : Vtx a) : Finset (Vtx a) :=
  {p, (p.1, p.2 + 1), (p.1 + 1, p.2)}

/-- The `3a` deleted triples of equation (8.2). -/
def deleted (a : ℕ) [NeZero a] : Finset (Finset (Vtx a)) :=
  univ.image delTriple

/-- The `3`-graph `H` of Proposition 1.5. -/
def graph (a : ℕ) [NeZero a] : Finset (Finset (Vtx a)) :=
  allTriples a \ deleted a

/-! ### The deleted triples -/

lemma mem_delTriple {p w : Vtx a} :
    w ∈ delTriple p ↔ w = p ∨ w = (p.1, p.2 + 1) ∨ w = (p.1 + 1, p.2) := by
  simp [delTriple]

lemma delTriple_injective : Function.Injective (delTriple (a := a)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have h1 : ((i + 1, j) : Vtx a) ∈ delTriple (i', j') := by
    rw [← h]
    simp [mem_delTriple]
  have h2 : ((i' + 1, j') : Vtx a) ∈ delTriple (i, j) := by
    rw [h]
    simp [mem_delTriple]
  simp only [mem_delTriple, Prod.mk.injEq] at h1 h2
  have key : ∀ i i' : ZMod 3, (i + 1 = i' ∨ i + 1 = i' + 1) →
      (i' + 1 = i ∨ i' + 1 = i + 1) → i = i' := by decide
  have hi : i = i' := key i i' (by tauto) (by tauto)
  subst hi
  have hne : ∀ x : ZMod 3, x + 1 ≠ x := by decide
  have hj : j = j' := by
    rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h (hne i)
    · exact absurd h (hne i)
    · exact h
  rw [hj]

lemma card_delTriple (h1 : (1 : ZMod a) ≠ 0) (p : Vtx a) : (delTriple p).card = 3 := by
  have hne : ∀ x : ZMod 3, x + 1 ≠ x := by decide
  unfold delTriple
  rw [card_insert_of_notMem, card_pair]
  · intro h
    exact hne p.1 (congrArg Prod.fst h).symm
  · simp only [mem_insert, mem_singleton, not_or]
    constructor
    · intro h
      have h2 : p.2 = p.2 + 1 := congrArg Prod.snd h
      exact h1 (by simpa using h2.symm)
    · intro h
      exact hne p.1 (congrArg Prod.fst h).symm

lemma meetsTwo_delTriple (p : Vtx a) : MeetsTwo (delTriple p) := by
  have h : ∀ x : ZMod 3, ({x, x, x + 1} : Finset (ZMod 3)).card = 2 := by decide
  unfold MeetsTwo delTriple
  rw [image_insert, image_insert, image_singleton]
  exact h p.1

lemma deleted_subset (h1 : (1 : ZMod a) ≠ 0) : deleted a ⊆ allTriples a := by
  intro e he
  obtain ⟨p, -, rfl⟩ := mem_image.1 he
  exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, card_delTriple h1 p⟩,
    meetsTwo_delTriple p⟩

lemma isKGraph_allTriples : IsKGraph 3 (allTriples a) := by
  intro e he
  exact (mem_powersetCard.1 (mem_filter.1 he).1).2

lemma isKGraph_graph : IsKGraph 3 (graph a) :=
  isKGraph_allTriples.mono sdiff_subset

/-- "Every vertex lies in exactly three of the triples (8.2), namely in two of them as one of
the two vertices of the same set and in one of them as the third vertex." -/
lemma degree_deleted_singleton (h1 : (1 : ZMod a) ≠ 0) (v : Vtx a) :
    degree (deleted a) {v} = 3 := by
  have hne : ∀ x : ZMod 3, x - 1 ≠ x := by decide
  have key : (deleted a).filter (fun e => {v} ⊆ e) =
      ({v, (v.1, v.2 - 1), (v.1 - 1, v.2)} : Finset (Vtx a)).image delTriple := by
    ext e
    simp only [deleted, mem_filter, mem_image, mem_univ, true_and, singleton_subset_iff,
      mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨p, rfl⟩, hv⟩
      refine ⟨p, ?_, rfl⟩
      rcases mem_delTriple.1 hv with h | h | h
      · exact Or.inl h.symm
      · refine Or.inr (Or.inl ?_)
        rw [h]
        simp
      · refine Or.inr (Or.inr ?_)
        rw [h]
        simp
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, rfl⟩, ?_⟩
      rcases hp with rfl | rfl | rfl
      · simp [mem_delTriple]
      · simp [mem_delTriple]
      · simp [mem_delTriple]
  unfold degree
  rw [key, card_image_of_injective _ delTriple_injective, card_insert_of_notMem, card_pair]
  · intro h
    exact hne v.1 (congrArg Prod.fst h).symm
  · simp only [mem_insert, mem_singleton, not_or]
    constructor
    · intro h
      have h2 : v.2 = v.2 - 1 := congrArg Prod.snd h
      apply h1
      have h3 : v.2 - 1 + 1 = v.2 - 1 + 0 := by rw [sub_add_cancel, add_zero]; exact h2
      exact add_left_cancel h3
    · intro h
      exact hne v.1 (congrArg Prod.fst h).symm

/-- A deleted triple containing two vertices of different sets is determined by them. -/
lemma delTriple_pair {u v p : Vtx a} (hne : u.1 ≠ v.1) (hu : u ∈ delTriple p)
    (hv : v ∈ delTriple p) :
    (p = (u.1, v.2) ∧ v.1 = u.1 + 1) ∨ (p = (v.1, u.2) ∧ u.1 = v.1 + 1) := by
  obtain ⟨i, j⟩ := p
  rw [mem_delTriple] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all

/-- "Two vertices lie in at most one of the triples (8.2)" (for two vertices of different
sets, which is the case needed for the minimum codegree). -/
lemma degree_deleted_pair_le {u v : Vtx a} (hne : u.1 ≠ v.1) :
    degree (deleted a) {u, v} ≤ 1 := by
  have hcyc : ∀ x y : ZMod 3, y = x + 1 → x = y + 1 → False := by decide
  unfold degree
  rw [card_le_one]
  intro e he e' he'
  simp only [deleted, mem_filter, mem_image, mem_univ, true_and, insert_subset_iff,
    singleton_subset_iff] at he he'
  obtain ⟨⟨p, rfl⟩, hu, hv⟩ := he
  obtain ⟨⟨p', rfl⟩, hu', hv'⟩ := he'
  rcases delTriple_pair hne hu hv with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
    rcases delTriple_pair hne hu' hv' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · rfl
  · exact (hcyc _ _ h1 h2).elim
  · exact (hcyc _ _ h2 h1).elim
  · rfl

/-! ### Codegrees and degrees before the deletion -/

lemma card_filter_fst (A : Finset (ZMod 3)) :
    (univ.filter fun w : Vtx a => w.1 ∈ A).card = A.card * a := by
  have h : (univ.filter fun w : Vtx a => w.1 ∈ A) = A ×ˢ (univ : Finset (ZMod a)) := by
    ext w
    simp
  rw [h, card_product, card_univ, ZMod.card]

lemma card_image_fst_triple : ∀ x y z : ZMod 3,
    (({z, x, y} : Finset (ZMod 3)).card = 2 ↔ if x = y then z ≠ x else (z = x ∨ z = y)) := by
  decide

lemma insert_mem_allTriples {u v w : Vtx a} (huv : u ≠ v) (hw : w ∉ ({u, v} : Finset (Vtx a))) :
    insert w ({u, v} : Finset (Vtx a)) ∈ allTriples a ↔
      if u.1 = v.1 then w.1 ≠ u.1 else (w.1 = u.1 ∨ w.1 = v.1) := by
  unfold allTriples MeetsTwo
  rw [mem_filter, mem_powersetCard, image_insert, image_insert, image_singleton,
    card_image_fst_triple]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨subset_univ _, by rw [card_insert_of_notMem hw, card_pair huv]⟩, h⟩

/-- "Before the deletion, two vertices of the same set lie in `2a` common triples." -/
lemma degree_allTriples_pair_same {u v : Vtx a} (huv : u ≠ v) (h : u.1 = v.1) :
    degree (allTriples a) {u, v} = 2 * a := by
  have hc : ∀ x : ZMod 3, ({x}ᶜ : Finset (ZMod 3)).card = 2 := by decide
  rw [degree_eq_card_filter_insert (k := 3) (by norm_num) isKGraph_allTriples
    (by rw [card_pair huv])]
  have key : (univ.filter fun w : Vtx a => w ∉ ({u, v} : Finset (Vtx a)) ∧
      insert w ({u, v} : Finset (Vtx a)) ∈ allTriples a) =
      univ.filter fun w : Vtx a => w.1 ∈ ({u.1}ᶜ : Finset (ZMod 3)) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_compl, mem_singleton]
    constructor
    · rintro ⟨hw, hin⟩
      rw [insert_mem_allTriples huv hw, ite_eq_left h] at hin
      exact hin
    · intro hw
      have hw' : w ∉ ({u, v} : Finset (Vtx a)) := by
        simp only [mem_insert, mem_singleton, not_or]
        constructor
        · rintro rfl
          exact hw rfl
        · rintro rfl
          exact hw h.symm
      refine ⟨hw', ?_⟩
      rw [insert_mem_allTriples huv hw', ite_eq_left h]
      exact hw
  rw [key, card_filter_fst, hc]

/-- "Before the deletion, two vertices of different sets lie in `2a - 2` common triples." -/
lemma degree_allTriples_pair_diff {u v : Vtx a} (h : u.1 ≠ v.1) :
    degree (allTriples a) {u, v} = 2 * a - 2 := by
  have huv : u ≠ v := fun huv => h (congrArg Prod.fst huv)
  rw [degree_eq_card_filter_insert (k := 3) (by norm_num) isKGraph_allTriples
    (by rw [card_pair huv])]
  have key : (univ.filter fun w : Vtx a => w ∉ ({u, v} : Finset (Vtx a)) ∧
      insert w ({u, v} : Finset (Vtx a)) ∈ allTriples a) =
      (univ.filter fun w : Vtx a => w.1 ∈ ({u.1, v.1} : Finset (ZMod 3))) \ {u, v} := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨hw, hin⟩
      rw [insert_mem_allTriples huv hw, ite_eq_right h] at hin
      exact ⟨by simpa using hin, hw⟩
    · rintro ⟨hw1, hw⟩
      refine ⟨hw, ?_⟩
      rw [insert_mem_allTriples huv hw, ite_eq_right h]
      simpa using hw1
  have hsub : ({u, v} : Finset (Vtx a)) ⊆
      univ.filter fun w : Vtx a => w.1 ∈ ({u.1, v.1} : Finset (ZMod 3)) := by
    intro w hw
    rw [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp
  rw [key, card_sdiff_of_subset hsub, card_filter_fst, card_pair h, card_pair huv]

/-- "Before the deletion, every vertex lies in `2a(a-1) + 2\binom a2 = 3a(a-1)` triples." -/
lemma degree_allTriples_singleton (v : Vtx a) :
    degree (allTriples a) {v} = 3 * a * (a - 1) := by
  have h2 := sum_degree_pair (isKGraph_allTriples (a := a)) v
  have hval : ∀ u ∈ univ.erase v, degree (allTriples a) {u, v} =
      if u.1 = v.1 then 2 * a else 2 * a - 2 := by
    intro u hu
    have huv : u ≠ v := (mem_erase.1 hu).1
    by_cases h : u.1 = v.1
    · rw [ite_eq_left h, degree_allTriples_pair_same huv h]
    · rw [ite_eq_right h, degree_allTriples_pair_diff h]
  rw [sum_congr rfl hval, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h2
  -- the number of other vertices in the same set, and in the other two sets
  have hc1 : ((univ.erase v).filter fun u : Vtx a => u.1 = v.1).card = a - 1 := by
    have h : ((univ.erase v).filter fun u : Vtx a => u.1 = v.1) =
        (univ.filter fun w : Vtx a => w.1 ∈ ({v.1} : Finset (ZMod 3))).erase v := by
      ext u
      simp only [mem_filter, mem_erase, mem_univ, true_and, mem_singleton, and_true]
    rw [h, card_erase_of_mem (by simp), card_filter_fst, card_singleton, one_mul]
  have hc2 : ((univ.erase v).filter fun u : Vtx a => ¬ u.1 = v.1).card = 2 * a := by
    have hc : ∀ x : ZMod 3, ({x}ᶜ : Finset (ZMod 3)).card = 2 := by decide
    have h : ((univ.erase v).filter fun u : Vtx a => ¬ u.1 = v.1) =
        univ.filter fun w : Vtx a => w.1 ∈ ({v.1}ᶜ : Finset (ZMod 3)) := by
      ext u
      simp only [mem_filter, mem_erase, mem_univ, true_and, mem_compl, mem_singleton, and_true]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨fun huv => h (congrArg Prod.fst huv), h⟩
    rw [h, card_filter_fst, hc]
  rw [hc1, hc2] at h2
  have ha : 1 ≤ a := NeZero.one_le
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2 ⊢
  have h3 : 2 * (m + 1) - 2 = 2 * m := by omega
  rw [h3] at h2
  nlinarith

/-! ### Degrees and codegrees of `H` -/

/-- "`H` is regular with vertex degree `3a(a-1) - 3`." -/
lemma isRegular_graph (h1 : (1 : ZMod a) ≠ 0) : IsRegular (graph a) (3 * a * (a - 1) - 3) := by
  intro v
  unfold graph
  rw [degree_sdiff (deleted_subset h1), degree_allTriples_singleton,
    degree_deleted_singleton h1]

/-- "`δ_2(H) = 2a - 3 = 2n/3 - 3`." -/
lemma minCodegree_graph (ha : 4 ≤ a) (h1 : (1 : ZMod a) ≠ 0) :
    minCodegree 3 (graph a) = 2 * a - 3 := by
  have hcard : Fintype.card (Vtx a) = 3 * a := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  apply le_antisymm
  · -- the pair `{v_{0,0}, v_{1,0}}` lies in the deleted triple `{v_{0,0}, v_{0,1}, v_{1,0}}`
    have h01 : ((0, 0) : Vtx a).1 ≠ ((1, 0) : Vtx a).1 := by
      change (0 : ZMod 3) ≠ 1
      decide
    have hpair : (({(0, 0), (1, 0)} : Finset (Vtx a))).card = 3 - 1 := by
      rw [card_pair (fun h => h01 (congrArg Prod.fst h))]
    refine (minCodegree_le (graph a) hpair).trans ?_
    unfold graph
    rw [degree_sdiff (deleted_subset h1), degree_allTriples_pair_diff h01]
    have hge : 1 ≤ degree (deleted a) ({(0, 0), (1, 0)} : Finset (Vtx a)) := by
      unfold degree
      refine Finset.card_pos.2
        ⟨delTriple (0, 0), mem_filter.2 ⟨mem_image.2 ⟨(0, 0), mem_univ _, rfl⟩, ?_⟩⟩
      intro w hw
      rw [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [mem_delTriple]
    omega
  · apply le_minCodegree (by rw [hcard]; omega)
    intro S hS
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hS
    unfold graph
    rw [degree_sdiff (deleted_subset h1)]
    by_cases h : u.1 = v.1
    · -- same set: `2a` common triples before the deletion, at most three deleted
      rw [degree_allTriples_pair_same huv h]
      have h3 : degree (deleted a) {u, v} ≤ 3 :=
        (degree_anti (deleted a) (by simp : ({u} : Finset (Vtx a)) ⊆ {u, v})).trans
          (le_of_eq (degree_deleted_singleton h1 u))
      omega
    · rw [degree_allTriples_pair_diff h]
      have h3 := degree_deleted_pair_le (a := a) h
      omega

/-! ### The weights and the obstruction -/

/-- The function `f` of the paper: `f(1,2) = 1`, `f(2,1) = -1`, and `f(x,y) = 0` for all other
pairs. -/
def f (x y : ZMod 3) : ZMod 3 :=
  if x = 1 ∧ y = 2 then 1 else if x = 2 ∧ y = 1 then -1 else 0

/-- The number of vertices of `e` in the set `V_i`. -/
def cnt (e : Finset (Vtx a)) (i : ZMod 3) : ℕ :=
  (e.filter fun p => p.1 = i).card

/-- The weight of a triple: a triple with two vertices in `V_x` and one vertex in `V_y` has
weight `f(x, y)`.  (So the weight is `1` if `(x, y) = (1, 2)`, `-1` if `(x, y) = (2, 1)` and `0`
otherwise.) -/
def wt (e : Finset (Vtx a)) : ZMod 3 :=
  if cnt e 1 = 2 ∧ cnt e 2 = 1 then 1 else if cnt e 2 = 2 ∧ cnt e 1 = 1 then -1 else 0

lemma cnt_triple {p q r : Vtx a} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (i : ZMod 3) :
    cnt ({p, q, r} : Finset (Vtx a)) i =
      (if p.1 = i then 1 else 0) + ((if q.1 = i then 1 else 0) + (if r.1 = i then 1 else 0)) := by
  unfold cnt
  rw [card_filter, sum_insert (by simp [hpq, hpr]), sum_pair hqr]

lemma wt_formula : ∀ x y z : ZMod 3, ({x, y, z} : Finset (ZMod 3)).card = 2 →
    (if (if x = 1 then 1 else 0) + ((if y = 1 then 1 else 0) + (if z = 1 then 1 else 0)) = 2 ∧
        (if x = 2 then 1 else 0) + ((if y = 2 then 1 else 0) + (if z = 2 then 1 else 0)) = 1
      then (1 : ZMod 3)
      else if (if x = 2 then 1 else 0) + ((if y = 2 then 1 else 0) + (if z = 2 then 1 else 0)) = 2 ∧
        (if x = 1 then 1 else 0) + ((if y = 1 then 1 else 0) + (if z = 1 then 1 else 0)) = 1
      then -1 else 0) = f y z - f x y := by
  decide

/-- Equation (8.4): if three consecutive vertices of a tight cycle lie in the sets with indices
`x, y, z` (in this order), then the edge formed by them has weight `f(y,z) - f(x,y)`. -/
lemma wt_triple {p q r : Vtx a} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : MeetsTwo ({p, q, r} : Finset (Vtx a))) :
    wt ({p, q, r} : Finset (Vtx a)) = f q.1 r.1 - f p.1 q.1 := by
  unfold MeetsTwo at h
  rw [image_insert, image_insert, image_singleton] at h
  unfold wt
  rw [cnt_triple hpq hpr hqr, cnt_triple hpq hpr hqr]
  exact wt_formula p.1 q.1 r.1 h

/-- "The weights of the edges of every tight cycle in `H` sum to `0`." -/
lemma sum_wt_tightCycle {C : Finset (Finset (Vtx a))} (hC : IsTightCycle 3 C)
    (hsub : ∀ e ∈ C, MeetsTwo e) : ∑ e ∈ C, wt e = 0 := by
  obtain ⟨t, ht, c, hc, rfl⟩ := hC
  have : NeZero t := ⟨by omega⟩
  have hw : ∀ s : ZMod t, wt (cycWindow 3 c s) =
      f (c (s + 1)).1 (c (s + 1 + 1)).1 - f (c s).1 (c (s + 1)).1 := by
    intro s
    have hwin : cycWindow 3 c s = {c s, c (s + 1), c (s + 1 + 1)} := by
      ext v
      simp only [mem_cycWindow, mem_insert, mem_singleton]
      constructor
      · rintro ⟨j, hj, rfl⟩
        interval_cases j
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inl (by simp))
        · exact Or.inr (Or.inr (by norm_num [add_assoc]))
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by norm_num, by simp⟩
        · exact ⟨1, by norm_num, by simp⟩
        · exact ⟨2, by norm_num, by norm_num [add_assoc]⟩
    have hmeets := hsub (cycWindow 3 c s) (mem_cycEdges.2 ⟨s, rfl⟩)
    have h01 : (1 : ZMod t) ≠ 0 := by
      intro h
      have := natCast_inj_of_lt (t := t) (a := 1) (b := 0) (by omega) (by omega) (by simpa using h)
      omega
    have h02 : (1 : ZMod t) + 1 ≠ 0 := by
      intro h
      have := natCast_inj_of_lt (t := t) (a := 2) (b := 0) (by omega) (by omega)
        (by push_cast; rw [← h]; norm_num)
      omega
    rw [hwin] at hmeets ⊢
    refine wt_triple ?_ ?_ ?_ hmeets
    · intro h
      have h' := hc h
      exact h01 (by simpa using h'.symm)
    · intro h
      have h' := hc h
      apply h02
      have h'' : s + (1 + 1) = s + 0 := by rw [add_zero, ← add_assoc]; exact h'.symm
      exact add_left_cancel h''
    · intro h
      have h' := hc h
      exact h01 (by simpa using h'.symm)
  rw [cycEdges_eq_image_univ,
    sum_image (fun x _ y _ h => cycWindow_injective hc (by norm_num) (by omega) h)]
  simp only [hw]
  rw [sum_sub_distrib]
  have hshift := Equiv.sum_comp (Equiv.addRight (1 : ZMod t))
    (fun s => f (c s).1 (c (s + 1)).1)
  simp only [Equiv.coe_addRight] at hshift
  rw [hshift, sub_self]

/-- The reflection `v_{i,j} ↦ v_{-i,j}`, which exchanges `V_1` and `V_2`. -/
def negFst : Vtx a ≃ Vtx a :=
  (Equiv.neg (ZMod 3)).prodCongr (Equiv.refl _)

lemma cnt_map_negFst (e : Finset (Vtx a)) (i : ZMod 3) :
    cnt (e.map negFst.toEmbedding) i = cnt e (-i) := by
  unfold cnt
  rw [filter_map, card_map]
  congr 1
  ext p
  simp only [mem_filter, Function.comp_apply, Equiv.coe_toEmbedding, negFst,
    Equiv.prodCongr_apply, Prod.map_fst, Equiv.neg_apply]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, by rw [← h, neg_neg]⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, by rw [h, neg_neg]⟩

lemma wt_map_negFst (e : Finset (Vtx a)) : wt (e.map negFst.toEmbedding) = - wt e := by
  have c1 : cnt (e.map negFst.toEmbedding) 1 = cnt e 2 := by
    rw [cnt_map_negFst, show (-1 : ZMod 3) = 2 from by decide]
  have c2 : cnt (e.map negFst.toEmbedding) 2 = cnt e 1 := by
    rw [cnt_map_negFst, show (-2 : ZMod 3) = 1 from by decide]
  unfold wt
  rw [c1, c2]
  by_cases hA : cnt e 1 = 2 ∧ cnt e 2 = 1 <;> by_cases hB : cnt e 2 = 2 ∧ cnt e 1 = 1
  · exfalso
    omega
  · simp [hA]
  · simp [hB]
  · simp [hA, hB]

lemma map_negFst_mem_allTriples {e : Finset (Vtx a)} (he : e ∈ allTriples a) :
    e.map negFst.toEmbedding ∈ allTriples a := by
  unfold allTriples MeetsTwo at he ⊢
  rw [mem_filter, mem_powersetCard] at he ⊢
  refine ⟨⟨subset_univ _, by rw [card_map]; exact he.1.2⟩, ?_⟩
  have himg : (e.map negFst.toEmbedding).image Prod.fst = (e.image Prod.fst).image Neg.neg := by
    ext x
    simp only [mem_image, mem_map, Equiv.coe_toEmbedding, negFst, Equiv.prodCongr_apply]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  rw [himg, card_image_of_injective _ neg_injective]
  exact he.2

lemma negFst_negFst (p : Vtx a) : negFst (negFst p) = p := by
  obtain ⟨i, j⟩ := p
  simp [negFst]

lemma map_negFst_map_negFst (e : Finset (Vtx a)) :
    (e.map negFst.toEmbedding).map negFst.toEmbedding = e := by
  ext p
  simp only [mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [negFst_negFst]
    exact hq
  · intro hp
    exact ⟨_, ⟨p, hp, rfl⟩, negFst_negFst p⟩

/-- "Before the deletion, there are as many triples of weight `1` as of weight `-1`." -/
lemma sum_wt_allTriples : ∑ e ∈ allTriples a, wt e = 0 := by
  have h : ∑ e ∈ allTriples a, wt e = ∑ e ∈ allTriples a, wt (e.map negFst.toEmbedding) := by
    apply sum_nbij' (fun e => e.map negFst.toEmbedding) (fun e => e.map negFst.toEmbedding)
    · intro e he
      exact map_negFst_mem_allTriples he
    · intro e he
      exact map_negFst_mem_allTriples he
    · intro e _
      exact map_negFst_map_negFst e
    · intro e _
      exact map_negFst_map_negFst e
    · intro e _
      rw [map_negFst_map_negFst]
  simp only [wt_map_negFst, sum_neg_distrib] at h
  have key : ∀ x : ZMod 3, x = -x → x = 0 := by decide
  exact key _ h

/-- "(8.2) contains exactly `a` triples of weight `1` and no triple of weight `-1`." -/
lemma sum_wt_deleted (h1 : (1 : ZMod a) ≠ 0) : ∑ e ∈ deleted a, wt e = (a : ZMod 3) := by
  have hne : ∀ x : ZMod 3, x + 1 ≠ x := by decide
  have hf0 : ∀ x : ZMod 3, f x x = 0 := by decide
  have hf1 : ∑ i : ZMod 3, f i (i + 1) = 1 := by decide
  have hw : ∀ p : Vtx a, wt (delTriple p) = f p.1 (p.1 + 1) := by
    intro p
    have h := wt_triple (p := p) (q := (p.1, p.2 + 1)) (r := (p.1 + 1, p.2))
      (by
        intro h
        have h2 : p.2 = p.2 + 1 := congrArg Prod.snd h
        exact h1 (by simpa using h2.symm))
      (fun h => hne p.1 (congrArg Prod.fst h).symm)
      (fun h => hne p.1 (congrArg Prod.fst h).symm)
      (meetsTwo_delTriple p)
    rw [show delTriple p = {p, (p.1, p.2 + 1), (p.1 + 1, p.2)} from rfl, h, hf0, sub_zero]
  unfold deleted
  rw [sum_image (fun x _ y _ h => delTriple_injective h)]
  simp only [hw]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [← mul_sum, hf1, mul_one]

/-- Equation (8.3): "the weights of the edges of `H` sum to `-a`." -/
lemma sum_wt_graph (h1 : (1 : ZMod a) ≠ 0) : ∑ e ∈ graph a, wt e = -(a : ZMod 3) := by
  have h := sum_sdiff (f := wt) (deleted_subset (a := a) h1)
  rw [sum_wt_allTriples, sum_wt_deleted h1] at h
  unfold graph
  exact eq_neg_of_add_eq_zero_left h

/-- "`H` has no decomposition into tight cycles." -/
theorem not_hasTightCycleDecomposition (ha : ¬ 3 ∣ a) (h1 : (1 : ZMod a) ≠ 0) :
    ¬ HasTightCycleDecomposition 3 (graph a) := by
  rintro ⟨𝒞, hcyc, hdisj, hunion⟩
  have hsum0 : ∑ e ∈ graph a, wt e = 0 := by
    rw [← hunion, sum_biUnion hdisj]
    apply sum_eq_zero
    intro C hC
    apply sum_wt_tightCycle (hcyc C hC)
    intro e he
    have heg : e ∈ graph a := by
      rw [← hunion]
      exact mem_biUnion.2 ⟨C, hC, he⟩
    exact (mem_filter.1 (mem_sdiff.1 heg).1).2
  rw [sum_wt_graph h1] at hsum0
  have h0 : (a : ZMod 3) = 0 := neg_eq_zero.1 hsum0
  exact ha ((ZMod.natCast_eq_zero_iff a 3).1 h0)

end Prop15

/-- **Proposition 1.5** (Section 8). -/
theorem proposition_1_5 : Proposition_1_5 := by
  intro a ha h3
  have : NeZero a := ⟨by omega⟩
  have h1 : (1 : ZMod a) ≠ 0 := by
    intro h
    have h' : ((1 : ℕ) : ZMod a) = 0 := by simpa using h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd one_pos h'
    omega
  refine ⟨Prop15.Vtx a, inferInstance, inferInstance, Prop15.graph a, ?_, Prop15.isKGraph_graph,
    Prop15.isRegular_graph h1, ?_, Prop15.not_hasTightCycleDecomposition h3 h1⟩
  · rw [Fintype.card_prod, ZMod.card, ZMod.card]
  · rw [Prop15.minCodegree_graph ha h1]
    omega

end TCF
