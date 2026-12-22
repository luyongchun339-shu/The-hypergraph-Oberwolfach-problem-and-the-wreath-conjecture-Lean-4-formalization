/-
The testers in the proof of Lemma 2.1, Section 9 of Fan and Lu.
-/
module

public import TightCycleFactors.Section9
public import TightCycleFactors.Section2Statements
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

set_option linter.unusedSectionVars false
open Finset
noncomputable section
namespace TCF.Packing
variable {k : ℕ} {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

open Classical in
/-- For a sequence of distinct vertices, the tester weight counts all edges containing it. -/
def weight (H : Finset (Finset V)) (x : Fin (k-1) → V) : ℝ :=
  ∑ e ∈ H, if Function.Injective x ∧ ∀ l, x l ∈ e then 1 else 0

lemma weight_eq (H : Finset (Finset V)) (x : Fin (k-1) → V) (hx : Function.Injective x) :
    weight (k := k) H x = degree H (univ.image x) := by
  classical
  unfold weight degree
  rw [sum_boole]
  congr 2
  ext e
  simp [hx, image_subset_iff]

lemma choose_pred_self (hk : 1 ≤ k) : k.choose (k-1) = k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  exact Nat.choose_succ_self_right _

open Classical in
lemma card_sequences (hk : 1 ≤ k) {e : Finset V} (he : e.card = k) :
    (univ.filter fun x : Fin (k-1) → V => Function.Injective x ∧ ∀ l, x l ∈ e).card =
      k.factorial := by
  have hcard : (univ : Finset (Fin (k-1) ↪ e)).card = k.factorial := by
    rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, he,
      Nat.descFactorial_eq_factorial_mul_choose, choose_pred_self hk, mul_comm]
    exact Nat.mul_factorial_pred (by omega)
  rw [← hcard]
  symm
  refine card_bij (fun f _ l => (f l).val) ?_ ?_ ?_
  · exact fun f _ => mem_filter.mpr ⟨mem_univ _, Subtype.val_injective.comp f.injective,
      fun l => (f l).property⟩
  · intro f _ g _ h
    ext l
    exact congrFun h l
  · intro x hx
    obtain ⟨_, hi, hm⟩ := mem_filter.mp hx
    let f : Fin (k-1) ↪ e := ⟨fun l => ⟨x l, hm l⟩, fun _ _ h => hi (congrArg Subtype.val h)⟩
    exact ⟨f, mem_univ _, rfl⟩

lemma sum_weight (hk : 1 ≤ k) {H : Finset (Finset V)} (hH : IsKGraph k H) :
    ∑ x, weight (k := k) H x = (k.factorial : ℝ) * H.card := by
  classical
  unfold weight
  rw [sum_comm]
  simp_rw [sum_boole]
  rw [sum_congr rfl (fun e he => congrArg Nat.cast (card_sequences hk (hH e he)) :
    ∀ e ∈ H, _ = (k.factorial : ℝ)), sum_const, nsmul_eq_mul, mul_comm]

abbrev Idx (k : ℕ) (V : Type) [Fintype V] :=
  ↥(powersetCard (k-1) (univ : Finset V))

def enum (S : Idx k V) : Fin (k-1) ≃ S.val :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (mem_powersetCard.mp S.property).2)).symm

def tester (hk : 3 ≤ k) (F : I → TightCycleFactor k V) (S : Idx k V) : EJ.Tester k I V where
  j := k - 1
  one_le_j := by omega
  j_le := le_rfl
  c := fun l => (enum S l).1
  c_injective := Subtype.val_injective.comp (enum S).injective
  w := fun i => weight (k := k) (F i).edges
  w_nonneg := by
    intro i x
    unfold weight
    exact sum_nonneg (fun e _ => by split <;> simp)
  w_eq_zero_of_not_injective := by
    intro i x h
    simp [weight, h]

lemma tester_isFor (hk : 3 ≤ k) (F : I → TightCycleFactor k V) (S : Idx k V) :
    (tester hk F S).IsFor (fun i => (F i).edges) := by
  intro _ i x hx
  change weight (k := k) (F i).edges x = 0
  unfold weight
  refine sum_eq_zero fun e he => ite_eq_right (fun h => hx ⟨e, he, h.2⟩)

lemma tester_weight_le (hk : 3 ≤ k) (F : I → TightCycleFactor k V) (S : Idx k V)
    (i : I) (x : Fin (k-1) → V) : (tester hk F S).w i x ≤ (k : ℝ) := by
  by_cases hi : Function.Injective x
  · change weight (k := k) (F i).edges x ≤ _
    rw [weight_eq _ _ hi]
    exact_mod_cast (F i).degree_edges_le (S := univ.image x) (by omega)
      ⟨x ⟨0, by omega⟩, mem_image_of_mem _ (mem_univ _)⟩
  · rw [(tester hk F S).w_eq_zero_of_not_injective i x hi]
    positivity

lemma tester_total (hk : 3 ≤ k) (F : I → TightCycleFactor k V) (S : Idx k V) :
    (tester hk F S).total = (k.factorial : ℝ) * (Fintype.card I * (Fintype.card V : ℝ)) := by
  change ∑ i, ∑ x, weight (k := k) (F i).edges x = _
  simp_rw [fun i => sum_weight (by omega) (F i).isKGraph_edges,
    fun i => (F i).card_edges (by omega)]
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

def mapped (F : I → TightCycleFactor k V) (φ : I → (V ≃ V)) (i : I) :=
  (F i).edges.image (Finset.map (φ i).toEmbedding)

lemma tester_value (hk : 3 ≤ k) (F : I → TightCycleFactor k V) (S : Idx k V)
    (φ : I → (V ≃ V)) (hφ : ∀ i j, i ≠ j → Disjoint (mapped F φ i) (mapped F φ j)) :
    (tester hk F S).value φ = degree (univ.biUnion (mapped F φ)) S.val := by
  classical
  rw [degree_biUnion _ _ (fun i _ j _ => hφ i j), Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold mapped
  rw [degree_image_map']
  let x := fun l => (φ i).symm (enum S l).val
  have hx : Function.Injective x :=
    (φ i).symm.injective.comp (Subtype.val_injective.comp (enum S).injective)
  change weight (k := k) (F i).edges x = _
  rw [weight_eq _ _ hx]
  have he : univ.image x = S.val.map (φ i).symm.toEmbedding := by
    ext v
    rw [mem_image, mem_map]
    constructor
    · rintro ⟨l, _, rfl⟩
      exact ⟨_, (enum S l).property, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(enum S).symm ⟨w, hw⟩, mem_univ _, ?_⟩
      simp [x]
  rw [he]

end TCF.Packing

