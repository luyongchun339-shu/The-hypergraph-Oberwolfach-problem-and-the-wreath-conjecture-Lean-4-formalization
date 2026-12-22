/-
Counts for the isolated positions added in the proof of Lemma 9.3.
-/
module

public import TightCycleFactors.KBase
public import TightCycleFactors.FinProb
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TCF.Design.TemplateSystem
namespace Padding

variable {k q : ℕ} {T : TemplateSystem k} {P : T.Pad q}
  {U : Type} [Fintype U] [DecidableEq U] {cl : U → T.Cls}

def covers (T : TemplateSystem k) (P : T.Pad q) (cl : U → T.Cls)
    (Z : Finset (Fin q)) (ψ : Fin q → U) : Finset (T.Top P cl) :=
  univ.filter fun φ => ∀ x ∈ Z, φ.val x = ψ x

/-- Extend a partial injection, avoiding at most q already used vertices per step. -/
lemma covers_lower {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ κ, b + q ≤ ((univ.filter fun u => cl u = κ).card : ℝ))
    (Z : Finset (Fin q)) (ψ : Fin q → U)
    (hi : Set.InjOn ψ (Z : Set _)) (hcl : ∀ x ∈ Z, cl (ψ x) = P.cls x) :
    b ^ Zᶜ.card ≤ ((covers T P cl Z ψ).card : ℝ) := by
  by_cases hZ : Z = univ
  · subst Z
    let φ : T.Top P cl := ⟨ψ, fun x y => hi (mem_univ x) (mem_univ y),
      fun x => hcl x (mem_univ x)⟩
    have hm : φ ∈ covers T P cl univ ψ :=
      (FinProb.mem_filter' _).mpr ⟨mem_univ _, fun _ _ => rfl⟩
    simpa using (show (1 : ℝ) ≤ ((covers T P cl univ ψ).card : ℝ) by
      exact_mod_cast card_pos.mpr ⟨φ, hm⟩)
  obtain ⟨x, -, hx⟩ := not_subset.mp (ssubset_univ_iff.mpr hZ).2
  let A := univ.filter fun u => cl u = P.cls x
  let S := A \ Z.image ψ
  let F := fun v => covers T P cl (insert x Z) (Function.update ψ x v)
  have hS : b ≤ (S.card : ℝ) := by
    have hq : (Z.image ψ).card ≤ q :=
      card_image_le.trans ((card_le_univ _).trans (Fintype.card_fin q).le)
    have hA : A ⊆ S ∪ Z.image ψ := by
      intro u hu
      by_cases h : u ∈ Z.image ψ
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hu,h⟩)
    have hc' : (A.card : ℝ) ≤ S.card + (q : ℝ) := by
      exact_mod_cast (card_le_card hA).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left hq _))
    exact le_of_add_le_add_right ((hc (P.cls x)).trans hc')
  have hcard : Zᶜ.card = (insert x Z)ᶜ.card + 1 := by
    rw [card_compl, card_compl, card_insert_of_notMem hx]
    have := card_lt_card (ssubset_univ_iff.mpr hZ)
    rw [card_univ] at this
    omega
  have hf (v : U) (z) (hz : z ∈ Z) : Function.update ψ x v z = ψ z :=
    Function.update_of_ne (ne_of_mem_of_not_mem hz hx) _ _
  have hrec (v : U) (hvs : v ∈ S) :
      b ^ (insert x Z)ᶜ.card ≤ ((F v).card : ℝ) := by
    obtain ⟨hv, hu⟩ := mem_sdiff.mp hvs
    apply covers_lower hb hc (insert x Z) (Function.update ψ x v)
    · rw [coe_insert, Set.injOn_insert (show x ∉ (Z : Set _) from hx)]
      refine ⟨hi.congr (fun z hz => (hf v z hz).symm), ?_⟩
      rintro ⟨z, hz, he⟩
      rw [hf v z hz, Function.update_self] at he
      exact hu (mem_image.mpr ⟨z,hz,he⟩)
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · rw [Function.update_self]
        exact (mem_filter.mp hv).2
      rw [hf v z hz, hcl z hz]
  have hdis : (S : Set U).PairwiseDisjoint F := by
    intro u _ v _ huv
    refine disjoint_left.mpr fun φ hφ hφ' => huv ?_
    have h1 := ((FinProb.mem_filter' _).mp hφ).2 x (mem_insert_self _ _)
    have h2 := ((FinProb.mem_filter' _).mp hφ').2 x (mem_insert_self _ _)
    simpa using h1.symm.trans h2
  have hsub : S.biUnion F ⊆ covers T P cl Z ψ := by
    intro φ hφ
    obtain ⟨v, -, hφ⟩ := mem_biUnion.mp hφ
    refine (FinProb.mem_filter' _).mpr ⟨mem_univ _, fun z hz => ?_⟩
    exact (((FinProb.mem_filter' _).mp hφ).2 z (mem_insert_of_mem hz)).trans (hf v z hz)
  calc
    _ = b * b ^ (insert x Z)ᶜ.card := by rw [hcard,pow_succ']
    _ ≤ (S.card : ℝ) * b ^ (insert x Z)ᶜ.card :=
      mul_le_mul_of_nonneg_right hS (by positivity)
    _ = ∑ _v ∈ S, b ^ (insert x Z)ᶜ.card := by simp
    _ ≤ ∑ v ∈ S, ((F v).card : ℝ) := sum_le_sum hrec
    _ = ((S.biUnion F).card : ℝ) := by rw [card_biUnion hdis, Nat.cast_sum]
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)
termination_by Zᶜ.card
decreasing_by omega

/-- The images on the unrestricted positions determine the completion. -/
lemma covers_upper (Z : Finset (Fin q)) (ψ : Fin q → U) :
    ((covers T P cl Z ψ).card : ℝ) ≤ (Fintype.card U : ℝ) ^ Zᶜ.card := by
  let f : T.Top P cl → (↥(Zᶜ) → U) := fun φ i => φ.val i
  have hi : Set.InjOn f (covers T P cl Z ψ : Set _) := by
    intro φ hφ χ hχ he
    apply Subtype.ext
    funext i
    by_cases h : i ∈ Z
    · exact (((FinProb.mem_filter' _).mp hφ).2 i h).trans (((FinProb.mem_filter' _).mp hχ).2 i h).symm
    · exact congrFun he ⟨i, mem_compl.mpr h⟩
  have h := card_le_univ ((covers T P cl Z ψ).image f)
  rw [card_image_of_injOn hi, Fintype.card_fun, Fintype.card_coe] at h
  exact_mod_cast h

/-- Bounds on the number of full placements above an original placement. -/
lemma fiber_size (T : TemplateSystem k) (P : T.Pad q) (cl : U → T.Cls)
    {b : ℝ} (hb : 0 < b)
    (hc : ∀ κ, b + q ≤ ((univ.filter fun u => cl u = κ).card : ℝ))
    (hu : Nonempty U) (τ : T.Tmpl) (φ : T.Placement cl τ) :
    b ^ (q - Fintype.card (T.Pos τ)) ≤
      ((univ.filter fun ψ : T.Top P cl => T.cut P cl τ ψ = φ).card : ℝ) ∧
    ((univ.filter fun ψ : T.Top P cl => T.cut P cl τ ψ = φ).card : ℝ) ≤
      (Fintype.card U : ℝ) ^ (q - Fintype.card (T.Pos τ)) := by
  let e := P.emb τ
  let Z := univ.map e
  let ψ := Function.extend e φ.val (fun _ => Classical.choice hu)
  have hψ (i) : ψ (e i) = φ.val i := e.injective.extend_apply _ _ _
  have hi : Set.InjOn ψ (Z : Set _) := by
    intro i hi j hj h
    obtain ⟨a, -, rfl⟩ := mem_map.mp hi
    obtain ⟨a', -, rfl⟩ := mem_map.mp hj
    rw [hψ, hψ] at h
    exact congrArg e (φ.property.1 h)
  have hcl (x) (hx : x ∈ Z) : cl (ψ x) = P.cls x := by
    obtain ⟨a, -, rfl⟩ := mem_map.mp hx
    rw [hψ, φ.property.2]
    exact (P.same τ a).symm
  have hset : (univ.filter fun χ : T.Top P cl => T.cut P cl τ χ = φ) =
      covers T P cl Z ψ := by
    ext χ
    simp only [covers, mem_filter, mem_univ, true_and]
    constructor
    · intro h i hi
      obtain ⟨a, -, rfl⟩ := mem_map.mp hi
      rw [hψ]
      exact congrFun (congrArg Subtype.val h) a
    · intro h
      exact Subtype.ext (funext fun i => (h (e i) (mem_map_of_mem _ (mem_univ i))).trans (hψ i))
  have he : Zᶜ.card = q - Fintype.card (T.Pos τ) := by
    rw [card_compl, Fintype.card_fin, show Z = univ.map e from rfl, card_map, card_univ]
  rw [hset, ← he]
  exact ⟨covers_lower hb.le hc Z ψ hi hcl, covers_upper Z ψ⟩

end Padding
end TCF.Design.TemplateSystem
