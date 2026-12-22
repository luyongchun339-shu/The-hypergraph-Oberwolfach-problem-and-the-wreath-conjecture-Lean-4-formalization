/-
Counting admissible assignments on the actual vertex set of the
partite complex. Values outside it stay fixed throughout the recursion,
so restriction at the end preserves the entire lower bound.
-/
module

public import TightCycleFactors.KExtStep

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TCF.Design.TemplateSystem.KExt

variable {k q h : ℕ} {T : TemplateSystem k} {P : T.Pad q} {U : Type}
  [Fintype U] [DecidableEq U] {cl : U → T.Cls} {τ : T.Tmpl}
  {H : Finset (T.CEdge U)} {Z W : Finset (X q h)} {φ : X q h → U}

omit [Fintype U] in
lemma insert_fits (hv : fits P cl Z φ) {x : X q h} (hx : x ∉ Z) {v : U}
    (hcl : cl v = P.cls x.1) (hu : v ∉ Z.image φ) :
    fits P cl (insert x Z) (Function.update φ x v) := by
  have hf (z) (hz : z ∈ Z) : Function.update φ x v z = φ z :=
    Function.update_of_ne (ne_of_mem_of_not_mem hz hx) _ _
  constructor
  · rw [coe_insert, Set.injOn_insert (show x ∉ (Z : Set _) from hx)]
    refine ⟨hv.1.congr (fun z hz => (hf z hz).symm), ?_⟩
    rintro ⟨z, hz, he⟩
    rw [hf z hz, Function.update_self] at he
    exact hu (mem_image.mpr ⟨z,hz,he⟩)
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simpa using hcl
    rw [hf z hz, hv.2 z hz]

def solutions (P : T.Pad q) (cl : U → T.Cls) (H : Finset (T.CEdge U))
    (τ : T.Tmpl) (W Z : Finset (X q h)) (φ : X q h → U) : Finset (X q h → U) :=
  univ.filter fun g =>
    (∀ z ∈ Z, g z = φ z) ∧ (∀ z ∉ W, g z = φ z) ∧ fits P cl W g ∧
    ∀ r : T.Requirement τ h, r.clones.image (label P τ) ⊆ W →
      ¬ r.clones.image (label P τ) ⊆ Z → r.edge (g ∘ label P τ) ∈ H

/-- Products of the one-step lower bounds count distinct completions
because branches fixing different values at the next clone are disjoint. -/
lemma count_solutions {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ Y : Finset (X q h), ∀ f, fits P cl Y f →
      ∀ x, x ∉ Y → b ≤ ((options P cl H τ Y f x).card : ℝ))
    {Z : Finset (X q h)} {φ : X q h → U} (hZ : Z ⊆ W) (hv : fits P cl Z φ) :
    b ^ (W \ Z).card ≤ ((solutions P cl H τ W Z φ).card : ℝ) := by
  by_cases hW : W ⊆ Z
  · have hm : φ ∈ solutions P cl H τ W Z φ := by
      refine (FinProb.mem_filter' _).mpr ⟨mem_univ _, fun _ _ => rfl,
        fun _ _ => rfl, (show fits P cl W φ from (Subset.antisymm hZ hW) ▸ hv), ?_⟩
      exact fun _ hr hn => (hn (hr.trans hW)).elim
    rw [sdiff_eq_empty_iff_subset.mpr hW, card_empty, pow_zero]
    exact_mod_cast (show 1 ≤ (solutions P cl H τ W Z φ).card from card_pos.mpr ⟨φ, hm⟩)
  obtain ⟨x, hxW, hx⟩ := not_subset.mp hW
  let S := options P cl H τ Z φ x
  let F (v : U) := solutions P cl H τ W (insert x Z) (Function.update φ x v)
  have hins : insert x Z ⊆ W := insert_subset hxW hZ
  have hcard : (W \ Z).card = (W \ insert x Z).card + 1 := by
    rw [card_sdiff_of_subset hZ, card_sdiff_of_subset hins, card_insert_of_notMem hx]
    have := card_le_card hins
    rw [card_insert_of_notMem hx] at this
    omega
  have hrec (v : U) (hvs : v ∈ S) :
      b ^ (W \ insert x Z).card ≤ ((F v).card : ℝ) := by
    obtain ⟨-, hcl, hu, -⟩ := (FinProb.mem_filter' _).mp hvs
    exact count_solutions hb hs hins (insert_fits hv hx hcl hu)
  have hdis : (S : Set U).PairwiseDisjoint F := by
    intro u _ v _ huv
    refine disjoint_left.mpr fun g hg hg' => huv ?_
    have h1 := ((FinProb.mem_filter' _).mp hg).2.1 x (mem_insert_self _ _)
    have h2 := ((FinProb.mem_filter' _).mp hg').2.1 x (mem_insert_self _ _)
    simpa using h1.symm.trans h2
  have hsub : S.biUnion F ⊆ solutions P cl H τ W Z φ := by
    intro g hg
    obtain ⟨v,hvs,hvg⟩ := mem_biUnion.mp hg
    obtain ⟨-, ha, hout, hf, hr⟩ := (FinProb.mem_filter' _).mp hvg
    refine (FinProb.mem_filter' _).mpr ⟨mem_univ _, ?_, ?_, hf, ?_⟩
    · intro z hz
      rw [ha z (mem_insert_of_mem hz), Function.update_of_ne (ne_of_mem_of_not_mem hz hx)]
    · intro z hz
      rw [hout z hz, Function.update_of_ne (ne_of_mem_of_not_mem hxW hz).symm]
    · intro r hw hn
      by_cases hr' : r.clones.image (label P τ) ⊆ insert x Z
      · obtain ⟨z,hz,hz'⟩ := not_subset.mp hn
        have hzx := (mem_insert.mp (hr' hz)).resolve_right hz'
        subst z
        have he : r.edge (g ∘ label P τ) = r.edge (Function.update φ x v ∘ label P τ) :=
          Prod.ext (image_congr (fun _ hy => ha _ (hr' (mem_image_of_mem _ hy)))) rfl
        rw [he]
        exact ((FinProb.mem_filter' _).mp hvs).2.2.2 r hz hr'
      exact hr r hw hr'
  calc
    _ = b * b ^ (W \ insert x Z).card := by rw [hcard,pow_succ']
    _ ≤ (S.card : ℝ) * b ^ (W \ insert x Z).card :=
      mul_le_mul_of_nonneg_right (hs Z φ hv x hx) (by positivity)
    _ = ∑ _v ∈ S, b ^ (W \ insert x Z).card := by simp
    _ ≤ ∑ v ∈ S, ((F v).card : ℝ) := sum_le_sum hrec
    _ = ((S.biUnion F).card : ℝ) := by rw [card_biUnion hdis, Nat.cast_sum]
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)
termination_by (W \ Z).card
decreasing_by omega

/-- Restricting full functions to the vertices of the complex incurs no
loss in the count, since all functions agree outside this vertex set. -/
lemma count_restrict (B : (W → U) → Prop)
    (hB : ∀ g ∈ solutions P cl H τ W Z φ, B (fun z => g z.1)) :
    (solutions P cl H τ W Z φ).card ≤ Nat.card {g : W → U // B g} := by
  let R := solutions P cl H τ W Z φ
  let f : R → {g : W → U // B g} := fun g => ⟨fun z => g.1 z.1, hB g.1 g.2⟩
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ W
    · exact congrFun (congrArg Subtype.val he) ⟨z, hz⟩
    exact (((FinProb.mem_filter' _).mp a.2).2.2.1 z hz).trans
      (((FinProb.mem_filter' _).mp b.2).2.2.1 z hz).symm
  have h := Nat.card_le_card_of_injective f hi
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at h

end TCF.Design.TemplateSystem.KExt
