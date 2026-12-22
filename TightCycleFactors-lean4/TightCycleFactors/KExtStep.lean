/-
From the extension hypothesis of Lemma 9.3 to a one-clone bound on
the padded labels. For an original clone, fix all the other original
clones in advance and invoke the hypothesis with just one missing clone.
-/
module

public import TightCycleFactors.KBase
public import TightCycleFactors.Completion

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TCF.Design.TemplateSystem.KExt

open Completion

variable {k q h n : ℕ} {T : TemplateSystem k} {P : T.Pad q} {U : Type}
  [Fintype U] [DecidableEq U] {cl : U → T.Cls} {τ : T.Tmpl}
  {H : Finset (T.CEdge U)} {c : ℝ}

/-- With sufficiently many vertices in each class, place the remaining
clones without checking edges. -/
lemma fill_original (hs : ∀ κ, Fintype.card (T.Clone τ h) ≤
    (univ.filter fun u => cl u = κ).card)
    {Z : Finset (T.Clone τ h)} {φ : T.Clone τ h → U} (hv : Valid cl Z φ) :
    ∃ g, Valid cl (univ : Finset (T.Clone τ h)) g ∧ ∀ z ∈ Z, g z = φ z := by
  by_cases he : Z = univ
  · exact ⟨φ, he ▸ hv, fun _ _ => rfl⟩
  obtain ⟨x, -, hx⟩ := not_subset.mp (ssubset_univ_iff.mpr he).2
  have hz := card_lt_card (ssubset_univ_iff.mpr he)
  rw [card_univ] at hz
  have hlt : (Z.image φ).card < (univ.filter fun u => cl u = T.cls τ x.1).card :=
    card_image_le.trans_lt (hz.trans_le (hs _))
  obtain ⟨v, hv', hu⟩ := not_subset.mp (fun hs' => hlt.not_ge (card_le_card hs'))
  obtain ⟨g, hg, hag⟩ := fill_original hs (valid_update hv hx (mem_filter.mp hv').2 hu)
  refine ⟨g, hg, fun z hz' => ?_⟩
  rw [hag z (mem_insert_of_mem hz'), Function.update_of_ne (ne_of_mem_of_not_mem hz' hx)]
termination_by Zᶜ.card
decreasing_by
  have hz' := card_lt_card (ssubset_univ_iff.mpr he)
  rw [card_univ] at hz'
  rw [card_compl, card_compl, card_insert_of_notMem hx]
  omega

/-- Restricting the extension hypothesis to a single unplaced clone
avoids a loss that would depend on the number of unplaced clones. -/
lemma original_step (hs : ∀ κ, Fintype.card (T.Clone τ h) ≤
    (univ.filter fun u => cl u = κ).card)
    (he : T.Extension cl h c n H)
    {Z : Finset (T.Clone τ h)} {φ : T.Clone τ h → U} (hv : Valid cl Z φ)
    {x : T.Clone τ h} (hx : x ∉ Z) :
    c * n ≤ ((choices cl H (fun _ => True) Z φ x).card : ℝ) := by
  obtain ⟨g, hg, hag⟩ := fill_original hs hv
  let Y := ({x} : Finset (T.Clone τ h))ᶜ
  have hY (z) : z ∈ Y ↔ z ≠ x := by simp [Y]
  have hz : Z ⊆ Y := fun z h => (hY z).mpr (ne_of_mem_of_not_mem h hx)
  have ha := he τ Set.univ Y g (hg.1.mono (subset_univ _)) (fun z _ => hg.2 z (mem_univ z))
  rw [show Yᶜ = {x} by simp [Y], card_singleton, pow_one] at ha
  apply ha.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun f => f x)
  · intro f hf
    obtain ⟨-, hfg, hi, hc, hr⟩ := (FinProb.mem_filter' _).mp hf
    have hfφ (z) (h : z ∈ Z) : f z = φ z := (hfg z (hz h)).trans (hag z h)
    refine (FinProb.mem_filter' _).mpr ⟨mem_univ _, hc _, ?_, ?_⟩
    · intro hm
      obtain ⟨z, h, heq⟩ := mem_image.mp hm
      exact (hY z).mp (hz h) (hi ((hfφ z h).trans heq))
    · intro r _ hrx hrs
      have heq : r.edge (Function.update φ x (f x)) = r.edge f := by
        refine Prod.ext (image_congr ?_) rfl
        intro z h
        rcases mem_insert.mp (hrs h) with rfl | h'
        · exact Function.update_self _ _ _
        rw [Function.update_of_ne ((hY z).mp (hz h')), hfφ z h']
      rw [heq]
      exact hr r (Set.mem_univ _) ⟨x, hrx, fun h => (hY x).mp h rfl⟩
  · intro f hf g' hg' hfg
    funext z
    by_cases h : z = x
    · subst z
      exact hfg
    exact (((FinProb.mem_filter' _).mp hf).2.1 z ((hY z).mpr h)).trans
      (((FinProb.mem_filter' _).mp hg').2.1 z ((hY z).mpr h)).symm

abbrev X (q h : ℕ) := Fin q × Fin h

def label (P : T.Pad q) (τ : T.Tmpl) (z : T.Clone τ h) : X q h :=
  (P.emb τ z.1, z.2)

lemma label_inj (P : T.Pad q) (τ : T.Tmpl) :
    Function.Injective (label (h := h) P τ) :=
  by
    intro a b he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext ((P.emb τ).injective (congrArg Prod.fst he)) h₂

def fits (P : T.Pad q) (cl : U → T.Cls) (Z : Finset (X q h)) (φ : X q h → U) : Prop :=
  Set.InjOn φ (Z : Set _) ∧ ∀ z ∈ Z, cl (φ z) = P.cls z.1

def options (P : T.Pad q) (cl : U → T.Cls) (H : Finset (T.CEdge U))
    (τ : T.Tmpl) (Z : Finset (X q h)) (φ : X q h → U) (x : X q h) : Finset U :=
  univ.filter fun v =>
    cl v = P.cls x.1 ∧ v ∉ Z.image φ ∧
    ∀ r : T.Requirement τ h, x ∈ r.clones.image (label P τ) →
      r.clones.image (label P τ) ⊆ insert x Z →
      r.edge (Function.update φ x v ∘ label P τ) ∈ H

/-- In the original case, deleting the vertices used by isolated labels
costs at most the number of already placed clones. -/
lemma padded_step (hs : ∀ κ, Fintype.card (X q h) ≤ (univ.filter fun u => cl u = κ).card)
    (he : T.Extension cl h c n H) {b : ℝ}
    (hb : b + Fintype.card (X q h) ≤ c * n)
    (hb' : ∀ κ, b + Fintype.card (X q h) ≤ ((univ.filter fun u => cl u = κ).card : ℝ))
    (P : T.Pad q) (τ : T.Tmpl) {Z : Finset (X q h)} {φ : X q h → U} (hv : fits P cl Z φ)
    {x : X q h} (hx : x ∉ Z) :
    b ≤ ((options P cl H τ Z φ x).card : ℝ) := by
  have hremove (R : Finset U) (hr : b + Fintype.card (X q h) ≤ (R.card : ℝ))
      (hsub : R \ Z.image φ ⊆ options P cl H τ Z φ x) :
      b ≤ ((options P cl H τ Z φ x).card : ℝ) := by
    have h : R ⊆ options P cl H τ Z φ x ∪ Z.image φ := by
      intro v hv'
      by_cases hm : v ∈ Z.image φ
      · exact mem_union_right _ hm
      exact mem_union_left _ (hsub (mem_sdiff.mpr ⟨hv', hm⟩))
    have hle := (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le.trans (card_le_univ Z)) _))
    exact le_of_add_le_add_right (hr.trans (by exact_mod_cast hle))
  by_cases hex : ∃ t : T.Clone τ h, label P τ t = x
  · obtain ⟨t, rfl⟩ := hex
    let e := label (h := h) P τ
    let Y := univ.filter fun t => e t ∈ Z
    have hy (z) : z ∈ Y ↔ e z ∈ Z := by simp [Y]
    have hc : Valid cl Y (φ ∘ e) :=
      ⟨fun a ha b hb' heq => label_inj P τ (hv.1 ((hy a).mp ha) ((hy b).mp hb') heq),
        fun z hz => (hv.2 _ ((hy z).mp hz)).trans (P.same _ _)⟩
    have ho := original_step (fun κ => (Fintype.card_le_of_injective _
      (label_inj (h := h) P τ)).trans (hs κ)) he hc (x := t) (fun h => hx ((hy t).mp h))
    apply hremove _ (hb.trans ho)
    intro v h
    obtain ⟨hv', hn⟩ := mem_sdiff.mp h
    obtain ⟨-, hcl, -, hr⟩ := (FinProb.mem_filter' _).mp hv'
    refine (FinProb.mem_filter' _).mpr ⟨mem_univ _, hcl.trans (P.same τ t.1).symm, hn, ?_⟩
    intro r hrx hrs
    have ht : t ∈ r.clones := by
      obtain ⟨u, hu, heq⟩ := mem_image.mp hrx
      exact label_inj P τ heq ▸ hu
    have hsub : r.clones ⊆ insert t Y := by
      intro z hz
      rcases mem_insert.mp (hrs (mem_image_of_mem _ hz)) with heq | hz'
      · exact mem_insert.mpr (.inl (label_inj P τ heq))
      exact mem_insert_of_mem ((hy z).mpr hz')
    have heq : Function.update φ (label P τ t) v ∘ label P τ =
        Function.update (φ ∘ e) t v := by
      funext z
      by_cases hzt : z = t
      · subst z
        simp
      simp [Function.update_of_ne hzt, Function.update_of_ne ((label_inj P τ).ne hzt), e]
    rw [heq]
    exact hr r trivial ht hsub
  · apply hremove _ (hb' (P.cls x.1))
    intro v h
    obtain ⟨hv', hn⟩ := mem_sdiff.mp h
    refine (FinProb.mem_filter' _).mpr ⟨mem_univ _, (mem_filter.mp hv').2, hn, ?_⟩
    intro r hrx
    obtain ⟨t, -, ht⟩ := mem_image.mp hrx
    exact (hex ⟨t, ht⟩).elim

end TCF.Design.TemplateSystem.KExt
