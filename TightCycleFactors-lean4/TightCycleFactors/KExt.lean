/-
The extension predicate in Keevash's theorem for the labelled complex
of padded templates, derived from Lemma 9.3(ii).
-/
module

public import TightCycleFactors.KExtCount
public import TightCycleFactors.CompletionSelection

@[expose] public section
noncomputable section

open Finset TCF.Keevash
open scoped Classical

namespace TCF.Design.TemplateSystem

namespace KExt

variable {k q h : ℕ} {T : TemplateSystem k} {P : T.Pad q} {U : Type}
  [Fintype U] [DecidableEq U] {cl : U → T.Cls} {τ : T.Tmpl}
  {H : Finset (T.CEdge U)} {Z W : Finset (X q h)} {φ : X q h → U}

omit [Fintype U] [DecidableEq U] in
/-- Because the complex is closed under restrictions, each vertex
already placed has the correct class. -/
lemma initial_class {C : Finset (PartiteMap q h)}
    (hr : ∀ ψ ∈ C, ∀ (B' : Finset (Fin q)) (hB' : B' ⊆ ψ.1), ψ.restrict B' hB' ∈ C)
    (hW : W = C.biUnion PartiteMap.image) (hZ : Z ⊆ W)
    {f : Z → U}
    (hm : ∀ ψ ∈ C, ∀ hψ : ψ.image ⊆ Z, ψ.comp Z hψ f ∈ (T.cx P cl).mem)
    (z : Z) : cl (f z) = P.cls z.val.1 := by
  have hz := hZ z.property
  rw [hW] at hz
  obtain ⟨ψ, hψ, hmem⟩ := mem_biUnion.mp hz
  obtain ⟨i, -, he⟩ := mem_image.mp hmem
  change (i.val, ψ.2 i) = z.val at he
  have hi : {i.val} ⊆ ψ.1 := singleton_subset_iff.mpr i.property
  let a : PartiteMap q h := ψ.restrict {i.val} hi
  have ha : a.image ⊆ Z := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := mem_image.mp hy
    have hj : j.val = i.val := mem_singleton.mp j.property
    have h' : (j.val, a.2 j) = z.val := by
      apply Eq.trans _ he
      exact Prod.ext hj (congrArg ψ.2 (Subtype.ext hj))
    exact h'.symm ▸ z.property
  let j : a.1 := ⟨i.val, mem_singleton_self _⟩
  have hc := (hm a (hr ψ hψ _ hi) ha).2 j
  have he' : (a.comp Z ha f).2 j = f z := congrArg f (Subtype.ext he)
  rw [he'] at hc
  exact hc.trans (congrArg P.cls (congrArg Prod.fst he))

omit [Fintype U] [DecidableEq U] in
lemma comp_mem (hv : fits P cl W φ)
    (ψ : PartiteMap q h) (hψ : ψ.image ⊆ W) :
    ψ.comp W hψ (fun z => φ z.1) ∈ (T.cx P cl).mem := by
  have hm (i : ψ.1) : (i.val, ψ.2 i) ∈ W := hψ (mem_image_of_mem _ (mem_attach _ i))
  exact ⟨fun i j he => Subtype.ext (congrArg Prod.fst (hv.1 (hm i) (hm j) he)),
    fun i => hv.2 _ (hm i)⟩

/-- A coloured domain in a padded template comes from exactly the
original labels in that edge. Pull a partite map back to their clones. -/
lemma pull_req (P : T.Pad q) (ψ : PartiteMap q h)
    {s : Finset (T.Pos τ)} {c : T.Col} (hc : T.col τ s = some c)
    (he : s.map (P.emb τ) = ψ.1) :
    ∃ r : T.Requirement τ h, r.colour = c ∧ r.clones.image (label P τ) = ψ.image := by
  let i (p : s) : ψ.1 :=
    ⟨P.emb τ p.val, by rw [← he]; exact mem_map_of_mem _ p.property⟩
  let y (p : s) : T.Clone τ h := (p.val, ψ.2 (i p))
  let R := s.attach.image y
  have hi : Set.InjOn Prod.fst (R : Set (T.Clone τ h)) := by
    intro a ha b hb
    obtain ⟨p, -, rfl⟩ := mem_image.mp ha
    obtain ⟨p', -, rfl⟩ := mem_image.mp hb
    exact fun heq => congrArg y (Subtype.ext heq)
  have hp : R.image Prod.fst = s := by
    unfold R
    rw [image_image]
    exact attach_image_val
  let r : T.Requirement τ h := ⟨R,c,hi,by rw [hp,hc]⟩
  refine ⟨r,rfl, ?_⟩
  change R.image (label P τ) = ψ.image
  unfold R
  rw [image_image]
  ext z
  constructor
  · intro hz
    obtain ⟨p, -, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨i p, mem_attach _ _, rfl⟩
  · intro hz
    obtain ⟨j, -, rfl⟩ := mem_image.mp hz
    have hj : j.val ∈ s.map (P.emb τ) := (show ψ.1 ⊆ s.map (P.emb τ) from he.symm.subset) j.property
    obtain ⟨p, hp', heq⟩ := mem_map.mp hj
    let p' : s := ⟨p,hp'⟩
    refine mem_image.mpr ⟨p', mem_attach _ _, ?_⟩
    exact Prod.ext heq (congrArg ψ.2 (show i p' = j from Subtype.ext heq))

lemma meets (g : X q h → U) (hg : g ∈ solutions P cl H τ W Z φ)
    (ψ : PartiteMap q h) (hW : ψ.image ⊆ W) (hn : ¬ ψ.image ⊆ Z)
    (s : Finset (T.Pos τ)) (c : T.Col) (hc : T.col τ s = some c)
    (he : s.map (P.emb τ) = ψ.1) :
    (univ.image (ψ.comp W hW fun z => g z.1).2, c) ∈ H := by
  obtain ⟨r, rfl, hr⟩ := pull_req P ψ hc he
  have hm := ((FinProb.mem_filter' _).mp hg).2.2.2.2 r (by rwa [hr]) (by rwa [hr])
  unfold Requirement.edge at hm
  rw [← image_image, hr] at hm
  unfold PartiteMap.image at hm
  rw [image_image] at hm
  exact hm

/-- The one-step bound yields the required lower bound in the
normalization by the cardinality of the ambient vertex type. -/
lemma from_steps {D : ℕ} {Sg : Subgroup (Equiv.Perm (Fin q))}
    {γ : Gamma q T.Active D} {G : Vec q U D}
    {β ω : ℝ} (hβ : 0 < β) (hle : β ≤ 1) (hw : ω ≤ β ^ Fintype.card (X q h))
    (hp : ∀ κ, 0 < (univ.filter fun u => cl u = κ).card)
    (hs : ∀ τ : T.Tmpl, ∀ Y : Finset (X q h), ∀ f, fits P cl Y f → ∀ x, x ∉ Y →
      β * Fintype.card U ≤ ((options P cl H τ Y f x).card : ℝ))
    (hvec : ∀ (A : T.Active) (ψ : LMap q U), ψ ∈ (T.cx P cl).level k →
      (∀ s c, T.col A.val s = some c → s.map (P.emb A.val) = ψ.1 →
        (univ.image ψ.2, c) ∈ H) →
      LeGamma k (T.cx P cl) Sg γ (vecAt Sg γ A ψ) G) :
    IsExtendable k (T.cx P cl) Sg γ ω h G := by
  intro A C hr W hW hm Z hZ f hi hc C' _ hd
  let d (x : X q h) := (card_pos.mp (hp (P.cls x.1))).choose
  let g (x : X q h) : U := if hx : x ∈ Z then f ⟨x,hx⟩ else d x
  have hag (x) (hx : x ∈ Z) : g x = f ⟨x,hx⟩ := dite_eq_left hx
  have hv : fits P cl Z g := by
    constructor
    · intro x hx y hy he
      rw [hag x hx, hag y hy] at he
      exact congrArg Subtype.val (hi he)
    · intro x hx
      rw [hag x hx]
      exact initial_class hr hW hZ hc _
  have hsol := count_solutions (by positivity) (hs A.val) hZ hv
  apply le_trans _ (hsol.trans ?_)
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (hw.trans (pow_le_pow_of_le_one hβ.le hle (card_le_univ _))) (by positivity)
  · apply Nat.cast_le.mpr
    apply count_restrict
    intro a ha
    obtain ⟨-, he, -, hf, -⟩ := (FinProb.mem_filter' _).mp ha
    refine ⟨fun x y heq => Subtype.ext (hf.1 x.2 y.2 heq),
      fun z => (he _ z.2).trans (hag _ z.2), fun ψ hψ => comp_mem hf ψ (hm ψ hψ), ?_⟩
    intro ψ hψ hψ'
    exact hvec A _ ⟨comp_mem hf ψ (hm ψ hψ'), (hd ψ hψ).1⟩
      (meets a ha ψ (hm ψ hψ') (hd ψ hψ).2)

end KExt

open KExt

/-- Transfer the clone-extension hypothesis (Lemma 9.3(ii)) to the
extendability hypothesis of the labelled decomposition theorem. -/
theorem kExtendable {k q : ℕ} (T : TemplateSystem k) (P : T.Pad q) (h : ℕ)
    (c₀ C₀ c₂ : ℝ) (hc₀ : 0 < c₀) (hc₂ : 0 < c₂) :
    ∃ ω₂ : ℝ, 0 < ω₂ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ ω : ℝ, 0 < ω → ω ≤ ω₂ →
    ∀ (U : Type) [Fintype U] [DecidableEq U] (cl : U → T.Cls),
      (∀ κ, c₀ * n ≤ ((univ.filter fun u => cl u = κ).card : ℝ) ∧
        ((univ.filter fun u => cl u = κ).card : ℝ) ≤ C₀ * n) →
    ∀ H : Finset (T.CEdge U), T.Extension cl h c₂ n H →
    ∀ (D : ℕ) (Sg : Subgroup (Equiv.Perm (Fin q))) (γ : Gamma q T.Active D) (G : Vec q U D),
      (∀ (A : T.Active) (ψ : LMap q U), ψ ∈ (T.cx P cl).level k →
        (∀ s c, T.col A.val s = some c → s.map (P.emb A.val) = ψ.1 →
          (univ.image ψ.2, c) ∈ H) →
        LeGamma k (T.cx P cl) Sg γ (vecAt Sg γ A ψ) G) →
      IsExtendable k (T.cx P cl) Sg γ ω h G := by
  let B := (Fintype.card T.Cls : ℝ) * |C₀| + 1
  let b := min c₀ c₂ / 2
  let β := min (b / B) 1
  have hB : 0 < B := by unfold B; positivity
  have hb : 0 < b := by unfold b; positivity
  have hβ : 0 < β := by unfold β; positivity
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt ((Fintype.card (X q h) : ℝ) / b)
  refine ⟨β ^ Fintype.card (X q h), by positivity, n₀, ?_⟩
  intro n hn ω _ hw U _ _ cl hcl H he D Sg γ G hvec
  have hn' : (Fintype.card (X q h) : ℝ) < b * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hb).mp (hn₀.trans_le (Nat.cast_le.mpr hn))
  have hN : β * Fintype.card U ≤ b * n := by
    have hu : (Fintype.card U : ℝ) ≤ B * n := Completion.card_vertices (fun κ => (hcl κ).2)
    have h' : β * B ≤ b := (le_div_iff₀ hB).mp (min_le_left _ _)
    apply (mul_le_mul_of_nonneg_left hu hβ.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h' (by positivity)
  have hs : β * Fintype.card U + Fintype.card (X q h) < min c₀ c₂ * n := by
    have h' := add_lt_add_of_le_of_lt hN hn'
    unfold b at h'
    linarith
  have hsize (κ) : β * Fintype.card U + Fintype.card (X q h) <
      ((univ.filter fun u => cl u = κ).card : ℝ) :=
    hs.trans_le ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hcl κ).1)
  have hp (κ) : Fintype.card (X q h) < (univ.filter fun u => cl u = κ).card :=
    Nat.cast_lt.mp ((le_add_of_nonneg_left (by positivity)).trans_lt (hsize κ))
  apply from_steps hβ (min_le_right _ _) hw (fun κ => (Nat.zero_le _).trans_lt (hp κ)) _ hvec
  intro τ Y f hf x hx
  exact padded_step (fun κ => (hp κ).le) he
    (hs.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
    (fun κ => (hsize κ).le) P τ hf hx

end TCF.Design.TemplateSystem
