/-
Extension in the proof of Lemma 2.2 of Fan and Lu.
-/
module

public import TightCycleFactors.Design
public import TightCycleFactors.Section2Statements
public import TightCycleFactors.FinProb

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped Classical

namespace TCF.Design.Completion

variable {k h n : ℕ} {T : TemplateSystem k} {U : Type} [Fintype U] [DecidableEq U]
  {cl : U → T.Cls} {τ : T.Tmpl} {H : Finset (T.CEdge U)}
  {Z : Finset (T.Clone τ h)} {ψ : T.Clone τ h → U} {x : T.Clone τ h}

/-- A valid partial placement. -/
def Valid (cl : U → T.Cls) (Z : Finset (T.Clone τ h)) (ψ : T.Clone τ h → U) : Prop :=
  Set.InjOn ψ (Z : Set _) ∧ ∀ z ∈ Z, cl (ψ z) = T.cls τ z.1

/-- One-step extensions of a partial placement. The color predicate allows
us to use both the auxiliary-only and the full host in the same argument. -/
noncomputable def choices (cl : U → T.Cls) (H : Finset (T.CEdge U)) (p : T.Col → Prop)
    (Z : Finset (T.Clone τ h)) (ψ : T.Clone τ h → U) (x : T.Clone τ h) : Finset U :=
  univ.filter fun v =>
    cl v = T.cls τ x.1 ∧ v ∉ Z.image ψ ∧
    ∀ r : T.Requirement τ h, p r.colour → x ∈ r.clones →
      r.clones ⊆ insert x Z → r.edge (Function.update ψ x v) ∈ H

def Step (cl : U → T.Cls) (H : Finset (T.CEdge U)) (p : T.Col → Prop) (h : ℕ) (b : ℝ) :=
  ∀ (τ : T.Tmpl) (Z : Finset (T.Clone τ h)) (ψ : T.Clone τ h → U),
    Valid cl Z ψ → ∀ x, x ∉ Z → b ≤ ((choices cl H p Z ψ x).card : ℝ)

noncomputable def completions (cl : U → T.Cls) (H : Finset (T.CEdge U)) (p : T.Col → Prop)
    (Z : Finset (T.Clone τ h)) (ψ : T.Clone τ h → U) :=
  univ.filter fun φ : T.Clone τ h → U =>
    (∀ x ∈ Z, φ x = ψ x) ∧ Function.Injective φ ∧ (∀ x, cl (φ x) = T.cls τ x.1) ∧
      ∀ r : T.Requirement τ h, p r.colour → (∃ z ∈ r.clones, z ∉ Z) → r.edge φ ∈ H

omit [Fintype U] in
lemma valid_update (hv : Valid cl Z ψ) (hx : x ∉ Z) {v : U}
    (hcl : cl v = T.cls τ x.1) (hu : v ∉ Z.image ψ) :
    Valid cl (insert x Z) (Function.update ψ x v) := by
  have hf (z) (hz : z ∈ Z) : Function.update ψ x v z = ψ z :=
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

/-- Place the remaining clones one by one. Different first choices have
disjoint sets of full extensions. -/
lemma count_completions {p : T.Col → Prop} {b : ℝ} (hb : 0 ≤ b)
    (hs : Step cl H p h b) {τ : T.Tmpl} {Z : Finset (T.Clone τ h)} {ψ : T.Clone τ h → U}
    (hv : Valid cl Z ψ) :
    b ^ Zᶜ.card ≤ ((completions cl H p Z ψ).card : ℝ) := by
  by_cases hZ : Z = univ
  · subst Z
    have hm : ψ ∈ completions cl H p univ ψ := by
      refine (FinProb.mem_filter' _).mpr ⟨mem_univ _, fun _ _ => rfl, ?_, fun z => hv.2 z (mem_univ _), ?_⟩
      · exact fun a b => hv.1 (mem_univ a) (mem_univ b)
      · simp
    simpa using (show (1 : ℝ) ≤ ((completions cl H p univ ψ).card : ℝ) by
      exact_mod_cast card_pos.mpr ⟨ψ, hm⟩)
  obtain ⟨x, -, hx⟩ := not_subset.mp (ssubset_univ_iff.mpr hZ).2
  let S := choices cl H p Z ψ x
  let F (v : U) := completions cl H p (insert x Z) (Function.update ψ x v)
  have hcard : Zᶜ.card = (insert x Z)ᶜ.card + 1 := by
    rw [card_compl, card_compl, card_insert_of_notMem hx]
    have := card_lt_card (ssubset_univ_iff.mpr hZ)
    rw [card_univ] at this
    omega
  have hrec (v : U) (hvs : v ∈ S) :
      b ^ (insert x Z)ᶜ.card ≤ ((F v).card : ℝ) := by
    obtain ⟨-, hcl, hu, -⟩ := (FinProb.mem_filter' _).mp hvs
    exact count_completions hb hs (valid_update hv hx hcl hu)
  have hdis : (S : Set U).PairwiseDisjoint F := by
    intro u _ v _ huv
    refine disjoint_left.mpr fun φ hφ hφ' => huv ?_
    have h1 := ((FinProb.mem_filter' _).mp hφ).2.1 x (mem_insert_self _ _)
    have h2 := ((FinProb.mem_filter' _).mp hφ').2.1 x (mem_insert_self _ _)
    simpa using h1.symm.trans h2
  have hsub : S.biUnion F ⊆ completions cl H p Z ψ := by
    intro φ hφ
    obtain ⟨v,hvs,hvφ⟩ := mem_biUnion.mp hφ
    obtain ⟨-, ha, hi, hc, hr⟩ := (FinProb.mem_filter' _).mp hvφ
    refine (FinProb.mem_filter' _).mpr ⟨mem_univ _, ?_, hi, hc, ?_⟩
    · intro z hz
      rw [ha z (mem_insert_of_mem hz), Function.update_of_ne (ne_of_mem_of_not_mem hz hx)]
    · intro r hp hw
      by_cases hsub : r.clones ⊆ insert x Z
      · obtain ⟨z,hz,hz'⟩ := hw
        have hzx := (mem_insert.mp (hsub hz)).resolve_right hz'
        subst z
        have he : r.edge φ = r.edge (Function.update ψ x v) :=
          Prod.ext (image_congr (fun y hy => ha y (hsub hy))) rfl
        rw [he]
        exact ((FinProb.mem_filter' _).mp hvs).2.2.2 r hp hz hsub
      · exact hr r hp (not_subset.mp hsub)
  calc
    _ = b * b ^ (insert x Z)ᶜ.card := by rw [hcard,pow_succ']
    _ ≤ (S.card : ℝ) * b ^ (insert x Z)ᶜ.card :=
      mul_le_mul_of_nonneg_right (hs τ Z ψ hv x hx) (by positivity)
    _ = ∑ _v ∈ S, b ^ (insert x Z)ᶜ.card := by simp
    _ ≤ ∑ v ∈ S, ((F v).card : ℝ) := sum_le_sum hrec
    _ = ((S.biUnion F).card : ℝ) := by rw [card_biUnion hdis, Nat.cast_sum]
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hsub)
termination_by Zᶜ.card
decreasing_by omega

/-- A uniform upper bound on the number of clones, depending only on
the fixed template system and on the cloning parameter. -/
def cloneBound (T : TemplateSystem k) (h : ℕ) := ∑ τ, Fintype.card (T.Clone τ h)

lemma clone_le (τ : T.Tmpl) (h : ℕ) : Fintype.card (T.Clone τ h) ≤ cloneBound T h :=
  single_le_sum (f := fun τ => Fintype.card (T.Clone τ h)) (fun _ _ => Nat.zero_le _) (mem_univ τ)

lemma extension_of_step {c : ℝ} (hc : 0 < c) (hs : Step cl H (fun _ => True) h (c * n)) :
    T.Extension cl h ((min c 1) ^ cloneBound T h) n H := by
  intro τ R Z ψ hi hcl
  have hb : 0 ≤ c * n := by positivity
  refine le_trans ?_ ((count_completions hb hs (τ := τ) (Z := Z) (ψ := ψ) ⟨hi,hcl⟩).trans ?_)
  · rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (pow_le_pow_of_le_one (by positivity) (min_le_right c 1)
      ((card_le_univ Zᶜ).trans (clone_le τ h))).trans
        (pow_le_pow_left₀ (by positivity) (min_le_left c 1) _)
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro φ hφ
    obtain ⟨-, ha, hi, hc, hr⟩ := (FinProb.mem_filter' _).mp hφ
    exact (FinProb.mem_filter' _).mpr ⟨mem_univ _,ha,hi,hc,fun r _ => hr r trivial⟩


/-! ### Requirements and lines -/

instance finiteRequirement : Finite (T.Requirement τ h) := by
  apply Finite.of_injective (fun r : T.Requirement τ h => r.clones)
  rintro ⟨s,c,hi,hc⟩ ⟨s',c',hi',hc'⟩ he
  change s = s' at he
  subst s'
  have := Option.some.inj (hc.symm.trans hc')
  subst c'
  rfl

noncomputable local instance fintypeRequirement : Fintype (T.Requirement τ h) := Fintype.ofFinite _

noncomputable def reqBound (T : TemplateSystem k) (h : ℕ) := ∑ τ, Fintype.card (T.Requirement τ h)

lemma req_le (τ : T.Tmpl) (h : ℕ) : Fintype.card (T.Requirement τ h) ≤ reqBound T h :=
  single_le_sum (f := fun τ => Fintype.card (T.Requirement τ h)) (fun _ _ => Nat.zero_le _)
    (mem_univ τ)

omit [Fintype U] in
/-- An injective class-respecting assignment of all clones gives a placement
realizing each individual requirement. -/
lemma possible_of_full (hh : 0 < h) {φ : T.Clone τ h → U} (hi : Function.Injective φ)
    (hc : ∀ x, cl (φ x) = T.cls τ x.1) (r : T.Requirement τ h) :
    T.Possible cl (r.edge φ) := by
  let g (p : T.Pos τ) : T.Clone τ h :=
    (p, if hp : ∃ i : Fin h, (p,i) ∈ r.clones then hp.choose else ⟨0,hh⟩)
  have hg : Function.Injective g := fun p q he => congrArg Prod.fst he
  have he : ∀ z ∈ r.clones, g z.1 = z := by
    rintro ⟨p,i⟩ hz
    have hp : ∃ i : Fin h, (p,i) ∈ r.clones := ⟨i,hz⟩
    refine r.inj ?_ hz rfl
    change (p, if hp : ∃ i : Fin h, (p,i) ∈ r.clones then hp.choose else ⟨0,hh⟩) ∈ r.clones
    rw [dite_eq_left hp]
    exact hp.choose_spec
  let P : T.Placement cl τ := ⟨φ ∘ g, hi.comp hg, fun p => hc (g p)⟩
  refine ⟨τ,P,mem_image.mpr ⟨(r.clones.image Prod.fst,r.colour), ?_, ?_⟩⟩
  · exact (FinProb.mem_filter' _).mpr ⟨mem_univ _,r.col_eq⟩
  · refine Prod.ext ?_ rfl
    change (r.clones.image Prod.fst).image (φ ∘ g) = r.clones.image φ
    rw [image_image]
    exact image_congr (fun z hz => congrArg φ (he z hz))

variable {c : ℝ}

/-- The auxiliary extension hypothesis ensures that requirements completed
at a candidate are possible edges, before the random choices are made. -/
lemma possible_of_candidate (hh : 0 < h) (hcn : 0 < c * n) (hs : T.AuxExtension cl h c n H)
    (hv : Valid cl Z ψ) (hx : x ∉ Z) {v : U}
    (hvs : v ∈ choices cl H (fun d => T.aux d = true) Z ψ x)
    (r : T.Requirement τ h) (hr : r.clones ⊆ insert x Z) :
    T.Possible cl (r.edge (Function.update ψ x v)) := by
  obtain ⟨-,hcl,hu,-⟩ := (FinProb.mem_filter' _).mp hvs
  have hstep : Step cl H (fun d => T.aux d = true) h (c * n) :=
    fun t s f hv => hs t s f hv.1 hv.2
  have hp := lt_of_lt_of_le (pow_pos hcn _)
    (count_completions hcn.le hstep (valid_update hv hx hcl hu))
  obtain ⟨φ,hφ⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  obtain ⟨-,ha,hi,hc,-⟩ := (FinProb.mem_filter' _).mp hφ
  have he : r.edge φ = r.edge (Function.update ψ x v) :=
    Prod.ext (image_congr (fun z hz => ha z (hr hz))) rfl
  rw [← he]
  exact possible_of_full hh hi hc r

omit [Fintype U] in
/-- The other vertices of the completed requirement are fixed. -/
lemma edge_formula (r : T.Requirement τ h) (hr : x ∈ r.clones) (v : U) :
    r.edge (Function.update ψ x v) = (insert v ((r.clones.erase x).image ψ), r.colour) := by
  refine Prod.ext ?_ rfl
  change r.clones.image (Function.update ψ x v) = insert v ((r.clones.erase x).image ψ)
  calc
    _ = (insert x (r.clones.erase x)).image (Function.update ψ x v) := by rw [insert_erase hr]
    _ = _ := by
      rw [image_insert, Function.update_self]
      exact congrArg (insert v) (image_congr
        (fun z hz => Function.update_of_ne (mem_erase.mp hz).1 _ _))

omit [Fintype U] in
lemma avoids {v : U} (hv : v ∉ Z.image ψ) (r : T.Requirement τ h) (hr : r.clones ⊆ insert x Z) :
    v ∉ (r.clones.erase x).image ψ := by
  intro he
  apply hv
  refine image_mono ψ (show r.clones.erase x ⊆ Z from ?_) he
  intro z hz
  exact (mem_insert.mp (hr (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1

omit [Fintype U] in
lemma edge_inj (r : T.Requirement τ h) (hr : x ∈ r.clones) (hs : r.clones ⊆ insert x Z)
    {v w : U} (hv : v ∉ Z.image ψ)
    (he : r.edge (Function.update ψ x v) = r.edge (Function.update ψ x w)) : v = w := by
  rw [edge_formula r hr, edge_formula r hr] at he
  have hm := mem_insert_self v ((r.clones.erase x).image ψ)
  rw [Prod.mk.inj he |>.1] at hm
  exact (mem_insert.mp hm).resolve_right (avoids hv r hs)

variable {ε : ℝ} {H' : Finset (T.CEdge U)}

/-- The number of lost candidates for a given requirement is bounded by
the number of changed edges on its line. -/
lemma step_perturbed {b : ℝ} (hs : Step cl H (fun _ => True) h b)
    (hp : T.Perturbed cl ε n H H') (hH : T.IsHost cl H) (he : 0 ≤ ε) :
    Step cl H' (fun _ => True) h (b - (reqBound T h : ℝ) * (ε * n)) := by
  intro τ Z ψ hv x hx
  let S := choices cl H (fun _ => True) Z ψ x
  let S' := choices cl H' (fun _ => True) Z ψ x
  let F (r : T.Requirement τ h) := S.filter fun v => x ∈ r.clones ∧
    r.clones ⊆ insert x Z ∧ r.edge (Function.update ψ x v) ∉ H'
  have hF (r : T.Requirement τ h) : ((F r).card : ℝ) ≤ ε * n := by
    apply le_trans _ (hp.2 ((r.clones.erase x).image ψ) (T.cls τ x.1) r.colour)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun v => r.edge (Function.update ψ x v))
    · intro v hv
      obtain ⟨hvs,hr,hr',hnot⟩ := (FinProb.mem_filter' _).mp hv
      obtain ⟨-,hc,hu,hreq⟩ := (FinProb.mem_filter' _).mp hvs
      have hm := hreq r trivial hr hr'
      refine (FinProb.mem_filter' _).mpr ⟨mem_union_right _ (mem_sdiff.mpr ⟨hm,hnot⟩), hH _ hm, rfl,
        v, avoids hu r hr', hc, ?_⟩
      exact congrArg Prod.fst (edge_formula (ψ := ψ) r hr v)
    · intro v hv w _ heq
      obtain ⟨hvs,hr,hr',-⟩ := (FinProb.mem_filter' _).mp hv
      exact edge_inj r hr hr' ((FinProb.mem_filter' _).mp hvs).2.2.1 heq
  have hsub : S ⊆ S' ∪ univ.biUnion F := by
    intro v hvs
    rw [mem_union]
    refine or_iff_not_imp_right.mpr fun hnot => ?_
    obtain ⟨-,hc,hu,-⟩ := (FinProb.mem_filter' _).mp hvs
    refine (FinProb.mem_filter' _).mpr ⟨mem_univ _,hc,hu,?_⟩
    intro r _ hr hr'
    by_contra hh
    exact hnot (mem_biUnion.mpr ⟨r,mem_univ _,(FinProb.mem_filter' _).mpr ⟨hvs,hr,hr',hh⟩⟩)
  rw [sub_le_iff_le_add]
  calc
    b ≤ (S.card : ℝ) := hs τ Z ψ hv x hx
    _ ≤ (S'.card : ℝ) + ∑ r, ((F r).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    _ ≤ (S'.card : ℝ) + ∑ _r : T.Requirement τ h, ε * n :=
      add_le_add_right (sum_le_sum (fun r _ => hF r)) _
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (req_le τ h))
        (by positivity)) _


/-! ### Canonical independent choices -/

variable {V : Finset U} {dec : T.CEdge U → Finset U} {π : T.CEdge U → ℝ}
  {c₀ C₀ cπ : ℝ} {Cenc : ℕ}

open FinProb

/-- Distribution of the selection at each coordinate. Coordinates outside the
set of `k`-subsets have no effect on the random host. -/
noncomputable def law (hs : T.RandomHostSetting cl n V H dec π c₀ C₀ cπ Cenc)
    (hcπ : 0 < cπ) (e : Finset U) : PDist (Option (T.CEdge U)) where
  p := T.selProb cl dec π e
  nonneg := by
    intro s
    cases s with
    | none => exact sub_nonneg.mpr (hs.π_sum e)
    | some f =>
      rw [TemplateSystem.selProb]
      split_ifs with hf
      · obtain ⟨-,hp,hm,-⟩ := (mem_filter' _).mp hf
        exact hcπ.le.trans (hs.π_lower f hp hm)
      · exact le_rfl
  sum_one := by
    rw [Fintype.sum_option]
    simp only [TemplateSystem.selProb, sum_ite_mem, univ_inter, sub_add_cancel]

/-- Push the law of the random host to the canonical finite product without
assuming anything about the original probability space beyond the joint law. -/
lemma transfer (hs : T.RandomHostSetting cl n V H dec π c₀ C₀ cπ Cenc) (hcπ : 0 < cπ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {sel : Ω → Finset U → Option (T.CEdge U)}
    (hsel : T.IsRandomSelection cl V dec π P sel) (E : Set (Finset (T.CEdge U))) :
    P {ω | T.randomHost cl H dec (sel ω) ∈ E} =
      μ (law hs hcπ) {s | T.randomHost cl H dec s ∈ E} := by
  let I := powersetCard k V
  let A := Option (T.CEdge U)
  let full (s : I → A) (e : Finset U) : A := if he : e ∈ I then s ⟨e,he⟩ else none
  let B (s : I → A) := {t : Finset U → A | ∀ e ∈ I, t e = full s e}
  have hB (s : I → A) : μ (law hs hcπ) (B s) = P (sel ⁻¹' B s) := by
    rw [show P (sel ⁻¹' B s) = _ from (hsel (full s)).2]
    have he : B s = {t | ∀ e, (e ∈ I → t e = full s e)} := rfl
    rw [he, μ_box (law hs hcπ) (fun e a => e ∈ I → a = full s e)]
    congr 1
    symm
    apply prod_subset_one_on_sdiff (subset_univ I)
    · intro e he
      have hf : (univ.filter (fun a : A => e ∈ I → a = full s e)) = univ := by
        simp [(mem_sdiff.mp he).2]
      rw [hf, PDist.sum_one]
    · intro e he
      simp [he,law, sum_filter]
  let S := univ.filter fun s : I → A => T.randomHost cl H dec (full s) ∈ E
  have he : {s | T.randomHost cl H dec s ∈ E} = ⋃ s ∈ S, B s := by
    have hEq (s : I → A) (t : Finset U → A) (ht : t ∈ B s) :
        T.randomHost cl H dec t = T.randomHost cl H dec (full s) := by
      unfold TemplateSystem.randomHost
      congr 1
      apply FinProb.filter_congr' _ _
      intro f _
      by_cases hp : T.Possible cl f
      · by_cases hm : T.aux f.2 = false
        · rw [ht (dec f) (mem_powersetCard.mpr (hs.dec_spec f hp hm))]
        · simp [hm]
      · simp [hp]
    ext t
    rw [Set.mem_iUnion₂]
    constructor
    · intro ht
      let s : I → A := fun e => t e
      have hb : t ∈ B s := fun e he => by simp [full, he, s]
      exact ⟨s,mem_filter.mpr ⟨mem_univ _,(hEq s t hb) ▸ ht⟩,hb⟩
    · rintro ⟨s,hs,hb⟩
      change T.randomHost cl H dec t ∈ E
      rw [hEq s t hb]
      exact (mem_filter.mp hs).2
  have hd : (S : Set _).PairwiseDisjoint B := by
    intro s _ t _ hst
    refine Set.disjoint_left.mpr fun z hzs hzt => hst ?_
    funext e
    simpa [full, e.property] using (hzs e e.property).symm.trans (hzt e e.property)
  change P (sel ⁻¹' {s | T.randomHost cl H dec s ∈ E}) = _
  rw [he]
  simp only [Set.preimage_iUnion]
  rw [measure_biUnion_finset (s := S)
    (fun i hi j hj hij => Disjoint.preimage sel (hd hi hj hij))
    (fun s _ => (hsel (full s)).1), measure_biUnion_finset hd
    (fun _ _ => MeasurableSpace.measurableSet_top)]
  exact sum_congr rfl (fun s _ => (hB s).symm)

end TCF.Design.Completion
