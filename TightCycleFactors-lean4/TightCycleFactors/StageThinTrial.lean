/- The packing graph and completion host on the same finite probability space. -/
module

public import TightCycleFactors.StageThinSlots

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace TCF.Section5.Thin
open FinProb

set_option linter.unusedSectionVars false


open Section6 Sparse
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {k J hm C m : ℕ} [NeZero m] {simp : Bool} (α : Fin J × ZMod m ↪ V)

abbrev Trial (V : Type) (k J hm C m : ℕ) :=
  Finset V → Draw (Edge5 V k J hm C m)

def raw (s : Finset (U5 V k hm C m)) : Finset V :=
  univ.filter fun v => Sum.inl v ∈ s

lemma raw_map (e : Finset V) :
    raw (e.map Function.Embedding.inl : Finset (U5 V k hm C m)) = e := by
  ext v
  simp [raw]

lemma map_raw {s : Finset (U5 V k hm C m)}
    (hs : s ⊆ univ.map Function.Embedding.inl) :
    (raw s).map Function.Embedding.inl = s := by
  ext u
  constructor
  · intro hu
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
    exact (mem_filter.mp hv).2
  · intro hu
    obtain ⟨v,_,rfl⟩ := mem_map.mp (hs hu)
    exact mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩

lemma enc_iff (hk : 3 ≤ k) (hJ : 2*k ≤ 5*J)
    {f : Edge5 V k J hm C m} {e : Finset V} :
    f ∈ enc5 α k hm C simp e ↔ Main5 α simp f ∧ physicalEdge α f = e := by
  rw [mem_enc5]
  refine ⟨fun h => ⟨⟨h.1,h.2.1⟩,?_⟩,?_⟩
  · change raw (dec5 α f) = _
    rw [h.2.2, raw_map]
  · rintro ⟨hf,rfl⟩
    exact ⟨hf.1,hf.2,(map_raw (dec5_spec hk hJ α hf.1 hf.2).1).symm⟩

def select (x : Trial V k J hm C m) (e : Finset (U5 V k hm C m)) :=
  (x (raw e)).map Prod.fst

def pack (R : Finset (Finset V)) (x : Trial V k J hm C m) :=
  R.filter fun e => x e = none

variable (π : Edge5 V k J hm C m → ℝ) (d : ℝ) (hv : Valid (enc5 α k hm C simp) π d)

include hv in
theorem pack_law (R : Finset (Finset V)) (ρ : ℝ)
    (hr : ∀ e ∈ R, ∑ f ∈ enc5 α k hm C simp e, π f = 1-ρ) :
    @IsRandomSubgraph _ ⊤ (μ (law _ _ _ hv)) _ R ρ (pack R : Trial V k J hm C m → _) := by
  intro S
  refine ⟨MeasurableSpace.measurableSet_top,fun hS => ?_⟩
  have help := Section4.prob_value_eq (law _ _ _ hv) none ρ R S hS
    (fun e he => by rw [law_none,hr e he];ring)
  apply Eq.trans _ help
  apply congrArg
  ext x
  simp only [Set.mem_ofPred_eq]
  apply iff_of_eq
  congr 1
  ext e
  rw [pack,mem_filter' _,mem_filter' _]

include hv in
theorem selection_law :
    @Design.TemplateSystem.IsRandomSelection k (T5 k J simp) (U5 V k hm C m) _ _
      (cl5 α) (univ.map Function.Embedding.inl) (dec5 α) π
      (Trial V k J hm C m) ⊤ (μ (law _ _ _ hv)) select := by
  intro s
  refine ⟨MeasurableSpace.measurableSet_top, ?_⟩
  let q := law _ _ _ hv
  let Q := fun (e : Finset V) (x : Draw (Edge5 V k J hm C m)) =>
    e.card = k → x.map Prod.fst = s (e.map Function.Embedding.inl)
  have hs : {x : Trial V k J hm C m | ∀ e ∈ powersetCard k
      (univ.map Function.Embedding.inl : Finset (U5 V k hm C m)), select x e = s e} =
      {x | ∀ e, Q e (x e)} := by
    ext x
    constructor
    · intro h e he
      have h' := h (e.map Function.Embedding.inl)
        (mem_powersetCard.mpr ⟨map_subset_map.mpr (subset_univ _),by rwa [card_map]⟩)
      simpa only [select,raw_map] using h'
    · intro h e he
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp he
      have ha := map_raw hsub
      have hb : (raw e).card = k := by rw [← card_map Function.Embedding.inl,ha,hc]
      have ht := h (raw e) hb
      rwa [ha] at ht
  rw [hs,μ_box q Q]
  congr 1
  let p := fun e => (T5 k J simp).selProb (cl5 α) (dec5 α) π e (s e)
  have hfac (e : Finset V) :
      ∑ x ∈ univ.filter (Q e), (q e).p x =
        if e.card = k then p (e.map Function.Embedding.inl) else 1 := by
    by_cases he : e.card = k
    · rw [ite_eq_left he]
      have heq : univ.filter (Q e) = univ.filter (fun x : Draw (Edge5 V k J hm C m) =>
          x.map Prod.fst = s (e.map Function.Embedding.inl)) := by
        ext x; simp [Q,he]
      rw [heq, law_value]
      unfold p
      cases s (e.map Function.Embedding.inl) <;> rfl
    · simp [Q,he,(q e).sum_one]
  rw [prod_congr rfl (fun e _ => hfac e), ← prod_filter]
  refine prod_bij' (fun e _ => e.map Function.Embedding.inl) (fun e _ => raw e) ?_ ?_ ?_ ?_ ?_
  · intro e he
    exact mem_powersetCard.mpr ⟨map_subset_map.mpr (subset_univ _),
      (card_map _).trans (mem_filter.mp he).2⟩
  · intro e he
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp he
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have ha := congrArg Finset.card (map_raw hsub)
    rwa [card_map,hc] at ha
  · intro e _
    exact raw_map _
  · intro e he
    exact map_raw (mem_powersetCard.mp he).1
  · intros; rfl

end TCF.Section5.Thin
