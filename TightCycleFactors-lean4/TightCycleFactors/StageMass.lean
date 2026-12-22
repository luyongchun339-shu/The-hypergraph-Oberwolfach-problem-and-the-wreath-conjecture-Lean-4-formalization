/-
Formalization of L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

Section 5, Stage 4. The masses of internal and boundary encodings are the
expected numbers of word and simplex placements containing them.
-/
module

public import TightCycleFactors.StageInternal

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

open Section6 UnitData

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ} [NeZero m]

/-- All `k`-subsets of the ordered positions of a cycle of length `k+1`
describe its windows, with indices starting at zero. -/
lemma simplex_cycEdges (hk : 0 < k) (A : TightCycleFactor k V) (ρ : Fin A.numCycles)
    (hρ : A.len ρ = k + 1) :
    cycEdges k (A.cyc ρ) =
      ((range (k + 1)).powersetCard k).image (fun L => L.image (vert A ρ)) := by
  apply eq_of_subset_of_card_le
  · intro w hw
    have hc := isKGraph_cycEdges (A.cyc_injective ρ) (show k ≤ A.len ρ by omega) w hw
    obtain ⟨p, hp, rfl⟩ := (mem_cycEdges_iff_vert A ρ w).mp hw
    let L := (range k).image (fun j => (p + j) % A.len ρ)
    have hi : L.image (vert A ρ) = (range k).image (fun j => vert A ρ (p + j)) := by
      rw [show L = _ from rfl, image_image]
      exact image_congr (fun j _ => vert_mod A ρ (p + j))
    refine mem_image.mpr ⟨L, mem_powersetCard.mpr ⟨?_, ?_⟩, hi⟩
    · intro a ha
      obtain ⟨j, -, rfl⟩ := mem_image.mp ha
      rw [mem_range, ← hρ]
      exact Nat.mod_lt _ (by omega)
    · have h1 : L.card ≤ k := card_image_le.trans (le_of_eq (card_range k))
      have h2 := card_image_le (s := L) (f := vert A ρ)
      rw [hi, hc] at h2
      exact h1.antisymm h2
  · refine card_image_le.trans ?_
    rw [card_powersetCard, card_range, Nat.choose_succ_self_right,
      card_cycEdges (A.cyc_injective ρ) hk (by omega), hρ]

variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ} {simp : Bool}

/-- Bookkeeping for the Stage 1 choice of set-aside cycles. When the
design has no simplex templates this requires all the sets to be empty. -/
def SimplexOK (simp : Bool) (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)) : Prop :=
  ∀ i, ∀ ρ ∈ SA i, (F i).len ρ = k + 1 ∧ simp = true

lemma simplexOK_empty (F : RRow k J hm C → TightCycleFactor k V) :
    SimplexOK false F (fun _ => ∅) := by simp [SimplexOK]

lemma simplexOK_short (F : RRow k J hm C → TightCycleFactor k V) :
    SimplexOK true F (fun i => shortCycles (F i)) := by
  intro i ρ hρ
  exact ⟨(mem_filter.mp hρ).2, rfl⟩

/-- The ordered vertices of a simplex placement in a row. -/
def trialSimplex (A : TightCycleFactor k V) (φ : Equiv.Perm V)
    (ρ : Fin A.numCycles) : Fin (k + 1) → V :=
  fun j => φ (vert A ρ j)

lemma trialSimplex_injective (A : TightCycleFactor k V) (φ : Equiv.Perm V)
    (ρ : Fin A.numCycles) : Function.Injective (trialSimplex A φ ρ) := by
  intro a b hab
  have := A.le_len ρ
  exact Fin.ext (vert_inj A (ρ := ρ) (ρ' := ρ) (p := a) (p' := b)
    (by omega) (by omega) (φ.injective hab)).2

lemma trialSimplex_interior (h : RowsOK F SA ω ℓ) {i : RRow k J hm C} {φ : Equiv.Perm V}
    (hφ : φ ∈ rowFills α F SA ω i) {ρ : Fin (F i).numCycles} (hρ : ρ ∈ SA i)
    (j : Fin (k + 1)) : trialSimplex (F i) φ ρ j ∈ interior α i.1 := by
  have he := no_units_of_set_aside (h.valid i) (ρ := ρ) hρ
  have hj : j.val < (F i).len ρ := j.isLt.trans_le ((F i).le_len ρ)
  apply fill_interior α h hφ
  intro hmem
  obtain ⟨q, hq, a, ha, heq⟩ := mem_ancSrc.mp hmem
  exact upos_ne_vert (h.valid i) hq (lt_ulen_of_lt (h.valid i) (h.hu' i) hq ha) he hj heq

/-- The placement of a set-aside cycle. The simplex template omits
the gap coordinate, so its value in the cell is immaterial. -/
def trialSimplexEdges (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA) (i : RRow k J hm C)
    (φ : Equiv.Perm V) (ρ : Fin (F i).numCycles) : Finset (Finset (U5 V k hm C m) × Col5 k J) :=
  if hφ : φ ∈ rowFills α F SA ω i then
    if hρ : ρ ∈ SA i then
      (T5 k J simp).pEdges (cl5 α) (plOf α i.1 .simplex (fun _ => (hs i ρ hρ).2)
        (i.2.1, i.2.2, 0) (trialSimplex (F i) φ ρ) (trialSimplex_injective (F i) φ ρ)
        (trialSimplex_interior α h hφ hρ))
    else ∅
  else ∅

lemma image_trialSimplex (A : TightCycleFactor k V) (φ : Equiv.Perm V) (ρ : Fin A.numCycles)
    {L : Finset ℕ} (hL : L ⊆ range (k + 1)) :
    (finL (k + 1) L).image (trialSimplex A φ ρ) = (L.image (vert A ρ)).image φ := by
  rw [image_image]
  ext v
  rw [mem_image, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, mem_finL.mp ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, mem_range.mp (hL ha)⟩, mem_finL.mpr ha, rfl⟩

/-- Simplex placements never contribute to boundary masses. -/
lemma bE_notMem_trialSimplexEdges (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (i : RRow k J hm C) (φ : Equiv.Perm V) (ρ : Fin (F i).numCycles)
    (g : Pool k J) (τ : BType k) (x : CellC k hm C m) (E : Finset V) :
    bE g τ x E ∉ trialSimplexEdges α h hs i φ ρ := by
  unfold trialSimplexEdges
  intro hb
  split_ifs at hb with hφ hρ
  case neg => exact notMem_empty _ hb
  case neg => exact notMem_empty _ hb
  unfold plOf at hb
  erw [mem_pEdges_mkPl (J := J) h.hk (by have := h.hJ; omega)] at hb
  rcases hb with (⟨_, _, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, hne, -⟩)
  · exact absurd (congrArg Prod.snd he) nofun
  · exact absurd (congrArg Prod.snd he) nofun
  · exact absurd (congrArg Prod.snd he) nofun
  · exact hne rfl

/-- Internal encoding incidence in a simplex placement. -/
theorem pE_mem_trialSimplexEdges (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    {i : RRow k J hm C} {φ : Equiv.Perm V} (hφ : φ ∈ rowFills α F SA ω i)
    {ρ : Fin (F i).numCycles} (hρ : ρ ∈ SA i) (e : Finset V) :
    pE e ∈ trialSimplexEdges α h hs i φ ρ ↔
      ∃ w ∈ cycEdges k ((F i).cyc ρ), w.image φ = e := by
  unfold trialSimplexEdges
  rw [dite_eq_left hφ, dite_eq_left hρ,
    simplex_cycEdges (by have := h.hk; omega) _ ρ (hs i ρ hρ).1]
  unfold plOf
  erw [mem_pEdges_mkPl (J := J) h.hk (by have := h.hJ; omega)]
  constructor
  · rintro (⟨_, _, he⟩ | ⟨_, he⟩ | ⟨L, hL, he⟩ | ⟨_, hne, -⟩)
    · exact absurd (congrArg Prod.snd he) nofun
    · exact absurd (congrArg Prod.snd he) nofun
    · have he' := map_injective _ (Prod.mk.inj he).1
      refine ⟨_, mem_image.mpr ⟨L, mem_powersetCard.mpr hL, rfl⟩, ?_⟩
      exact (image_trialSimplex (F i) φ ρ hL.1).symm.trans he'.symm
    · exact absurd rfl hne
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨L, hL, rfl⟩ := mem_image.mp hw
    exact .inr (.inr (.inl ⟨L, mem_powersetCard.mp hL,
      congrArg pE (image_trialSimplex (F i) φ ρ (mem_powersetCard.mp hL).1).symm⟩))

/-- Number of placements in the filled row that contain the coloured edge `f`.
For words the sum runs over all units with zero contribution from marked gaps. -/
def placementCount (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (i : RRow k J hm C) (φ : Equiv.Perm V) (f : Finset (U5 V k hm C m) × Col5 k J) : ℝ :=
  wordIncidence α simp h i φ f +
    ∑ ρ ∈ SA i, if f ∈ trialSimplexEdges α h hs i φ ρ then 1 else 0

/-- The mass of an encoding as defined in Stage 4, using both kinds of placements. -/
def placementMass (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (ε : (Fin (2 * k) → V) → ℝ) (f : Finset (U5 V k hm C m) × Col5 k J) : ℝ :=
  ∑ i, ∑ φ, fillP α F SA ω ε i φ * placementCount α h hs i φ f

/-- For every filling, counting placements that contain the internal encoding
of `e` gives the number of nonexceptional windows without anchors equal to `e`. -/
theorem placementCount_pE (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    {i : RRow k J hm C} {φ : Equiv.Perm V} (hφ : φ ∈ rowFills α F SA ω i) (e : Finset V) :
    placementCount α h hs i φ (pE e) =
      (((inside (rowData F SA i (ω i))).filter fun w => w.image φ = e).card : ℝ) := by
  have hi := sum_inside (h.valid i) (h.hu i) h.hk
    (fun w => if w.image φ = e then (1 : ℝ) else 0)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hi
  rw [hi, placementCount, wordIncidence_pE α simp h hφ]
  congr 1
  apply sum_congr rfl
  intro ρ hρ
  rw [sum_window_indicator]
  simp only [pE_mem_trialSimplexEdges α h hs hφ hρ]
  rfl

/-- Identification of the internal placement mass with the quantity in Lemma 5.1. -/
theorem placementMass_pE (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    (ε : (Fin (2 * k) → V) → ℝ) (e : Finset V) :
    placementMass α h hs ε (pE e) = intWin α F SA ω ε e := by
  unfold placementMass intWin
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro φ _
  by_cases hφ : φ ∈ rowFills α F SA ω i
  · rw [placementCount_pE α h hs hφ]
    rfl
  · simp [fillP, hφ]

/-- Equation (5.8) for the placement mass of a boundary encoding. -/
theorem placementMass_bE (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    {ε : (Fin (2 * k) → V) → ℝ} (hε : ∀ T, ε (tau T) = - ε T)
    (g : Pool k J) (τ : BType k) (x : CellC k hm C m)
    (E : Finset V) (hE : E ⊆ interior α g) (hEc : E.card = k - τ.j)
    (hsz : k ≤ Fintype.card V - (k - 1) * m) :
    placementMass α h hs ε (bE g τ x E) =
      (mslot (markOf F SA) ω g τ x.1 x.2.2 : ℝ) *
        (1 / ((Fintype.card V - (k - 1) * m).choose (k - τ.j) : ℝ)) := by
  rw [← wordMass_bE α simp h hε g τ x E hE hEc hsz]
  simp only [placementMass, wordMass, placementCount, bE_notMem_trialSimplexEdges,
    ↓reduceIte, sum_const_zero, add_zero]

/-- Lemma 5.1(ii), uniformly over possible edges of every main colour.
`X` is the common expected window count and `Y` bounds the exceptional
contribution, as in part (i). -/
theorem placementMass_ge (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    {ε : (Fin (2 * k) → V) → ℝ} (hε : ∀ T, ε (tau T) = - ε T)
    (hε1 : ∀ T, |ε T| ≤ 1) {X Y : ℝ}
    (hwin : ∀ e : Finset V, e.card = k →
      expWin α F SA ω ε e = X ∧ excWin α F SA ω ε e ≤ Y ∧ bdWin α F SA ω ε e ≤ X / 4)
    (hC : 0 < C) (h2 : Fintype.card V < 4 * J * m)
    (hsz : k ≤ Fintype.card V - (k - 1) * m) {cC : ℝ} (hcC : 0 ≤ cC)
    (hCn : cC * (Fintype.card V : ℝ) ≤ (C : ℝ)) (Λ : ℝ) (hΛC : Λ ≤ (C : ℝ) / 2)
    (hM1 : ∀ (g : Pool k J) (b : BCoord k hm) (z : ZMod m),
      ((univ.filter fun c' : Fin C => z ∈ markOf F SA (g, (b, c')) (ω (g, (b, c')))).card : ℝ) ≤
        Λ)
    {f : Finset (U5 V k hm C m) × Col5 k J}
    (hf : (T5 k J simp).Possible (cl5 α) f) (hmain : Col5.aux f.2 = false) :
    min (3 * X / 4 - Y) (cC / 2 * (1 / (8 * (J : ℝ))) ^ k) ≤ placementMass α h hs ε f := by
  rcases possible_main h.hk (by have := h.hJ; omega) α hf hmain with
    ⟨e, he, rfl⟩ | ⟨g, τ, x, E, hEc, hE, rfl⟩
  · rw [placementMass_pE]
    obtain ⟨h1, hx, hb⟩ := hwin e he
    exact (min_le_left _ _).trans (intWin_ge α hε1 e h1 hb hx)
  · rw [placementMass_bE α h hs hε g τ x E (fun _ hv => hE _ hv) hEc hsz]
    exact (min_le_right _ _).trans (slot_mass_ge h hC h2 hsz hcC hCn Λ hΛC hM1 g τ x.1 x.2.2)

end

end TCF.Section5
