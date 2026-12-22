/- Stage 5. Rows with reserved anchors, window mass and exceptional
uses of the auxiliary colour X. -/
module

public import TightCycleFactors.StageExcRun
public import TightCycleFactors.StageRecover
public import TightCycleFactors.StageCompareDegree

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TCF.Section5.Exc
open Section6 UnitData Sparse

variable {k J hm C m ℓ : ℕ} [NeZero m] {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m}

lemma exc_disj (h : RowsOK F SA ω ℓ) (i : RRow k J hm C) :
    Disjoint (rowData F SA i (ω i)).excVerts (ancSrc (rowData F SA i (ω i))) := by
  rw [disjoint_left]
  intro v hv hA
  obtain ⟨q,hq,a,ha,rfl⟩ := mem_ancSrc.mp hA
  have hu := ha.trans_le (le_ulen (h.valid i) (h.hu' i) hq)
  exact (not_le_of_gt ha) ((upos_mem_excVerts_iff (h.valid i) hq hu).mp hv).2

def rowPlan (h : RowsOK F SA ω ℓ) : Plan k (RRow k J hm C) V where
  A i := ancSrc (rowData F SA i (ω i))
  f i := ancMap (rowData F SA i (ω i)) (rowAnc α i (ω i).2)
  W i := excWins (rowData F SA i (ω i))
  D i := (rowData F SA i (ω i)).excVerts
  inj := h.injOn α
  card := fun i w hw => (F i).isKGraph_edges w (mem_filter.mp hw).1
  deg := by
    intro i v
    apply le_trans _ ((F i).degree_edges_singleton (show 0 < k by have := h.hk; omega) v).le
    apply card_le_card
    intro w hw
    obtain ⟨hw,hv⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1,singleton_subset_iff.mpr hv⟩
  sub := fun i _ hw _ hv =>
    mem_union.mpr (excWins_vertices (h.valid i) (h.hu i) h.hk hw hv)
  miss := by
    intro i w hw hs
    obtain ⟨v, hv, he⟩ := not_disjoint_iff.mp (mem_filter.mp hw).2
    exact disjoint_left.mp (exc_disj h i) he (hs hv)
  disj := exc_disj h

/-- Uniform permutation mass is precisely the exceptional-window
expectation estimated in Section 6. -/
lemma mass_eq (h : RowsOK F SA ω ℓ) (e : Finset V) :
    (rowPlan α h).mass e = excWin α F SA ω 0 e := by
  unfold Plan.mass excWin
  apply sum_congr rfl
  intro i _
  rw [sum_fillP_mul α 0 i (fun φ => (((excWins (rowData F SA i (ω i))).filter
      fun w => w.image φ = e).card : ℝ)),
      sum_fills_exc α h (ε := 0) (fun _ => by simp) i e, mul_sum]
  apply sum_congr rfl
  intro w _
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  change _ / ((Fintype.card V - (ancSrc (rowData F SA i (ω i))).card).factorial : ℝ) = _
  rw [h.card_ancSrc i]
  rfl

/-- Row/target pairs whose X edge lies on the requested line. -/
def xTests (simp : Bool) (s : Finset (U5 V k hm C m)) (κ : Cls5 k J) (c : Col5 k J) :=
  univ.filter fun p : RRow k J hm C × V => rowX m p.1 p.2 ∈ (T5 k J simp).line (cl5 α) s κ c

lemma xTests_size (simp : Bool) (s : Finset (U5 V k hm C m)) (κ : Cls5 k J) (c : Col5 k J) :
    (xTests α simp s κ c).card ≤ Fintype.card (U5 V k hm C m) := by
  let R := univ.image fun u : U5 V k hm C m => (insert u s,c)
  apply le_trans _ (show R.card ≤ _ from card_image_le.trans (card_le_univ _))
  apply card_le_card_of_injOn (fun p => rowX m p.1 p.2)
  · intro p hp
    obtain ⟨-,-,hcol,u,-,-,hu⟩ := (FinProb.mem_filter' _).mp hp
    exact mem_image.mpr ⟨u,mem_univ _,Prod.ext hu.symm hcol.symm⟩
  intro p _ p' _ he
  exact Prod.ext (rowX_eq_iff.mp he).1 (rowX_eq_iff.mp he).2

lemma xTests_transfer (h : RowsOK F SA ω ℓ) (simp : Bool)
    (Φ : RRow k J hm C → Equiv.Perm V)
    (s : Finset (U5 V k hm C m)) (κ : Cls5 k J) (c : Col5 k J) :
    ((haux5 α (markOf F SA) ω \ auxAfter α F SA ω Φ).filter fun f =>
      f ∈ (T5 k J simp).line (cl5 α) s κ c).card ≤
    ((Plan.uses (rowPlan α h).D Φ).filter (· ∈ xTests α simp s κ c)).card := by
  let d := fun p : RRow k J hm C × V => rowX m p.1 p.2
  apply le_trans _ (card_image_le (f := d))
  apply card_le_card
  intro f hf
  obtain ⟨-,hmem⟩ := (FinProb.mem_filter' _).mp hf
  obtain ⟨haux,hn⟩ := mem_sdiff.mp ((FinProb.mem_filter' _).mp hf).1
  unfold auxAfter at hn
  have hd := by_contra (fun h' => hn (mem_sdiff.mpr ⟨haux,h'⟩))
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨(i,Φ i u),mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨i,mem_univ _,mem_image_of_mem _ hu⟩,(FinProb.mem_filter' _).mpr ⟨mem_univ _,hmem⟩⟩,rfl⟩

end TCF.Section5.Exc
