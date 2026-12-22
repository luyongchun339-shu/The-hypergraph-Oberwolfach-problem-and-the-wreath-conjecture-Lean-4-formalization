/- Stage 7. Slot and line families used in the finite sampling argument. -/
module

public import TightCycleFactors.StageThinRates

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

variable {ι : Type} [Fintype ι] {c c₃ δ₀ δ : ℝ} {a : ℕ}
  {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m}
  {β : (Fin (2*k) → V) → ℝ} {H : Finset (Finset V)} {G : ι → TightCycleFactor k V}
  {Φ : RRow k J hm C → Equiv.Perm V}

variable (R : Ready simp c c₃ δ₀ δ a α F SA ω β H G Φ)

def testOrder (k J : ℕ) (simp : Bool) :=
  1 + Fintype.card (Dir k) * (capC k J + 1) + capC k J + Fintype.card (Pool k J) +
    Fintype.card (BType k) + Fintype.card (T5 k J simp).Cls + Fintype.card (T5 k J simp).Col

abbrev Tests (V : Type) [Fintype V] (k J hm C m : ℕ) (simp : Bool) :=
  LineIndex (T5 k J simp) (U5 V k hm C m)

include R in
lemma family_bounds (hn : testOrder k J simp ≤ Fintype.card V) :
    Fintype.card (Index k J hm C m) ≤ Fintype.card V ^ (2*k+5) ∧
    Fintype.card (Tests V k J hm C m simp) ≤ Fintype.card V ^ (2*k+5) := by
  let n := Fintype.card V
  have hpos : 0 < n := Fintype.card_pos
  unfold testOrder at hn
  have hmle := (sizes α R).2.1
  have hc := R.chi
  have hmn := R.rows.hm2
  constructor
  · have he : Fintype.card (Index k J hm C m) = Fintype.card (Pool k J) *
        (Fintype.card (BType k) * (hm ^ (k-2) * (C*m))) := by
      simp only [Index,CellC,BCoord,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rw [he]
    apply le_trans (b := n * (n * (n^(k-2) * (n^2 * n))))
    · have hC : C ≤ n^2 := by
        rw [sq]
        exact hc.trans (Nat.mul_le_mul_right _ (by unfold n;omega))
      unfold n at *
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul hC hmle)))
    · rw [← pow_succ, ← pow_add, ← pow_succ', ← pow_succ']
      exact Nat.pow_le_pow_right hpos (by omega)
  · apply le_trans (b := Fintype.card V ^ (2*(k-1)+2))
    · apply line_index_card _ _ _ (by omega) (by omega)
      rw [sq]
      exact (card_U5 k _ R.rows.hm2 hmle hc).trans (Nat.mul_le_mul_right _ (by omega))
    exact Nat.pow_le_pow_right hpos (by omega)

include R in
theorem choices_realized (hc : 0 < c) (i : Index k J hm C m) (f : Edge5 V k J hm C m)
    (hf : f ∈ choices α i) : f ∈ enc5 α k hm C simp (physicalEdge α f) := by
  have hJ := R.rows.hJ
  refine (enc_iff α R.rows.hk (by omega)).mpr
    ⟨⟨possible_mass α R.rows R.sa β (mass_pos α R hc i hf).1, ?_⟩,rfl⟩
  obtain ⟨E,_,rfl⟩ := mem_image.mp hf
  rfl

theorem choices_rate (hc : 0 < c) (ξ d : ℝ) (i : Index k J hm C m) :
    ∑ f ∈ choices α i, rate α R ξ d f = (1+d) * target F SA ω i := by
  have hz : 0 < (choices α i).card := by
    have hj := R.rows.hJ
    have hs := (sizes α R).2.2
    rw [choices_card]
    exact Nat.choose_pos (by omega)
  have h (f) (hf : f ∈ choices α i) :
      rate α R ξ d f = (1+d) * ((target F SA ω i : ℝ) * (1 / (choices α i).card)) := by
    rw [rate, choices_spec α hf, ite_eq_right (by simp), mu,(mass_pos α R hc i hf).2]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
  have hx : (0:ℝ) < (choices α i).card := Nat.cast_pos.mpr hz
  field_simp

def tests (k hm C : ℕ) (simp : Bool) (l : Tests V k J hm C m simp) :=
  line5 simp α l.1.val l.2.1 l.2.2.val

/-- Exact targets, a sparse set of marked physical edges and both auxiliary
events hold for one and the same realization. -/
theorem joint (k J : ℕ) (simp : Bool) (c d : ℝ) (hc : 0<c) (hd : 0<d) (hJ : 0<J) :
    ∃ n₀ : ℕ, ∀ (V ι : Type) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι],
    n₀ ≤ Fintype.card V →
    ∀ {hm C m : ℕ} [NeZero m] {c₃ δ₀ δ : ℝ} {a : ℕ}
      (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
      {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
      {ω : RRow k J hm C → Finset (ZMod m) × ZMod m}
      {β : (Fin (2*k) → V) → ℝ} {H : Finset (Finset V)} {G : ι → TightCycleFactor k V}
      {Φ : RRow k J hm C → Equiv.Perm V}
      (R : Ready simp c c₃ δ₀ δ a α F SA ω β H G Φ) (ξ : ℝ)
      (hv : Valid (enc5 α k hm C simp) (rate α R ξ d) d), δ ≤ d * slotLo k J c / 2 →
    ∀ A B : Trial V k J hm C m → Prop,
      μ (law _ _ _ hv) {x | ¬ A x} ≤ ENNReal.ofReal (1/8) →
      μ (law _ _ _ hv) {x | ¬ B x} ≤ ENNReal.ofReal (1/8) →
      ∃ x, A x ∧ B x ∧ (∀ e f b, x e = some (f,b) → f ∈ enc5 α k hm C simp e) ∧
        (∀ i, ∃ b : Finset (Edge5 V k J hm C m), b.card = target F SA ω i ∧
          (outcome (choices α i) (physicalEdge α) keep x).filter
            (fun f => physicalEdge α f ∈ H \ excUnion5 F SA ω Φ) ⊆ b ∧
          b ⊆ (outcome (choices α i) (physicalEdge α) chose x).filter
            (fun f => physicalEdge α f ∈ H \ excUnion5 F SA ω Φ)) ∧
        ∀ (s : Finset (U5 V k hm C m)) (κ : Cls5 k J) (b : Col5 k J),
          s.card = k-1 → b.aux = false →
          (((line5 simp α s κ b).filter fun e => marked (x e)).card : ℝ) ≤
            3*d*Fintype.card V := by
  obtain ⟨n₀,hn₀⟩ := simultaneous_round (2*k+5) (slotLo k J c) d
    (by unfold slotLo; positivity) hd
  refine ⟨max n₀ (testOrder k J simp),?_⟩
  intro V ι _ _ _ _ hn hm C m _ c₃ δ₀ δ a α F SA ω β H G Φ R ξ hv he A B ha hb
  obtain ⟨hi,hl⟩ := family_bounds α R (by omega)
  obtain ⟨x,hA,hB,hx,hr,hf⟩ := hn₀ (Fintype.card V) (by omega) _ _ _ _ _ _ hv
    (physicalEdge α) (choices α) (target F SA ω) (tests α k hm C simp)
    (H \ excUnion5 F SA ω Φ) hi hl (choices_inj α) (choices_realized α R hc)
    (choices_rate α R hc ξ d) (target_bound α R hc) (loss_bound α R hc hd he)
    (fun l => card_line5 (simp := simp) R.rows.hk (by have := R.rows.hJ;omega)
      R.rows.hm2 _ _ l.2.2.property) A B ha hb
  refine ⟨x,hA,hB,hx,hr,?_⟩
  intro s κ b hs hb
  exact hf (⟨s,mem_powersetCard.mpr ⟨subset_univ _,hs⟩⟩,κ,⟨b,hb⟩)

end TCF.Section5.Thin
