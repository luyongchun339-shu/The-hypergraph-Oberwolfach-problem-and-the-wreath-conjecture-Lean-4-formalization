/-
Stage 5 of Fan and Lu. Exceptional pieces can be embedded simultaneously
without collisions, with few deleted edges on every relevant line.
-/
module

public import TightCycleFactors.StageExcRows

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TCF.Section5
open Section6 UnitData Sparse Exc

namespace Exc

variable {k : ℕ} {V : Type} [Fintype V]

abbrev Stars (k : ℕ) (V : Type) [Fintype V] := ↥(powersetCard (k-1) (univ : Finset V))

abbrev AllLines (k J : ℕ) (U : Type) [Fintype U] :=
  ↥(powersetCard (k-1) (univ : Finset U)) × Cls5 k J × Col5 k J

lemma count_indices (k J : ℕ) (simp : Bool) (U V : Type) [Fintype U] [Fintype V]
    (hU : Fintype.card U ≤ Fintype.card V ^ 2)
    (hκ : Fintype.card (Cls5 k J) ≤ Fintype.card V)
    (hc : Fintype.card (Col5 k J) ≤ Fintype.card V)
    (hn : 3 ≤ Fintype.card V) :
    Fintype.card ((Stars k V ⊕ LineIndex (T5 k J simp) U) ⊕ AllLines k J U) ≤
      Fintype.card V ^ (2*(k-1)+2+1) := by
  let n := Fintype.card V
  let D := 2*(k-1)+2
  have h1 : Fintype.card (Stars k V) ≤ n^D := by
    unfold Stars
    rw [Fintype.card_coe, card_powersetCard, card_univ]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right
      (show 0 < n by unfold n; omega) (by unfold D; omega))
  have h2 : Fintype.card (LineIndex (T5 k J simp) U) ≤ n^D :=
    line_index_card _ U hU hκ hc
  have h3 : Fintype.card (AllLines k J U) ≤ n^D := by
    unfold AllLines D
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,card_powersetCard,card_univ,
      pow_add,pow_mul]
    apply Nat.mul_le_mul ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hU _))
    rw [sq]
    exact Nat.mul_le_mul hκ hc
  rw [Fintype.card_sum,Fintype.card_sum,pow_succ]
  exact (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans
    (le_trans (show n^D + n^D + n^D ≤ n^D * 3 by omega) (Nat.mul_le_mul_left _ hn))

end Exc

/-- Stage 5, second application of Lemma 2.5. The codegree control is
obtained directly by including all stars as additional window tests. -/
theorem sparse_exceptional (k J B : ℕ) (simp : Bool) (hk : 3 ≤ k) (hJ : 2*k ≤ 5*J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V],
      n₀ ≤ Fintype.card V →
    ∀ (hm C m : ℕ) [NeZero m], m = 2 * hm → 2 * (J*m) ≤ Fintype.card V →
      C ≤ B * Fintype.card V →
    ∀ (α : Fin J × ZMod m ↪ V) (H : Finset (Finset V)),
      (maxCodegree k (kCompl k H) : ℝ) ≤ η * Fintype.card V →
    ∀ (F : RRow k J hm C → TightCycleFactor k V)
      (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
      (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (ℓ : ℕ),
      RowsOK F SA ω ℓ →
      (∀ i, ((rowData F SA i (ω i)).excVerts.card : ℝ) ≤ η * Fintype.card V) →
      (∀ e : Finset V, e.card = k → excWin α F SA ω 0 e ≤ η) →
      ∃ Φ : RRow k J hm C → Equiv.Perm V,
      (∀ i, Φ i ∈ rowFills α F SA ω i) ∧
      (∀ i w, w ∈ excWins (rowData F SA i (ω i)) → ∀ j t, t ∈ excWins (rowData F SA j (ω j)) →
        w.image (Φ i) = t.image (Φ j) → i = j) ∧
      excUnion5 F SA ω Φ ⊆ H ∧
      (maxCodegree k (excUnion5 F SA ω Φ) : ℝ) ≤ ε * Fintype.card V ∧
      (∀ (s : Finset (U5 V k hm C m)) (κ : Cls5 k J) (c : Col5 k J),
        s.card = k-1 → c.aux = false →
        (((line5 simp α s κ c).filter fun e => e ∈ excUnion5 F SA ω Φ).card : ℝ) ≤
          ε * Fintype.card V) ∧
      (∀ (s : Finset (U5 V k hm C m)) (κ : Cls5 k J) (c : Col5 k J), s.card = k-1 →
        (((haux5 α (markOf F SA) ω \ auxAfter α F SA ω Φ).filter fun f =>
          f ∈ (T5 k J simp).line (cl5 α) s κ c).card : ℝ) ≤ ε * Fintype.card V) := by
  let b := 1 + Fintype.card (Dir k) * (B+1)
  obtain ⟨η,hη,n₀,hrun⟩ := Plan.run_two (show 1 ≤ k by omega) (2*(k-1)+2+1) b hε
  refine ⟨η,hη,n₀ + 3 + b + Fintype.card (Cls5 k J) + Fintype.card (Col5 k J),?_⟩
  intro V _ _ _ hn hm C m inst hm2 hsize hC α H hH F SA ω ℓ h hE hM
  let n := Fintype.card V
  let U := U5 V k hm C m
  let P := rowPlan α h
  have hm' := Nat.le_mul_of_pos_left m (show 0 < J by omega)
  have hu : Fintype.card U ≤ b*n := card_U5 k B hm2 (by omega) hC
  have hu' : Fintype.card U ≤ n^2 := by
    rw [sq]
    exact hu.trans (Nat.mul_le_mul_right _ (by unfold n; omega))
  let Main := Stars k V ⊕ LineIndex (T5 k J simp) U
  let Aux := AllLines k J U
  let L : Main → Finset (Finset V) := Sum.elim (fun a => Plan.star k a.val)
    (fun a => line5 simp α a.1.val a.2.1 a.2.2.val)
  let M : Aux → Finset (RRow k J hm C × V) :=
    fun a => xTests α simp a.1.val a.2.1 a.2.2
  have hcnt : Fintype.card (Main ⊕ Aux) ≤ n ^ (2*(k-1)+2+1) :=
    count_indices k J simp U V hu' (by omega) (by omega) (by omega)
  have ha (i) : 2 * (P.A i).card ≤ n := by
    change 2 * (ancSrc (rowData F SA i (ω i))).card ≤ n
    rw [h.card_ancSrc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right m (by have := h.hJ; omega : k-1 ≤ J))).trans hsize
  have hmss (e : Finset V) (he : e.card = k) : P.mass e ≤ η := by
    rw [show P = rowPlan α h from rfl, mass_eq]
    exact hM e he
  have hl (a : Main) : (L a).card ≤ n := by
    cases a with
    | inl i => exact Plan.card_star (by omega) (mem_powersetCard.mp i.property).2
    | inr i => exact card_line5 hk hJ hm2 _ _ i.2.2.property
  have hunif (a : Main) : IsKGraph k (L a) := by
    cases a with
    | inl i => exact fun _ he => mem_completeKGraph.mp (mem_filter.mp he).1
    | inr i => exact uniform_line5 hk hJ i.2.2.property
  have hstar (S : Finset V) (hS : S.card = k-1) : ∃ j, L j = Plan.star k S :=
    ⟨.inl ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hS⟩⟩,rfl⟩
  have hmarks (a : Aux) : (M a).card ≤ b*n :=
    (xTests_size α simp a.1.val a.2.1 a.2.2).trans hu
  obtain ⟨Φ,hΦ,hΔ,hL,hX⟩ := hrun _ V (by omega) P P.D H (fun _ => Subset.refl _)
    ha hE hmss hH Main Aux L M hcnt hl hunif hstar hmarks
  refine ⟨Φ,hΦ.1,hΦ.2.1,hΦ.2.2,hΔ,?_,?_⟩
  · intro s κ c hs hc
    let j : Main := .inr (⟨s,mem_powersetCard.mpr ⟨subset_univ _,hs⟩⟩,κ,⟨c,hc⟩)
    apply le_trans _ (hL j)
    apply Nat.cast_le.mpr
    have he : (line5 simp α s κ c).filter (· ∈ excUnion5 F SA ω Φ) =
        (excUnion5 F SA ω Φ).filter (· ∈ line5 simp α s κ c) := by
      ext
      simp only [mem_filter,and_comm]
    exact (congrArg Finset.card he).le
  · intro s κ c hs
    let j : Aux := (⟨s,mem_powersetCard.mpr ⟨subset_univ _,hs⟩⟩,κ,c)
    apply le_trans _ (hX j)
    apply Nat.cast_le.mpr
    apply (xTests_transfer α h simp Φ s κ c).trans
    apply card_le_card
    exact fun _ hf => (FinProb.mem_filter' _).mpr ((FinProb.mem_filter' _).mp hf)

end TCF.Section5
