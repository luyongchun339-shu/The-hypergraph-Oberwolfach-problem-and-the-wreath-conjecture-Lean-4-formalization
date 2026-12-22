/-
Marginals of exceptional vertices and set-aside cycles under the biased row trial.
-/
module

public import TightCycleFactors.StageWeightForms

@[expose] public section
set_option linter.unusedSectionVars false
open Finset
open scoped Classical

namespace TCF.Section5.StageWeight
open Section6 UnitData

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ} [NeZero m]
variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ} {simp : Bool}

lemma untouched (h : RowsOK F SA ω ℓ) (i : RRow k J hm C)
    (x : V) (hx : x ∈ (rowData F SA i (ω i)).excVerts ∨
      ∃ ρ ∈ SA i, ∃ a < (F i).len ρ, vert (F i) ρ a = x)
    (σ : Σ _ : ℕ, ℕ) (hσ : σ ∈ segs (rowData F SA i (ω i))) :
    mswap k (sgL (rowData F SA i (ω i))) σ x = x := by
  have hk := h.hk
  obtain ⟨hq,hl,ha⟩ := seg_spec (h.valid i) (h.hu i) (by omega) hσ
  have hne (j : ℕ) (hj : j < 2*k) : x ≠ sgL (rowData F SA i (ω i)) σ j := by
    rcases hx with he | ⟨ρ,hr,a,ha',rfl⟩
    · intro h'
      rw [h'] at he
      exact hl ((upos_mem_excVerts_iff (h.valid i) hq (ha j hj)).mp he).1
    · exact (upos_ne_vert (h.valid i) hq (ha j hj)
        (no_units_of_set_aside (h.valid i) (ρ := ρ) hr) ha').symm
  exact Equiv.swap_apply_of_ne_of_ne (hne _ (by omega)) (hne _ (by omega))

lemma tuple_prob (h : RowsOK F SA ω ℓ) {ε : (Fin (2*k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (i : RRow k J hm C)
    {d : ℕ} (hd : d ≤ Fintype.card V - (k-1) * m)
    (u w : Fin d → V) (hu : Function.Injective u) (hw : Function.Injective w)
    (hA : ∀ a, u a ∉ ancSrc (rowData F SA i (ω i))) (hi : ∀ a, w a ∈ interior α i.1)
    (hfix : ∀ a, u a ∈ (rowData F SA i (ω i)).excVerts ∨
      ∃ ρ ∈ SA i, ∃ b < (F i).len ρ, vert (F i) ρ b = u a) :
    ∑ φ, fillP α F SA ω ε i φ * (if ∀ a, φ (u a) = w a then 1 else 0) =
      1 / ((Fintype.card V - (k-1)*m).descFactorial d : ℝ) := by
  let R := rowData F SA i (ω i)
  let f := ancMap R (rowAnc α i (ω i).2)
  let G : Equiv.Perm V → ℝ := fun φ => if ∀ a, φ (u a) = w a then 1 else 0
  have hinv (σ) (hσ : σ ∈ segs R) (φ : Equiv.Perm V) : G (φ * mswap k (sgL R) σ) = G φ := by
    unfold G
    exact if_congr (forall_congr' fun a => by
      rw [Equiv.Perm.mul_apply, untouched h i _ (hfix a) σ hσ]) rfl rfl
  have hI (a) (x) (hx : x ∈ ancSrc R) : w a ≠ f x := by
    intro he
    have hx' := mem_image_of_mem (ancMap R (rowAnc α i (ω i).2)) hx
    rw [h.image_ancMap α i] at hx'
    exact (mem_sdiff.mp hx').2 (show f x ∈ interior α i.1 by rw [← he]; exact hi a)
  rw [sum_fillP_mul α ε i G]
  have hsum : ∑ φ ∈ rowFills α F SA ω i, G φ * rowW F SA ω ε i φ =
      ∑ φ ∈ fills (ancSrc R) f, G φ :=
    sum_bias_inv (h.segSys i) (by have := h.hk; omega) hε f G hinv
  rw [hsum]
  unfold G
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hh : ((fills (ancSrc R) f).filter fun φ => ∀ a, φ (u a) = w a).card =
      (Fintype.card V - (k-1)*m - d).factorial := by
    rw [← h.card_ancSrc i]
    have hd' := PermCount.card_perm_tuple _ _ (h.injOn α i) u w hu hw hA hI
    rw [Fintype.card_fin] at hd'
    rw [← hd']
    congr 1
    ext φ
    rw [mem_filter, mem_fills, FinProb.mem_filter' _, and_iff_right (mem_univ _)]
  rw [hh]
  let s := Fintype.card V - (k-1)*m
  have hs := factorial_pos_real s
  have hsp : (0:ℝ) < (s.descFactorial d : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hd
  have he : ((s - d).factorial : ℝ) * (s.descFactorial d : ℝ) = (s.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hd
  change 1 / (s.factorial : ℝ) * ((s-d).factorial : ℝ) = 1 / (s.descFactorial d : ℝ)
  rw [one_div, inv_mul_eq_div, div_eq_div_iff hs.ne' hsp.ne', one_mul, he]

theorem prob_cycle (h : RowsOK F SA ω ℓ) {ε : (Fin (2*k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (i : RRow k J hm C)
    (hd : k+1 ≤ Fintype.card V - (k-1) * m) (w : Fin (k+1) → V)
    (hw : Function.Injective w) (hi : ∀ a, w a ∈ interior α i.1)
    (ρ : Fin (F i).numCycles) (hr : ρ ∈ SA i) :
    ∑ φ, fillP α F SA ω ε i φ * (if trialSimplex (F i) φ ρ = w then 1 else 0) =
      1 / ((Fintype.card V - (k-1)*m).descFactorial (k+1) : ℝ) := by
  let u : Fin (k+1) → V := fun a => vert (F i) ρ a
  have hu : Function.Injective u :=
    fun a b hab => Fin.ext (vert_inj (F i) (a.isLt.trans_le ((F i).le_len ρ))
      (b.isLt.trans_le ((F i).le_len ρ)) hab).2
  have hA (a) : u a ∉ ancSrc (rowData F SA i (ω i)) := by
    intro ha
    obtain ⟨q,hq,b,hb,he⟩ := mem_ancSrc.mp ha
    exact upos_ne_vert (h.valid i) hq (lt_ulen_of_lt (h.valid i) (h.hu' i) hq hb)
      (no_units_of_set_aside (h.valid i) (ρ := ρ) hr) (a.isLt.trans_le ((F i).le_len ρ)) he
  rw [← tuple_prob α h hε i hd u w hu hw hA hi
    (fun a => .inr ⟨ρ,hr,a,a.isLt.trans_le ((F i).le_len ρ),rfl⟩)]
  apply sum_congr rfl
  intro φ _
  exact congrArg (_ * ·) (if_congr funext_iff rfl rfl)

lemma exc_disjoint_anc (h : RowsOK F SA ω ℓ) (i : RRow k J hm C) (x : V)
    (hx : x ∈ (rowData F SA i (ω i)).excVerts) :
    x ∉ ancSrc (rowData F SA i (ω i)) := by
  intro ha
  obtain ⟨q,hq,b,hb,rfl⟩ := mem_ancSrc.mp ha
  have hh := ((upos_mem_excVerts_iff (h.valid i) hq
    (lt_ulen_of_lt (h.valid i) (h.hu' i) hq hb)).mp hx).2
  omega

theorem prob_exception (h : RowsOK F SA ω ℓ) {ε : (Fin (2*k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (i : RRow k J hm C)
    (hd : 1 ≤ Fintype.card V - (k-1) * m) (v : V) (hv : v ∈ interior α i.1) :
    ∑ φ, fillP α F SA ω ε i φ *
      (if v ∈ (rowData F SA i (ω i)).excVerts.image φ then 1 else 0) =
      ((rowData F SA i (ω i)).excVerts.card : ℝ) / ((Fintype.card V - (k-1)*m : ℕ) : ℝ) := by
  let E := (rowData F SA i (ω i)).excVerts
  have he (φ : Equiv.Perm V) : (if v ∈ E.image φ then (1:ℝ) else 0) =
      ∑ x ∈ E, if φ x = v then (1:ℝ) else 0 := by
    rw [← sum_image φ.injective.injOn (f := fun y => if y = v then (1:ℝ) else 0)]
    simp only [sum_ite_eq']
  unfold E at he
  simp_rw [he,mul_sum]
  rw [sum_comm]
  have hx (x : V) (hxe : x ∈ E) :
      ∑ φ, fillP α F SA ω ε i φ * (if φ x = v then 1 else 0) =
      1 / ((Fintype.card V - (k-1)*m : ℕ) : ℝ) := by
    have hu : Function.Injective (fun _ : Fin 1 => x) := fun _ _ _ => Subsingleton.elim _ _
    have hw : Function.Injective (fun _ : Fin 1 => v) := fun _ _ _ => Subsingleton.elim _ _
    simpa using tuple_prob α h hε i hd _ _ hu hw
      (fun _ => exc_disjoint_anc h i x hxe) (fun _ => hv) (fun _ => .inl hxe)
  rw [sum_congr rfl hx, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

end
end TCF.Section5.StageWeight
