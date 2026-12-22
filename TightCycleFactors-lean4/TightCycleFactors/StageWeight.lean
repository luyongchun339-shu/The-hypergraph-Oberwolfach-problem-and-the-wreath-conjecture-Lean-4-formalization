/-
Stage 7. Construct the placement weights for Lemma 2.2 and verify condition (iii).
-/
module

public import TightCycleFactors.StageWeightAux

@[expose] public section
set_option linter.unusedSectionVars false
open Finset
open scoped Classical

namespace TCF.Section5
namespace StageWeight
open Section6 UnitData

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ} [NeZero m]
variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ} {simp : Bool}

lemma size_word (hk : 3 ≤ k) (τ : Tmpl5 k J simp) (b : Bool) (ht : τ.kind = TKind.word b) :
    Fintype.card (Pos5 τ) = k + wlen k J b := by
  rw [Fintype.card_sum, Fintype.card_fin, ht]
  have he : Fintype.card (CPos (.word b) k) = k := by
    unfold CPos
    rw [Fintype.card_subtype,filter_true_of_mem (fun _ _ => .inl nofun),card_univ,card_dir]
    omega
  rw [he]
  rfl

lemma size_cycle (hk : 3 ≤ k) (τ : Tmpl5 k J simp) (ht : τ.kind = TKind.simplex) :
    Fintype.card (Pos5 τ) = k + k := by
  rw [Fintype.card_sum, Fintype.card_fin, ht]
  have he : Fintype.card (CPos .simplex k) = k - 1 := by
    unfold CPos
    rw [Fintype.card_subtype]
    have hh : (univ.filter fun d : Dir k => TKind.simplex ≠ TKind.simplex ∨ d ≠ Dir.z) =
        univ.erase Dir.z := by ext; simp
    rw [hh,card_erase_of_mem (mem_univ _),card_univ,card_dir]
    omega
  rw [he,TKind.len]
  omega

lemma size_interior (h : RowsOK F SA ω ℓ)
    (h1 : 2 * J * m ≤ Fintype.card V) (hn : 20 * J ≤ Fintype.card V) :
    k+1 ≤ Fintype.card V - (k-1)*m ∧
      Fintype.card V ≤ 4 * (Fintype.card V - (k-1)*m + 1 - (k+1)) := by
  have hk := h.hk
  have hJ := h.hJ
  have hu : (k-1)*m ≤ J*m := Nat.mul_le_mul_right m (by omega)
  rw [mul_assoc] at h1
  omega

lemma size_SA (i : RRow k J hm C) : (SA i).card ≤ Fintype.card V := by
  have he : ∑ _ : Fin (F i).numCycles, 1 ≤ ∑ ρ, (F i).len ρ :=
    sum_le_sum (fun ρ _ => by have := (F i).le_len ρ; omega)
  rw [sum_const,smul_eq_mul,mul_one,card_univ,(F i).sum_len] at he
  exact (card_le_univ _).trans he

lemma ratio_bound {n s a : ℕ} {c : ℝ} (hn : 0 < n) (hs : s ≤ n)
    (hks : k+1 ≤ s) (hks' : n ≤ 4 * (s+1-(k+1)))
    (hc : 0 < c) (ha : c * (n:ℝ) ≤ (a:ℝ)) (ha' : a ≤ n) :
    c / (n:ℝ)^k ≤ (a:ℝ) / (s.descFactorial (k+1) : ℝ) ∧
      (a:ℝ) / (s.descFactorial (k+1) : ℝ) ≤ 4^(k+1) / (n:ℝ)^k := by
  have hd : 0 < (s.descFactorial (k+1) : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hks
  have hb : (s.descFactorial (k+1) : ℝ) ≤ (n:ℝ)^(k+1) := by
    exact_mod_cast (Nat.descFactorial_le_pow s (k+1)).trans (Nat.pow_le_pow_left hs _)
  have hd' : (n:ℝ)^(k+1) ≤ 4^(k+1) * (s.descFactorial (k+1) : ℝ) := by
    have he := pow_le_factorial_mul_choose hks'
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    exact he.trans_eq (by ring)
  constructor
  · rw [div_le_div_iff₀ (by positivity) hd]
    refine (mul_le_mul_of_nonneg_left hb hc.le).trans ?_
    rw [pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  · rw [div_le_div_iff₀ hd (by positivity)]
    apply le_trans _ hd'
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha') (by positivity)

lemma probability_word (h : RowsOK F SA ω ℓ) {ε : (Fin (2*k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (hε2 : ∀ T, |ε T| ≤ 1/2)
    (h1 : 2 * J * m ≤ Fintype.card V) (hn : 20 * J ≤ Fintype.card V)
    (i : RRow k J hm C) (q : Fin m) (hl : ¬(rowData F SA i (ω i)).D.IsLast q)
    (t : ℕ) (ht : t = (rowData F SA i (ω i)).u q - (k-1)) (w : Fin t → V)
    (hw : Function.Injective w) (hi : ∀ a, w a ∈ interior α i.1) :
    (1/2:ℝ)^(5*J) / (Fintype.card V : ℝ)^t ≤
      ∑ φ, fillP α F SA ω ε i φ *
        (if (fun a : Fin t => φ ((rowData F SA i (ω i)).letterV q a)) = w then 1 else 0) ∧
    ∑ φ, fillP α F SA ω ε i φ *
        (if (fun a : Fin t => φ ((rowData F SA i (ω i)).letterV q a)) = w then 1 else 0) ≤
      6^(5*J) / (Fintype.card V : ℝ)^t := by
  subst t
  have he := word_prob α h hε hε2 h1 hn i q.2 hl w hw hi
  simpa only [funext_iff] using he

theorem weight_bound (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    {ε : (Fin (2*k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (hε2 : ∀ T, |ε T| ≤ 1/2)
    (h1 : 2 * J * m ≤ Fintype.card V) (hn : 20 * J ≤ Fintype.card V)
    {c : ℝ} (hc : 0 < c) (hSA : simp = true → ∀ i, c * (Fintype.card V:ℝ) ≤ ((SA i).card:ℝ))
    (p : Pack α k hm C simp) (hp : Allowed F SA ω p) :
    min ((1/2:ℝ)^(5*J)) c * (Fintype.card V : ℝ)^((k:ℤ) - Fintype.card (Pos5 p.1)) ≤
      weight α h hs ε p ∧ weight α h hs ε p ≤
      max ((6:ℝ)^(5*J)) (4^(k+1)) * (Fintype.card V : ℝ)^((k:ℤ) - Fintype.card (Pos5 p.1)) := by
  have hr (d : ℕ) : (Fintype.card V : ℝ)^((k:ℤ) - ((k + d:ℕ) : ℤ)) =
      ((Fintype.card V : ℝ)^d)⁻¹ := by
    rw [show (k:ℤ) - ((k+d:ℕ):ℤ) = -(d:ℤ) by omega, zpow_neg,zpow_natCast]
  rcases allowed_cases α h p hp with ⟨i,q,hl,w,hw,hi,rfl⟩ | ⟨ok,i,w,hw,hi,rfl⟩
  · have ht : wlen k J (longWord ω i q) = (rowData F SA i (ω i)).u q - (k-1) := by
      have he := ulen_word hl
      rw [Distr.ulen_of_not_last hl] at he
      change (rowData F SA i (ω i)).u q = _ at he
      omega
    rw [size_word h.hk _ (longWord ω i q) rfl, hr, ← div_eq_mul_inv, ← div_eq_mul_inv,
      weight_word α h hs ε i q hl w hw hi]
    obtain ⟨hlo,hhi⟩ := probability_word α h hε hε2 h1 hn i q hl _ ht w hw hi
    exact ⟨(div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans hlo,
      hhi.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · obtain ⟨hd,hd'⟩ := size_interior h h1 hn
    rw [size_cycle h.hk _ rfl, hr, ← div_eq_mul_inv, ← div_eq_mul_inv,
      weight_cycle α h hs ε ok i w hw hi, sum_congr rfl (prob_cycle α h hε i hd w hw hi),
      sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    obtain ⟨hlo,hhi⟩ := ratio_bound Fintype.card_pos (Nat.sub_le _ _) hd hd' hc (hSA ok i)
      (size_SA (SA := SA) i)
    exact ⟨(div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans hlo,
      hhi.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end
end StageWeight

open Section6 UnitData

/-- Condition (iii) for the actual template system of Lemma 3.2. Only the
bias, the exceptional counts, and the selection probabilities are inputs. -/
theorem weightCondition_T5 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {k J hm C m : ℕ} [NeZero m] (α : Fin J × ZMod m ↪ V)
    {F : RRow k J hm C → TightCycleFactor k V}
    {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
    {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ} {simp : Bool}
    (h : RowsOK F SA ω ℓ) (hs : SimplexOK simp F SA)
    {ε : (Fin (2*k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) (hε2 : ∀ T, |ε T| ≤ 1/2)
    (h1 : 2 * J * m ≤ Fintype.card V) (hn : 20 * J ≤ Fintype.card V)
    {c : ℝ} (hc : 0 < c) (hSA : simp = true → ∀ i, c * (Fintype.card V:ℝ) ≤ ((SA i).card:ℝ))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hexc : ∀ i, ((rowData F SA i (ω i)).excVerts.card : ℝ) ≤
      δ * ((Fintype.card V - (k-1)*m : ℕ) : ℝ))
    (π : Edge5 V k J hm C m → ℝ)
    (hmain : ∀ f, Main5 α simp f → |π f - placementMass α h hs ε f| ≤ δ) :
    ∃ w, (T5 k J simp).WeightCondition (cl5 α) δ (min ((1/2:ℝ)^(5*J)) c)
      (max ((6:ℝ)^(5*J)) (4^(k+1))) (Fintype.card V) (haux5 α (markOf F SA) ω) π w := by
  refine ⟨fun τ φ => StageWeight.weight α h hs ε ⟨τ,φ⟩, ?_, ?_, ?_⟩
  · exact fun τ φ hp => StageWeight.weight_bound α h hs hε hε2 h1 hn hc hSA ⟨τ,φ⟩ hp
  · intro f hf
    rw [StageWeight.weight_sum]
    exact StageWeight.mass_aux α h hs hε
      (le_trans (Nat.succ_pos _) (StageWeight.size_interior h h1 hn).1) hδ hexc f hf
  · intro f hf ha
    rw [StageWeight.weight_sum,abs_sub_comm]
    exact hmain f ⟨hf,ha⟩

end TCF.Section5
