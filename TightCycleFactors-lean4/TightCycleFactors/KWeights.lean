/-
Fractional decompositions under the padding in Lemma 9.3.
-/
module

public import TightCycleFactors.KCount
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TCF.Design.TemplateSystem
namespace Padding

/-- Multiplicity of an original placement among the padded placements. -/
def mult {A B : Type} [Fintype A] [DecidableEq B] (r : A → B) (x : B) : ℝ :=
  ((univ.filter fun a => r a = x).card : ℝ)

lemma sum_div_mult {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (r : A → B) (hr : ∀ x, 0 < mult r x) (w : B → ℝ) :
    ∑ a, w (r a) / mult r (r a) = ∑ x, w x := by
  rw [← Finset.sum_fiberwise' univ r (fun x => w x / mult r x)]
  apply sum_congr rfl
  intro x _
  rw [sum_const, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (hr x).ne'

variable {k q : ℕ} (T : TemplateSystem k) (P : T.Pad q)
  {U : Type} [Fintype U] [DecidableEq U] (cl : U → T.Cls)

/-- Each original edge receives exactly its original total weight. Templates
without an edge can be discarded before applying the labelled theorem. -/
lemma sum_covered
    (hr : ∀ τ (φ : T.Placement cl τ), 0 < mult (T.cut P cl τ) φ)
    (w : ∀ τ, T.Placement cl τ → ℝ)
    (H : Finset (T.CEdge U)) (f : T.CEdge U) :
    (∑ p : T.Active × T.Top P cl,
      if T.Allowed cl H (T.cut P cl p.1.val p.2) ∧ f ∈ T.pEdges cl (T.cut P cl p.1.val p.2)
      then w p.1.val (T.cut P cl p.1.val p.2) /
        mult (T.cut P cl p.1.val) (T.cut P cl p.1.val p.2) else 0) =
    ∑ τ, ∑ φ : T.Placement cl τ,
      if T.Allowed cl H φ ∧ f ∈ T.pEdges cl φ then w τ φ else 0 := by
  let m (τ : T.Tmpl) (φ : T.Placement cl τ) :=
    if T.Allowed cl H φ ∧ f ∈ T.pEdges cl φ then w τ φ else 0
  let C (τ : T.Tmpl) := ∃ s c, T.col τ s = some c
  have hsplit : (∑ τ : T.Active, ∑ φ, m τ.val φ) = ∑ τ, ∑ φ, m τ φ := by
    have hzero : (∑ τ : {τ // ¬ C τ}, ∑ φ, m τ.val φ) = 0 := by
      apply sum_eq_zero
      intro τ _
      apply sum_eq_zero
      intro φ _
      refine ite_eq_right (fun h => τ.property ?_)
      obtain ⟨⟨s,c⟩, hp, -⟩ := mem_image.mp h.2
      exact ⟨s,c,(mem_filter.mp hp).2⟩
    have hh := Fintype.sum_subtype_add_sum_subtype C (fun τ => ∑ φ, m τ φ)
    rw [hzero, add_zero] at hh
    exact hh
  change _ = ∑ τ, ∑ φ, m τ φ
  rw [← hsplit, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro τ _
  rw [← sum_div_mult _ (hr τ.val) (m τ.val)]
  apply sum_congr rfl
  intro ψ _
  simp only [m, ite_div, zero_div]

/-- Uniform bounds for powers of comparable class sizes. The exponent can
vary between templates, but it is at most q. -/
lemma power_range {a B n X : ℝ} {d : ℕ} (ha : 0 < a) (ha' : a ≤ 1)
    (hB : 1 ≤ B) (hn : 0 < n) (hd : d ≤ q)
    (hX : (a * n)^d ≤ X) (hX' : X ≤ (B * n)^d) :
    a^q * n^d ≤ X ∧ X ≤ B^q * n^d := by
  rw [mul_pow] at hX hX'
  exact ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le ha' hd)
      (by positivity)).trans hX,
    hX'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hd) (by positivity))⟩

/-- Translate both the loss in multiplicity and the change of the host size
parameter from n to N. -/
lemma scale {p : ℕ} {n N D w L R c₄ C₄ ω : ℝ}
    (hk : k ≤ q) (hp : p ≤ q) (hn : 0 < n) (hN : 0 < N)
    (hL : 0 < L) (hω : 0 < ω) (hc : 0 < c₄)
    (hsm : ω * R ≤ c₄ * L) (hlg : C₄ * R ≤ ω⁻¹ * L)
    (hD : L * n^(q-p) ≤ D ∧ D ≤ R * n^(q-p))
    (he : L * n^(q-k) ≤ N^(q-k) ∧ N^(q-k) ≤ R * n^(q-k))
    (hw : c₄ * n^((k:ℤ)-p) ≤ w ∧ w ≤ C₄ * n^((k:ℤ)-p)) :
    ω * N^((k:ℤ)-q) ≤ w / D ∧ w / D ≤ ω⁻¹ * N^((k:ℤ)-q) := by
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD.1
  have hpn : n^((k:ℤ)-p) = n^(q-p) / n^(q-k) := by
    rw [show (k:ℤ)-p = ((q-p : ℕ) : ℤ) - ((q-k : ℕ) : ℤ) by omega,
      zpow_sub₀ hn.ne', zpow_natCast, zpow_natCast]
  rw [hpn] at hw
  have hw' : 0 < w := lt_of_lt_of_le (by positivity) hw.1
  have hpN : N^((k:ℤ)-q) = (N^(q-k))⁻¹ := by
    rw [show (k:ℤ)-q = -((q-k : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  rw [hpN, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) hd, div_le_div_iff₀ hd (by positivity)]
  constructor
  · calc
      ω * D ≤ ω * (R * n^(q-p)) := mul_le_mul_of_nonneg_left hD.2 hω.le
      _ ≤ c₄ * L * n^(q-p) := by rw [← mul_assoc]; gcongr
      _ = c₄ * (n^(q-p) / n^(q-k)) * (L * n^(q-k)) := by field_simp
      _ ≤ w * N^(q-k) := mul_le_mul hw.1 he.1 (by positivity) hw'.le
  · calc
      w * N^(q-k) ≤ w * (R * n^(q-k)) := mul_le_mul_of_nonneg_left he.2 hw'.le
      _ ≤ C₄ * (n^(q-p) / n^(q-k)) * (R * n^(q-k)) :=
        mul_le_mul_of_nonneg_right hw.2 (le_trans (by positivity) he.2)
      _ = C₄ * R * n^(q-p) := by field_simp
      _ ≤ ω⁻¹ * L * n^(q-p) := mul_le_mul_of_nonneg_right hlg (by positivity)
      _ ≤ ω⁻¹ * D := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD.1 (by positivity)

end Padding

open Padding

/-- Padding all templates to q positions preserves the weighted sums and
gives uniform multiplicative bounds at scale N^(k-q). -/
theorem padded_weights {k q : ℕ} (T : TemplateSystem k) (P : T.Pad q)
    (hk : k < q) (c₀ C₀ c₄ C₄ : ℝ) (hc₀ : 0 < c₀) (hc₄ : 0 < c₄) :
    ∃ (ω₁ : ℝ) (n₀ : ℕ), 0 < ω₁ ∧ ∀ (ω : ℝ), 0 < ω → ω ≤ ω₁ → ∀ (n : ℕ), n₀ ≤ n →
    ∀ (U : Type) [Fintype U] [DecidableEq U] (cl : U → T.Cls),
      (∀ κ, c₀ * n ≤ ((univ.filter fun u => cl u = κ).card : ℝ) ∧
        ((univ.filter fun u => cl u = κ).card : ℝ) ≤ C₀ * n) →
      ∀ (ε : ℝ) (H : Finset (T.CEdge U)), T.Weights cl ε c₄ C₄ n H →
      (∀ τ (φ : T.Placement cl τ), ∃ ψ : T.Top P cl, T.cut P cl τ ψ = φ) ∧
      ∃ y : T.Active × T.Top P cl → ℝ,
        (∀ p : T.Active × T.Top P cl, T.Allowed cl H (T.cut P cl p.1.val p.2) →
          ω * (Fintype.card U : ℝ) ^ ((k : ℤ) - q) ≤ y p ∧
          y p ≤ ω⁻¹ * (Fintype.card U : ℝ) ^ ((k : ℤ) - q)) ∧
        ∀ f ∈ H, |(∑ p : T.Active × T.Top P cl,
          if T.Allowed cl H (T.cut P cl p.1.val p.2) ∧ f ∈ T.pEdges cl (T.cut P cl p.1.val p.2)
          then y p else 0) - 1| ≤ ε := by
  let a := min (c₀/2) 1
  let B := (Fintype.card T.Cls : ℝ) * |C₀| + 1
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := min_le_right _ _
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hB' : 0 < B := zero_lt_one.trans_le hB
  let L := a ^ q
  let R := B ^ q
  have hL : 0 < L := by unfold L; positivity
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge ((q : ℝ) / a)
  refine ⟨min (c₄ * L / R) (L / ((|C₄|+1) * R)), max 1 n₀, by positivity, ?_⟩
  intro ω hω hω' n hn U _ _ cl hc ε H hw
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (le_of_max_le_left hn)
  have hsm := (le_div_iff₀ hR).mp (hω'.trans (min_le_left _ _))
  have hlg : C₄ * R ≤ ω⁻¹ * L := by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hω).mpr
    have h := (le_div_iff₀ (by positivity : 0 < (|C₄| + 1) * R)).mp
      (hω'.trans (min_le_right _ _))
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show C₄ ≤ |C₄| + 1 by linarith [le_abs_self C₄]) hR.le) hω.le) h
  have hlo (κ) : a * n + q ≤ ((univ.filter fun u => cl u = κ).card : ℝ) := by
    apply le_trans _ (hc κ).1
    have h := (div_le_iff₀ ha).mp (hn₀.trans (Nat.cast_le.mpr (le_of_max_le_right hn)))
    linarith only [h, mul_le_mul_of_nonneg_right (show a ≤ c₀/2 from min_le_left _ _) hn'.le]
  let N := (Fintype.card U : ℝ)
  have hN : a * n ≤ N := by
    let κ := P.cls ⟨k,hk⟩
    exact (le_add_of_nonneg_right (Nat.cast_nonneg q)).trans
      ((hlo κ).trans (Nat.cast_le.mpr (card_le_univ _)))
  have hN' : N ≤ B * n := by
    have h := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := cl)
      (fun _ _ => mem_univ _)
    rw [card_univ] at h
    unfold N
    rw [h, Nat.cast_sum]
    apply le_trans (sum_le_sum (fun κ _ => (hc κ).2))
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hn'.le
    exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self C₀) (Nat.cast_nonneg _))
      (le_add_of_nonneg_right zero_le_one)
  have hNpos : 0 < N := (mul_pos ha hn').trans_le hN
  have hu := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hNpos)
  have hf (τ) (φ : T.Placement cl τ) := fiber_size T P cl (mul_pos ha hn') hlo hu τ φ
  have hr (τ) (φ : T.Placement cl τ) : 0 < mult (T.cut P cl τ) φ :=
    lt_of_lt_of_le (by positivity) (hf τ φ).1
  obtain ⟨w, hbound, hsum⟩ := hw
  refine ⟨?_, fun p => w p.1.val (T.cut P cl p.1.val p.2) /
    mult (T.cut P cl p.1.val) (T.cut P cl p.1.val p.2), ?_, ?_⟩
  · intro τ φ
    obtain ⟨ψ,hψ⟩ := card_pos.mp (Nat.cast_pos.mp (hr τ φ))
    exact ⟨ψ, (mem_filter.mp hψ).2⟩
  · intro p hp
    let τ := p.1.val
    let φ := T.cut P cl τ p.2
    have hcard : Fintype.card (T.Pos τ) ≤ q := by
      simpa using Fintype.card_le_of_embedding (P.emb τ)
    apply scale hk.le hcard hn' hNpos hL hω hc₄ hsm hlg _ _ (hbound τ φ hp)
    · exact power_range ha ha' hB hn' (Nat.sub_le _ _) (hf τ φ).1
        ((hf τ φ).2.trans (pow_le_pow_left₀ hNpos.le hN' _))
    · exact power_range ha ha' hB hn' (Nat.sub_le _ _)
        (pow_le_pow_left₀ (by positivity) hN _) (pow_le_pow_left₀ hNpos.le hN' _)
  · intro f hfH
    rw [sum_covered T P cl hr w H f]
    exact hsum f hfH

end TCF.Design.TemplateSystem
