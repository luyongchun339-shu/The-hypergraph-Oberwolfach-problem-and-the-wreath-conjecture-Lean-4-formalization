/-
Two-edge counting in the proof of Lemma 2.2 of Fan and Lu.
-/
module

public import TightCycleFactors.Design
public import TightCycleFactors.FinProb
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

set_option linter.unusedSectionVars false
open Finset
open scoped Classical

namespace TCF.Design.Completion
namespace Count
variable {k : ℕ} {T : TemplateSystem k} {U : Type} [Fintype U] [DecidableEq U]
    {cl : U → T.Cls} {τ : T.Tmpl}

abbrev Tag {k : ℕ} (T : TemplateSystem k) (τ : T.Tmpl) := Finset (T.Pos τ) × T.Col

def edge (p : Tag T τ) (φ : T.Placement cl τ) : T.CEdge U := (p.1.image φ.val, p.2)

lemma mem_edge {p : Tag T τ} (hp : T.col τ p.1 = some p.2) (φ : T.Placement cl τ) :
    edge p φ ∈ T.pEdges cl φ :=
  mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩

lemma erase_avoid (p : Tag T τ) (φ : T.Placement cl τ) (x : T.Pos τ) :
    φ.val x ∉ (p.1.erase x).image φ.val := by
  rw [image_erase φ.property.1]
  exact notMem_erase _ _

lemma erase_formula {p : Tag T τ} (φ : T.Placement cl τ) {x : T.Pos τ} (hx : x ∈ p.1) :
    (edge p φ).1 = insert (φ.val x) ((p.1.erase x).image φ.val) := by
  change p.1.image φ.val = _
  rw [← image_insert, insert_erase hx]

/-- In a family where all other positions are fixed the second edges are on a
single line. They distinguish the remaining choices for the varying position. -/
lemma fiber_bound {R : Finset (T.CEdge U)} {L : ℝ} (hL : 0 ≤ L)
    (hr : ∀ s κ c, ((R.filter fun g => g ∈ T.line cl s κ c).card : ℝ) ≤ L)
    {q : Tag T τ} (hq : T.col τ q.1 = some q.2) {x : T.Pos τ} (hx : x ∈ q.1)
    {D : Type} (S : Finset D) (ψ : D → T.Placement cl τ) (hi : Function.Injective ψ)
    (hs : ∀ z ∈ S, edge q (ψ z) ∈ R)
    (h : ∀ z ∈ S, ∀ w ∈ S, ∀ i, i ≠ x → (ψ z).val i = (ψ w).val i) :
    (S.card : ℝ) ≤ L := by
  by_cases hS : S.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hS
    let s := (q.1.erase x).image (ψ z₀).val
    have he (z) (hz : z ∈ S) : (edge q (ψ z)).1 = insert ((ψ z).val x) s := by
      rw [erase_formula _ hx]
      exact congrArg (insert _) (image_congr (fun i hi => h z hz z₀ hz₀ i (mem_erase.mp hi).1))
    have hn (z) (hz : z ∈ S) : (ψ z).val x ∉ s := by
      have heq : s = (q.1.erase x).image (ψ z).val :=
        image_congr (fun i hi => h z₀ hz₀ z hz i (mem_erase.mp hi).1)
      rw [heq]
      exact erase_avoid q _ x
    apply le_trans _ (hr s (T.cls τ x) q.2)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => edge q (ψ z))
    · intro z hz
      exact (FinProb.mem_filter' _).mpr ⟨hs z hz, ⟨τ, ψ z, mem_edge hq _⟩, rfl,
        (ψ z).val x, hn z hz, (ψ z).property.2 x, he z hz⟩
    · intro z hz w hw heq
      apply hi
      apply Subtype.ext
      funext i
      by_cases hix : i = x
      · subst i
        change edge q (ψ z) = edge q (ψ w) at heq
        have hm := mem_insert_self ((ψ z).val x) s
        rw [← he z hz, heq, he w hw] at hm
        exact (mem_insert.mp hm).resolve_right (hn z hz)
      · exact h z hz w hw i hix
  · simpa [not_nonempty_iff_eq_empty.mp hS] using hL

/-- For two fixed template edges, the positions on the first edge have at
most `k^k` assignments. Leave out one position of the second edge and record
arbitrary images of the remaining positions. -/
lemma two_tags {f : T.CEdge U} {R : Finset (T.CEdge U)} {L : ℝ} (hL : 0 ≤ L)
    (hr : ∀ s κ c, ((R.filter fun g => g ∈ T.line cl s κ c).card : ℝ) ≤ L)
    {p q : Tag T τ} (hp : T.col τ p.1 = some p.2) (hq : T.col τ q.1 = some q.2)
    {x : T.Pos τ} (hx : x ∈ q.1) (hxp : x ∉ p.1)
    (S : Finset (T.Placement cl τ)) (hs : ∀ φ ∈ S, edge p φ = f ∧ edge q φ ∈ R) :
    (S.card : ℝ) ≤ (k : ℝ)^k * (Fintype.card U : ℝ)^(Fintype.card (T.Pos τ) - (k+1)) * L := by
  by_cases hS : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hS, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨φ₀, h₀⟩ := hS
  have hpk := T.col_card _ _ _ hp
  have hf : f.1.card = k := by
    rw [← (hs φ₀ h₀).1]
    exact (card_image_of_injective _ φ₀.property.1).trans hpk
  let W := (insert x p.1)ᶜ
  let A := (↥p.1 → ↥f.1) × (↥W → U)
  let F : ↥S → A := fun φ =>
    (fun i => ⟨φ.val.val i, by
        rw [← (hs φ.val φ.property).1]
        exact mem_image_of_mem _ i.property⟩,
     fun i => φ.val.val i)
  have hA : Fintype.card A = k^k * Fintype.card U^(Fintype.card (T.Pos τ) - (k+1)) := by
    simp only [A, W, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, card_compl,
      card_insert_of_notMem hxp, hpk, hf]
  have hbound (a : A) :
      ((univ.filter fun z : ↥S => F z = a).card : ℝ) ≤ L := by
    apply fiber_bound hL hr hq hx _ Subtype.val Subtype.val_injective
      (fun z _ => (hs z.val z.property).2)
    intro z hz w hw i hix
    have heq := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
    by_cases hip : i ∈ p.1
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst heq) ⟨i, hip⟩)
    · have hi : i ∈ W := by simp [W, hix, hip]
      exact congrFun (congrArg Prod.snd heq) ⟨i, hi⟩
  have hc := card_eq_sum_card_fiberwise (f := F) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_coe] at hc
  rw [hc, Nat.cast_sum]
  apply le_trans (sum_le_sum (fun a _ => hbound a))
  rw [sum_const, card_univ, nsmul_eq_mul, hA, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]


lemma scalar_bound {n q : ℕ} (hn : 0 < n) (hk : k+1 ≤ q)
    {C A B L d : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (hL : 0 ≤ L)
    (hAB : A ≤ B * n) (hd : d ≤ (k : ℝ)^k * A^(q - (k+1)) * L) :
    d * (|C| * (n:ℝ)^((k:ℤ) - q)) ≤
      ((k : ℝ)^k * B^(q - (k+1)) * |C|) * L / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : (n:ℝ)^q = (n:ℝ)^(q - (k+1)) * ((n:ℝ)^k * n) := by
    rw [← pow_succ, ← pow_add, Nat.sub_add_cancel hk]
  have h' : d ≤ (k:ℝ)^k * (B * n)^(q - (k+1)) * L :=
    hd.trans (by gcongr)
  have hw : 0 ≤ |C| * (n:ℝ)^((k:ℤ) - q) := by
    rw [zpow_sub₀ hn'.ne', zpow_natCast, zpow_natCast]
    positivity
  apply le_trans (mul_le_mul_of_nonneg_right h' hw)
  rw [zpow_sub₀ hn'.ne', zpow_natCast, zpow_natCast, hp, mul_pow]
  field_simp
  exact le_rfl

def pairSet (cl : U → T.Cls) (R : Finset (T.CEdge U)) (f : T.CEdge U)
    (b : Tag T τ × Tag T τ) : Finset (T.Placement cl τ) :=
  univ.filter fun φ => T.col τ b.1.1 = some b.1.2 ∧ T.col τ b.2.1 = some b.2.2 ∧
    edge b.1 φ = f ∧ edge b.2 φ ≠ f ∧ edge b.2 φ ∈ R

lemma pair_bound {n : ℕ} (hn : 0 < n)
    {R : Finset (T.CEdge U)} {L : ℝ} (hL : 0 ≤ L)
    (hr : ∀ s κ c, ((R.filter fun g => g ∈ T.line cl s κ c).card : ℝ) ≤ L)
    {B : ℝ} (hB : 0 ≤ B) (hU : (Fintype.card U : ℝ) ≤ B * n)
    (f : T.CEdge U) (C : ℝ) (b : Tag T τ × Tag T τ) :
    ((pairSet cl R f b).card : ℝ) * (|C| * (n:ℝ)^((k:ℤ) - Fintype.card (T.Pos τ))) ≤
      ((k : ℝ)^k * B^(Fintype.card (T.Pos τ) - (k+1)) * |C|) * L / n := by
  by_cases h : (pairSet cl R f b).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨-, hp, hq, hpf, hqf, -⟩ := (FinProb.mem_filter' _).mp hφ
  have hns : ¬ b.2.1 ⊆ b.1.1 := by
    intro hh
    have he : b.2.1 = b.1.1 := eq_of_subset_of_card_le hh
      ((T.col_card _ _ _ hp).trans (T.col_card _ _ _ hq).symm).le
    have hc : b.2.2 = b.1.2 := Option.some.inj (hq.symm.trans (he ▸ hp))
    exact hqf ((congrArg (fun p => edge p φ) (Prod.ext he hc)).trans hpf)
  obtain ⟨x, hx, hxp⟩ := not_subset.mp hns
  have hk : k+1 ≤ Fintype.card (T.Pos τ) := by
    have hc := card_le_univ (insert x b.1.1)
    rwa [card_insert_of_notMem hxp, T.col_card _ _ _ hp] at hc
  apply scalar_bound hn hk (Nat.cast_nonneg _) hB hL hU
  apply two_tags hL hr hp hq hx hxp
  intro ψ hψ
  obtain ⟨-, -, -, h1, -, h2⟩ := (FinProb.mem_filter' _).mp hψ
  exact ⟨h1, h2⟩

noncomputable def constant (T : TemplateSystem k) (B C : ℝ) (τ : T.Tmpl) :=
  (Fintype.card (Tag T τ × Tag T τ) : ℝ) *
    ((k : ℝ)^k * B^(Fintype.card (T.Pos τ) - (k+1)) * |C|)

lemma template_bound {n : ℕ} (hn : 0 < n)
    {R : Finset (T.CEdge U)} {L : ℝ} (hL : 0 ≤ L)
    (hr : ∀ s κ c, ((R.filter fun g => g ∈ T.line cl s κ c).card : ℝ) ≤ L)
    {B C : ℝ} (hB : 0 ≤ B) (hU : (Fintype.card U : ℝ) ≤ B * n)
    {y : T.Placement cl τ → ℝ} (hy : ∀ φ, y φ ≤ C * (n:ℝ)^((k:ℤ) - Fintype.card (T.Pos τ)))
    (f : T.CEdge U) :
    (∑ φ : T.Placement cl τ, if f ∈ T.pEdges cl φ ∧
        ∃ g ∈ T.pEdges cl φ, g ≠ f ∧ g ∈ R then y φ else 0) ≤
      constant T B C τ * L / n := by
  let D := Tag T τ × Tag T τ
  let S := univ.filter fun φ : T.Placement cl τ => f ∈ T.pEdges cl φ ∧
    ∃ g ∈ T.pEdges cl φ, g ≠ f ∧ g ∈ R
  let W := |C| * (n:ℝ)^((k:ℤ) - Fintype.card (T.Pos τ))
  have hs : S ⊆ univ.biUnion (pairSet cl R f : D → _) := by
    intro φ hφ
    obtain ⟨-, hf, g, hg, hne, hgR⟩ := (FinProb.mem_filter' _).mp hφ
    obtain ⟨p, hp, hpf⟩ := mem_image.mp hf
    obtain ⟨q, hq, hqg⟩ := mem_image.mp hg
    change edge q φ = g at hqg
    subst g
    exact mem_biUnion.mpr ⟨(p,q), mem_univ _, (FinProb.mem_filter' _).mpr
      ⟨mem_univ _, (mem_filter.mp hp).2, (mem_filter.mp hq).2, hpf, hne, hgR⟩⟩
  have hcard : (S.card : ℝ) ≤ ∑ b : D, ((pairSet cl R f b).card : ℝ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  have hpow : 0 ≤ (n:ℝ)^((k:ℤ) - Fintype.card (T.Pos τ)) := by
    rw [zpow_sub₀ (by positivity), zpow_natCast, zpow_natCast]
    positivity
  rw [← sum_filter]
  calc
    _ ≤ ∑ _φ ∈ S, W := sum_le_sum fun φ _ =>
        (hy φ).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hpow)
    _ = (S.card : ℝ) * W := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (∑ b : D, ((pairSet cl R f b).card : ℝ)) * W :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg (abs_nonneg C) hpow)
    _ ≤ ∑ _b : D, ((k : ℝ)^k * B^(Fintype.card (T.Pos τ) - (k+1)) * |C|) * L / n := by
      rw [sum_mul]
      exact sum_le_sum fun b _ => pair_bound hn hL hr hB hU f C b
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; unfold constant D; ring

end Count


/-- The total weight of placements through a fixed edge and a *distinct* edge
from `R` is at most `K L / n` whenever every line contains at most `L` elements
of `R`. The constant is independent of the size of the host. -/
theorem two_edge_count {k : ℕ} (T : TemplateSystem k) (C₀ C₄ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 0 < n →
    ∀ (U : Type) [Fintype U] [DecidableEq U] (cl : U → T.Cls),
      (∀ κ, ((univ.filter fun u => cl u = κ).card : ℝ) ≤ C₀ * n) →
    ∀ (y : (τ : T.Tmpl) → T.Placement cl τ → ℝ),
      (∀ τ φ, y τ φ ≤ C₄ * (n : ℝ) ^ ((k : ℤ) - Fintype.card (T.Pos τ))) →
    ∀ (R : Finset (T.CEdge U)) (L : ℝ), 0 ≤ L →
      (∀ s₀ κ c, ((R.filter fun g => g ∈ T.line cl s₀ κ c).card : ℝ) ≤ L) →
    ∀ f : T.CEdge U, (∑ τ, ∑ φ : T.Placement cl τ, if f ∈ T.pEdges cl φ ∧
        ∃ g ∈ T.pEdges cl φ, g ≠ f ∧ g ∈ R then y τ φ else 0) ≤ K * L / n := by
  let B := (Fintype.card T.Cls : ℝ) * |C₀|
  let K := ∑ τ, Count.constant T B C₄ τ
  refine ⟨|K|+1, by positivity, ?_⟩
  intro n hn U _ _ cl hc y hy R L hL hr f
  have hU : (Fintype.card U : ℝ) ≤ B * n := by
    have h := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := cl)
      (fun _ _ => mem_univ _)
    rw [card_univ] at h
    rw [h, Nat.cast_sum]
    apply le_trans (sum_le_sum (fun κ _ => hc κ))
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
    unfold B
    gcongr
    exact le_abs_self _
  apply le_trans (sum_le_sum (fun τ _ =>
    Count.template_bound hn hL hr (by unfold B; positivity) hU (hy τ) f))
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← sum_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show K ≤ |K|+1 by linarith [le_abs_self K]) hL) (by positivity)

end TCF.Design.Completion
