/- Stage 5. Apply the sequential experiment simultaneously to window
and vertex tests, including every physical codegree. -/
module

public import TightCycleFactors.StageExcMarks

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TCF.Section5.Exc.Plan
open Greedy Section6 Sparse

variable {k : ℕ} {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {P : Plan k I V} {H : Finset (Finset V)}

def placed (P : Plan k I V) (Φ : I → Equiv.Perm V) :=
  univ.biUnion fun i => (P.W i).image fun w => w.image (Φ i)

def star (k : ℕ) (S : Finset V) :=
  (completeKGraph k V).filter fun e : Finset V => S ⊆ e

lemma past_uniform {x : Fin (N I V) → V} {t : ℕ} (h : P.ok H t x) :
    IsKGraph k (P.past x t) := by
  intro e he
  obtain ⟨i,-,hi⟩ := mem_biUnion.mp he
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
  obtain ⟨hw,hs⟩ := mem_filter.mp hw
  rw [card_image_of_injOn ((h.1 i).mono hs),P.card i w hw]

lemma card_star {S : Finset V} (hk : 1 ≤ k) (hS : S.card = k-1) :
    (star k S).card ≤ Fintype.card V := by
  have hs : star k S ⊆ univ.image (fun v => insert v S) := by
    intro e he
    obtain ⟨he,hs⟩ := mem_filter.mp he
    have hc := mem_completeKGraph.mp he
    have h : ¬ e ⊆ S := fun hh => by have := card_le_card hh; omega
    obtain ⟨v,hv,hn⟩ := not_subset.mp h
    apply mem_image.mpr
    exact ⟨v,mem_univ _,eq_of_subset_of_card_le (insert_subset hv hs)
      (by rw [card_insert_of_notMem hn]; omega)⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_le_univ _))

lemma max_le_tests {B : Finset (Finset V)} (hB : IsKGraph k B)
    {R : ℝ} (hr : 0 ≤ R) (h : ∀ S : Finset V, S.card = k-1 →
      ((B.filter (· ∈ star k S)).card : ℝ) ≤ R) : (maxCodegree k B : ℝ) ≤ R := by
  apply le_trans _ (Nat.floor_le hr)
  apply Nat.cast_le.mpr
  apply maxCodegree_le
  intro S hS
  apply Nat.le_floor (a := R)
  apply le_trans _ (h S hS)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  obtain ⟨he,hs⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he, mem_filter.mpr ⟨mem_completeKGraph.mpr (hB e he),hs⟩⟩

def Success (P : Plan k I V) (H : Finset (Finset V)) (Φ : I → Equiv.Perm V) : Prop :=
  (∀ i, Φ i ∈ fills (P.A i) (P.f i)) ∧
  (∀ i w, w ∈ P.W i → ∀ j r, r ∈ P.W j → w.image (Φ i) = r.image (Φ j) → i = j) ∧
  P.placed Φ ⊆ H

lemma realize {x : Fin (N I V) → V} (h : P.ok H (N I V) x) :
    ∃ Φ : I → Equiv.Perm V, P.Success H Φ ∧ P.placed Φ = P.past x (N I V) ∧
      ∀ i u, u ∈ P.D i → Φ i u = x (idx i u) := by
  choose Φ hΦ hg using perm h
  have hD (i u) (hu : u ∈ P.D i) : u ∈ P.known (N I V) i :=
    mem_union_right _ (mem_filter.mpr ⟨hu,(idx i u).isLt⟩)
  have hs (i w) (hw : w ∈ P.W i) : w ⊆ P.known (N I V) i := by
    intro a ha
    exact (mem_union.mp (P.sub i w hw ha)).elim (mem_union_left _) (hD _ _)
  have hi (i w) (hw : w ∈ P.W i) : w.image (Φ i) = w.image (P.val x i) :=
    image_congr fun a ha => hg i a (hs i w hw ha)
  refine ⟨Φ,⟨hΦ,?_,?_⟩,?_,?_⟩
  · intro i w hw j r hr he
    rw [hi i w hw,hi j r hr] at he
    exact h.2.2 i w hw (hs _ _ hw) j r hr (hs _ _ hr) he
  · intro e he
    obtain ⟨i,-,he⟩ := mem_biUnion.mp he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    rw [hi _ _ hw]
    exact h.2.1 _ _ hw (hs _ _ hw)
  · apply biUnion_congr rfl
    intro i _
    rw [filter_true_of_mem (hs i)]
    exact image_congr (hi i)
  · intro i u hu
    rw [hg i u (hD i u hu),val,ite_eq_right (disjoint_left.mp (P.disj i) hu)]

/-- Use a common tolerance for the prefix obstruction and the final tests. -/
lemma room {β : ℝ} (hβ : β ≤ 1 / (12 * (k+1:ℝ))) (a b c d n : ℕ)
    (ha : 2*a ≤ n) (hb : (b:ℝ) ≤ β*n) (hc : (c:ℝ) ≤ β*n) (hd : (d:ℝ) ≤ β*n) :
    3*(a+b+k*(c+d)) ≤ 2*n := by
  have ha' : 2*(a:ℝ) ≤ n := by exact_mod_cast ha
  have h₁ := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hβ)
    (Nat.cast_nonneg (α := ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hc hd) (Nat.cast_nonneg (α := ℝ) k)
  have h₃ := (Nat.cast_nonneg (α := ℝ) b).trans hb
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith

def eventsOf {J K : Type} (A B : Type) (u : J ⊕ K) : Type :=
  Sum.elim (fun _ => A) (fun _ => B) u

instance eventsOf_fintype {J K : Type} (A B : Type) [Fintype A] [Fintype B] :
    (u : J ⊕ K) → Fintype (eventsOf A B u)
  | .inl _ => inferInstanceAs (Fintype A)
  | .inr _ => inferInstanceAs (Fintype B)

/-- Two simultaneous collections of tests on the same trajectory. -/
lemma run_two (hk : 1 ≤ k) (D B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ (I V : Type) [Fintype I] [DecidableEq I]
      [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
    ∀ (P : Plan k I V) (E : I → Finset V) (H : Finset (Finset V)),
    (∀ i, E i ⊆ P.D i) →
    (∀ i, 2*(P.A i).card ≤ Fintype.card V) →
    (∀ i, ((P.D i).card : ℝ) ≤ η * Fintype.card V) →
    (∀ e : Finset V, e.card = k → P.mass e ≤ η) →
    (maxCodegree k (kCompl k H) : ℝ) ≤ η * Fintype.card V →
    ∀ (J K : Type) [Fintype J] [Fintype K] (L : J → Finset (Finset V)) (M : K → Finset (I × V)),
    Fintype.card (J ⊕ K) ≤ Fintype.card V ^ D →
    (∀ j, (L j).card ≤ Fintype.card V) → (∀ j, IsKGraph k (L j)) →
    (∀ S : Finset V, S.card = k-1 → ∃ j, L j = star k S) →
    (∀ j, (M j).card ≤ B * Fintype.card V) →
    ∃ Φ : I → Equiv.Perm V, P.Success H Φ ∧
      (maxCodegree k (P.placed Φ) : ℝ) ≤ ε * Fintype.card V ∧
      (∀ j, (((P.placed Φ).filter (· ∈ L j)).card : ℝ) ≤ ε * Fintype.card V) ∧
      (∀ j, (((uses E Φ).filter (· ∈ M j)).card : ℝ) ≤ ε * Fintype.card V) := by
  let β := min ε (1 / (12 * (k+1:ℝ)))
  have hβ : 0 < β := by unfold β; positivity
  obtain ⟨δ,hδ,n₀,gr⟩ := greedy_many hk D hβ
  let η := min β (δ / (3^k + 3*B + 1:ℝ))
  have hη : 0 < η := by unfold η; positivity
  have hη' : η * (3^k + 3*B + 1:ℝ) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hwin : 3^k * η ≤ δ := by nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) B)]
  have hmark : 3*B * η ≤ δ := by nlinarith [mul_nonneg hη.le (show (0:ℝ) ≤ 3^k by positivity)]
  refine ⟨η,hη,max n₀ 1,?_⟩
  intro I V _ _ _ _ hn P E H he ha hd hm hH J K _ _ L M hi hl hu hstar hm'
  let n := Fintype.card V
  have hn' : 0 < n := le_of_max_le_right hn
  let A : J ⊕ K → Type := eventsOf P.Windows (Points E)
  let _ : ∀ j, Fintype (A j) := eventsOf_fintype P.Windows (Points E)
  let _ : ∀ j, DecidableEq (A j) := fun j => Classical.typeDecidableEq _
  let G : (j : J ⊕ K) → A j → GEvent (N I V) V :=
    fun j => match j with
    | .inl i => P.event (L i)
    | .inr i => mark E (M i)
  have hs (j) (a) : (G j a).vars.card ≤ k := by
    cases j with
    | inl i => exact P.event_size (L i) a
    | inr i => exact (card_singleton _).le.trans hk
  have hdeg (j) (v) : (univ.filter fun a => v ∈ (G j a).vars).card ≤ k := by
    cases j with
    | inl i => exact P.event_deg (L i) v
    | inr i => exact (mark_deg E (M i) v).trans hk
  have hw (j) :
      (∑ a, ((G j a).asg.card : ℝ) * (3 / (n : ℝ)) ^ (G j a).vars.card) ≤ δ * n := by
    cases j with
    | inl i =>
      apply (P.weight_sum hn' (L i)).trans
      calc
        _ ≤ (3:ℝ)^k * ∑ _e ∈ L i, η :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun e h => hm e (hu i e h)) (by positivity)
        _ ≤ (3:ℝ)^k * η * n := by
          rw [sum_const,nsmul_eq_mul,mul_comm _ η,mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (hl i)) hη.le) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hwin (by positivity)
    | inr i =>
      exact (mark_weight E (M i) hn' hη (fun j =>
        (Nat.cast_le.mpr (card_le_card (he j))).trans (hd j)) (hm' i)).trans
          (mul_le_mul_of_nonneg_right hmark (by positivity))
  obtain ⟨x,hx,hg⟩ := gr n (le_of_max_le_left hn) V _ (policy (P.ok H))
    (fun l _ => policy_size _ l) _ A G hi hs hdeg hw
  have hlines (t) (ht : P.ok H t x) (j) :
      (((P.past x t).filter (· ∈ L j)).card : ℝ) ≤ β*n :=
    (Nat.cast_le.mpr (P.bound_past ht (L j))).trans (hg (.inl j)).le
  have hΔ (t) (ht : P.ok H t x) : (maxCodegree k (P.past x t) : ℝ) ≤ β*n := by
    apply max_le_tests (past_uniform ht) (by positivity)
    intro S hS
    obtain ⟨j,hj⟩ := hstar S hS
    rw [← hj]
    exact hlines _ ht j
  have hsm : η*n ≤ β*n := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have hfin := no_fallback hx (fun i t ht => room (min_le_right _ _) _ _ _ _ _
    (ha i) ((hd i).trans hsm) (hH.trans hsm) (hΔ t ht))
  obtain ⟨Φ, hΦ, heq, hag⟩ := realize hfin
  have hbe : β*n ≤ ε*n := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  refine ⟨Φ,hΦ,by rw [heq]; exact (hΔ _ hfin).trans hbe,
    fun j => by rw [heq]; exact (hlines _ hfin j).trans hbe,?_⟩
  intro j
  exact (Nat.cast_le.mpr (bound_uses E (M j) x Φ (fun i u hu => hag i u (he i hu)))).trans
    ((hg (.inr j)).le.trans hbe)

end TCF.Section5.Exc.Plan
