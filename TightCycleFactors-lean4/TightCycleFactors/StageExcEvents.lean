/- Exceptional windows as events of the sequential experiment.
Each assignment admitted by an event has the same number of extensions
to a full permutation of its row. -/
module

public import TightCycleFactors.StageExcStep

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TCF.Section5.Exc.Plan
open Greedy Section6

variable {k : ℕ} {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  (P : Plan k I V)

abbrev Windows := Σ i : I, ↥(P.W i)

def vars (i : I) (w : Finset V) := (w \ P.A i).image (idx i)

def src (j : Fin (N I V)) : I × V := (Fintype.equivFin (I × V)).symm j

omit [DecidableEq I] [DecidableEq V] in
lemma src_idx (i : I) (u : V) : src (idx i u) = (i,u) :=
  (Fintype.equivFin (I × V)).symm_apply_apply _

omit [DecidableEq I] [DecidableEq V] in
lemma idx_src (j : Fin (N I V)) : idx (src j).1 (src j).2 = j :=
  (Fintype.equivFin (I × V)).apply_symm_apply _

lemma src_mem {i : I} {w : Finset V} {j : Fin (N I V)} (hj : j ∈ P.vars i w) :
    (src j).1 = i ∧ (src j).2 ∈ w ∧ (src j).2 ∉ P.A i := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
  rw [src_idx]
  exact ⟨rfl,mem_sdiff.mp hu⟩

def track (i : I) (w : Finset V) (φ : Equiv.Perm V) (j : P.vars i w) : V :=
  φ (src j.val).2

def trials (L : Finset (Finset V)) (i : I) (w : Finset V) :=
  (fills (P.A i) (P.f i)).filter fun φ : Equiv.Perm V => w.image φ ∈ L

def event (L : Finset (Finset V)) (a : P.Windows) : GEvent (N I V) V where
  vars := P.vars a.1 a.2.val
  asg := (P.trials L a.1 a.2.val).image (P.track a.1 a.2.val)

lemma event_size (L : Finset (Finset V)) (a : P.Windows) : (P.event L a).vars.card ≤ k :=
  card_image_le.trans ((card_le_card sdiff_subset).trans (P.card _ _ a.2.property).le)

lemma event_deg (L : Finset (Finset V)) (j : Fin (N I V)) :
    (univ.filter fun a => j ∈ (P.event L a).vars).card ≤ k := by
  apply le_trans _ (P.deg (src j).1 (src j).2)
  apply card_le_card_of_injOn (fun a => a.2.val)
  · rintro ⟨i,w⟩ h
    obtain ⟨he,hw,-⟩ := P.src_mem ((FinProb.mem_filter' _).mp h).2
    change (src j).1 = i at he
    subst i
    exact mem_filter.mpr ⟨w.property,hw⟩
  · rintro ⟨i,w⟩ h ⟨i',w'⟩ h' he
    have h1 : (src j).1 = i := (P.src_mem ((FinProb.mem_filter' _).mp h).2).1
    have h2 : (src j).1 = i' := (P.src_mem ((FinProb.mem_filter' _).mp h').2).1
    subst i i'
    exact congrArg (Sigma.mk _) (Subtype.ext he)

lemma event_card (L : Finset (Finset V)) (i : I) (w : Finset V) :
    ((P.trials L i w).image (P.track i w)).card *
      (Fintype.card V - (P.A i).card - (P.vars i w).card).factorial ≤ (P.trials L i w).card := by
  let Y := P.vars i w
  let u (j : Y) := (src j.val).2
  have hu : Function.Injective u := by
    intro a b he
    have hs : src a.val = src b.val := Prod.ext
      ((P.src_mem a.property).1.trans (P.src_mem b.property).1.symm) he
    exact Subtype.ext ((Fintype.equivFin _).symm.injective hs)
  have ha : ∀ j, u j ∉ P.A i := fun j => (P.src_mem j.property).2.2
  let R := P.trials L i w
  let T := R.image (P.track i w)
  have hb (v) (hv : v ∈ T) :
      (Fintype.card V - (P.A i).card - Y.card).factorial ≤
        (R.filter fun φ => P.track i w φ = v).card := by
    obtain ⟨φ,hφ,rfl⟩ := mem_image.mp hv
    obtain ⟨hφ,hL⟩ := mem_filter.mp hφ
    have he := mem_fills.mp hφ
    have hv' (j : Y) (a) (ha' : a ∈ P.A i) : φ (u j) ≠ P.f i a :=
      fun h => ha j (φ.injective (h.trans (he a ha').symm) ▸ ha')
    have hc := PermCount.card_perm_tuple (P.A i) (P.f i) (P.inj i) u (fun j => φ (u j))
      hu (φ.injective.comp hu) ha hv'
    rw [Fintype.card_coe] at hc
    rw [← hc]
    apply card_le_card
    intro ψ hψ
    obtain ⟨-,hψ,hψ'⟩ := mem_filter.mp hψ
    have hw : w.image ψ = w.image φ := by
      apply image_congr
      intro a ha'
      by_cases ha : a ∈ P.A i
      · exact (hψ _ ha).trans (he _ ha).symm
      let j : Y := ⟨idx i a,mem_image_of_mem _ (mem_sdiff.mpr ⟨ha',ha⟩)⟩
      have hj : u j = a := congrArg Prod.snd (src_idx i a)
      simpa only [hj] using hψ' j
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_fills.mpr hψ, hw.symm ▸ hL⟩,funext hψ'⟩
  have hs := sum_le_sum hb
  rw [sum_const,smul_eq_mul] at hs
  exact hs.trans (card_eq_sum_card_fiberwise (f := P.track i w)
    (fun _ h => mem_image_of_mem _ h)).ge

lemma event_weight (hn : 0 < Fintype.card V) (L : Finset (Finset V)) (a : P.Windows) :
    ((P.event L a).asg.card : ℝ) * (3 / (Fintype.card V:ℝ)) ^ (P.event L a).vars.card ≤
      3^k * (((P.trials L a.1 a.2.val).card : ℝ) /
        (Fintype.card V - (P.A a.1).card).factorial) := by
  let n := Fintype.card V
  let d := (P.event L a).vars.card
  let s := n - (P.A a.1).card
  let t := (P.event L a).asg.card
  let b := (P.trials L a.1 a.2.val).card
  have hd : d ≤ s := by
    apply card_image_le.trans
    apply le_trans (card_le_card (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)))
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have h : t * s.factorial ≤ b * n^d := by
    rw [← Nat.factorial_mul_descFactorial hd,← mul_assoc]
    exact Nat.mul_le_mul (P.event_card L _ _) ((Nat.descFactorial_le_pow s d).trans
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  calc
    _ = (3:ℝ)^d * (t / (n:ℝ)^d) := by change (t:ℝ) * (3 / (n:ℝ))^d = _; rw [div_pow]; ring
    _ ≤ (3:ℝ)^k * ((b:ℝ) / s.factorial) := by
      apply mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (P.event_size L a))
        _ (by positivity) (by positivity)
      exact (div_le_div_iff₀ (by positivity) hs).mpr (by exact_mod_cast h)

/-- The expected multiplicity of e among all windows under independent
uniform fillings. -/
def mass (e : Finset V) : ℝ :=
  ∑ i, ∑ w ∈ P.W i, (((fills (P.A i) (P.f i)).filter fun φ : Equiv.Perm V => w.image φ = e).card : ℝ) /
    (Fintype.card V - (P.A i).card).factorial

lemma weight_sum (hn : 0 < Fintype.card V) (L : Finset (Finset V)) :
    (∑ a, ((P.event L a).asg.card : ℝ) * (3 / (Fintype.card V:ℝ)) ^ (P.event L a).vars.card) ≤
      3^k * ∑ e ∈ L, P.mass e := by
  apply (sum_le_sum (fun a _ => P.event_weight hn L a)).trans
  rw [← mul_sum]
  apply le_of_eq
  congr 1
  rw [Fintype.sum_sigma]
  unfold mass
  rw [sum_comm (s := L)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := L),← Finset.sum_attach (P.W i)]
  apply sum_congr rfl
  intro w _
  rw [← sum_div,← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  rfl

lemma bound_past {H : Finset (Finset V)} {x : Fin (N I V) → V} {t : ℕ} (h : P.ok H t x)
    (L : Finset (Finset V)) :
    ((P.past x t).filter (· ∈ L)).card ≤
      (univ.filter fun a => (P.event L a).Occurs x).card := by
  let d := fun a : P.Windows => a.2.val.image (P.val x a.1)
  apply le_trans _ (card_image_le (f := d))
  apply card_le_card
  intro e he
  obtain ⟨hp,hL⟩ := mem_filter.mp he
  obtain ⟨i,-,hi⟩ := mem_biUnion.mp hp
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
  obtain ⟨hw,hs⟩ := mem_filter.mp hw
  let a : P.Windows := ⟨i,⟨w,hw⟩⟩
  obtain ⟨φ,hφ,hg⟩ := perm h i
  have heq : w.image φ = w.image (P.val x i) := image_congr fun _ hu => hg _ (hs hu)
  refine mem_image.mpr ⟨a,(FinProb.mem_filter' _).mpr ⟨mem_univ _,?_⟩,rfl⟩
  apply mem_image.mpr
  refine ⟨φ,mem_filter.mpr ⟨hφ,heq.symm ▸ hL⟩,?_⟩
  funext j
  obtain ⟨u,hu,hj⟩ := mem_image.mp (show j.val ∈ P.vars i w from j.property)
  change φ (src j.val).2 = x j.val
  rw [← hj,src_idx]
  change φ u = x (idx i u)
  rw [hg _ (hs (mem_sdiff.mp hu).1),val,ite_eq_right (mem_sdiff.mp hu).2]

end TCF.Section5.Exc.Plan
