/- Stage 5. The singleton tests control uses of physical vertices
in sets of rows, and therefore the deleted auxiliary edges. -/
module

public import TightCycleFactors.StageExcEvents

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TCF.Section5.Exc.Plan
open Greedy Section6

variable {k : ℕ} {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  (E : I → Finset V) (L : Finset (I × V))

abbrev Points := Σ i : I, ↥(E i)

def mark (a : Points E) : GEvent (N I V) V where
  vars := {idx a.1 a.2.val}
  asg := (L.filter fun p => p.1 = a.1).image fun p _ => p.2

omit [DecidableEq I] [DecidableEq V] in
lemma idx_points : Function.Injective (fun a : Points E => idx a.1 a.2.val) := by
  rintro ⟨i,v⟩ ⟨j,w⟩ he
  obtain ⟨rfl,he⟩ := Prod.mk.inj ((Fintype.equivFin _).injective he)
  exact congrArg (Sigma.mk _) (Subtype.ext he)

lemma mark_deg (j : Fin (N I V)) :
    (univ.filter fun a => j ∈ (mark E L a).vars).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have h (r) (hr : r ∈ univ.filter fun a => j ∈ (mark E L a).vars) :
      j = idx r.1 r.2.val := mem_singleton.mp (mem_filter.mp hr).2
  exact idx_points E ((h a ha).symm.trans (h b hb))

lemma mark_count {R : ℝ} (hR : ∀ i, ((E i).card : ℝ) ≤ R) :
    (∑ a : Points E, ((mark E L a).asg.card : ℝ)) ≤ R * L.card := by
  have he : (L.card : ℝ) = ∑ i, ((L.filter fun p => p.1 = i).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (s := L) (t := univ) (f := Prod.fst)
      (fun _ _ => mem_univ _)
  rw [he,mul_sum,Fintype.sum_sigma]
  apply sum_le_sum
  intro i _
  apply le_trans (sum_le_sum (fun v _ =>
    (show ((mark E L ⟨i,v⟩).asg.card : ℝ) ≤ ((L.filter fun p => p.1 = i).card : ℝ)
      from Nat.cast_le.mpr card_image_le)))
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hR i) (by positivity)

lemma mark_weight {n B : ℕ} {η : ℝ} (hn : 0 < n) (hη : 0 < η)
    (hE : ∀ i, ((E i).card : ℝ) ≤ η * n) (hL : L.card ≤ B*n) :
    (∑ a, ((mark E L a).asg.card : ℝ) * (3 / (n : ℝ)) ^ (mark E L a).vars.card) ≤
      (3*B*η) * n := by
  have h1 (a) : (mark E L a).vars.card = 1 := card_singleton _
  simp only [h1, pow_one, ← sum_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (mark_count E L hE) (by positivity))
  calc
    _ ≤ η*n * ((B:ℝ)*n) * (3/n) := 
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hL)
        (by positivity)) (by positivity)
    _ = _ := by field_simp

def uses (Φ : I → Equiv.Perm V) : Finset (I × V) :=
  univ.biUnion fun i => (E i).image fun u => (i,Φ i u)

lemma bound_uses (x : Fin (N I V) → V) (Φ : I → Equiv.Perm V)
    (hΦ : ∀ i u, u ∈ E i → Φ i u = x (idx i u)) :
    ((uses E Φ).filter (· ∈ L)).card ≤
      (univ.filter fun a => (mark E L a).Occurs x).card := by
  let d (a : Points E) := (a.1,Φ a.1 a.2.val)
  apply le_trans _ (card_image_le (f := d))
  apply card_le_card
  intro p hp
  obtain ⟨hu,hL⟩ := mem_filter.mp hp
  obtain ⟨i,-,hi⟩ := mem_biUnion.mp hu
  obtain ⟨u,he,rfl⟩ := mem_image.mp hi
  let a : Points E := ⟨i,⟨u,he⟩⟩
  refine mem_image.mpr ⟨a,(FinProb.mem_filter' _).mpr ⟨mem_univ _,?_⟩,rfl⟩
  apply mem_image.mpr
  refine ⟨(i,Φ i u),mem_filter.mpr ⟨hL,rfl⟩,?_⟩
  funext j
  have hj : j.val = idx i u := mem_singleton.mp j.property
  change Φ i u = x j.val
  rw [hj,hΦ i u he]

end TCF.Section5.Exc.Plan
