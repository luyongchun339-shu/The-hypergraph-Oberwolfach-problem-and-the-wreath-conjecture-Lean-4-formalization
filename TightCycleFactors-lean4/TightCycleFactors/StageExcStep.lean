/- Stage 5. Sparsity of the previously completed windows prevents
the fallback in the greedy algorithm. -/
module

public import TightCycleFactors.StageExcProcess

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TCF.Section5.Exc.Plan

open Greedy Section6

variable {k : ℕ} {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {P : Plan k I V} {H : Finset (Finset V)} {x : Fin (N I V) → V}
  {i : I} {u v : V} {t : ℕ}

def forbid (k : ℕ) (B : Finset (Finset V)) (S : Finset V) :=
  univ.filter fun v => S.card = k-1 ∧ v ∉ S ∧ insert v S ∈ B

lemma card_forbid (B : Finset (Finset V)) (S : Finset V) :
    (forbid k B S).card ≤ maxCodegree k B := by
  by_cases hs : S.card = k-1
  · apply le_trans _ (degree_le_maxCodegree B hs)
    apply card_le_card_of_injOn (fun v => insert v S)
    · intro v hv
      exact mem_filter.mpr ⟨(mem_filter.mp hv).2.2.2, subset_insert _ _⟩
    · intro v hv u _ h
      change insert v S = insert u S at h
      have he := mem_insert_self v S
      rw [h] at he
      exact (mem_insert.mp he).resolve_right (mem_filter.mp hv).2.2.1
  simp [forbid,hs]

lemma known_next (P : Plan k I V) (i : I) (u : V) (j : I) (a : V)
    (ha : a ∈ P.known ((idx i u).val+1) j) :
    a ∈ P.known (idx i u).val j ∨ (j = i ∧ a = u ∧ a ∈ P.D j) := by
  rcases mem_union.mp ha with h | h
  · exact .inl (mem_union_left _ h)
  obtain ⟨ha,hl⟩ := mem_filter.mp h
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | he
  · exact .inl (mem_union_right _ (mem_filter.mpr ⟨ha,hlt⟩))
  have h := Prod.mk.inj ((Fintype.equivFin _).injective (Fin.ext he : idx j a = idx i u))
  exact .inr ⟨h.1,h.2,ha⟩

def banned (P : Plan k I V) (H : Finset (Finset V)) (x : Fin (N I V) → V) (i : I) (u : V) :=
  let t := (idx i u).val
  (P.known t i).image (P.val x i) ∪
    ((P.W i).filter fun w => u ∈ w).biUnion fun w =>
      let S := (w.erase u).image (P.val x i)
      forbid k (kCompl k H) S ∪ forbid k (P.past x t) S

lemma card_banned (P : Plan k I V) (H : Finset (Finset V)) (x : Fin (N I V) → V)
    (i : I) (u : V) :
    (P.banned H x i u).card ≤ (P.A i).card + (P.D i).card +
      k*(maxCodegree k (kCompl k H) + maxCodegree k (P.past x (idx i u).val)) := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · exact card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_filter_le _ _) _))
  · apply card_biUnion_le.trans
    apply le_trans (sum_le_sum (fun _ _ => (card_union_le _ _).trans
      (Nat.add_le_add (card_forbid _ _) (card_forbid _ _))))
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (P.deg _ _)

set_option maxHeartbeats 600000 in
lemma update_ok (h : P.ok H (idx i u).val x) (hv : v ∉ P.banned H x i u) :
    P.ok H ((idx i u).val+1) (Function.update x (idx i u) v) := by
  let t := (idx i u).val
  let y := Function.update x (idx i u) v
  have hnew : v ∉ (P.known t i).image (P.val x i) := fun h => hv (mem_union_left _ h)
  have hag (j : I) (a) (ha : a ∈ P.known t j) : P.val y j a = P.val x j a :=
    P.val_congr (fun _ hlt => Function.update_of_ne (fun h => (ne_of_lt hlt) (congrArg Fin.val h)) _ _) j a ha
  have hval (hu : u ∈ P.D i) : P.val y i u = v := by
    have hn := disjoint_left.mp (P.disj _) hu
    simp [val,y,hn]
  have hi (j : I) : Set.InjOn (P.val y j) (P.known (t+1) j : Set V) := by
    intro a ha b hb he
    rcases P.known_next i u j a ha with ha | ⟨hj,ha',ha⟩ <;>
      rcases P.known_next i u j b hb with hb | ⟨hj',hb',hb⟩
    · exact h.1 _ ha hb (by rwa [← hag _ a ha, ← hag _ b hb])
    · subst j b
      exact (hnew (mem_image.mpr ⟨a,ha,(hag _ a ha).symm.trans (he.trans (hval hb))⟩)).elim
    · subst j a
      exact (hnew (mem_image.mpr ⟨b,hb,(hag _ b hb).symm.trans (he.symm.trans (hval ha))⟩)).elim
    · exact ha'.trans hb'.symm
  have classify (j : I) (w : Finset V) (hw : w ∈ P.W j) (hs : w ⊆ P.known (t+1) j) :
      w.image (P.val y j) ∈ H ∧
      ((w ⊆ P.known t j ∧ w.image (P.val y j) ∈ P.past x t) ∨
        (j = i ∧ w.image (P.val y j) ∉ P.past x t)) := by
    by_cases hold : w ⊆ P.known t j
    · have he : w.image (P.val y j) = w.image (P.val x j) :=
        image_congr fun a ha => hag j a (hold ha)
      rw [he]
      exact ⟨h.2.1 _ _ hw hold,.inl ⟨hold,mem_biUnion.mpr ⟨j,mem_univ _,
        mem_image_of_mem _ (mem_filter.mpr ⟨hw,hold⟩)⟩⟩⟩
    obtain ⟨a,ha,hn⟩ := not_subset.mp hold
    obtain ⟨hj,ha',hu⟩ := (P.known_next i u j a (hs ha)).resolve_left hn
    subst j a
    let S := (w.erase u).image (P.val x i)
    have hsub : w.erase u ⊆ P.known t i := by
      intro b hb
      obtain ⟨hne,hm⟩ := mem_erase.mp hb
      exact (P.known_next i u _ b (hs hm)).resolve_right (fun he => hne he.2.1)
    have hS : S.card = k-1 := by
      unfold S
      rw [card_image_of_injOn ((h.1 i).mono hsub),
        card_erase_of_mem ha, P.card i w hw]
    have hnS : v ∉ S := fun h => hnew (image_mono _ hsub h)
    have he : w.image (P.val y i) = insert v S := by
      have h' : (w.erase u).image (P.val y i) = S := image_congr fun b hb => hag i b (hsub hb)
      rw [← h',← hval hu, ← image_insert,insert_erase ha]
    have hfree : v ∉ forbid k (kCompl k H) S ∪ forbid k (P.past x t) S := fun h =>
      hv (mem_union_right _ (mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨hw,ha⟩,h⟩))
    have hcard : (w.image (P.val y i)).card = k := by
      rw [card_image_of_injOn ((hi i).mono hs), P.card i w hw]
    rw [he] at hcard ⊢
    refine ⟨?_,.inr ⟨rfl,?_⟩⟩
    · by_contra hno
      exact hfree (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hS,hnS,
        mem_sdiff.mpr ⟨mem_completeKGraph.mpr hcard,hno⟩⟩))
    intro hpast
    exact hfree (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hS,hnS,hpast⟩))
  refine ⟨hi,fun j w hw hs => (classify j w hw hs).1, ?_⟩
  intro j w hw hs j' r hr hs' he
  change w.image (P.val y j) = r.image (P.val y j') at he
  rcases (classify j w hw hs).2 with ⟨ho,hp⟩ | ⟨hj,hn⟩ <;>
    rcases (classify j' r hr hs').2 with ⟨ho',hp'⟩ | ⟨hj',hn'⟩
  · have h1 : w.image (P.val y j) = w.image (P.val x j) := image_congr fun a ha => hag j a (ho ha)
    have h2 : r.image (P.val y j') = r.image (P.val x j') := image_congr fun a ha => hag j' a (ho' ha)
    exact h.2.2 j w hw ho j' r hr ho' (h1.symm.trans (he.trans h2))
  · exact (hn' (he ▸ hp)).elim
  · exact (hn (he.symm ▸ hp')).elim
  exact hj.trans hj'.symm

/-- The bound for the actual outcome suffices to certify every prefix. -/
lemma no_fallback (hx : 0 < seqProb (policy (P.ok H)) x)
    (hsize : ∀ i t, P.ok H t x →
      3*((P.A i).card + (P.D i).card +
        k*(maxCodegree k (kCompl k H) + maxCodegree k (P.past x t))) ≤ 2*Fintype.card V) :
    P.ok H (N I V) x := by
  suffices ∀ t, t ≤ N I V → P.ok H t x from this _ le_rfl
  intro t ht
  induction t with
  | zero => exact P.init H x
  | succ t ih =>
    have hp := ih (Nat.le_of_succ_le ht)
    let j : Fin (N I V) := ⟨t,ht⟩
    obtain ⟨⟨i,u⟩,he⟩ := (Fintype.equivFin (I × V)).surjective j
    change idx i u = j at he
    apply policy_step hx j _ (fun _ => ok_congr)
    have h : P.ok H (idx i u).val x := by rwa [he]
    let B := P.banned H x i u
    have hb : 3*B.card ≤ 2*Fintype.card V :=
      (Nat.mul_le_mul_left 3 (P.card_banned H x i u)).trans (hsize i _ h)
    apply le_trans _ (Nat.mul_le_mul_left 3 (card_le_card (s := univ \ B) ?_))
    · rw [card_sdiff_of_subset (subset_univ _),card_univ]
      omega
    intro v hv
    apply (FinProb.mem_filter' _).mpr
    rw [← he]
    exact ⟨mem_univ _, update_ok h (mem_sdiff.mp hv).2⟩

end TCF.Section5.Exc.Plan
