/- Stage 5. Greedy placements of an arbitrary system of exceptional windows. -/
module

public import TightCycleFactors.StageLine
public import TightCycleFactors.Section6Exc

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TCF.Section5.Exc

open Greedy Section6

/-- A partial assignment may be extended in several ways. Try all values
which preserve the invariant at the next step. -/
def attempts {N : ℕ} {V : Type} [Fintype V]
    (ok : ℕ → (Fin N → V) → Prop) (l : List V) : Finset V :=
  univ.filter fun v => ∃ y, (List.ofFn y).take l.length = l ∧ ok (l.length+1) y ∧
    ∃ j : Fin N, j.val = l.length ∧ y j = v

def policy {N : ℕ} {V : Type} [Fintype V] (ok : ℕ → (Fin N → V) → Prop)
    (l : List V) : Finset V :=
  if Fintype.card V ≤ 3*(attempts ok l).card then attempts ok l else univ

lemma policy_size {N : ℕ} {V : Type} [Fintype V] (ok : ℕ → (Fin N → V) → Prop)
    (l : List V) : Fintype.card V ≤ 3*(policy ok l).card := by
  unfold policy
  split
  · assumption
  rw [card_univ]; omega

lemma policy_step {N : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {ok : ℕ → (Fin N → V) → Prop} {x : Fin N → V}
    (hx : 0 < seqProb (policy ok) x) (j : Fin N)
    (hs : Fintype.card V ≤ 3*(univ.filter fun v => ok (j.val+1) (Function.update x j v)).card)
    (he : ∀ y, ok (j.val+1) y → (∀ i : Fin N, i.val < j.val+1 → y i = x i) → ok (j.val+1) x) :
    ok (j.val+1) x := by
  let l := (List.ofFn x).take j.val
  have hl : l.length = j.val := by simp [l]
  have hsub : (univ.filter fun v => ok (j.val+1) (Function.update x j v)) ⊆ attempts ok l := by
    intro v hv
    refine (FinProb.mem_filter' _).mpr ⟨mem_univ _, Function.update x j v, ?_, ?_, j, hl.symm,
      Function.update_self _ _ _⟩
    · rw [hl]
      apply List.ext_getElem
      · simp [l]
      intro i hi hi'
      rw [List.length_take, List.length_ofFn] at hi
      have hij := (lt_min_iff.mp hi).1
      unfold l
      simp only [List.getElem_take,List.getElem_ofFn]
      exact Function.update_of_ne (fun h => (ne_of_lt hij) (congrArg Fin.val h)) _ _
    rw [hl]
    exact ((FinProb.mem_filter' _).mp hv).2
  have hp : policy ok l = attempts ok l :=
    ite_eq_left (hs.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))
  have hm : x j ∈ policy ok l := by
    by_contra h
    exact hx.ne' (prod_eq_zero (mem_univ j)
      (show stepProb (policy ok l) (x j) = 0 from ite_eq_right h))
  rw [hp] at hm
  obtain ⟨-,y,hp,hy,i,hi,hi'⟩ := (FinProb.mem_filter' _).mp hm
  rw [hl] at hp hy hi
  have hij : i = j := Fin.ext hi
  subst i
  refine he y hy ?_
  intro i hi
  by_cases hij : i = j
  · rwa [hij]
  have hlt : i.val < j.val := by omega
  have hi1 : i.val < ((List.ofFn y).take j.val).length := by simp [hlt]
  have h := List.getElem_of_eq hp hi1
  simpa [l] using h

/-- The anchors are prescribed, and only D needs to be assigned greedily.
W is the collection of windows which must be embedded. -/
structure Plan (k : ℕ) (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] where
  A : I → Finset V
  f : I → V → V
  W : I → Finset (Finset V)
  D : I → Finset V
  inj : ∀ i, Set.InjOn (f i) (A i : Set V)
  card : ∀ i, IsKGraph k (W i)
  deg : ∀ i v, ((W i).filter fun w => v ∈ w).card ≤ k
  sub : ∀ i w, w ∈ W i → w ⊆ A i ∪ D i
  miss : ∀ i w, w ∈ W i → ¬w ⊆ A i
  disj : ∀ i, Disjoint (D i) (A i)

namespace Plan

variable {k : ℕ} {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  (P : Plan k I V)

abbrev N (I V : Type) [Fintype I] [Fintype V] := Fintype.card (I × V)

def idx (i : I) (u : V) := Fintype.equivFin (I × V) (i,u)

omit [DecidableEq I] [DecidableEq V] in
lemma idx_inj (i : I) : Function.Injective (idx (V := V) i) :=
  fun _ _ he => (Prod.mk.inj ((Fintype.equivFin _).injective he)).2

def known (t : ℕ) (i : I) := P.A i ∪ (P.D i).filter fun u => (idx i u).val < t

def val (x : Fin (N I V) → V) (i : I) (u : V) :=
  if u ∈ P.A i then P.f i u else x (idx i u)

def past (x : Fin (N I V) → V) (t : ℕ) :=
  univ.biUnion fun i => ((P.W i).filter fun w => w ⊆ P.known t i).image
    (fun w => w.image (P.val x i))

def ok (H : Finset (Finset V)) (t : ℕ) (x : Fin (N I V) → V) : Prop :=
  (∀ i, Set.InjOn (P.val x i) (P.known t i : Set V)) ∧
  (∀ i w, w ∈ P.W i → w ⊆ P.known t i → w.image (P.val x i) ∈ H) ∧
  ∀ i w, w ∈ P.W i → w ⊆ P.known t i →
    ∀ j r, r ∈ P.W j → r ⊆ P.known t j →
      w.image (P.val x i) = r.image (P.val x j) → i = j

variable {P} {H : Finset (Finset V)} {x y : Fin (N I V) → V} {t : ℕ}

lemma init (P : Plan k I V) (H : Finset (Finset V)) (x : Fin (N I V) → V) : P.ok H 0 x := by
  have h (i : I) : P.known 0 i = P.A i := by simp [known]
  refine ⟨?_,fun i w hw hs => (P.miss i w hw (h i ▸ hs)).elim,
    fun i w hw hs => (P.miss i w hw (h i ▸ hs)).elim⟩
  intro i
  rw [h]
  exact (P.inj i).congr (fun u hu => (ite_eq_left (show u ∈ P.A i from hu)).symm)

lemma val_congr (P : Plan k I V) (he : ∀ j, j.val < t → y j = x j)
    (i) (u) (hu : u ∈ P.known t i) : P.val y i u = P.val x i u := by
  unfold val
  split
  · rfl
  next h => exact he _ (mem_filter.mp ((mem_union.mp hu).resolve_left h)).2

lemma ok_congr (hy : P.ok H t y) (he : ∀ j, j.val < t → y j = x j) : P.ok H t x := by
  have hw (i : I) (w : Finset V) (hs : w ⊆ P.known t i) :
      w.image (P.val y i) = w.image (P.val x i) :=
    image_congr (fun u hu => P.val_congr he i u (hs hu))
  refine ⟨fun i => (hy.1 i).congr (P.val_congr he i), ?_, ?_⟩
  · intro i w h hs
    rw [← hw i w hs]
    exact hy.2.1 i w h hs
  · intro i w h hs j r h' hs' hE
    exact hy.2.2 i w h hs j r h' hs' (by rwa [hw i w hs, hw j r hs'])

/-- A valid prefix can be completed to a permutation of each row. -/
lemma perm (h : P.ok H t x) (i : I) :
    ∃ φ ∈ fills (P.A i) (P.f i), ∀ u ∈ P.known t i, φ u = P.val x i u := by
  let Z := P.known t i
  obtain ⟨φ,hφ⟩ := Equiv.Perm.exists_extending_pair (fun u : Z => (u : V))
    (fun u : Z => P.val x i u) Subtype.val_injective
    (fun u v he => Subtype.ext (h.1 i u.2 v.2 he))
  have hg (u) (hu : u ∈ Z) : φ u = P.val x i u := hφ ⟨u,hu⟩
  exact ⟨φ,mem_fills.mpr fun u hu => (hg _ (mem_union_left _ hu)).trans (ite_eq_left hu), hg⟩

end Plan
end TCF.Section5.Exc
