/-
Formalization of L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

Section 5, Stage 6, (S1). A word of length 2k and the word obtained by
interchanging its middle letters have the same auxiliary and boundary
edges. The change in their internal edges is a swap of overlap zero.
-/
module

public import TightCycleFactors.Section5Design
public import TightCycleFactors.Section6Swaps
public import TightCycleFactors.Section4Span

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

open Section6 Exchange Design

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k J hm C m : ℕ} [NeZero m] {simp : Bool}

abbrev Edge5 (V : Type*) (k J hm C m : ℕ) :=
  Finset (U5 V k hm C m) × Col5 k J

/-- The coordinate vector of an internal encoding. -/
def χ5 (k J hm C m : ℕ) (e : Finset V) : Edge5 V k J hm C m → ℤ :=
  Pi.single (pE e) 1

/-- The internal window starting at position `a` of a word of length `2k`. -/
def shortWin (w : Fin (2 * k) → V) (a : ℕ) : Finset V :=
  (finL (2 * k) (Ico a (a + k))).image w

/-- The letters in a boundary window in a short word. -/
def shortLet (w : Fin (2 * k) → V) (τ : BType k) : Finset V :=
  (finL (2 * k) (letterIdx k (2 * k) τ)).image w

def shortAux (g : Pool k J) (x : CellC k hm C m) (w : Fin (2 * k) → V) :
    Finset (Edge5 V k J hm C m) :=
  insert (sE g false x) (univ.image fun j => xE g (w j) x)

lemma shortWin_inj (hk : 0 < k) {w : Fin (2 * k) → V} (hw : Function.Injective w) :
    Set.InjOn (fun a => pE (shortWin w a) : ℕ → Edge5 V k J hm C m)
      ((range (k + 1) : Finset ℕ) : Set ℕ) := by
  intro a ha b hb he
  rw [mem_coe, mem_range] at ha hb
  have he' : shortWin w a = shortWin w b := map_injective _ (Prod.mk.inj he).1
  have hs : finL (2 * k) (Ico a (a + k)) = finL (2 * k) (Ico b (b + k)) :=
    image_injective hw he'
  have ha' : (⟨a, by omega⟩ : Fin (2 * k)) ∈ finL (2 * k) (Ico b (b + k)) := by
    rw [← hs, mem_finL, mem_Ico]
    exact ⟨le_rfl, by dsimp; omega⟩
  have hb' : (⟨b, by omega⟩ : Fin (2 * k)) ∈ finL (2 * k) (Ico a (a + k)) := by
    rw [hs, mem_finL, mem_Ico]
    exact ⟨le_rfl, by dsimp; omega⟩
  exact Nat.le_antisymm (mem_Ico.mp (mem_finL.mp hb')).1 (mem_Ico.mp (mem_finL.mp ha')).1

set_option maxHeartbeats 350000 in
lemma shortWord_edges (α : Fin J × ZMod m ↪ V) (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J)
    (g : Pool k J) (x : CellC k hm C m) (w : Fin (2 * k) → V)
    (hw : Function.Injective w) (hint : ∀ j, w j ∈ interior α g) :
    shortAux g x w ∪ (univ.image fun τ => bE g τ x (shortLet w τ)) ∪
      ((range (k + 1)).image (fun a => (pE (shortWin w a) : Edge5 V k J hm C m))) =
      (T5 k J simp).pEdges (cl5 α) (plOf α g (.word false) nofun x w hw hint) := by
  ext f
  unfold plOf
  erw [mem_pEdges_mkPl hk hJ]
  simp only [shortAux, mem_union, mem_insert, mem_image, mem_univ, true_and, mem_range]
  constructor
  · rintro (((he | ⟨j, he⟩) | ⟨τ, he⟩) | ⟨a, ha, he⟩)
    · exact .inl ⟨false, rfl, he⟩
    · exact .inr (.inl ⟨j, he.symm⟩)
    · exact .inr (.inr (.inr ⟨τ, nofun, he.symm⟩))
    · exact .inr (.inr (.inl ⟨Ico a (a + k), ⟨a, by show a + k ≤ 2 * k; omega, rfl⟩, he.symm⟩))
  · rintro (⟨long, hl, he⟩ | ⟨j, he⟩ | ⟨L, hL, he⟩ | ⟨τ, -, he⟩)
    · have hh : false = long := TKind.word.inj hl
      subst long
      exact .inl (.inl (.inl he))
    · exact .inl (.inl (.inr ⟨j, he.symm⟩))
    · obtain ⟨a, ha, rfl⟩ := hL
      change a + k ≤ 2 * k at ha
      exact .inr ⟨a, by omega, he.symm⟩
    · exact .inl (.inr ⟨τ, he.symm⟩)

set_option maxHeartbeats 350000 in
/-- A short word contributes its auxiliary edges, one encoding for each
boundary type and the `k+1` internal windows. -/
lemma shortWord_mem_lattice (α : Fin J × ZMod m ↪ V) (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J)
    (g : Pool k J) (x : CellC k hm C m) (w : Fin (2 * k) → V)
    (hw : Function.Injective w) (hint : ∀ j, w j ∈ interior α g) :
    (T5 k J simp).edgeVec (shortAux g x w) +
      (∑ τ, Pi.single (bE g τ x (shortLet w τ)) (1 : ℤ)) +
      (∑ a ∈ range (k + 1), χ5 k J hm C m (shortWin w a)) ∈
        (T5 k J simp).placementLattice (cl5 α) := by
  let S := shortAux g x w
  let B := univ.image fun τ => bE g τ x (shortLet w τ)
  let P := (range (k + 1)).image (fun a => (pE (shortWin w a) : Edge5 V k J hm C m))
  have hdis : Disjoint S B := by
    rw [disjoint_left]
    intro f hf hf'
    obtain ⟨τ, -, rfl⟩ := mem_image.mp hf'
    rcases mem_insert.mp hf with hf | hf
    · exact absurd (congrArg Prod.snd hf) nofun
    · obtain ⟨j, -, he⟩ := mem_image.mp hf
      exact absurd (congrArg Prod.snd he) nofun
  have hdis' : Disjoint (S ∪ B) P := by
    rw [disjoint_left]
    intro f hf hf'
    obtain ⟨a, -, rfl⟩ := mem_image.mp hf'
    rcases mem_union.mp hf with hf | hf
    · rcases mem_insert.mp hf with hf | hf
      · exact absurd (congrArg Prod.snd hf) nofun
      · obtain ⟨j, -, he⟩ := mem_image.mp hf
        exact absurd (congrArg Prod.snd he) nofun
    · obtain ⟨τ, -, he⟩ := mem_image.mp hf
      exact absurd (congrArg Prod.snd he) nofun
  have hB : (T5 k J simp).edgeVec B =
      ∑ τ, Pi.single (bE g τ x (shortLet w τ)) (1 : ℤ) := by
    refine Section4.edgeVec_image (T5 k J simp) univ (fun τ => bE g τ x (shortLet w τ)) ?_
    intro τ _ τ' _ he
    exact (Col5.B.inj (Prod.mk.inj he).2).2
  have hP : (T5 k J simp).edgeVec P =
      ∑ a ∈ range (k + 1), χ5 k J hm C m (shortWin w a) :=
    Section4.edgeVec_image (T5 k J simp) _ _ (shortWin_inj (by omega) hw)
  rw [← hB, ← hP, ← Section4.edgeVec_union (T5 k J simp) S B hdis, ← Section4.edgeVec_union (T5 k J simp) (S ∪ B) P hdis']
  apply AddSubgroup.subset_closure
  refine ⟨_, plOf α g (.word false) nofun x w hw hint, ?_⟩
  exact congrArg ((T5 k J simp).edgeVec (U := U5 V k hm C m)) (shortWord_edges α hk hJ g x w hw hint)

lemma shortAux_permute (g : Pool k J) (x : CellC k hm C m) (w : Fin (2 * k) → V)
    (σ : Fin (2 * k) → Fin (2 * k)) (hσ : Function.Surjective σ) :
    shortAux g x (fun j => w (σ j)) = shortAux g x w := by
  unfold shortAux
  congr 1
  ext f
  rw [mem_image, mem_image]
  constructor
  · rintro ⟨j, -, rfl⟩
    exact ⟨σ j, mem_univ _, rfl⟩
  · rintro ⟨j, -, rfl⟩
    obtain ⟨i, rfl⟩ := hσ j
    exact ⟨i, mem_univ _, rfl⟩

lemma shortLet_tau (w : Fin (2 * k) → V) (τ : BType k) :
    shortLet (tau w) τ = shortLet w τ := by
  apply image_congr
  intro j hj
  rw [mem_coe, mem_finL] at hj
  have hj' := τ.one_le_j
  have hj'' := τ.j_le
  unfold letterIdx at hj
  unfold tau
  split_ifs at hj
  · rw [mem_Ico] at hj
    rw [tauIdx_of_ne (by omega) (by omega)]
  · rw [mem_range] at hj
    rw [tauIdx_of_ne (by omega) (by omega)]

lemma shortWin_tau (w : Fin (2 * k) → V) {a : ℕ} (ha : 0 < a) (ha' : a < k) :
    shortWin (tau w) a = shortWin w a := by
  have ht : ∀ j ∈ finL (2 * k) (Ico a (a + k)), tauIdx k j ∈ finL (2 * k) (Ico a (a + k)) := by
    intro j hj
    rw [mem_finL, mem_Ico] at hj ⊢
    rw [tauIdx_val]
    split_ifs <;> omega
  ext v
  rw [shortWin, shortWin, mem_image, mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ht j hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ht j hj, by rw [tau, tauIdx_tauIdx]⟩

lemma shortWin_zero (w : Fin (2 * k) → V) : shortWin w 0 = firstHalf w := by
  ext v
  simp [shortWin, mem_firstHalf, mem_finL]

lemma shortWin_end (w : Fin (2 * k) → V) : shortWin w k = lastHalf w := by
  ext v
  rw [shortWin, mem_image, mem_lastHalf]
  apply exists_congr
  intro j
  rw [mem_finL, mem_Ico, and_iff_left (by omega : j.val < k + k)]

lemma exists_pool_for_word (α : Fin J × ZMod m ↪ V) (hk : 3 ≤ k)
    (hJ : 2 * k * (k - 1) < J) (w : Fin (2 * k) → V) :
    ∃ g : Pool k J, ∀ j, w j ∈ interior α g := by
  by_contra h
  let A := univ.image w
  have hbad : (univ.filter (fun g : Pool k J => ¬ A ⊆ interior α g)) = univ := by
    apply filter_true_of_mem
    intro g _ hg
    exact h ⟨g, fun j => hg (mem_image_of_mem _ (mem_univ j))⟩
  have hb := card_pools_not_interior (k := k) α A
  rw [hbad, card_univ, card_pool] at hb
  have hl : A.card ≤ 2 * k := card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  have hj : k - 1 ≤ J := by
    have : k - 1 ≤ 2 * k * (k - 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have he : J * J.descFactorial (k - 1) ≤ 2 * k * (k - 1) * J.descFactorial (k - 1) := by
    rw [mul_assoc (2 * k)]
    exact hb.trans (Nat.mul_le_mul_right _ hl)
  exact (not_lt.mpr he) (Nat.mul_lt_mul_of_pos_right hJ (Nat.descFactorial_pos.mpr hj))

lemma shortWin_sum_tau {A : Type*} [AddCommGroup A] (χ : Finset V → A) (hk : 0 < k)
    (w : Fin (2 * k) → V) :
    (∑ a ∈ range (k + 1), χ (shortWin w a)) -
      (∑ a ∈ range (k + 1), χ (shortWin (tau w) a)) =
      (χ (firstHalf w) + χ (lastHalf w)) - (χ (firstHalf (tau w)) + χ (lastHalf (tau w))) := by
  have h0 : 0 ∈ range k := mem_range.mpr hk
  have he : ∑ a ∈ (range k).erase 0, χ (shortWin w a) =
      ∑ a ∈ (range k).erase 0, χ (shortWin (tau w) a) := by
    apply sum_congr rfl
    intro a ha
    obtain ⟨hne, hlt⟩ := mem_erase.mp ha
    rw [shortWin_tau w (Nat.pos_of_ne_zero hne) (mem_range.mp hlt)]
  rw [sum_range_succ, sum_range_succ, ← sum_erase_add _ _ h0, ← sum_erase_add _ _ h0,
    he, shortWin_zero, shortWin_zero, shortWin_end, shortWin_end]
  abel

/-- (S1) Every swap of overlap zero is in the placement lattice.
The cell can be arbitrary, and only short word templates are needed. -/
theorem swap_mem_lattice (α : Fin J × ZMod m ↪ V) (hk : 3 ≤ k)
    (hJ : 2 * k * (k - 1) < J) (x : CellC k hm C m)
    (q : Quad V) (hq : q.IsValid k 0) :
    q.swap (χ5 k J hm C m) ∈
      (T5 k J simp).placementLattice (cl5 α : U5 V k hm C m → Cls5 k J) := by
  have hJ' : 2 * k ≤ 5 * J := by
    have : 2 * k ≤ 2 * k * (k - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hk' : 0 < k := by omega
  let w := rep k (Fintype.equivFin V) q
  have hw : Function.Injective w := rep_injective hq hk'
  obtain ⟨g, hg⟩ := exists_pool_for_word α hk hJ w
  have ha : shortAux g x (tau w) = shortAux g x w :=
    shortAux_permute g x w (tauIdx k) (fun j => ⟨_, tauIdx_tauIdx j⟩)
  have h1 := shortWord_mem_lattice (simp := simp) α hk hJ' g x w hw hg
  have h2 := shortWord_mem_lattice (simp := simp) α hk hJ' g x (tau w)
    (tau_injective hw) (fun j => hg _)
  simp only [ha, shortLet_tau] at h2
  have h3 := ((T5 k J simp).placementLattice
    (cl5 α : U5 V k hm C m → Cls5 k J)).sub_mem h1 h2
  rw [add_sub_add_left_eq_sub, shortWin_sum_tau (χ5 k J hm C m) hk'] at h3
  unfold w at h3
  rw [firstHalf_rep hq hk', lastHalf_rep hq hk', firstHalf_tau_rep hq hk',
    lastHalf_tau_rep hq hk', exchange_identity (χ5 k J hm C m) q] at h3
  exact h3

end

end TCF.Section5
