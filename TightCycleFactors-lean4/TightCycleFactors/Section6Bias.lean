/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section6Bias.lean`: the biased filling of one row (Stage 4 of Section 5 and Section 6),
in an abstract form.

The setting.  A row is a factor on the vertex set `V`, whose vertices are mapped to `V` by a
permutation `φ` (the *filling*); the vertices in `Anc` (the anchors) have prescribed images `f`.
The fillings are the elements of `fills Anc f`, and "the uniform filling" is the uniform
distribution on this set.

"we divide the first `2k⌊t/(2k)⌋` letters of every word of length `t` in an unmarked gap into
*segments* of `2k` consecutive letters.  The *middle letters* of a segment are its `k`th letter
and its `(k+1)`st letter.  To obtain a *biased filling*, we first choose a uniform filling.
Given this filling, we resample the order of the two middle letters independently in each
segment, with probabilities depending only on the two possible sequences of letters in that
segment."

The segments are the elements of a finite set `Seg`, and `sg σ j` (`j < 2k`) is the `j`-th
letter of the segment `σ` (`SegSys`).  If the segment whose letters can form the sequences `T`
and `τT` receives the sequence `T` with probability `(1 + ε_T)/2`, where `ε_{τT} = -ε_T`
(equation (6.7)), then the biased filling gives the filling `φ` the probability
`biasW φ / s!`, where `biasW φ = ∏_σ (1 + ε(φ ∘ σ))` and `s!` is the number of fillings.

Main results:

* `sum_bias_sdiff` ("All positions outside the middle pairs retain their joint distribution"):
  a function of the filling which does not depend on the order of the middle letters of some
  segments has the same expectation if the bias of these segments is removed.
* `sum_fills_biasW`: the probabilities of the biased filling add up to `1`.
* `sum_bias_inv`, `sum_bias_window_inv`: "Every other window contains both middle letters or
  none of them, for every segment, and so its distribution is the same as in the uniform
  filling."
* `sum_bias_windows`: "the bias adds to the expected number of windows equal to `e` the
  coefficient of `χ(e)` in `∑_T N(T) ε_T/(s)_{2k} C(T)`" (for one row).
* `sum_bias_word`: "In the biased filling, the letters of the segment thus form the sequence
  `T` with probability `(1 + ε_T)/(s)_{2k}`", and the corresponding statement for words: "The
  bias multiplies this probability by a factor … for each of the … segments of the word".
* `card_window_le`, `card_window_eq`, `card_free_window`: the distribution of a window in the
  uniform filling ("each of its other … windows is a uniformly random `k`-subset of `I_g`";
  "the `k-j` letters of the window form a uniformly random subset of `I_g`").
-/
module

public import TightCycleFactors.PermCount
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section6

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-! ## Sequences of `2k` vertices -/

/-- The exchange of the positions `k` and `k+1` of a sequence of length `2k` (the positions are
counted from `0` here, so these are the positions `k-1` and `k`). -/
def tauIdx (k : ℕ) (j : Fin (2 * k)) : Fin (2 * k) :=
  if (j : ℕ) = k - 1 then ⟨k, by have := j.2; omega⟩
  else if (j : ℕ) = k then ⟨k - 1, by have := j.2; omega⟩ else j

lemma tauIdx_val (j : Fin (2 * k)) :
    ((tauIdx k j : Fin (2 * k)) : ℕ) =
      if (j : ℕ) = k - 1 then k else if (j : ℕ) = k then k - 1 else (j : ℕ) := by
  unfold tauIdx
  split_ifs <;> rfl

lemma tauIdx_tauIdx (j : Fin (2 * k)) : tauIdx k (tauIdx k j) = j := by
  apply Fin.ext
  have hj := j.2
  rw [tauIdx_val, tauIdx_val]
  split_ifs <;> omega

lemma tauIdx_injective : Function.Injective (tauIdx k) :=
  Function.LeftInverse.injective tauIdx_tauIdx

/-- "let `τT` be the sequence which is obtained from `T` by exchanging `x_k` and `x_{k+1}`." -/
def tau (T : Fin (2 * k) → V) : Fin (2 * k) → V := fun j => T (tauIdx k j)

lemma tau_tau (T : Fin (2 * k) → V) : tau (tau T) = T := by
  funext j
  show T (tauIdx k (tauIdx k j)) = T j
  rw [tauIdx_tauIdx]

lemma tau_injective {T : Fin (2 * k) → V} (hT : Function.Injective T) :
    Function.Injective (tau T) :=
  hT.comp tauIdx_injective

lemma tau_injective_iff {T : Fin (2 * k) → V} :
    Function.Injective (tau T) ↔ Function.Injective T :=
  ⟨fun h => by rw [← tau_tau T]; exact tau_injective h, tau_injective⟩

lemma tau_eq_iff {T T' : Fin (2 * k) → V} : tau T = T' ↔ T = tau T' :=
  ⟨fun h => by rw [← h, tau_tau], fun h => by rw [h, tau_tau]⟩

/-- The set `{x_1, …, x_k}` of the first `k` elements of the sequence `T = (x_1, …, x_{2k})`. -/
def firstHalf (T : Fin (2 * k) → V) : Finset V :=
  (univ.filter fun j : Fin (2 * k) => (j : ℕ) < k).image T

/-- The set `{x_{k+1}, …, x_{2k}}` of the last `k` elements of the sequence `T`. -/
def lastHalf (T : Fin (2 * k) → V) : Finset V :=
  (univ.filter fun j : Fin (2 * k) => k ≤ (j : ℕ)).image T

/-- The coefficient of `χ(e)` in `C(T) = χ({x_1, …, x_k}) + χ({x_{k+1}, …, x_{2k}})`. -/
def halfInd (T : Fin (2 * k) → V) (e : Finset V) : ℝ :=
  (if firstHalf T = e then 1 else 0) + (if lastHalf T = e then 1 else 0)

/-- The sequences of `2k` distinct vertices outside the set `X`. -/
def injSeqs (k : ℕ) (X : Finset V) : Finset (Fin (2 * k) → V) :=
  univ.filter fun T => Function.Injective T ∧ ∀ j, T j ∉ X

lemma mem_injSeqs {X : Finset V} {T : Fin (2 * k) → V} :
    T ∈ injSeqs k X ↔ Function.Injective T ∧ ∀ j, T j ∉ X := by
  unfold injSeqs
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma tau_mem_injSeqs {X : Finset V} {T : Fin (2 * k) → V} :
    tau T ∈ injSeqs k X ↔ T ∈ injSeqs k X := by
  rw [mem_injSeqs, mem_injSeqs, tau_injective_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    have h3 := h2 (tauIdx k j)
    unfold tau at h3
    rwa [tauIdx_tauIdx] at h3
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j => h2 _⟩

/-! ## The fillings of a row -/

/-- The fillings of a row whose anchors `Anc` have the prescribed images `f`. -/
def fills (Anc : Finset V) (f : V → V) : Finset (Equiv.Perm V) :=
  univ.filter fun φ : Equiv.Perm V => ∀ a ∈ Anc, φ a = f a

lemma mem_fills {Anc : Finset V} {f : V → V} {φ : Equiv.Perm V} :
    φ ∈ fills Anc f ↔ ∀ a ∈ Anc, φ a = f a := by
  unfold fills
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- The number of fillings is `s!`, where `s` is the number of the vertices which are not
anchors. -/
lemma card_fills {Anc : Finset V} {f : V → V} (hf : Set.InjOn f (Anc : Set V)) :
    (fills Anc f).card = (Fintype.card V - Anc.card).factorial :=
  PermCount.card_perm_extending Anc f hf

lemma fills_nonempty {Anc : Finset V} {f : V → V} (hf : Set.InjOn f (Anc : Set V)) :
    (fills Anc f).Nonempty := by
  rw [← card_pos, card_fills hf]
  exact Nat.factorial_pos _

/-- A filling maps the vertices which are not anchors to vertices which are not images of
anchors. -/
lemma fill_notMem {Anc : Finset V} {f : V → V} {φ : Equiv.Perm V} (hφ : φ ∈ fills Anc f)
    {v : V} (hv : v ∉ Anc) : φ v ∉ Anc.image f := by
  intro h
  obtain ⟨a, ha, hfa⟩ := mem_image.1 h
  rw [← mem_fills.1 hφ a ha] at hfa
  exact hv (φ.injective hfa ▸ ha)

/-! ## The distribution of a window in the uniform filling -/

section Uniform

variable {Anc : Finset V} {f : V → V}

/-- The image of a set of vertices which are not anchors is every set of the same size equally
often, and never another set. -/
theorem card_fill_image_le (hf : Set.InjOn f (Anc : Set V)) (E' E : Finset V)
    (hE' : Disjoint E' Anc) :
    ((fills Anc f).filter fun φ : Equiv.Perm V => E'.image φ = E).card *
        (Fintype.card V - Anc.card).choose E'.card ≤
      (Fintype.card V - Anc.card).factorial := by
  by_cases h : Disjoint E (Anc.image f) ∧ E.card = E'.card
  · have h1 := PermCount.card_fill_image Anc f hf E' E hE' h.1 h.2
    have h2 : ((fills Anc f).filter fun φ : Equiv.Perm V => E'.image φ = E) =
        univ.filter fun φ : Equiv.Perm V => (∀ a ∈ Anc, φ a = f a) ∧ E'.image φ = E := by
      unfold fills
      rw [filter_filter]
    rw [h2, h1]
  · have h1 : ((fills Anc f).filter fun φ : Equiv.Perm V => E'.image φ = E) = ∅ := by
      rw [filter_eq_empty_iff]
      intro φ hφ hE
      apply h
      refine ⟨?_, ?_⟩
      · rw [← hE, disjoint_left]
        intro x hx
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
        exact fill_notMem hφ (fun hu' => disjoint_left.1 hE' hu hu')
      · rw [← hE, card_image_of_injective _ φ.injective]
    rw [h1, card_empty, zero_mul]
    exact Nat.zero_le _

theorem card_fill_image_eq (hf : Set.InjOn f (Anc : Set V)) (E' E : Finset V)
    (hE' : Disjoint E' Anc) (hE : Disjoint E (Anc.image f)) (hcard : E.card = E'.card) :
    ((fills Anc f).filter fun φ : Equiv.Perm V => E'.image φ = E).card *
        (Fintype.card V - Anc.card).choose E'.card =
      (Fintype.card V - Anc.card).factorial := by
  have h1 := PermCount.card_fill_image Anc f hf E' E hE' hE hcard
  have h2 : ((fills Anc f).filter fun φ : Equiv.Perm V => E'.image φ = E) =
      univ.filter fun φ : Equiv.Perm V => (∀ a ∈ Anc, φ a = f a) ∧ E'.image φ = E := by
    unfold fills
    rw [filter_filter]
  rw [h2, h1]

/-- A window which consists of the anchors `Aw` and of the vertices `Lw` which are not anchors
can only be equal to `e` if the images of its anchors lie in `e` and the images of its other
vertices are the other vertices of `e`. -/
lemma filter_window_subset (Aw Lw : Finset V) (hAw : Aw ⊆ Anc) (hLw : Disjoint Lw Anc)
    (e : Finset V) :
    ((fills Anc f).filter fun φ : Equiv.Perm V => (Aw ∪ Lw).image φ = e) ⊆
      (fills Anc f).filter fun φ : Equiv.Perm V => Aw.image f ⊆ e ∧ Lw.image φ = e \ Aw.image f := by
  intro φ hφ
  rw [mem_filter] at hφ ⊢
  obtain ⟨hφ1, hφ2⟩ := hφ
  have h1 : Aw.image φ = Aw.image f := by
    apply image_congr
    intro a ha
    exact mem_fills.1 hφ1 a (hAw ha)
  rw [image_union, h1] at hφ2
  refine ⟨hφ1, ?_, ?_⟩
  · rw [← hφ2]
    exact subset_union_left
  · rw [← hφ2, union_sdiff_left]
    symm
    rw [Finset.sdiff_eq_self_iff_disjoint, disjoint_left]
    intro x hx hx'
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    exact fill_notMem hφ1 (fun hu' => disjoint_left.1 hLw hu hu')
      (image_subset_image hAw hx')

/-- "the `k-j` letters of the window form a uniformly random subset of `I_g`, so they are the
other vertices of `e` with probability at most `\binom s{k-j}^{-1}`." -/
theorem card_window_le (hf : Set.InjOn f (Anc : Set V)) (Aw Lw : Finset V) (hAw : Aw ⊆ Anc)
    (hLw : Disjoint Lw Anc) (e : Finset V) :
    ((fills Anc f).filter fun φ : Equiv.Perm V => (Aw ∪ Lw).image φ = e).card *
        (Fintype.card V - Anc.card).choose Lw.card ≤
      if Aw.image f ⊆ e then (Fintype.card V - Anc.card).factorial else 0 := by
  have h1 := card_le_card (filter_window_subset (f := f) Aw Lw hAw hLw e)
  split_ifs with h
  · have h2 : ((fills Anc f).filter fun φ : Equiv.Perm V => Aw.image f ⊆ e ∧ Lw.image φ = e \ Aw.image f) =
        (fills Anc f).filter fun φ : Equiv.Perm V => Lw.image φ = e \ Aw.image f := by
      apply filter_congr
      intro φ _
      exact ⟨fun h3 => h3.2, fun h3 => ⟨h, h3⟩⟩
    rw [h2] at h1
    exact le_trans (Nat.mul_le_mul_right _ h1) (card_fill_image_le hf Lw _ hLw)
  · have h2 : ((fills Anc f).filter fun φ : Equiv.Perm V => Aw.image f ⊆ e ∧ Lw.image φ = e \ Aw.image f) =
        ∅ := by
      rw [filter_eq_empty_iff]
      intro φ _ h3
      exact h h3.1
    rw [h2, card_empty, Nat.le_zero] at h1
    rw [h1, zero_mul]

/-- The exact distribution of a window in the uniform filling. -/
theorem card_window_eq (hf : Set.InjOn f (Anc : Set V)) (Aw Lw : Finset V) (hAw : Aw ⊆ Anc)
    (hLw : Disjoint Lw Anc) (e : Finset V) (h1 : Aw.image f ⊆ e)
    (h2 : Disjoint (e \ Aw.image f) (Anc.image f)) (h3 : (e \ Aw.image f).card = Lw.card) :
    ((fills Anc f).filter fun φ : Equiv.Perm V => (Aw ∪ Lw).image φ = e).card *
        (Fintype.card V - Anc.card).choose Lw.card =
      (Fintype.card V - Anc.card).factorial := by
  have h4 : ((fills Anc f).filter fun φ : Equiv.Perm V => (Aw ∪ Lw).image φ = e) =
      (fills Anc f).filter fun φ : Equiv.Perm V => Lw.image φ = e \ Aw.image f := by
    apply Subset.antisymm
    · intro φ hφ
      have h5 := filter_window_subset (f := f) Aw Lw hAw hLw e hφ
      rw [mem_filter] at h5 ⊢
      exact ⟨h5.1, h5.2.2⟩
    · intro φ hφ
      rw [mem_filter] at hφ ⊢
      refine ⟨hφ.1, ?_⟩
      have h5 : Aw.image φ = Aw.image f := by
        apply image_congr
        intro a ha
        exact mem_fills.1 hφ.1 a (hAw ha)
      rw [image_union, h5, hφ.2]
      exact union_sdiff_of_subset h1
  rw [h4]
  exact card_fill_image_eq hf Lw _ hLw h2 h3

/-- "each of its other … windows is a uniformly random `k`-subset of `I_g`": a window without
anchors is equal to the set `e` of the same size with probability `\binom s{|e|}^{-1}` if `e`
contains no image of an anchor, and with probability `0` otherwise. -/
theorem card_free_window (hf : Set.InjOn f (Anc : Set V)) (w : Finset V)
    (hw : Disjoint w Anc) (e : Finset V) (he : e.card = w.card) :
    ((fills Anc f).filter fun φ : Equiv.Perm V => w.image φ = e).card *
        (Fintype.card V - Anc.card).choose w.card =
      if Disjoint e (Anc.image f) then (Fintype.card V - Anc.card).factorial else 0 := by
  split_ifs with h
  · exact card_fill_image_eq hf w e hw h he
  · have h1 : ((fills Anc f).filter fun φ : Equiv.Perm V => w.image φ = e) = ∅ := by
      rw [filter_eq_empty_iff]
      intro φ hφ hE
      apply h
      rw [← hE, disjoint_left]
      intro x hx
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
      exact fill_notMem hφ (fun hu' => disjoint_left.1 hw hu hu')
    rw [h1, card_empty, zero_mul]

end Uniform

/-! ## Segments and the bias -/

variable {S : Type*} [DecidableEq S]

/-- The segments of a row: `sg σ j`, `j < 2k`, are the `2k` letters of the segment `σ ∈ Seg`.
The letters of the segments are distinct vertices of the row, and none of them is an anchor. -/
structure SegSys (k : ℕ) (Anc : Finset V) (Seg : Finset S) (sg : S → ℕ → V) : Prop where
  inj : ∀ σ ∈ Seg, ∀ σ' ∈ Seg, ∀ j < 2 * k, ∀ j' < 2 * k, sg σ j = sg σ' j' → σ = σ' ∧ j = j'
  notMem : ∀ σ ∈ Seg, ∀ j < 2 * k, sg σ j ∉ Anc

/-- The sequence which the letters of the segment `σ` form in the filling `φ`. -/
def segSeq (k : ℕ) (sg : S → ℕ → V) (φ : Equiv.Perm V) (σ : S) : Fin (2 * k) → V :=
  fun j => φ (sg σ j)

/-- The exchange of the two middle letters of the segment `σ`. -/
def mswap (k : ℕ) (sg : S → ℕ → V) (σ : S) : Equiv.Perm V :=
  Equiv.swap (sg σ (k - 1)) (sg σ k)

/-- The weight of the filling `φ` in the biased filling with the bias `ε` on the segments in
`A`: the product of the factors `1 + ε_T` of equation (6.7), where `T` is the sequence of the
segment. -/
def biasW (k : ℕ) (ε : (Fin (2 * k) → V) → ℝ) (A : Finset S) (sg : S → ℕ → V)
    (φ : Equiv.Perm V) : ℝ :=
  ∏ σ ∈ A, (1 + ε (segSeq k sg φ σ))

variable {Anc : Finset V} {f : V → V} {Seg : Finset S} {sg : S → ℕ → V}
  {ε : (Fin (2 * k) → V) → ℝ}

lemma mswap_apply_self (hsys : SegSys k Anc Seg sg) {σ : S} (hσ : σ ∈ Seg) (j : Fin (2 * k)) :
    mswap k sg σ (sg σ j) = sg σ (tauIdx k j) := by
  have hj := j.2
  have hv := tauIdx_val j
  unfold mswap
  split_ifs at hv with h1 h2
  · rw [hv, h1]
    exact Equiv.swap_apply_left _ _
  · rw [hv, h2]
    exact Equiv.swap_apply_right _ _
  · rw [hv]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => h1 (hsys.inj σ hσ σ hσ j hj (k - 1) (by omega) h).2)
      (fun h => h2 (hsys.inj σ hσ σ hσ j hj k (by omega) h).2)

lemma mswap_apply_of_ne (hsys : SegSys k Anc Seg sg) {σ σ' : S} (hσ : σ ∈ Seg) (hσ' : σ' ∈ Seg)
    (hne : σ' ≠ σ) {j : ℕ} (hj : j < 2 * k) : mswap k sg σ (sg σ' j) = sg σ' j :=
  Equiv.swap_apply_of_ne_of_ne
    (fun h => hne (hsys.inj σ' hσ' σ hσ j hj (k - 1) (by omega) h).1)
    (fun h => hne (hsys.inj σ' hσ' σ hσ j hj k (by omega) h).1)

lemma mswap_apply_anc (hsys : SegSys k Anc Seg sg) (hk : 0 < k) {σ : S} (hσ : σ ∈ Seg) {a : V}
    (ha : a ∈ Anc) : mswap k sg σ a = a :=
  Equiv.swap_apply_of_ne_of_ne
    (fun h => hsys.notMem σ hσ (k - 1) (by omega) (h ▸ ha))
    (fun h => hsys.notMem σ hσ k (by omega) (h ▸ ha))

lemma segSeq_mul_mswap_self (hsys : SegSys k Anc Seg sg) {σ : S} (hσ : σ ∈ Seg)
    (φ : Equiv.Perm V) : segSeq k sg (φ * mswap k sg σ) σ = tau (segSeq k sg φ σ) := by
  funext j
  show φ (mswap k sg σ (sg σ j)) = φ (sg σ (tauIdx k j))
  rw [mswap_apply_self hsys hσ]

lemma segSeq_mul_mswap_of_ne (hsys : SegSys k Anc Seg sg) {σ σ' : S} (hσ : σ ∈ Seg)
    (hσ' : σ' ∈ Seg) (hne : σ' ≠ σ) (φ : Equiv.Perm V) :
    segSeq k sg (φ * mswap k sg σ) σ' = segSeq k sg φ σ' := by
  funext j
  show φ (mswap k sg σ (sg σ' j)) = φ (sg σ' j)
  rw [mswap_apply_of_ne hsys hσ hσ' hne j.2]

lemma mul_mswap_mem_fills (hsys : SegSys k Anc Seg sg) (hk : 0 < k) {σ : S} (hσ : σ ∈ Seg)
    (f : V → V) (φ : Equiv.Perm V) : φ ∈ fills Anc f ↔ φ * mswap k sg σ ∈ fills Anc f := by
  rw [mem_fills, mem_fills]
  constructor
  · intro h a ha
    rw [Equiv.Perm.mul_apply, mswap_apply_anc hsys hk hσ ha]
    exact h a ha
  · intro h a ha
    have h1 := h a ha
    rwa [Equiv.Perm.mul_apply, mswap_apply_anc hsys hk hσ ha] at h1

lemma biasW_mul_mswap (hsys : SegSys k Anc Seg sg) {σ : S} (hσ : σ ∈ Seg) {A : Finset S}
    (hA : A ⊆ Seg) (hσA : σ ∉ A) (ε : (Fin (2 * k) → V) → ℝ) (φ : Equiv.Perm V) :
    biasW k ε A sg (φ * mswap k sg σ) = biasW k ε A sg φ := by
  unfold biasW
  apply prod_congr rfl
  intro σ' hσ'
  rw [segSeq_mul_mswap_of_ne hsys hσ (hA hσ') (fun h => hσA (h ▸ hσ'))]

/-- The bias of one segment can be removed from the expectation of a function which does not
depend on the order of the middle letters of this segment. -/
theorem sum_bias_erase (hsys : SegSys k Anc Seg sg) (hk : 0 < k)
    (hε : ∀ T, ε (tau T) = - ε T) (f : V → V) {A : Finset S} (hA : A ⊆ Seg) {σ₀ : S}
    (hσ₀ : σ₀ ∈ A) (G : Equiv.Perm V → ℝ) (hG : ∀ φ, G (φ * mswap k sg σ₀) = G φ) :
    ∑ φ ∈ fills Anc f, G φ * biasW k ε A sg φ =
      ∑ φ ∈ fills Anc f, G φ * biasW k ε (A.erase σ₀) sg φ := by
  have hσS := hA hσ₀
  have hX : ∑ φ ∈ fills Anc f,
      G φ * (ε (segSeq k sg φ σ₀) * biasW k ε (A.erase σ₀) sg φ) = 0 := by
    have h1 : ∑ φ ∈ fills Anc f, G (φ * mswap k sg σ₀) *
          (ε (segSeq k sg (φ * mswap k sg σ₀) σ₀) *
            biasW k ε (A.erase σ₀) sg (φ * mswap k sg σ₀)) =
        ∑ φ ∈ fills Anc f,
          G φ * (ε (segSeq k sg φ σ₀) * biasW k ε (A.erase σ₀) sg φ) :=
      Finset.sum_equiv (Equiv.mulRight (mswap k sg σ₀))
        (fun φ : Equiv.Perm V => mul_mswap_mem_fills hsys hk hσS f φ) (fun φ _ => rfl)
    have h2 : ∑ φ ∈ fills Anc f, G (φ * mswap k sg σ₀) *
          (ε (segSeq k sg (φ * mswap k sg σ₀) σ₀) *
            biasW k ε (A.erase σ₀) sg (φ * mswap k sg σ₀)) =
        - ∑ φ ∈ fills Anc f,
          G φ * (ε (segSeq k sg φ σ₀) * biasW k ε (A.erase σ₀) sg φ) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro φ _
      rw [hG, segSeq_mul_mswap_self hsys hσS, hε,
        biasW_mul_mswap hsys hσS ((erase_subset _ _).trans hA) (notMem_erase _ _)]
      ring
    linarith
  have h3 : ∀ φ, G φ * biasW k ε A sg φ =
      G φ * biasW k ε (A.erase σ₀) sg φ +
        G φ * (ε (segSeq k sg φ σ₀) * biasW k ε (A.erase σ₀) sg φ) := by
    intro φ
    have h4 : biasW k ε A sg φ =
        (1 + ε (segSeq k sg φ σ₀)) * biasW k ε (A.erase σ₀) sg φ :=
      (mul_prod_erase A (fun σ => 1 + ε (segSeq k sg φ σ)) hσ₀).symm
    rw [h4]
    ring
  rw [sum_congr rfl (fun φ _ => h3 φ), sum_add_distrib, hX, add_zero]

/-- **"All positions outside the middle pairs retain their joint distribution."**  The bias of
the segments in `S'` can be removed from the expectation of a function which does not depend on
the order of the middle letters of these segments. -/
theorem sum_bias_sdiff (hsys : SegSys k Anc Seg sg) (hk : 0 < k)
    (hε : ∀ T, ε (tau T) = - ε T) (f : V → V) (G : Equiv.Perm V → ℝ) {A S' : Finset S}
    (hA : A ⊆ Seg) (hS' : S' ⊆ A) (hG : ∀ σ ∈ S', ∀ φ, G (φ * mswap k sg σ) = G φ) :
    ∑ φ ∈ fills Anc f, G φ * biasW k ε A sg φ =
      ∑ φ ∈ fills Anc f, G φ * biasW k ε (A \ S') sg φ := by
  induction S' using Finset.induction_on generalizing A with
  | empty => rw [sdiff_empty]
  | insert σ₀ S'' hσ₀ ih =>
    have h1 : σ₀ ∈ A := hS' (mem_insert_self _ _)
    rw [sum_bias_erase hsys hk hε f hA h1 G (hG σ₀ (mem_insert_self _ _))]
    have h2 : A \ insert σ₀ S'' = (A.erase σ₀) \ S'' := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_erase]
      tauto
    rw [h2]
    apply ih ((erase_subset _ _).trans hA)
    · intro x hx
      exact mem_erase.2 ⟨fun h => hσ₀ (h ▸ hx), hS' (mem_insert_of_mem hx)⟩
    · intro σ hσ
      exact hG σ (mem_insert_of_mem hσ)

/-- A function of the filling which does not depend on the order of the middle letters of any
segment has the same expectation in the biased filling as in the uniform filling. -/
theorem sum_bias_inv (hsys : SegSys k Anc Seg sg) (hk : 0 < k)
    (hε : ∀ T, ε (tau T) = - ε T) (f : V → V) (G : Equiv.Perm V → ℝ)
    (hG : ∀ σ ∈ Seg, ∀ φ, G (φ * mswap k sg σ) = G φ) :
    ∑ φ ∈ fills Anc f, G φ * biasW k ε Seg sg φ = ∑ φ ∈ fills Anc f, G φ := by
  rw [sum_bias_sdiff hsys hk hε f G (Subset.refl _) (Subset.refl _) hG, Finset.sdiff_self]
  apply sum_congr rfl
  intro φ _
  unfold biasW
  rw [prod_empty, mul_one]

/-- The weights of the biased filling add up to the number of fillings: the biased filling is a
probability distribution. -/
theorem sum_fills_biasW (hsys : SegSys k Anc Seg sg) (hk : 0 < k)
    (hε : ∀ T, ε (tau T) = - ε T) (f : V → V) :
    ∑ φ ∈ fills Anc f, biasW k ε Seg sg φ = ((fills Anc f).card : ℝ) := by
  have h := sum_bias_inv hsys hk hε f (fun _ => 1) (fun _ _ _ => rfl)
  simp only [one_mul] at h
  rw [h, sum_const, nsmul_eq_mul, mul_one]

/-! ## Windows -/

lemma swap_mem_of_iff {a b : V} {w : Finset V} (h : a ∈ w ↔ b ∈ w) {y : V} (hy : y ∈ w) :
    Equiv.swap a b y ∈ w := by
  by_cases hya : y = a
  · rw [hya, Equiv.swap_apply_left]
    exact h.1 (hya ▸ hy)
  · by_cases hyb : y = b
    · rw [hyb, Equiv.swap_apply_right]
      exact h.2 (hyb ▸ hy)
    · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
      exact hy

lemma image_swap_of_iff {a b : V} {w : Finset V} (h : a ∈ w ↔ b ∈ w) :
    w.image (Equiv.swap a b) = w := by
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact swap_mem_of_iff h hy
  · intro hx
    exact ⟨Equiv.swap a b x, swap_mem_of_iff h hx, Equiv.swap_apply_self a b x⟩

/-- A window which contains both middle letters of a segment or none of them is the same set
after the exchange of these letters. -/
lemma image_mul_mswap (w : Finset V) (φ : Equiv.Perm V) (σ : S)
    (h : sg σ (k - 1) ∈ w ↔ sg σ k ∈ w) : w.image (φ * mswap k sg σ) = w.image φ := by
  have h1 : w.image (φ * mswap k sg σ) = (w.image (mswap k sg σ)).image φ := by
    rw [image_image]
    rfl
  rw [h1]
  unfold mswap
  rw [image_swap_of_iff h]

/-- **"Every other window contains both middle letters or none of them, for every segment, and
so its distribution is the same as in the uniform filling."** -/
theorem sum_bias_window_inv (hsys : SegSys k Anc Seg sg) (hk : 0 < k)
    (hε : ∀ T, ε (tau T) = - ε T) (f : V → V) (w e : Finset V)
    (hw : ∀ σ ∈ Seg, (sg σ (k - 1) ∈ w ↔ sg σ k ∈ w)) :
    ∑ φ ∈ fills Anc f, (if w.image φ = e then (1 : ℝ) else 0) * biasW k ε Seg sg φ =
      (((fills Anc f).filter fun φ : Equiv.Perm V => w.image φ = e).card : ℝ) := by
  rw [sum_bias_inv hsys hk hε f (fun φ : Equiv.Perm V => if w.image φ = e then (1 : ℝ) else 0)]
  · rw [card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro φ _
    split_ifs <;> simp
  · intro σ hσ φ
    show (if w.image (φ * mswap k sg σ) = e then (1 : ℝ) else 0) = _
    rw [image_mul_mswap w φ σ (hw σ hσ)]

/-- The first `k` letters of a segment, as a set of vertices of the row. -/
def fhS (k : ℕ) (sg : S → ℕ → V) (σ : S) : Finset V := (range k).image (sg σ)

/-- The last `k` letters of a segment, as a set of vertices of the row. -/
def lhS (k : ℕ) (sg : S → ℕ → V) (σ : S) : Finset V := (Ico k (2 * k)).image (sg σ)

/-- "If the letters of a segment form the sequence `T`, then its first `k` and its last `k`
letters form the two `k`-sets in `C(T)`." -/
lemma image_fhS (φ : Equiv.Perm V) (σ : S) :
    (fhS k sg σ).image φ = firstHalf (segSeq k sg φ σ) := by
  unfold fhS firstHalf segSeq
  ext x
  simp only [mem_image, mem_range, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨⟨i, by omega⟩, hi, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨sg σ j, ⟨j, hj, rfl⟩, rfl⟩

lemma image_lhS (φ : Equiv.Perm V) (σ : S) :
    (lhS k sg σ).image φ = lastHalf (segSeq k sg φ σ) := by
  unfold lhS lastHalf segSeq
  ext x
  simp only [mem_image, mem_Ico, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨⟨i, hi.2⟩, hi.1, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨sg σ j, ⟨j, ⟨hj, j.2⟩, rfl⟩, rfl⟩

/-- "In the uniform filling, the letters of a segment of a row with pool `g` form every
sequence of `2k` distinct vertices of `I_g` with probability `1/(s)_{2k}`": the sum of a
function of the sequence of a segment over all fillings. -/
theorem sum_fills_segSeq (hsys : SegSys k Anc Seg sg) (hf : Set.InjOn f (Anc : Set V)) {σ : S}
    (hσ : σ ∈ Seg) (H : (Fin (2 * k) → V) → ℝ) :
    ∑ φ ∈ fills Anc f, H (segSeq k sg φ σ) =
      ((Fintype.card V - Anc.card - 2 * k).factorial : ℝ) *
        ∑ T ∈ injSeqs k (Anc.image f), H T := by
  rw [← Finset.sum_fiberwise (fills Anc f) (fun φ : Equiv.Perm V => segSeq k sg φ σ)
    (fun φ : Equiv.Perm V => H (segSeq k sg φ σ))]
  have h1 : ∀ T : Fin (2 * k) → V,
      ∑ φ ∈ (fills Anc f).filter (fun φ : Equiv.Perm V => segSeq k sg φ σ = T), H (segSeq k sg φ σ) =
        if Function.Injective T ∧ ∀ j, T j ∉ Anc.image f then
          ((Fintype.card V - Anc.card - 2 * k).factorial : ℝ) * H T else 0 := by
    intro T
    have h2 : ∑ φ ∈ (fills Anc f).filter (fun φ : Equiv.Perm V => segSeq k sg φ σ = T),
        H (segSeq k sg φ σ) =
        (((fills Anc f).filter (fun φ : Equiv.Perm V => segSeq k sg φ σ = T)).card : ℝ) * H T := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro φ hφ
      rw [(mem_filter.1 hφ).2]
    rw [h2]
    have h4 : (fills Anc f).filter (fun φ : Equiv.Perm V => segSeq k sg φ σ = T) =
        univ.filter fun φ : Equiv.Perm V =>
          (∀ a ∈ Anc, φ a = f a) ∧ ∀ j : Fin (2 * k), φ (sg σ j) = T j := by
      ext φ
      simp only [fills, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h5, h6⟩
        exact ⟨h5, fun j => congrFun h6 j⟩
      · rintro ⟨h5, h6⟩
        exact ⟨h5, funext h6⟩
    split_ifs with hT
    · have h3 := PermCount.card_perm_tuple Anc f hf (fun j : Fin (2 * k) => sg σ j) T
        (fun j j' h => Fin.ext (hsys.inj σ hσ σ hσ j j.2 j' j'.2 h).2) hT.1
        (fun j => hsys.notMem σ hσ j j.2)
        (fun j a ha h => hT.2 j (h ▸ mem_image_of_mem f ha))
      rw [Fintype.card_fin] at h3
      have h3' : (univ.filter fun φ : Equiv.Perm V =>
          (∀ a ∈ Anc, φ a = f a) ∧ ∀ j : Fin (2 * k), φ (sg σ j) = T j).card =
          (Fintype.card V - Anc.card - 2 * k).factorial := by
        convert h3
      rw [h4, h3']
    · have h3 : (fills Anc f).filter (fun φ : Equiv.Perm V => segSeq k sg φ σ = T) = ∅ := by
        rw [filter_eq_empty_iff]
        intro φ hφ hφT
        apply hT
        refine ⟨?_, ?_⟩
        · intro j j' h
          rw [← hφT] at h
          exact Fin.ext (hsys.inj σ hσ σ hσ j j.2 j' j'.2 (φ.injective h)).2
        · intro j
          rw [← hφT]
          exact fill_notMem hφ (hsys.notMem σ hσ j j.2)
      rw [h3, card_empty, Nat.cast_zero, zero_mul]
  rw [sum_congr rfl (fun T _ => h1 T), ← sum_filter, mul_sum]
  rfl

/-- The half windows of the segments: `(σ, false)` is the window of the first `k` letters of the
segment `σ`, and `(σ, true)` is the window of its last `k` letters. -/
def halfWin (k : ℕ) (sg : S → ℕ → V) (p : S × Bool) : Finset V :=
  if p.2 then lhS k sg p.1 else fhS k sg p.1

lemma halfWin_injOn (hsys : SegSys k Anc Seg sg) (hk : 0 < k) :
    Set.InjOn (halfWin k sg) ((Seg ×ˢ (univ : Finset Bool) : Finset (S × Bool)) : Set (S × Bool)) := by
  rintro ⟨σ, s⟩ hp ⟨σ', s'⟩ hp' h
  rw [mem_coe, mem_product] at hp hp'
  have hσ : σ ∈ Seg := hp.1
  have hσ' : σ' ∈ Seg := hp'.1
  -- a letter of the first half window
  have key : ∀ (σ σ' : S) (s s' : Bool), σ ∈ Seg → σ' ∈ Seg →
      halfWin k sg (σ, s) = halfWin k sg (σ', s') → σ = σ' ∧ (s = true → s' = true) := by
    intro σ σ' s s' hσ hσ' h
    cases s
    · have h1 : sg σ 0 ∈ halfWin k sg (σ, false) := by
        show sg σ 0 ∈ fhS k sg σ
        exact mem_image.2 ⟨0, mem_range.2 hk, rfl⟩
      rw [h] at h1
      cases s'
      · obtain ⟨i, hi, hi'⟩ := mem_image.1 (show sg σ 0 ∈ fhS k sg σ' from h1)
        rw [mem_range] at hi
        exact ⟨((hsys.inj σ' hσ' σ hσ i (by omega) 0 (by omega) hi').1).symm,
          fun h => absurd h Bool.false_ne_true⟩
      · obtain ⟨i, hi, hi'⟩ := mem_image.1 (show sg σ 0 ∈ lhS k sg σ' from h1)
        rw [mem_Ico] at hi
        exact ⟨((hsys.inj σ' hσ' σ hσ i hi.2 0 (by omega) hi').1).symm,
          fun h => absurd h Bool.false_ne_true⟩
    · have h1 : sg σ k ∈ halfWin k sg (σ, true) := by
        show sg σ k ∈ lhS k sg σ
        exact mem_image.2 ⟨k, mem_Ico.2 ⟨le_rfl, by omega⟩, rfl⟩
      rw [h] at h1
      cases s'
      · obtain ⟨i, hi, hi'⟩ := mem_image.1 (show sg σ k ∈ fhS k sg σ' from h1)
        rw [mem_range] at hi
        have h2 := (hsys.inj σ' hσ' σ hσ i (by omega) k (by omega) hi').2
        omega
      · obtain ⟨i, hi, hi'⟩ := mem_image.1 (show sg σ k ∈ lhS k sg σ' from h1)
        rw [mem_Ico] at hi
        exact ⟨((hsys.inj σ' hσ' σ hσ i hi.2 k (by omega) hi').1).symm, fun _ => rfl⟩
  obtain ⟨h1, h2⟩ := key σ σ' s s' hσ hσ' h
  obtain ⟨-, h3⟩ := key σ' σ s' s hσ' hσ h.symm
  subst h1
  congr 1
  cases s <;> cases s'
  · rfl
  · exact absurd (h3 rfl) Bool.false_ne_true
  · exact absurd (h2 rfl) Bool.false_ne_true
  · rfl

/-- The half windows of a segment contain none of the middle letters of the other segments. -/
lemma halfWin_inv (hsys : SegSys k Anc Seg sg) (hk : 0 < k) {σ₀ σ : S} (hσ₀ : σ₀ ∈ Seg)
    (hσ : σ ∈ Seg) (hne : σ ≠ σ₀) (s : Bool) :
    (sg σ (k - 1) ∈ halfWin k sg (σ₀, s) ↔ sg σ k ∈ halfWin k sg (σ₀, s)) := by
  have h1 : ∀ j < 2 * k, sg σ j ∉ halfWin k sg (σ₀, s) := by
    intro j hj hmem
    cases s
    · obtain ⟨i, hi, hi'⟩ := mem_image.1 (show sg σ j ∈ fhS k sg σ₀ from hmem)
      rw [mem_range] at hi
      exact hne (hsys.inj σ₀ hσ₀ σ hσ i (by omega) j hj hi').1.symm
    · obtain ⟨i, hi, hi'⟩ := mem_image.1 (show sg σ j ∈ lhS k sg σ₀ from hmem)
      rw [mem_Ico] at hi
      exact hne (hsys.inj σ₀ hσ₀ σ hσ i hi.2 j hj hi').1.symm
  exact ⟨fun h => absurd h (h1 _ (by omega)), fun h => absurd h (h1 _ (by omega))⟩

lemma card_filter_cast {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ((s.filter p).card : ℝ) = ∑ a ∈ s, if p a then (1 : ℝ) else 0 := by
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro a _
  split_ifs <;> simp

/-- The expectation of the indicator of a half window in the biased filling. -/
lemma sum_bias_halfWin (hsys : SegSys k Anc Seg sg) (hk : 0 < k)
    (hε : ∀ T, ε (tau T) = - ε T) (f : V → V) {σ₀ : S} (hσ₀ : σ₀ ∈ Seg) (s : Bool)
    (e : Finset V) :
    ∑ φ ∈ fills Anc f,
        (if (halfWin k sg (σ₀, s)).image φ = e then (1 : ℝ) else 0) * biasW k ε Seg sg φ =
      ∑ φ ∈ fills Anc f, (if (halfWin k sg (σ₀, s)).image φ = e then (1 : ℝ) else 0) +
        ∑ φ ∈ fills Anc f, ε (segSeq k sg φ σ₀) *
          (if (halfWin k sg (σ₀, s)).image φ = e then (1 : ℝ) else 0) := by
  rw [sum_bias_sdiff hsys hk hε f
    (fun φ : Equiv.Perm V => if (halfWin k sg (σ₀, s)).image φ = e then (1 : ℝ) else 0) (Subset.refl _)
    (erase_subset σ₀ Seg)]
  · have h1 : Seg \ Seg.erase σ₀ = {σ₀} := by
      ext x
      simp only [mem_sdiff, mem_erase, mem_singleton, not_and]
      constructor
      · rintro ⟨h2, h3⟩
        by_contra h4
        exact h4 (absurd (h3 h4) (fun h5 => h5 h2) )
      · rintro rfl
        exact ⟨hσ₀, fun h2 => absurd rfl h2⟩
    rw [h1, ← sum_add_distrib]
    apply sum_congr rfl
    intro φ _
    unfold biasW
    rw [prod_singleton]
    ring
  · intro σ hσ φ
    rw [mem_erase] at hσ
    show (if (halfWin k sg (σ₀, s)).image (φ * mswap k sg σ) = e then (1 : ℝ) else 0) = _
    rw [image_mul_mswap _ φ σ (halfWin_inv hsys hk hσ₀ hσ.2 hσ.1 s)]

/-- **The effect of the bias on the windows of a row.**

"A window which contains exactly one of the two middle letters of a segment consists of the
first `k` or of the last `k` letters of this segment.  Every other window contains both middle
letters or none of them, for every segment, and so its distribution is the same as in the
uniform filling.  If the letters of a segment form the sequence `T`, then its first `k` and its
last `k` letters form the two `k`-sets in `C(T)`.  Hence, by (6.7), the bias adds to the
expected number of windows equal to `e` the coefficient of `χ(e)` in
`∑_T N(T) ε_T/(s)_{2k} C(T)`."

Here `E` is the set of the windows of the row; the two hypotheses say that the first `k` and the
last `k` letters of every segment form windows, and that every other window contains both
middle letters or none of them, for every segment. -/
theorem sum_bias_windows (hsys : SegSys k Anc Seg sg) (hk : 0 < k)
    (hε : ∀ T, ε (tau T) = - ε T) (hf : Set.InjOn f (Anc : Set V)) (E : Finset (Finset V))
    (hE1 : ∀ σ ∈ Seg, fhS k sg σ ∈ E ∧ lhS k sg σ ∈ E)
    (hE2 : ∀ w ∈ E, ∀ σ ∈ Seg, w ≠ fhS k sg σ → w ≠ lhS k sg σ →
      (sg σ (k - 1) ∈ w ↔ sg σ k ∈ w)) (e : Finset V) :
    ∑ φ ∈ fills Anc f, ((E.filter fun w => w.image φ = e).card : ℝ) * biasW k ε Seg sg φ =
      ∑ φ ∈ fills Anc f, ((E.filter fun w => w.image φ = e).card : ℝ) +
        ((Fintype.card V - Anc.card - 2 * k).factorial : ℝ) * (Seg.card : ℝ) *
          ∑ T ∈ injSeqs k (Anc.image f), ε T * halfInd T e := by
  set HW : Finset (S × Bool) := Seg ×ˢ (univ : Finset Bool) with hHW
  have hinj := halfWin_injOn hsys hk
  have hsub : HW.image (halfWin k sg) ⊆ E := by
    intro w hw
    obtain ⟨⟨σ, s⟩, hp, rfl⟩ := mem_image.1 hw
    rw [hHW, mem_product] at hp
    cases s
    · exact (hE1 σ hp.1).1
    · exact (hE1 σ hp.1).2
  -- sums over the fillings of sums over the windows
  have hsw : ∀ W : Equiv.Perm V → ℝ,
      ∑ φ ∈ fills Anc f, ((E.filter fun w => w.image φ = e).card : ℝ) * W φ =
        ∑ w ∈ E, ∑ φ ∈ fills Anc f, (if w.image φ = e then (1 : ℝ) else 0) * W φ := by
    intro W
    rw [sum_comm]
    apply sum_congr rfl
    intro φ _
    rw [card_filter_cast, sum_mul]
  have hsw1 : ∑ φ ∈ fills Anc f, ((E.filter fun w => w.image φ = e).card : ℝ) =
      ∑ w ∈ E, ∑ φ ∈ fills Anc f, (if w.image φ = e then (1 : ℝ) else 0) := by
    have h := hsw (fun _ => 1)
    simp only [mul_one] at h
    exact h
  rw [hsw, hsw1, ← sum_sdiff hsub, ← sum_sdiff (f := fun w => ∑ φ ∈ fills Anc f,
    (if w.image φ = e then (1 : ℝ) else 0)) hsub]
  -- the windows which are not half windows
  have hrest : ∑ w ∈ E \ HW.image (halfWin k sg), ∑ φ ∈ fills Anc f,
        (if w.image φ = e then (1 : ℝ) else 0) * biasW k ε Seg sg φ =
      ∑ w ∈ E \ HW.image (halfWin k sg), ∑ φ ∈ fills Anc f,
        (if w.image φ = e then (1 : ℝ) else 0) := by
    apply sum_congr rfl
    intro w hw
    rw [mem_sdiff] at hw
    rw [sum_bias_window_inv hsys hk hε f w e, card_filter_cast]
    intro σ hσ
    apply hE2 w hw.1 σ hσ
    · intro h
      exact hw.2 (mem_image.2 ⟨(σ, false), mem_product.2 ⟨hσ, mem_univ _⟩, h.symm⟩)
    · intro h
      exact hw.2 (mem_image.2 ⟨(σ, true), mem_product.2 ⟨hσ, mem_univ _⟩, h.symm⟩)
  -- the half windows
  have hhalf : ∑ w ∈ HW.image (halfWin k sg), ∑ φ ∈ fills Anc f,
        (if w.image φ = e then (1 : ℝ) else 0) * biasW k ε Seg sg φ =
      ∑ w ∈ HW.image (halfWin k sg), ∑ φ ∈ fills Anc f,
        (if w.image φ = e then (1 : ℝ) else 0) +
      ((Fintype.card V - Anc.card - 2 * k).factorial : ℝ) * (Seg.card : ℝ) *
          ∑ T ∈ injSeqs k (Anc.image f), ε T * halfInd T e := by
    rw [sum_image hinj, sum_image hinj]
    have h1 : ∀ p ∈ HW, ∑ φ ∈ fills Anc f,
          (if (halfWin k sg p).image φ = e then (1 : ℝ) else 0) * biasW k ε Seg sg φ =
        ∑ φ ∈ fills Anc f, (if (halfWin k sg p).image φ = e then (1 : ℝ) else 0) +
          ∑ φ ∈ fills Anc f, ε (segSeq k sg φ p.1) *
            (if (halfWin k sg p).image φ = e then (1 : ℝ) else 0) := by
      rintro ⟨σ, s⟩ hp
      rw [hHW, mem_product] at hp
      exact sum_bias_halfWin hsys hk hε f hp.1 s e
    rw [sum_congr rfl h1, sum_add_distrib]
    congr 1
    rw [hHW, sum_product]
    have h2 : ∀ σ ∈ Seg, ∑ s : Bool, ∑ φ ∈ fills Anc f, ε (segSeq k sg φ (σ, s).1) *
          (if (halfWin k sg (σ, s)).image φ = e then (1 : ℝ) else 0) =
        ((Fintype.card V - Anc.card - 2 * k).factorial : ℝ) *
          ∑ T ∈ injSeqs k (Anc.image f), ε T * halfInd T e := by
      intro σ hσ
      rw [Fintype.sum_bool, ← sum_add_distrib,
        ← sum_fills_segSeq hsys hf hσ (fun T => ε T * halfInd T e)]
      apply sum_congr rfl
      intro φ _
      show ε (segSeq k sg φ σ) * (if (lhS k sg σ).image φ = e then (1 : ℝ) else 0) +
        ε (segSeq k sg φ σ) * (if (fhS k sg σ).image φ = e then (1 : ℝ) else 0) = _
      rw [image_fhS, image_lhS]
      unfold halfInd
      ring
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]
    ring
  rw [hrest, hhalf]
  ring

/-! ## Words -/

/-- **The distribution of a word in the biased filling.**

"In the biased filling, the letters of the segment thus form the sequence `T` with probability
`(1 + ε_T)/(s)_{2k}`", and "in the uniform filling, a sequence of `t` distinct vertices of `I_g`
is the word in a given gap … with probability `1/(s)_t`.  The bias multiplies this probability
by a factor … for each of the … segments of the word".

Here `w` is the sequence of the `t` letters of a word of the row, `Sw` is the set of its
segments (the segment `σ ∈ Sw` consists of the letters `w (idx σ j)`, `j < 2k`), and `y` is a
sequence of `t` distinct vertices which are not images of anchors. -/
theorem sum_bias_word (hsys : SegSys k Anc Seg sg) (hk : 0 < k)
    (hε : ∀ T, ε (tau T) = - ε T) (hf : Set.InjOn f (Anc : Set V)) {t : ℕ} (w : Fin t → V)
    (hw : Function.Injective w) (hwA : ∀ p, w p ∉ Anc) (Sw : Finset S) (hSw : Sw ⊆ Seg)
    (idx : S → Fin (2 * k) → Fin t) (hidx : ∀ σ ∈ Sw, ∀ j : Fin (2 * k), sg σ j = w (idx σ j))
    (hout : ∀ σ ∈ Seg, σ ∉ Sw → ∀ p, sg σ (k - 1) ≠ w p ∧ sg σ k ≠ w p)
    (y : Fin t → V) (hy : Function.Injective y) (hyA : ∀ p, ∀ a ∈ Anc, y p ≠ f a) :
    ∑ φ ∈ fills Anc f, (if ∀ p, φ (w p) = y p then (1 : ℝ) else 0) * biasW k ε Seg sg φ =
      ((Fintype.card V - Anc.card - t).factorial : ℝ) *
        ∏ σ ∈ Sw, (1 + ε (fun j => y (idx σ j))) := by
  rw [sum_bias_sdiff hsys hk hε f (fun φ : Equiv.Perm V => if ∀ p, φ (w p) = y p then (1 : ℝ) else 0)
    (Subset.refl _) (sdiff_subset (t := Sw))]
  · rw [Finset.sdiff_sdiff_eq_self hSw]
    have h1 : ∀ φ ∈ fills Anc f,
        (if ∀ p, φ (w p) = y p then (1 : ℝ) else 0) * biasW k ε Sw sg φ =
          (if ∀ p, φ (w p) = y p then (1 : ℝ) else 0) *
            ∏ σ ∈ Sw, (1 + ε (fun j => y (idx σ j))) := by
      intro φ _
      split_ifs with h
      · rw [one_mul, one_mul]
        unfold biasW
        apply prod_congr rfl
        intro σ hσ
        congr 2
        funext j
        show φ (sg σ j) = y (idx σ j)
        rw [hidx σ hσ j, h]
      · rw [zero_mul, zero_mul]
    rw [sum_congr rfl h1, ← sum_mul, ← card_filter_cast]
    congr 2
    have h2 : (fills Anc f).filter (fun φ : Equiv.Perm V => ∀ p, φ (w p) = y p) =
        univ.filter fun φ : Equiv.Perm V => (∀ a ∈ Anc, φ a = f a) ∧ ∀ p, φ (w p) = y p := by
      unfold fills
      rw [filter_filter]
    have h3 := PermCount.card_perm_tuple Anc f hf w y hw hy hwA hyA
    rw [Fintype.card_fin] at h3
    rw [h2]
    convert h3
  · intro σ hσ φ
    rw [mem_sdiff] at hσ
    have h1 : ∀ p, (φ * mswap k sg σ) (w p) = φ (w p) := by
      intro p
      rw [Equiv.Perm.mul_apply]
      unfold mswap
      rw [Equiv.swap_apply_of_ne_of_ne (hout σ hσ.1 hσ.2 p).1.symm (hout σ hσ.1 hσ.2 p).2.symm]
    show (if ∀ p, (φ * mswap k sg σ) (w p) = y p then (1 : ℝ) else 0) = _
    simp only [h1]

end TCF.Section6
