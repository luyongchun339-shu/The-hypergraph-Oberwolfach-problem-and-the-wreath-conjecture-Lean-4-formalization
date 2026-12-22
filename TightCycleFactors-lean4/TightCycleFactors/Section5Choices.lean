/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section5Choices.lean`: Section 5 of the paper, "Proof of Lemma 3.2" — Stage 2: the random
choices and the properties (M1) and (M2).

"We choose a set of `d_i` gaps of row `i` and one block of row `i` uniformly at random,
independently of each other and of the choices in the other rows.  …

The random choices have two properties which we need later.  To state them, we call a pair which
consists of a reserved row `i` and a gap `z` a *cell*.  For a fixed pool, a cell is given by the
`k` coordinates `b_1, …, b_{k-2}, c, z`, and a *line of cells* consists of the cells of the pool
which agree in all but one of these coordinates.  …  The following holds with high probability.
(M1) Every line of cells contains only `o(n)` cells whose gap is marked.
(M2) Let `t ∈ {2k, 5J}`, and consider a bounded number of lines of cells of the same pool along
     which the same coordinate varies.  Then there are `Ω(n)` values of this coordinate for
     which the corresponding cell `(i, z)` of each of these lines satisfies `t_i(z) = t` and has
     a gap that is not marked.
…  We fix choices for which (M1) and (M2) hold."

The result of this file is `exists_choices`.  It is derived from Lemma 2.4(i) and Lemma 2.4(iii)
(the hypotheses `Lemma_2_4_i` and `Lemma_2_4_iii`), as in the paper.

## Conventions

* The choices of all the reserved rows form a random element `ω` of the sample space
  `FunΩ (RRow k J hm C) (Finset (ZMod m) × ZMod m)` of `FinProb.lean`: `(ω i).1` is the chosen
  set of gaps of the row `i` and `(ω i).2` is the label at which its chosen block begins.  The
  choice of the row `i` is uniformly distributed on the pairs whose first component has `d i`
  elements (`qRow`).
* The set of the marked gaps of the row `i` is a function `mark i` of the choice of this row.
  Only two properties of these functions are used: a row has at most `νmax` marked gaps, and
  "a rotation of the cyclic order of the units, applied to the chosen block and to the chosen
  set of gaps, … rotates the marked gaps".  For the marked gaps of Stage 2 (`rowMarked` in
  `Section5Row.lean`), these are `card_rowMarked_le` and `rowMarked_translate`.
* (M1) is stated with the explicit bound `N νmax/m + N^{7/8}` for a line with `N` cells, which
  is `o(n)` since `νmax = o(n)`, `m = Θ(n)` and `N ≤ n`.
* In (M2), "a bounded number of lines" is a family of `a₀` lines, which are given by one of
  their cells each (`base`), and the constant implicit in `Ω(n)` is `c₂`.  The condition
  `t_i(z) = t` is expressed by `ChosenAt`: `t_i(z) = 5J` if the gap `z` is one of the chosen
  gaps of the row `i`, and `t_i(z) = 2k` otherwise; `pos = true` stands for `t = 5J`.
-/
module

public import TightCycleFactors.Section5Grid
public import TightCycleFactors.FinProbTools
public import TightCycleFactors.Section4Random

@[expose] public section

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory

namespace TCF.Section5

open FinProb

variable {k J hm C m : ℕ}

/-! ## The distribution of the choices of a row -/

/-- The distribution of the two random choices of a row: "We choose a set of `d_i` gaps of row
`i` and one block of row `i` uniformly at random, independently of each other". -/
noncomputable def qRow (m : ℕ) [NeZero m] (d : ℕ) (hd : d ≤ m) :
    PDist (Finset (ZMod m) × ZMod m) :=
  PDist.uniformOn (powersetCard d (univ : Finset (ZMod m)) ×ˢ (univ : Finset (ZMod m)))
    (Finset.Nonempty.product
      (powersetCard_nonempty.2 (by rw [card_univ, ZMod.card]; exact hd)) univ_nonempty)

section Row

variable [NeZero m] {d : ℕ}

/-- The chosen set of gaps has `d` elements. -/
lemma qRow_support (hd : d ≤ m) {p : Finset (ZMod m) × ZMod m} (h : (qRow m d hd).p p ≠ 0) :
    p.1.card = d := by
  by_contra hne
  apply h
  show (if p ∈ powersetCard d (univ : Finset (ZMod m)) ×ˢ (univ : Finset (ZMod m)) then _
    else (0 : ℝ)) = 0
  apply ite_eq_right
  intro hp
  rw [mem_product, mem_powersetCard] at hp
  exact hne hp.1.2

/-- The chosen set of gaps is a uniformly random set of `d` gaps. -/
lemma qRow_marginal (hd : d ≤ m) (B : Finset (ZMod m))
    (hB : B ∈ powersetCard d (univ : Finset (ZMod m))) :
    ∑ p ∈ univ.filter (fun p : Finset (ZMod m) × ZMod m => p.1 = B), (qRow m d hd).p p =
      (((univ : Finset (ZMod m)).card.choose d : ℕ) : ℝ)⁻¹ := by
  unfold qRow
  rw [PDist.uniformOn_sum_filter]
  have h1 : ((powersetCard d (univ : Finset (ZMod m)) ×ˢ (univ : Finset (ZMod m))).filter
      fun p => p.1 = B) = ({B} : Finset (Finset (ZMod m))) ×ˢ (univ : Finset (ZMod m)) := by
    ext p
    simp only [mem_filter, mem_product, mem_univ, and_true, mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      rw [h]
      exact ⟨hB, rfl⟩
  rw [h1, card_product, card_product, card_singleton, one_mul, card_powersetCard]
  have hm0 : ((univ : Finset (ZMod m)).card : ℝ) ≠ 0 := by
    rw [card_univ, ZMod.card]
    exact_mod_cast NeZero.ne m
  have hc0 : (((univ : Finset (ZMod m)).card.choose d : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by rw [card_univ, ZMod.card]; exact hd)).ne'
  rw [Nat.cast_mul]
  field_simp

variable (d) (mark : Finset (ZMod m) × ZMod m → Finset (ZMod m))

/-- "a rotation of the cyclic order of the units, applied to the chosen block and to the chosen
set of gaps, preserves their joint distribution and rotates the marked gaps": the gap `z` is
marked for as many choices as the gap `z + c`. -/
lemma card_filter_mark_translate
    (H2 : ∀ S x c, mark (S.image (· + c), x + c) = (mark (S, x)).image (· + c)) (z c : ZMod m) :
    ((powersetCard d (univ : Finset (ZMod m)) ×ˢ (univ : Finset (ZMod m))).filter
        fun p => z ∈ mark p).card =
      ((powersetCard d (univ : Finset (ZMod m)) ×ˢ (univ : Finset (ZMod m))).filter
        fun p => z + c ∈ mark p).card := by
  apply card_nbij' (fun p => (p.1.image (· + c), p.2 + c))
    (fun p => (p.1.image (· + -c), p.2 + -c))
  · intro p hp
    rw [mem_coe, mem_filter, mem_product, mem_powersetCard] at hp ⊢
    refine ⟨⟨⟨subset_univ _, ?_⟩, mem_univ _⟩, ?_⟩
    · rw [card_image_of_injective _ (add_left_injective c)]
      exact hp.1.1.2
    · rw [H2]
      exact mem_image_of_mem _ hp.2
  · intro p hp
    rw [mem_coe, mem_filter, mem_product, mem_powersetCard] at hp ⊢
    refine ⟨⟨⟨subset_univ _, ?_⟩, mem_univ _⟩, ?_⟩
    · rw [card_image_of_injective _ (add_left_injective (-c))]
      exact hp.1.1.2
    · rw [H2]
      have h1 : z = z + c + -c := by rw [add_neg_cancel_right]
      rw [h1]
      exact mem_image_of_mem _ hp.2
  · intro p _
    refine Prod.ext ?_ ?_
    · show (p.1.image (· + c)).image (· + -c) = p.1
      rw [image_image]
      have h1 : ((fun x : ZMod m => x + -c) ∘ fun x : ZMod m => x + c) = id := by
        funext x
        simp
      rw [h1, image_id]
    · show p.2 + c + -c = p.2
      rw [add_neg_cancel_right]
  · intro p _
    refine Prod.ext ?_ ?_
    · show (p.1.image (· + -c)).image (· + c) = p.1
      rw [image_image]
      have h1 : ((fun x : ZMod m => x + c) ∘ fun x : ZMod m => x + -c) = id := by
        funext x
        simp
      rw [h1, image_id]
    · show p.2 + -c + c = p.2
      rw [neg_add_cancel_right]

lemma mul_card_filter_mark_le (νmax : ℕ) (H1 : ∀ p, p.1.card = d → (mark p).card ≤ νmax)
    (H2 : ∀ S x c, mark (S.image (· + c), x + c) = (mark (S, x)).image (· + c)) (z : ZMod m) :
    m * ((powersetCard d (univ : Finset (ZMod m)) ×ˢ (univ : Finset (ZMod m))).filter
        fun p => z ∈ mark p).card ≤
      νmax * (powersetCard d (univ : Finset (ZMod m)) ×ˢ (univ : Finset (ZMod m))).card := by
  set s := powersetCard d (univ : Finset (ZMod m)) ×ˢ (univ : Finset (ZMod m)) with hs
  have h1 : ∑ z' : ZMod m, (s.filter fun p => z' ∈ mark p).card = ∑ p ∈ s, (mark p).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [← card_filter]
    congr 1
    ext z'
    simp
  have h2 : ∀ z' : ZMod m, (s.filter fun p => z' ∈ mark p).card =
      (s.filter fun p => z ∈ mark p).card := by
    intro z'
    have h3 := card_filter_mark_translate d mark H2 z (z' - z)
    rw [add_sub_cancel] at h3
    exact h3.symm
  rw [sum_congr rfl (fun z' _ => h2 z'), sum_const, card_univ, ZMod.card, smul_eq_mul] at h1
  rw [h1]
  calc ∑ p ∈ s, (mark p).card ≤ ∑ _p ∈ s, νmax :=
        sum_le_sum fun p hp => H1 p (by
          rw [hs, mem_product, mem_powersetCard] at hp
          exact hp.1.2)
    _ = νmax * s.card := by rw [sum_const, smul_eq_mul, mul_comm]

variable {d}

/-- "In each row, every gap is marked with the same probability.  …  As a row has at most `ν_i`
marked gaps, this probability is at most `ν_i/m`". -/
theorem qRow_marked_le (hd : d ≤ m) (νmax : ℕ) (H1 : ∀ p, p.1.card = d → (mark p).card ≤ νmax)
    (H2 : ∀ S x c, mark (S.image (· + c), x + c) = (mark (S, x)).image (· + c)) (z : ZMod m) :
    ∑ p ∈ univ.filter (fun p => z ∈ mark p), (qRow m d hd).p p ≤ (νmax : ℝ) / m := by
  unfold qRow
  rw [PDist.uniformOn_sum_filter]
  have h := mul_card_filter_mark_le d mark νmax H1 H2 z
  have hs : (0 : ℝ) <
      ((powersetCard d (univ : Finset (ZMod m)) ×ˢ (univ : Finset (ZMod m))).card : ℝ) := by
    have h1 : (powersetCard d (univ : Finset (ZMod m)) ×ˢ (univ : Finset (ZMod m))).Nonempty :=
      Finset.Nonempty.product
        (powersetCard_nonempty.2 (by rw [card_univ, ZMod.card]; exact hd)) univ_nonempty
    exact_mod_cast h1.card_pos
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [div_le_div_iff₀ hs hm0]
  have h' : (((powersetCard d (univ : Finset (ZMod m)) ×ˢ (univ : Finset (ZMod m))).filter
      fun p => z ∈ mark p).card * m : ℕ) ≤
      νmax * (powersetCard d (univ : Finset (ZMod m)) ×ˢ (univ : Finset (ZMod m))).card := by
    rw [mul_comm]
    exact h
  exact_mod_cast h'

end Row

/-! ## The choices of all rows -/

variable [NeZero m]

/-- The distributions of the choices of the reserved rows. -/
noncomputable def qRows (d : RRow k J hm C → ℕ) (hd : ∀ i, d i ≤ m) :
    RRow k J hm C → PDist (Finset (ZMod m) × ZMod m) :=
  fun i => qRow m (d i) (hd i)

/-- The gap of the cell with the coordinates `x` of the pool `g` is marked. -/
def MarkedAt (mark : RRow k J hm C → Finset (ZMod m) × ZMod m → Finset (ZMod m))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (g : Pool k J) (x : CellC k hm C m) : Prop :=
  x.2.2 ∈ mark (cellRow g x) (ω (cellRow g x))

/-- The gap of the cell with the coordinates `x` of the pool `g` is one of the chosen gaps of
its row, that is, `t_i(z) = 5J` for this cell `(i, z)`. -/
def ChosenAt (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (g : Pool k J)
    (x : CellC k hm C m) : Prop :=
  x.2.2 ∈ (ω (cellRow g x)).1

instance (mark : RRow k J hm C → Finset (ZMod m) × ZMod m → Finset (ZMod m))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (g : Pool k J) (x : CellC k hm C m) :
    Decidable (MarkedAt mark ω g x) := by
  unfold MarkedAt
  infer_instance

instance (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (g : Pool k J) (x : CellC k hm C m) :
    Decidable (ChosenAt ω g x) := by
  unfold ChosenAt
  infer_instance

/-! ## The two events -/

/-- (M1) for one line of cells along which a coordinate other than `z` varies: "On every other
line, the cells lie in distinct rows, whose choices are independent.  …  (M1) follows from
Lemma 2.4(i)". -/
lemma M1_event (h24i : Lemma_2_4_i) (C₁ : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (k J hm C m : ℕ) [NeZero m] (d : RRow k J hm C → ℕ)
      (hd : ∀ i, d i ≤ m)
      (mark : RRow k J hm C → Finset (ZMod m) × ZMod m → Finset (ZMod m)) (νmax : ℕ),
      (∀ i p, p.1.card = d i → (mark i p).card ≤ νmax) →
      (∀ i S x c, mark i (S.image (· + c), x + c) = (mark i (S, x)).image (· + c)) →
      ∀ (g : Pool k J) (dir : Dir k), dir ≠ Dir.z → ∀ x : CellC k hm C m,
      Real.log n ^ 2 ≤ (dirSize hm C m dir : ℝ) →
      μ (qRows d hd) {ω | (dirSize hm C m dir : ℝ) * νmax / m +
            (dirSize hm C m dir : ℝ) ^ (7 / 8 : ℝ) <
          ((univ.filter fun y : Fin (dirSize hm C m dir) =>
            MarkedAt mark ω g (cellAt dir x y)).card : ℝ)} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-C₁)) := by
  obtain ⟨n₀, hn₀⟩ := coord_events_concentration h24i C₁
  refine ⟨n₀, ?_⟩
  intro n hn k J hm C m _ d hd mark νmax H1 H2 g dir hdir x hN
  have key := hn₀ n hn (RRow k J hm C) (Finset (ZMod m) × ZMod m) (qRows d hd)
    (dirSize hm C m dir) hN (fun y => cellRow g (cellAt dir x y))
    (cellRow_cellAt_injective g hdir x)
    (fun y p => (cellAt dir x y).2.2 ∈ mark (cellRow g (cellAt dir x y)) p)
  refine le_trans (measure_mono ?_) key
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  -- the expected number of marked cells on the line
  have hexp : ∑ y : Fin (dirSize hm C m dir),
      ∑ p ∈ univ.filter (fun p => (cellAt dir x y).2.2 ∈ mark (cellRow g (cellAt dir x y)) p),
        (qRows d hd (cellRow g (cellAt dir x y))).p p ≤
      (dirSize hm C m dir : ℝ) * νmax / m := by
    calc _ ≤ ∑ _y : Fin (dirSize hm C m dir), (νmax : ℝ) / m :=
          sum_le_sum fun y _ => qRow_marked_le (mark _) (hd _) νmax (H1 _) (H2 _) _
      _ = (dirSize hm C m dir : ℝ) * νmax / m := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h1 : (dirSize hm C m dir : ℝ) ^ (7 / 8 : ℝ) <
      ((univ.filter fun y : Fin (dirSize hm C m dir) =>
        MarkedAt mark ω g (cellAt dir x y)).card : ℝ) -
      ∑ y : Fin (dirSize hm C m dir),
        ∑ p ∈ univ.filter (fun p => (cellAt dir x y).2.2 ∈ mark (cellRow g (cellAt dir x y)) p),
          (qRows d hd (cellRow g (cellAt dir x y))).p p := by
    linarith
  exact lt_of_lt_of_le h1 (le_abs_self _)

/-- The tests of (M2): "we apply Lemma 2.4(iii) to the chosen sets of gaps, which is possible by
(5.5).  Each value of the varying coordinate gives a test, which consists of the corresponding
cells of the given lines and requires that all their gaps are chosen if `t = 5J`, and that none
of them is chosen if `t = 2k`.  Distinct values give disjoint sets of cells.  Hence, `Ω(n)`
tests are passed". -/
lemma M2_event (h24iii : Lemma_2_4_iii) (a₀ : ℕ) (ha₀ : 0 < a₀) (γ : ℝ) (hγ : 0 < γ) (P₀ : ℕ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ C₁ : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (k J hm C m : ℕ) [NeZero m]
      (d : RRow k J hm C → ℕ) (hd : ∀ i, d i ≤ m),
      Fintype.card (RRow k J hm C) ≤ n ^ P₀ → Real.log n ^ 2 ≤ (m : ℝ) →
      (∀ i, γ * m ≤ (d i : ℝ) ∧ (d i : ℝ) ≤ (1 - γ) * m) →
      ∀ (g : Pool k J) (dir : Dir k) (pos : Bool) (base : Fin a₀ → CellC k hm C m),
      Real.log n ^ 2 ≤ (dirSize hm C m dir : ℝ) →
      μ (qRows d hd) {ω | ((univ.filter fun y : Fin (dirSize hm C m dir) =>
          ∀ i : Fin a₀, (ChosenAt ω g (cellAt dir (base i) y) ↔ pos = true)).card : ℝ) <
            c₂ * dirSize hm C m dir} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-C₁)) := by
  classical
  obtain ⟨c₂, hc₂, hC⟩ := coord_tests_bound h24iii a₀ ha₀ γ hγ P₀
  refine ⟨c₂, hc₂, ?_⟩
  intro C₁
  obtain ⟨n₀, hn₀⟩ := hC C₁
  refine ⟨n₀, ?_⟩
  intro n hn k J hm C m _ d hd hcard hlogm hdγ g dir pos base hN
  have key := hn₀ n hn (dirSize hm C m dir) hN (RRow k J hm C) (Finset (ZMod m) × ZMod m)
    (ZMod m) (qRows d hd) Prod.fst (fun _ => (univ : Finset (ZMod m))) d hcard
    (fun i => by
      rw [card_univ, ZMod.card]
      exact ⟨hlogm, hdγ i⟩)
    (fun i B hB => qRow_marginal (hd i) B hB)
    (fun y => univ.image fun i : Fin a₀ =>
      (cellRow g (cellAt dir (base i) y), (cellAt dir (base i) y).2.2))
    (fun _ => pos)
    (fun y => by
      refine le_trans card_image_le ?_
      rw [card_univ, Fintype.card_fin])
    (fun y c _ => mem_univ _)
    (fun c => by
      refine le_trans ?_ (Nat.succ_le_of_lt ha₀)
      apply Finset.card_le_one.2
      intro y hy y' hy'
      obtain ⟨i, -, hi⟩ := mem_image.1 ((mem_filter' _).1 hy).2
      obtain ⟨i', -, hi'⟩ := mem_image.1 ((mem_filter' _).1 hy').2
      have h1 : cellRow g (cellAt dir (base i) y) = cellRow g (cellAt dir (base i') y') :=
        (congrArg Prod.fst hi).trans (congrArg Prod.fst hi').symm
      have h2 : (cellAt dir (base i) y).2.2 = (cellAt dir (base i') y').2.2 :=
        (congrArg Prod.snd hi).trans (congrArg Prod.snd hi').symm
      exact cellAt_eq_imp dir (cellRow_gap_injective g h1 h2))
  refine le_trans (measure_mono ?_) key
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_eq_of_lt ?_ hω
  congr 2
  refine filter_congr' _ _ ?_
  intro y _
  cases pos with
  | false =>
    simp only [Bool.false_eq_true, false_and, false_or, true_and, iff_false, forall_mem_image,
      mem_univ, forall_true_left, ChosenAt]
  | true =>
    simp only [true_and, Bool.true_eq_false, false_and, or_false, iff_true, forall_mem_image,
      mem_univ, forall_true_left, ChosenAt]

/-! ## The choices -/

/-- **"We fix choices for which (M1) and (M2) hold."**

For all sufficiently large `n`: if `d_i` satisfies (5.5) for every reserved row `i`, every row
has at most `νmax` marked gaps and the marked gaps are rotated with the choices, then there are
choices `ω i = (S_i, x_i)`, with `|S_i| = d_i`, for the reserved rows such that

* (M1): every line of cells with `N` cells contains at most `N νmax/m + N^{7/8}` cells whose gap
  is marked;
* (M2): for every `t ∈ {2k, 5J}` and every `a₀` lines of cells of the same pool along which the
  same coordinate varies, with `N` cells each, there are at least
  `c₂ N - a₀ (N νmax/m + N^{7/8})` values of this coordinate for which the corresponding cell of
  each of these lines satisfies `t_i(z) = t` and has a gap that is not marked. -/
theorem exists_choices (h24i : Lemma_2_4_i) (h24iii : Lemma_2_4_iii) (k a₀ : ℕ) (ha₀ : 0 < a₀)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (J hm C m : ℕ) [NeZero m],
      J ≤ n → hm ≤ n → C ≤ n ^ 2 → m ≤ n → hm ≤ m →
      Real.log n ^ 2 ≤ (hm : ℝ) → Real.log n ^ 2 ≤ (C : ℝ) →
      ∀ (d : RRow k J hm C → ℕ), (∀ i, γ * m ≤ (d i : ℝ) ∧ (d i : ℝ) ≤ (1 - γ) * m) →
      ∀ (mark : RRow k J hm C → Finset (ZMod m) × ZMod m → Finset (ZMod m)) (νmax : ℕ),
      (∀ i p, p.1.card = d i → (mark i p).card ≤ νmax) →
      (∀ i S x c, mark i (S.image (· + c), x + c) = (mark i (S, x)).image (· + c)) →
      ∃ ω : RRow k J hm C → Finset (ZMod m) × ZMod m,
        (∀ i, (ω i).1.card = d i) ∧
        (∀ (g : Pool k J) (dir : Dir k) (x : CellC k hm C m),
          ((univ.filter fun y : Fin (dirSize hm C m dir) =>
            MarkedAt mark ω g (cellAt dir x y)).card : ℝ) ≤
            (dirSize hm C m dir : ℝ) * νmax / m + (dirSize hm C m dir : ℝ) ^ (7 / 8 : ℝ)) ∧
        (∀ (g : Pool k J) (dir : Dir k) (pos : Bool) (base : Fin a₀ → CellC k hm C m),
          c₂ * dirSize hm C m dir - a₀ * ((dirSize hm C m dir : ℝ) * νmax / m +
              (dirSize hm C m dir : ℝ) ^ (7 / 8 : ℝ)) ≤
            ((univ.filter fun y : Fin (dirSize hm C m dir) => ∀ i : Fin a₀,
              (ChosenAt ω g (cellAt dir (base i) y) ↔ pos = true) ∧
              ¬ MarkedAt mark ω g (cellAt dir (base i) y)).card : ℝ)) := by
  classical
  obtain ⟨c₂, hc₂, hM2⟩ := M2_event h24iii a₀ ha₀ γ hγ (2 * k + 2)
  refine ⟨c₂, hc₂, ?_⟩
  obtain ⟨n₁, hM1⟩ := M1_event h24i ((2 * k + 5 + (k + 3) * a₀ + 1 : ℕ) : ℝ)
  obtain ⟨n₂, hM2'⟩ := hM2 ((2 * k + 5 + (k + 3) * a₀ + 1 : ℕ) : ℝ)
  refine ⟨max (max n₁ n₂) (k + 2), ?_⟩
  intro n hn J hm C m _ hJn hhmn hCn hmn hhm hloghm hlogC d hdγ mark νmax H1 H2
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnk : k + 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hd : ∀ i, d i ≤ m := by
    intro i
    have h1 := (hdγ i).2
    have h2 : (d i : ℝ) ≤ (m : ℝ) := by nlinarith [mul_pos hγ hmR]
    exact_mod_cast h2
  have hlogm : Real.log n ^ 2 ≤ (m : ℝ) := hloghm.trans (by exact_mod_cast hhm)
  have hdirlog : ∀ dir : Dir k, Real.log n ^ 2 ≤ (dirSize hm C m dir : ℝ) := by
    intro dir
    cases dir with
    | b a => exact hloghm
    | c => exact hlogC
    | z => exact hlogm
  -- the numbers of rows, lines and families of lines are bounded by powers of `n`
  have hpow : ∀ {a b : ℕ}, a ≤ b → n ^ a ≤ n ^ b := fun h => Nat.pow_le_pow_right hn0 h
  have hG : Fintype.card (Pool k J) ≤ n ^ k := by
    rw [card_pool]
    exact (Nat.descFactorial_le_pow J (k - 1)).trans
      ((Nat.pow_le_pow_left hJn (k - 1)).trans (hpow (Nat.sub_le k 1)))
  have hD : Fintype.card (Dir k) ≤ n := by
    rw [card_dir]
    omega
  have hB : Fintype.card (BCoord k hm) ≤ n ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.pow_le_pow_left hhmn (k - 2)).trans (hpow (Nat.sub_le k 2))
  have hCell : Fintype.card (CellC k hm C m) ≤ n ^ (k + 3) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    calc Fintype.card (BCoord k hm) * (C * m) ≤ n ^ k * (n ^ 2 * n) :=
          Nat.mul_le_mul hB (Nat.mul_le_mul hCn hmn)
      _ = n ^ (k + 3) := by ring
  have hcardR : Fintype.card (RRow k J hm C) ≤ n ^ (2 * k + 2) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    calc Fintype.card (Pool k J) * (Fintype.card (BCoord k hm) * C) ≤ n ^ k * (n ^ k * n ^ 2) :=
          Nat.mul_le_mul hG (Nat.mul_le_mul hB hCn)
      _ = n ^ (2 * k + 2) := by ring
  -- the bad events
  set δ : ℝ := (n : ℝ) ^ (-((2 * k + 5 + (k + 3) * a₀ + 1 : ℕ) : ℝ)) with hδ
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg hnR.le _
  let A : Pool k J × Dir k × CellC k hm C m →
      Set (FunΩ (RRow k J hm C) (Finset (ZMod m) × ZMod m)) := fun L =>
    {ω | (dirSize hm C m L.2.1 : ℝ) * νmax / m + (dirSize hm C m L.2.1 : ℝ) ^ (7 / 8 : ℝ) <
      ((univ.filter fun y : Fin (dirSize hm C m L.2.1) =>
        MarkedAt mark ω L.1 (cellAt L.2.1 L.2.2 y)).card : ℝ)}
  let Bd : Pool k J × Dir k × Bool × (Fin a₀ → CellC k hm C m) →
      Set (FunΩ (RRow k J hm C) (Finset (ZMod m) × ZMod m)) := fun K =>
    {ω | ((univ.filter fun y : Fin (dirSize hm C m K.2.1) =>
        ∀ i : Fin a₀, (ChosenAt ω K.1 (cellAt K.2.1 (K.2.2.2 i) y) ↔ K.2.2.1 = true)).card : ℝ) <
      c₂ * dirSize hm C m K.2.1}
  set 𝓛 : Finset (Pool k J × Dir k × CellC k hm C m) :=
    univ.filter fun L => L.2.1 ≠ Dir.z with h𝓛
  have hA : ∀ L ∈ 𝓛, μ (qRows d hd) (A L) ≤ ENNReal.ofReal δ := fun L hL =>
    hM1 n hn1 k J hm C m d hd mark νmax H1 H2 L.1 L.2.1 (mem_filter.1 hL).2 L.2.2 (hdirlog _)
  have hBd : ∀ K ∈ (univ : Finset (Pool k J × Dir k × Bool × (Fin a₀ → CellC k hm C m))),
      μ (qRows d hd) (Bd K) ≤ ENNReal.ofReal δ := fun K _ =>
    hM2' n hn2 k J hm C m d hd hcardR hlogm hdγ K.1 K.2.1 K.2.2.1 K.2.2.2 (hdirlog _)
  have hE₀ := μ_support (qRows d hd)
  have hUA := Section4.measure_biUnion_le_mul (μ (qRows d hd)) 𝓛 A δ hA
  have hUB := Section4.measure_biUnion_le_mul (μ (qRows d hd))
    (univ : Finset (Pool k J × Dir k × Bool × (Fin a₀ → CellC k hm C m))) Bd δ hBd
  -- the union bound
  have hc𝓛 : 𝓛.card ≤ n ^ (2 * k + 4) := by
    refine le_trans (card_filter_le _ _) ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_prod]
    calc Fintype.card (Pool k J) * (Fintype.card (Dir k) * Fintype.card (CellC k hm C m))
        ≤ n ^ k * (n * n ^ (k + 3)) := Nat.mul_le_mul hG (Nat.mul_le_mul hD hCell)
      _ = n ^ (2 * k + 4) := by ring
  have hc𝓚 : (univ : Finset (Pool k J × Dir k × Bool × (Fin a₀ → CellC k hm C m))).card ≤
      n ^ (k + 2 + (k + 3) * a₀) := by
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fun, Fintype.card_fin]
    calc Fintype.card (Pool k J) * (Fintype.card (Dir k) *
          (2 * Fintype.card (CellC k hm C m) ^ a₀))
        ≤ n ^ k * (n * (n * (n ^ (k + 3)) ^ a₀)) :=
          Nat.mul_le_mul hG (Nat.mul_le_mul hD (Nat.mul_le_mul (by omega)
            (Nat.pow_le_pow_left hCell a₀)))
      _ = n ^ (k + 2 + (k + 3) * a₀) := by ring
  have hcsum : 𝓛.card +
      (univ : Finset (Pool k J × Dir k × Bool × (Fin a₀ → CellC k hm C m))).card ≤
      n ^ (2 * k + 5 + (k + 3) * a₀) := by
    have h1 : n ^ (2 * k + 4) ≤ n ^ (2 * k + 4 + (k + 3) * a₀) := hpow (by omega)
    have h2 : n ^ (k + 2 + (k + 3) * a₀) ≤ n ^ (2 * k + 4 + (k + 3) * a₀) := hpow (by omega)
    have h3 : n ^ (2 * k + 5 + (k + 3) * a₀) = n * n ^ (2 * k + 4 + (k + 3) * a₀) := by ring
    have h4 : 2 * n ^ (2 * k + 4 + (k + 3) * a₀) ≤ n * n ^ (2 * k + 4 + (k + 3) * a₀) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hreal : ((𝓛.card : ℝ) +
      ((univ : Finset (Pool k J × Dir k × Bool × (Fin a₀ → CellC k hm C m))).card : ℝ)) * δ <
      1 := by
    have h1 : ((𝓛.card : ℝ) +
        ((univ : Finset (Pool k J × Dir k × Bool × (Fin a₀ → CellC k hm C m))).card : ℝ)) ≤
        (n : ℝ) ^ (2 * k + 5 + (k + 3) * a₀) := by exact_mod_cast hcsum
    have h2 : δ = ((n : ℝ) ^ (2 * k + 5 + (k + 3) * a₀ + 1))⁻¹ := by
      rw [hδ, Real.rpow_neg hnR.le, Real.rpow_natCast]
    have h3 : (0 : ℝ) < (n : ℝ) ^ (2 * k + 5 + (k + 3) * a₀) := pow_pos hnR _
    have h4 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    calc ((𝓛.card : ℝ) +
          ((univ : Finset (Pool k J × Dir k × Bool × (Fin a₀ → CellC k hm C m))).card : ℝ)) * δ
        ≤ (n : ℝ) ^ (2 * k + 5 + (k + 3) * a₀) * δ := mul_le_mul_of_nonneg_right h1 hδ0
      _ = 1 / (n : ℝ) := by
          rw [h2, pow_succ]
          field_simp
      _ < 1 := by
          rw [div_lt_one hnR]
          linarith
  have htotal : μ (qRows d hd)
      ({ω | ¬ ∀ i, (qRows d hd i).p (ω i) ≠ 0} ∪ (⋃ L ∈ 𝓛, A L) ∪
        ⋃ K ∈ (univ : Finset (Pool k J × Dir k × Bool × (Fin a₀ → CellC k hm C m))), Bd K) <
      1 := by
    refine lt_of_le_of_lt (le_trans (measure_union_le _ _) (add_le_add
      (le_trans (measure_union_le _ _) (add_le_add (le_of_eq hE₀) hUA)) hUB)) ?_
    rw [zero_add, ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hδ0)
      (mul_nonneg (Nat.cast_nonneg _) hδ0), ← add_mul]
    exact ENNReal.ofReal_lt_one.2 hreal
  obtain ⟨ω, hω⟩ := exists_notMem_of_measure_lt_one _ _ htotal
  have hωE : ∀ i, (qRows d hd i).p (ω i) ≠ 0 := not_not.1 (fun hc => hω (Or.inl (Or.inl hc)))
  have hωA : ∀ L ∈ 𝓛, ω ∉ A L := fun L hL hc =>
    hω (Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨L, hL, hc⟩)))
  have hωB : ∀ K : Pool k J × Dir k × Bool × (Fin a₀ → CellC k hm C m), ω ∉ Bd K := fun K hc =>
    hω (Or.inr (Set.mem_iUnion₂.2 ⟨K, mem_univ K, hc⟩))
  have hcard : ∀ i, (ω i).1.card = d i := fun i => qRow_support (hd i) (hωE i)
  -- (M1)
  have hM1ω : ∀ (g : Pool k J) (dir : Dir k) (x : CellC k hm C m),
      ((univ.filter fun y : Fin (dirSize hm C m dir) =>
        MarkedAt mark ω g (cellAt dir x y)).card : ℝ) ≤
        (dirSize hm C m dir : ℝ) * νmax / m + (dirSize hm C m dir : ℝ) ^ (7 / 8 : ℝ) := by
    intro g dir x
    by_cases hdir : dir = Dir.z
    · -- "a line along which `z` varies lies in a single row, which has at most `ν_i` marked
      -- gaps"
      subst hdir
      have h1 : (univ.filter fun y : Fin (dirSize hm C m (Dir.z : Dir k)) =>
          MarkedAt mark ω g (cellAt Dir.z x y)).card ≤ νmax := by
        refine le_trans ?_ (H1 (cellRow g x) (ω (cellRow g x)) (hcard (cellRow g x)))
        apply card_le_card_of_injOn
          (fun y : Fin (dirSize hm C m (Dir.z : Dir k)) => ((y : ℕ) : ZMod m))
        · intro y hy
          rw [mem_coe, mem_filter] at hy
          rw [mem_coe]
          exact hy.2
        · intro y _ y' _ h
          have hy : (y : ℕ) < m := y.2
          have hy' : (y' : ℕ) < m := y'.2
          exact Fin.ext (natCast_inj_of_lt hy hy' h)
      have h2 : (νmax : ℝ) = (dirSize hm C m (Dir.z : Dir k) : ℝ) * νmax / m := by
        show (νmax : ℝ) = (m : ℝ) * νmax / m
        field_simp
      have h3 : (0 : ℝ) ≤ (dirSize hm C m (Dir.z : Dir k) : ℝ) ^ (7 / 8 : ℝ) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h1' : ((univ.filter fun y : Fin (dirSize hm C m (Dir.z : Dir k)) =>
          MarkedAt mark ω g (cellAt Dir.z x y)).card : ℝ) ≤ (νmax : ℝ) := by exact_mod_cast h1
      linarith
    · exact not_lt.1 (hωA (g, dir, x) (mem_filter.2 ⟨mem_univ _, hdir⟩))
  refine ⟨ω, hcard, hM1ω, ?_⟩
  -- (M2): "`Ω(n)` tests are passed, and, by (M1), only `o(n)` of them involve a marked gap"
  intro g dir pos base
  have h1 : c₂ * dirSize hm C m dir ≤
      ((univ.filter fun y : Fin (dirSize hm C m dir) =>
        ∀ i : Fin a₀, (ChosenAt ω g (cellAt dir (base i) y) ↔ pos = true)).card : ℝ) :=
    not_lt.1 (hωB (g, dir, pos, base))
  have h2 : (univ.filter fun y : Fin (dirSize hm C m dir) =>
      ∀ i : Fin a₀, (ChosenAt ω g (cellAt dir (base i) y) ↔ pos = true)) ⊆
      (univ.filter fun y : Fin (dirSize hm C m dir) => ∀ i : Fin a₀,
        (ChosenAt ω g (cellAt dir (base i) y) ↔ pos = true) ∧
        ¬ MarkedAt mark ω g (cellAt dir (base i) y)) ∪
      (univ : Finset (Fin a₀)).biUnion fun i =>
        univ.filter fun y : Fin (dirSize hm C m dir) =>
          MarkedAt mark ω g (cellAt dir (base i) y) := by
    intro y hy
    rw [mem_filter] at hy
    by_cases hg : ∀ i, ¬ MarkedAt mark ω g (cellAt dir (base i) y)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, fun i => ⟨hy.2 i, hg i⟩⟩)
    · push Not at hg
      obtain ⟨i, hi⟩ := hg
      exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩)
  have h4 := le_trans (card_le_card h2) (le_trans (card_union_le _ _)
    (Nat.add_le_add_left card_biUnion_le _))
  have h5 : ((∑ i : Fin a₀, (univ.filter fun y : Fin (dirSize hm C m dir) =>
      MarkedAt mark ω g (cellAt dir (base i) y)).card : ℕ) : ℝ) ≤
      a₀ * ((dirSize hm C m dir : ℝ) * νmax / m + (dirSize hm C m dir : ℝ) ^ (7 / 8 : ℝ)) := by
    rw [Nat.cast_sum]
    calc _ ≤ ∑ _i : Fin a₀, ((dirSize hm C m dir : ℝ) * νmax / m +
          (dirSize hm C m dir : ℝ) ^ (7 / 8 : ℝ)) :=
          sum_le_sum fun i _ => hM1ω g dir (base i)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h6 : ((univ.filter fun y : Fin (dirSize hm C m dir) =>
      ∀ i : Fin a₀, (ChosenAt ω g (cellAt dir (base i) y) ↔ pos = true)).card : ℝ) ≤
      ((univ.filter fun y : Fin (dirSize hm C m dir) => ∀ i : Fin a₀,
        (ChosenAt ω g (cellAt dir (base i) y) ↔ pos = true) ∧
        ¬ MarkedAt mark ω g (cellAt dir (base i) y)).card : ℝ) +
      ((∑ i : Fin a₀, (univ.filter fun y : Fin (dirSize hm C m dir) =>
        MarkedAt mark ω g (cellAt dir (base i) y)).card : ℕ) : ℝ) := by
    exact_mod_cast h4
  linarith

/-! ## Equation (5.7) -/

/-- "For a slot `σ`, let `m_σ` be the number of reserved rows in which `σ` occurs and its gap is
not marked."  The slot `σ` is the slot of the pool `g` and the type `τ` with the coordinates `z`
and `b_a`, `a ∈ coordPos τ` (see `Section5Grid.lean`). -/
def mslot (mark : RRow k J hm C → Finset (ZMod m) × ZMod m → Finset (ZMod m))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (g : Pool k J) (τ : BType k)
    (b : BCoord k hm) (z : ZMod m) : ℕ :=
  (univ.filter fun r : Row k hm C =>
    (∀ a ∈ coordPos τ, r.1 a = b a) ∧ z ∉ mark (g, r) (ω (g, r))).card

/-- The upper bound of (5.7): `m_σ ≤ C (m/2)^{k-1-j}`. -/
theorem mslot_le (mark : RRow k J hm C → Finset (ZMod m) × ZMod m → Finset (ZMod m))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (g : Pool k J) (τ : BType k)
    (b : BCoord k hm) (z : ZMod m) : mslot mark ω g τ b z ≤ C * hm ^ (k - 1 - τ.j) := by
  rw [← card_slotRows (C := C) τ b]
  apply card_le_card
  intro r hr
  rw [mem_filter] at hr ⊢
  exact ⟨hr.1, hr.2.1⟩

/-- The lower bound of (5.7): "The cells in which a slot with `j` anchors occurs form
`(m/2)^{k-1-j}` lines along which `c` varies, so (M1) gives
`m_σ = C (m/2)^{k-1-j} - o(n^{k-j})`".  Here `Λ` is the bound of (M1) for the lines along which
`c` varies. -/
theorem le_mslot (hC : 0 < C)
    (mark : RRow k J hm C → Finset (ZMod m) × ZMod m → Finset (ZMod m))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (g : Pool k J) (Λ : ℝ)
    (hM1 : ∀ x : CellC k hm C m,
      ((univ.filter fun y : Fin (dirSize hm C m (Dir.c : Dir k)) =>
        MarkedAt mark ω g (cellAt Dir.c x y)).card : ℝ) ≤ Λ)
    (τ : BType k) (b : BCoord k hm) (z : ZMod m) :
    (C : ℝ) * (hm : ℝ) ^ (k - 1 - τ.j) - (hm : ℝ) ^ (k - 1 - τ.j) * Λ ≤
      (mslot mark ω g τ b z : ℝ) := by
  set R₀ : Finset (Row k hm C) := univ.filter fun r => ∀ a ∈ coordPos τ, r.1 a = b a with hR₀
  set B₀ : Finset (BCoord k hm) := univ.filter fun b' => ∀ a ∈ coordPos τ, b' a = b a with hB₀
  -- the rows in which the slot occurs and its gap is marked
  set Mk : Finset (Row k hm C) := R₀.filter fun r => z ∈ mark (g, r) (ω (g, r)) with hMk
  have h1 : R₀.card = mslot mark ω g τ b z + Mk.card := by
    have h2 : mslot mark ω g τ b z = (R₀.filter fun r => ¬ z ∈ mark (g, r) (ω (g, r))).card := by
      unfold mslot
      rw [hR₀, filter_filter]
    rw [h2, hMk, add_comm]
    exact (card_filter_add_card_filter_not _).symm
  have h3 : Mk.card = ∑ β ∈ B₀, (Mk.filter fun r => r.1 = β).card := by
    apply card_eq_sum_card_fiberwise
    intro r hr
    rw [mem_coe, hMk, mem_filter, hR₀, mem_filter] at hr
    rw [mem_coe, hB₀, mem_filter]
    exact ⟨mem_univ _, hr.1.2⟩
  have h4 : ∀ β ∈ B₀, ((Mk.filter fun r => r.1 = β).card : ℝ) ≤ Λ := by
    intro β _
    refine le_trans ?_ (hM1 (β, ⟨0, hC⟩, z))
    have h5 : (Mk.filter fun r => r.1 = β).card ≤
        (univ.filter fun y : Fin (dirSize hm C m (Dir.c : Dir k)) =>
          MarkedAt mark ω g (cellAt Dir.c ((β, ⟨0, hC⟩, z) : CellC k hm C m) y)).card := by
      apply card_le_card_of_injOn
        (fun r : Row k hm C => (r.2 : Fin (dirSize hm C m (Dir.c : Dir k))))
      · intro r hr
        rw [mem_coe, mem_filter, hMk, mem_filter] at hr
        refine mem_coe.2 ((mem_filter' _).2 ⟨mem_univ _, ?_⟩)
        show z ∈ mark (g, (β, r.2)) (ω (g, (β, r.2)))
        have h6 : (β, r.2) = r := Prod.ext hr.2.symm rfl
        rw [h6]
        exact hr.1.2
      · intro r hr r' hr' h
        rw [mem_coe, mem_filter] at hr hr'
        exact Prod.ext (hr.2.trans hr'.2.symm) h
    exact_mod_cast h5
  have h7 : (Mk.card : ℝ) ≤ (hm : ℝ) ^ (k - 1 - τ.j) * Λ := by
    rw [h3, Nat.cast_sum]
    calc ∑ β ∈ B₀, ((Mk.filter fun r => r.1 = β).card : ℝ) ≤ ∑ _β ∈ B₀, Λ := sum_le_sum h4
      _ = (hm : ℝ) ^ (k - 1 - τ.j) * Λ := by
          rw [sum_const, nsmul_eq_mul, hB₀, card_slotCoords, Nat.cast_pow]
  have h8 : (R₀.card : ℝ) = (C : ℝ) * (hm : ℝ) ^ (k - 1 - τ.j) := by
    rw [hR₀, card_slotRows, Nat.cast_mul, Nat.cast_pow]
  have h9 : (R₀.card : ℝ) = (mslot mark ω g τ b z : ℝ) + (Mk.card : ℝ) := by
    exact_mod_cast h1
  linarith

end TCF.Section5
