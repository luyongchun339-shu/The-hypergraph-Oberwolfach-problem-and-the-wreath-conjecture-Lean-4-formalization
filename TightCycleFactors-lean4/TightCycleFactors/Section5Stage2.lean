/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section5Stage2.lean`: Section 5 of the paper, "Proof of Lemma 3.2" — the result of
Stage 2.

The theorem `stage2` collects what Stage 2 provides for the later stages.  It is stated for the
reserved rows only, which are identified with the pairs `(g, r)` (Stage 1): `F i` is the factor
of the reserved row `i`, and `SA i` is the set of its cycles of length `k+1` which are set
aside.  The hypotheses are the conclusions of Stage 1 (`Section5Setup.lean`):

* `m = 2^e = 2 hm`, `2Jm ≤ n < 4Jm` ("let `m` be the largest power of two with `m ≤ n/(2J)`");
* `C = Θ(n)` — only `log² n ≤ C ≤ n²` is used here;
* `h_i ≥ ηn` (equation (5.1)) and `ν_i ≤ νmax` with `2 ℓ₂ νmax ≤ ηn` ("`ν_i = o(n)`");
* `J ≥ 6k/η` ("`J` … sufficiently large in terms of `k` and `η`").

For all sufficiently large `n`, there are choices `ω i = (S_i, x_i)` — the set of the gaps of
the row `i` whose words have `5J` letters, and the label at which the chosen block of the row
begins — with the following properties.

1. `|S_i| = d_i`, where `d_i` is defined by (5.4), and `γ m ≤ d_i ≤ (1 - γ) m` with `γ = η/20`
   (equation (5.5)).
2. "All `m` units are distributed": the distribution of the units of every row is valid.  By
   the results of `Section5Units.lean` and `Section5Frame.lean`, this means that "The blocks and
   words of the sequence then form a tight cycle of the required length" (`UnitData.edges_eq`)
   and that "the marked gaps of a row end at the same blocks as before" (`Distr.next_bijOn`).
3. The exceptional pieces of every row "have at most `5Jν_i + h_i - n_i = o(n)` vertices in
   total"; by (5.6), this is at most `(10J + k - 1) ν_i + 5J - 2k`.
4. (M1) and (M2) hold (see `Section5Choices.lean` for their explicit form).
-/
module

public import TightCycleFactors.Section5Choices
public import TightCycleFactors.Section5Setup
public import TightCycleFactors.Section4Params

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

open FinProb

variable {V : Type*} [DecidableEq V] {k J hm C m : ℕ}

/-- The data of the reserved row `i = (g, (b_1, …, b_{k-2}, c))` for the choices `p = (S, x₀)`:
its factor, the cycles which are set aside, and its `m` units in the cyclic order of the blocks
(which is given by `β = b_1 + ⋯ + b_{k-2}`), beginning with the block `x₀`. -/
def rowData (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)) (i : RRow k J hm C)
    (p : Finset (ZMod m) × ZMod m) : UnitData k V :=
  rowUnits k J (F i) (SA i) (bsum m i.2.1) p.1 p.2

/-- The sets of the marked gaps of the reserved rows, as functions of the choices. -/
def markOf (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)) :
    RRow k J hm C → Finset (ZMod m) × ZMod m → Finset (ZMod m) :=
  fun i p => rowMarked J (F i) (SA i) (bsum m i.2.1) p

lemma vertsRemaining_le [Fintype V] (F : TightCycleFactor k V) (SA : Finset (Fin F.numCycles)) :
    vertsRemaining F SA ≤ Fintype.card V := by
  rw [← F.sum_len]
  unfold vertsRemaining
  exact sum_le_sum_of_subset (filter_subset _ _)

/-- The exceptional pieces of a row "have at most `5Jν_i + h_i - n_i` … vertices in total". -/
theorem card_excVerts_rowUnits_le [Nonempty V] [NeZero m] {β : ZMod m} (hβ : IsUnit β)
    (hk : 1 ≤ k) (hJ : 2 * k ≤ 5 * J) (F : TightCycleFactor k V)
    (SA : Finset (Fin F.numCycles)) (S : Finset (ZMod m)) (x₀ : ZMod m) {ℓ : ℕ}
    (hvalid : (rowUnits k J F SA β S x₀).D.Valid ℓ) :
    (rowUnits k J F SA β S x₀).excVerts.card + (m * (3 * k - 1) + S.card * (5 * J - 2 * k)) ≤
      vertsRemaining F SA + 5 * J * numRemaining F SA := by
  have h1 := (rowUnits k J F SA β S x₀).card_excVerts_add_le hvalid (fun q => by
    show k - 1 ≤ k - 1 + tOf k J S (unitBlock β x₀ (q + 1))
    omega)
  have h2 : unitsLen (rowUnits k J F SA β S x₀).u 0 (rowUnits k J F SA β S x₀).M =
      m * (3 * k - 1) + S.card * (5 * J - 2 * k) := unitsLen_unitLen hβ hk hJ S x₀
  have h3 : ∑ q ∈ (range (rowUnits k J F SA β S x₀).M).filter
      (fun q => (rowUnits k J F SA β S x₀).D.IsLast q),
      ((rowUnits k J F SA β S x₀).u q - (k - 1)) ≤ 5 * J * numRemaining F SA := by
    calc _ ≤ ∑ _q ∈ (range (rowUnits k J F SA β S x₀).M).filter
          (fun q => (rowUnits k J F SA β S x₀).D.IsLast q), 5 * J := by
          apply sum_le_sum
          intro q _
          show k - 1 + tOf k J S (unitBlock β x₀ (q + 1)) - (k - 1) ≤ 5 * J
          unfold tOf
          split_ifs <;> omega
      _ = ((range (rowUnits k J F SA β S x₀).M).filter
          (fun q => (rowUnits k J F SA β S x₀).D.IsLast q)).card * (5 * J) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ numRemaining F SA * (5 * J) :=
          Nat.mul_le_mul_right _
            (le_trans (Distr.card_isLast_le hvalid) (card_cap_ne_zero_le _))
      _ = 5 * J * numRemaining F SA := mul_comm _ _
  rw [h2] at h1
  have h4 : ∑ ρ ∈ univ.filter
      (fun ρ : Fin (rowUnits k J F SA β S x₀).F.numCycles => ρ ∉ (rowUnits k J F SA β S x₀).SA),
      (rowUnits k J F SA β S x₀).F.len ρ = vertsRemaining F SA := rfl
  rw [h4] at h1
  omega

/-- **The result of Stage 2** (see the header of this file). -/
theorem stage2 (h24i : Lemma_2_4_i) (h24iii : Lemma_2_4_iii) (k : ℕ) (hk : 3 ≤ k) (η : ℝ)
    (hη : 0 < η) (J : ℕ) (hJ : 6 * (k : ℝ) ≤ η * (J : ℝ)) (a₀ : ℕ) (ha₀ : 0 < a₀) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₀ : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V], n₀ ≤ Fintype.card V →
      ∀ (e hm C m : ℕ) [NeZero m], m = 2 ^ e → m = 2 * hm →
      2 * J * m ≤ Fintype.card V → Fintype.card V < 4 * J * m →
      Real.log (Fintype.card V) ^ 2 ≤ (C : ℝ) → C ≤ Fintype.card V ^ 2 →
      ∀ (F : RRow k J hm C → TightCycleFactor k V)
        (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)) (νmax : ℕ),
      (∀ i, η * (Fintype.card V : ℝ) ≤ (vertsRemaining (F i) (SA i) : ℝ)) →
      (∀ i, numRemaining (F i) (SA i) ≤ νmax) →
      2 * ((5 * J + k - 1 : ℕ) : ℝ) * (νmax : ℝ) ≤ η * (Fintype.card V : ℝ) →
      ∃ ω : RRow k J hm C → Finset (ZMod m) × ZMod m,
        (∀ i, (ω i).1.card =
          dOf k J m (vertsRemaining (F i) (SA i)) (numRemaining (F i) (SA i))) ∧
        (∀ i, η / 20 * (m : ℝ) ≤ ((ω i).1.card : ℝ) ∧
          ((ω i).1.card : ℝ) ≤ (1 - η / 20) * (m : ℝ)) ∧
        (∀ i, (rowData F SA i (ω i)).D.Valid (5 * J + k - 1)) ∧
        (∀ i, (rowData F SA i (ω i)).excVerts.card ≤
          (10 * J + k - 1) * numRemaining (F i) (SA i) + (5 * J - 2 * k)) ∧
        (∀ (g : Pool k J) (dir : Dir k) (x : CellC k hm C m),
          ((univ.filter fun y : Fin (dirSize hm C m dir) =>
            MarkedAt (markOf F SA) ω g (cellAt dir x y)).card : ℝ) ≤
            (dirSize hm C m dir : ℝ) * νmax / m + (dirSize hm C m dir : ℝ) ^ (7 / 8 : ℝ)) ∧
        (∀ (g : Pool k J) (dir : Dir k) (pos : Bool) (base : Fin a₀ → CellC k hm C m),
          c₂ * dirSize hm C m dir - a₀ * ((dirSize hm C m dir : ℝ) * νmax / m +
              (dirSize hm C m dir : ℝ) ^ (7 / 8 : ℝ)) ≤
            ((univ.filter fun y : Fin (dirSize hm C m dir) => ∀ i : Fin a₀,
              (ChosenAt ω g (cellAt dir (base i) y) ↔ pos = true) ∧
              ¬ MarkedAt (markOf F SA) ω g (cellAt dir (base i) y)).card : ℝ)) := by
  have hJpos : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hJ
      have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    · exact h0
  have hJR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJpos
  obtain ⟨c₂, hc₂, n₁, hch⟩ := exists_choices h24i h24iii k a₀ ha₀ (η / 20) (by positivity)
  obtain ⟨n₂, hev⟩ := Section4.eventually_params (1 / (8 * (J : ℝ))) (by positivity)
    ⌈80 * (J : ℝ) / η⌉₊ 0
  refine ⟨c₂, hc₂, max n₁ n₂, ?_⟩
  intro V _ _ _ hn e hm C m _ hpow hm2 h1 h2 hlogC hCn F SA νmax hh hν hνmax
  have hn1 : n₁ ≤ Fintype.card V := le_trans (le_max_left _ _) hn
  have hn2 : n₂ ≤ Fintype.card V := le_trans (le_max_right _ _) hn
  obtain ⟨hN1, -, hlog⟩ := hev (Fintype.card V) hn2
  have h80 : 80 * (J : ℝ) / η ≤ (Fintype.card V : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hN1)
  -- equations (5.4)–(5.6) for every reserved row
  have hdb : ∀ i : RRow k J hm C, 2 * k < 5 * J ∧
      m * (3 * k - 1) + (5 * J + k - 1) * numRemaining (F i) (SA i) ≤
        vertsRemaining (F i) (SA i) ∧
      η / 20 * (m : ℝ) ≤
        (dOf k J m (vertsRemaining (F i) (SA i)) (numRemaining (F i) (SA i)) : ℝ) ∧
      (dOf k J m (vertsRemaining (F i) (SA i)) (numRemaining (F i) (SA i)) : ℝ) ≤
        (1 - η / 20) * (m : ℝ) := by
    intro i
    refine dOf_bounds hk hη hJ h80 h1 h2 (hh i) (vertsRemaining_le _ _) ?_
    have h3 : (numRemaining (F i) (SA i) : ℝ) ≤ (νmax : ℝ) := by exact_mod_cast hν i
    exact le_trans (mul_le_mul_of_nonneg_left h3 (by positivity)) hνmax
  -- the distribution of the units is valid whenever `d_i` gaps are chosen
  have hvalid : ∀ (i : RRow k J hm C) (p : Finset (ZMod m) × ZMod m),
      p.1.card = dOf k J m (vertsRemaining (F i) (SA i)) (numRemaining (F i) (SA i)) →
      (rowData F SA i p).D.Valid (5 * J + k - 1) := by
    intro i p hp
    obtain ⟨h5J, hfit, -, -⟩ := hdb i
    have hs := (dOf_spec h5J hfit).1
    exact rowUnits_valid (isUnit_bsum hk hpow i.2.1) (by omega) (by omega) (F i) (SA i) p.1 p.2
      (by rw [hp]; exact hs)
  -- the two properties of the marked gaps which are used for (M1)
  have H1 : ∀ (i : RRow k J hm C) (p : Finset (ZMod m) × ZMod m),
      p.1.card = dOf k J m (vertsRemaining (F i) (SA i)) (numRemaining (F i) (SA i)) →
      (markOf F SA i p).card ≤ νmax := fun i p hp =>
    le_trans (card_rowMarked_le J (F i) (SA i) (bsum m i.2.1) p (hvalid i p hp)) (hν i)
  have H2 : ∀ (i : RRow k J hm C) (S : Finset (ZMod m)) (x c : ZMod m),
      markOf F SA i (S.image (· + c), x + c) = (markOf F SA i (S, x)).image (· + c) :=
    fun i S x c => rowMarked_translate J (F i) (SA i) (bsum m i.2.1) S x c
  -- the sizes of the parameters
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hJm : J ≤ J * m := Nat.le_mul_of_pos_right J hmpos
  have hmJ : m ≤ J * m := Nat.le_mul_of_pos_left m hJpos
  have h1' : 2 * J * m = 2 * (J * m) := by ring
  have hJn : J ≤ Fintype.card V := by omega
  have hmn : m ≤ Fintype.card V := by omega
  have hhmm : hm ≤ m := by omega
  have hhmn : hm ≤ Fintype.card V := le_trans hhmm hmn
  have hloghm : Real.log (Fintype.card V) ^ 2 ≤ (hm : ℝ) := by
    have h3 : Fintype.card V < 8 * J * hm := by
      calc Fintype.card V < 4 * J * m := h2
        _ = 8 * J * hm := by rw [hm2]; ring
    have h4 : (Fintype.card V : ℝ) < 8 * (J : ℝ) * (hm : ℝ) := by exact_mod_cast h3
    have h5 : 1 / (8 * (J : ℝ)) * (Fintype.card V : ℝ) < (hm : ℝ) := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨ω, hωcard, hωM1, hωM2⟩ := hch (Fintype.card V) hn1 J hm C m hJn hhmn hCn hmn hhmm
    hloghm hlogC
    (fun i => dOf k J m (vertsRemaining (F i) (SA i)) (numRemaining (F i) (SA i)))
    (fun i => ⟨(hdb i).2.2.1, (hdb i).2.2.2⟩) (markOf F SA) νmax H1 H2
  refine ⟨ω, hωcard, ?_, ?_, ?_, hωM1, hωM2⟩
  · intro i
    rw [hωcard i]
    exact ⟨(hdb i).2.2.1, (hdb i).2.2.2⟩
  · intro i
    exact hvalid i (ω i) (hωcard i)
  · -- the exceptional pieces
    intro i
    obtain ⟨h5J, hfit, -, -⟩ := hdb i
    obtain ⟨-, hs2⟩ := dOf_spec h5J hfit
    have h3 := card_excVerts_rowUnits_le (isUnit_bsum hk hpow i.2.1) (by omega) (by omega)
      (F i) (SA i) (ω i).1 (ω i).2 (hvalid i (ω i) (hωcard i))
    rw [hωcard i] at h3
    have h4 : (10 * J + k - 1) * numRemaining (F i) (SA i) =
        5 * J * numRemaining (F i) (SA i) + (5 * J + k - 1) * numRemaining (F i) (SA i) := by
      have h5 : 10 * J + k - 1 = 5 * J + (5 * J + k - 1) := by omega
      rw [h5, add_mul]
    have h6 : (dOf k J m (vertsRemaining (F i) (SA i)) (numRemaining (F i) (SA i)) + 1) *
        (5 * J - 2 * k) =
        dOf k J m (vertsRemaining (F i) (SA i)) (numRemaining (F i) (SA i)) * (5 * J - 2 * k) +
          (5 * J - 2 * k) := by ring
    show (rowUnits k J (F i) (SA i) (bsum m i.2.1) (ω i).1 (ω i).2).excVerts.card ≤ _
    rw [h4]
    rw [h6] at hs2
    omega

end TCF.Section5
