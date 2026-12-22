/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section5Row.lean`: Section 5 of the paper, "Proof of Lemma 3.2" — Stage 2: the units and
the marked gaps of a reserved row, in terms of the labels.

"We choose a set of `d_i` gaps of row `i` and one block of row `i` uniformly at random …  The
words in the chosen gaps have `5J` letters, the other words have `2k` letters, and we write
`t_i(z)` for the number of letters chosen for the gap `z`.  Beginning with the chosen block, we
go through the units in their cyclic order and distribute them among the remaining cycles in a
fixed order."

Here `β = b_1 + ⋯ + b_{k-2}`, `S` is the chosen set of gaps and `x₀` is the label at which the
chosen block begins.  The `q`-th unit in the cyclic order which begins with the chosen block
consists of the block `unitBlock β x₀ q` and of the word in the gap `unitBlock β x₀ (q + 1)`
after it (`Section5Grid.lean`), so it has `unitLen k J β S x₀ q` vertices.

* `unitsLen_unitLen`: the units have `n_i = m ℓ₁ + d_i (ℓ₂ - ℓ₁)` vertices in total, where
  `ℓ₁ = 3k - 1`, `ℓ₂ = 5J + k - 1` and `d_i = |S|` (equation (5.4));
* `rowUnits_valid`: if `n_i ≤ h_i - ℓ₂ ν_i`, then the units can be distributed
  (`Section5Units.lean`, `Section5Frame.lean`);
* `rowMarked`: the set of the marked gaps of the row, as a function of the two random choices
  `(S, x₀)`; `card_rowMarked_le`: "a row has at most `ν_i` marked gaps";
* `rowMarked_translate`: "a rotation of the cyclic order of the units, applied to the chosen
  block and to the chosen set of gaps, … rotates the marked gaps."
-/
module

public import TightCycleFactors.Section5Grid
public import TightCycleFactors.Section5Frame

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

variable {V : Type*} [DecidableEq V] {k J m : ℕ}

/-- `t_i(z)`: "The words in the chosen gaps have `5J` letters, the other words have `2k`
letters". -/
def tOf (k J : ℕ) (S : Finset (ZMod m)) (z : ZMod m) : ℕ :=
  if z ∈ S then 5 * J else 2 * k

/-- The number of vertices of the `q`-th unit: "A *unit* consists of a block and the word in the
gap after it". -/
def unitLen (k J : ℕ) (β : ZMod m) (S : Finset (ZMod m)) (x₀ : ZMod m) (q : ℕ) : ℕ :=
  k - 1 + tOf k J S (unitBlock β x₀ (q + 1))

lemma unitBlock_translate (β x₀ c : ZMod m) (q : ℕ) :
    unitBlock β (x₀ + c) q = unitBlock β x₀ q + c := by
  unfold unitBlock
  rw [add_right_comm]

/-- The lengths of the units do not change when the chosen block and the chosen set of gaps are
translated by the same element of `Z_m`. -/
lemma unitLen_translate (k J : ℕ) (β : ZMod m) (S : Finset (ZMod m)) (x₀ c : ZMod m) :
    unitLen k J β (S.image (· + c)) (x₀ + c) = unitLen k J β S x₀ := by
  funext q
  unfold unitLen tOf
  rw [unitBlock_translate]
  have h : unitBlock β x₀ (q + 1) + c ∈ S.image (· + c) ↔ unitBlock β x₀ (q + 1) ∈ S := by
    rw [mem_image]
    constructor
    · rintro ⟨z, hz, hzc⟩
      rwa [← add_right_cancel hzc]
    · intro hz
      exact ⟨_, hz, rfl⟩
  by_cases hS : unitBlock β x₀ (q + 1) ∈ S
  · rw [ite_eq_left hS, ite_eq_left (h.2 hS)]
  · rw [ite_eq_right hS, ite_eq_right (fun h' => hS (h.1 h'))]

/-- Equation (5.4): the units of a row have `n_i = m ℓ₁ + d_i (ℓ₂ - ℓ₁)` vertices in total,
where `d_i = |S|` is the number of words with `5J` letters, `ℓ₁ = 3k - 1` and
`ℓ₂ - ℓ₁ = 5J - 2k`. -/
theorem unitsLen_unitLen [NeZero m] {β : ZMod m} (hβ : IsUnit β) (hk : 1 ≤ k)
    (hJ : 2 * k ≤ 5 * J) (S : Finset (ZMod m)) (x₀ : ZMod m) :
    unitsLen (unitLen k J β S x₀) 0 m = m * (3 * k - 1) + S.card * (5 * J - 2 * k) := by
  -- the gaps of the units are all the gaps
  have h1 : unitsLen (unitLen k J β S x₀) 0 m = ∑ z : ZMod m, (k - 1 + tOf k J S z) := by
    unfold unitsLen unitLen
    apply sum_nbij' (fun q => unitBlock β x₀ (0 + q + 1)) (fun z => unitIdx β x₀ (z - β))
    · intro q _
      exact mem_univ _
    · intro z _
      exact mem_range.2 (unitIdx_lt _ _ _)
    · intro q hq
      rw [mem_range] at hq
      rw [zero_add, unitBlock_succ, add_sub_cancel_right, unitIdx_unitBlock hβ x₀ hq]
    · intro z _
      rw [zero_add, unitBlock_succ, unitBlock_unitIdx hβ, sub_add_cancel]
    · intro q _
      rw [zero_add]
  have h2 : ∑ z : ZMod m, tOf k J S z = S.card * (5 * J) + (m - S.card) * (2 * k) := by
    unfold tOf
    rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    congr 2
    · congr 1
      ext z
      simp
    · have h3 : (univ.filter fun z : ZMod m => z ∉ S) = univ \ S := by
        ext z
        simp
      rw [h3, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
  have hS : S.card ≤ m := by
    have := card_le_univ S
    rwa [ZMod.card] at this
  rw [h1, sum_add_distrib, sum_const, card_univ, ZMod.card, smul_eq_mul, h2]
  -- arithmetic
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hS
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hJ
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  have e1 : m - S.card = r := by omega
  have e2 : 5 * J - 2 * (1 + k') = e := by omega
  have e3 : 1 + k' - 1 = k' := by omega
  have e4 : 3 * (1 + k') - 1 = 3 * k' + 2 := by omega
  rw [e1, e2, e3, e4, he]
  have key : ∀ m s r e k' : ℕ, m = s + r →
      m * k' + (s * (2 * (1 + k') + e) + r * (2 * (1 + k'))) = m * (3 * k' + 2) + s * e := by
    intro m s r e k' h
    subst h
    ring
  exact key _ _ _ _ _ hr

/-! ## The units of a row and its marked gaps -/

/-- The data of a row for the distribution of its units: the factor `F` of the row, the set
`SA` of its cycles of length `k+1` which are set aside in Stage 1, and its `m` units. -/
def rowUnits (k J : ℕ) (F : TightCycleFactor k V) (SA : Finset (Fin F.numCycles)) (β : ZMod m)
    (S : Finset (ZMod m)) (x₀ : ZMod m) : UnitData k V :=
  ⟨F, SA, m, unitLen k J β S x₀⟩

/-- The set of the marked gaps of a row, as a function of the two random choices of the row:
the set `p.1` of the gaps whose words have `5J` letters and the block which begins at the label
`p.2`. -/
def rowMarked (J : ℕ) (F : TightCycleFactor k V) (SA : Finset (Fin F.numCycles)) (β : ZMod m)
    (p : Finset (ZMod m) × ZMod m) : Finset (ZMod m) :=
  ((range m).filter fun q => (rowUnits k J F SA β p.1 p.2).D.IsLast q).image
    fun q => unitBlock β p.2 (q + 1)

/-- "a rotation of the cyclic order of the units, applied to the chosen block and to the chosen
set of gaps, … rotates the marked gaps": if the chosen block and the chosen set of gaps are
translated by `c`, then so is the set of the marked gaps. -/
theorem rowMarked_translate (J : ℕ) (F : TightCycleFactor k V) (SA : Finset (Fin F.numCycles))
    (β : ZMod m) (S : Finset (ZMod m)) (x₀ c : ZMod m) :
    rowMarked J F SA β (S.image (· + c), x₀ + c) = (rowMarked J F SA β (S, x₀)).image (· + c) := by
  unfold rowMarked rowUnits
  rw [image_image]
  simp only [unitLen_translate]
  apply image_congr
  intro q _
  exact unitBlock_translate β x₀ c (q + 1)

/-- The number of the cycles of `F` which are not set aside: the number `ν_i` of the remaining
cycles. -/
def numRemaining (F : TightCycleFactor k V) (SA : Finset (Fin F.numCycles)) : ℕ :=
  (univ.filter fun ρ : Fin F.numCycles => ρ ∉ SA).card

/-- The number of vertices of the remaining cycles: `h_i`. -/
def vertsRemaining (F : TightCycleFactor k V) (SA : Finset (Fin F.numCycles)) : ℕ :=
  ∑ ρ ∈ univ.filter (fun ρ : Fin F.numCycles => ρ ∉ SA), F.len ρ

lemma card_cap_ne_zero_le (R : UnitData k V) :
    ((range R.F.numCycles).filter fun j => R.cap j ≠ 0).card ≤ numRemaining R.F R.SA := by
  unfold numRemaining
  rw [card_filter, card_filter, ← Fin.sum_univ_eq_sum_range (fun j => if R.cap j ≠ 0 then 1 else 0)]
  apply sum_le_sum
  intro ρ _
  by_cases h : R.cap ρ ≠ 0
  · rw [ite_eq_left h, ite_eq_left (R.cap_eq_len h).1]
  · rw [ite_eq_right h]
    exact Nat.zero_le _

/-- The units of a row can be distributed among its remaining cycles if
`n_i ≤ h_i - ℓ₂ ν_i` (equation (5.4)), where `ℓ₂ = 5J + k - 1`. -/
theorem rowUnits_valid [NeZero m] {β : ZMod m} (hβ : IsUnit β) (hk : 1 ≤ k)
    (hJ : 2 * k ≤ 5 * J) (F : TightCycleFactor k V) (SA : Finset (Fin F.numCycles))
    (S : Finset (ZMod m)) (x₀ : ZMod m)
    (hfit : m * (3 * k - 1) + S.card * (5 * J - 2 * k) + (5 * J + k - 1) * numRemaining F SA ≤
      vertsRemaining F SA) :
    (rowUnits k J F SA β S x₀).D.Valid (5 * J + k - 1) where
  u_pos := by
    intro q
    show 0 < k - 1 + tOf k J S (unitBlock β x₀ (q + 1))
    unfold tOf
    split_ifs <;> omega
  u_le := by
    intro q
    show k - 1 + tOf k J S (unitBlock β x₀ (q + 1)) ≤ 5 * J + k - 1
    unfold tOf
    split_ifs <;> omega
  fit := by
    have h1 : unitsLen (unitLen k J β S x₀) 0 m = m * (3 * k - 1) + S.card * (5 * J - 2 * k) :=
      unitsLen_unitLen hβ hk hJ S x₀
    have h2 := card_cap_ne_zero_le (rowUnits k J F SA β S x₀)
    have h3 := (rowUnits k J F SA β S x₀).sum_cap
    have h4 := Nat.mul_le_mul_left (5 * J + k - 1) h2
    show unitsLen (unitLen k J β S x₀) 0 m + (5 * J + k - 1) *
        ((range F.numCycles).filter fun j => (rowUnits k J F SA β S x₀).cap j ≠ 0).card ≤
      ∑ j ∈ range F.numCycles, (rowUnits k J F SA β S x₀).cap j
    unfold vertsRemaining at hfit
    rw [h1]
    have h5 : ∑ j ∈ range F.numCycles, (rowUnits k J F SA β S x₀).cap j =
        ∑ ρ ∈ univ.filter (fun ρ : Fin F.numCycles => ρ ∉ SA), F.len ρ := h3
    have h6 : (5 * J + k - 1) *
        ((range F.numCycles).filter fun j => (rowUnits k J F SA β S x₀).cap j ≠ 0).card ≤
        (5 * J + k - 1) * numRemaining F SA := h4
    omega

/-- "a row has at most `ν_i` marked gaps". -/
theorem card_rowMarked_le {ℓ : ℕ} (J : ℕ) (F : TightCycleFactor k V)
    (SA : Finset (Fin F.numCycles)) (β : ZMod m) (p : Finset (ZMod m) × ZMod m)
    (hvalid : (rowUnits k J F SA β p.1 p.2).D.Valid ℓ) :
    (rowMarked J F SA β p).card ≤ numRemaining F SA := by
  unfold rowMarked
  exact le_trans card_image_le
    (le_trans (Distr.card_isLast_le hvalid) (card_cap_ne_zero_le _))

end TCF.Section5
