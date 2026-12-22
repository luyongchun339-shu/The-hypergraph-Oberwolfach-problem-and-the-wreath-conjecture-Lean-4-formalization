/-
Section 5, Stage 5 of Fan and Lu. The greedy family bound for simultaneous
tests and the counting estimate for mapping a petal into a forbidden edge.
-/
module

public import TightCycleFactors.Greedy
public import TightCycleFactors.Lemmas
public import TightCycleFactors.FinProb
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

set_option linter.unusedSectionVars false
open Finset
open scoped Classical

namespace TCF.Section5.Sparse
open Greedy

variable {V : Type} [Fintype V] [DecidableEq V] {N k : ℕ}

/-- A simultaneous, existential form of the greedy lemma for polynomially
many families. The chosen trajectory has positive probability. -/
lemma greedy_many (hk : 1 ≤ k) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (N : ℕ) (S : List V → Finset V),
      (∀ l, l.length < N → n ≤ 3 * (S l).card) →
    ∀ (I : Type) [Fintype I] (J : I → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
      (E : (i : I) → J i → GEvent N V),
      Fintype.card I ≤ n^D →
      (∀ i j, (E i j).vars.card ≤ k) →
      (∀ i v, (univ.filter fun j => v ∈ (E i j).vars).card ≤ k) →
      (∀ i, (∑ j, ((E i j).asg.card : ℝ) * (3 / (n : ℝ)) ^ (E i j).vars.card) ≤ δ * n) →
      ∃ x : Fin N → V, 0 < seqProb S x ∧
        ∀ i, ((univ.filter fun j => (E i j).Occurs x).card : ℝ) < ε * n := by
  let C := ((D+1:ℕ):ℝ)
  obtain ⟨δ, hδ, n₀, h⟩ := lemma_2_5 k hk ε hε C
  refine ⟨δ, hδ, max 2 n₀, ?_⟩
  intro n hn V _ _ N S hs I _ J _ _ E hi hd hinv hw
  have hn' : 1 < (n:ℝ) := by exact_mod_cast ((le_max_left _ _).trans hn : 2 ≤ n)
  have hnp : 0 < (n:ℝ) := by linarith
  have hS : ∀ l, l.length < N → (S l).Nonempty := by
    intro l hl
    have := hs l hl
    exact card_pos.mp (by omega)
  let w (i : I) (x : Fin N → V) := if ε * n ≤
      ((univ.filter fun j => (E i j).Occurs x).card : ℝ) then seqProb S x else 0
  have hb : (∑ x, ∑ i, w i x) < 1 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : I, (n:ℝ)^(-C) := sum_le_sum fun i _ =>
        h n ((le_max_right _ _).trans hn) V N S hs (J i) (E i) (hd i) (hinv i) (hw i)
      _ ≤ (n:ℝ)^D * (n:ℝ)^(-C) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
      _ < _ := by
        unfold C
        rw [Real.rpow_neg hnp.le, Real.rpow_natCast, pow_succ, ← div_eq_mul_inv,
          div_lt_iff₀ (by positivity), one_mul]
        exact lt_mul_of_one_lt_right (by positivity) hn'
  have hw' (i : I) (x : Fin N → V) : 0 ≤ w i x := by
    unfold w
    split
    · exact seqProb_nonneg _ _
    · exact le_rfl
  by_contra hno
  apply hb.not_ge
  rw [← sum_seqProb S hS]
  apply sum_le_sum
  intro x _
  by_cases hx : 0 < seqProb S x
  · have hex : ∃ i, ε * n ≤ ((univ.filter fun j => (E i j).Occurs x).card : ℝ) := by
      by_contra hh
      exact hno ⟨x, hx, fun i => lt_of_not_ge fun he => hh ⟨i, he⟩⟩
    obtain ⟨i, hi⟩ := hex
    apply le_trans _ (single_le_sum (f := fun j => w j x) (fun j _ => hw' j x) (mem_univ i))
    exact le_of_eq (ite_eq_left hi).symm
  · exact (not_lt.mp hx).trans (sum_nonneg (fun i _ => hw' i x))

def available (l : List V) := univ \ l.toFinset

lemma available_size (hN : 2*N ≤ Fintype.card V) (l : List V) (hl : l.length < N) :
    Fintype.card V ≤ 3 * (available l).card := by
  unfold available
  rw [card_sdiff_of_subset (subset_univ _), card_univ]
  have := l.toFinset_card_le
  omega

lemma injective_of_positive {x : Fin N → V} (hx : 0 < seqProb available x) :
    Function.Injective x := by
  have h (i j : Fin N) (hij : i < j) : x i ≠ x j := by
    intro he
    have hm : x j ∈ ((List.ofFn x).take j.val).toFinset := by
      rw [List.mem_toFinset, List.mem_take_iff_getElem]
      refine ⟨i.val, lt_min hij (by simp), ?_⟩
      rw [List.getElem_ofFn]
      exact he
    have hz : stepProb (available ((List.ofFn x).take j.val)) (x j) = 0 :=
      ite_eq_right (fun h' => (mem_sdiff.mp h').2 hm)
    exact hx.ne' (prod_eq_zero (mem_univ j) hz)
  intro i j he
  exact le_antisymm (le_of_not_gt fun hj => h j i hj he.symm) (le_of_not_gt fun hi => h i j hi he)

/-- Only the image of the core is fixed in the event. Assignments with
repetitions do not need to be excluded separately. -/
def petalEvent (B : Finset (Finset V)) (C : Finset V) (P : Finset (Fin N)) : GEvent N V where
  vars := P
  asg := univ.filter fun x : ↥P → V => C ∪ univ.image x ∈ B

/-- After fixing all but one value, the last value has at most
`Δ_{k-1}(B)` choices. -/
lemma event_card {B : Finset (Finset V)} (hB : IsKGraph k B)
    {C : Finset V} {P : Finset (Fin N)} (hp : P.Nonempty) (hcard : C.card + P.card = k) :
    (petalEvent B C P).asg.card ≤
      Fintype.card V ^ (P.card - 1) * maxCodegree k B := by
  obtain ⟨i, hi⟩ := hp
  let a : ↥P := ⟨i, hi⟩
  let A := (univ : Finset (↥P)).erase a
  let F := fun (x : ↥P → V) (j : ↥A) => x j
  have hA : A.card = P.card - 1 := by
    rw [show A = _ from rfl, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe]
  let Z : Finset (↥P → V) := (petalEvent B C P).asg
  have hcard' (y : ↥A → V) : (Z.filter fun x => F x = y).card ≤ maxCodegree k B := by
    let S := C ∪ univ.image y
    have hs : S.card ≤ k-1 := by
      have h1 : (univ.image y).card ≤ P.card-1 := card_image_le.trans
        (by rw [card_univ, Fintype.card_coe, hA])
      have h2 := card_union_le C (univ.image y)
      have h3 := card_pos.mpr (show P.Nonempty from ⟨i, hi⟩)
      unfold S
      omega
    have he (x : ↥P → V) (hx : F x = y) : C ∪ univ.image x = insert (x a) S := by
      have he' : univ.image y = A.image x := by
        subst y
        ext v
        simp [F]
      unfold S
      rw [he', show A = _ from rfl, ← union_insert, ← image_insert, insert_erase (mem_univ _)]
    let Z' := Z.filter fun x => F x = y
    by_cases hz : Z'.Nonempty
    case neg =>
      change Z'.card ≤ _
      rw [not_nonempty_iff_eq_empty.mp hz, card_empty]
      exact Nat.zero_le _
    have hx (x) (h : x ∈ Z') : insert (x a) S ∈ B := by
      rw [← he _ (mem_filter.mp h).2]
      exact ((FinProb.mem_filter' _).mp (mem_filter.mp h).1).2
    obtain ⟨x₀, hx₀⟩ := hz
    have hk := hB _ (hx x₀ hx₀)
    have h' := card_insert_le (x₀ a) S
    have heq : S.card = k-1 := by omega
    have hn (x) (h : x ∈ Z') : x a ∉ S := by
      intro hm
      have := hB _ (hx x h)
      rw [insert_eq_of_mem hm] at this
      have := card_pos.mpr (show P.Nonempty from ⟨i, hi⟩)
      omega
    apply le_trans _ (degree_le_maxCodegree B heq)
    apply card_le_card_of_injOn (fun x => insert (x a) S)
    · exact fun x h => mem_filter.mpr ⟨hx x h, subset_insert _ _⟩
    · intro x h z h' heq
      change insert (x a) S = insert (z a) S at heq
      funext j
      by_cases hj : j = a
      · subst j
        have hm := mem_insert_self (x a) S
        rw [heq] at hm
        exact (mem_insert.mp hm).resolve_right (hn x h)
      · have hF := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
        exact congrFun hF (⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩⟩ : ↥A)
  change Z.card ≤ _
  rw [card_eq_sum_card_fiberwise (s := Z) (t := univ) (f := F) (fun _ _ => mem_univ _)]
  apply le_trans (sum_le_sum (fun y _ => hcard' y))
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, hA, smul_eq_mul]


lemma event_weight {B : Finset (Finset V)} (hB : IsKGraph k B)
    (hn : 0 < Fintype.card V)
    {C : Finset V} {P : Finset (Fin N)} (hp : P.Nonempty) (hcard : C.card + P.card = k) :
    ((petalEvent B C P).asg.card : ℝ) * (3 / (Fintype.card V : ℝ)) ^ (petalEvent B C P).vars.card ≤
      3^k * (maxCodegree k B : ℝ) / Fintype.card V := by
  let n := Fintype.card V
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : ((petalEvent B C P).asg.card : ℝ) ≤
      (n:ℝ) ^ (P.card-1) * maxCodegree k B := by exact_mod_cast event_card hB hp hcard
  change _ * (3 / (n:ℝ)) ^ P.card ≤ _
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (3 / (n:ℝ)) ^ P.card))
  have hd := card_pos.mpr hp
  calc
    _ = 3 ^ P.card * (maxCodegree k B : ℝ) / n := by
        rw [div_pow, show (n:ℝ)^P.card = (n:ℝ)^(P.card-1)*n from
          (by rw [← pow_succ, Nat.sub_add_cancel hd])]
        field_simp
    _ ≤ _ := by
        change _ ≤ _ / (n : ℝ)
        gcongr <;> first | omega | norm_num

end TCF.Section5.Sparse
