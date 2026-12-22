/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Greedy.lean`: Lemma 2.5 (Random greedy choice) of Section 2, with its proof.

## The setting

"Suppose that values are assigned to finitely many variables one at a time, where the value of
each variable is chosen uniformly at random from a set of at least `n/3` values, which may
depend on the values assigned before."

* The variables are `0, 1, …, N-1` (elements of `Fin N`), and they receive their values in this
  order.  The values are elements of a finite type `α`.
* The process is given by a function `S : List α → Finset α`: if the variables `0, …, i-1`
  have received the values `v₀, …, v_{i-1}`, then the value of the variable `i` is chosen
  uniformly at random from the set `S [v₀, …, v_{i-1}]`.
* `seqProb S x` is the probability that the variables receive the values
  `x 0, …, x (N-1)`; the probability of a set of assignments is the sum of `seqProb S x` over
  its members.  `sum_seqProb` shows that these probabilities sum to `1`.

"An *event* `E` is a set of assignments of values to a set of `d(E) ≤ k` variables, and it
*occurs* if the values of these variables form one of these assignments."

* `GEvent N α` is the type of events: `E.vars` is the set of the variables of `E` and `E.asg`
  is the set of assignments, so that `d(E) = E.vars.card` and `|E| = E.asg.card`.

## The lemma

* `lemma_2_5_quantitative` is the statement which the proof of the paper establishes for every
  positive integer `t`: at least `2W + k²t` events occur with probability at most `2^{-t}`,
  where `W` is the left-hand side of (2.7).
* `lemma_2_5` is the lemma in the form in which the paper states it, with the asymptotic
  notation unwound (`W = o(n)` and "only `o(n)` events occur with probability
  `1 - n^{-ω(1)}`"); it follows with `t = ⌈log² n⌉`, as in the paper.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Greedy

variable {α : Type*} [DecidableEq α]

/-! ## The sequential random choice -/

/-- The probability that a uniformly random element of the set `T` is `v`. -/
noncomputable def stepProb (T : Finset α) (v : α) : ℝ :=
  if v ∈ T then ((T.card : ℝ))⁻¹ else 0

lemma stepProb_nonneg (T : Finset α) (v : α) : 0 ≤ stepProb T v := by
  unfold stepProb
  split_ifs <;> positivity

lemma stepProb_le (T : Finset α) (v : α) : stepProb T v ≤ ((T.card : ℝ))⁻¹ := by
  unfold stepProb
  split_ifs
  · exact le_rfl
  · positivity

lemma sum_stepProb [Fintype α] (T : Finset α) :
    ∑ v, stepProb T v = (T.card : ℝ) * ((T.card : ℝ))⁻¹ := by
  unfold stepProb
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

lemma sum_stepProb_le_one [Fintype α] (T : Finset α) : ∑ v, stepProb T v ≤ 1 := by
  rw [sum_stepProb]
  rcases Nat.eq_zero_or_pos T.card with h | h
  · rw [h]
    simp
  · rw [mul_inv_cancel₀ (by positivity)]

lemma sum_stepProb_eq_one [Fintype α] {T : Finset α} (hT : T.Nonempty) :
    ∑ v, stepProb T v = 1 := by
  rw [sum_stepProb]
  have : 0 < T.card := card_pos.2 hT
  rw [mul_inv_cancel₀ (by positivity)]

/-- The probability that the variables `0, …, N-1` receive the values `x 0, …, x (N-1)` when
the value of the variable `i` is chosen uniformly at random from the set
`S [x 0, …, x (i-1)]`. -/
noncomputable def seqProb (S : List α → Finset α) {N : ℕ} (x : Fin N → α) : ℝ :=
  ∏ i : Fin N, stepProb (S ((List.ofFn x).take i)) (x i)

lemma seqProb_nonneg (S : List α → Finset α) {N : ℕ} (x : Fin N → α) : 0 ≤ seqProb S x :=
  prod_nonneg fun _ _ => stepProb_nonneg _ _

/-- The first variable receives its value `v` from the set `S []`, and the process then
continues with the sets `S (v :: l)`. -/
lemma seqProb_cons (S : List α → Finset α) {N : ℕ} (v : α) (x : Fin N → α) :
    seqProb S (Fin.cons v x : Fin (N + 1) → α) =
      stepProb (S []) v * seqProb (fun l => S (v :: l)) x := by
  unfold seqProb
  rw [Fin.prod_univ_succ]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [Fin.cons_succ, List.ofFn_cons, Fin.val_succ, List.take_succ_cons]

lemma sum_cons [Fintype α] {N : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin (N + 1) → α) → M) :
    ∑ x, F x = ∑ v : α, ∑ x' : Fin N → α, F (Fin.cons v x') := by
  rw [← Fintype.sum_prod_type', ← (Fin.consEquiv (fun _ : Fin (N + 1) => α)).sum_comp]
  rfl

lemma sum_snoc {J : Type*} [Fintype J] [DecidableEq J] {t : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin (t + 1) → J) → M) :
    ∑ s, F s = ∑ s' : Fin t → J, ∑ j : J, F (Fin.snoc s' j) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (t + 1) => J)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

/-- The probabilities `seqProb S x` of all assignments `x` sum to `1`, provided that every set
from which a value is chosen is nonempty. -/
lemma sum_seqProb [Fintype α] : ∀ {N : ℕ} (S : List α → Finset α),
    (∀ l, l.length < N → (S l).Nonempty) → ∑ x : Fin N → α, seqProb S x = 1
  | 0, S, _ => by simp [seqProb]
  | N + 1, S, h => by
    rw [sum_cons]
    simp only [seqProb_cons]
    have hv : ∀ v : α,
        ∑ x' : Fin N → α, stepProb (S []) v * seqProb (fun l => S (v :: l)) x' =
          stepProb (S []) v := by
      intro v
      rw [← mul_sum, sum_seqProb (fun l => S (v :: l)) (fun l hl => h _ (by simpa using hl)),
        mul_one]
    simp only [hv]
    exact sum_stepProb_eq_one (h [] (by simp))

/-! ## The probability that given variables receive given values -/

/-- The assignment `x` *agrees* with the partial assignment `a`: every variable `i` for which
`a i = some v` has the value `x i = v`. -/
def Agrees {N : ℕ} (a : Fin N → Option α) (x : Fin N → α) : Prop :=
  ∀ i, ∀ v ∈ a i, x i = v

set_option linter.unusedSimpArgs false in
open Classical in
/-- "Any `d` variables receive `d` given values with probability at most `(3/n)^d`, since each
value is chosen from at least `n/3` values, whatever was chosen before."

Here `c` is an upper bound for the numbers `1/|S l|` (in the paper, `c = 3/n`), the partial
assignment `a` prescribes the values of `d` variables, where `d` is the number of the variables
`i` with `a i ≠ none`. -/
lemma sum_agrees_le [Fintype α] (c : ℝ) (hc0 : 0 ≤ c) : ∀ {N : ℕ} (S : List α → Finset α),
    (∀ l, l.length < N → ((S l).card : ℝ)⁻¹ ≤ c) → ∀ a : Fin N → Option α,
    (∑ x : Fin N → α, if Agrees a x then seqProb S x else 0) ≤
      c ^ (univ.filter fun i => (a i).isSome).card
  | 0, S, _, a => by
    simp [seqProb, Agrees]
  | N + 1, S, h, a => by
    rw [sum_cons]
    have hterm : ∀ (v : α) (x' : Fin N → α),
        (if Agrees a (Fin.cons v x' : Fin (N + 1) → α)
          then seqProb S (Fin.cons v x' : Fin (N + 1) → α) else 0) =
        (if (∀ w ∈ a 0, v = w) then stepProb (S []) v else 0) *
          (if Agrees (fun i => a i.succ) x' then seqProb (fun l => S (v :: l)) x' else 0) := by
      intro v x'
      have hiff : Agrees a (Fin.cons v x' : Fin (N + 1) → α) ↔
          (∀ w ∈ a 0, v = w) ∧ Agrees (fun i => a i.succ) x' := by
        unfold Agrees
        rw [Fin.forall_fin_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rw [seqProb_cons]
      by_cases h1 : ∀ w ∈ a 0, v = w <;> by_cases h2 : Agrees (fun i => a i.succ) x' <;>
        simp [hiff, h1, h2]
    simp only [hterm]
    calc ∑ v, ∑ x', (if (∀ w ∈ a 0, v = w) then stepProb (S []) v else 0) *
          (if Agrees (fun i => a i.succ) x' then seqProb (fun l => S (v :: l)) x' else 0)
        = ∑ v, (if (∀ w ∈ a 0, v = w) then stepProb (S []) v else 0) *
            ∑ x', (if Agrees (fun i => a i.succ) x'
              then seqProb (fun l => S (v :: l)) x' else 0) := by
          apply sum_congr rfl
          intro v _
          rw [mul_sum]
      _ ≤ ∑ v, (if (∀ w ∈ a 0, v = w) then stepProb (S []) v else 0) *
            c ^ (univ.filter fun i : Fin N => (a i.succ).isSome).card := by
          apply sum_le_sum
          intro v _
          apply mul_le_mul_of_nonneg_left
          · exact sum_agrees_le c hc0 (fun l => S (v :: l))
              (fun l hl => h _ (by simpa using hl)) _
          · split_ifs
            · exact stepProb_nonneg _ _
            · exact le_rfl
      _ = (∑ v, if (∀ w ∈ a 0, v = w) then stepProb (S []) v else 0) *
            c ^ (univ.filter fun i : Fin N => (a i.succ).isSome).card := by
          rw [sum_mul]
      _ ≤ (if (a 0).isSome then c else 1) *
            c ^ (univ.filter fun i : Fin N => (a i.succ).isSome).card := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc0 _)
          cases ha : a 0 with
          | none =>
            simpa using sum_stepProb_le_one (S [])
          | some w =>
            have hsum : (∑ v, if (∀ w' ∈ some w, v = w') then stepProb (S []) v else 0) =
                stepProb (S []) w := by
              simp
            rw [hsum]
            simpa using (stepProb_le (S []) w).trans (h [] (by simp))
      _ = c ^ (univ.filter fun i : Fin (N + 1) => (a i).isSome).card := by
          rw [card_filter, card_filter, Fin.sum_univ_succ]
          cases ha : (a 0).isSome
          · simp
          · simp [pow_add]

/-! ## Events -/

/-- An *event*: "a set of assignments of values to a set of `d(E) ≤ k` variables".  The set of
the variables is `vars`, so that `d(E) = vars.card`, and the set of the assignments is `asg`,
so that `|E| = asg.card`. -/
structure GEvent (N : ℕ) (α : Type*) where
  /-- the variables of the event -/
  vars : Finset (Fin N)
  /-- the assignments of values to these variables which form the event -/
  asg : Finset ({i // i ∈ vars} → α)

/-- The event `E` *occurs* for the assignment `x` of values to all variables: "the values of
these variables form one of these assignments". -/
def GEvent.Occurs {N : ℕ} (E : GEvent N α) (x : Fin N → α) : Prop :=
  (fun i : {i // i ∈ E.vars} => x i) ∈ E.asg

open Classical in
/-- "Hence, events `E_1, …, E_t` on pairwise disjoint sets of variables all occur with
probability at most the product of the numbers `|E_i| (3/n)^{d(E_i)}`". -/
lemma sum_all_occur_le [Fintype α] {N : ℕ} (S : List α → Finset α) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ l, l.length < N → ((S l).card : ℝ)⁻¹ ≤ c)
    {T : Type*} [Fintype T] [DecidableEq T] (Ev : T → GEvent N α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Ev i).vars (Ev j).vars) :
    (∑ x : Fin N → α, if (∀ i, (Ev i).Occurs x) then seqProb S x else 0) ≤
      ∏ i, (((Ev i).asg.card : ℝ) * c ^ (Ev i).vars.card) := by
  -- the partial assignment given by a choice `b` of one assignment for each event
  let pa : ((i : T) → ({v // v ∈ (Ev i).vars} → α)) → Fin N → Option α := fun b v =>
    if h : ∃ i, v ∈ (Ev i).vars then some (b h.choose ⟨v, h.choose_spec⟩) else none
  have hpa_some : ∀ b v, ((pa b v).isSome ↔ ∃ i, v ∈ (Ev i).vars) := by
    intro b v
    by_cases h : ∃ i, v ∈ (Ev i).vars
    · simp [pa, h]
    · simp [pa, h]
  have hcount : ∀ b, (univ.filter fun v => (pa b v).isSome).card = ∑ i, (Ev i).vars.card := by
    intro b
    rw [← card_biUnion (fun i _ j _ hij => hdisj i j hij)]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, hpa_some]
  -- if all events occur, then `x` agrees with one of these partial assignments
  have hstep : ∀ x : Fin N → α, (if (∀ i, (Ev i).Occurs x) then seqProb S x else 0) ≤
      ∑ b ∈ Fintype.piFinset (fun i => (Ev i).asg),
        (if Agrees (pa b) x then seqProb S x else 0) := by
    intro x
    have hnn : ∀ b ∈ Fintype.piFinset (fun i => (Ev i).asg),
        0 ≤ (if Agrees (pa b) x then seqProb S x else 0) := by
      intro b _
      split_ifs
      · exact seqProb_nonneg S x
      · exact le_rfl
    split_ifs with hocc
    · let b₀ : (i : T) → ({v // v ∈ (Ev i).vars} → α) := fun i u => x u
      have hb₀ : b₀ ∈ Fintype.piFinset (fun i => (Ev i).asg) :=
        Fintype.mem_piFinset.2 (fun i => hocc i)
      have hag : Agrees (pa b₀) x := by
        intro v w hw
        by_cases h : ∃ i, v ∈ (Ev i).vars
        · simp only [pa, h, ↓reduceDIte, Option.mem_def, Option.some.injEq] at hw
          exact hw
        · simp [pa, h] at hw
      calc seqProb S x = (if Agrees (pa b₀) x then seqProb S x else 0) := by
            simp only [hag, ↓reduceIte]
        _ ≤ _ := single_le_sum hnn hb₀
    · exact sum_nonneg hnn
  calc (∑ x : Fin N → α, if (∀ i, (Ev i).Occurs x) then seqProb S x else 0)
      ≤ ∑ x : Fin N → α, ∑ b ∈ Fintype.piFinset (fun i => (Ev i).asg),
          (if Agrees (pa b) x then seqProb S x else 0) := sum_le_sum fun x _ => hstep x
    _ = ∑ b ∈ Fintype.piFinset (fun i => (Ev i).asg), ∑ x : Fin N → α,
          (if Agrees (pa b) x then seqProb S x else 0) := sum_comm
    _ ≤ ∑ _b ∈ Fintype.piFinset (fun i => (Ev i).asg), c ^ (∑ i, (Ev i).vars.card) := by
        apply sum_le_sum
        intro b _
        rw [← hcount b]
        exact sum_agrees_le c hc0 S hc (pa b)
    _ = (∏ i, ((Ev i).asg.card : ℝ)) * c ^ (∑ i, (Ev i).vars.card) := by
        rw [sum_const, Fintype.card_piFinset, nsmul_eq_mul, Nat.cast_prod]
    _ = ∏ i, (((Ev i).asg.card : ℝ) * c ^ (Ev i).vars.card) := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum]

/-! ## Sequences of events on pairwise disjoint sets of variables -/

section Family

variable {J : Type*} [Fintype J] [DecidableEq J] {N : ℕ}

/-- A sequence of `t` events of the family "on pairwise disjoint sets of variables which all
occur". -/
def GoodSeq (E : J → GEvent N α) (x : Fin N → α) {t : ℕ} (s : Fin t → J) : Prop :=
  (∀ i i' : Fin t, i ≠ i' → Disjoint (E (s i)).vars (E (s i')).vars) ∧
    ∀ i, (E (s i)).Occurs x

open Classical in
/-- "the expected number of sequences of `t` events of `𝒯` on pairwise disjoint sets of
variables which all occur is at most `W^t`." -/
lemma expected_goodSeq_le [Fintype α] (S : List α → Finset α) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ l, l.length < N → ((S l).card : ℝ)⁻¹ ≤ c) (E : J → GEvent N α) (t : ℕ) :
    ∑ x : Fin N → α,
        seqProb S x * ((univ.filter fun s : Fin t → J => GoodSeq E x s).card : ℝ) ≤
      (∑ j, ((E j).asg.card : ℝ) * c ^ (E j).vars.card) ^ t := by
  have h1 : ∀ x : Fin N → α,
      seqProb S x * ((univ.filter fun s : Fin t → J => GoodSeq E x s).card : ℝ) =
        ∑ s : Fin t → J, if GoodSeq E x s then seqProb S x else 0 := by
    intro x
    rw [card_filter]
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    split_ifs <;> simp
  simp only [h1]
  rw [sum_comm, Fintype.sum_pow]
  apply sum_le_sum
  intro s _
  by_cases hpd : ∀ i i' : Fin t, i ≠ i' → Disjoint (E (s i)).vars (E (s i')).vars
  · have hiff : ∀ x, GoodSeq E x s ↔ ∀ i, (E (s i)).Occurs x :=
      fun x => ⟨fun h => h.2, fun h => ⟨hpd, h⟩⟩
    simp only [hiff]
    convert sum_all_occur_le S c hc0 hc (fun i => E (s i)) hpd
  · have hno : ∀ x, ¬ GoodSeq E x s := fun x h => hpd h.1
    simp only [hno, ↓reduceIte, sum_const_zero]
    exact prod_nonneg fun i _ => by positivity

open Classical in
/-- "suppose that at least `2W + k²t` events of `𝒯` occur, and choose such a sequence among
them one event at a time.  Every event shares a variable with at most `k²` events of `𝒯`,
itself included, so more than `2W` events are available for each of the `t` choices, and there
are more than `(2W)^t` such sequences."

Here `L` is a number of events which are available for each choice. -/
lemma pow_le_card_goodSeq (E : J → GEvent N α) (k : ℕ) (hd : ∀ j, (E j).vars.card ≤ k)
    (hinv : ∀ v, (univ.filter fun j => v ∈ (E j).vars).card ≤ k) (x : Fin N → α) (L : ℕ) :
    ∀ t : ℕ, L + k ^ 2 * t ≤ (univ.filter fun j => (E j).Occurs x).card →
      L ^ t ≤ (univ.filter fun s : Fin t → J => GoodSeq E x s).card := by
  -- "Every event shares a variable with at most `k²` events of `𝒯`, itself included"
  have hconf : ∀ j₀,
      (univ.filter fun j => ¬ Disjoint (E j₀).vars (E j).vars).card ≤ k ^ 2 := by
    intro j₀
    calc (univ.filter fun j => ¬ Disjoint (E j₀).vars (E j).vars).card
        ≤ ((E j₀).vars.biUnion fun v => univ.filter fun j => v ∈ (E j).vars).card := by
          apply card_le_card
          intro j hj
          rw [mem_filter, not_disjoint_iff] at hj
          obtain ⟨-, v, hv1, hv2⟩ := hj
          exact mem_biUnion.2 ⟨v, hv1, mem_filter.2 ⟨mem_univ _, hv2⟩⟩
      _ ≤ ∑ v ∈ (E j₀).vars, (univ.filter fun j => v ∈ (E j).vars).card := card_biUnion_le
      _ ≤ ∑ _v ∈ (E j₀).vars, k := sum_le_sum fun v _ => hinv v
      _ = (E j₀).vars.card * k := by rw [sum_const, smul_eq_mul]
      _ ≤ k * k := Nat.mul_le_mul_right _ (hd j₀)
      _ = k ^ 2 := (sq k).symm
  intro t
  induction t with
  | zero =>
    intro _
    rw [pow_zero]
    exact card_pos.2 ⟨Fin.elim0, mem_filter.2 ⟨mem_univ _, fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ t ih =>
    intro hm
    have hmul : k ^ 2 * (t + 1) = t * k ^ 2 + k ^ 2 := by ring
    have ih' := ih (by rw [hmul] at hm; have : k ^ 2 * t = t * k ^ 2 := by ring
                       omega)
    -- the events which are available after the sequence `s`
    let avail : (Fin t → J) → Finset J := fun s =>
      (univ.filter fun j => (E j).Occurs x).filter fun j =>
        ∀ i, Disjoint (E (s i)).vars (E j).vars
    have havail : ∀ s : Fin t → J, L ≤ (avail s).card := by
      intro s
      have hsub : (univ.filter fun j => (E j).Occurs x) ⊆ avail s ∪
          (univ : Finset (Fin t)).biUnion fun i =>
            univ.filter fun j => ¬ Disjoint (E (s i)).vars (E j).vars := by
        intro j hj
        by_cases hall : ∀ i, Disjoint (E (s i)).vars (E j).vars
        · exact mem_union_left _ (mem_filter.2 ⟨hj, hall⟩)
        · push Not at hall
          obtain ⟨i, hi⟩ := hall
          exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩)
      have h1 : (univ.filter fun j => (E j).Occurs x).card ≤ (avail s).card + t * k ^ 2 := by
        calc (univ.filter fun j => (E j).Occurs x).card
            ≤ (avail s ∪ (univ : Finset (Fin t)).biUnion fun i =>
                univ.filter fun j => ¬ Disjoint (E (s i)).vars (E j).vars).card :=
              card_le_card hsub
          _ ≤ (avail s).card + ((univ : Finset (Fin t)).biUnion fun i =>
                univ.filter fun j => ¬ Disjoint (E (s i)).vars (E j).vars).card :=
              card_union_le _ _
          _ ≤ (avail s).card + ∑ _i : Fin t, k ^ 2 :=
              Nat.add_le_add_left
                (card_biUnion_le.trans (sum_le_sum fun i _ => hconf (s i))) _
          _ = (avail s).card + t * k ^ 2 := by
              rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hmul] at hm
      omega
    -- a sequence which is extended by an available event
    have hext : ∀ (s : Fin t → J) (j : J), GoodSeq E x s → j ∈ avail s →
        GoodSeq E x (Fin.snoc s j : Fin (t + 1) → J) := by
      intro s j hs hj
      rw [mem_filter, mem_filter] at hj
      constructor
      · intro i i' hii'
        induction i using Fin.lastCases with
        | last =>
          induction i' using Fin.lastCases with
          | last => exact absurd rfl hii'
          | cast i' =>
            rw [Fin.snoc_last, Fin.snoc_castSucc]
            exact (hj.2 i').symm
        | cast i =>
          induction i' using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last, Fin.snoc_castSucc]
            exact hj.2 i
          | cast i' =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hs.1 i i' (fun h => hii' (by rw [h]))
      · intro i
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          exact hj.1.2
        | cast i =>
          rw [Fin.snoc_castSucc]
          exact hs.2 i
    calc L ^ (t + 1) = L ^ t * L := pow_succ L t
      _ ≤ (univ.filter fun s : Fin t → J => GoodSeq E x s).card * L :=
          Nat.mul_le_mul_right _ ih'
      _ = ∑ _s ∈ univ.filter (fun s : Fin t → J => GoodSeq E x s), L := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ s ∈ univ.filter (fun s : Fin t → J => GoodSeq E x s), (avail s).card :=
          sum_le_sum fun s _ => havail s
      _ ≤ (univ.filter fun s : Fin (t + 1) → J => GoodSeq E x s).card := by
          rw [card_filter (fun s : Fin (t + 1) → J => GoodSeq E x s), sum_snoc, sum_filter]
          apply sum_le_sum
          intro s' _
          split_ifs with hs'
          · calc (avail s').card = ∑ _j ∈ avail s', 1 := card_eq_sum_ones _
              _ ≤ ∑ j ∈ avail s',
                  (if GoodSeq E x (Fin.snoc s' j : Fin (t + 1) → J) then 1 else 0) := by
                  apply sum_le_sum
                  intro j hj
                  simp only [hext s' j hs' hj, ↓reduceIte, le_refl]
              _ ≤ ∑ j, (if GoodSeq E x (Fin.snoc s' j : Fin (t + 1) → J) then 1 else 0) :=
                  sum_le_sum_of_subset (subset_univ _)
          · exact Nat.zero_le _

open Classical in
/-- **Lemma 2.5 (Random greedy choice), quantitative form.**

Suppose that values are assigned to the variables `0, …, N-1` one at a time, where the value
of each variable is chosen uniformly at random from a set of at least `n/3` values, which may
depend on the values assigned before (the set `S l` after the values in the list `l`).  Let
`E j`, `j : J`, be a family of events such that every event involves at most `k` variables
and every variable is involved in at most `k` events, and let
`W = ∑_j |E j| (3/n)^{d(E j)}` be the left-hand side of (2.7).  Then, for every positive
integer `t`, the probability that at least `2W + k²t` events of the family occur is at most
`2^{-t}`.

This is what the proof in the paper establishes with `t = ⌈log² n⌉`: "If `W > 0`, then, by
Markov's inequality, this has probability at most `2^{-t} = n^{-ω(1)}`, and, if `W = 0`, then
no event occurs." -/
theorem lemma_2_5_quantitative [Fintype α] (S : List α → Finset α) (n k : ℕ) (hn : 0 < n)
    (hk : 1 ≤ k) (hS : ∀ l, l.length < N → n ≤ 3 * (S l).card) (E : J → GEvent N α)
    (hd : ∀ j, (E j).vars.card ≤ k)
    (hinv : ∀ v, (univ.filter fun j => v ∈ (E j).vars).card ≤ k) (t : ℕ) (ht : 1 ≤ t) :
    (∑ x : Fin N → α,
      if 2 * (∑ j, ((E j).asg.card : ℝ) * (3 / (n : ℝ)) ^ (E j).vars.card) + (k : ℝ) ^ 2 * t ≤
          ((univ.filter fun j => (E j).Occurs x).card : ℝ)
        then seqProb S x else 0) ≤ (1 / 2 : ℝ) ^ t := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : (0 : ℝ) ≤ 3 / n := by positivity
  have hc : ∀ l, l.length < N → ((S l).card : ℝ)⁻¹ ≤ 3 / (n : ℝ) := by
    intro l hl
    have h1 := hS l hl
    have hpos : 0 < (S l).card := by omega
    have hposR : (0 : ℝ) < (S l).card := by exact_mod_cast hpos
    rw [inv_eq_one_div, div_le_div_iff₀ hposR hnR, one_mul]
    exact_mod_cast h1
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ j, ((E j).asg.card : ℝ) * (3 / (n : ℝ)) ^ (E j).vars.card :=
    ⟨_, rfl⟩
  rw [← hW]
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact sum_nonneg fun j _ => by positivity
  rcases hW0.eq_or_lt with hWz | hWpos
  · -- "if `W = 0`, then no event occurs"
    have hterm : ∀ j, ((E j).asg.card : ℝ) * (3 / (n : ℝ)) ^ (E j).vars.card = 0 := by
      have h0 : ∑ j, ((E j).asg.card : ℝ) * (3 / (n : ℝ)) ^ (E j).vars.card = 0 := by
        rw [← hW, ← hWz]
      intro j
      exact (sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h0 j (mem_univ j)
    have hempty : ∀ j, (E j).asg = ∅ := by
      intro j
      have h1 := hterm j
      have h2 : (3 / (n : ℝ)) ^ (E j).vars.card ≠ 0 := by positivity
      have h3 : ((E j).asg.card : ℝ) = 0 := by
        rcases mul_eq_zero.1 h1 with h | h
        · exact h
        · exact absurd h h2
      exact card_eq_zero.1 (by exact_mod_cast h3)
    have hnone : ∀ x : Fin N → α, (univ.filter fun j => (E j).Occurs x) = ∅ := by
      intro x
      apply filter_eq_empty_iff.2
      intro j _ hocc
      unfold GEvent.Occurs at hocc
      rw [hempty j] at hocc
      exact notMem_empty _ hocc
    have hfalse : ∀ x : Fin N → α, ¬ (2 * W + (k : ℝ) ^ 2 * t ≤
        ((univ.filter fun j => (E j).Occurs x).card : ℝ)) := by
      intro x
      rw [hnone x, card_empty, ← hWz]
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have : (0 : ℝ) < (k : ℝ) ^ 2 * t := by positivity
      simp only [Nat.cast_zero, mul_zero, zero_add, not_le]
      exact this
    simp only [hfalse, ↓reduceIte, sum_const_zero]
    positivity
  · -- "If `W > 0`, then, by Markov's inequality, this has probability at most `2^{-t}`"
    have h2W : (0 : ℝ) < (2 * W) ^ t := by positivity
    have key : ∀ x : Fin N → α,
        (if 2 * W + (k : ℝ) ^ 2 * t ≤ ((univ.filter fun j => (E j).Occurs x).card : ℝ)
          then seqProb S x else 0) ≤
        seqProb S x * ((univ.filter fun s : Fin t → J => GoodSeq E x s).card : ℝ) /
          (2 * W) ^ t := by
      intro x
      split_ifs with h
      · -- more than `(2W)^t` sequences
        have hkt : k ^ 2 * t ≤ (univ.filter fun j => (E j).Occurs x).card := by
          have : ((k ^ 2 * t : ℕ) : ℝ) ≤ ((univ.filter fun j => (E j).Occurs x).card : ℝ) := by
            push_cast
            linarith
          exact_mod_cast this
        have hceil : ⌈2 * W⌉₊ ≤ (univ.filter fun j => (E j).Occurs x).card - k ^ 2 * t := by
          rw [Nat.ceil_le, Nat.cast_sub hkt]
          push_cast
          linarith
        have hL := pow_le_card_goodSeq E k hd hinv x ⌈2 * W⌉₊ t (by omega)
        have hL' : (2 * W) ^ t ≤
            ((univ.filter fun s : Fin t → J => GoodSeq E x s).card : ℝ) := by
          calc (2 * W) ^ t ≤ ((⌈2 * W⌉₊ : ℕ) : ℝ) ^ t :=
                pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) t
            _ ≤ ((univ.filter fun s : Fin t → J => GoodSeq E x s).card : ℝ) := by
                exact_mod_cast hL
        rw [le_div_iff₀ h2W]
        exact mul_le_mul_of_nonneg_left hL' (seqProb_nonneg S x)
      · have := seqProb_nonneg S x
        positivity
    calc (∑ x : Fin N → α,
          if 2 * W + (k : ℝ) ^ 2 * t ≤ ((univ.filter fun j => (E j).Occurs x).card : ℝ)
            then seqProb S x else 0)
        ≤ ∑ x : Fin N → α,
            seqProb S x * ((univ.filter fun s : Fin t → J => GoodSeq E x s).card : ℝ) /
              (2 * W) ^ t := sum_le_sum fun x _ => key x
      _ = (∑ x : Fin N → α,
            seqProb S x * ((univ.filter fun s : Fin t → J => GoodSeq E x s).card : ℝ)) /
              (2 * W) ^ t := by rw [Finset.sum_div]
      _ ≤ W ^ t / (2 * W) ^ t := by
          apply div_le_div_of_nonneg_right _ h2W.le
          rw [hW]
          exact expected_goodSeq_le S _ hc0 hc E t
      _ = (1 / 2 : ℝ) ^ t := by
          rw [← div_pow]
          congr 1
          field_simp

end Family

/-! ## Lemma 2.5 in asymptotic form -/

open Classical in
/-- **Lemma 2.5 (Random greedy choice).**

"Suppose that values are assigned to finitely many variables one at a time, where the value of
each variable is chosen uniformly at random from a set of at least `n/3` values, which may
depend on the values assigned before.  An event `E` is a set of assignments of values to a set
of `d(E) ≤ k` variables, and it occurs if the values of these variables form one of these
assignments.  Let `𝒯` be a family of events such that every variable is involved in at most
`k` events of `𝒯` and
`∑_{E ∈ 𝒯} |E| (3/n)^{d(E)} = o(n)`.   (2.7)
Then, with probability `1 - n^{-ω(1)}`, only `o(n)` events of `𝒯` occur."

The asymptotic notation is unwound as follows (see Section 2 of the paper: the estimates hold
uniformly, and the conclusions are asserted for all sufficiently large `n`).  For every
`ε > 0` and every exponent `C`, there are `δ > 0` and `n₀` such that, for all `n ≥ n₀`, if the
left-hand side of (2.7) is at most `δ n`, then at least `ε n` events of the family occur with
probability at most `n^{-C}`. -/
theorem lemma_2_5 (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (β : Type) [Fintype β] [DecidableEq β] (N : ℕ) (S : List β → Finset β),
      (∀ l, l.length < N → n ≤ 3 * (S l).card) →
      ∀ (J : Type) [Fintype J] [DecidableEq J] (E : J → GEvent N β),
      (∀ j, (E j).vars.card ≤ k) →
      (∀ v, (univ.filter fun j => v ∈ (E j).vars).card ≤ k) →
      (∑ j, ((E j).asg.card : ℝ) * (3 / (n : ℝ)) ^ (E j).vars.card) ≤ δ * n →
      (∑ x : Fin N → β,
        if ε * n ≤ ((univ.filter fun j => (E j).Occurs x).card : ℝ)
          then seqProb S x else 0) ≤ (n : ℝ) ^ (-C) := by
  refine ⟨ε / 4, by positivity, ?_⟩
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  -- `log² n = o(n)`, and `n` is large
  have hlim := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) ^ 2 / (1 * (n : ℝ) + 0) < ε / (4 * (k : ℝ) ^ 2) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  have h2 : ∀ᶠ n : ℕ in Filter.atTop,
      max 3 (max (Real.exp (C / Real.log 2)) (4 * (k : ℝ) ^ 2 / ε)) ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (h1.and h2)
  refine ⟨n₀, ?_⟩
  intro n hn β _ _ N S hS J _ _ E hd hinv hW
  obtain ⟨hlog2, hbig⟩ := hn₀ n hn
  have hn3 : (3 : ℝ) ≤ n := le_trans (le_max_left _ _) hbig
  have hnexp : Real.exp (C / Real.log 2) ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbig
  have hnk : 4 * (k : ℝ) ^ 2 / ε ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hbig
  have hnpos : (0 : ℝ) < n := by linarith
  have hnN : 0 < n := by exact_mod_cast hnpos
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  -- `t = ⌈log² n⌉`, as in the paper
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈Real.log (n : ℝ) ^ 2⌉₊ := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by
    rw [ht]
    exact Nat.ceil_pos.2 (by positivity)
  have htle : (t : ℝ) ≤ Real.log n ^ 2 + 1 := by
    rw [ht]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have htge : Real.log n ^ 2 ≤ t := by
    rw [ht]
    exact Nat.le_ceil _
  -- `k² t = o(n)`
  have hc1 : (k : ℝ) ^ 2 * Real.log n ^ 2 ≤ ε * n / 4 := by
    have h := hlog2
    rw [one_mul, add_zero, div_lt_div_iff₀ hnpos (by positivity)] at h
    linarith
  have hc2 : (k : ℝ) ^ 2 ≤ ε * n / 4 := by
    rw [div_le_iff₀ hε] at hnk
    linarith
  have hkt : (k : ℝ) ^ 2 * t ≤ ε * n / 2 := by
    calc (k : ℝ) ^ 2 * t ≤ (k : ℝ) ^ 2 * (Real.log n ^ 2 + 1) := by gcongr
      _ = (k : ℝ) ^ 2 * Real.log n ^ 2 + (k : ℝ) ^ 2 := by ring
      _ ≤ ε * n / 4 + ε * n / 4 := add_le_add hc1 hc2
      _ = ε * n / 2 := by ring
  -- `2^{-t} = n^{-ω(1)}`
  have hb : (1 / 2 : ℝ) ^ t ≤ (n : ℝ) ^ (-C) := by
    rw [Real.rpow_def_of_pos hnpos, ← Real.rpow_natCast,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    apply Real.exp_le_exp.2
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogn : C / Real.log 2 ≤ Real.log n := by
      rw [← Real.log_exp (C / Real.log 2)]
      exact Real.log_le_log (Real.exp_pos _) hnexp
    have h3 : C ≤ Real.log n * Real.log 2 := by rwa [div_le_iff₀ hl2] at hlogn
    have h4 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [h4]
    have h5 : Real.log n * C ≤ Real.log 2 * t := by
      calc Real.log n * C ≤ Real.log n * (Real.log n * Real.log 2) := by gcongr
        _ = Real.log 2 * Real.log n ^ 2 := by ring
        _ ≤ Real.log 2 * t := by gcongr
    linarith
  have hquant := lemma_2_5_quantitative S n k hnN hk hS E hd hinv t ht1
  refine le_trans (le_trans ?_ hquant) hb
  apply sum_le_sum
  intro x _
  have hnn := seqProb_nonneg S x
  by_cases h : ε * n ≤ ((univ.filter fun j => (E j).Occurs x).card : ℝ)
  · have h' : 2 * (∑ j, ((E j).asg.card : ℝ) * (3 / (n : ℝ)) ^ (E j).vars.card) +
        (k : ℝ) ^ 2 * t ≤ ((univ.filter fun j => (E j).Occurs x).card : ℝ) := by
      linarith
    simp only [h, h', ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]
    split_ifs
    · exact hnn
    · exact le_rfl

end TCF.Greedy
