/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section8a.lean`: Section 8 of the paper, "Proof of Proposition 1.4" — the last paragraph
of the proof (the obstruction) and the admissibility of the chosen values of `n`.

The proof of Proposition 1.4 has three parts:

1. the choice `t = k! + 1`, `n = t (1 + q k!)`, which is admissible
   (`admissible_prop_1_4` below, fully proved);
2. the construction of the `(k-1)(n-k)` pairwise edge-disjoint factors: the cycles `Q_{S,x}`
   with property (8.1), chosen greedily, and their extension to factors by the
   exchange/averaging argument (its precise statement is `Prop14Construction` below, and it
   is proved in `Section8c.lean`: `prop14Construction`);
3. the final argument that no decomposition of `K_n^{(k)}` into factors contains all these
   factors (`no_decomposition_of_blocked_edge` below, fully proved).

`proposition_1_4_of_construction` assembles the three parts:
`Prop14Construction → Proposition_1_4`.  Proposition 1.4 itself is `proposition_1_4` in
`Section8c.lean`.
-/
module

public import TightCycleFactors.Statements
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF

/-! ## Part 1: admissibility of `n = t (1 + q k!)` -/

/-- If `k!` divides `n - 1`, then `n` is admissible: "`M₀ = (n-1)_{k-1}/k!` is an integer by
(1.1)". -/
theorem admissible_of_factorial_dvd {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hdvd : k.factorial ∣ n - 1) : Admissible k n := by
  -- `(k-1) C(n-1, k-1) = (n-1) C(n-2, k-2)` and `k! ∣ n - 1` give `k ∣ C(n-1, k-1)`
  have hkC : k ∣ (n - 1).choose (k - 1) := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      rw [hk1]
      exact one_dvd _
    · obtain ⟨m, hm⟩ := hdvd
      have h1 := mul_choose_pred (n - 1) (k - 1)
      rcases Nat.eq_zero_or_pos (n - 1) with h0 | h0
      · rw [h0, Nat.choose_eq_zero_of_lt (by omega)]
        exact dvd_zero _
      · have h2 := h1 h0 (by omega)
        -- `(n-1) * C(n-2, k-2) = (k-1) * C(n-1, k-1)`
        have hfac : k.factorial = k * (k - 1).factorial := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [Nat.factorial_succ, Nat.add_sub_cancel]
        have hfac2 : (k - 1).factorial = (k - 1) * (k - 1 - 1).factorial := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
          have e1 : j + 2 - 1 = j + 1 := by omega
          rw [e1, Nat.add_sub_cancel, Nat.factorial_succ]
        have h3 : (k - 1) * (n - 1).choose (k - 1) =
            (k - 1) * (k * ((k - 1 - 1).factorial * m * (n - 1 - 1).choose (k - 1 - 1))) := by
          rw [← h2, hm, hfac, hfac2]
          ring
        have h4 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k - 1) h3
        exact ⟨_, h4⟩
  obtain ⟨c, hc⟩ := hkC
  have h := mul_choose_pred n k hn hk
  rw [hc] at h
  have h' : k * n.choose k = k * (n * c) := by
    rw [← h]
    ring
  exact ⟨c, Nat.eq_of_mul_eq_mul_left (by omega) h'⟩

/-- "Let `t = k! + 1` and let `n = t (1 + q k!)`.  Then `t` divides `n` and `k!` divides `n - 1`,
so … `n` is admissible." -/
theorem admissible_prop_1_4 {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    Admissible k ((k.factorial + 1) * (1 + q * k.factorial)) := by
  apply admissible_of_factorial_dvd hk
  · exact Nat.mul_pos (by omega) (by omega)
  · refine ⟨1 + (k.factorial + 1) * q, ?_⟩
    have h : (k.factorial + 1) * (1 + q * k.factorial) =
        k.factorial * (1 + (k.factorial + 1) * q) + 1 := by ring
    rw [h, Nat.add_sub_cancel]

/-! ## Part 3: the obstruction -/

variable {V : Type*} [DecidableEq V]

/-- The last paragraph of the proof of Proposition 1.4.

Fix a `k`-subset `e` of `V` and call all but (at most) one of its `(k-1)`-subsets *chosen*.
Let `𝒟` be a decomposition of `K_n^{(k)}` into factors (a set of pairwise edge-disjoint factors
covering all `k`-sets), and let `𝒢 ⊆ 𝒟` be such that `e` is not an edge of any member of `𝒢`,
while for every chosen `S` and every `x ∈ V ∖ e` the `k`-set `S ∪ {x}` is an edge of a member
of `𝒢`.  This is impossible:

"Then `e` is an edge of a tight cycle of another factor of the decomposition.  The windows
immediately preceding and following `e` in the cyclic order meet `e` in two distinct
`(k-1)`-sets.  Hence, one of them is of the form `S ∪ {x}` for a chosen `S` and a vertex
`x ∈ V ∖ e`.  This `k`-set is an edge of `Q_{S,x}`, which is a contradiction." -/
theorem no_decomposition_of_blocked_edge [Fintype V] {k : ℕ} (hk : 2 ≤ k) {e : Finset V}
    (he : e.card = k) (chosen : Finset V → Prop)
    (hchosen : ∀ S S' : Finset V, S ⊆ e → S' ⊆ e → S.card = k - 1 → S'.card = k - 1 →
      S ≠ S' → chosen S ∨ chosen S')
    (𝒢 𝒟 : Finset (Finset (Finset V)))
    (h𝒟 : ∀ D ∈ 𝒟, ∃ G : TightCycleFactor k V, D = G.edges)
    (hdisj : (𝒟 : Set (Finset (Finset V))).PairwiseDisjoint id)
    (hcover : 𝒟.biUnion id = completeKGraph k V)
    (h𝒢 : 𝒢 ⊆ 𝒟) (he𝒢 : ∀ D ∈ 𝒢, e ∉ D)
    (hblock : ∀ S : Finset V, chosen S → S ⊆ e → S.card = k - 1 → ∀ x, x ∉ e →
      ∃ D ∈ 𝒢, insert x S ∈ D) : False := by
  -- `e` is an edge of a tight cycle of a factor `D` of the decomposition
  have heK : e ∈ completeKGraph k V := mem_completeKGraph.2 he
  rw [← hcover] at heK
  obtain ⟨D, hD, heD⟩ := mem_biUnion.1 heK
  obtain ⟨G, rfl⟩ := h𝒟 D hD
  obtain ⟨j, x, rfl⟩ := G.mem_edges.1 heD
  have hlt : k < G.len j := G.le_len j
  have hinj := G.cyc_injective j
  -- the windows immediately preceding and following `e`
  have hprev : cycWindow k (G.cyc j) (x - 1) ∈ G.edges := G.mem_edges.2 ⟨j, _, rfl⟩
  have hnext : cycWindow k (G.cyc j) (x + 1) ∈ G.edges := G.mem_edges.2 ⟨j, _, rfl⟩
  -- positions `x + a` with `a < k` are pairwise distinct, and differ from `x - 1` and `x + k`
  have hpos : ∀ a b : ℕ, a < G.len j → b < G.len j →
      x + (a : ZMod (G.len j)) = x + (b : ZMod (G.len j)) → a = b :=
    fun a b ha hb h => natCast_inj_of_lt ha hb (add_left_cancel h)
  have hkm : ((k - 1 : ℕ) : ZMod (G.len j)) + 1 = (k : ZMod (G.len j)) := by
    have h := Nat.cast_succ (R := ZMod (G.len j)) (k - 1)
    rw [← h]
    congr 1
    omega
  -- the window before `e` is `(e ∖ {last}) ∪ {c (x - 1)}`
  have hprev_eq : cycWindow k (G.cyc j) (x - 1) =
      insert (G.cyc j (x - 1))
        ((cycWindow k (G.cyc j) x).erase (G.cyc j (x + ((k - 1 : ℕ) : ZMod (G.len j))))) := by
    ext v
    simp only [mem_cycWindow, mem_insert, mem_erase]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · left
        rw [h0]
        simp
      · right
        refine ⟨?_, a - 1, by omega, ?_⟩
        · intro h
          have h1 : x - 1 + (a : ZMod (G.len j)) = x + ((a - 1 : ℕ) : ZMod (G.len j)) := by
            have h2 : ((a - 1 : ℕ) : ZMod (G.len j)) + 1 = (a : ZMod (G.len j)) := by
              have h := Nat.cast_succ (R := ZMod (G.len j)) (a - 1)
              rw [← h]
              congr 1
              omega
            rw [← h2]
            ring
          rw [h1] at h
          have := hpos _ _ (by omega) (by omega) (hinj h)
          omega
        · congr 1
          have h2 : ((a - 1 : ℕ) : ZMod (G.len j)) + 1 = (a : ZMod (G.len j)) := by
            have h := Nat.cast_succ (R := ZMod (G.len j)) (a - 1)
            rw [← h]
            congr 1
            omega
          rw [← h2]
          ring
    · rintro (rfl | ⟨hne, a, ha, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · refine ⟨a + 1, ?_, ?_⟩
        · by_contra hcon
          have hak : a = k - 1 := by omega
          exact hne (by rw [hak])
        · congr 1
          push_cast
          ring
  -- the window after `e` is `(e ∖ {first}) ∪ {c (x + k)}`
  have hnext_eq : cycWindow k (G.cyc j) (x + 1) =
      insert (G.cyc j (x + (k : ZMod (G.len j))))
        ((cycWindow k (G.cyc j) x).erase (G.cyc j x)) := by
    ext v
    simp only [mem_cycWindow, mem_insert, mem_erase]
    constructor
    · rintro ⟨a, ha, rfl⟩
      by_cases hak : a = k - 1
      · left
        rw [hak, ← hkm]
        congr 1
        ring
      · right
        refine ⟨?_, a + 1, by omega, ?_⟩
        · intro h
          have h4 := hinj h
          have e : x + ((a + 1 : ℕ) : ZMod (G.len j)) = x + 1 + (a : ZMod (G.len j)) := by
            push_cast
            ring
          have h1 : x + ((a + 1 : ℕ) : ZMod (G.len j)) = x + ((0 : ℕ) : ZMod (G.len j)) := by
            rw [e, h4]
            simp
          have := hpos _ _ (by omega) (by omega) h1
          omega
        · congr 1
          push_cast
          ring
    · rintro (rfl | ⟨hne, a, ha, rfl⟩)
      · refine ⟨k - 1, by omega, ?_⟩
        congr 1
        rw [← hkm]
        ring
      · rcases Nat.eq_zero_or_pos a with h0 | h0
        · exact (hne (by rw [h0]; simp)).elim
        · refine ⟨a - 1, by omega, ?_⟩
          congr 1
          have h2 : ((a - 1 : ℕ) : ZMod (G.len j)) + 1 = (a : ZMod (G.len j)) := by
            have h := Nat.cast_succ (R := ZMod (G.len j)) (a - 1)
            rw [← h]
            congr 1
            omega
          rw [← h2]
          ring
  -- the two `(k-1)`-subsets of `e` and the two new vertices
  have hlast : G.cyc j (x + ((k - 1 : ℕ) : ZMod (G.len j))) ∈ cycWindow k (G.cyc j) x :=
    mem_cycWindow.2 ⟨k - 1, by omega, rfl⟩
  have hfirst : G.cyc j x ∈ cycWindow k (G.cyc j) x :=
    mem_cycWindow.2 ⟨0, by omega, by simp⟩
  have hnotprev : G.cyc j (x - 1) ∉ cycWindow k (G.cyc j) x := by
    intro h
    obtain ⟨a, ha, hax⟩ := mem_cycWindow.1 h
    have h1 := hinj hax
    -- `x + a = x - 1`, so `a + 1 ≡ 0`
    have h2 : ((a + 1 : ℕ) : ZMod (G.len j)) = ((0 : ℕ) : ZMod (G.len j)) := by
      push_cast
      have : x + (a : ZMod (G.len j)) + 1 = x := by rw [h1]; ring
      have h3 : x + ((a : ZMod (G.len j)) + 1) = x + 0 := by rw [add_zero, ← add_assoc]; exact this
      exact add_left_cancel h3
    have := natCast_inj_of_lt (by omega) (by omega) h2
    omega
  have hnotnext : G.cyc j (x + (k : ZMod (G.len j))) ∉ cycWindow k (G.cyc j) x := by
    intro h
    obtain ⟨a, ha, hax⟩ := mem_cycWindow.1 h
    have := hpos a k (by omega) hlt (hinj hax)
    omega
  have hSne : (cycWindow k (G.cyc j) x).erase (G.cyc j (x + ((k - 1 : ℕ) : ZMod (G.len j)))) ≠
      (cycWindow k (G.cyc j) x).erase (G.cyc j x) := by
    intro h
    have h1 : G.cyc j x ∈
        (cycWindow k (G.cyc j) x).erase (G.cyc j (x + ((k - 1 : ℕ) : ZMod (G.len j)))) := by
      rw [mem_erase]
      refine ⟨?_, hfirst⟩
      intro h2
      have h3 : x + ((0 : ℕ) : ZMod (G.len j)) = x + ((k - 1 : ℕ) : ZMod (G.len j)) := by
        rw [Nat.cast_zero, add_zero]
        exact hinj h2
      have := hpos _ _ (by omega) (by omega) h3
      omega
    rw [h] at h1
    exact (notMem_erase _ _) h1
  -- one of the two `(k-1)`-sets is chosen, which gives the contradiction
  have hcontra : ∀ (S : Finset V) (y : V), chosen S → S ⊆ cycWindow k (G.cyc j) x →
      S.card = k - 1 → y ∉ cycWindow k (G.cyc j) x → insert y S ∈ G.edges → False := by
    intro S y hS hSe hScard hy hin
    obtain ⟨D', hD', hin'⟩ := hblock S hS hSe hScard y hy
    have hD'𝒟 := h𝒢 hD'
    have hneq : D' ≠ G.edges := fun h => he𝒢 D' hD' (h ▸ heD)
    have hdis := hdisj (mem_coe.2 hD'𝒟) (mem_coe.2 hD) hneq
    exact (disjoint_left.1 hdis) hin' hin
  rcases hchosen _ _ (erase_subset _ _) (erase_subset _ _)
      (by rw [card_erase_of_mem hlast, he]) (by rw [card_erase_of_mem hfirst, he]) hSne with
    h | h
  · exact hcontra _ _ h (erase_subset _ _) (by rw [card_erase_of_mem hlast, he]) hnotprev
      (hprev_eq ▸ hprev)
  · exact hcontra _ _ h (erase_subset _ _) (by rw [card_erase_of_mem hfirst, he]) hnotnext
      (hnext_eq ▸ hnext)

/-! ## Part 2 (statement) and the assembly of Proposition 1.4 -/

/-- The index set of the factors in the proof of Proposition 1.4: the pairs `(S, x)` such that
`S` is a chosen `(k-1)`-subset of `e` (that is, a `(k-1)`-subset of `e` other than `S₀`) and
`x ∈ V ∖ e`. -/
abbrev Prop14Index {n : ℕ} (k : ℕ) (e S₀ : Finset (Fin n)) : Type :=
  {p : Finset (Fin n) × Fin n // p.1 ⊆ e ∧ p.1.card = k - 1 ∧ p.1 ≠ S₀ ∧ p.2 ∉ e}

/-- **The construction in the proof of Proposition 1.4** (its statement; the proof is in
`Section8c.lean`).

For every `k ≥ 3` and every sufficiently large `q`, let `t = k! + 1` and `n = t (1 + q k!)`.
Then there are a `k`-subset `e` of the vertex set and a `(k-1)`-subset `S₀` of `e` (the
`(k-1)`-subset of `e` which is *not* chosen), and, for every chosen `S` and every
`x ∈ V ∖ e`, a factor `G_{S,x}` all of whose cycles have length `t`, such that

* the factors `G_{S,x}` are pairwise edge-disjoint,
* `S ∪ {x}` is an edge of `G_{S,x}` (it is an edge of the cycle `Q_{S,x}`), and
* `e` is not an edge of any of these factors. -/
def Prop14Construction : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    ∃ (e S₀ : Finset (Fin ((k.factorial + 1) * (1 + q * k.factorial)))),
      e.card = k ∧ S₀ ⊆ e ∧ S₀.card = k - 1 ∧
      ∃ G : Prop14Index k e S₀ →
          TightCycleFactor k (Fin ((k.factorial + 1) * (1 + q * k.factorial))),
        (∀ i, (G i).AllCyclesEq (k.factorial + 1)) ∧
        (∀ i j, i ≠ j → Disjoint (G i).edges (G j).edges) ∧
        (∀ i, insert i.1.2 i.1.1 ∈ (G i).edges) ∧
        (∀ i, e ∉ (G i).edges)

/-- The number of pairs `(S, x)` is `(k-1)(n-k)`. -/
lemma card_prop14Index {n k : ℕ} (hk : 1 ≤ k) {e S₀ : Finset (Fin n)} (he : e.card = k)
    (hS₀ : S₀ ⊆ e) (hS₀card : S₀.card = k - 1) :
    Fintype.card (Prop14Index k e S₀) = (k - 1) * (n - k) := by
  classical
  have h1 : Fintype.card (Prop14Index k e S₀) =
      (((powersetCard (k - 1) e).erase S₀) ×ˢ eᶜ).card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    refine Equiv.subtypeEquivRight (fun p => ?_)
    simp only [mem_product, mem_erase, mem_powersetCard, mem_compl]
    tauto
  rw [h1, card_product, card_erase_of_mem (mem_powersetCard.2 ⟨hS₀, hS₀card⟩),
    card_powersetCard, card_compl, Fintype.card_fin, he]
  have h2 : k.choose (k - 1) = k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.choose_succ_self_right]
  rw [h2]

/-- **Proposition 1.4, assuming the construction of the factors** (`Prop14Construction`). -/
theorem proposition_1_4_of_construction (hcon : Prop14Construction) : Proposition_1_4 := by
  classical
  intro k hk N
  obtain ⟨q₀, hq₀⟩ := hcon k hk
  obtain ⟨e, S₀, he, hS₀, hS₀card, G, hlen, hdisjG, hmem, hnot⟩ := hq₀ (max q₀ N) (le_max_left _ _)
  refine ⟨(k.factorial + 1) * (1 + max q₀ N * k.factorial), ?_, admissible_prop_1_4 (by omega) _,
    Prop14Index k e S₀, inferInstance, G, card_prop14Index (by omega) he hS₀ hS₀card, hlen,
    hdisjG, ?_⟩
  · -- `n ≥ N`
    have h1 : N ≤ max q₀ N := le_max_right _ _
    have h2 : 1 ≤ k.factorial := Nat.factorial_pos k
    calc N ≤ max q₀ N := h1
      _ ≤ max q₀ N * k.factorial := Nat.le_mul_of_pos_right _ h2
      _ ≤ 1 + max q₀ N * k.factorial := Nat.le_add_left _ _
      _ ≤ (k.factorial + 1) * (1 + max q₀ N * k.factorial) :=
          Nat.le_mul_of_pos_left _ (by omega)
  · -- no decomposition of `K_n^{(k)}` into factors contains all the factors `G_{S,x}`
    rintro ⟨𝒟, h𝒟, hdisj, hcover, hall⟩
    refine no_decomposition_of_blocked_edge (k := k) (by omega) he
      (fun S => S ≠ S₀) ?_ (univ.image fun i => (G i).edges) 𝒟 h𝒟 hdisj hcover ?_ ?_ ?_
    · intro S S' _ _ _ _ hne
      by_contra hcon'
      rw [not_or, not_not, not_not] at hcon'
      exact hne (hcon'.1.trans hcon'.2.symm)
    · intro D hD
      obtain ⟨i, -, rfl⟩ := mem_image.1 hD
      exact hall i
    · intro D hD
      obtain ⟨i, -, rfl⟩ := mem_image.1 hD
      exact hnot i
    · intro S hS hSe hScard x hx
      exact ⟨(G ⟨(S, x), hSe, hScard, hS, hx⟩).edges, mem_image_of_mem _ (mem_univ _),
        hmem ⟨(S, x), hSe, hScard, hS, hx⟩⟩

end TCF
