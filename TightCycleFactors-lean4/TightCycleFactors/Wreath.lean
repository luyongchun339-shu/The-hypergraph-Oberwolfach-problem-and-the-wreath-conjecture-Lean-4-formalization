/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Wreath.lean`: the facts about wreaths stated (without proof) in Section 1, after the
definition of a wreath, and used in the proof of Corollary 1.3 in Section 7:

* "The edges start at the vertices `v_j` with `g ∣ j`, so every vertex lies in exactly `k/g`
  edges of the wreath."
* "In general, grouping the edges `{v_j, …, v_{j+k-1}}` of a tight Hamilton cycle by the
  residue of `j` modulo `g` splits the cycle into `g` wreaths."
* "A wreath is a perfect matching when `k` divides `n`, and a tight Hamilton cycle when `g = 1`
  and `n ≥ k+1`."
-/
module

public import TightCycleFactors.Lemmas
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Int.GCD

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF

variable {V : Type*} [DecidableEq V]

/-! ## Arithmetic of the starting positions of a wreath -/

section Positions

variable {n : ℕ} (k : ℕ)

/-- "The edges start at the vertices `v_j` with `g ∣ j`" (first half): every starting
position `i k` (modulo `n`) is a multiple of `g = gcd(n, k)`. -/
lemma gcd_dvd_val_mul (i : ℕ) : Nat.gcd n k ∣ ((i * k : ℕ) : ZMod n).val := by
  rw [ZMod.val_natCast]
  exact (Nat.dvd_mod_iff (Nat.gcd_dvd_left n k)).2
    (Dvd.dvd.mul_left (Nat.gcd_dvd_right n k) i)

/-- "The edges start at the vertices `v_j` with `g ∣ j`" (second half): every multiple of
`g = gcd(n, k)` modulo `n` is a starting position `i k` with `0 ≤ i < n / g`. -/
lemma exists_mul_eq_of_gcd_dvd_val [NeZero n] (x : ZMod n) (hx : Nat.gcd n k ∣ x.val) :
    ∃ i < n / Nat.gcd n k, ((i * k : ℕ) : ZMod n) = x := by
  have hgpos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k (NeZero.pos n)
  obtain ⟨m, hm⟩ := hx
  -- Bézout: `g = k β` in `ZMod n`
  have hbez : ((Nat.gcd n k : ℕ) : ZMod n) =
      (k : ZMod n) * ((Nat.gcdB n k : ℤ) : ZMod n) := by
    have h2 := congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab n k)
    push_cast at h2
    simpa using h2
  set s : ℕ := ((Nat.gcdB n k : ℤ) : ZMod n).val with hs
  have hs' : ((s : ℕ) : ZMod n) = ((Nat.gcdB n k : ℤ) : ZMod n) := ZMod.natCast_zmod_val _
  have hq : 0 < n / Nat.gcd n k :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n k)) hgpos
  refine ⟨(m * s) % (n / Nat.gcd n k), Nat.mod_lt _ hq, ?_⟩
  have hdiv : ((n / Nat.gcd n k * k : ℕ) : ZMod n) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    obtain ⟨k', hk'⟩ := Nat.gcd_dvd_right n k
    refine ⟨k', ?_⟩
    calc n / Nat.gcd n k * k = n / Nat.gcd n k * (Nat.gcd n k * k') := by rw [← hk']
      _ = n / Nat.gcd n k * Nat.gcd n k * k' := by rw [mul_assoc]
      _ = n * k' := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left n k)]
  have e : m * s * k = n / Nat.gcd n k * k * (m * s / (n / Nat.gcd n k)) +
      (m * s) % (n / Nat.gcd n k) * k := by
    have h := Nat.div_add_mod (m * s) (n / Nat.gcd n k)
    calc m * s * k
        = (n / Nat.gcd n k * (m * s / (n / Nat.gcd n k)) + m * s % (n / Nat.gcd n k)) * k := by
          rw [h]
      _ = _ := by ring
  have h1 : (((m * s) % (n / Nat.gcd n k) * k : ℕ) : ZMod n) = ((m * s * k : ℕ) : ZMod n) := by
    rw [e, Nat.cast_add, Nat.cast_mul (n / Nat.gcd n k * k), hdiv, zero_mul, zero_add]
  rw [h1]
  have h2 : ((m * s * k : ℕ) : ZMod n) = ((Nat.gcd n k * m : ℕ) : ZMod n) := by
    push_cast
    rw [hs', hbez]
    ring
  rw [h2, ← hm, ZMod.natCast_zmod_val]

/-- The number of `j < k` in a given residue class modulo `g`, when `g ∣ k`, is `k / g`. -/
lemma card_filter_mod_eq {g : ℕ} (hg : 0 < g) (hgk : g ∣ k) (r : ℕ) :
    ((range k).filter fun j => j % g = r % g).card = k / g := by
  obtain ⟨q, rfl⟩ := hgk
  rw [Nat.mul_div_cancel_left q hg]
  have key : ((range (g * q)).filter fun j => j % g = r % g) =
      (range q).image fun m => r % g + g * m := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hj, hjr⟩
      refine ⟨j / g, Nat.div_lt_of_lt_mul hj, ?_⟩
      rw [← hjr]
      exact Nat.mod_add_div j g
    · rintro ⟨m, hm, rfl⟩
      refine ⟨?_, ?_⟩
      · have h1 : r % g < g := Nat.mod_lt r hg
        have h2 : g * (m + 1) ≤ g * q := Nat.mul_le_mul_left g hm
        rw [mul_add, mul_one] at h2
        omega
      · rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  rw [key, card_image_of_injective, card_range]
  intro a b hab
  have h : g * a = g * b := by
    have hab' : r % g + g * a = r % g + g * b := hab
    omega
  exact Nat.eq_of_mul_eq_mul_left hg h

end Positions

/-! ## Wreaths -/

section Wreath

variable {n k : ℕ}

/-- The cyclic order `c` rotated by `ρ`: `v_j ↦ v_{j+ρ}`. -/
def shiftOrder (c : ZMod n → V) (ρ : ZMod n) : ZMod n → V :=
  fun x => c (x + ρ)

lemma shiftOrder_bijective {c : ZMod n → V} (hc : Function.Bijective c) (ρ : ZMod n) :
    Function.Bijective (shiftOrder c ρ) :=
  hc.comp (Equiv.addRight ρ).bijective

lemma cycWindow_shiftOrder (k : ℕ) (c : ZMod n → V) (ρ x : ZMod n) :
    cycWindow k (shiftOrder c ρ) x = cycWindow k c (x + ρ) := by
  ext v
  simp only [mem_cycWindow, shiftOrder]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by rw [add_right_comm]⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by rw [add_right_comm]⟩

lemma mem_wreathEdges {c : ZMod n → V} {e : Finset V} :
    e ∈ wreathEdges k c ↔ ∃ i < n / Nat.gcd n k, cycWindow k c ((i * k : ℕ) : ZMod n) = e := by
  simp [wreathEdges]

/-- A wreath on `n ≥ k` vertices is a `k`-graph. -/
lemma isKGraph_wreathEdges {c : ZMod n → V} (hc : Function.Injective c) (hk : k ≤ n) :
    IsKGraph k (wreathEdges k c) := by
  intro e he
  obtain ⟨i, -, rfl⟩ := mem_wreathEdges.1 he
  exact card_cycWindow hc hk _

/-- The edges of a wreath are windows of its cyclic order. -/
lemma wreathEdges_subset_cycEdges [NeZero n] (c : ZMod n → V) :
    wreathEdges k c ⊆ cycEdges k c := by
  intro e he
  obtain ⟨i, -, rfl⟩ := mem_wreathEdges.1 he
  exact mem_cycEdges.2 ⟨_, rfl⟩

/-- "Every vertex lies in exactly `k/g` edges of the wreath." -/
lemma degree_wreathEdges_singleton [NeZero n] (hk0 : 0 < k) (hkn : k ≤ n) {c : ZMod n → V}
    (hc : Function.Injective c) (y : ZMod n) :
    degree (wreathEdges k c) {c y} = k / Nat.gcd n k := by
  have hgpos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k (NeZero.pos n)
  -- the edges through `c y` are the windows starting at `y - j`, `j < k`, `g ∣ y - j`
  have key : ((wreathEdges k c).filter fun e => {c y} ⊆ e) =
      ((range k).filter fun j : ℕ => Nat.gcd n k ∣ (y - (j : ZMod n)).val).image
        fun j : ℕ => cycWindow k c (y - (j : ZMod n)) := by
    ext e
    simp only [mem_filter, singleton_subset_iff, mem_image, mem_range, mem_wreathEdges]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hv⟩
      obtain ⟨j, hj, hjx⟩ := mem_cycWindow.1 hv
      have hy : ((i * k : ℕ) : ZMod n) = y - (j : ZMod n) := by
        rw [← hc hjx]
        ring
      refine ⟨j, ⟨hj, ?_⟩, by rw [hy]⟩
      rw [← hy]
      exact gcd_dvd_val_mul k i
    · rintro ⟨j, ⟨hj, hdvd⟩, rfl⟩
      obtain ⟨i, hi, hik⟩ := exists_mul_eq_of_gcd_dvd_val k _ hdvd
      exact ⟨⟨i, hi, by rw [hik]⟩, mem_cycWindow.2 ⟨j, hj, by rw [sub_add_cancel]⟩⟩
  -- `g ∣ (y - j).val` iff `j ≡ y.val (mod g)`
  have hres : ∀ j : ℕ, Nat.gcd n k ∣ (y - (j : ZMod n)).val ↔
      j % Nat.gcd n k = y.val % Nat.gcd n k := by
    intro j
    have h1 : (((y - (j : ZMod n)).val + j : ℕ) : ZMod n) = y := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, sub_add_cancel]
    have h2 : ((y - (j : ZMod n)).val + j) % n = y.val := by
      rw [← ZMod.val_natCast, h1]
    have h3 : ((y - (j : ZMod n)).val + j) % Nat.gcd n k = y.val % Nat.gcd n k := by
      rw [← h2, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left n k)]
    constructor
    · intro hd
      rw [← h3, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]
    · intro hj
      have h4 : (y - (j : ZMod n)).val + j ≡ 0 + j [MOD Nat.gcd n k] := by
        rw [zero_add]
        exact h3.trans hj.symm
      exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_right_cancel' j h4)
  unfold degree
  rw [key]
  by_cases hkn' : k < n
  · rw [card_image_of_injOn]
    · rw [filter_congr (fun j _ => hres j)]
      exact card_filter_mod_eq k hgpos (Nat.gcd_dvd_right n k) y.val
    · intro a ha b hb hab
      rw [mem_coe, mem_filter, mem_range] at ha hb
      have h1 := cycWindow_injective hc hk0 hkn' hab
      have h2 : (a : ZMod n) = b := by simpa using h1
      exact natCast_inj_of_lt (ha.1.trans hkn') (hb.1.trans hkn') h2
  · -- `k = n`: the wreath consists of a single edge
    have hkn'' : k = n := le_antisymm hkn (not_lt.1 hkn')
    subst hkn''
    rw [Nat.gcd_self, Nat.div_self hk0]
    have hfil : ((range k).filter fun j : ℕ => k ∣ (y - (j : ZMod k)).val) = {y.val} := by
      ext j
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hj, hd⟩
        have h0 : (y - (j : ZMod k)).val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _)
        have h1 : y = (j : ZMod k) := by
          have := (ZMod.val_eq_zero _).1 h0
          exact sub_eq_zero.1 this
        rw [h1, ZMod.val_natCast_of_lt hj]
      · rintro rfl
        refine ⟨ZMod.val_lt y, ?_⟩
        rw [ZMod.natCast_zmod_val, sub_self, ZMod.val_zero]
        exact dvd_zero _
    rw [hfil, image_singleton, card_singleton]

lemma wreathEdges_shiftOrder (c : ZMod n → V) (ρ : ZMod n) :
    wreathEdges k (shiftOrder c ρ) =
      (range (n / Nat.gcd n k)).image fun i : ℕ => cycWindow k c (((i * k : ℕ) : ZMod n) + ρ) := by
  unfold wreathEdges
  apply image_congr
  intro i _
  exact cycWindow_shiftOrder k c ρ _

/-- "Grouping the edges `{v_j, …, v_{j+k-1}}` of a tight Hamilton cycle by the residue of `j`
modulo `g` splits the cycle into `g` wreaths": the wreaths of the rotated cyclic orders
`v_{j+ρ}`, `0 ≤ ρ < g`, cover all edges of the cycle. -/
lemma biUnion_wreathEdges_shiftOrder [NeZero n] (c : ZMod n → V) :
    ((range (Nat.gcd n k)).biUnion fun ρ : ℕ => wreathEdges k (shiftOrder c (ρ : ZMod n))) =
      cycEdges k c := by
  have hgpos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k (NeZero.pos n)
  ext e
  simp only [mem_biUnion, mem_range, wreathEdges_shiftOrder, mem_image, mem_cycEdges]
  constructor
  · rintro ⟨ρ, -, i, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩
    have hρ : x.val % Nat.gcd n k < Nat.gcd n k := Nat.mod_lt _ hgpos
    have hle : x.val % Nat.gcd n k ≤ x.val := Nat.mod_le _ _
    have hlt : x.val - x.val % Nat.gcd n k < n :=
      lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt x)
    have hx : x - ((x.val % Nat.gcd n k : ℕ) : ZMod n) =
        ((x.val - x.val % Nat.gcd n k : ℕ) : ZMod n) := by
      rw [Nat.cast_sub hle, ZMod.natCast_zmod_val]
    have hdvd : Nat.gcd n k ∣ (x - ((x.val % Nat.gcd n k : ℕ) : ZMod n)).val := by
      rw [hx, ZMod.val_natCast_of_lt hlt]
      exact Nat.dvd_sub_mod _
    obtain ⟨i, hi, hik⟩ := exists_mul_eq_of_gcd_dvd_val k _ hdvd
    exact ⟨x.val % Nat.gcd n k, hρ, i, hi, by rw [hik, sub_add_cancel]⟩

/-- The `g` wreaths into which a tight Hamilton cycle splits are pairwise edge-disjoint. -/
lemma disjoint_wreathEdges_shiftOrder [NeZero n] (hk0 : 0 < k) (hkn : k < n) {c : ZMod n → V}
    (hc : Function.Injective c) {ρ ρ' : ℕ} (hρ : ρ < Nat.gcd n k) (hρ' : ρ' < Nat.gcd n k)
    (hne : ρ ≠ ρ') :
    Disjoint (wreathEdges k (shiftOrder c (ρ : ZMod n)))
      (wreathEdges k (shiftOrder c (ρ' : ZMod n))) := by
  rw [disjoint_left]
  intro e he he'
  rw [wreathEdges_shiftOrder, mem_image] at he he'
  obtain ⟨i, -, rfl⟩ := he
  obtain ⟨i', -, hi'⟩ := he'
  have h1 := cycWindow_injective hc hk0 hkn hi'
  have h2 : ((i' * k + ρ' : ℕ) : ZMod n) = ((i * k + ρ : ℕ) : ZMod n) := by
    push_cast
    push_cast at h1
    exact h1
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  have h3 : (i' * k + ρ') % Nat.gcd n k = (i * k + ρ) % Nat.gcd n k := by
    rw [← Nat.mod_mod_of_dvd (i' * k + ρ') (Nat.gcd_dvd_left n k), h2,
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left n k)]
  obtain ⟨k', hk'⟩ := Nat.gcd_dvd_right n k
  have h4 : ∀ (a b : ℕ), (a * k + b) % Nat.gcd n k = b % Nat.gcd n k := by
    intro a b
    have : a * k + b = Nat.gcd n k * (a * k') + b := by
      conv_lhs => rw [hk']
      ring
    rw [this, Nat.mul_add_mod_self_left]
  rw [h4, h4, Nat.mod_eq_of_lt hρ, Nat.mod_eq_of_lt hρ'] at h3
  exact hne h3.symm

end Wreath

/-! ## Tight Hamilton cycles as factors -/

section Hamilton

variable {n k : ℕ}

/-- The factor consisting of a single cycle, with cyclic order `c`.
"A factor consisting of a single cycle is a tight Hamilton cycle." -/
def hamFactor (hn : k + 1 ≤ n) (c : ZMod n → V) (hc : Function.Bijective c) :
    TightCycleFactor k V where
  numCycles := 1
  len := fun _ => n
  le_len := fun _ => hn
  cyc := fun _ => c
  bijective := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ h
      have hxy : x = y := hc.1 h
      have hij : i = j := Subsingleton.elim i j
      subst hij
      subst hxy
      rfl
    · intro v
      obtain ⟨x, hx⟩ := hc.2 v
      exact ⟨⟨0, x⟩, hx⟩

lemma hamFactor_edges (hn : k + 1 ≤ n) (c : ZMod n → V) (hc : Function.Bijective c) :
    (hamFactor hn c hc).edges = cycEdges k c := by
  unfold TightCycleFactor.edges
  ext e
  simp only [mem_biUnion, mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩

lemma hamFactor_allCyclesGE (hn : k + 1 ≤ n) (c : ZMod n → V) (hc : Function.Bijective c) :
    (hamFactor hn c hc).AllCyclesGE n :=
  fun _ => le_rfl

/-- A copy of a tight Hamilton cycle is the tight Hamilton cycle of another cyclic order. -/
lemma IsCopy.exists_cycEdges_of_hamFactor (hn : k + 1 ≤ n) (c : ZMod n → V)
    (hc : Function.Bijective c) {P : Finset (Finset V)}
    (hP : IsCopy P (hamFactor hn c hc).edges) :
    ∃ c' : ZMod n → V, Function.Bijective c' ∧ P = cycEdges k c' := by
  obtain ⟨φ, rfl⟩ := hP
  refine ⟨fun y => φ (c y), φ.bijective.comp hc, ?_⟩
  rw [hamFactor_edges, cycEdges_map]

/-- A tight cycle through all `n` vertices has a bijective cyclic order. -/
lemma IsTightHamiltonCycle.exists_bijective [Fintype V] {C : Finset (Finset V)}
    (hC : IsTightHamiltonCycle k C) :
    k + 1 ≤ Fintype.card V ∧
      ∃ c : ZMod (Fintype.card V) → V, Function.Bijective c ∧ C = cycEdges k c := by
  obtain ⟨hk, c, hc, rfl⟩ := hC
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  refine ⟨hk, c, ?_, rfl⟩
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨hc, ZMod.card _⟩

end Hamilton

/-! ## Families of pairwise edge-disjoint wreaths -/

section Family

variable [Fintype V] {k : ℕ}

/-- `𝒲` is a set of pairwise edge-disjoint wreaths whose union is `U`. -/
def IsWreathFamily (k : ℕ) (𝒲 : Finset (Finset (Finset V))) (U : Finset (Finset V)) : Prop :=
  (∀ W ∈ 𝒲, IsWreath k W) ∧ (𝒲 : Set (Finset (Finset V))).PairwiseDisjoint id ∧
    𝒲.biUnion id = U

lemma hasWreathDecomposition_iff {H : Finset (Finset V)} :
    HasWreathDecomposition k H ↔ ∃ 𝒲, IsWreathFamily k 𝒲 H :=
  Iff.rfl

lemma isWreathFamily_singleton {W : Finset (Finset V)} (hW : IsWreath k W) :
    IsWreathFamily k {W} W := by
  refine ⟨?_, ?_, ?_⟩
  · intro W' hW'
    rw [mem_singleton] at hW'
    rw [hW']
    exact hW
  · rw [coe_singleton]
    exact Set.pairwiseDisjoint_singleton _ _
  · rw [singleton_biUnion]
    rfl

lemma isWreathFamily_empty : IsWreathFamily k (∅ : Finset (Finset (Finset V))) ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · intro W hW
    exact (notMem_empty _ hW).elim
  · rw [coe_empty]
    exact Set.pairwiseDisjoint_empty
  · rfl

/-- A union of wreath families with pairwise disjoint supports is a wreath family. -/
lemma isWreathFamily_biUnion {J : Type*} (s : Finset J)
    (𝒲 : J → Finset (Finset (Finset V))) (U : J → Finset (Finset V))
    (h : ∀ j ∈ s, IsWreathFamily k (𝒲 j) (U j))
    (hU : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j)) :
    IsWreathFamily k (s.biUnion 𝒲) (s.biUnion U) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro W hW
    obtain ⟨j, hj, hWj⟩ := mem_biUnion.1 hW
    exact (h j hj).1 W hWj
  · intro W hW W' hW' hne
    rw [mem_coe] at hW hW'
    obtain ⟨i, hi, hWi⟩ := mem_biUnion.1 hW
    obtain ⟨j, hj, hWj⟩ := mem_biUnion.1 hW'
    by_cases hij : i = j
    · subst hij
      exact (h i hi).2.1 hWi hWj hne
    · have h1 : W ⊆ U i := by
        rw [← (h i hi).2.2]
        exact subset_biUnion_of_mem id hWi
      have h2 : W' ⊆ U j := by
        rw [← (h j hj).2.2]
        exact subset_biUnion_of_mem id hWj
      exact disjoint_of_subset_left h1 (disjoint_of_subset_right h2 (hU i hi j hj hij))
  · ext e
    simp only [mem_biUnion, id]
    constructor
    · rintro ⟨W, ⟨j, hj, hWj⟩, heW⟩
      refine ⟨j, hj, ?_⟩
      rw [← (h j hj).2.2]
      exact mem_biUnion.2 ⟨W, hWj, heW⟩
    · rintro ⟨j, hj, hej⟩
      rw [← (h j hj).2.2] at hej
      obtain ⟨W, hWj, heW⟩ := mem_biUnion.1 hej
      exact ⟨W, ⟨j, hj, hWj⟩, heW⟩

/-- The union of two wreath families with disjoint supports is a wreath family. -/
lemma IsWreathFamily.union {𝒲₁ 𝒲₂ : Finset (Finset (Finset V))} {U₁ U₂ : Finset (Finset V)}
    (h₁ : IsWreathFamily k 𝒲₁ U₁) (h₂ : IsWreathFamily k 𝒲₂ U₂) (hU : Disjoint U₁ U₂) :
    IsWreathFamily k (𝒲₁ ∪ 𝒲₂) (U₁ ∪ U₂) := by
  have h := isWreathFamily_biUnion (k := k) (univ : Finset Bool)
    (fun b => if b then 𝒲₁ else 𝒲₂) (fun b => if b then U₁ else U₂)
    (by
      intro b _
      cases b
      · exact h₂
      · exact h₁)
    (by
      intro a _ b _ hab
      cases a <;> cases b
      · exact (hab rfl).elim
      · exact hU.symm
      · exact hU
      · exact (hab rfl).elim)
  have e1 : ((univ : Finset Bool).biUnion fun b => if b then 𝒲₁ else 𝒲₂) = 𝒲₁ ∪ 𝒲₂ := by
    ext W
    simp
  have e2 : ((univ : Finset Bool).biUnion fun b => if b then U₁ else U₂) = U₁ ∪ U₂ := by
    ext W
    simp
  rw [e1, e2] at h
  exact h

/-- A wreath is `(k/g)`-regular, where `g = gcd(n, k)`. -/
lemma IsWreath.degree_singleton (hk0 : 0 < k) {W : Finset (Finset V)} (hW : IsWreath k W)
    (v : V) : degree W {v} = k / Nat.gcd (Fintype.card V) k := by
  obtain ⟨hkn, c, hc, rfl⟩ := hW
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  obtain ⟨y, rfl⟩ := hc.2 v
  exact degree_wreathEdges_singleton hk0 hkn hc.1 y

/-- A nonempty set of vertices lies in at most `k` edges of a wreath. -/
lemma IsWreath.degree_le (hk0 : 0 < k) {W : Finset (Finset V)} (hW : IsWreath k W)
    {S : Finset V} (hS : S.Nonempty) : degree W S ≤ k := by
  obtain ⟨v, hv⟩ := hS
  calc degree W S ≤ degree W {v} := degree_anti _ (singleton_subset_iff.2 hv)
    _ = k / Nat.gcd (Fintype.card V) k := hW.degree_singleton hk0 v
    _ ≤ k := Nat.div_le_self _ _

lemma IsWreath.isKGraph {W : Finset (Finset V)} (hW : IsWreath k W) : IsKGraph k W := by
  obtain ⟨hkn, c, hc, rfl⟩ := hW
  exact isKGraph_wreathEdges hc.1 hkn

/-- The first `b ≤ g` of the `g` wreaths of a tight Hamilton cycle form a wreath family. -/
lemma isWreathFamily_shiftOrder (hk0 : 0 < k) (hkn : k < Fintype.card V)
    {c : ZMod (Fintype.card V) → V} (hc : Function.Bijective c) {b : ℕ}
    (hb : b ≤ Nat.gcd (Fintype.card V) k) :
    IsWreathFamily k
      ((range b).biUnion fun ρ : ℕ =>
        {wreathEdges k (shiftOrder c (ρ : ZMod (Fintype.card V)))})
      ((range b).biUnion fun ρ : ℕ =>
        wreathEdges k (shiftOrder c (ρ : ZMod (Fintype.card V)))) := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  apply isWreathFamily_biUnion
  · intro ρ _
    exact isWreathFamily_singleton ⟨hkn.le, _, shiftOrder_bijective hc _, rfl⟩
  · intro ρ hρ ρ' hρ' hne
    rw [mem_range] at hρ hρ'
    exact disjoint_wreathEdges_shiftOrder hk0 hkn hc.1 (hρ.trans_le hb) (hρ'.trans_le hb) hne

/-- "Grouping the edges of a tight Hamilton cycle by the residue of `j` modulo `g` splits the
cycle into `g` wreaths." -/
theorem isWreathFamily_cycEdges (hk0 : 0 < k) (hkn : k < Fintype.card V)
    {c : ZMod (Fintype.card V) → V} (hc : Function.Bijective c) :
    ∃ 𝒲 : Finset (Finset (Finset V)), IsWreathFamily k 𝒲 (cycEdges k c) := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  have h := isWreathFamily_shiftOrder hk0 hkn hc (le_refl (Nat.gcd (Fintype.card V) k))
  rw [biUnion_wreathEdges_shiftOrder] at h
  exact ⟨_, h⟩

end Family

end TCF
