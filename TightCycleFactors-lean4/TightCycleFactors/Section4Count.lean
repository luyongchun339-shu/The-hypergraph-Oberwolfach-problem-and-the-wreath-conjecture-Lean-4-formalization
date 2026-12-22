/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section4Count.lean`: Section 4 of the paper, "Proof of Lemma 3.1" — the counting facts
about the labels of the chosen rows and about the placements of the template.

* **Labels.**  "The *label* `ℓ(r)` of a chosen row `r` is the residue of `r_1 + ⋯ + r_{k-1}`
  modulo `T`, which is well defined, since `T` divides `m`.  If all coordinates of `r` but one are
  fixed, then every element of `Z_T` is the label for exactly `m/T` values of the remaining
  coordinate.  In particular, every label is received by exactly `B/T` chosen rows."
  (`label`, `card_filter_natCast_eq`, `card_label_eq`; here `B/T = m^{k-2} · (m/T)`.)

* **Placements.**  "An edge of colour `X` lies in `b(u-1)_{b-1}` such placements, so the weights
  of the placements which contain it sum to `1`.  …  The edge of colour `P` on `e` lies in
  `b k! (u-k)_{b-k}` such placements with row `r`, whose weights sum to `u k!/(u)_k = w_u`."
  A placement with row `r` whose edges of colour `X` belong to the host is a cyclic order of `b`
  distinct vertices of `I(r)`, that is, an injective map `c : ZMod b ↪ V` with values in `I(r)`.
  The two counts are established in the equivalent forms
  `u · #{c : v ∈ c} = b (u)_b` (`card_cycles_through`) and
  `\binom uk · #{c : e is a window of c} = b (u)_b` (`card_cycles_window`),
  by double counting and symmetry instead of an explicit enumeration; the consequences for the
  weight `u/(b (u)_b)` of the paper are `wt4_mul_through` and `wt4_mul_window`.
-/
module

public import TightCycleFactors.Lemmas
public import TightCycleFactors.Section8c
public import TightCycleFactors.Section2Statements
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.ZMod.Basic

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section4

/-! ## Labels -/

/-- "The *label* `ℓ(r)` of a chosen row `r` is the residue of `r_1 + ⋯ + r_{k-1}` modulo `T`".
The coordinates of the row `r` are elements of `Fin m` (representatives of the elements of
`Z_m`); the label is well defined on `Z_m^{k-1}` when `T` divides `m`. -/
def label (T : ℕ) {k m : ℕ} (r : Fin (k - 1) → Fin m) : ZMod T :=
  ((∑ i, (r i : ℕ) : ℕ) : ZMod T)

lemma label_eq_add {T k m : ℕ} (r : Fin (k - 1) → Fin m) (i₀ : Fin (k - 1)) :
    label T r = ((r i₀ : ℕ) : ZMod T) +
      ((∑ i : {i // i ≠ i₀}, (r i : ℕ) : ℕ) : ZMod T) := by
  unfold label
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀, Nat.cast_add]

/-- The label of a row as a function of one coordinate: `ℓ = x + d`, where `d` is "the residue of
the sum of [the other coordinates] modulo `T`". -/
lemma label_update {T k m : ℕ} (r : Fin (k - 1) → Fin m) (i₀ : Fin (k - 1)) (y : Fin m) :
    label T (Function.update r i₀ y) = ((y : ℕ) : ZMod T) +
      ((∑ i : {i // i ≠ i₀}, (r i : ℕ) : ℕ) : ZMod T) := by
  rw [label_eq_add _ i₀, Function.update_self]
  congr 2
  apply sum_congr rfl
  intro i _
  rw [Function.update_of_ne i.2]

lemma card_filter_mod {T m r : ℕ} (hT : 0 < T) (hTm : T ∣ m) (hr : r < T) :
    (univ.filter fun y : Fin m => (y : ℕ) % T = r).card = m / T := by
  obtain ⟨q, rfl⟩ := hTm
  rw [Nat.mul_div_cancel_left q hT]
  let g : Fin q → Fin (T * q) := fun j => ⟨r + T * (j : ℕ), by
    have h := j.2
    calc r + T * (j : ℕ) < T * ((j : ℕ) + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ T * q := Nat.mul_le_mul_left T (by omega)⟩
  have hg : Function.Injective g := by
    intro j j' h
    have h1 : r + T * (j : ℕ) = r + T * (j' : ℕ) := congrArg Fin.val h
    have h2 : T * (j : ℕ) = T * (j' : ℕ) := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hT h2)
  have hset : (univ.filter fun y : Fin (T * q) => (y : ℕ) % T = r) = univ.image g := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hy
      have hdiv : (y : ℕ) / T < q := Nat.div_lt_of_lt_mul y.2
      refine ⟨⟨(y : ℕ) / T, hdiv⟩, Fin.ext ?_⟩
      show r + T * ((y : ℕ) / T) = (y : ℕ)
      rw [← hy]
      exact Nat.mod_add_div _ _
    · rintro ⟨j, rfl⟩
      show (r + T * (j : ℕ)) % T = r
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [hset, card_image_of_injective _ hg, card_univ, Fintype.card_fin]

/-- "every element of `Z_T` is the label for exactly `m/T` values of the remaining
coordinate": every residue modulo `T` belongs to exactly `m/T` elements of `Z_m`. -/
lemma card_filter_natCast_eq {T m : ℕ} [NeZero T] (hTm : T ∣ m) (c : ZMod T) :
    (univ.filter fun y : Fin m => ((y : ℕ) : ZMod T) = c).card = m / T := by
  have hT : 0 < T := Nat.pos_of_ne_zero (NeZero.ne T)
  rw [← card_filter_mod hT hTm (ZMod.val_lt c)]
  congr 1
  apply filter_congr
  intro y _
  constructor
  · intro h
    have h1 := congrArg ZMod.val h
    rwa [ZMod.val_natCast] at h1
  · intro h
    rw [← ZMod.natCast_zmod_val c, ← h, ZMod.natCast_mod]

/-- "In particular, every label is received by exactly `B/T` chosen rows", where
`B/T = m^{k-2} · (m/T)`. -/
lemma card_label_eq {T k m : ℕ} [NeZero T] (hk : 2 ≤ k) (hTm : T ∣ m) (j : ZMod T) :
    (univ.filter fun r : Fin (k - 1) → Fin m => label T r = j).card =
      m ^ (k - 2) * (m / T) := by
  classical
  let i₀ : Fin (k - 1) := ⟨0, by omega⟩
  -- the map which forgets the coordinate `i₀`
  let f : (Fin (k - 1) → Fin m) → ({i // i ≠ i₀} → Fin m) := fun r i => r i
  rw [card_eq_sum_card_fiberwise (f := f)
    (s := univ.filter fun r : Fin (k - 1) → Fin m => label T r = j) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))]
  have h2 : ∀ ρ : {i // i ≠ i₀} → Fin m,
      ((univ.filter fun r : Fin (k - 1) → Fin m => label T r = j).filter
        fun r => f r = ρ).card = m / T := by
    intro ρ
    rw [← card_filter_natCast_eq hTm
      (j - ((∑ i : {i // i ≠ i₀}, (ρ i : ℕ) : ℕ) : ZMod T))]
    apply card_nbij' (fun r => r i₀)
      (fun y i => if h : i = i₀ then y else ρ ⟨i, h⟩)
    · intro r hr
      rw [mem_coe, mem_filter, mem_filter] at hr
      rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have h1 := hr.1.2
      rw [label_eq_add r i₀] at h1
      have h3 : ∀ i : {i // i ≠ i₀}, r i = ρ i := fun i => congrFun hr.2 i
      simp only [h3] at h1
      rw [← h1]
      ring
    · intro y hy
      rw [mem_coe, mem_filter] at hy
      rw [mem_coe, mem_filter, mem_filter]
      have hf : (f fun i => if h : i = i₀ then y else ρ ⟨i, h⟩) = ρ := by
        funext i
        show (if h : (i : Fin (k - 1)) = i₀ then y else ρ ⟨i, h⟩) = ρ i
        rw [dite_eq_right i.2]
      refine ⟨⟨mem_univ _, ?_⟩, hf⟩
      rw [label_eq_add _ i₀]
      have h3 : ∀ i : {i // i ≠ i₀},
          (if h : (i : Fin (k - 1)) = i₀ then y else ρ ⟨i, h⟩) = ρ i := by
        intro i
        rw [dite_eq_right i.2]
      simp only [h3, ↓reduceDIte]
      rw [hy.2]
      ring
    · intro r hr
      rw [mem_coe, mem_filter] at hr
      funext i
      by_cases h : i = i₀
      · subst h
        simp
      · show (if h : i = i₀ then r i₀ else ρ ⟨i, h⟩) = r i
        rw [dite_eq_right h, ← hr.2]
    · intro y _
      show (if h : i₀ = i₀ then y else ρ ⟨i₀, h⟩) = y
      rw [dite_eq_left rfl]
  rw [sum_congr rfl (fun ρ _ => h2 ρ), sum_const, card_univ, smul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have h3 : k - 1 - 1 = k - 2 := by omega
  rw [h3]

/-- The number of rows whose label satisfies `Q` is `B/T` times the number of labels which
satisfy `Q`. -/
lemma card_rows_label {T k m : ℕ} [NeZero T] (hk : 2 ≤ k) (hTm : T ∣ m) (Q : ZMod T → Prop)
    [DecidablePred Q] :
    (univ.filter fun r : Fin (k - 1) → Fin m => Q (label T r)).card =
      m ^ (k - 2) * (m / T) * (univ.filter Q).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := label T)
    (s := univ.filter fun r : Fin (k - 1) → Fin m => Q (label T r)) (t := univ.filter Q)
    (fun r hr => by
      rw [mem_coe, mem_filter] at hr ⊢
      exact ⟨mem_univ _, hr.2⟩)]
  have h : ∀ x ∈ univ.filter Q,
      ((univ.filter fun r : Fin (k - 1) → Fin m => Q (label T r)).filter
        fun r => label T r = x).card = m ^ (k - 2) * (m / T) := by
    intro x hx
    rw [← card_label_eq hk hTm x]
    congr 1
    ext r
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      exact (mem_filter.1 hx).2
  rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_comm]

/-! ## Cyclic orders through a vertex or with a given window -/

section Embeddings

variable {α : Type*} [Fintype α] [DecidableEq α] {b : ℕ} [NeZero b]

/-- Double counting and symmetry: `u · #{c : v ∈ c} = b · (u)_b`, where `c` runs through the
injective maps `Z_b → α` and `u = |α|`. -/
lemma card_embeddings_through (v : α) :
    Fintype.card α * (univ.filter fun c : ZMod b ↪ α => ∃ y, c y = v).card =
      b * (Fintype.card α).descFactorial b := by
  classical
  have hsymm : ∀ v' : α, (univ.filter fun c : ZMod b ↪ α => ∃ y, c y = v').card =
      (univ.filter fun c : ZMod b ↪ α => ∃ y, c y = v).card := by
    intro v'
    apply card_nbij' (fun c => c.trans (Equiv.swap v v').toEmbedding)
      (fun c => c.trans (Equiv.swap v v').toEmbedding)
    · intro c hc
      rw [mem_coe, mem_filter] at hc ⊢
      obtain ⟨y, hy⟩ := hc.2
      exact ⟨mem_univ _, y, by simp [hy]⟩
    · intro c hc
      rw [mem_coe, mem_filter] at hc ⊢
      obtain ⟨y, hy⟩ := hc.2
      exact ⟨mem_univ _, y, by simp [hy]⟩
    · intro c _
      ext y
      simp
    · intro c _
      ext y
      simp
  have hsum : ∑ v' : α, (univ.filter fun c : ZMod b ↪ α => ∃ y, c y = v').card =
      ∑ _c : ZMod b ↪ α, b := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    rw [← card_filter]
    have h1 : (univ.filter fun v' : α => ∃ y, c y = v') = univ.image c := by
      ext v'
      simp
    rw [h1, card_image_of_injective _ c.injective, card_univ, ZMod.card]
  rw [sum_congr rfl (fun v' _ => hsymm v'), sum_const, sum_const, card_univ, card_univ,
    smul_eq_mul, smul_eq_mul, Fintype.card_embedding_eq, ZMod.card] at hsum
  rw [hsum, mul_comm]

/-- Double counting and symmetry: `\binom uk · #{c : e is a window of c} = b · (u)_b`, where
`c` runs through the injective maps `Z_b → α`, `u = |α|`, and `e` is a `k`-subset of `α`. -/
lemma card_embeddings_window {k : ℕ} (hk0 : 0 < k) (hkb : k < b) (e : Finset α)
    (he : e.card = k) :
    (Fintype.card α).choose k *
        (univ.filter fun c : ZMod b ↪ α => ∃ z, cycWindow k c z = e).card =
      b * (Fintype.card α).descFactorial b := by
  classical
  have hle : ∀ e₁ e₂ : Finset α, e₁.card = k → e₂.card = k →
      (univ.filter fun c : ZMod b ↪ α => ∃ z, cycWindow k c z = e₁).card ≤
        (univ.filter fun c : ZMod b ↪ α => ∃ z, cycWindow k c z = e₂).card := by
    intro e₁ e₂ h₁ h₂
    let σ : Equiv.Perm α := (Finset.equivOfCardEq (h₁.trans h₂.symm)).extendSubtype
    have hσ : e₁.map σ.toEmbedding = e₂ := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
        show σ x' ∈ e₂
        rw [Equiv.extendSubtype_apply_of_mem _ x' hx']
        exact Subtype.coe_prop _
      · rw [card_map, h₁, h₂]
    apply card_le_card_of_injOn (fun c => c.trans σ.toEmbedding)
    · intro c hc
      rw [mem_coe, mem_filter] at hc ⊢
      obtain ⟨z, hz⟩ := hc.2
      refine ⟨mem_univ _, z, ?_⟩
      show cycWindow k (fun y => σ (c y)) z = e₂
      rw [cycWindow_map σ k c z, hz, hσ]
    · intro c _ c' _ h
      apply Function.Embedding.ext
      intro y
      exact σ.injective (DFunLike.congr_fun h y)
  have hsymm : ∀ e' ∈ powersetCard k (univ : Finset α),
      (univ.filter fun c : ZMod b ↪ α => ∃ z, cycWindow k c z = e').card =
        (univ.filter fun c : ZMod b ↪ α => ∃ z, cycWindow k c z = e).card :=
    fun e' he' => le_antisymm (hle e' e (mem_powersetCard.1 he').2 he)
      (hle e e' he (mem_powersetCard.1 he').2)
  have hsum : ∑ e' ∈ powersetCard k (univ : Finset α),
      (univ.filter fun c : ZMod b ↪ α => ∃ z, cycWindow k c z = e').card =
        ∑ _c : ZMod b ↪ α, b := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    rw [← card_filter]
    have h1 : ((powersetCard k (univ : Finset α)).filter fun e' => ∃ z, cycWindow k c z = e') =
        univ.image (cycWindow k c) := by
      ext e'
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image, mem_univ]
      constructor
      · rintro ⟨-, z, hz⟩
        exact ⟨z, hz⟩
      · rintro ⟨z, rfl⟩
        exact ⟨card_cycWindow c.injective hkb.le z, z, rfl⟩
    rw [h1, card_image_of_injective _ (cycWindow_injective c.injective hk0 hkb), card_univ,
      ZMod.card]
  rw [sum_congr rfl hsymm, sum_const, sum_const, card_powersetCard, card_univ, card_univ,
    smul_eq_mul, smul_eq_mul, Fintype.card_embedding_eq, ZMod.card] at hsum
  rw [hsum, mul_comm]

end Embeddings

section Cycles

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ} [NeZero b]

/-- The injective maps `Z_b → V` with values in `I` are the injective maps `Z_b → I`. -/
lemma card_filter_embedding_subtype (I : Finset V) (Pr : (ZMod b ↪ V) → Prop)
    [DecidablePred Pr] :
    (univ.filter fun c : ZMod b ↪ V => (∀ y, c y ∈ I) ∧ Pr c).card =
      (univ.filter fun c' : ZMod b ↪ {x // x ∈ I} =>
        Pr (c'.trans (Function.Embedding.subtype fun x => x ∈ I))).card := by
  classical
  symm
  apply card_bij (fun c' _ => c'.trans (Function.Embedding.subtype fun x => x ∈ I))
  · intro c' hc'
    rw [mem_filter] at hc' ⊢
    exact ⟨mem_univ _, fun y => (c' y).2, hc'.2⟩
  · intro c₁ _ c₂ _ h
    apply Function.Embedding.ext
    intro y
    apply Subtype.ext
    exact DFunLike.congr_fun h y
  · intro c hc
    rw [mem_filter] at hc
    set c'' : ZMod b ↪ {x // x ∈ I} :=
      ⟨fun y => ⟨c y, hc.2.1 y⟩, fun y y' h => c.injective (congrArg Subtype.val h)⟩ with hc''
    have h1 : c''.trans (Function.Embedding.subtype fun x => x ∈ I) = c :=
      Function.Embedding.ext fun y => rfl
    refine ⟨c'', ?_, h1⟩
    rw [mem_filter, h1]
    exact ⟨mem_univ _, hc.2.2⟩

/-- "An edge of colour `X` lies in `b(u-1)_{b-1}` such placements": the number `N` of the
cyclic orders of `b` distinct vertices of `I` which contain the vertex `v ∈ I` satisfies
`u N = b (u)_b`, where `u = |I|`. -/
lemma card_cycles_through (I : Finset V) (v : V) (hv : v ∈ I) :
    I.card * (univ.filter fun c : ZMod b ↪ V => (∀ y, c y ∈ I) ∧ ∃ y, c y = v).card =
      b * I.card.descFactorial b := by
  classical
  rw [card_filter_embedding_subtype I (fun c => ∃ y, c y = v)]
  have h := card_embeddings_through (α := {x // x ∈ I}) (b := b) ⟨v, hv⟩
  rw [Fintype.card_coe] at h
  rw [← h]
  congr 2
  apply filter_congr
  intro c' _
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩

/-- "The edge of colour `P` on `e` lies in `b k! (u-k)_{b-k}` such placements with row `r`":
the number `N` of the cyclic orders of `b` distinct vertices of `I` in which the `k`-subset `e`
of `I` is a window satisfies `\binom uk N = b (u)_b`, where `u = |I|`. -/
lemma card_cycles_window {k : ℕ} (hk0 : 0 < k) (hkb : k < b) (I e : Finset V) (heI : e ⊆ I)
    (he : e.card = k) :
    I.card.choose k *
        (univ.filter fun c : ZMod b ↪ V => (∀ y, c y ∈ I) ∧ ∃ z, cycWindow k c z = e).card =
      b * I.card.descFactorial b := by
  classical
  rw [card_filter_embedding_subtype I (fun c => ∃ z, cycWindow k c z = e)]
  set e' : Finset {x // x ∈ I} := univ.filter (fun x => (x : V) ∈ e) with he'
  have he'map : e'.map (Function.Embedding.subtype fun x => x ∈ I) = e := by
    ext x
    simp only [mem_map, he', mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨x', hx', rfl⟩
      exact hx'
    · intro hx
      exact ⟨⟨x, heI hx⟩, hx, rfl⟩
  have he'card : e'.card = k := by rw [← he, ← he'map, card_map]
  have h := card_embeddings_window (α := {x // x ∈ I}) (b := b) hk0 hkb e' he'card
  rw [Fintype.card_coe] at h
  rw [← h]
  congr 2
  apply filter_congr
  intro c' _
  have hwin : ∀ z, cycWindow k (c'.trans (Function.Embedding.subtype fun x => x ∈ I)) z =
      (cycWindow k c' z).map (Function.Embedding.subtype fun x => x ∈ I) := by
    intro z
    rw [map_eq_image]
    exact cycWindow_comp (fun x : {x // x ∈ I} => (x : V)) c' z
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [hwin, ← he'map] at hz
    exact map_injective _ hz
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [hwin, hz, he'map]⟩

/-- A cyclic order of vertices of `I` has no window outside `I`. -/
lemma card_cycles_window_eq_zero {k : ℕ} (I e : Finset V) (h : ¬ e ⊆ I) :
    (univ.filter fun c : ZMod b ↪ V => (∀ y, c y ∈ I) ∧ ∃ z, cycWindow k c z = e).card = 0 := by
  apply card_eq_zero.2
  apply filter_eq_empty_iff.2
  rintro c - ⟨hc, z, rfl⟩
  apply h
  intro x hx
  obtain ⟨j, -, rfl⟩ := mem_cycWindow.1 hx
  exact hc _

/-! ## The weights -/

/-- "every placement whose edges of colour `X` belong to the host receives the weight
`u/(b(u)_b)`", where `(u)_b = u(u-1)⋯(u-b+1)`. -/
noncomputable def wt4 (b u : ℕ) : ℝ :=
  (u : ℝ) / ((b : ℝ) * (u.descFactorial b : ℝ))

lemma descFactorial_pos_real {b u : ℕ} (hbu : b ≤ u) : (0 : ℝ) < (u.descFactorial b : ℝ) := by
  have h : u.descFactorial b ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  exact_mod_cast Nat.pos_of_ne_zero h

/-- "An edge of colour `X` lies in `b(u-1)_{b-1}` such placements, so the weights of the
placements which contain it sum to `1`." -/
lemma wt4_mul_through {u : ℕ} (hbu : b ≤ u) (I : Finset V) (hI : I.card = u) (v : V)
    (hv : v ∈ I) :
    wt4 b u * ((univ.filter fun c : ZMod b ↪ V =>
      (∀ y, c y ∈ I) ∧ ∃ y, c y = v).card : ℝ) = 1 := by
  have h := card_cycles_through (b := b) I v hv
  rw [hI] at h
  have hR : (u : ℝ) * ((univ.filter fun c : ZMod b ↪ V =>
      (∀ y, c y ∈ I) ∧ ∃ y, c y = v).card : ℝ) = (b : ℝ) * (u.descFactorial b : ℝ) := by
    exact_mod_cast h
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  unfold wt4
  rw [div_mul_eq_mul_div, hR, div_self (mul_pos hb0 (descFactorial_pos_real hbu)).ne']

/-- "The edge of colour `P` on `e` lies in `b k! (u-k)_{b-k}` such placements with row `r`,
whose weights sum to `u k!/(u)_k = w_u`." -/
lemma wt4_mul_window {k u : ℕ} (hk0 : 0 < k) (hkb : k < b) (hbu : b ≤ u) (I e : Finset V)
    (hI : I.card = u) (heI : e ⊆ I) (he : e.card = k) :
    wt4 b u * ((univ.filter fun c : ZMod b ↪ V =>
      (∀ y, c y ∈ I) ∧ ∃ z, cycWindow k c z = e).card : ℝ) = wN k u := by
  have h := card_cycles_window (b := b) hk0 hkb I e heI he
  rw [hI] at h
  have hR : (u.choose k : ℝ) * ((univ.filter fun c : ZMod b ↪ V =>
      (∀ y, c y ∈ I) ∧ ∃ z, cycWindow k c z = e).card : ℝ) =
        (b : ℝ) * (u.descFactorial b : ℝ) := by
    exact_mod_cast h
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hC : (0 : ℝ) < (u.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold wt4 wN
  rw [div_mul_eq_mul_div, div_eq_div_iff (mul_pos hb0 (descFactorial_pos_real hbu)).ne' hC.ne']
  linear_combination (u : ℝ) * hR

end Cycles

end TCF.Section4
