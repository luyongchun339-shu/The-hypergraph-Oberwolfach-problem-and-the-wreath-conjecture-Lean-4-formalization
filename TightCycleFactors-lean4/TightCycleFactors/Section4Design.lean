/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section4Design.lean`: Section 4 of the paper, "Proof of Lemma 3.1" — the design.

"We now describe the design.  The classes are `V` and `k - 1` *row classes*, each of which is a
copy of `Z_m`, so that a chosen row `r` is a set of `k - 1` vertices, one in each row class.
There are a main colour `P` and an auxiliary colour `X`.  The single template has `b` positions
in `V`, whose windows in a fixed cyclic order have colour `P`, and one position in each row
class.  Each position in `V`, together with the `k - 1` positions in the row classes, forms a
`k`-set of colour `X`.  The host has an edge of colour `X` on `{v} ∪ r` for every chosen row
`r` and every `v ∈ I(r)`.  Every `k`-subset of `V` has a single encoding, namely the edge of
colour `P` on it.  A placement whose edges of colour `X` belong to the host thus describes a
copy of `C^{(k)}_b` on vertices of `I(r)` for a chosen row `r`."

In this file:

* `T4 k b` is the template system (in the sense of `Design.lean`): the classes are
  `Option (Fin (k-1))` (`none` is the class `V`, and `some i` is the `i`-th row class), the
  colours are `Bool` (`false` is `P`, `true` is `X`), and the positions of the single template
  are `ZMod b ⊕ Fin (k-1)`.
* `U4 V k m = V ⊕ (Fin (k-1) × Fin m)` is the vertex set; a row is a map
  `r : Fin (k-1) → Fin m` (the row classes are copies of `Z_m`, of which only the underlying
  set `Fin m` matters here).
* `place b c hc r` is the placement given by the cyclic order `c : ZMod b → V` of `b` distinct
  vertices and the row `r`; every placement has this form (`placement_eq_place`).
* `pE e` is the edge of colour `P` on the `k`-subset `e` of `V`, and `xE v r` is the edge of
  colour `X` on `{v} ∪ r`.
* `host4 I Hrem` is the host with the edges of colour `X` on `{v} ∪ r` for `v ∈ I r` and the
  edges of colour `P` on the members of `Hrem`.
-/
module

public import TightCycleFactors.Design
public import TightCycleFactors.Lemmas
public import TightCycleFactors.Section1

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section4

open Design

/-! ## The template -/

section Template

variable (k b : ℕ) [NeZero b]

open Classical in
/-- The colours of the `k`-sets of positions of the template: the windows of the cyclic order
of the `b` positions in `V` have colour `P` (`false`), and "each position in `V`, together with
the `k - 1` positions in the row classes, forms a `k`-set of colour `X`" (`true`). -/
noncomputable def tCol (s : Finset (ZMod b ⊕ Fin (k - 1))) : Option Bool :=
  if s.card = k ∧ ∃ z : ZMod b,
      s = (cycWindow k (id : ZMod b → ZMod b) z).map Function.Embedding.inl then some false
  else if s.card = k ∧ ∃ y : ZMod b,
      s = insert (Sum.inl y) (univ.map Function.Embedding.inr) then some true
  else none

lemma tCol_card (s : Finset (ZMod b ⊕ Fin (k - 1))) (c : Bool) (h : tCol k b s = some c) :
    s.card = k := by
  unfold tCol at h
  split_ifs at h with h1 h2
  · exact h1.1
  · exact h2.1

/-- **The template system of Section 4**: the classes are `V` (`none`) and the `k - 1` row
classes (`some i`); the colours are `P` (`false`, main) and `X` (`true`, auxiliary); the single
template has the `b` positions `Sum.inl y` in `V` and the position `Sum.inr i` in the `i`-th
row class. -/
noncomputable abbrev T4 : TemplateSystem k where
  Cls := Option (Fin (k - 1))
  Col := Bool
  Tmpl := Unit
  Pos := fun _ => ZMod b ⊕ Fin (k - 1)
  aux := id
  cls := fun _ p => Sum.elim (fun _ => none) (fun i => some i) p
  col := fun _ s => tCol k b s
  col_card := fun _ s c h => tCol_card k b s c h

end Template

/-! ## The vertex set, the placements and the edges -/

/-- The vertex set of the design: the set `V` and the `k - 1` row classes, each of which is a
copy of `Z_m`. -/
abbrev U4 (V : Type*) (k m : ℕ) : Type _ := V ⊕ (Fin (k - 1) × Fin m)

/-- The class of a vertex of the design. -/
def cl4 (V : Type*) (k b m : ℕ) [NeZero b] : U4 V k m → (T4 k b).Cls :=
  Sum.elim (fun _ => none) (fun p => some p.1)

section Edges

variable {V : Type*} [DecidableEq V] {k m : ℕ}

/-- The set of the `k - 1` vertices of the row `r`, "one in each row class". -/
def rowSet (r : Fin (k - 1) → Fin m) : Finset (U4 V k m) :=
  univ.image fun i => Sum.inr (i, r i)

/-- The map of a placement: the positions in `V` are mapped to the vertices `c y`, and the
position in the `i`-th row class is mapped to the vertex `r i` of this class. -/
def placeFun {b : ℕ} (c : ZMod b → V) (r : Fin (k - 1) → Fin m) :
    ZMod b ⊕ Fin (k - 1) → U4 V k m :=
  Sum.elim (fun y => Sum.inl (c y)) (fun i => Sum.inr (i, r i))

lemma placeFun_injective {b : ℕ} {c : ZMod b → V} (hc : Function.Injective c)
    (r : Fin (k - 1) → Fin m) : Function.Injective (placeFun c r) := by
  rintro (y | i) (y' | i') h
  · simp only [placeFun, Sum.elim_inl, Sum.inl.injEq] at h
    rw [hc h]
  · simp [placeFun] at h
  · simp [placeFun] at h
  · simp only [placeFun, Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

variable (b : ℕ) [NeZero b]

/-- The placement of the template given by a cyclic order `c` of `b` distinct vertices of `V`
and a row `r`. -/
def place (c : ZMod b → V) (hc : Function.Injective c) (r : Fin (k - 1) → Fin m) :
    (T4 k b).Placement (cl4 V k b m) () :=
  ⟨placeFun c r, placeFun_injective hc r, by
    rintro (y | i)
    · rfl
    · rfl⟩

/-- Every placement of the template is given by a cyclic order of `b` distinct vertices of `V`
and a row. -/
lemma placement_eq_place (φ : (T4 k b).Placement (cl4 V k b m) ()) :
    ∃ (c : ZMod b → V) (hc : Function.Injective c) (r : Fin (k - 1) → Fin m),
      φ = place b c hc r := by
  have h1 : ∀ y : ZMod b, ∃ v : V, φ.1 (Sum.inl y) = Sum.inl v := by
    intro y
    have h := φ.2.2 (Sum.inl y)
    rcases hφ : φ.1 (Sum.inl y) with v | p
    · exact ⟨v, rfl⟩
    · rw [hφ] at h
      simp [cl4] at h
  have h2 : ∀ i : Fin (k - 1), ∃ x : Fin m, φ.1 (Sum.inr i) = Sum.inr (i, x) := by
    intro i
    have h := φ.2.2 (Sum.inr i)
    rcases hφ : φ.1 (Sum.inr i) with v | p
    · rw [hφ] at h
      simp [cl4] at h
    · rw [hφ] at h
      simp only [cl4, Sum.elim_inr, Option.some.injEq] at h
      refine ⟨p.2, ?_⟩
      rw [← h]
  choose c hc using h1
  choose r hr using h2
  have hcinj : Function.Injective c := by
    intro y y' h
    have h3 : φ.1 (Sum.inl y) = φ.1 (Sum.inl y') := by rw [hc, hc, h]
    exact Sum.inl_injective (φ.2.1 h3)
  refine ⟨c, hcinj, r, ?_⟩
  apply Subtype.ext
  funext p
  rcases p with y | i
  · exact hc y
  · exact hr i

/-- The edge of colour `P` on the `k`-subset `e` of `V`. -/
def pE {V : Type*} (k b m : ℕ) [NeZero b] (e : Finset V) : (T4 k b).CEdge (U4 V k m) :=
  (e.map Function.Embedding.inl, false)

/-- The edge of colour `X` on `{v} ∪ r`. -/
def xE (v : V) (r : Fin (k - 1) → Fin m) : (T4 k b).CEdge (U4 V k m) :=
  (insert (Sum.inl v) (rowSet r), true)

lemma pE_injective : Function.Injective (pE (V := V) k b m) := by
  intro e e' h
  simp only [pE, Prod.mk.injEq, and_true] at h
  exact Finset.map_injective _ h

lemma pE_ne_xE (e : Finset V) (v : V) (r : Fin (k - 1) → Fin m) : pE k b m e ≠ xE b v r := by
  intro h
  simp [pE, xE] at h

lemma rowSet_injective :
    Function.Injective (rowSet (V := V) (k := k) (m := m)) := by
  intro r r' h
  funext i
  have h1 : (Sum.inr (i, r i) : U4 V k m) ∈ rowSet r' := by
    rw [← h]
    exact mem_image_of_mem _ (mem_univ i)
  obtain ⟨i', -, hi'⟩ := mem_image.1 h1
  simp only [Sum.inr.injEq, Prod.mk.injEq] at hi'
  obtain ⟨rfl, h2⟩ := hi'
  exact h2.symm

lemma xE_inj {v v' : V} {r r' : Fin (k - 1) → Fin m}
    (h : xE b v r = xE b v' r') : v = v' ∧ r = r' := by
  simp only [xE, Prod.mk.injEq, and_true] at h
  have hv : (Sum.inl v : U4 V k m) ∈ insert (Sum.inl v') (rowSet r') := by
    rw [← h]
    exact mem_insert_self _ _
  have hvv : v = v' := by
    rcases mem_insert.1 hv with h1 | h1
    · exact Sum.inl_injective h1
    · obtain ⟨i, -, hi⟩ := mem_image.1 h1
      simp at hi
  subst hvv
  refine ⟨rfl, rowSet_injective (V := V) ?_⟩
  ext w
  have hnot : ∀ r'' : Fin (k - 1) → Fin m, (Sum.inl v : U4 V k m) ∉ rowSet r'' := by
    intro r'' h1
    obtain ⟨i, -, hi⟩ := mem_image.1 h1
    simp at hi
  constructor
  · intro hw
    have h1 : w ∈ insert (Sum.inl v) (rowSet r') := by
      rw [← h]
      exact mem_insert_of_mem hw
    rcases mem_insert.1 h1 with h2 | h2
    · exact absurd (h2 ▸ hw) (hnot r)
    · exact h2
  · intro hw
    have h1 : w ∈ insert (Sum.inl v) (rowSet r) := by
      rw [h]
      exact mem_insert_of_mem hw
    rcases mem_insert.1 h1 with h2 | h2
    · exact absurd (h2 ▸ hw) (hnot r')
    · exact h2

/-! ## The edges of a placement -/

lemma image_placeFun_window (c : ZMod b → V) (r : Fin (k - 1) → Fin m) (z : ZMod b) :
    ((cycWindow k (id : ZMod b → ZMod b) z).map Function.Embedding.inl).image (placeFun c r) =
      (cycWindow k c z).map Function.Embedding.inl := by
  ext w
  simp only [mem_image, mem_map, mem_cycWindow, Function.Embedding.inl_apply, id]
  constructor
  · rintro ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
    exact ⟨c (z + j), ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨Sum.inl (z + j), ⟨z + j, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩

lemma image_placeFun_xset (c : ZMod b → V) (r : Fin (k - 1) → Fin m) (y : ZMod b) :
    (insert (Sum.inl y) (univ.map Function.Embedding.inr) :
        Finset (ZMod b ⊕ Fin (k - 1))).image (placeFun c r) =
      insert (Sum.inl (c y)) (rowSet r) := by
  rw [image_insert, map_eq_image, image_image]
  rfl

lemma card_window_map (hkb : k ≤ b) (z : ZMod b) :
    ((cycWindow k (id : ZMod b → ZMod b) z).map
      (Function.Embedding.inl : ZMod b ↪ ZMod b ⊕ Fin (k - 1))).card = k := by
  rw [card_map]
  exact card_cycWindow Function.injective_id hkb z

lemma card_xset (hk : 1 ≤ k) (y : ZMod b) :
    (insert (Sum.inl y) (univ.map Function.Embedding.inr) :
      Finset (ZMod b ⊕ Fin (k - 1))).card = k := by
  rw [card_insert_of_notMem, card_map, card_univ, Fintype.card_fin]
  · omega
  · simp

/-- The edges of the placement `place b c hc r`: the edges of colour `P` on the windows of the
cyclic order `c`, and the edges of colour `X` on the sets `{c y} ∪ r`. -/
lemma mem_pEdges_place (hk : 2 ≤ k) (hkb : k ≤ b) {c : ZMod b → V}
    (hc : Function.Injective c) (r : Fin (k - 1) → Fin m)
    (f : (T4 k b).CEdge (U4 V k m)) :
    f ∈ (T4 k b).pEdges (cl4 V k b m) (place b c hc r) ↔
      (∃ z : ZMod b, f = pE k b m (cycWindow k c z)) ∨ (∃ y : ZMod b, f = xE b (c y) r) := by
  unfold TemplateSystem.pEdges
  rw [mem_image]
  constructor
  · rintro ⟨⟨s, col⟩, hs, rfl⟩
    rw [mem_filter] at hs
    have hs2 : tCol k b s = some col := hs.2
    unfold tCol at hs2
    split_ifs at hs2 with h1 h2
    · obtain ⟨-, z, rfl⟩ := h1
      left
      refine ⟨z, ?_⟩
      have hcol : col = false := by
        cases hs2
        rfl
      subst hcol
      show (_, _) = pE k b m (cycWindow k c z)
      unfold pE
      congr 1
      exact image_placeFun_window b c r z
    · obtain ⟨-, y, rfl⟩ := h2
      right
      refine ⟨y, ?_⟩
      have hcol : col = true := by
        cases hs2
        rfl
      subst hcol
      show (_, _) = xE b (c y) r
      unfold xE
      congr 1
      exact image_placeFun_xset b c r y
  · rintro (⟨z, rfl⟩ | ⟨y, rfl⟩)
    · refine ⟨((cycWindow k (id : ZMod b → ZMod b) z).map Function.Embedding.inl, false), ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        show tCol k b _ = some false
        unfold tCol
        rw [ite_eq_left ⟨card_window_map b hkb z, z, rfl⟩]
      · show (_, _) = pE k b m (cycWindow k c z)
        unfold pE
        congr 1
        exact image_placeFun_window b c r z
    · refine ⟨(insert (Sum.inl y) (univ.map Function.Embedding.inr), true), ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        show tCol k b _ = some true
        unfold tCol
        have hnot : ¬ ((insert (Sum.inl y) (univ.map Function.Embedding.inr) :
            Finset (ZMod b ⊕ Fin (k - 1))).card = k ∧ ∃ z : ZMod b,
            (insert (Sum.inl y) (univ.map Function.Embedding.inr) :
              Finset (ZMod b ⊕ Fin (k - 1))) =
              (cycWindow k (id : ZMod b → ZMod b) z).map Function.Embedding.inl) := by
          rintro ⟨-, z, hz⟩
          have h0 : (Sum.inr (⟨0, by omega⟩ : Fin (k - 1)) : ZMod b ⊕ Fin (k - 1)) ∈
              (cycWindow k (id : ZMod b → ZMod b) z).map Function.Embedding.inl := by
            rw [← hz]
            apply mem_insert_of_mem
            simp
          simp at h0
        rw [ite_eq_right hnot, ite_eq_left ⟨card_xset b (by omega) y, y, rfl⟩]
      · show (_, _) = xE b (c y) r
        unfold xE
        congr 1
        exact image_placeFun_xset b c r y

/-! ## The host -/

/-- "The host has an edge of colour `X` on `{v} ∪ r` for every chosen row `r` and every
`v ∈ I(r)`", and its edges of colour `P` are those on the members of `Hrem`. -/
def host4 (I : (Fin (k - 1) → Fin m) → Finset V) (Hrem : Finset (Finset V)) :
    Finset ((T4 k b).CEdge (U4 V k m)) :=
  Hrem.image (pE k b m) ∪ univ.biUnion fun r => (I r).image fun v => xE b v r

lemma pE_mem_host4 {I : (Fin (k - 1) → Fin m) → Finset V} {Hrem : Finset (Finset V)}
    {e : Finset V} : pE k b m e ∈ host4 b I Hrem ↔ e ∈ Hrem := by
  unfold host4
  rw [mem_union, mem_image, mem_biUnion]
  constructor
  · rintro (⟨e', he', h⟩ | ⟨r, -, h⟩)
    · rwa [← pE_injective b h]
    · obtain ⟨v, -, hv⟩ := mem_image.1 h
      exact absurd hv.symm (pE_ne_xE b e v r)
  · intro he
    exact Or.inl ⟨e, he, rfl⟩

lemma xE_mem_host4 {I : (Fin (k - 1) → Fin m) → Finset V}
    {Hrem : Finset (Finset V)} {v : V} {r : Fin (k - 1) → Fin m} :
    xE b v r ∈ host4 b I Hrem ↔ v ∈ I r := by
  unfold host4
  rw [mem_union, mem_image, mem_biUnion]
  constructor
  · rintro (⟨e', -, h⟩ | ⟨r', -, h⟩)
    · exact absurd h (pE_ne_xE b e' v r)
    · obtain ⟨v', hv', hv⟩ := mem_image.1 h
      obtain ⟨rfl, rfl⟩ := xE_inj b hv
      exact hv'
  · intro hv
    exact Or.inr ⟨r, mem_univ _, mem_image_of_mem _ hv⟩

end Edges

end TCF.Section4
