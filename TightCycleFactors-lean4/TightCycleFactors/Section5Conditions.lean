/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section5Conditions.lean`: Section 5 of the paper, "Proof of Lemma 3.2" — Stage 3: the
edges of auxiliary colours of the host, and conditions (i) and (ii) of Lemma 2.2.

"The edges of auxiliary colours of the host are as follows.  For every reserved row
`i = (g, r)`, there is an edge of colour `S_{t_i(z)}` on `{z} ∪ r` for every gap `z` which is
not marked, and an edge of colour `X` on `{v} ∪ r` for every `v ∈ I_g`."  (`haux5`)

"Conditions (i) and (ii) of Lemma 2.2 can be verified at this point.  For (i), the requirements
of colours `S_{2k}` and `S_{5J}` which a clone completes belong to a single template, so they
concern the same `t`, and they correspond to a bounded number of cells which vary along lines
in the coordinate of the clone.  Hence, they are covered by (M2).  A requirement of colour `X`
is always satisfied, since the positions `v_i` are assigned to classes contained in `I_g` and
the host has an edge of colour `X` on `{v} ∪ r` for every `v ∈ I_g` and every row `(g, r)`.
For (ii), consider an injective placement of clones of the positions of a template and two
distinct requirements of main colours.  If they have the same colour, then they decode to
distinct `k`-sets by the bijection (5.3) and the injectivity of the placement.  Requirements
with different numbers of anchors decode to distinct `k`-sets, and so do a requirement of
colour `L_j` and a requirement of colour `R_j` with `j < k-1`, whose anchors lie in different
classes.  Finally, a requirement of colour `L_{k-1}` contains a clone of `v_1`, and a
requirement of colour `R_{k-1}` contains a clone of `v_t`.  These two clones are placed on
distinct vertices, which are the only vertices of the two decoded `k`-sets in `I_g`, so these
`k`-sets are distinct."  (`auxExtension_T5`, `decodeInjective_T5`)
-/
module

public import TightCycleFactors.Section5Design
public import TightCycleFactors.Section5Choices

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

open Design

noncomputable section

variable {k J : ℕ} {simp : Bool} {V : Type*} [Fintype V] [DecidableEq V] {hm C m : ℕ}
  [NeZero m]

/-! ## The images of the coloured sets of positions -/

lemma image_posSet_S (τ : Tmpl5 k J simp) (x : CellC k hm C m)
    (w : Fin (τ.kind.len k J) → V) (hkind : τ.kind ≠ TKind.simplex) :
    (posSet τ univ ∅).image (plFun τ x w) = (cellSet x : Finset (U5 V k hm C m)) := by
  rw [image_posSet_plFun, finL_empty, image_empty, map_empty, union_empty,
    filter_true_of_mem (fun d _ => Or.inl hkind)]
  rfl

lemma image_posSet_X (τ : Tmpl5 k J simp) (x : CellC k hm C m)
    (w : Fin (τ.kind.len k J) → V) (i : Fin (τ.kind.len k J)) :
    (posSet τ (univ.erase Dir.z) {(i : ℕ)}).image (plFun τ x w) =
      insert (Sum.inl (w i)) (rowSet x : Finset (U5 V k hm C m)) := by
  rw [image_posSet_plFun, finL_singleton, image_singleton, map_singleton,
    filter_true_of_mem (fun d hd => Or.inr (ne_of_mem_erase hd)), union_comm]
  rfl

lemma image_posSet_P (τ : Tmpl5 k J simp) (x : CellC k hm C m)
    (w : Fin (τ.kind.len k J) → V) (L : Finset ℕ) :
    (posSet τ ∅ L).image (plFun τ x w) =
      (((finL (τ.kind.len k J) L).image w).map Function.Embedding.inl :
        Finset (U5 V k hm C m)) := by
  rw [image_posSet_plFun, filter_empty, image_empty, empty_union]

lemma image_posSet_B (τ : Tmpl5 k J simp) (x : CellC k hm C m)
    (w : Fin (τ.kind.len k J) → V) (τ' : BType k) (hkind : τ.kind ≠ TKind.simplex) :
    (posSet τ (insert Dir.z ((coordPos τ').image Dir.b))
        (letterIdx k (τ.kind.len k J) τ')).image (plFun τ x w) =
      (slotCoords τ' x ∪
        ((finL (τ.kind.len k J) (letterIdx k (τ.kind.len k J) τ')).image w).map
          Function.Embedding.inl : Finset (U5 V k hm C m)) := by
  rw [image_posSet_plFun, filter_true_of_mem (fun d _ => Or.inl hkind)]
  rfl

/-! ## Requirements -/

/-- A cell (used as a default value). -/
def cell₀ [NeZero hm] [NeZero C] : CellC k hm C m :=
  (fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne hm)⟩, ⟨0, Nat.pos_of_ne_zero (NeZero.ne C)⟩, 0)

/-- **The clones of a requirement, placed into their classes.**  If the clones of a requirement
of the template `τ` are placed into their classes by `ψ`, then there are a cell `x` and a
sequence `w` of vertices such that every clone of the requirement is placed where the
placement given by `x` and `w` maps its position.  Hence, the images of the clones are the
images of the positions of the requirement under this map. -/
theorem req_image [NeZero hm] [NeZero C] [Nonempty V] (α : Fin J × ZMod m ↪ V)
    {τ : Tmpl5 k J simp} {h : ℕ} (r : (T5 k J simp).Requirement τ h)
    (ψ : (T5 k J simp).Clone τ h → U5 V k hm C m)
    (hcl : ∀ c ∈ r.clones, cl5 α (ψ c) = (T5 k J simp).cls τ c.1) :
    ∃ (x : CellC k hm C m) (w : Fin (τ.kind.len k J) → V),
      (∀ c ∈ r.clones, ψ c = plFun τ x w c.1) ∧
      (∀ c ∈ r.clones, ∀ i, c.1 = Sum.inr i → physCls α (w i) = (τ.seq i).1) ∧
      r.clones.image ψ = (r.clones.image Prod.fst).image (plFun τ x w) := by
  classical
  -- the vertex at each position
  let F : Pos5 τ → U5 V k hm C m := fun p =>
    if hp : ∃ c ∈ r.clones, c.1 = p then ψ (Classical.choose hp)
    else plFun τ cell₀ (fun _ => Classical.arbitrary V) p
  have hF : ∀ c ∈ r.clones, ψ c = F c.1 := by
    intro c hc
    have hp : ∃ c' ∈ r.clones, c'.1 = c.1 := ⟨c, hc, rfl⟩
    show ψ c = (if hp : ∃ c' ∈ r.clones, c'.1 = c.1 then ψ (Classical.choose hp)
      else plFun τ cell₀ (fun _ => Classical.arbitrary V) c.1)
    split_ifs
    have h1 := Classical.choose_spec hp
    rw [r.inj h1.1 hc h1.2]
  have hFd : ∀ d : CPos τ.kind k, ∃ y : Fin (dirSize hm C m d.1),
      F (Sum.inl d) = Sum.inr ⟨d.1, y⟩ := by
    intro d
    by_cases hp : ∃ c ∈ r.clones, c.1 = (Sum.inl d : Pos5 τ)
    · have h1 := Classical.choose_spec hp
      have h2 : F (Sum.inl d) = ψ (Classical.choose hp) := by
        show (if hp : ∃ c ∈ r.clones, c.1 = (Sum.inl d : Pos5 τ) then ψ (Classical.choose hp)
          else plFun τ cell₀ (fun _ => Classical.arbitrary V) (Sum.inl d)) = _
        split_ifs
        rfl
      have h3 := hcl _ h1.1
      rw [h1.2] at h3
      rw [h2]
      rcases hψ : ψ (Classical.choose hp) with v | ⟨d', y⟩
      · rw [hψ] at h3
        exact absurd h3 nofun
      · rw [hψ] at h3
        have h4 : d' = d.1 := Sum.inr.inj h3
        subst h4
        exact ⟨y, rfl⟩
    · refine ⟨coord cell₀ d.1, ?_⟩
      show (if hp : ∃ c ∈ r.clones, c.1 = (Sum.inl d : Pos5 τ) then ψ (Classical.choose hp)
        else plFun τ cell₀ (fun _ => Classical.arbitrary V) (Sum.inl d)) = _
      split_ifs
      rfl
  have hFi : ∀ i : Fin (τ.kind.len k J), ∃ v : V, F (Sum.inr i) = Sum.inl v := by
    intro i
    by_cases hp : ∃ c ∈ r.clones, c.1 = (Sum.inr i : Pos5 τ)
    · have h1 := Classical.choose_spec hp
      have h2 : F (Sum.inr i) = ψ (Classical.choose hp) := by
        show (if hp : ∃ c ∈ r.clones, c.1 = (Sum.inr i : Pos5 τ) then ψ (Classical.choose hp)
          else plFun τ cell₀ (fun _ => Classical.arbitrary V) (Sum.inr i)) = _
        split_ifs
        rfl
      have h3 := hcl _ h1.1
      rw [h1.2] at h3
      rw [h2]
      rcases hψ : ψ (Classical.choose hp) with v | p
      · exact ⟨v, rfl⟩
      · rw [hψ] at h3
        exact absurd h3 nofun
    · refine ⟨Classical.arbitrary V, ?_⟩
      show (if hp : ∃ c ∈ r.clones, c.1 = (Sum.inr i : Pos5 τ) then ψ (Classical.choose hp)
        else plFun τ cell₀ (fun _ => Classical.arbitrary V) (Sum.inr i)) = _
      split_ifs
      rfl
  choose y hy using hFd
  choose w hw using hFi
  have h1 : ∀ c ∈ r.clones, ψ c = plFun τ (cellOf (fillZ τ.kind y)) w c.1 := by
    intro c hc
    rw [hF c hc]
    rcases hc1 : c.1 with d | i
    · show F (Sum.inl d) = cvert (cellOf (fillZ τ.kind y)) d.1
      unfold cvert
      rw [coord_cellOf, fillZ_apply, hy]
    · exact hw i
  refine ⟨cellOf (fillZ τ.kind y), w, h1, ?_, ?_⟩
  · intro c hc i hci
    have h2 := hcl c hc
    rw [hF c hc, hci, hw i] at h2
    exact Sum.inl.inj h2
  · rw [image_image]
    apply image_congr
    intro c hc
    exact h1 c (mem_coe.1 hc)

/-! ## The edges of auxiliary colours of the host -/

/-- **The edges of auxiliary colours of the host.**  "For every reserved row `i = (g, r)`, there
is an edge of colour `S_{t_i(z)}` on `{z} ∪ r` for every gap `z` which is not marked, and an
edge of colour `X` on `{v} ∪ r` for every `v ∈ I_g`."

The reserved rows are the pairs `(g, r)`, so the pairs which consist of a reserved row `(g, r)`
and a gap `z` are given by a pool `g` and a cell `x = (r, z)`; `MarkedAt` says that the gap is
marked, and `ChosenAt` that `t_i(z) = 5J` (`Section5Choices.lean`). -/
def haux5 (α : Fin J × ZMod m ↪ V)
    (mark : RRow k J hm C → Finset (ZMod m) × ZMod m → Finset (ZMod m))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) : Finset (Finset (U5 V k hm C m) × Col5 k J) :=
  ((univ : Finset (Pool k J × CellC k hm C m)).filter fun p => ¬ MarkedAt mark ω p.1 p.2).image
      (fun p => sE p.1 (decide (ChosenAt ω p.1 p.2)) p.2) ∪
    ((univ : Finset (Pool k J × CellC k hm C m × V)).filter fun p =>
      p.2.2 ∈ interior α p.1).image (fun p => xE p.1 p.2.2 p.2.1)

lemma sE_mem_haux5 {α : Fin J × ZMod m ↪ V}
    {mark : RRow k J hm C → Finset (ZMod m) × ZMod m → Finset (ZMod m)}
    {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {g : Pool k J} {long : Bool}
    {x : CellC k hm C m} :
    (sE g long x : Finset (U5 V k hm C m) × Col5 k J) ∈ haux5 α mark ω ↔
      ¬ MarkedAt mark ω g x ∧ (ChosenAt ω g x ↔ long = true) := by
  unfold haux5
  rw [mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨p, hp, hpe⟩ | ⟨p, -, hpe⟩)
    · rw [mem_filter] at hp
      unfold sE at hpe
      rw [Prod.mk.injEq, Col5.S.injEq] at hpe
      obtain ⟨h1, h2, h3⟩ := hpe
      have h4 := cellSet_injective h1
      rw [h2, h4] at hp h3
      refine ⟨hp.2, ?_⟩
      rw [← h3, decide_eq_true_iff]
    · exact absurd (congrArg Prod.snd hpe) nofun
  · rintro ⟨h1, h2⟩
    refine Or.inl ⟨(g, x), mem_filter.2 ⟨mem_univ _, h1⟩, ?_⟩
    show sE g (decide (ChosenAt ω g x)) x = sE g long x
    congr 1
    cases long with
    | false =>
      rw [decide_eq_false_iff_not]
      intro h3
      exact absurd (h2.1 h3) nofun
    | true => exact decide_eq_true (h2.2 rfl)

lemma xE_mem_haux5 {α : Fin J × ZMod m ↪ V}
    {mark : RRow k J hm C → Finset (ZMod m) × ZMod m → Finset (ZMod m)}
    {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {g : Pool k J} {v : V}
    {x : CellC k hm C m} :
    (xE g v x : Finset (U5 V k hm C m) × Col5 k J) ∈ haux5 α mark ω ↔ v ∈ interior α g := by
  unfold haux5
  rw [mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨p, -, hpe⟩ | ⟨p, hp, hpe⟩)
    · exact absurd (congrArg Prod.snd hpe) nofun
    · rw [mem_filter] at hp
      unfold xE at hpe
      rw [Prod.mk.injEq, Col5.X.injEq] at hpe
      obtain ⟨h1, h2⟩ := hpe
      have h3 : (Sum.inl v : U5 V k hm C m) ∈ insert (Sum.inl p.2.2) (rowSet p.2.1) := by
        rw [h1]
        exact mem_insert_self _ _
      rcases mem_insert.1 h3 with h4 | h4
      · rw [Sum.inl.inj h4, ← h2]
        exact hp.2
      · obtain ⟨d, -, hd⟩ := mem_image.1 h4
        exact absurd hd (cvert_ne_inl _ _ _)
  · intro h1
    exact Or.inr ⟨(g, x, v), mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩

/-! ## Condition (i) of Lemma 2.2 -/

lemma card_le_filter_notMem_add {β : Type*} [DecidableEq β] (G S : Finset β) :
    G.card ≤ (G.filter fun v => v ∉ S).card + S.card := by
  calc G.card ≤ ((G.filter fun v => v ∉ S) ∪ S).card := by
        apply card_le_card
        intro v hv
        by_cases h : v ∈ S
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_filter.2 ⟨hv, h⟩)
    _ ≤ _ := card_union_le _ _

/-- **Condition (i) of Lemma 2.2** for the design of Section 5.

Here `K = h (3k + 5J + 1)` bounds the number of clones of a template, so that at most `K`
vertices "have been used before".  The hypothesis `hcls` says that the physical classes are
large.  The hypothesis `hM2` is (M2) for at most `2^K` lines of cells of the same pool along
which the same coordinate varies; these are the lines of the "bounded number of cells which
vary along lines in the coordinate of the clone" (for `Bs = ∅`, it says that the classes of the
coordinates are large). -/
theorem auxExtension_T5 [NeZero hm] [NeZero C] [Nonempty V] (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J)
    (α : Fin J × ZMod m ↪ V)
    (mark : RRow k J hm C → Finset (ZMod m) × ZMod m → Finset (ZMod m))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (h : ℕ) (c₃ : ℝ) (n : ℕ)
    (hcls : ∀ κ : Option (Fin J), c₃ * (n : ℝ) + ((h * (3 * k + 5 * J + 1) : ℕ) : ℝ) ≤
      ((univ.filter fun v : V => physCls α v = κ).card : ℝ))
    (hM2 : ∀ (g : Pool k J) (dir : Dir k) (pos : Bool) (Bs : Finset (CellC k hm C m)),
      Bs.card ≤ 2 ^ (h * (3 * k + 5 * J + 1)) →
      c₃ * (n : ℝ) + ((h * (3 * k + 5 * J + 1) : ℕ) : ℝ) ≤
        ((univ.filter fun y : Fin (dirSize hm C m dir) => ∀ x' ∈ Bs,
          (ChosenAt ω g (cellAt dir x' y) ↔ pos = true) ∧
          ¬ MarkedAt mark ω g (cellAt dir x' y)).card : ℝ)) :
    (T5 k J simp).AuxExtension (cl5 α : U5 V k hm C m → Cls5 k J) h c₃ n
      (haux5 α mark ω) := by
  classical
  intro τ Z ψ hinj hclZ x hxZ
  by_cases hpos : c₃ * (n : ℝ) ≤ 0
  · exact le_trans hpos (Nat.cast_nonneg _)
  push Not at hpos
  set K := h * (3 * k + 5 * J + 1) with hK
  have hZcard : Z.card ≤ K := by
    calc Z.card ≤ Fintype.card ((T5 k J simp).Clone τ h) := card_le_univ _
      _ = Fintype.card (Pos5 τ) * h := by rw [Fintype.card_prod, Fintype.card_fin]
      _ ≤ (3 * k + 5 * J + 1) * h := Nat.mul_le_mul_right _ (card_pos5_le (by omega) τ)
      _ = K := by rw [hK, mul_comm]
  have hZimg : (Z.image ψ).card ≤ K := le_trans card_image_le hZcard
  -- a requirement which the clone `x` completes, with `x` placed at a vertex `v` of its class
  have hplace : ∀ v : U5 V k hm C m, cl5 α v = (T5 k J simp).cls τ x.1 →
      ∀ r : (T5 k J simp).Requirement τ h, r.clones ⊆ insert x Z →
      ∀ c ∈ r.clones, cl5 α (Function.update ψ x v c) = (T5 k J simp).cls τ c.1 := by
    intro v hv r hrZ c hc
    by_cases hcx : c = x
    · rw [hcx, Function.update_self]
      exact hv
    · rw [Function.update_of_ne hcx]
      rcases mem_insert.1 (hrZ hc) with h1 | h1
      · exact absurd h1 hcx
      · exact hclZ c h1
  -- "A requirement of colour `X` is always satisfied"
  have hXreq : ∀ v : U5 V k hm C m, cl5 α v = (T5 k J simp).cls τ x.1 →
      ∀ r : (T5 k J simp).Requirement τ h, r.clones ⊆ insert x Z →
      ∀ g : Pool k J, r.colour = Col5.X g →
      r.edge (Function.update ψ x v) ∈ haux5 α mark ω := by
    intro v hv r hrZ g hcol
    obtain ⟨x', w', -, h2, h3⟩ := req_image α r (Function.update ψ x v) (hplace v hv r hrZ)
    have hc := (col5_eq_some hk hJ).1 r.col_eq
    rw [hcol] at hc
    obtain ⟨hg, i', hs⟩ := hc
    show (r.clones.image (Function.update ψ x v), r.colour) ∈ _
    rw [hcol, h3, hs, image_posSet_X]
    show xE g (w' i') x' ∈ _
    rw [xE_mem_haux5]
    have h4 : (Sum.inr i' : Pos5 τ) ∈ r.clones.image Prod.fst := by
      rw [hs, inr_mem_posSet]
      exact mem_singleton_self _
    obtain ⟨c, hc, hc1⟩ := mem_image.1 h4
    rw [mem_interior_iff, ← hg]
    intro a ha
    rw [h2 c hc i' hc1] at ha
    exact (τ.seq i').2 a ha
  obtain ⟨p, i₀⟩ := x
  rcases p with d | i
  · -- the clone of the position of a coordinate `d`
    set pos : Bool := (match τ.kind with
      | TKind.word long => long
      | TKind.simplex => false) with hposdef
    have hN : c₃ * (n : ℝ) + (K : ℝ) ≤ (dirSize hm C m d.1 : ℝ) := by
      have h1 := hM2 τ.g d.1 pos ∅ (by rw [card_empty]; exact Nat.zero_le _)
      have h2 : (univ.filter fun y : Fin (dirSize hm C m d.1) =>
          ∀ x' ∈ (∅ : Finset (CellC k hm C m)),
            (ChosenAt ω τ.g (cellAt d.1 x' y) ↔ pos = true) ∧
            ¬ MarkedAt mark ω τ.g (cellAt d.1 x' y)).card = dirSize hm C m d.1 := by
        rw [filter_true_of_mem (fun y _ x' hx' => absurd hx' (notMem_empty x')), card_univ,
          Fintype.card_fin]
      rw [h2] at h1
      exact h1
    have hNpos : 0 < dirSize hm C m d.1 := by
      have h1 : (0 : ℝ) < (dirSize hm C m d.1 : ℝ) := by
        have h2 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
        linarith
      exact_mod_cast h1
    set y₀ : Fin (dirSize hm C m d.1) := ⟨0, hNpos⟩ with hy₀
    -- the cells which are given by the earlier clones
    set Bs : Finset (CellC k hm C m) := univ.filter fun x₀ =>
      coord x₀ d.1 = y₀ ∧ ∀ d' : Dir k, d' ≠ d.1 → (cvert x₀ d' : U5 V k hm C m) ∈ Z.image ψ
      with hBs
    have hBscard : Bs.card ≤ 2 ^ K := by
      calc Bs.card ≤ ((Z.image ψ).powerset).card := by
            apply card_le_card_of_injOn
              (fun x₀ : CellC k hm C m =>
                ((univ.erase d.1).image (cvert x₀) : Finset (U5 V k hm C m)))
            · intro x₀ hx₀
              rw [mem_coe, hBs, mem_filter] at hx₀
              rw [mem_coe, mem_powerset]
              intro u hu
              obtain ⟨d', hd', rfl⟩ := mem_image.1 hu
              exact hx₀.2.2 d' (ne_of_mem_erase hd')
            · intro x₀ hx₀ x₁ hx₁ hxx
              have hxx' : ((univ.erase d.1).image (cvert x₀) : Finset (U5 V k hm C m)) =
                  (univ.erase d.1).image (cvert x₁) := hxx
              rw [mem_coe, hBs, mem_filter] at hx₀ hx₁
              apply cell_ext
              intro d'
              by_cases hd' : d' = d.1
              · rw [hd', hx₀.2.1, hx₁.2.1]
              · have h1 : (cvert x₀ d' : U5 V k hm C m) ∈
                    (univ.erase d.1).image (cvert x₁) := by
                  have h2 : (cvert x₀ d' : U5 V k hm C m) ∈
                      (univ.erase d.1).image (cvert x₀) :=
                    mem_image_of_mem _ (mem_erase.2 ⟨hd', mem_univ _⟩)
                  rw [← hxx']
                  exact h2
                obtain ⟨d'', -, hd''⟩ := mem_image.1 h1
                have h3 := cvert_dir hd''
                subst h3
                exact (cvert_eq_iff.1 hd'').symm
        _ = 2 ^ (Z.image ψ).card := card_powerset _
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hZimg
    have hY := hM2 τ.g d.1 pos Bs hBscard
    set Y : Finset (Fin (dirSize hm C m d.1)) := univ.filter fun y => ∀ x' ∈ Bs,
      (ChosenAt ω τ.g (cellAt d.1 x' y) ↔ pos = true) ∧
      ¬ MarkedAt mark ω τ.g (cellAt d.1 x' y) with hYdef
    set G : Finset (U5 V k hm C m) := Y.image fun y => Sum.inr ⟨d.1, y⟩ with hG
    have hGcard : G.card = Y.card := by
      rw [hG]
      apply card_image_of_injective
      intro y y' hyy
      exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj hyy)).2
    calc c₃ * (n : ℝ) ≤ ((G.filter fun v => v ∉ Z.image ψ).card : ℝ) := by
          have h2 := card_le_filter_notMem_add G (Z.image ψ)
          have h5 : (Y.card : ℝ) ≤ ((G.filter fun v => v ∉ Z.image ψ).card : ℝ) + (K : ℝ) := by
            exact_mod_cast (by omega : Y.card ≤ (G.filter fun v => v ∉ Z.image ψ).card + K)
          linarith
      _ ≤ _ := by
          refine Nat.cast_le.2 (card_le_card ?_)
          intro v hv
          rw [mem_filter, hG, mem_image] at hv
          obtain ⟨⟨y, hy, rfl⟩, hvZ⟩ := hv
          rw [hYdef, mem_filter] at hy
          have hcl : cl5 α (Sum.inr ⟨d.1, y⟩ : U5 V k hm C m) =
              (T5 k J simp).cls τ (Sum.inl d) := rfl
          refine mem_filter.2 ⟨mem_univ _, hcl, hvZ, ?_⟩
          intro r haux hxr hrZ
          rcases hcol : r.colour with _ | ⟨g, long⟩ | g | ⟨g, τ'⟩
          · rw [hcol] at haux
            exact absurd haux Bool.false_ne_true
          · -- a requirement of colour `S_t`: its cells lie on lines in the coordinate `d`
            obtain ⟨x', w', h1, -, h3⟩ := req_image α r
              (Function.update ψ (Sum.inl d, i₀) (Sum.inr ⟨d.1, y⟩)) (hplace _ hcl r hrZ)
            have hc := (col5_eq_some hk hJ).1 r.col_eq
            rw [hcol] at hc
            obtain ⟨hg, hkind, hs⟩ := hc
            have hne : τ.kind ≠ TKind.simplex := by
              rw [hkind]
              exact nofun
            have hposlong : pos = long := by
              rw [hposdef, hkind]
            show (r.clones.image _, r.colour) ∈ _
            rw [hcol, h3, hs, image_posSet_S τ x' w' hne]
            have hx'd : coord x' d.1 = y := by
              have h4 := h1 _ hxr
              rw [Function.update_self] at h4
              exact cvert_eq_mk.1 h4.symm
            have hx'Z : ∀ d' : Dir k, d' ≠ d.1 →
                (cvert x' d' : U5 V k hm C m) ∈ Z.image ψ := by
              intro d' hd'
              have h4 : (Sum.inl ⟨d', Or.inl hne⟩ : Pos5 τ) ∈ r.clones.image Prod.fst := by
                rw [hs, inl_mem_posSet]
                exact mem_univ _
              obtain ⟨c, hc, hc1⟩ := mem_image.1 h4
              have hcx : c ≠ (Sum.inl d, i₀) := by
                intro h5
                rw [h5] at hc1
                exact hd' (congrArg Subtype.val (Sum.inl.inj hc1)).symm
              have hcZ : c ∈ Z := (mem_insert.1 (hrZ hc)).resolve_left hcx
              have h5 := h1 c hc
              rw [Function.update_of_ne hcx, hc1] at h5
              exact mem_image.2 ⟨c, hcZ, h5⟩
            have hx₀ : cellAt d.1 x' y₀ ∈ Bs := by
              rw [hBs, mem_filter]
              refine ⟨mem_univ _, coord_cellAt_self _ _ _, fun d' hd' => ?_⟩
              have h4 : (cvert (cellAt d.1 x' y₀) d' : U5 V k hm C m) = cvert x' d' :=
                cvert_eq_iff.2 (coord_cellAt_of_ne hd' _ _)
              rw [h4]
              exact hx'Z d' hd'
            have hxx : cellAt d.1 (cellAt d.1 x' y₀) y = x' := by
              apply cell_ext
              intro d'
              by_cases hd' : d' = d.1
              · rw [hd', coord_cellAt_self, hx'd]
              · rw [coord_cellAt_of_ne hd', coord_cellAt_of_ne hd']
            have hyx := hy.2 _ hx₀
            rw [hxx, hposlong, hg] at hyx
            show sE g long x' ∈ _
            exact sE_mem_haux5.2 ⟨hyx.2, hyx.1⟩
          · exact hXreq _ hcl r hrZ g hcol
          · rw [hcol] at haux
            exact absurd haux Bool.false_ne_true
  · -- the clone of a position `v_i`
    set G : Finset (U5 V k hm C m) :=
      (univ.filter fun v₀ : V => physCls α v₀ = (τ.seq i).1).map Function.Embedding.inl
      with hG
    have hGcard : c₃ * (n : ℝ) + (K : ℝ) ≤ (G.card : ℝ) := by
      rw [hG, card_map]
      exact hcls _
    calc c₃ * (n : ℝ) ≤ ((G.filter fun v => v ∉ Z.image ψ).card : ℝ) := by
          have h2 := card_le_filter_notMem_add G (Z.image ψ)
          have h5 : (G.card : ℝ) ≤ ((G.filter fun v => v ∉ Z.image ψ).card : ℝ) + (K : ℝ) := by
            exact_mod_cast (by omega : G.card ≤ (G.filter fun v => v ∉ Z.image ψ).card + K)
          linarith
      _ ≤ _ := by
          refine Nat.cast_le.2 (card_le_card ?_)
          intro v hv
          rw [mem_filter, hG, mem_map] at hv
          obtain ⟨⟨v₀, hv₀, rfl⟩, hvZ⟩ := hv
          rw [mem_filter] at hv₀
          have hcl : cl5 α (Sum.inl v₀ : U5 V k hm C m) =
              (T5 k J simp).cls τ (Sum.inr i) := congrArg Sum.inl hv₀.2
          refine mem_filter.2 ⟨mem_univ _, hcl, hvZ, ?_⟩
          intro r haux hxr hrZ
          rcases hcol : r.colour with _ | ⟨g, long⟩ | g | ⟨g, τ'⟩
          · rw [hcol] at haux
            exact absurd haux Bool.false_ne_true
          · -- a requirement of colour `S_t` contains no clone of a position `v_i`
            have hc := (col5_eq_some hk hJ).1 r.col_eq
            rw [hcol] at hc
            obtain ⟨-, -, hs⟩ := hc
            have h4 : (Sum.inr i : Pos5 τ) ∈ r.clones.image Prod.fst :=
              mem_image_of_mem Prod.fst hxr
            rw [hs, inr_mem_posSet] at h4
            exact absurd h4 (notMem_empty _)
          · exact hXreq _ hcl r hrZ g hcol
          · rw [hcol] at haux
            exact absurd haux Bool.false_ne_true

/-! ## Condition (ii) of Lemma 2.2 -/

lemma union_eq_union_split {β : Type*} [DecidableEq β] {I E A E' A' : Finset β}
    (hE : ∀ v ∈ E, v ∈ I) (hA : ∀ v ∈ A, v ∉ I) (hE' : ∀ v ∈ E', v ∈ I)
    (hA' : ∀ v ∈ A', v ∉ I) (h : E ∪ A = E' ∪ A') : E = E' ∧ A = A' := by
  constructor
  · ext v
    constructor
    · intro hv
      have h1 : v ∈ E' ∪ A' := by
        rw [← h]
        exact mem_union_left _ hv
      rcases mem_union.1 h1 with h2 | h2
      · exact h2
      · exact absurd (hE v hv) (hA' v h2)
    · intro hv
      have h1 : v ∈ E ∪ A := by
        rw [h]
        exact mem_union_left _ hv
      rcases mem_union.1 h1 with h2 | h2
      · exact h2
      · exact absurd (hE' v hv) (hA v h2)
  · ext v
    constructor
    · intro hv
      have h1 : v ∈ E' ∪ A' := by
        rw [← h]
        exact mem_union_right _ hv
      rcases mem_union.1 h1 with h2 | h2
      · exact absurd (hE' v h2) (hA v hv)
      · exact h2
    · intro hv
      have h1 : v ∈ E ∪ A := by
        rw [h]
        exact mem_union_right _ hv
      rcases mem_union.1 h1 with h2 | h2
      · exact absurd (hE v h2) (hA' v hv)
      · exact h2

/-- The first `j` anchors and the last `j` anchors of a block lie in the same classes only if
`j = k-1`: "a requirement of colour `L_j` and a requirement of colour `R_j` with `j < k-1`,
whose anchors lie in different classes". -/
lemma anchorPos_eq_imp (hk : 3 ≤ k) {σ σ' : BType k} (h1 : σ.1 = false) (h2 : σ'.1 = true)
    (hj : σ.j = σ'.j) (h : anchorPos σ = anchorPos σ') : σ.j = k - 1 := by
  have h3 := σ'.one_le_j
  have h4 := σ.j_le
  have h5 : (⟨0, by omega⟩ : Fin (k - 1)) ∈ anchorPos σ' := by
    unfold anchorPos
    rw [mem_filter, h2]
    simp only [ite_true]
    exact ⟨mem_univ _, by omega⟩
  rw [← h] at h5
  unfold anchorPos at h5
  rw [mem_filter, h1] at h5
  simp only [Bool.false_eq_true, ite_false] at h5
  omega

lemma image_fst_slotAnchors (g : Pool k J) (σ : BType k) (b : BCoord k hm) (z : ZMod m) :
    (slotAnchors g σ b z).image Prod.fst = (anchorPos σ).image g := by
  unfold slotAnchors
  rw [image_image]
  rfl

/-- The clones of a requirement of a main colour, placed into their classes: the vertices of the
edge of the requirement, and the `k`-set to which it decodes.  Here `L` is the set of the
indices of the letters of the requirement, and `E` is the set of the vertices at which they are
placed, all of which lie in the interior of the pool. -/
lemma req_dec [NeZero hm] [NeZero C] [Nonempty V] (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J)
    (α : Fin J × ZMod m ↪ V) {τ : Tmpl5 k J simp} {h : ℕ}
    (r : (T5 k J simp).Requirement τ h) (ψ : (T5 k J simp).Clone τ h → U5 V k hm C m)
    (hcl : ∀ c ∈ r.clones, cl5 α (ψ c) = (T5 k J simp).cls τ c.1)
    (hmain : (T5 k J simp).aux r.colour = false) :
    ∃ (x : CellC k hm C m) (w : Fin (τ.kind.len k J) → V) (L : Finset ℕ),
      (∀ c ∈ r.clones, ψ c = plFun τ x w c.1) ∧
      (∀ i : Fin (τ.kind.len k J), (i : ℕ) ∈ L → ∃ c ∈ r.clones, c.1 = Sum.inr i) ∧
      (∀ v ∈ (finL (τ.kind.len k J) L).image w, v ∈ interior α τ.g) ∧
      ((r.clones.image ψ = ((finL (τ.kind.len k J) L).image w).map Function.Embedding.inl ∧
          dec5 α (r.edge ψ) =
            ((finL (τ.kind.len k J) L).image w).map Function.Embedding.inl) ∨
        (∃ τ' : BType k, τ.kind ≠ TKind.simplex ∧ L = letterIdx k (τ.kind.len k J) τ' ∧
          r.clones.image ψ = slotCoords τ' x ∪
            ((finL (τ.kind.len k J) L).image w).map Function.Embedding.inl ∧
          dec5 α (r.edge ψ) = (((finL (τ.kind.len k J) L).image w) ∪
            anchorVerts α τ.g τ' x).map Function.Embedding.inl)) := by
  obtain ⟨x, w, h1, h2, h3⟩ := req_image α r ψ hcl
  have hc := (col5_eq_some hk hJ).1 r.col_eq
  -- the letters of the requirement are placed in the interior of the pool
  have hint : ∀ L : Finset ℕ,
      (∀ i : Fin (τ.kind.len k J), (i : ℕ) ∈ L → ∃ c ∈ r.clones, c.1 = Sum.inr i) →
      ∀ v ∈ (finL (τ.kind.len k J) L).image w, v ∈ interior α τ.g := by
    intro L hL v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    obtain ⟨c, hc, hc1⟩ := hL i (mem_finL.1 hi)
    rw [mem_interior_iff]
    intro a ha
    rw [h2 c hc i hc1] at ha
    exact (τ.seq i).2 a ha
  rcases hcol : r.colour with _ | ⟨g, long⟩ | g | ⟨g, τ'⟩
  · -- colour `P`
    rw [hcol] at hc
    obtain ⟨L, -, hs⟩ := hc
    have hL : ∀ i : Fin (τ.kind.len k J), (i : ℕ) ∈ L → ∃ c ∈ r.clones, c.1 = Sum.inr i := by
      intro i hi
      have h4 : (Sum.inr i : Pos5 τ) ∈ r.clones.image Prod.fst := by
        rw [hs, inr_mem_posSet]
        exact hi
      obtain ⟨c, hc, hc1⟩ := mem_image.1 h4
      exact ⟨c, hc, hc1⟩
    have himg : r.clones.image ψ =
        ((finL (τ.kind.len k J) L).image w).map Function.Embedding.inl := by
      rw [h3, hs, image_posSet_P]
    refine ⟨x, w, L, h1, hL, hint L hL, Or.inl ⟨himg, ?_⟩⟩
    show dec5 α (r.clones.image ψ, r.colour) = _
    rw [hcol, himg]
    rfl
  · rw [hcol] at hmain
    have h4 : (true : Bool) = false := hmain
    exact Bool.noConfusion h4
  · rw [hcol] at hmain
    have h4 : (true : Bool) = false := hmain
    exact Bool.noConfusion h4
  · -- colour `L_j` or `R_j`
    rw [hcol] at hc
    obtain ⟨hg, hkind, hs⟩ := hc
    have hL : ∀ i : Fin (τ.kind.len k J), (i : ℕ) ∈ letterIdx k (τ.kind.len k J) τ' →
        ∃ c ∈ r.clones, c.1 = Sum.inr i := by
      intro i hi
      have h4 : (Sum.inr i : Pos5 τ) ∈ r.clones.image Prod.fst := by
        rw [hs, inr_mem_posSet]
        exact hi
      obtain ⟨c, hc, hc1⟩ := mem_image.1 h4
      exact ⟨c, hc, hc1⟩
    have himg : r.clones.image ψ = slotCoords τ' x ∪
        ((finL (τ.kind.len k J) (letterIdx k (τ.kind.len k J) τ')).image w).map
          Function.Embedding.inl := by
      rw [h3, hs, image_posSet_B τ x w τ' hkind]
    refine ⟨x, w, letterIdx k (τ.kind.len k J) τ', h1, hL, hint _ hL,
      Or.inr ⟨τ', hkind, rfl, himg, ?_⟩⟩
    show dec5 α (r.clones.image ψ, r.colour) = _
    rw [hcol, himg, hg]
    exact dec5_bE α g τ' x _

/-- **Condition (ii) of Lemma 2.2** for the design of Section 5: "for every template and every
injective placement of clones of its positions, distinct requirements of main colours decode to
distinct `k`-subsets of `V`". -/
theorem decodeInjective_T5 [NeZero hm] [NeZero C] [Nonempty V] (hk : 3 ≤ k)
    (hJ : 2 * k ≤ 5 * J) (hm2 : m = 2 * hm) (α : Fin J × ZMod m ↪ V) (h : ℕ) :
    (T5 k J simp).DecodeInjective (cl5 α : U5 V k hm C m → Cls5 k J) h (dec5 α) := by
  classical
  intro τ ψ r₁ r₂ hmain₁ hmain₂ hinj hcl hne hdec
  -- the placement is injective, so the two requirements have different sets of vertices
  have himg : r₁.clones.image ψ ≠ r₂.clones.image ψ := by
    intro h1
    apply hne
    ext c
    constructor
    · intro hc
      have h2 : ψ c ∈ r₂.clones.image ψ := by
        rw [← h1]
        exact mem_image_of_mem _ hc
      obtain ⟨c', hc', hcc⟩ := mem_image.1 h2
      have h3 := hinj (mem_coe.2 (mem_union_right _ hc')) (mem_coe.2 (mem_union_left _ hc)) hcc
      rw [← h3]
      exact hc'
    · intro hc
      have h2 : ψ c ∈ r₁.clones.image ψ := by
        rw [h1]
        exact mem_image_of_mem _ hc
      obtain ⟨c', hc', hcc⟩ := mem_image.1 h2
      have h3 := hinj (mem_coe.2 (mem_union_left _ hc')) (mem_coe.2 (mem_union_right _ hc)) hcc
      rw [← h3]
      exact hc'
  obtain ⟨x₁, w₁, L₁, h11, h12, h13, h14⟩ :=
    req_dec hk hJ α r₁ ψ (fun c hc => hcl c (mem_union_left _ hc)) hmain₁
  obtain ⟨x₂, w₂, L₂, h21, h22, h23, h24⟩ :=
    req_dec hk hJ α r₂ ψ (fun c hc => hcl c (mem_union_right _ hc)) hmain₂
  -- the case of two requirements of colours `L_{k-1}` and `R_{k-1}`
  have key : ∀ (ra rb : (T5 k J simp).Requirement τ h) (xa xb : CellC k hm C m)
      (wa wb : Fin (τ.kind.len k J) → V) (σ σ' : BType k),
      (∀ c ∈ ra.clones, ∀ c' ∈ rb.clones, ψ c = ψ c' → c = c') →
      (∀ c ∈ ra.clones, ψ c = plFun τ xa wa c.1) →
      (∀ c ∈ rb.clones, ψ c = plFun τ xb wb c.1) →
      (∀ i : Fin (τ.kind.len k J), (i : ℕ) ∈ letterIdx k (τ.kind.len k J) σ →
        ∃ c ∈ ra.clones, c.1 = Sum.inr i) →
      (∀ i : Fin (τ.kind.len k J), (i : ℕ) ∈ letterIdx k (τ.kind.len k J) σ' →
        ∃ c ∈ rb.clones, c.1 = Sum.inr i) →
      τ.kind ≠ TKind.simplex → σ.1 = false → σ'.1 = true → σ.j = k - 1 → σ'.j = k - 1 →
      (finL (τ.kind.len k J) (letterIdx k (τ.kind.len k J) σ)).image wa =
        (finL (τ.kind.len k J) (letterIdx k (τ.kind.len k J) σ')).image wb → False := by
    intro ra rb xa xb wa wb σ σ' hinj' ha1 hb1 ha2 hb2 hkind hσ hσ' hj hj' hE
    have ht := len_ge_of_ne_simplex hJ hkind
    have h0 : (0 : ℕ) ∈ letterIdx k (τ.kind.len k J) σ := by
      unfold letterIdx
      rw [hσ]
      simp only [Bool.false_eq_true, ite_false, mem_range]
      omega
    have h1 : τ.kind.len k J - 1 ∈ letterIdx k (τ.kind.len k J) σ' := by
      unfold letterIdx
      rw [hσ']
      simp only [ite_true, mem_Ico]
      omega
    obtain ⟨ca, hca, hca1⟩ := ha2 ⟨0, by omega⟩ h0
    obtain ⟨cb, hcb, hcb1⟩ := hb2 ⟨τ.kind.len k J - 1, by omega⟩ h1
    have hcard : ((finL (τ.kind.len k J) (letterIdx k (τ.kind.len k J) σ)).image wa).card ≤ 1 := by
      refine le_trans card_image_le ?_
      rw [card_finL (letterIdx_lt σ (by omega)), card_letterIdx σ (by omega)]
      omega
    have h2 : wa ⟨0, by omega⟩ ∈
        (finL (τ.kind.len k J) (letterIdx k (τ.kind.len k J) σ)).image wa :=
      mem_image_of_mem _ (mem_finL.2 h0)
    have h3 : wb ⟨τ.kind.len k J - 1, by omega⟩ ∈
        (finL (τ.kind.len k J) (letterIdx k (τ.kind.len k J) σ)).image wa := by
      rw [hE]
      exact mem_image_of_mem _ (mem_finL.2 h1)
    have h4 := card_le_one.1 hcard _ h2 _ h3
    have h5 : ψ ca = ψ cb := by
      rw [ha1 ca hca, hb1 cb hcb, hca1, hcb1]
      show (Sum.inl (wa _) : U5 V k hm C m) = Sum.inl (wb _)
      rw [h4]
    have h6 := hinj' ca hca cb hcb h5
    rw [h6, hcb1] at hca1
    have h7 := Fin.ext_iff.1 (Sum.inr.inj hca1)
    simp only at h7
    omega
  rcases h14 with ⟨hi₁, hd₁⟩ | ⟨τ', hkind₁, hL₁, hi₁, hd₁⟩
  · rcases h24 with ⟨hi₂, hd₂⟩ | ⟨τ'', hkind₂, hL₂, hi₂, hd₂⟩
    · -- two requirements of colour `P`
      rw [hd₁, hd₂] at hdec
      apply himg
      rw [hi₁, hi₂, hdec]
    · -- colour `P` and colour `L_j` or `R_j`: "different numbers of anchors"
      rw [hd₁, hd₂] at hdec
      have h1 := map_injective _ hdec
      have h2 : (anchorVerts α τ.g τ'' x₂).Nonempty := by
        rw [← card_pos, card_anchorVerts]
        exact τ''.one_le_j
      obtain ⟨v, hv⟩ := h2
      have h3 : v ∈ (finL (τ.kind.len k J) L₁).image w₁ := by
        rw [h1]
        exact mem_union_right _ hv
      exact notMem_interior_of_mem_anchorVerts hv (h13 v h3)
  · rcases h24 with ⟨hi₂, hd₂⟩ | ⟨τ'', hkind₂, hL₂, hi₂, hd₂⟩
    · rw [hd₁, hd₂] at hdec
      have h1 := map_injective _ hdec
      have h2 : (anchorVerts α τ.g τ' x₁).Nonempty := by
        rw [← card_pos, card_anchorVerts]
        exact τ'.one_le_j
      obtain ⟨v, hv⟩ := h2
      have h3 : v ∈ (finL (τ.kind.len k J) L₂).image w₂ := by
        rw [← h1]
        exact mem_union_right _ hv
      exact notMem_interior_of_mem_anchorVerts hv (h23 v h3)
    · -- two requirements of colours `L_j` or `R_j`
      rw [hd₁, hd₂] at hdec
      have h1 := map_injective _ hdec
      obtain ⟨hE, hA⟩ := union_eq_union_split h13
        (fun v hv => notMem_interior_of_mem_anchorVerts hv) h23
        (fun v hv => notMem_interior_of_mem_anchorVerts hv) h1
      have hj : τ'.j = τ''.j := by
        have h2 := congrArg Finset.card hA
        rw [card_anchorVerts, card_anchorVerts] at h2
        exact h2
      have hsl : slotAnchors τ.g τ' x₁.1 x₁.2.2 = slotAnchors τ.g τ'' x₂.1 x₂.2.2 :=
        map_injective α hA
      by_cases hτ : τ' = τ''
      · -- the same colour: "the bijection (5.3) and the injectivity of the placement"
        subst hτ
        obtain ⟨hz, hb⟩ := slotAnchors_injective (by omega) hm2 τ.g τ' hsl
        have h6 : SlotAgree τ' x₁ x₂ := ⟨hz, hb⟩
        apply himg
        rw [hi₁, hi₂, slotCoords_eq_of_agree h6, hE]
      · -- `L_j` and `R_j`
        have hpos : anchorPos τ' = anchorPos τ'' := by
          have h2 := congrArg (fun s : Finset (Fin J × ZMod m) => s.image Prod.fst) hsl
          simp only [image_fst_slotAnchors] at h2
          exact Finset.image_injective τ.g.injective h2
        have hside : τ'.1 ≠ τ''.1 := by
          intro h2
          apply hτ
          refine Prod.ext h2 (Fin.ext ?_)
          unfold BType.j at hj
          omega
        rw [hL₁, hL₂] at hE
        rw [hL₁] at h12
        rw [hL₂] at h22
        cases h1' : τ'.1 with
        | false =>
          have h2' : τ''.1 = true := by
            cases h3 : τ''.1 with
            | false => exact absurd (h1'.trans h3.symm) hside
            | true => rfl
          have hjk := anchorPos_eq_imp hk h1' h2' hj hpos
          exact key r₁ r₂ x₁ x₂ w₁ w₂ τ' τ''
            (fun c hc c' hc' hcc => hinj (mem_coe.2 (mem_union_left _ hc))
              (mem_coe.2 (mem_union_right _ hc')) hcc)
            h11 h21 h12 h22 hkind₁ h1' h2' hjk (by omega) hE
        | true =>
          have h2' : τ''.1 = false := by
            cases h3 : τ''.1 with
            | false => rfl
            | true => exact absurd (h1'.trans h3.symm) hside
          have hjk := anchorPos_eq_imp hk h2' h1' hj.symm hpos.symm
          exact key r₂ r₁ x₂ x₁ w₂ w₁ τ'' τ'
            (fun c hc c' hc' hcc => hinj (mem_coe.2 (mem_union_right _ hc))
              (mem_coe.2 (mem_union_left _ hc')) hcc)
            h21 h11 h22 h12 hkind₁ h2' h1' hjk (by omega) hE.symm

/-! ## The host edges of auxiliary colours are possible; (M2) for sets of lines -/

/-- The edges of auxiliary colours of the host are possible edges of auxiliary colours
("A *host* is a set of possible edges"), if the interiors of the pools have at least `5J`
vertices. -/
theorem haux5_possible (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J) (α : Fin J × ZMod m ↪ V)
    (mark : RRow k J hm C → Finset (ZMod m) × ZMod m → Finset (ZMod m))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m)
    (hcard : ∀ g : Pool k J, 5 * J ≤ (interior α g).card)
    {f : Finset (U5 V k hm C m) × Col5 k J} (hf : f ∈ haux5 α mark ω) :
    (T5 k J simp).Possible (cl5 α) f ∧ (T5 k J simp).aux f.2 = true := by
  unfold haux5 at hf
  rcases mem_union.1 hf with h1 | h1
  · obtain ⟨p, -, rfl⟩ := mem_image.1 h1
    refine ⟨possible_sE hk hJ α p.1 _ p.2 ?_, rfl⟩
    have h2 := hcard p.1
    unfold wlen
    split_ifs <;> omega
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 h1
    have h2 := hcard p.1
    exact ⟨possible_xE hk hJ α p.1 p.2.1 (by omega) (mem_filter.1 hp).2, rfl⟩

/-- A nonempty finite set with at most `a₀` elements is the range of a family which is indexed
by `Fin a₀`. -/
lemma exists_enum {β : Type*} (Bs : Finset β) (a₀ : ℕ) (hne : Bs.Nonempty)
    (hcard : Bs.card ≤ a₀) : ∃ base : Fin a₀ → β, ∀ x, x ∈ Bs ↔ ∃ i, base i = x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨fun i => if h : (i : ℕ) < Bs.card then (Bs.equivFin.symm ⟨i, h⟩ : β) else x₀, ?_⟩
  intro x
  constructor
  · intro hx
    refine ⟨⟨(Bs.equivFin ⟨x, hx⟩ : ℕ), lt_of_lt_of_le (Bs.equivFin ⟨x, hx⟩).2 hcard⟩, ?_⟩
    have h1 : ((Bs.equivFin ⟨x, hx⟩ : Fin Bs.card) : ℕ) < Bs.card := (Bs.equivFin ⟨x, hx⟩).2
    show (if h : ((Bs.equivFin ⟨x, hx⟩ : Fin Bs.card) : ℕ) < Bs.card then
      (Bs.equivFin.symm ⟨_, h⟩ : β) else x₀) = x
    split_ifs
    rw [Fin.eta, Equiv.symm_apply_apply]
  · rintro ⟨i, rfl⟩
    show (if h : (i : ℕ) < Bs.card then (Bs.equivFin.symm ⟨i, h⟩ : β) else x₀) ∈ Bs
    split_ifs
    · exact (Bs.equivFin.symm _).2
    · exact hx₀

/-- (M2) for a set of at most `a₀` lines of cells, from (M2) for families of `a₀` lines (the
form in which it is stated in `Section5Choices.lean`). -/
theorem M2_finset
    (mark : RRow k J hm C → Finset (ZMod m) × ZMod m → Finset (ZMod m))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (g : Pool k J) (dir : Dir k) (pos : Bool)
    (a₀ : ℕ) (bound : ℝ)
    (hfam : ∀ base : Fin a₀ → CellC k hm C m, bound ≤
      ((univ.filter fun y : Fin (dirSize hm C m dir) => ∀ i : Fin a₀,
        (ChosenAt ω g (cellAt dir (base i) y) ↔ pos = true) ∧
        ¬ MarkedAt mark ω g (cellAt dir (base i) y)).card : ℝ))
    (hN : bound ≤ (dirSize hm C m dir : ℝ)) (Bs : Finset (CellC k hm C m))
    (hBs : Bs.card ≤ a₀) :
    bound ≤ ((univ.filter fun y : Fin (dirSize hm C m dir) => ∀ x' ∈ Bs,
      (ChosenAt ω g (cellAt dir x' y) ↔ pos = true) ∧
      ¬ MarkedAt mark ω g (cellAt dir x' y)).card : ℝ) := by
  rcases Bs.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, filter_true_of_mem (fun y _ x' hx' => absurd hx' (notMem_empty x')), card_univ,
      Fintype.card_fin]
    exact hN
  · obtain ⟨base, hbase⟩ := exists_enum Bs a₀ hne hBs
    refine le_trans (hfam base) (Nat.cast_le.2 (card_le_card ?_))
    intro y hy
    rw [mem_filter] at hy ⊢
    refine ⟨mem_univ _, fun x' hx' => ?_⟩
    obtain ⟨i, rfl⟩ := (hbase x').1 hx'
    exact hy.2 i

end

end TCF.Section5
