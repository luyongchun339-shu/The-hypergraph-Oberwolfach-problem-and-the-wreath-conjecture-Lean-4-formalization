/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section5Design.lean`: Section 5 of the paper, "Proof of Lemma 3.2" — Stage 3: the design.

"We describe the design to which we shall apply Lemma 2.2.  Its classes are the `J` anchor
classes and `U`, which we call *physical* classes, and `k` further classes, namely the sets
`𝓑_1, …, 𝓑_{k-2}` for the coordinates `b_1, …, b_{k-2}`, the set `{1, …, C}` for the coordinate
`c` and a copy of `Z_m` for `z`.  …  The colours are a main colour `P` and, for each pool,
auxiliary colours `S_{2k}`, `S_{5J}` and `X` and main colours `L_j` and `R_j` for
`1 ≤ j ≤ k-1`.  …  For each pool `g`, each `t ∈ {2k, 5J}` and each sequence of `t` physical
classes contained in `I_g`, there is a *word template*.  Its positions are `z`, the positions
`b_1, …, b_{k-2}, c`, which form the set `r`, and `v_1, …, v_t`, where `v_i` is assigned to the
`i`th class of the sequence.  Its coloured `k`-sets are listed in Table 1 …

If `s_i ≥ δn` in the retained rows, then, for each pool `g` and each sequence of `k+1` physical
classes contained in `I_g`, there is, in addition, a *simplex template*.  Its positions are
those of the set `r` and `v_1, …, v_{k+1}`.  The `k`-sets `{v_i} ∪ r` have colour `X` for
`1 ≤ i ≤ k+1`, and all `k`-subsets of `{v_1, …, v_{k+1}}` have colour `P`."

## The template system `T5 k J simp`

* The classes (`Cls5`): `Sum.inl none` is `U`, `Sum.inl (some A)` is the anchor class `A`, and
  `Sum.inr d` is the class of the coordinate `d` (`Dir k`: `b_1, …, b_{k-2}`, `c`, `z`).
* The colours (`Col5`): `P`, `S g long` (`S_{2k}` for `long = false` and `S_{5J}` for
  `long = true`), `X g`, and `B g τ` for a type `τ` of boundary windows (`L_j` or `R_j`, see
  `BType` in `Section5Grid.lean`); `g` is the pool.
* The templates (`Tmpl5`): a pool `g`, a kind (`TKind.word long` for the word templates with
  `t = 2k` or `t = 5J` letters, `TKind.simplex` for the simplex templates, which exist only if
  the flag `simp` is `true`), and a sequence of physical classes contained in `I_g`.
* The positions (`Pos5`): `Sum.inl d` is the position of the coordinate `d` (the simplex
  templates have no position `z`), and `Sum.inr i` is the position `v_{i+1}`; the letters are
  numbered from `0`.
* The coloured `k`-sets (`HasCol`): Table 1 and the description of the simplex templates.
-/
module

public import TightCycleFactors.Design
public import TightCycleFactors.Section5Grid
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

open Design

noncomputable section

variable {k J : ℕ} {simp : Bool}

/-! ## Classes, colours and templates -/

/-- The number `t ∈ {2k, 5J}` of letters of a word. -/
def wlen (k J : ℕ) (long : Bool) : ℕ := if long then 5 * J else 2 * k

lemma wlen_ge (hJ : 2 * k ≤ 5 * J) (long : Bool) : 2 * k ≤ wlen k J long := by
  unfold wlen
  split_ifs <;> omega

/-- The physical classes which are contained in the interior `I_g` of the pool `g`: the class
`U` (`none`) and the anchor classes which do not belong to the pool. -/
abbrev IntCls (g : Pool k J) : Type := {κ : Option (Fin J) // ∀ a, κ ≠ some (g a)}

/-- The classes of the design: the physical classes (`Sum.inl none` is `U`, and
`Sum.inl (some A)` is the anchor class `A`) and the `k` classes of the coordinates
`b_1, …, b_{k-2}`, `c` and `z`. -/
abbrev Cls5 (k J : ℕ) : Type := Option (Fin J) ⊕ Dir k

/-- The colours of the design: "a main colour `P` and, for each pool, auxiliary colours
`S_{2k}`, `S_{5J}` and `X` and main colours `L_j` and `R_j` for `1 ≤ j ≤ k-1`". -/
inductive Col5 (k J : ℕ) : Type
  | P : Col5 k J
  | S (g : Pool k J) (long : Bool) : Col5 k J
  | X (g : Pool k J) : Col5 k J
  | B (g : Pool k J) (τ : BType k) : Col5 k J
  deriving DecidableEq, Fintype

/-- The auxiliary colours are `S_{2k}`, `S_{5J}` and `X`. -/
def Col5.aux : Col5 k J → Bool
  | .P => false
  | .S _ _ => true
  | .X _ => true
  | .B _ _ => false

/-- A number for each of the four kinds of colours (used in case distinctions). -/
def Col5.rank : Col5 k J → ℕ
  | .P => 0
  | .S _ _ => 1
  | .X _ => 2
  | .B _ _ => 3

/-- The kinds of templates: word templates with `t = 2k` letters (`word false`) or `t = 5J`
letters (`word true`), and simplex templates. -/
inductive TKind : Type
  | word (long : Bool) : TKind
  | simplex : TKind
  deriving DecidableEq, Fintype

/-- The number of the positions `v_i` of a template. -/
def TKind.len (k J : ℕ) : TKind → ℕ
  | .word long => wlen k J long
  | .simplex => k + 1

/-- The templates of the design.  The simplex templates exist only if `simp = true`, that is,
"If `s_i ≥ δn` in the retained rows". -/
structure Tmpl5 (k J : ℕ) (simp : Bool) : Type where
  /-- the pool -/
  g : Pool k J
  /-- the kind of the template -/
  kind : TKind
  /-- simplex templates exist only if `simp = true` -/
  ok : kind = TKind.simplex → simp = true
  /-- the sequence of physical classes contained in `I_g` -/
  seq : Fin (kind.len k J) → IntCls g
  deriving DecidableEq, Fintype

/-- The positions of the coordinates: `z` (for the word templates only) and
`b_1, …, b_{k-2}, c`, "which form the set `r`". -/
abbrev CPos (kind : TKind) (k : ℕ) : Type := {d : Dir k // kind ≠ TKind.simplex ∨ d ≠ Dir.z}

/-- The positions of a template: the positions of the coordinates and the positions
`v_1, …, v_t` (numbered from `0`). -/
abbrev Pos5 (τ : Tmpl5 k J simp) : Type := CPos τ.kind k ⊕ Fin (τ.kind.len k J)

/-! ## The coloured `k`-sets of positions -/

/-- The positions `v_i` with `i ∈ L`. -/
def finL (t : ℕ) (L : Finset ℕ) : Finset (Fin t) := univ.filter fun i => (i : ℕ) ∈ L

lemma mem_finL {t : ℕ} {L : Finset ℕ} {i : Fin t} : i ∈ finL t L ↔ (i : ℕ) ∈ L := by
  unfold finL
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma card_finL {t : ℕ} {L : Finset ℕ} (h : ∀ x ∈ L, x < t) : (finL t L).card = L.card := by
  apply card_bij (fun (i : Fin t) _ => (i : ℕ))
  · intro i hi
    exact mem_finL.1 hi
  · intro i _ i' _ hii
    exact Fin.ext hii
  · intro x hx
    exact ⟨⟨x, h x hx⟩, mem_finL.2 hx, rfl⟩

/-- The set of positions which consists of the positions of the coordinates in `D` and of the
positions `v_i` with `i ∈ L`. -/
def posSet (τ : Tmpl5 k J simp) (D : Finset (Dir k)) (L : Finset ℕ) : Finset (Pos5 τ) :=
  (D.subtype fun d => τ.kind ≠ TKind.simplex ∨ d ≠ Dir.z).disjSum (finL (τ.kind.len k J) L)

lemma inl_mem_posSet {τ : Tmpl5 k J simp} {D : Finset (Dir k)} {L : Finset ℕ}
    {d : CPos τ.kind k} : (Sum.inl d : Pos5 τ) ∈ posSet τ D L ↔ d.1 ∈ D := by
  unfold posSet
  rw [inl_mem_disjSum, mem_subtype]

lemma inr_mem_posSet {τ : Tmpl5 k J simp} {D : Finset (Dir k)} {L : Finset ℕ}
    {i : Fin (τ.kind.len k J)} : (Sum.inr i : Pos5 τ) ∈ posSet τ D L ↔ (i : ℕ) ∈ L := by
  unfold posSet
  rw [inr_mem_disjSum, mem_finL]

lemma card_posSet (τ : Tmpl5 k J simp) {D : Finset (Dir k)} {L : Finset ℕ}
    (hD : ∀ d ∈ D, τ.kind ≠ TKind.simplex ∨ d ≠ Dir.z) (hL : ∀ x ∈ L, x < τ.kind.len k J) :
    (posSet τ D L).card = D.card + L.card := by
  unfold posSet
  rw [card_disjSum, card_subtype, card_finL hL, filter_true_of_mem hD]

/-- The sets of indices of the `k`-sets of letters of colour `P`: the windows
`{v_i, …, v_{i+k-1}}` of a word, and all `k`-subsets of `{v_1, …, v_{k+1}}` for a simplex
template. -/
def IsPWindow (k J : ℕ) : TKind → Finset ℕ → Prop
  | .word long, L => ∃ i, i + k ≤ wlen k J long ∧ L = Ico i (i + k)
  | .simplex, L => L ⊆ range (k + 1) ∧ L.card = k

/-- The indices of the letters of a boundary window of the type `τ'` of a word with `t`
letters: the first `k-j` letters for the type `L_j`, and the last `k-j` letters for the type
`R_j`. -/
def letterIdx (k t : ℕ) (τ' : BType k) : Finset ℕ :=
  if τ'.1 then Ico (t - (k - τ'.j)) t else range (k - τ'.j)

lemma letterIdx_lt {t : ℕ} (τ' : BType k) (ht : k ≤ t) : ∀ x ∈ letterIdx k t τ', x < t := by
  intro x hx
  have h1 := τ'.one_le_j
  unfold letterIdx at hx
  split_ifs at hx
  · exact (mem_Ico.1 hx).2
  · have := mem_range.1 hx
    omega

lemma card_letterIdx {t : ℕ} (τ' : BType k) (ht : k ≤ t) :
    (letterIdx k t τ').card = k - τ'.j := by
  unfold letterIdx
  split_ifs
  · rw [Nat.card_Ico]
    omega
  · rw [card_range]

lemma letterIdx_injective {t : ℕ} (hk : 1 ≤ k) (ht : 2 * k ≤ t) {τ' τ'' : BType k}
    (h : letterIdx k t τ' = letterIdx k t τ'') : τ' = τ'' := by
  have h1 := τ'.one_le_j
  have h2 := τ'.j_le
  have h3 := τ''.one_le_j
  have h4 := τ''.j_le
  have hc := congrArg Finset.card h
  rw [card_letterIdx τ' (by omega), card_letterIdx τ'' (by omega)] at hc
  have hj : τ'.j = τ''.j := by omega
  have h5 : τ'.2 = τ''.2 := by
    apply Fin.ext
    unfold BType.j at hj
    omega
  have h6 : τ'.1 = τ''.1 := by
    by_contra hne
    -- one of the two sets contains `0`, and the other does not
    have h0 : ∀ σ : BType k, σ.1 = false → 0 ∈ letterIdx k t σ := by
      intro σ hσ
      have := σ.j_le
      unfold letterIdx
      rw [hσ]
      simp only [Bool.false_eq_true, ite_false, mem_range]
      omega
    have h0' : ∀ σ : BType k, σ.1 = true → 0 ∉ letterIdx k t σ := by
      intro σ hσ
      have := σ.one_le_j
      unfold letterIdx
      rw [hσ]
      simp only [ite_true, mem_Ico, not_and, not_lt]
      omega
    cases h7 : τ'.1 <;> cases h8 : τ''.1
    · exact hne (h7.trans h8.symm)
    · exact h0' τ'' h8 (h ▸ h0 τ' h7)
    · exact h0' τ' h7 (h.symm ▸ h0 τ'' h8)
    · exact hne (h7.trans h8.symm)
  exact Prod.ext h6 h5

/-- **Table 1** and the coloured `k`-sets of the simplex templates: the set `s` of positions of
the template `τ` has the colour `c`.

* `S_t` on `{z} ∪ r` (once);
* `X` on `{v_i} ∪ r` for `1 ≤ i ≤ t`;
* `P` on `{v_i, …, v_{i+k-1}}` for `1 ≤ i ≤ t-k+1` (for a simplex template: on all `k`-subsets
  of `{v_1, …, v_{k+1}}`);
* `L_j` on `D_{L_j} ∪ {v_1, …, v_{k-j}}` and `R_j` on `D_{R_j} ∪ {v_{t-k+j+1}, …, v_t}` for
  `1 ≤ j ≤ k-1`, where `D_{L_j} = (z, b_{k-j}, …, b_{k-2})` and `D_{R_j} = (z, b_1, …, b_{j-1})`
  (equation (5.3); see `coordPos`). -/
def HasCol (τ : Tmpl5 k J simp) (s : Finset (Pos5 τ)) : Col5 k J → Prop
  | .S g long => τ.g = g ∧ τ.kind = TKind.word long ∧ s = posSet τ univ ∅
  | .X g => τ.g = g ∧ ∃ i : Fin (τ.kind.len k J), s = posSet τ (univ.erase Dir.z) {(i : ℕ)}
  | .P => ∃ L : Finset ℕ, IsPWindow k J τ.kind L ∧ s = posSet τ ∅ L
  | .B g τ' => τ.g = g ∧ τ.kind ≠ TKind.simplex ∧
      s = posSet τ (insert Dir.z ((coordPos τ').image Dir.b))
        (letterIdx k (τ.kind.len k J) τ')

lemma len_ge_of_ne_simplex (hJ : 2 * k ≤ 5 * J) {kind : TKind} (h : kind ≠ TKind.simplex) :
    2 * k ≤ kind.len k J := by
  cases kind with
  | word long => exact wlen_ge hJ long
  | simplex => exact absurd rfl h

/-- Every coloured set of positions is a `k`-set. -/
lemma HasCol.card (hk : 2 ≤ k) (hJ : 2 * k ≤ 5 * J) {τ : Tmpl5 k J simp} {s : Finset (Pos5 τ)}
    {c : Col5 k J} (h : HasCol τ s c) : s.card = k := by
  cases c with
  | S g long =>
    obtain ⟨-, hkind, hs⟩ := h
    rw [hs, card_posSet τ (fun d _ => Or.inl (by rw [hkind]; exact nofun))
      (fun x hx => absurd hx (notMem_empty x)), card_univ, card_dir, card_empty]
    omega
  | X g =>
    obtain ⟨-, i, hs⟩ := h
    rw [hs, card_posSet τ (fun d hd => Or.inr (ne_of_mem_erase hd))
      (fun x hx => by rw [mem_singleton.1 hx]; exact i.2),
      card_erase_of_mem (mem_univ _), card_univ, card_dir, card_singleton]
    omega
  | P =>
    obtain ⟨L, hL, hs⟩ := h
    rw [hs]
    cases hkind : τ.kind with
    | word long =>
      rw [hkind] at hL
      obtain ⟨i, hi, rfl⟩ := hL
      rw [card_posSet τ (fun d hd => absurd hd (notMem_empty d))
        (fun x hx => by
          rw [hkind]
          have := (mem_Ico.1 hx).2
          show x < wlen k J long
          omega), card_empty, Nat.card_Ico]
      omega
    | simplex =>
      rw [hkind] at hL
      rw [card_posSet τ (fun d hd => absurd hd (notMem_empty d))
        (fun x hx => by
          rw [hkind]
          exact mem_range.1 (hL.1 hx)), card_empty, hL.2, zero_add]
  | B g τ' =>
    obtain ⟨-, hkind, hs⟩ := h
    have ht := len_ge_of_ne_simplex hJ hkind
    have h1 := τ'.one_le_j
    have h2 := τ'.j_le
    rw [hs, card_posSet τ (fun d hd => by
        rcases mem_insert.1 hd with rfl | hd
        · exact Or.inl hkind
        · obtain ⟨a, -, rfl⟩ := mem_image.1 hd
          exact Or.inr nofun)
      (letterIdx_lt τ' (by omega)), card_letterIdx τ' (by omega), card_insert_of_notMem (by
        intro hz
        obtain ⟨a, -, ha⟩ := mem_image.1 hz
        exact absurd ha nofun),
      card_image_of_injective _ (fun a a' haa => by injection haa), card_coordPos]
    omega

/-- A set of positions has at most one colour. -/
lemma HasCol.unique (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J) {τ : Tmpl5 k J simp}
    {s : Finset (Pos5 τ)} {c c' : Col5 k J} (h : HasCol τ s c) (h' : HasCol τ s c') :
    c = c' := by
  have hcpos : τ.kind ≠ TKind.simplex ∨ (Dir.c : Dir k) ≠ Dir.z := Or.inr nofun
  -- the cases in which the constructor of `c` does not come after that of `c'`
  have key : ∀ c c' : Col5 k J, c.rank ≤ c'.rank → HasCol τ s c → HasCol τ s c' →
      c = c' := by
    intro c c' hle h h'
    cases c with
    | P =>
      obtain ⟨L, hL, hs⟩ := h
      cases c' with
      | P => rfl
      | S g' long' =>
        obtain ⟨-, -, hs'⟩ := h'
        have h1 : (Sum.inl ⟨Dir.c, hcpos⟩ : Pos5 τ) ∈ s := by
          rw [hs', inl_mem_posSet]
          exact mem_univ _
        rw [hs, inl_mem_posSet] at h1
        exact absurd h1 (notMem_empty _)
      | X g' =>
        obtain ⟨-, i, hs'⟩ := h'
        have h1 : (Sum.inl ⟨Dir.c, hcpos⟩ : Pos5 τ) ∈ s := by
          rw [hs', inl_mem_posSet]
          exact mem_erase.2 ⟨nofun, mem_univ _⟩
        rw [hs, inl_mem_posSet] at h1
        exact absurd h1 (notMem_empty _)
      | B g' τ' =>
        obtain ⟨-, hkind, hs'⟩ := h'
        have h1 : (Sum.inl ⟨Dir.z, Or.inl hkind⟩ : Pos5 τ) ∈ s := by
          rw [hs', inl_mem_posSet]
          exact mem_insert_self _ _
        rw [hs, inl_mem_posSet] at h1
        exact absurd h1 (notMem_empty _)
    | S g long =>
      obtain ⟨hg, hkind, hs⟩ := h
      cases c' with
      | P => exact absurd hle (by simp [Col5.rank])
      | S g' long' =>
        obtain ⟨hg', hkind', -⟩ := h'
        rw [hkind] at hkind'
        injection hkind' with hlong
        rw [← hg, ← hg', hlong]
      | X g' =>
        obtain ⟨-, i, hs'⟩ := h'
        have h1 : (Sum.inr i : Pos5 τ) ∈ s := by
          rw [hs', inr_mem_posSet]
          exact mem_singleton_self _
        rw [hs, inr_mem_posSet] at h1
        exact absurd h1 (notMem_empty _)
      | B g' τ' =>
        obtain ⟨-, -, hs'⟩ := h'
        have h1 : (Sum.inl ⟨Dir.c, hcpos⟩ : Pos5 τ) ∈ s := by
          rw [hs, inl_mem_posSet]
          exact mem_univ _
        rw [hs', inl_mem_posSet] at h1
        rcases mem_insert.1 h1 with h2 | h2
        · exact absurd h2 nofun
        · obtain ⟨a, -, ha⟩ := mem_image.1 h2
          exact absurd ha nofun
    | X g =>
      obtain ⟨hg, i, hs⟩ := h
      cases c' with
      | P => exact absurd hle (by simp [Col5.rank])
      | S g' long' => exact absurd hle (by simp [Col5.rank])
      | X g' =>
        obtain ⟨hg', -, -⟩ := h'
        rw [← hg, ← hg']
      | B g' τ' =>
        obtain ⟨-, -, hs'⟩ := h'
        have h1 : (Sum.inl ⟨Dir.c, hcpos⟩ : Pos5 τ) ∈ s := by
          rw [hs, inl_mem_posSet]
          exact mem_erase.2 ⟨nofun, mem_univ _⟩
        rw [hs', inl_mem_posSet] at h1
        rcases mem_insert.1 h1 with h2 | h2
        · exact absurd h2 nofun
        · obtain ⟨a, -, ha⟩ := mem_image.1 h2
          exact absurd ha nofun
    | B g τ' =>
      obtain ⟨hg, hkind, hs⟩ := h
      cases c' with
      | P => exact absurd hle (by simp [Col5.rank])
      | S g' long' => exact absurd hle (by simp [Col5.rank])
      | X g' => exact absurd hle (by simp [Col5.rank])
      | B g' τ'' =>
        obtain ⟨hg', -, hs'⟩ := h'
        have ht := len_ge_of_ne_simplex hJ hkind
        have h1 : letterIdx k (τ.kind.len k J) τ' = letterIdx k (τ.kind.len k J) τ'' := by
          ext x
          constructor
          · intro hx
            have hxt := letterIdx_lt τ' (by omega) x hx
            have h2 : (Sum.inr ⟨x, hxt⟩ : Pos5 τ) ∈ s := by
              rw [hs, inr_mem_posSet]
              exact hx
            rw [hs', inr_mem_posSet] at h2
            exact h2
          · intro hx
            have hxt := letterIdx_lt τ'' (by omega) x hx
            have h2 : (Sum.inr ⟨x, hxt⟩ : Pos5 τ) ∈ s := by
              rw [hs', inr_mem_posSet]
              exact hx
            rw [hs, inr_mem_posSet] at h2
            exact h2
        rw [← hg, ← hg', letterIdx_injective (by omega) ht h1]
  rcases le_total c.rank c'.rank with hle | hle
  · exact key c c' hle h h'
  · exact (key c' c hle h' h).symm

open Classical in
/-- The colour of a set of positions of a template (`none` if the set has no colour). -/
def col5 (τ : Tmpl5 k J simp) (s : Finset (Pos5 τ)) : Option (Col5 k J) :=
  if h : s.card = k ∧ ∃ c, HasCol τ s c then some (Classical.choose h.2) else none

lemma col5_card (τ : Tmpl5 k J simp) (s : Finset (Pos5 τ)) (c : Col5 k J)
    (h : col5 τ s = some c) : s.card = k := by
  unfold col5 at h
  split_ifs at h with h1
  exact h1.1

lemma col5_eq_some (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J) {τ : Tmpl5 k J simp}
    {s : Finset (Pos5 τ)} {c : Col5 k J} : col5 τ s = some c ↔ HasCol τ s c := by
  constructor
  · intro h
    unfold col5 at h
    split_ifs at h with h1
    rw [Option.some.injEq] at h
    rw [← h]
    exact Classical.choose_spec h1.2
  · intro h
    have h1 : s.card = k ∧ ∃ c, HasCol τ s c := ⟨h.card (by omega) hJ, c, h⟩
    unfold col5
    split_ifs
    congr 1
    exact HasCol.unique hk hJ (Classical.choose_spec h1.2) h

/-- A template has a bounded number of positions. -/
lemma card_pos5_le (hk : 2 ≤ k) (τ : Tmpl5 k J simp) :
    Fintype.card (Pos5 τ) ≤ 3 * k + 5 * J + 1 := by
  rw [Fintype.card_sum, Fintype.card_fin]
  have h1 : Fintype.card (CPos τ.kind k) ≤ Fintype.card (Dir k) := Fintype.card_subtype_le _
  rw [card_dir] at h1
  have h2 : τ.kind.len k J ≤ 2 * k + 5 * J + 1 := by
    cases τ.kind with
    | word long =>
      show wlen k J long ≤ _
      unfold wlen
      split_ifs <;> omega
    | simplex =>
      show k + 1 ≤ _
      omega
  omega

/-- **The template system of Section 5.** -/
abbrev T5 (k J : ℕ) (simp : Bool) : TemplateSystem k where
  Cls := Cls5 k J
  Col := Col5 k J
  Tmpl := Tmpl5 k J simp
  Pos := fun τ => Pos5 τ
  aux := Col5.aux
  cls := fun τ p =>
    Sum.elim (fun d : CPos τ.kind k => (Sum.inr d.1 : Cls5 k J))
      (fun i => (Sum.inl (τ.seq i).1 : Cls5 k J)) p
  col := fun τ s => col5 τ s
  col_card := fun τ s c h => col5_card τ s c h

/-! ## The vertex set and the classes of the vertices -/

variable {V : Type*} [Fintype V] [DecidableEq V] {hm C m : ℕ}

/-- The vertex set of the design: the set `V` (which is partitioned into the physical classes)
and, for each coordinate `d`, the class of `d`, which has `dirSize hm C m d` elements (`m/2` for
`b_1, …, b_{k-2}`, `C` for `c`, and `m` for `z`). -/
abbrev U5 (V : Type*) (k hm C m : ℕ) : Type _ := V ⊕ ((d : Dir k) × Fin (dirSize hm C m d))

open Classical in
/-- The physical class of a vertex of `V`: `some A` for the vertices of the anchor class `A`,
and `none` for the vertices of `U`.  Here `α (A, x)` is the vertex of the anchor class `A` with
the label `x`. -/
def physCls (α : Fin J × ZMod m ↪ V) (v : V) : Option (Fin J) :=
  if h : ∃ p, α p = v then some (Classical.choose h).1 else none

lemma physCls_apply (α : Fin J × ZMod m ↪ V) (p : Fin J × ZMod m) :
    physCls α (α p) = some p.1 := by
  unfold physCls
  have h : ∃ q, α q = α p := ⟨p, rfl⟩
  split_ifs
  rw [α.injective (Classical.choose_spec h)]

lemma physCls_eq_some {α : Fin J × ZMod m ↪ V} {v : V} {A : Fin J} :
    physCls α v = some A ↔ ∃ x, α (A, x) = v := by
  constructor
  · intro h
    unfold physCls at h
    split_ifs at h with h1
    rw [Option.some.injEq] at h
    refine ⟨(Classical.choose h1).2, ?_⟩
    rw [← h]
    exact Classical.choose_spec h1
  · rintro ⟨x, rfl⟩
    exact physCls_apply α (A, x)

lemma physCls_eq_none {α : Fin J × ZMod m ↪ V} {v : V} :
    physCls α v = none ↔ ∀ p, α p ≠ v := by
  unfold physCls
  constructor
  · intro h p hp
    split_ifs at h with h1
    exact h1 ⟨p, hp⟩
  · intro h
    split_ifs with h1
    · obtain ⟨p, hp⟩ := h1
      exact absurd hp (h p)
    · rfl

/-- A vertex lies in the interior of a pool if and only if its physical class is contained in
the interior. -/
lemma mem_interior_iff [NeZero m] {α : Fin J × ZMod m ↪ V} {g : Pool k J} {v : V} :
    v ∈ interior α g ↔ ∀ a, physCls α v ≠ some (g a) := by
  rw [mem_interior]
  constructor
  · intro h a ha
    obtain ⟨x, hx⟩ := physCls_eq_some.1 ha
    exact h (g a, x) hx a rfl
  · intro h p hp a ha
    apply h a
    rw [← hp, physCls_apply, ha]

/-- The class of a vertex of the design. -/
def cl5 (α : Fin J × ZMod m ↪ V) : U5 V k hm C m → Cls5 k J :=
  Sum.elim (fun v => Sum.inl (physCls α v)) (fun p => Sum.inr p.1)

/-! ## Cells and their coordinates -/

section Coord

variable [NeZero m]

/-- The coordinate `d` of a cell, as an element of the class of `d`. -/
def coord (x : CellC k hm C m) : (d : Dir k) → Fin (dirSize hm C m d)
  | .b a => x.1 a
  | .c => x.2.1
  | .z => ⟨x.2.2.val, ZMod.val_lt _⟩

/-- The cell with given coordinates. -/
def cellOf (y : (d : Dir k) → Fin (dirSize hm C m d)) : CellC k hm C m :=
  (fun a => y (Dir.b a), y Dir.c, ((y Dir.z : ℕ) : ZMod m))

lemma cellOf_coord (x : CellC k hm C m) : cellOf (coord x) = x := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show ((x.2.2.val : ℕ) : ZMod m) = x.2.2
  exact ZMod.natCast_zmod_val _

lemma coord_cellOf (y : (d : Dir k) → Fin (dirSize hm C m d)) : coord (cellOf y) = y := by
  funext d
  cases d with
  | b a => rfl
  | c => rfl
  | z =>
    apply Fin.ext
    show (((y Dir.z : ℕ) : ZMod m)).val = (y Dir.z : ℕ)
    exact ZMod.val_natCast_of_lt (y Dir.z).2

lemma coord_injective : Function.Injective (coord : CellC k hm C m → _) := by
  intro x x' h
  rw [← cellOf_coord x, ← cellOf_coord x', h]

lemma coord_cellAt_self (d : Dir k) (x : CellC k hm C m) (y : Fin (dirSize hm C m d)) :
    coord (cellAt d x y) d = y := by
  cases d with
  | b a => exact Function.update_self a y x.1
  | c => rfl
  | z =>
    apply Fin.ext
    show (((y : ℕ) : ZMod m)).val = (y : ℕ)
    exact ZMod.val_natCast_of_lt y.2

lemma coord_cellAt_of_ne {d d' : Dir k} (h : d' ≠ d) (x : CellC k hm C m)
    (y : Fin (dirSize hm C m d)) : coord (cellAt d x y) d' = coord x d' := by
  cases d with
  | b a =>
    cases d' with
    | b a' =>
      have h1 : a' ≠ a := fun h2 => h (by rw [h2])
      exact Function.update_of_ne h1 y x.1
    | c => rfl
    | z => rfl
  | c =>
    cases d' with
    | b a' => rfl
    | c => exact absurd rfl h
    | z => rfl
  | z =>
    cases d' with
    | b a' => rfl
    | c => rfl
    | z => exact absurd rfl h

/-- A cell is determined by its coordinates. -/
lemma cell_ext {x x' : CellC k hm C m} (h : ∀ d, coord x d = coord x' d) : x = x' :=
  coord_injective (funext h)

/-- The vertex of the class of the coordinate `d` which is the coordinate `d` of the cell
`x`. -/
def cvert (x : CellC k hm C m) (d : Dir k) : U5 V k hm C m := Sum.inr ⟨d, coord x d⟩

lemma cvert_dir {x x' : CellC k hm C m} {d d' : Dir k}
    (h : (cvert x d : U5 V k hm C m) = cvert x' d') : d = d' := by
  have h1 := Sum.inr.inj h
  exact congrArg Sigma.fst h1

lemma cvert_eq_iff {x x' : CellC k hm C m} {d : Dir k} :
    (cvert x d : U5 V k hm C m) = cvert x' d ↔ coord x d = coord x' d := by
  constructor
  · intro h
    have h1 := Sum.inr.inj h
    exact eq_of_heq (Sigma.mk.inj h1).2
  · intro h
    unfold cvert
    rw [h]

lemma cvert_eq_mk {x : CellC k hm C m} {d : Dir k} {y : Fin (dirSize hm C m d)} :
    (cvert x d : U5 V k hm C m) = Sum.inr ⟨d, y⟩ ↔ coord x d = y := by
  constructor
  · intro h
    have h1 := Sum.inr.inj h
    exact eq_of_heq (Sigma.mk.inj h1).2
  · intro h
    unfold cvert
    rw [h]

lemma cvert_injective (x : CellC k hm C m) :
    Function.Injective (cvert x : Dir k → U5 V k hm C m) := fun _ _ h => cvert_dir h

lemma cvert_ne_inl (x : CellC k hm C m) (d : Dir k) (v : V) :
    (cvert x d : U5 V k hm C m) ≠ Sum.inl v := nofun

/-- Every vertex of the class of the coordinate `d` is the coordinate `d` of a cell on the line
through `x` along which `d` varies. -/
lemma cvert_cellAt (d : Dir k) (x : CellC k hm C m) (y : Fin (dirSize hm C m d)) :
    (cvert (cellAt d x y) d : U5 V k hm C m) = Sum.inr ⟨d, y⟩ := by
  unfold cvert
  rw [coord_cellAt_self]

/-- "`{z} ∪ r`": the set of the `k` coordinates of a cell. -/
def cellSet (x : CellC k hm C m) : Finset (U5 V k hm C m) := univ.image (cvert x)

/-- "`r`": the set of the `k-1` coordinates of the row of a cell. -/
def rowSet (x : CellC k hm C m) : Finset (U5 V k hm C m) := (univ.erase Dir.z).image (cvert x)

lemma cellSet_injective :
    Function.Injective (cellSet : CellC k hm C m → Finset (U5 V k hm C m)) := by
  intro x x' h
  apply cell_ext
  intro d
  have h1 : (cvert x d : U5 V k hm C m) ∈ cellSet x' := by
    rw [← h]
    exact mem_image_of_mem _ (mem_univ d)
  obtain ⟨d', -, hd'⟩ := mem_image.1 h1
  have h2 := cvert_dir hd'
  subst h2
  exact (cvert_eq_iff.1 hd').symm

lemma rowSet_eq_iff {x x' : CellC k hm C m} :
    (rowSet x : Finset (U5 V k hm C m)) = rowSet x' ↔
      ∀ d, d ≠ Dir.z → coord x d = coord x' d := by
  constructor
  · intro h d hd
    have h1 : (cvert x d : U5 V k hm C m) ∈ rowSet x' := by
      rw [← h]
      exact mem_image_of_mem _ (mem_erase.2 ⟨hd, mem_univ d⟩)
    obtain ⟨d', -, hd'⟩ := mem_image.1 h1
    have h2 := cvert_dir hd'
    subst h2
    exact (cvert_eq_iff.1 hd').symm
  · intro h
    unfold rowSet
    apply image_congr
    intro d hd
    exact cvert_eq_iff.2 (h d (ne_of_mem_erase hd))

/-! ## Placements -/

/-- The map of the placement of the template `τ` which is given by a cell `x` and by the
sequence `w` of the vertices at the positions `v_1, …, v_t`: the position of the coordinate `d`
is mapped to the coordinate `d` of the cell. -/
def plFun (τ : Tmpl5 k J simp) (x : CellC k hm C m) (w : Fin (τ.kind.len k J) → V) :
    Pos5 τ → U5 V k hm C m :=
  Sum.elim (fun d => cvert x d.1) (fun i => Sum.inl (w i))

lemma plFun_injective (τ : Tmpl5 k J simp) (x : CellC k hm C m)
    {w : Fin (τ.kind.len k J) → V} (hw : Function.Injective w) :
    Function.Injective (plFun τ x w) := by
  rintro (d | i) (d' | i') h
  · exact congrArg Sum.inl (Subtype.ext (cvert_dir h))
  · exact absurd h (cvert_ne_inl x d.1 (w i'))
  · exact absurd h.symm (cvert_ne_inl x d'.1 (w i))
  · exact congrArg Sum.inr (hw (Sum.inl.inj h))

/-- The placement of the template `τ` which is given by a cell `x` and a sequence `w` of
distinct vertices of the classes of the sequence of `τ`.  For a word template, "A placement of
a word template thus describes a word `v_1 ⋯ v_t` in the gap `z` of the row `(g, r)`", and for
a simplex template, it "describes a cycle of length `k+1` of the row `(g, r)`" (the coordinate
`z` of the cell is then irrelevant). -/
def mkPl (α : Fin J × ZMod m ↪ V) (τ : Tmpl5 k J simp) (x : CellC k hm C m)
    (w : Fin (τ.kind.len k J) → V) (hw : Function.Injective w)
    (hcl : ∀ i, physCls α (w i) = (τ.seq i).1) :
    (T5 k J simp).Placement (cl5 α : U5 V k hm C m → Cls5 k J) τ :=
  ⟨plFun τ x w, plFun_injective τ x hw, by
    rintro (d | i)
    · rfl
    · exact congrArg Sum.inl (hcl i)⟩

/-- Coordinates for all `d`, from coordinates for the positions of a template (the coordinate
`z` of a simplex template is set to `0`). -/
def fillZ (kind : TKind) (y : (d : CPos kind k) → Fin (dirSize hm C m d.1)) :
    (d : Dir k) → Fin (dirSize hm C m d)
  | .b a => y ⟨.b a, Or.inr nofun⟩
  | .c => y ⟨.c, Or.inr nofun⟩
  | .z => if h : kind ≠ TKind.simplex then y ⟨.z, Or.inl h⟩
      else ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩

lemma fillZ_apply (kind : TKind) (y : (d : CPos kind k) → Fin (dirSize hm C m d.1))
    (d : CPos kind k) : fillZ kind y d.1 = y d := by
  obtain ⟨d', hd'⟩ := d
  cases d' with
  | b a => rfl
  | c => rfl
  | z =>
    have h : kind ≠ TKind.simplex := hd'.resolve_right (fun h => h rfl)
    show (if h : kind ≠ TKind.simplex then y ⟨.z, Or.inl h⟩
      else ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩) = y ⟨.z, hd'⟩
    split_ifs
    rfl

/-- Every placement of a template is given by a cell and a sequence of distinct vertices. -/
lemma placement_eq_mkPl (α : Fin J × ZMod m ↪ V) (τ : Tmpl5 k J simp)
    (φ : (T5 k J simp).Placement (cl5 α : U5 V k hm C m → Cls5 k J) τ) :
    ∃ (x : CellC k hm C m) (w : Fin (τ.kind.len k J) → V) (hw : Function.Injective w)
      (hcl : ∀ i, physCls α (w i) = (τ.seq i).1), φ = mkPl α τ x w hw hcl := by
  have h1 : ∀ d : CPos τ.kind k, ∃ y : Fin (dirSize hm C m d.1),
      φ.1 (Sum.inl d) = Sum.inr ⟨d.1, y⟩ := by
    intro d
    have h := φ.2.2 (Sum.inl d)
    rcases hφ : φ.1 (Sum.inl d) with v | ⟨d', y⟩
    · rw [hφ] at h
      exact absurd h nofun
    · rw [hφ] at h
      have h2 : d' = d.1 := Sum.inr.inj h
      subst h2
      exact ⟨y, rfl⟩
  have h2 : ∀ i : Fin (τ.kind.len k J), ∃ v : V, φ.1 (Sum.inr i) = Sum.inl v := by
    intro i
    have h := φ.2.2 (Sum.inr i)
    rcases hφ : φ.1 (Sum.inr i) with v | p
    · exact ⟨v, rfl⟩
    · rw [hφ] at h
      exact absurd h nofun
  choose y hy using h1
  choose w hw' using h2
  have hw : Function.Injective w := by
    intro i i' h
    have h3 : φ.1 (Sum.inr i) = φ.1 (Sum.inr i') := by rw [hw', hw', h]
    exact Sum.inr.inj (φ.2.1 h3)
  have hcl : ∀ i, physCls α (w i) = (τ.seq i).1 := by
    intro i
    have h := φ.2.2 (Sum.inr i)
    rw [hw'] at h
    exact Sum.inl.inj h
  refine ⟨cellOf (fillZ τ.kind y), w, hw, hcl, ?_⟩
  apply Subtype.ext
  funext p
  rcases p with d | i
  · show φ.1 (Sum.inl d) = cvert (cellOf (fillZ τ.kind y)) d.1
    unfold cvert
    rw [coord_cellOf, fillZ_apply, hy]
  · exact hw' i

/-! ## The edges of the placements -/

/-- The edge of colour `S_t` on `{z} ∪ r`, where `x` is the cell `(r, z)`. -/
def sE (g : Pool k J) (long : Bool) (x : CellC k hm C m) :
    Finset (U5 V k hm C m) × Col5 k J :=
  (cellSet x, Col5.S g long)

/-- The edge of colour `X` on `{v} ∪ r`, where `r` is the row of the cell `x`. -/
def xE (g : Pool k J) (v : V) (x : CellC k hm C m) : Finset (U5 V k hm C m) × Col5 k J :=
  (insert (Sum.inl v) (rowSet x), Col5.X g)

/-- The edge of colour `P` on the set `e` of vertices of `V`. -/
def pE (e : Finset V) : Finset (U5 V k hm C m) × Col5 k J :=
  (e.map Function.Embedding.inl, Col5.P)

/-- The set of the coordinates `D_{L_j}` or `D_{R_j}` of equation (5.3), for the cell `x`. -/
def slotCoords (τ' : BType k) (x : CellC k hm C m) : Finset (U5 V k hm C m) :=
  (insert Dir.z ((coordPos τ').image Dir.b)).image (cvert x)

/-- The edge of colour `L_j` or `R_j` on the coordinates (5.3) of the cell `x` and the set `e`
of vertices of `V`. -/
def bE (g : Pool k J) (τ' : BType k) (x : CellC k hm C m) (e : Finset V) :
    Finset (U5 V k hm C m) × Col5 k J :=
  (slotCoords τ' x ∪ e.map Function.Embedding.inl, Col5.B g τ')

lemma finL_empty (t : ℕ) : finL t ∅ = ∅ := by
  ext i
  rw [mem_finL]
  exact ⟨fun h => absurd h (notMem_empty _), fun h => absurd h (notMem_empty _)⟩

lemma finL_singleton {t : ℕ} (i : Fin t) : finL t {(i : ℕ)} = {i} := by
  ext i'
  rw [mem_finL, mem_singleton, mem_singleton, Fin.ext_iff]

/-- The image of a set of positions under the map of a placement. -/
lemma image_posSet_plFun (τ : Tmpl5 k J simp) (x : CellC k hm C m)
    (w : Fin (τ.kind.len k J) → V) (D : Finset (Dir k)) (L : Finset ℕ) :
    (posSet τ D L).image (plFun τ x w) =
      (D.filter fun d => τ.kind ≠ TKind.simplex ∨ d ≠ Dir.z).image (cvert x) ∪
        ((finL (τ.kind.len k J) L).image w).map Function.Embedding.inl := by
  ext u
  simp only [mem_image, mem_union, mem_map, mem_filter, Function.Embedding.inl_apply]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases p with d | i
    · exact Or.inl ⟨d.1, ⟨inl_mem_posSet.1 hp, d.2⟩, rfl⟩
    · exact Or.inr ⟨w i, ⟨i, mem_finL.2 (inr_mem_posSet.1 hp), rfl⟩, rfl⟩
  · rintro (⟨d, ⟨hd, hv⟩, rfl⟩ | ⟨v, ⟨i, hi, rfl⟩, rfl⟩)
    · exact ⟨Sum.inl ⟨d, hv⟩, inl_mem_posSet.2 hd, rfl⟩
    · exact ⟨Sum.inr i, inr_mem_posSet.2 (mem_finL.1 hi), rfl⟩

/-- The edges of a placement are the images of the coloured `k`-sets of its template. -/
lemma mem_pEdges_T5 (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J) (cl : U5 V k hm C m → Cls5 k J)
    {τ : Tmpl5 k J simp} (φ : (T5 k J simp).Placement cl τ)
    (f : Finset (U5 V k hm C m) × Col5 k J) :
    f ∈ (T5 k J simp).pEdges cl φ ↔ ∃ s c, HasCol τ s c ∧ f = (s.image φ.1, c) := by
  unfold TemplateSystem.pEdges
  rw [mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_filter] at hp
    exact ⟨p.1, p.2, (col5_eq_some hk hJ).1 hp.2, rfl⟩
  · rintro ⟨s, c, h, rfl⟩
    exact ⟨(s, c), mem_filter.2 ⟨mem_univ _, (col5_eq_some hk hJ).2 h⟩, rfl⟩

/-- **The edges of a placement** (Table 1): for the placement which is given by the cell
`x = (r, z)` and the sequence `w` of vertices,

* the edge of colour `S_t` on `{z} ∪ r` (for a word template with `t` letters);
* the edges of colour `X` on `{w_i} ∪ r`;
* the edges of colour `P` on the windows of `w` (for a simplex template: on all `k`-subsets of
  the `k+1` vertices);
* for a word template, the edges of colours `L_j` and `R_j` on the coordinates (5.3) and the
  first, respectively last, `k-j` letters of the word. -/
theorem mem_pEdges_mkPl (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J) (α : Fin J × ZMod m ↪ V)
    (τ : Tmpl5 k J simp) (x : CellC k hm C m) (w : Fin (τ.kind.len k J) → V)
    (hw : Function.Injective w) (hcl : ∀ i, physCls α (w i) = (τ.seq i).1)
    (f : Finset (U5 V k hm C m) × Col5 k J) :
    f ∈ (T5 k J simp).pEdges (cl5 α) (mkPl α τ x w hw hcl) ↔
      (∃ long, τ.kind = TKind.word long ∧ f = sE τ.g long x) ∨
      (∃ i, f = xE τ.g (w i) x) ∨
      (∃ L, IsPWindow k J τ.kind L ∧ f = pE ((finL (τ.kind.len k J) L).image w)) ∨
      (∃ τ', τ.kind ≠ TKind.simplex ∧
        f = bE τ.g τ' x ((finL (τ.kind.len k J) (letterIdx k (τ.kind.len k J) τ')).image w)) := by
  rw [mem_pEdges_T5 hk hJ]
  have hS : ∀ long, τ.kind = TKind.word long →
      (posSet τ univ ∅).image (plFun τ x w) = cellSet x := by
    intro long hkind
    rw [image_posSet_plFun, finL_empty, image_empty, map_empty, union_empty,
      filter_true_of_mem (fun d _ => Or.inl (by rw [hkind]; exact nofun))]
    rfl
  have hX : ∀ i : Fin (τ.kind.len k J),
      (posSet τ (univ.erase Dir.z) {(i : ℕ)}).image (plFun τ x w) =
        insert (Sum.inl (w i)) (rowSet x) := by
    intro i
    rw [image_posSet_plFun, finL_singleton, image_singleton, map_singleton,
      filter_true_of_mem (fun d hd => Or.inr (ne_of_mem_erase hd)), union_comm]
    rfl
  have hP : ∀ L : Finset ℕ, (posSet τ ∅ L).image (plFun τ x w) =
      ((finL (τ.kind.len k J) L).image w).map Function.Embedding.inl := by
    intro L
    rw [image_posSet_plFun, filter_empty, image_empty, empty_union]
  have hB : ∀ τ' : BType k, τ.kind ≠ TKind.simplex →
      (posSet τ (insert Dir.z ((coordPos τ').image Dir.b))
        (letterIdx k (τ.kind.len k J) τ')).image (plFun τ x w) =
      slotCoords τ' x ∪
        ((finL (τ.kind.len k J) (letterIdx k (τ.kind.len k J) τ')).image w).map
          Function.Embedding.inl := by
    intro τ' hkind
    rw [image_posSet_plFun, filter_true_of_mem (fun d _ => Or.inl hkind)]
    rfl
  constructor
  · rintro ⟨s, c, h, rfl⟩
    cases c with
    | P =>
      obtain ⟨L, hL, rfl⟩ := h
      refine Or.inr (Or.inr (Or.inl ⟨L, hL, ?_⟩))
      show ((posSet τ ∅ L).image (plFun τ x w), Col5.P) = _
      rw [hP]
      rfl
    | S g long =>
      obtain ⟨rfl, hkind, rfl⟩ := h
      refine Or.inl ⟨long, hkind, ?_⟩
      show ((posSet τ univ ∅).image (plFun τ x w), Col5.S τ.g long) = _
      rw [hS long hkind]
      rfl
    | X g =>
      obtain ⟨rfl, i, rfl⟩ := h
      refine Or.inr (Or.inl ⟨i, ?_⟩)
      show ((posSet τ (univ.erase Dir.z) {(i : ℕ)}).image (plFun τ x w), Col5.X τ.g) = _
      rw [hX]
      rfl
    | B g τ' =>
      obtain ⟨rfl, hkind, rfl⟩ := h
      refine Or.inr (Or.inr (Or.inr ⟨τ', hkind, ?_⟩))
      show ((posSet τ (insert Dir.z ((coordPos τ').image Dir.b))
        (letterIdx k (τ.kind.len k J) τ')).image (plFun τ x w), Col5.B τ.g τ') = _
      rw [hB τ' hkind]
      rfl
  · rintro (⟨long, hkind, rfl⟩ | ⟨i, rfl⟩ | ⟨L, hL, rfl⟩ | ⟨τ', hkind, rfl⟩)
    · refine ⟨posSet τ univ ∅, Col5.S τ.g long, ⟨rfl, hkind, rfl⟩, ?_⟩
      show sE τ.g long x = ((posSet τ univ ∅).image (plFun τ x w), Col5.S τ.g long)
      rw [hS long hkind]
      rfl
    · refine ⟨posSet τ (univ.erase Dir.z) {(i : ℕ)}, Col5.X τ.g, ⟨rfl, i, rfl⟩, ?_⟩
      show xE τ.g (w i) x =
        ((posSet τ (univ.erase Dir.z) {(i : ℕ)}).image (plFun τ x w), Col5.X τ.g)
      rw [hX]
      rfl
    · refine ⟨posSet τ ∅ L, Col5.P, ⟨L, hL, rfl⟩, ?_⟩
      show pE ((finL (τ.kind.len k J) L).image w) =
        ((posSet τ ∅ L).image (plFun τ x w), Col5.P)
      rw [hP]
      rfl
    · refine ⟨posSet τ (insert Dir.z ((coordPos τ').image Dir.b))
        (letterIdx k (τ.kind.len k J) τ'), Col5.B τ.g τ', ⟨rfl, hkind, rfl⟩, ?_⟩
      show bE τ.g τ' x ((finL (τ.kind.len k J) (letterIdx k (τ.kind.len k J) τ')).image w) =
        ((posSet τ (insert Dir.z ((coordPos τ').image Dir.b))
          (letterIdx k (τ.kind.len k J) τ')).image (plFun τ x w), Col5.B τ.g τ')
      rw [hB τ' hkind]
      rfl

/-! ## Decoding and encodings

"The edges of colours `P`, `L_j` and `R_j` of the placement describe the `t+k-1` windows which
contain a letter of the word, where a boundary window with `j` anchors is represented by `j`
coordinates and `k-j` letters."

"Every `k`-subset `e` of `V` has an *internal encoding*, namely the edge of colour `P` on `e`,
which does not depend on the pool.  Moreover, `e` has a *boundary encoding* for every slot
whose anchors belong to `e` and whose pool contains the other vertices of `e` in its interior.
It is the edge of colour `L_j` or `R_j` on the coordinates of the slot and the other vertices
of `e`, and we call it an encoding *at* this slot." -/

/-- The vertices of `V` at the anchors of the slot of the pool `g` and the type `τ'` whose
coordinates (5.3) are those of the cell `x`. -/
def anchorVerts (α : Fin J × ZMod m ↪ V) (g : Pool k J) (τ' : BType k) (x : CellC k hm C m) :
    Finset V :=
  (slotAnchors g τ' x.1 x.2.2).map α

lemma card_anchorVerts (α : Fin J × ZMod m ↪ V) (g : Pool k J) (τ' : BType k)
    (x : CellC k hm C m) : (anchorVerts α g τ' x).card = τ'.j := by
  unfold anchorVerts
  rw [card_map, card_slotAnchors]

/-- The anchors of a slot do not lie in the interior of its pool. -/
lemma notMem_interior_of_mem_anchorVerts {α : Fin J × ZMod m ↪ V} {g : Pool k J} {τ' : BType k}
    {x : CellC k hm C m} {v : V} (hv : v ∈ anchorVerts α g τ' x) : v ∉ interior α g := by
  unfold anchorVerts slotAnchors at hv
  obtain ⟨p, hp, rfl⟩ := mem_map.1 hv
  obtain ⟨a, -, rfl⟩ := mem_image.1 hp
  exact notMem_interior.2 ⟨a, _, rfl⟩

/-- Two cells agree in the coordinates (5.3) of the type `τ'`. -/
def SlotAgree (τ' : BType k) (x x' : CellC k hm C m) : Prop :=
  x.2.2 = x'.2.2 ∧ ∀ a ∈ coordPos τ', x.1 a = x'.1 a

lemma coord_z_eq_iff {x x' : CellC k hm C m} :
    coord x Dir.z = coord x' Dir.z ↔ x.2.2 = x'.2.2 := by
  constructor
  · intro h
    exact ZMod.val_injective m (Fin.ext_iff.1 h)
  · intro h
    apply Fin.ext
    show x.2.2.val = x'.2.2.val
    rw [h]

lemma slotAgree_iff {τ' : BType k} {x x' : CellC k hm C m} :
    SlotAgree τ' x x' ↔
      ∀ d ∈ insert Dir.z ((coordPos τ').image Dir.b), coord x d = coord x' d := by
  constructor
  · rintro ⟨hz, hb⟩ d hd
    rcases mem_insert.1 hd with rfl | hd
    · exact coord_z_eq_iff.2 hz
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hd
      exact hb a ha
  · intro h
    exact ⟨coord_z_eq_iff.1 (h _ (mem_insert_self _ _)),
      fun a ha => h _ (mem_insert_of_mem (mem_image_of_mem _ ha))⟩

lemma slotCoords_eq_of_agree {τ' : BType k} {x x' : CellC k hm C m} (h : SlotAgree τ' x x') :
    (slotCoords τ' x : Finset (U5 V k hm C m)) = slotCoords τ' x' := by
  unfold slotCoords
  apply image_congr
  intro d hd
  exact cvert_eq_iff.2 (slotAgree_iff.1 h d hd)

lemma slotCoords_subset_iff {τ' : BType k} {x x' : CellC k hm C m} {e : Finset V} :
    (slotCoords τ' x' : Finset (U5 V k hm C m)) ⊆
      slotCoords τ' x ∪ e.map Function.Embedding.inl ↔ SlotAgree τ' x' x := by
  constructor
  · intro h
    rw [slotAgree_iff]
    intro d hd
    have h1 : (cvert x' d : U5 V k hm C m) ∈ slotCoords τ' x ∪ e.map Function.Embedding.inl :=
      h (mem_image_of_mem _ hd)
    rcases mem_union.1 h1 with h2 | h2
    · obtain ⟨d', -, hd'⟩ := mem_image.1 h2
      have h3 := cvert_dir hd'
      subst h3
      exact (cvert_eq_iff.1 hd').symm
    · obtain ⟨v, -, hv⟩ := mem_map.1 h2
      exact absurd hv.symm (cvert_ne_inl x' d v)
  · intro h
    rw [slotCoords_eq_of_agree h]
    exact subset_union_left

lemma anchorVerts_eq_of_agree (α : Fin J × ZMod m ↪ V) (g : Pool k J) {τ' : BType k}
    {x x' : CellC k hm C m} (h : SlotAgree τ' x x') :
    anchorVerts α g τ' x = anchorVerts α g τ' x' := by
  unfold anchorVerts
  rw [h.1, slotAnchors_congr g τ' x'.2.2 h.2]

open Classical in
/-- "every possible edge of a main colour comes with a `k`-subset of `V`, to which it
*decodes*": an edge of colour `P` decodes to its set of vertices, and an edge of colour `L_j`
or `R_j` decodes to the set which consists of its vertices in `V` and of the anchors of its
slot.  (The value on the other coloured edges is irrelevant.) -/
def dec5 (α : Fin J × ZMod m ↪ V) (f : Finset (U5 V k hm C m) × Col5 k J) :
    Finset (U5 V k hm C m) :=
  match f.2 with
  | .B g τ' =>
      if h : ∃ x : CellC k hm C m, slotCoords τ' x ⊆ f.1 then
        f.1.filter (fun u => u.isLeft = true) ∪
          (anchorVerts α g τ' (Classical.choose h)).map Function.Embedding.inl
      else ∅
  | _ => f.1

/-- The internal encoding of `e` decodes to `e`. -/
lemma dec5_pE (α : Fin J × ZMod m ↪ V) (e : Finset V) :
    dec5 α (pE e : Finset (U5 V k hm C m) × Col5 k J) = e.map Function.Embedding.inl := rfl

/-- The edge of colour `L_j` or `R_j` on the coordinates of a slot and a set `e` of vertices
decodes to the union of `e` and the set of the anchors of the slot. -/
lemma dec5_bE (α : Fin J × ZMod m ↪ V) (g : Pool k J) (τ' : BType k) (x : CellC k hm C m)
    (e : Finset V) :
    dec5 α (bE g τ' x e) = (e ∪ anchorVerts α g τ' x).map Function.Embedding.inl := by
  have h : ∃ x₀ : CellC k hm C m, (slotCoords τ' x₀ : Finset (U5 V k hm C m)) ⊆
      slotCoords τ' x ∪ e.map Function.Embedding.inl := ⟨x, subset_union_left⟩
  show (if h : ∃ x₀ : CellC k hm C m, (slotCoords τ' x₀ : Finset (U5 V k hm C m)) ⊆
      slotCoords τ' x ∪ e.map Function.Embedding.inl then
      (slotCoords τ' x ∪ e.map Function.Embedding.inl).filter (fun u => u.isLeft = true) ∪
        (anchorVerts α g τ' (Classical.choose h)).map Function.Embedding.inl
    else ∅) = _
  split_ifs
  rw [anchorVerts_eq_of_agree α g (slotCoords_subset_iff.1 (Classical.choose_spec h)),
    map_union]
  congr 1
  ext u
  simp only [mem_filter, mem_union, mem_map, Function.Embedding.inl_apply]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · obtain ⟨d, -, rfl⟩ := mem_image.1 h1
      exact absurd h2 (by simp [cvert])
    · exact h1
  · rintro ⟨v, hv, rfl⟩
    exact ⟨Or.inr ⟨v, hv, rfl⟩, rfl⟩

lemma IsPWindow.lt {kind : TKind} {L : Finset ℕ} (h : IsPWindow k J kind L) :
    ∀ x ∈ L, x < kind.len k J := by
  intro x hx
  cases kind with
  | word long =>
    obtain ⟨i, hi, rfl⟩ := h
    have := (mem_Ico.1 hx).2
    show x < wlen k J long
    omega
  | simplex => exact mem_range.1 (h.1 hx)

lemma IsPWindow.card {kind : TKind} {L : Finset ℕ} (h : IsPWindow k J kind L) : L.card = k := by
  cases kind with
  | word long =>
    obtain ⟨i, hi, rfl⟩ := h
    rw [Nat.card_Ico]
    omega
  | simplex => exact h.2

/-- The possible edges of main colours: the edges of colour `P` on the `k`-subsets of `V`, and
the edges of colour `L_j` or `R_j` on the coordinates of a slot and `k-j` vertices of the
interior of its pool.  (Only this direction is needed below.) -/
lemma possible_main (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J) (α : Fin J × ZMod m ↪ V)
    {f : Finset (U5 V k hm C m) × Col5 k J}
    (hf : (T5 k J simp).Possible (cl5 α) f) (hmain : Col5.aux f.2 = false) :
    (∃ e : Finset V, e.card = k ∧ f = pE e) ∨
    (∃ (g : Pool k J) (τ' : BType k) (x : CellC k hm C m) (e : Finset V),
      e.card = k - τ'.j ∧ (∀ v ∈ e, v ∈ interior α g) ∧ f = bE g τ' x e) := by
  obtain ⟨τ, φ, hφ⟩ := hf
  obtain ⟨x, w, hw, hcl, rfl⟩ := placement_eq_mkPl α τ φ
  rw [mem_pEdges_mkPl hk hJ] at hφ
  rcases hφ with ⟨long, -, rfl⟩ | ⟨i, rfl⟩ | ⟨L, hL, rfl⟩ | ⟨τ', hkind, rfl⟩
  · exact absurd hmain (by simp [sE, Col5.aux])
  · exact absurd hmain (by simp [xE, Col5.aux])
  · refine Or.inl ⟨_, ?_, rfl⟩
    rw [card_image_of_injective _ hw, card_finL hL.lt, hL.card]
  · refine Or.inr ⟨τ.g, τ', x, _, ?_, ?_, rfl⟩
    · have ht := len_ge_of_ne_simplex hJ hkind
      rw [card_image_of_injective _ hw, card_finL (letterIdx_lt τ' (by omega)),
        card_letterIdx τ' (by omega)]
    · intro v hv
      obtain ⟨i, -, rfl⟩ := mem_image.1 hv
      rw [mem_interior_iff]
      intro a ha
      rw [hcl i] at ha
      exact (τ.seq i).2 a ha

/-- "every possible edge of a main colour comes with a `k`-subset of `V`, to which it
decodes". -/
theorem dec5_spec (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J) (α : Fin J × ZMod m ↪ V)
    {f : Finset (U5 V k hm C m) × Col5 k J}
    (hf : (T5 k J simp).Possible (cl5 α) f) (hmain : Col5.aux f.2 = false) :
    dec5 α f ⊆ (univ : Finset V).map Function.Embedding.inl ∧ (dec5 α f).card = k := by
  rcases possible_main hk hJ α hf hmain with ⟨e, he, rfl⟩ | ⟨g, τ', x, e, he, hint, rfl⟩
  · rw [dec5_pE]
    exact ⟨map_subset_map.2 (subset_univ _), by rw [card_map, he]⟩
  · rw [dec5_bE]
    refine ⟨map_subset_map.2 (subset_univ _), ?_⟩
    have h1 := τ'.j_le
    rw [card_map, card_union_of_disjoint, he, card_anchorVerts]
    · omega
    · rw [disjoint_left]
      intro v hv hv'
      exact notMem_interior_of_mem_anchorVerts hv' (hint v hv)

/-- "By the bijection (5.3), every `k`-subset of `V` has at most one boundary encoding for each
pool and each type, and so it has a bounded number of encodings." -/
theorem card_encodings_le (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J) (hm2 : m = 2 * hm)
    (α : Fin J × ZMod m ↪ V) (e₀ : Finset (U5 V k hm C m)) :
    ((T5 k J simp).encodings (cl5 α) (dec5 α) e₀).card ≤
      Fintype.card (Option (Pool k J × BType k)) := by
  classical
  rw [← card_univ]
  apply card_le_card_of_injOn
    (fun f : Finset (U5 V k hm C m) × Col5 k J =>
      match f.2 with
      | .B g τ' => (some (g, τ') : Option (Pool k J × BType k))
      | _ => none)
  · intro f _
    exact mem_coe.2 (mem_univ _)
  · intro f hf f' hf' hkey
    unfold TemplateSystem.encodings at hf hf'
    rw [mem_coe, mem_filter] at hf hf'
    obtain ⟨-, hpos, hmain, hdec⟩ := hf
    obtain ⟨-, hpos', hmain', hdec'⟩ := hf'
    rcases possible_main hk hJ α hpos hmain with ⟨e, he, rfl⟩ | ⟨g, τ', x, e, he, hint, rfl⟩
    · rcases possible_main hk hJ α hpos' hmain' with ⟨e', he', rfl⟩ |
        ⟨g', τ'', x', e', he', hint', rfl⟩
      · rw [dec5_pE] at hdec hdec'
        have h1 : e = e' := map_injective _ (hdec.trans hdec'.symm)
        rw [h1]
      · exact absurd hkey (by simp [pE, bE])
    · rcases possible_main hk hJ α hpos' hmain' with ⟨e', he', rfl⟩ |
        ⟨g', τ'', x', e', he', hint', rfl⟩
      · exact absurd hkey (by simp [pE, bE])
      · have hkey' : (some (g, τ') : Option (Pool k J × BType k)) = some (g', τ'') := hkey
        rw [Option.some.injEq, Prod.mk.injEq] at hkey'
        obtain ⟨rfl, rfl⟩ := hkey'
        rw [dec5_bE] at hdec hdec'
        have h1 : e ∪ anchorVerts α g τ' x = e' ∪ anchorVerts α g τ' x' :=
          map_injective _ (hdec.trans hdec'.symm)
        -- the letters are the vertices in the interior, and the anchors are the others
        have h2 : ∀ (e₁ : Finset V) (x₁ : CellC k hm C m), (∀ v ∈ e₁, v ∈ interior α g) →
            (e₁ ∪ anchorVerts α g τ' x₁).filter (fun v => v ∈ interior α g) = e₁ ∧
            (e₁ ∪ anchorVerts α g τ' x₁).filter (fun v => v ∉ interior α g) =
              anchorVerts α g τ' x₁ := by
          intro e₁ x₁ h₁
          constructor
          · ext v
            rw [mem_filter, mem_union]
            constructor
            · rintro ⟨h3 | h3, h4⟩
              · exact h3
              · exact absurd h4 (notMem_interior_of_mem_anchorVerts h3)
            · intro h3
              exact ⟨Or.inl h3, h₁ v h3⟩
          · ext v
            rw [mem_filter, mem_union]
            constructor
            · rintro ⟨h3 | h3, h4⟩
              · exact absurd (h₁ v h3) h4
              · exact h3
            · intro h3
              exact ⟨Or.inr h3, notMem_interior_of_mem_anchorVerts h3⟩
        have h3 : e = e' := by
          rw [← (h2 e x hint).1, ← (h2 e' x' hint').1, h1]
        have h4 : anchorVerts α g τ' x = anchorVerts α g τ' x' := by
          rw [← (h2 e x hint).2, ← (h2 e' x' hint').2, h1]
        have h5 : slotAnchors g τ' x.1 x.2.2 = slotAnchors g τ' x'.1 x'.2.2 :=
          map_injective α h4
        obtain ⟨hz, hb⟩ := slotAnchors_injective (by omega) hm2 g τ' h5
        have h6 : SlotAgree τ' x x' := ⟨hz, hb⟩
        unfold bE
        rw [slotCoords_eq_of_agree h6, h3]

/-! ## Words and their templates

"A placement of a word template thus describes a word `v_1 ⋯ v_t` in the gap `z` of the row
`(g, r)`, and every such word is described by a placement of exactly one word template, since
its letters determine the sequence of classes." -/

/-- The template of the pool `g` and the given kind whose sequence of classes is the sequence
of the classes of the vertices `w_1, …, w_t` of the interior of `g`. -/
def tmplOf (α : Fin J × ZMod m ↪ V) (g : Pool k J) (kind : TKind)
    (hok : kind = TKind.simplex → simp = true) (w : Fin (kind.len k J) → V)
    (hint : ∀ i, w i ∈ interior α g) : Tmpl5 k J simp :=
  ⟨g, kind, hok, fun i => ⟨physCls α (w i), mem_interior_iff.1 (hint i)⟩⟩

/-- The placement which describes the word `w` in the gap `z` of the row `(g, r)`, where
`x = (r, z)` (for `kind = TKind.word long`), or the cycle of length `k+1` with the vertices `w`
in the row `(g, r)` (for `kind = TKind.simplex`). -/
def plOf (α : Fin J × ZMod m ↪ V) (g : Pool k J) (kind : TKind)
    (hok : kind = TKind.simplex → simp = true) (x : CellC k hm C m)
    (w : Fin (kind.len k J) → V) (hw : Function.Injective w)
    (hint : ∀ i, w i ∈ interior α g) :
    (T5 k J simp).Placement (cl5 α : U5 V k hm C m → Cls5 k J) (tmplOf α g kind hok w hint) :=
  mkPl α (tmplOf α g kind hok w hint) x w hw (fun _ => rfl)

/-- "its letters determine the sequence of classes": the sequence of classes of a template
which has a placement with the vertices `w`. -/
lemma seq_eq_of_cls (α : Fin J × ZMod m ↪ V) (τ : Tmpl5 k J simp)
    (w : Fin (τ.kind.len k J) → V) (hcl : ∀ i, physCls α (w i) = (τ.seq i).1) (i) :
    (τ.seq i).1 = physCls α (w i) := (hcl i).symm

/-- The vertices of a placement lie in the interior of the pool of its template. -/
lemma mem_interior_of_cls (α : Fin J × ZMod m ↪ V) (τ : Tmpl5 k J simp)
    (w : Fin (τ.kind.len k J) → V) (hcl : ∀ i, physCls α (w i) = (τ.seq i).1) (i) :
    w i ∈ interior α τ.g := by
  rw [mem_interior_iff]
  intro a ha
  rw [hcl i] at ha
  exact (τ.seq i).2 a ha

/-- There is a sequence of `t` distinct vertices of the interior of a pool which begins with a
given vertex, if the interior has at least `t` vertices. -/
lemma exists_word (α : Fin J × ZMod m ↪ V) (g : Pool k J) {t : ℕ} (ht : 0 < t)
    (hcard : t ≤ (interior α g).card) {v : V} (hv : v ∈ interior α g) :
    ∃ w : Fin t → V, Function.Injective w ∧ (∀ i, w i ∈ interior α g) ∧ w ⟨0, ht⟩ = v := by
  classical
  have h1 : Fintype.card (Fin t) ≤ Fintype.card ↥(interior α g) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h1
  refine ⟨fun i => ((Equiv.swap (e ⟨0, ht⟩) ⟨v, hv⟩ (e i) : ↥(interior α g)) : V), ?_, ?_, ?_⟩
  · intro i i' h
    exact e.injective ((Equiv.swap (e ⟨0, ht⟩) ⟨v, hv⟩).injective (Subtype.ext h))
  · intro i
    exact (Equiv.swap (e ⟨0, ht⟩) ⟨v, hv⟩ (e i)).2
  · show ((Equiv.swap (e ⟨0, ht⟩) ⟨v, hv⟩ (e ⟨0, ht⟩) : ↥(interior α g)) : V) = v
    rw [Equiv.swap_apply_left]

/-- The edges of colours `S_t` and `X` of a placement of a word template are possible. -/
lemma possible_of_word (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J) (α : Fin J × ZMod m ↪ V)
    (τ : Tmpl5 k J simp) (long : Bool) (hkind : τ.kind = TKind.word long) (x : CellC k hm C m)
    (w : Fin (τ.kind.len k J) → V) (hw : Function.Injective w)
    (hcl : ∀ i, physCls α (w i) = (τ.seq i).1) :
    (T5 k J simp).Possible (cl5 α) (sE τ.g long x : Finset (U5 V k hm C m) × Col5 k J) ∧
    ∀ i, (T5 k J simp).Possible (cl5 α)
      (xE τ.g (w i) x : Finset (U5 V k hm C m) × Col5 k J) :=
  ⟨⟨τ, mkPl α τ x w hw hcl, (mem_pEdges_mkPl hk hJ α τ x w hw hcl _).2
      (Or.inl ⟨long, hkind, rfl⟩)⟩,
    fun i => ⟨τ, mkPl α τ x w hw hcl, (mem_pEdges_mkPl hk hJ α τ x w hw hcl _).2
      (Or.inr (Or.inl ⟨i, rfl⟩))⟩⟩

/-- A word template of the pool `g` with `t` letters and a placement of it, for a sequence of
`t` distinct vertices of the interior of `g`. -/
lemma exists_word_tmpl (α : Fin J × ZMod m ↪ V) (g : Pool k J) (long : Bool)
    (w : Fin (wlen k J long) → V) (hint : ∀ i, w i ∈ interior α g) :
    ∃ τ : Tmpl5 k J simp, τ.g = g ∧ τ.kind = TKind.word long ∧
      ∃ w' : Fin (τ.kind.len k J) → V, (∀ i, physCls α (w' i) = (τ.seq i).1) ∧
        (∀ (i : ℕ) (h1 : i < wlen k J long) (h2 : i < τ.kind.len k J),
          w' ⟨i, h2⟩ = w ⟨i, h1⟩) :=
  ⟨⟨g, TKind.word long, nofun, fun i => ⟨physCls α (w i), mem_interior_iff.1 (hint i)⟩⟩,
    rfl, rfl, w, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The edge of colour `S_t` on `{z} ∪ r` is possible. -/
lemma possible_sE (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J) (α : Fin J × ZMod m ↪ V) (g : Pool k J)
    (long : Bool) (x : CellC k hm C m) (hcard : wlen k J long ≤ (interior α g).card) :
    (T5 k J simp).Possible (cl5 α) (sE g long x : Finset (U5 V k hm C m) × Col5 k J) := by
  have ht : 0 < wlen k J long := by
    have := wlen_ge hJ long
    omega
  have hne : (interior α g).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨v, hv⟩ := hne
  obtain ⟨w, hw, hint, -⟩ := exists_word α g ht hcard hv
  obtain ⟨τ, hg, hkind, w', hcl, hw'⟩ := exists_word_tmpl (simp := simp) α g long w hint
  have hlen : τ.kind.len k J = wlen k J long := by
    rw [hkind]
    rfl
  have hw'inj : Function.Injective w' := by
    intro i i' h
    have h1 : (i : ℕ) < wlen k J long := by
      have := i.2
      omega
    have h2 : (i' : ℕ) < wlen k J long := by
      have := i'.2
      omega
    have h3 := hw' i h1 i.2
    have h4 := hw' i' h2 i'.2
    have h5 : w ⟨i, h1⟩ = w ⟨i', h2⟩ := by rw [← h3, ← h4, h]
    have h6 := Fin.val_eq_of_eq (hw h5)
    exact Fin.ext h6
  have h6 := (possible_of_word hk hJ α τ long hkind x w' hw'inj hcl).1
  rw [hg] at h6
  exact h6

/-- The edge of colour `X` on `{v} ∪ r` is possible if `v ∈ I_g`. -/
lemma possible_xE (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J) (α : Fin J × ZMod m ↪ V) (g : Pool k J)
    (x : CellC k hm C m) (hcard : 2 * k ≤ (interior α g).card) {v : V}
    (hv : v ∈ interior α g) :
    (T5 k J simp).Possible (cl5 α) (xE g v x : Finset (U5 V k hm C m) × Col5 k J) := by
  have ht : 0 < wlen k J false := by
    show 0 < 2 * k
    omega
  obtain ⟨w, hw, hint, hw0⟩ := exists_word α g ht (t := wlen k J false) hcard hv
  obtain ⟨τ, hg, hkind, w', hcl, hw'⟩ := exists_word_tmpl (simp := simp) α g false w hint
  have hlen : τ.kind.len k J = wlen k J false := by
    rw [hkind]
    rfl
  have hw'inj : Function.Injective w' := by
    intro i i' h
    have h1 : (i : ℕ) < wlen k J false := by
      have := i.2
      omega
    have h2 : (i' : ℕ) < wlen k J false := by
      have := i'.2
      omega
    have h3 := hw' i h1 i.2
    have h4 := hw' i' h2 i'.2
    have h5 : w ⟨i, h1⟩ = w ⟨i', h2⟩ := by rw [← h3, ← h4, h]
    have h6 := Fin.val_eq_of_eq (hw h5)
    exact Fin.ext h6
  have ht' : 0 < τ.kind.len k J := by
    rw [hlen]
    exact ht
  have h6 := (possible_of_word hk hJ α τ false hkind x w' hw'inj hcl).2 ⟨0, ht'⟩
  rw [hg, hw' 0 ht ht', hw0] at h6
  exact h6

/-! ## The sizes of the classes

"All classes have size `Θ(n)`, and the `k` further classes are the same for all pools." -/

/-- An anchor class has `m` vertices. -/
lemma card_physCls_some (α : Fin J × ZMod m ↪ V) (A : Fin J) :
    (univ.filter fun v : V => physCls α v = some A).card = m := by
  have h1 : (univ.filter fun v : V => physCls α v = some A) =
      (univ : Finset (ZMod m)).image fun x => α (A, x) := by
    ext v
    rw [mem_filter, mem_image, physCls_eq_some]
    exact ⟨fun h => ⟨h.2.choose, mem_univ _, h.2.choose_spec⟩,
      fun ⟨x, _, hx⟩ => ⟨mem_univ _, x, hx⟩⟩
  rw [h1, card_image_of_injective, card_univ, ZMod.card]
  intro x x' hxx
  have h2 := α.injective hxx
  exact (Prod.mk.inj h2).2

/-- The class `U` has `n - Jm` vertices. -/
lemma card_physCls_none (α : Fin J × ZMod m ↪ V) :
    (univ.filter fun v : V => physCls α v = none).card = Fintype.card V - J * m := by
  have h1 : (univ.filter fun v : V => physCls α v = none) = (univ.map α)ᶜ := by
    ext v
    rw [mem_filter, mem_compl, mem_map, physCls_eq_none]
    constructor
    · rintro ⟨-, h⟩ ⟨p, -, hp⟩
      exact h p hp
    · intro h
      exact ⟨mem_univ _, fun p hp => h ⟨p, mem_univ _, hp⟩⟩
  rw [h1, card_compl, card_map, card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]

/-- The physical classes of the design. -/
lemma card_cl5_phys (α : Fin J × ZMod m ↪ V) (κ : Option (Fin J)) :
    (univ.filter fun u : U5 V k hm C m => cl5 α u = Sum.inl κ).card =
      (univ.filter fun v : V => physCls α v = κ).card := by
  have h1 : (univ.filter fun u : U5 V k hm C m => cl5 α u = Sum.inl κ) =
      (univ.filter fun v : V => physCls α v = κ).map Function.Embedding.inl := by
    ext u
    rw [mem_filter, mem_map]
    constructor
    · rintro ⟨-, h⟩
      rcases u with v | p
      · exact ⟨v, mem_filter.2 ⟨mem_univ _, Sum.inl.inj h⟩, rfl⟩
      · exact absurd h nofun
    · rintro ⟨v, hv, rfl⟩
      exact ⟨mem_univ _, congrArg Sum.inl (mem_filter.1 hv).2⟩
  rw [h1, card_map]

/-- The class of the coordinate `d` has `dirSize hm C m d` elements. -/
lemma card_cl5_dir (α : Fin J × ZMod m ↪ V) (d : Dir k) :
    (univ.filter fun u : U5 V k hm C m => cl5 α u = Sum.inr d).card = dirSize hm C m d := by
  have h1 : (univ.filter fun u : U5 V k hm C m => cl5 α u = Sum.inr d) =
      (univ : Finset (Fin (dirSize hm C m d))).image fun y => Sum.inr ⟨d, y⟩ := by
    ext u
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨-, h⟩
      rcases u with v | ⟨d', y⟩
      · exact absurd h nofun
      · have h2 : d' = d := Sum.inr.inj h
        subst h2
        exact ⟨y, mem_univ _, rfl⟩
    · rintro ⟨y, -, rfl⟩
      exact ⟨mem_univ _, rfl⟩
  rw [h1, card_image_of_injective, card_univ, Fintype.card_fin]
  intro y y' hyy
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj hyy)).2

end Coord

end

end TCF.Section5
