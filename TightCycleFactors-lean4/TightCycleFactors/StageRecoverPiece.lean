/- Reading the words, simplices and auxiliary edges of the design. -/
module

public import TightCycleFactors.StageRecoverMatch
public import TightCycleFactors.StageCompareAux

@[expose] public section
noncomputable section

open Finset Classical

namespace TCF.Section5.Recover

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ}
  [NeZero m] {simp : Bool}

/-- A word is specified by its length flag and gap coordinate.
A simplex does not use the gap coordinate. -/
abbrev Tag (m : ℕ) := Option (Bool × ZMod m)

def kind : Tag m → TKind
  | some z => .word z.1
  | none => .simplex

def length (k J : ℕ) (z : Tag m) : ℕ := (kind z).len k J

abbrev Block (V : Type*) (k J hm C m : ℕ) :=
  Piece (RRow k J hm C) (Bool × ZMod m) V (length k J)

def gap : Tag m → ZMod m
  | some z => z.2
  | none => 0

def cell (p : Block V k J hm C m) : CellC k hm C m :=
  (p.key.1.2.1, p.key.1.2.2, gap p.key.2)

/-- The four kinds of edges, described independently of the particular
sequence of classes used by a template. -/
def Describes (p : Block V k J hm C m) (A : Finset (Edge5 V k J hm C m)) : Prop :=
  ∀ f, f ∈ A ↔
    (∃ long, kind p.key.2 = TKind.word long ∧ f = sE p.key.1.1 long (cell p)) ∨
    (∃ i, f = rowX m p.key.1 (p.word i)) ∨
    (∃ L, IsPWindow k J (kind p.key.2) L ∧ f = pE ((finL _ L).image p.word)) ∨
    (∃ τ, kind p.key.2 ≠ TKind.simplex ∧
      f = bE p.key.1.1 τ (cell p) ((finL _ (letterIdx k (length k J p.key.2) τ)).image p.word))

lemma Describes.unique {p : Block V k J hm C m} {A B}
    (ha : Describes p A) (hb : Describes p B) : A = B :=
  Finset.ext fun f => (ha f).trans (hb f).symm

/-- A word or simplex as a record whose letters can be permuted. -/
def block (g : Pool k J) (x : CellC k hm C m) (t : TKind)
    (w : Fin (t.len k J) → V) (hw : Function.Injective w) : Block V k J hm C m :=
  match t with
  | .word long => ⟨(cellRow g x, some (long, x.2.2)), w, hw⟩
  | .simplex => ⟨(cellRow g x, none), w, hw⟩

lemma describes_placement (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J) (α : Fin J × ZMod m ↪ V)
    (τ : Tmpl5 k J simp) (x : CellC k hm C m) (w : Fin (τ.kind.len k J) → V)
    (hw : Function.Injective w) (hc : ∀ i, physCls α (w i) = (τ.seq i).1) :
    Describes (block τ.g x τ.kind w hw)
      ((T5 k J simp).pEdges (cl5 α) (mkPl α τ x w hw hc)) := by
  intro f
  rw [mem_pEdges_mkPl hk hJ]
  simp only [xE_row]
  obtain ⟨g, t, hok, seq⟩ := τ
  cases t with
  | word b => rfl
  | simplex => simp [block, kind, length]

lemma exists_describes (hk : 3 ≤ k) (hJ : 2 * k ≤ 5 * J) (α : Fin J × ZMod m ↪ V)
    {τ : Tmpl5 k J simp} (φ : (T5 k J simp).Placement (cl5 α : U5 V k hm C m → _) τ) :
    ∃ p, Describes p ((T5 k J simp).pEdges (cl5 α) φ) := by
  obtain ⟨x, w, hw, hc, rfl⟩ := placement_eq_mkPl α τ φ
  exact ⟨_, describes_placement hk hJ α τ x w hw hc⟩

def rowS (i : RRow k J hm C) (z : Bool × ZMod m) : Edge5 V k J hm C m :=
  sE i.1 z.1 (i.2.1, i.2.2, z.2)

lemma rowS_eq_iff {i j : RRow k J hm C} {z z' : Bool × ZMod m} :
    (rowS i z : Edge5 V k J hm C m) = rowS j z' ↔ i = j ∧ z = z' := by
  constructor
  · intro he
    have h₁ := cellSet_injective (V := V) (k := k) (hm := hm) (C := C) (m := m)
      (a₁ := (i.2.1, i.2.2, z.2)) (a₂ := (j.2.1, j.2.2, z'.2)) (congrArg Prod.fst he)
    have h₂ := Col5.S.inj (congrArg Prod.snd he)
    obtain ⟨hb, hc, hz⟩ := (show i.2.1 = j.2.1 ∧ i.2.2 = j.2.2 ∧ z.2 = z'.2 from by
      simpa only [Prod.mk.injEq] using h₁)
    exact ⟨Prod.ext h₂.1 (Prod.ext hb hc), Prod.ext h₂.2 hz⟩
  · rintro ⟨rfl,rfl⟩
    rfl

lemma Describes.rowS_iff {p : Block V k J hm C m} {A} (ha : Describes p A)
    (r : RRow k J hm C) (z : Bool × ZMod m) :
    rowS r z ∈ A ↔ p.key = (r, some z) := by
  rw [ha]
  constructor
  · rintro (⟨long, h, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩)
    · have he' : (rowS r z : Edge5 V k J hm C m) = rowS p.key.1 (long, gap p.key.2) := he
      obtain ⟨rfl, rfl⟩ := rowS_eq_iff.mp he'
      refine Prod.ext ?_ ?_
      · rfl
      change p.key.2 = some (long, gap p.key.2)
      cases htag : p.key.2 with
      | none => rw [htag] at h; exact absurd h nofun
      | some z =>
        rw [htag] at h
        exact congrArg (fun b => some (b,z.2)) (TKind.word.inj h)
    · exact absurd (congrArg Prod.snd he) nofun
    · exact absurd (congrArg Prod.snd he) nofun
    · exact absurd (congrArg Prod.snd he) nofun
  · intro he
    left
    refine ⟨z.1, ?_, ?_⟩
    · rw [he]; rfl
    · unfold cell
      rw [he]
      rfl

lemma Describes.rowX_iff {p : Block V k J hm C m} {A} (ha : Describes p A)
    (r : RRow k J hm C) (v : V) :
    rowX m r v ∈ A ↔ p.uses r v := by
  rw [ha]
  constructor
  · rintro (⟨_, _, he⟩ | ⟨i, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩)
    · exact absurd (congrArg Prod.snd he) nofun
    · obtain ⟨hr, hv⟩ := rowX_eq_iff.mp he
      exact ⟨hr.symm, mem_image.mpr ⟨i, mem_univ _, hv.symm⟩⟩
    · exact absurd (congrArg Prod.snd he) nofun
    · exact absurd (congrArg Prod.snd he) nofun
  · rintro ⟨hr, hv⟩
    obtain ⟨i, _, hi⟩ := mem_image.mp hv
    exact Or.inr (Or.inl ⟨i, rowX_eq_iff.mpr ⟨hr.symm, hi.symm⟩⟩)

end TCF.Section5.Recover
