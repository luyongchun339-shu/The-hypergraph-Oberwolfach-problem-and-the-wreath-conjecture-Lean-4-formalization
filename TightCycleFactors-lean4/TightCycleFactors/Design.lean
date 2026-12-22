/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Design.lean`: the setting of the completion lemma (Section 2, the two paragraphs before
Lemma 2.2), and the **statements** of

* Lemma 2.2 (Completion), `Lemma_2_2`, and
* Lemma 9.3 (Design criterion), `Lemma_9_3`.

CompletionProof.lean derives Lemma 2.2 from Lemma 9.3. KProof.lean derives
Lemma 9.3 from the stated version of Keevash's theorem.

## The setting ("templates", "placements", "hosts")

The definitions follow the text of the paper sentence by sentence; each definition quotes the
sentence which it formalizes.

## Asymptotic notation

Both lemmas are asymptotic statements ("classes of size `Θ(n)`", "`Ω(n)` vertices", "weight
`Θ(n^{k-q})`", "sum to `1 + o(1)`", "changing `o(n)` edges on every line", "with high
probability").  As in the rest of the project (see the README), they are unwound into the
equivalent uniform form: the constants implicit in `Θ` and `Ω` are universally quantified
*before* the existential quantifiers over `ε` and `n₀`, every `o(1)` in a hypothesis becomes
"at most `ε`", and "with high probability" becomes "with probability at least `1 - δ`" for an
arbitrary `δ > 0` which is fixed before `ε` and `n₀`.  The constant `h` "depends only on the
templates", so it is chosen before all these constants.
-/
module

public import TightCycleFactors.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.Order.Group.Abs

@[expose] public section

open Finset MeasureTheory

namespace TCF.Design

/-! ## Templates -/

/-- "Consider … a fixed number of *classes* … and a fixed finite set of *colours*.  … A
*template* consists of a fixed finite set of *positions*, each of which is assigned to one of
the classes, and of a set of coloured `k`-sets of positions, in which every `k`-set of
positions has at most one colour.  We consider finitely many fixed templates, which may have
different numbers of positions."

"Some of the colours are called *auxiliary*, and the others are called *main*."

The classes, the colours, the templates and the positions of each template form finite types
`Cls`, `Col`, `Tmpl` and `Pos τ`. -/
structure TemplateSystem (k : ℕ) where
  /-- the classes -/
  Cls : Type
  /-- the colours -/
  Col : Type
  /-- the templates -/
  Tmpl : Type
  /-- the positions of each template -/
  Pos : Tmpl → Type
  [instFintypeCls : Fintype Cls]
  [instDecEqCls : DecidableEq Cls]
  [instFintypeCol : Fintype Col]
  [instDecEqCol : DecidableEq Col]
  [instFintypeTmpl : Fintype Tmpl]
  [instDecEqTmpl : DecidableEq Tmpl]
  [instFintypePos : ∀ τ, Fintype (Pos τ)]
  [instDecEqPos : ∀ τ, DecidableEq (Pos τ)]
  /-- `aux c = true` if the colour `c` is auxiliary, and `aux c = false` if it is main -/
  aux : Col → Bool
  /-- the class to which each position is assigned -/
  cls : (τ : Tmpl) → Pos τ → Cls
  /-- the colour of a coloured `k`-set of positions (`none` if the set has no colour) -/
  col : (τ : Tmpl) → Finset (Pos τ) → Option Col
  /-- only `k`-sets of positions are coloured -/
  col_card : ∀ τ s c, col τ s = some c → s.card = k

attribute [instance] TemplateSystem.instFintypeCls TemplateSystem.instDecEqCls
  TemplateSystem.instFintypeCol TemplateSystem.instDecEqCol TemplateSystem.instFintypeTmpl
  TemplateSystem.instDecEqTmpl TemplateSystem.instFintypePos TemplateSystem.instDecEqPos

namespace TemplateSystem

variable {k : ℕ} (T : TemplateSystem k) {U : Type*} [Fintype U] [DecidableEq U]
  (cl : U → T.Cls)

/-- "A *coloured edge* is a pair which consists of a `k`-set of vertices and a colour." -/
abbrev CEdge (U : Type*) : Type _ := Finset U × T.Col

/-- "A *placement* of a template is an injective map from its positions to the vertices which
maps every position into its class".  Here `cl u` is the class of the vertex `u`. -/
abbrev Placement (τ : T.Tmpl) : Type _ :=
  {φ : T.Pos τ → U // Function.Injective φ ∧ ∀ p, cl (φ p) = T.cls τ p}

/-- "the edges of the placement are the images of the coloured `k`-sets of the template." -/
def pEdges {τ : T.Tmpl} (φ : T.Placement cl τ) : Finset (T.CEdge U) :=
  (univ.filter fun p : Finset (T.Pos τ) × T.Col => T.col τ p.1 = some p.2).image
    fun p => (p.1.image φ.1, p.2)

/-- "A coloured edge is *possible* if it is an edge of some placement." -/
def Possible (f : T.CEdge U) : Prop :=
  ∃ τ, ∃ φ : T.Placement cl τ, f ∈ T.pEdges cl φ

/-- "A *host* is a set of possible edges, so that a `k`-set of vertices may have several
colours in a host." -/
def IsHost (H : Finset (T.CEdge U)) : Prop :=
  ∀ f ∈ H, T.Possible cl f

/-- "A placement is *allowed* if all its edges belong to the host." -/
def Allowed (H : Finset (T.CEdge U)) {τ : T.Tmpl} (φ : T.Placement cl τ) : Prop :=
  T.pEdges cl φ ⊆ H

/-- "A *decomposition* of the host into the templates is a set of allowed placements such that
every edge of the host is an edge of exactly one of them."  A placement of a template is a
pair `⟨τ, φ⟩`, where `φ` is a placement of the template `τ`. -/
def IsDecompositionOf (H : Finset (T.CEdge U)) (𝒟 : Set ((τ : T.Tmpl) × T.Placement cl τ)) :
    Prop :=
  (∀ P ∈ 𝒟, T.Allowed cl H P.2) ∧ ∀ f ∈ H, ∃! P, P ∈ 𝒟 ∧ f ∈ T.pEdges cl P.2

/-- The host `H` has a decomposition into the templates. -/
def HasDecomposition (H : Finset (T.CEdge U)) : Prop :=
  ∃ 𝒟, T.IsDecompositionOf cl H 𝒟

/-- "The *edge vector* of a placement or of the host is the indicator vector of its set of
edges, indexed by the possible edges."  (The vectors are indexed here by all coloured edges;
the coordinates at the coloured edges which are not possible are zero.) -/
def edgeVec (A : Finset (T.CEdge U)) : T.CEdge U → ℤ :=
  fun f => if f ∈ A then 1 else 0

/-- The subgroup `ℒ` "which is generated by the edge vectors of all placements". -/
def placementLattice : AddSubgroup (T.CEdge U → ℤ) :=
  AddSubgroup.closure
    {v | ∃ τ, ∃ φ : T.Placement cl τ, v = T.edgeVec (T.pEdges cl φ)}

/-- "We say that the host satisfies the *integer span condition* if its edge vector is an
integer linear combination of edge vectors of placements.  Here, all placements may be used,
whether they are allowed or not." -/
def IntegerSpan (H : Finset (T.CEdge U)) : Prop :=
  T.edgeVec H ∈ T.placementLattice cl

/-! ## Lines -/

/-- "a *line* is the set of possible edges which are obtained from a possible edge by varying
one of its vertices within its class, while the colour and the other vertices are kept fixed."

The line is given by the set `s₀` of the other `k - 1` vertices, the class `κ` of the vertex
which varies, and the colour `c`.  (If no possible edge has this form, the set is empty.) -/
def line (s₀ : Finset U) (κ : T.Cls) (c : T.Col) : Set (T.CEdge U) :=
  {f | T.Possible cl f ∧ f.2 = c ∧ ∃ u, u ∉ s₀ ∧ cl u = κ ∧ f.1 = insert u s₀}

open Classical in
/-- The host `H'` "is obtained from the … host [`H₀`] by changing `o(n)` edges on every line,
where only possible edges of main colours are added": at most `ε n` edges are changed on every
line. -/
def Perturbed (ε : ℝ) (n : ℕ) (H₀ H' : Finset (T.CEdge U)) : Prop :=
  (∀ f ∈ H' \ H₀, T.Possible cl f ∧ T.aux f.2 = false) ∧
    ∀ s₀ κ c,
      ((((H' \ H₀) ∪ (H₀ \ H')).filter fun f => f ∈ T.line cl s₀ κ c).card : ℝ) ≤ ε * n

/-! ## Clones and requirements -/

/-- "Let `h` be a positive integer, and consider one of the templates.  We replace every
position by `h` *clones*, each of which is assigned to the class of its position."  The clone
`(p, i)` is the `i`-th clone of the position `p`. -/
abbrev Clone (τ : T.Tmpl) (h : ℕ) : Type := T.Pos τ × Fin h

/-- "A *requirement* is a set of `k` clones of distinct positions which form a coloured `k`-set
of the template, together with the colour of this `k`-set." -/
structure Requirement (τ : T.Tmpl) (h : ℕ) where
  /-- the clones of the requirement -/
  clones : Finset (T.Clone τ h)
  /-- the colour of the requirement -/
  colour : T.Col
  /-- the clones belong to distinct positions -/
  inj : Set.InjOn Prod.fst (clones : Set (T.Clone τ h))
  /-- their positions form a coloured `k`-set of the template, with this colour -/
  col_eq : T.col τ (clones.image Prod.fst) = some colour

/-- The coloured `k`-set formed by "the images of its clones, together with its colour", when
the clones are placed by the map `ψ`.  The requirement "is then *satisfied* if [this] form[s]
an edge of the host." -/
def Requirement.edge {T : TemplateSystem k} {τ : T.Tmpl} {h : ℕ}
    (r : T.Requirement τ h) (ψ : T.Clone τ h → U) : T.CEdge U :=
  (r.clones.image ψ, r.colour)

/-! ## The hypotheses of Lemma 2.2 -/

open Classical in
/-- Condition (i) of Lemma 2.2, with the constant `c` implicit in `Ω(n)`:

"whenever clones of the positions of a template are placed one at a time, there are `Ω(n)`
vertices for each clone, in its class and distinct from the vertices used before, for which
all requirements of auxiliary colours that the clone completes are satisfied, however the
earlier clones have been placed".

Here `Z` is the set of the clones placed before, `ψ` is their placement ("mapped to distinct
vertices of their classes"), and `x` is the clone which is placed next.  A requirement "is
*completed* by the last of its clones that is placed", so the requirements which `x` completes
are those which contain `x` and whose other clones belong to `Z`.  The host edges of auxiliary
colours are the members of `Haux`. -/
def AuxExtension (h : ℕ) (c : ℝ) (n : ℕ) (Haux : Finset (T.CEdge U)) : Prop :=
  ∀ (τ : T.Tmpl) (Z : Finset (T.Clone τ h)) (ψ : T.Clone τ h → U),
    Set.InjOn ψ (Z : Set (T.Clone τ h)) → (∀ x ∈ Z, cl (ψ x) = T.cls τ x.1) →
    ∀ x, x ∉ Z →
      c * n ≤ ((univ.filter fun v : U =>
        cl v = T.cls τ x.1 ∧ v ∉ Z.image ψ ∧
        ∀ r : T.Requirement τ h, T.aux r.colour = true → x ∈ r.clones →
          r.clones ⊆ insert x Z → r.edge (Function.update ψ x v) ∈ Haux).card : ℝ)

/-- Condition (ii) of Lemma 2.2:

"for every template and every injective placement of clones of its positions, distinct
requirements of main colours decode to distinct `k`-subsets of `V`".

Here `dec f` is the `k`-subset of `V` to which the possible edge `f` of a main colour
decodes, and `ψ` places the clones of the two requirements injectively into their classes. -/
def DecodeInjective (h : ℕ) (dec : T.CEdge U → Finset U) : Prop :=
  ∀ (τ : T.Tmpl) (ψ : T.Clone τ h → U) (r₁ r₂ : T.Requirement τ h),
    T.aux r₁.colour = false → T.aux r₂.colour = false →
    Set.InjOn ψ ((r₁.clones ∪ r₂.clones : Finset (T.Clone τ h)) : Set (T.Clone τ h)) →
    (∀ x ∈ r₁.clones ∪ r₂.clones, cl (ψ x) = T.cls τ x.1) →
    r₁.clones ≠ r₂.clones → dec (r₁.edge ψ) ≠ dec (r₂.edge ψ)

/-- A placement "all of whose edges of auxiliary colours belong to the host". -/
def AuxAllowed (Haux : Finset (T.CEdge U)) {τ : T.Tmpl} (φ : T.Placement cl τ) :
    Prop :=
  ∀ f ∈ T.pEdges cl φ, T.aux f.2 = true → f ∈ Haux

open Classical in
/-- The sum of the weights of the placements, all of whose edges of auxiliary colours belong
to the host, "which contain `f`". -/
noncomputable def auxWeightSum (Haux : Finset (T.CEdge U))
    (w : (τ : T.Tmpl) → T.Placement cl τ → ℝ) (f : T.CEdge U) : ℝ :=
  ∑ τ, ∑ φ : T.Placement cl τ,
    if T.AuxAllowed cl Haux φ ∧ f ∈ T.pEdges cl φ then w τ φ else 0

/-- Condition (iii) of Lemma 2.2, with the constants `c₄`, `C₄` implicit in `Θ(n^{k-q})` and
with `ε` in place of the two `o(1)`:

"every placement `φ` all of whose edges of auxiliary colours belong to the host has a weight
`w_φ = Θ(n^{k-q})`, where `q` is the number of positions of its template, such that the
weights of these placements which contain `f` sum to `1 + o(1)` for every host edge `f` of an
auxiliary colour, and to `π_f + o(1)` for every possible edge `f` of a main colour." -/
def WeightCondition (ε c₄ C₄ : ℝ) (n : ℕ) (Haux : Finset (T.CEdge U)) (π : T.CEdge U → ℝ)
    (w : (τ : T.Tmpl) → T.Placement cl τ → ℝ) : Prop :=
  (∀ (τ : T.Tmpl) (φ : T.Placement cl τ), T.AuxAllowed cl Haux φ →
      c₄ * (n : ℝ) ^ ((k : ℤ) - (Fintype.card (T.Pos τ) : ℤ)) ≤ w τ φ ∧
      w τ φ ≤ C₄ * (n : ℝ) ^ ((k : ℤ) - (Fintype.card (T.Pos τ) : ℤ))) ∧
    (∀ f ∈ Haux, |T.auxWeightSum cl Haux w f - 1| ≤ ε) ∧
    (∀ f, T.Possible cl f → T.aux f.2 = false → |T.auxWeightSum cl Haux w f - π f| ≤ ε)

/-! ## The random host -/

open Classical in
/-- "The possible edges which decode to a given `k`-subset of `V` are its *encodings*". -/
noncomputable def encodings (dec : T.CEdge U → Finset U) (e : Finset U) : Finset (T.CEdge U) :=
  univ.filter fun f => T.Possible cl f ∧ T.aux f.2 = false ∧ dec f = e

/-- The setting of the random host, with the constants implicit in the asymptotic notation:

"Consider a vertex set which is partitioned into a fixed number of classes, each of size
`Θ(n)` … The host edges of auxiliary colours are fixed.  There is a set `V` of `n` vertices,
which is a union of classes, and every possible edge of a main colour comes with a `k`-subset
of `V`, to which it *decodes*.  … every `k`-subset of `V` has a bounded number of encodings.
Independently for each `k`-subset of `V`, we select at most one of its encodings, where each
encoding `f` is selected with a given probability `π_f = Ω(1)`." -/
structure RandomHostSetting (n : ℕ) (V : Finset U) (Haux : Finset (T.CEdge U))
    (dec : T.CEdge U → Finset U) (π : T.CEdge U → ℝ) (c₀ C₀ cπ : ℝ) (Cenc : ℕ) : Prop where
  /-- `V` is a union of classes -/
  V_union : ∀ u u', cl u = cl u' → u ∈ V → u' ∈ V
  /-- `V` has `n` vertices -/
  card_V : V.card = n
  /-- every class has size `Θ(n)` -/
  class_size : ∀ κ, c₀ * n ≤ ((univ.filter fun u => cl u = κ).card : ℝ) ∧
    ((univ.filter fun u => cl u = κ).card : ℝ) ≤ C₀ * n
  /-- the fixed host edges of auxiliary colours -/
  aux_host : ∀ f ∈ Haux, T.Possible cl f ∧ T.aux f.2 = true
  /-- every possible edge of a main colour decodes to a `k`-subset of `V` -/
  dec_spec : ∀ f, T.Possible cl f → T.aux f.2 = false → dec f ⊆ V ∧ (dec f).card = k
  /-- every `k`-subset of `V` has a bounded number of encodings -/
  enc_bounded : ∀ e, (T.encodings cl dec e).card ≤ Cenc
  /-- `π_f = Ω(1)` -/
  π_lower : ∀ f, T.Possible cl f → T.aux f.2 = false → cπ ≤ π f
  /-- at most one encoding of each `k`-subset is selected, so these probabilities sum to at
  most `1` -/
  π_sum : ∀ e, ∑ f ∈ T.encodings cl dec e, π f ≤ 1

open Classical in
/-- The probability that the selection for the `k`-subset `e` of `V` is `s`: the encoding `f`
of `e` is selected with probability `π_f`, and no encoding is selected with the remaining
probability. -/
noncomputable def selProb (dec : T.CEdge U → Finset U) (π : T.CEdge U → ℝ) (e : Finset U) :
    Option (T.CEdge U) → ℝ
  | none => 1 - ∑ f ∈ T.encodings cl dec e, π f
  | some f => if f ∈ T.encodings cl dec e then π f else 0

/-- "Independently for each `k`-subset of `V`, we select at most one of its encodings, where
each encoding `f` is selected with a given probability `π_f`."

The random selection is a random variable `sel` on a probability space `(Ω, μ)`: `sel ω e` is
the encoding selected for `e` (or `none`).  The selections for the `k`-subsets `e` of `V` are
independent, that is, every family `s` of outcomes has the product probability. -/
def IsRandomSelection (V : Finset U) (dec : T.CEdge U → Finset U) (π : T.CEdge U → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (sel : Ω → Finset U → Option (T.CEdge U)) : Prop :=
  ∀ s : Finset U → Option (T.CEdge U),
    MeasurableSet {ω | ∀ e ∈ powersetCard k V, sel ω e = s e} ∧
    μ {ω | ∀ e ∈ powersetCard k V, sel ω e = s e} =
      ENNReal.ofReal (∏ e ∈ powersetCard k V, T.selProb cl dec π e (s e))

open Classical in
/-- "The *random host* consists of the fixed edges of auxiliary colours and of all selected
encodings."  Here `selω e` is the encoding selected for the `k`-subset `e` of `V`. -/
noncomputable def randomHost (Haux : Finset (T.CEdge U)) (dec : T.CEdge U → Finset U)
    (selω : Finset U → Option (T.CEdge U)) : Finset (T.CEdge U) :=
  Haux ∪ univ.filter fun f => T.Possible cl f ∧ T.aux f.2 = false ∧ selω (dec f) = some f

/-! ## The hypotheses of Lemma 9.3 -/

open Classical in
/-- Condition (ii) of Lemma 9.3 (*Extension*), with the constant `c` implicit in `Ω(n^a)`:

"The following holds for each template and its clones.  Fix any set of requirements.  Suppose
that some of the clones have been placed injectively into their classes, and that `a` clones
have not been placed.  Then there are `Ω(n^a)` ways to place these `a` clones into their
classes such that all clones are placed injectively and every fixed requirement which contains
at least one of the `a` clones is satisfied."

Here `𝓡` is the fixed set of requirements, `Z` is the set of the clones which have been
placed, `ψ` is their placement, and the ways to place the other `a = |Zᶜ|` clones are the maps
`ψ'` on all clones which agree with `ψ` on `Z`. -/
def Extension (h : ℕ) (c : ℝ) (n : ℕ) (H : Finset (T.CEdge U)) : Prop :=
  ∀ (τ : T.Tmpl) (𝓡 : Set (T.Requirement τ h)) (Z : Finset (T.Clone τ h))
    (ψ : T.Clone τ h → U),
    Set.InjOn ψ (Z : Set (T.Clone τ h)) → (∀ x ∈ Z, cl (ψ x) = T.cls τ x.1) →
      c * (n : ℝ) ^ (Zᶜ).card ≤ ((univ.filter fun ψ' : T.Clone τ h → U =>
        (∀ x ∈ Z, ψ' x = ψ x) ∧ Function.Injective ψ' ∧ (∀ x, cl (ψ' x) = T.cls τ x.1) ∧
        ∀ r ∈ 𝓡, (∃ x ∈ r.clones, x ∉ Z) → r.edge ψ' ∈ H).card : ℝ)

open Classical in
/-- Condition (iii) of Lemma 9.3 (*Weights*), with the constants `c₄`, `C₄` implicit in
`Θ(n^{k-q})` and with `ε` in place of `o(1)`:

"The allowed placements can be assigned weights such that every allowed placement of a
template with `q` positions has weight `Θ(n^{k-q})` and such that, for every edge of the host,
the weights of the allowed placements which contain this edge sum to `1 + o(1)`." -/
def Weights (ε c₄ C₄ : ℝ) (n : ℕ) (H : Finset (T.CEdge U)) : Prop :=
  ∃ w : (τ : T.Tmpl) → T.Placement cl τ → ℝ,
    (∀ (τ : T.Tmpl) (φ : T.Placement cl τ), T.Allowed cl H φ →
      c₄ * (n : ℝ) ^ ((k : ℤ) - (Fintype.card (T.Pos τ) : ℤ)) ≤ w τ φ ∧
      w τ φ ≤ C₄ * (n : ℝ) ^ ((k : ℤ) - (Fintype.card (T.Pos τ) : ℤ))) ∧
    ∀ f ∈ H, |(∑ τ, ∑ φ : T.Placement cl τ,
      if T.Allowed cl H φ ∧ f ∈ T.pEdges cl φ then w τ φ else 0) - 1| ≤ ε

end TemplateSystem

/-! ## The statements of Lemma 2.2 and Lemma 9.3 -/

/-- **Lemma 2.2 (Completion)** — statement.

"Consider finitely many fixed templates and a random host as above.  There is a constant `h`,
which depends only on the templates, such that the following holds.  Suppose that
(i) … [`AuxExtension`], (ii) … [`DecodeInjective`], and (iii) … [`WeightCondition`].
Then, with high probability, the following holds for every host which is obtained from the
random host by changing `o(n)` edges on every line, where only possible edges of main colours
are added.  If this host satisfies the integer span condition, then it has a decomposition
into the templates."

The constants `c₀, C₀` (class sizes), `Cenc` (number of encodings), `cπ` (`π_f = Ω(1)`),
`c₃` (condition (i)) and `c₄, C₄` (condition (iii)) are those implicit in the asymptotic
notation of the hypotheses, `δ` bounds the probability of failure, and `ε` bounds the `o(1)`
in condition (iii) and the proportion `o(n)/n` of changed edges on a line. -/
def Lemma_2_2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ T : TemplateSystem k, ∃ h : ℕ, 0 < h ∧
    ∀ (c₀ C₀ cπ c₃ c₄ C₄ : ℝ) (Cenc : ℕ), 0 < c₀ → 0 < cπ → 0 < c₃ → 0 < c₄ →
    ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (U : Type) [Fintype U] [DecidableEq U] (cl : U → T.Cls) (V : Finset U)
      (Haux : Finset (T.CEdge U)) (dec : T.CEdge U → Finset U) (π : T.CEdge U → ℝ)
      (w : (τ : T.Tmpl) → T.Placement cl τ → ℝ)
      (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (sel : Ω → Finset U → Option (T.CEdge U)),
      T.RandomHostSetting cl n V Haux dec π c₀ C₀ cπ Cenc →
      T.IsRandomSelection cl V dec π μ sel →
      T.AuxExtension cl h c₃ n Haux →
      T.DecodeInjective cl h dec →
      T.WeightCondition cl ε c₄ C₄ n Haux π w →
      μ {ω | ¬ ∀ H' : Finset (T.CEdge U),
          T.Perturbed cl ε n (T.randomHost cl Haux dec (sel ω)) H' →
          T.IntegerSpan cl H' → T.HasDecomposition cl H'} ≤ ENNReal.ofReal δ

/-- **Lemma 9.3 (Design criterion)** — statement.

"Consider finitely many fixed templates.  There is a constant `h`, which depends only on the
templates, such that every host with the following three properties has a decomposition into
the templates.  (i) *Integer span.* …  (ii) *Extension.* …  (iii) *Weights.* …"

As in Lemma 2.2, the vertex set is partitioned into the classes, each of size `Θ(n)` (constants
`c₀, C₀`); `c₂` is the constant implicit in `Ω(n^a)`, `c₄, C₄` are the constants implicit in
`Θ(n^{k-q})`, and `ε` bounds the `o(1)` in condition (iii). -/
def Lemma_9_3 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ T : TemplateSystem k, ∃ h : ℕ, 0 < h ∧
    ∀ (c₀ C₀ c₂ c₄ C₄ : ℝ), 0 < c₀ → 0 < c₂ → 0 < c₄ →
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (U : Type) [Fintype U] [DecidableEq U] (cl : U → T.Cls),
      (∀ κ, c₀ * n ≤ ((univ.filter fun u => cl u = κ).card : ℝ) ∧
        ((univ.filter fun u => cl u = κ).card : ℝ) ≤ C₀ * n) →
    ∀ H : Finset (T.CEdge U), T.IsHost cl H →
      T.IntegerSpan cl H → T.Extension cl h c₂ n H → T.Weights cl ε c₄ C₄ n H →
      T.HasDecomposition cl H

end TCF.Design
