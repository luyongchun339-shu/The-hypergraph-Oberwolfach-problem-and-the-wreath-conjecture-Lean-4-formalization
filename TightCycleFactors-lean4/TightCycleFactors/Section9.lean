/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section9.lean`: the two quoted theorems of Section 9, in the form in which the paper
states and uses them:

* `EhardJoos_Theorem` — Theorem 9.1 (Ehard and Joos, special case of [EJ, Theorem 1.6] with
  vertex testers only);
* `Keevash_Theorem`   — Theorem 9.2 (Keevash, [KII, Theorem 3.1]) on decompositions of
  labelled complexes.

Both statements are propositions. Theorem 9.1 is an explicit input to
Packing.lemma_2_1_of_tools. KProof.lean derives Lemma 9.3 from Theorem 9.2.
-/
module

public import TightCycleFactors.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF

/-! ## Theorem 9.1 (Ehard and Joos) -/

namespace EJ

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- "A vertex `v` is a *common neighbour* of `(k-1)`-sets `S_1, …, S_a` in a `k`-graph `G` if
`S_i ∪ {v}` is an edge of `G` for every `i`." -/
def IsCommonNeighbour (G : Finset (Finset V)) (𝒮 : Finset (Finset V)) (v : V) : Prop :=
  ∀ S ∈ 𝒮, insert v S ∈ G

instance (G : Finset (Finset V)) (𝒮 : Finset (Finset V)) :
    DecidablePred (IsCommonNeighbour G 𝒮) :=
  fun v => inferInstanceAs (Decidable (∀ S ∈ 𝒮, insert v S ∈ G))

/-- "`G` is *`(ε, t, d)`-typical* if, for every `1 ≤ a ≤ t`, any `a` distinct `(k-1)`-sets of
vertices of `G` have at least `(1-ε) d^a N` and at most `(1+ε) d^a N` common neighbours in
`G`", where `N` is the number of vertices of `G`. -/
def IsTypical (k : ℕ) (ε : ℝ) (t : ℕ) (d : ℝ) (G : Finset (Finset V)) : Prop :=
  ∀ 𝒮 : Finset (Finset V), (∀ S ∈ 𝒮, S.card = k - 1) → 1 ≤ 𝒮.card → 𝒮.card ≤ t →
    (1 - ε) * d ^ 𝒮.card * (Fintype.card V : ℝ) ≤
        ((univ.filter fun v => IsCommonNeighbour G 𝒮 v).card : ℝ) ∧
      ((univ.filter fun v => IsCommonNeighbour G 𝒮 v).card : ℝ) ≤
        (1 + ε) * d ^ 𝒮.card * (Fintype.card V : ℝ)

/-- A *tester* `(c, w)` for a family `𝓕 = (F i)_{i : ι}` of `k`-graphs (with pairwise disjoint
vertex sets, each a copy of the vertex type `V`) and `G`: a sequence `c = (c_1, …, c_j)` of
distinct vertices of `G`, where `1 ≤ j ≤ k-1`, and a function `w` which assigns a nonnegative
real weight to every sequence of `j` distinct vertices of a member of `𝓕`. -/
structure Tester (k : ℕ) (ι V : Type*) where
  /-- the length `j` of the sequences -/
  j : ℕ
  /-- `1 ≤ j ≤ k - 1` -/
  one_le_j : 1 ≤ j
  /-- `1 ≤ j ≤ k - 1` -/
  j_le : j ≤ k - 1
  /-- the sequence `c = (c_1, …, c_j)` of distinct vertices of `G` -/
  c : Fin j → V
  /-- the vertices `c_1, …, c_j` are distinct -/
  c_injective : Function.Injective c
  /-- the weight `w(x_1, …, x_j)` of a sequence of vertices of the member `F i` -/
  w : ι → (Fin j → V) → ℝ
  /-- the weights are nonnegative -/
  w_nonneg : ∀ i x, 0 ≤ w i x
  /-- only sequences of *distinct* vertices carry weight -/
  w_eq_zero_of_not_injective : ∀ i x, ¬ Function.Injective x → w i x = 0

/-- "If `j ≥ 2`, then we require, in addition, that `w` vanishes on every sequence whose
vertices do not all lie in a common edge of this member." -/
def Tester.IsFor {k : ℕ} {ι : Type*} (T : Tester k ι V) (F : ι → Finset (Finset V)) : Prop :=
  2 ≤ T.j → ∀ i x, (¬ ∃ e ∈ F i, ∀ l, x l ∈ e) → T.w i x = 0

/-- `w(𝓕)`: the sum of all the weights. -/
noncomputable def Tester.total {k : ℕ} {ι : Type*} [Fintype ι] (T : Tester k ι V) : ℝ :=
  ∑ i, ∑ x : Fin T.j → V, T.w i x

/-- `w_φ(c)`: "the sum of the weights `w(x_1, …, x_j)` over all `F ∈ 𝓕` and all sequences
`(x_1, …, x_j)` of vertices of `F` such that `φ_F(x_i) = c_i` for every `i`". -/
noncomputable def Tester.value {k : ℕ} {ι : Type*} [Fintype ι] (T : Tester k ι V)
    (φ : ι → (V ≃ V)) : ℝ :=
  ∑ i, T.w i fun l => (φ i).symm (T.c l)

end EJ

/-- **Theorem 9.1** (Ehard and Joos).
For every `0 < α ≤ 1/k`, there exist positive integers `N₀` and `t` and a real number `ε > 0`
such that the following holds for all `N ≥ N₀` and all `N^{-ε} ≤ d ≤ 1`.  Suppose that

* (i) `G` is an `(ε, t, d)`-typical `k`-graph on `N` vertices,
* (ii) `𝓕` is a family of `k`-graphs with pairwise disjoint vertex sets which has at most `N^k`
  members, each of which has `N` vertices and maximum degree at most `1/α`,
* (iii) `e(𝓕) ≤ (1-α) e(G)`, where `e(𝓕)` is the total number of edges of the members of `𝓕`,
* (iv) `𝒲` is a set of at most `N^{log N}` testers for `𝓕` and `G`, all of whose weights are at
  most `1/α`.

Then there are bijections `φ_F` from `V(F)` to `V(G)`, one for each `F ∈ 𝓕`, such that the
`k`-graphs `φ_F(F)` are pairwise edge-disjoint subgraphs of `G` and such that every tester
`(c, w) ∈ 𝒲` with `c = (c_1, …, c_j)` satisfies (9.1):
`(1-α) w(𝓕) / N^j - N^α ≤ w_φ(c) ≤ (1+α) w(𝓕) / N^j + N^α`. -/
def EhardJoos_Theorem : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ α : ℝ, 0 < α → α ≤ 1 / (k : ℝ) →
    ∃ (N₀ t : ℕ) (ε : ℝ), 0 < t ∧ 0 < ε ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ d : ℝ, (Fintype.card V : ℝ) ^ (-ε) ≤ d → d ≤ 1 →
      -- (i)
      ∀ G : Finset (Finset V), IsKGraph k G → EJ.IsTypical k ε t d G →
      -- (ii)
      ∀ (ι : Type) [Fintype ι] (F : ι → Finset (Finset V)),
        (Fintype.card ι : ℝ) ≤ (Fintype.card V : ℝ) ^ k →
        (∀ i, IsKGraph k (F i)) → (∀ i v, (degree (F i) {v} : ℝ) ≤ 1 / α) →
      -- (iii)
        (∑ i, ((F i).card : ℝ)) ≤ (1 - α) * (G.card : ℝ) →
      -- (iv)
      ∀ (τ : Type) [Fintype τ] (T : τ → EJ.Tester k ι V),
        (Fintype.card τ : ℝ) ≤ (Fintype.card V : ℝ) ^ Real.log (Fintype.card V : ℝ) →
        (∀ s, (T s).IsFor F) → (∀ s i x, (T s).w i x ≤ 1 / α) →
      ∃ φ : ι → (V ≃ V),
        (∀ i, (F i).image (Finset.map (φ i).toEmbedding) ⊆ G) ∧
        (∀ i i', i ≠ i' → Disjoint ((F i).image (Finset.map (φ i).toEmbedding))
          ((F i').image (Finset.map (φ i').toEmbedding))) ∧
        ∀ s,
          (1 - α) * (T s).total / (Fintype.card V : ℝ) ^ (T s).j - (Fintype.card V : ℝ) ^ α ≤
              (T s).value φ ∧
            (T s).value φ ≤
              (1 + α) * (T s).total / (Fintype.card V : ℝ) ^ (T s).j + (Fintype.card V : ℝ) ^ α

/-! ## Theorem 9.2 (Keevash): decompositions of labelled complexes -/

namespace Keevash

variable {q : ℕ} {U : Type*}

/-- A map from a subset `B` of the set `R = {1, …, q}` of labels (here `R = Fin q`) to `U`. -/
abbrev LMap (q : ℕ) (U : Type*) := (B : Finset (Fin q)) × (B → U)

/-- The restriction of a map to a subset of its domain. -/
def LMap.restrict (ψ : LMap q U) (B' : Finset (Fin q)) (h : B' ⊆ ψ.1) : LMap q U :=
  ⟨B', fun x => ψ.2 ⟨x.1, h x.2⟩⟩

/-- "A *labelled complex* `Φ` on `U` assigns to every `B ⊆ R` a set `Φ_B` of injective maps from
`B` to `U`, in such a way that the restriction of every member of `Φ_B` to every subset `B'` of
`B` belongs to `Φ_{B'}`."  Here `mem` is the union of the sets `Φ_B`. -/
structure LabelledComplex (q : ℕ) (U : Type*) where
  /-- the union of the sets `Φ_B`, `B ⊆ R` -/
  mem : Set (LMap q U)
  /-- the members are injective maps -/
  injective : ∀ ψ ∈ mem, Function.Injective ψ.2
  /-- closure under restriction -/
  restrict_mem : ∀ ψ ∈ mem, ∀ (B' : Finset (Fin q)) (h : B' ⊆ ψ.1), ψ.restrict B' h ∈ mem

/-- `Φ_j`: the union of the sets `Φ_B` with `|B| = j`. -/
def LabelledComplex.level (Φ : LabelledComplex q U) (j : ℕ) : Set (LMap q U) :=
  {ψ | ψ ∈ Φ.mem ∧ ψ.1.card = j}

/-- `Φ_q = Φ_R`, as a set of maps `R → U`. -/
def LabelledComplex.top (Φ : LabelledComplex q U) : Set (Fin q → U) :=
  {φ | (⟨univ, fun x => φ x.1⟩ : LMap q U) ∈ Φ.mem}

/-- For a permutation `σ` of `R` and `B ⊆ R`, with `κ = σ|_B` the restriction of `σ` to `B`
(an injective map from `B` to `R` with image `σ(B)`): the composition `ψ ∘ κ` of a map `ψ` with
domain `σ(B)`. -/
def LMap.compPerm (ψ : LMap q U) (σ : Equiv.Perm (Fin q)) (B : Finset (Fin q))
    (h : ψ.1 = B.map σ.toEmbedding) : LMap q U :=
  ⟨B, fun b => ψ.2 ⟨σ b.1, by rw [h]; exact mem_map_of_mem _ b.2⟩⟩

/-- "`Φ` is *`Σ`-adapted* if `ψ ∘ κ ∈ Φ_B` for every `B ⊆ R`, every restriction `κ` of `Σ` with
domain `B` and every `ψ ∈ Φ_{κ(B)}`." -/
def LabelledComplex.IsAdapted (Φ : LabelledComplex q U) (Sg : Subgroup (Equiv.Perm (Fin q))) :
    Prop :=
  ∀ σ ∈ Sg, ∀ (B : Finset (Fin q)) (ψ : LMap q U) (h : ψ.1 = B.map σ.toEmbedding),
    ψ ∈ Φ.mem → ψ.compPerm σ B h ∈ Φ.mem

/-- "The *orbit* of a map `ψ ∈ Φ_k` is the set of all maps `ψ ∘ κ`, where `κ` is a restriction
of `Σ` whose image is the domain of `ψ`." -/
def orbit (Sg : Subgroup (Equiv.Perm (Fin q))) (ψ : LMap q U) : Set (LMap q U) :=
  {ψ' | ∃ σ ∈ Sg, ∃ (B : Finset (Fin q)) (h : ψ.1 = B.map σ.toEmbedding),
    ψ' = ψ.compPerm σ B h}

/-- `κ` is a *restriction of `Σ`*: the restriction of a member of `Σ` to a subset `B` of `R`,
regarded as an injective map from `B` to `R`. -/
def IsRestriction (Sg : Subgroup (Equiv.Perm (Fin q))) (κ : LMap q (Fin q)) : Prop :=
  ∃ σ ∈ Sg, ∀ b : κ.1, κ.2 b = σ b.1

variable {𝒜 : Type*} {D : ℕ}

/-- The vectors of `(ℤ^D)^{Φ_k}`, as functions on all maps from subsets of `R` to `U`
(the vectors that occur vanish outside `Φ_k`). -/
abbrev Vec (q : ℕ) (U : Type*) (D : ℕ) := LMap q U → Fin D → ℤ

/-- The data `γ`: "a vector `γ^A_κ ∈ ℤ^D` is given for every `A ∈ 𝒜` and every restriction `κ`
of `Σ` whose domain is a `k`-set."  (Only the values at such `κ` matter.) -/
abbrev Gamma (q : ℕ) (𝒜 : Type*) (D : ℕ) := 𝒜 → LMap q (Fin q) → Fin D → ℤ

/-- "For `A ∈ 𝒜` and `φ ∈ Φ_q`, the *molecule* `γ^A(φ)` is the vector in `(ℤ^D)^{Φ_k}` whose
coordinate at `φ ∘ κ` is `γ^A_κ` for every restriction `κ` of `Σ` whose domain is a `k`-set,
and whose other coordinates are zero."  (As `φ` is injective, `κ` is determined by `φ ∘ κ`.) -/
noncomputable def molecule (k : ℕ) (Sg : Subgroup (Equiv.Perm (Fin q))) (γ : Gamma q 𝒜 D)
    (A : 𝒜) (φ : Fin q → U) : Vec q U D :=
  fun ψ =>
    open Classical in
    if h : ψ.1.card = k ∧ ∃ κ : ψ.1 → Fin q, IsRestriction Sg ⟨ψ.1, κ⟩ ∧ ∀ b, φ (κ b) = ψ.2 b
    then γ A ⟨ψ.1, Classical.choose h.2⟩ else 0

/-- "For `A ∈ 𝒜` and `ψ ∈ Φ_k`, let `γ^A(ψ)` be the vector in `(ℤ^D)^{Φ_k}` whose coordinate at
`ψ ∘ κ` is `γ^A_κ` for every restriction `κ` of `Σ` whose image is the domain of `ψ`, and whose
other coordinates are zero." -/
noncomputable def vecAt (Sg : Subgroup (Equiv.Perm (Fin q))) (γ : Gamma q 𝒜 D) (A : 𝒜)
    (ψ : LMap q U) : Vec q U D :=
  fun ψ' =>
    open Classical in
    if h : ∃ κ : ψ'.1 → Fin q, IsRestriction Sg ⟨ψ'.1, κ⟩ ∧
        ∃ hmem : ∀ b, κ b ∈ ψ.1, (∀ y ∈ ψ.1, ∃ b, κ b = y) ∧ ∀ b, ψ.2 ⟨κ b, hmem b⟩ = ψ'.2 b
    then γ A ⟨ψ'.1, Classical.choose h⟩ else 0

/-- "An *atom* is a nonzero vector which is obtained from a molecule by replacing its
coordinates outside one orbit by zero." -/
def IsAtom (k : ℕ) (Φ : LabelledComplex q U) (Sg : Subgroup (Equiv.Perm (Fin q)))
    (γ : Gamma q 𝒜 D) (x : Vec q U D) : Prop :=
  x ≠ 0 ∧ ∃ (A : 𝒜) (φ : Fin q → U), φ ∈ Φ.top ∧ ∃ ψ₀ ∈ Φ.level k,
    x = fun ψ => open Classical in if ψ ∈ orbit Sg ψ₀ then molecule k Sg γ A φ ψ else 0

/-- The atom `x` is *obtained from* the molecule `γ^A(φ)` (by replacing the coordinates outside
one orbit by zero). -/
def IsAtomOf (k : ℕ) (Φ : LabelledComplex q U) (Sg : Subgroup (Equiv.Perm (Fin q)))
    (γ : Gamma q 𝒜 D) (x : Vec q U D) (A : 𝒜) (φ : Fin q → U) : Prop :=
  x ≠ 0 ∧ ∃ ψ₀ ∈ Φ.level k,
    x = fun ψ => open Classical in if ψ ∈ orbit Sg ψ₀ then molecule k Sg γ A φ ψ else 0

/-- "`γ` is *elementary* if the atoms are linearly independent." -/
def IsElementary (k : ℕ) (Φ : LabelledComplex q U) (Sg : Subgroup (Equiv.Perm (Fin q)))
    (γ : Gamma q 𝒜 D) : Prop :=
  LinearIndependent ℤ (fun x : {x : Vec q U D // IsAtom k Φ Sg γ x} => (x : Vec q U D))

/-- "`G' ≤_γ G` if `G - G'` is a sum of atoms, in which atoms may be repeated." -/
def LeGamma (k : ℕ) (Φ : LabelledComplex q U) (Sg : Subgroup (Equiv.Perm (Fin q)))
    (γ : Gamma q 𝒜 D) (G' G : Vec q U D) : Prop :=
  ∃ l : List (Vec q U D), (∀ x ∈ l, IsAtom k Φ Sg γ x) ∧ G - G' = l.sum

/-- "A *decomposition* of `G` into molecules is a set of pairs `(A, φ)` with `A ∈ 𝒜` and
`φ ∈ Φ_q` such that the molecules `γ^A(φ)` of these pairs sum to `G`." -/
def HasMoleculeDecomposition [Fintype U] [DecidableEq U] [DecidableEq 𝒜] (k : ℕ)
    (Φ : LabelledComplex q U) (Sg : Subgroup (Equiv.Perm (Fin q))) (γ : Gamma q 𝒜 D)
    (G : Vec q U D) : Prop :=
  ∃ S : Finset (𝒜 × (Fin q → U)), (∀ p ∈ S, p.2 ∈ Φ.top) ∧
    ∑ p ∈ S, molecule k Sg γ p.1 p.2 = G

/-- "`G` is an integer linear combination of molecules" (hypothesis (iii) of Theorem 9.2). -/
def IsIntCombinationOfMolecules (k : ℕ) (Φ : LabelledComplex q U)
    (Sg : Subgroup (Equiv.Perm (Fin q))) (γ : Gamma q 𝒜 D) (G : Vec q U D) : Prop :=
  G ∈ AddSubgroup.closure
    {x : Vec q U D | ∃ (A : 𝒜) (φ : Fin q → U), φ ∈ Φ.top ∧ x = molecule k Sg γ A φ}

/-- "`G` is *`(c, ω)`-regular*": `G` is an integer linear combination of atoms, with
coefficients `G_x`, and every pair `(A, φ)` in `𝒜(G) = {(A, φ) : γ^A(φ) ≤_γ G}` can be assigned
a weight which is at least `ω N^{k-q}` and at most `ω^{-1} N^{k-q}` such that, for every atom
`x`, the weights of the pairs `(A, φ) ∈ 𝒜(G)` for which `x` is obtained from the molecule
`γ^A(φ)` sum to at least `(1-c) G_x` and at most `(1+c) G_x`. -/
def IsRegular [Fintype U] [Fintype 𝒜] (k : ℕ) (Φ : LabelledComplex q U)
    (Sg : Subgroup (Equiv.Perm (Fin q))) (γ : Gamma q 𝒜 D) (c ω : ℝ) (G : Vec q U D) : Prop :=
  ∃ coef : {x : Vec q U D // IsAtom k Φ Sg γ x} →₀ ℤ,
    G = coef.sum (fun x n => n • (x : Vec q U D)) ∧
    ∃ y : 𝒜 × (Fin q → U) → ℝ,
      (∀ p : 𝒜 × (Fin q → U), p.2 ∈ Φ.top → LeGamma k Φ Sg γ (molecule k Sg γ p.1 p.2) G →
        ω * (Fintype.card U : ℝ) ^ ((k : ℤ) - (q : ℤ)) ≤ y p ∧
          y p ≤ ω⁻¹ * (Fintype.card U : ℝ) ^ ((k : ℤ) - (q : ℤ))) ∧
      ∀ x : {x : Vec q U D // IsAtom k Φ Sg γ x},
        open Classical in
        (1 - c) * (coef x : ℝ) ≤
            ∑ p : 𝒜 × (Fin q → U),
              (if p.2 ∈ Φ.top ∧ LeGamma k Φ Sg γ (molecule k Sg γ p.1 p.2) G ∧
                IsAtomOf k Φ Sg γ (x : Vec q U D) p.1 p.2 then y p else 0) ∧
          ∑ p : 𝒜 × (Fin q → U),
              (if p.2 ∈ Φ.top ∧ LeGamma k Φ Sg γ (molecule k Sg γ p.1 p.2) G ∧
                IsAtomOf k Φ Sg γ (x : Vec q U D) p.1 p.2 then y p else 0) ≤
            (1 + c) * (coef x : ℝ)

/-- "A *partite map* is a map `ψ` from a subset `B` of `R` to `R × {1, …, h}` such that the first
entry of `ψ(i)` is `i` for every `i ∈ B`": it is given by the second entries. -/
abbrev PartiteMap (q h : ℕ) := LMap q (Fin h)

/-- The image of a partite map, a subset of `R × {1, …, h}`. -/
def PartiteMap.image {h : ℕ} (ψ : PartiteMap q h) : Finset (Fin q × Fin h) :=
  ψ.1.attach.image fun b => (b.1, ψ.2 b)

/-- For a map `f` defined on a set `W ⊆ R × {1, …, h}` which contains the image of the partite
map `ψ`: the composition `f ∘ ψ`. -/
def PartiteMap.comp {h : ℕ} (ψ : PartiteMap q h) (W : Finset (Fin q × Fin h))
    (hW : ψ.image ⊆ W) (f : W → U) : LMap q U :=
  ⟨ψ.1, fun b => f ⟨(b.1, ψ.2 b), hW (mem_image_of_mem _ (mem_attach _ b))⟩⟩

/-- "`G` is *`(ω, h)`-extendable*."

`𝒞` is a (finite) set of partite maps which contains all restrictions of its members, `V(𝒞)` is
the union of the images of the members of `𝒞`, `Z ⊆ V(𝒞)`, and `φ` is an injective map from `Z`
to `U` such that `φ ∘ ψ ∈ Φ` for every `ψ ∈ 𝒞` whose image is contained in `Z`.  A *completion*
of `(𝒞, Z, φ)` is an injective map `φ⁺` from `V(𝒞)` to `U` which agrees with `φ` on `Z` and
satisfies `φ⁺ ∘ ψ ∈ Φ` for every `ψ ∈ 𝒞`.  The requirement: for every `A ∈ 𝒜`, every such triple
and every set `𝒞'` of members of `𝒞` whose domains are `k`-sets and whose images are not
contained in `Z`, there are at least `ω N^{|V(𝒞) ∖ Z|}` completions `φ⁺` such that
`γ^A(φ⁺ ∘ ψ) ≤_γ G` for every `ψ ∈ 𝒞'`. -/
def IsExtendable [Fintype U] (k : ℕ) (Φ : LabelledComplex q U)
    (Sg : Subgroup (Equiv.Perm (Fin q))) (γ : Gamma q 𝒜 D) (ω : ℝ) (h : ℕ) (G : Vec q U D) :
    Prop :=
  ∀ (A : 𝒜) (𝒞 : Finset (PartiteMap q h)),
    -- `𝒞` contains all restrictions of its members
    (∀ ψ ∈ 𝒞, ∀ (B' : Finset (Fin q)) (hB' : B' ⊆ ψ.1), ψ.restrict B' hB' ∈ 𝒞) →
    ∀ (W : Finset (Fin q × Fin h)),
    -- `W = V(𝒞)`
    W = 𝒞.biUnion PartiteMap.image →
    ∀ (hW : ∀ ψ ∈ 𝒞, ψ.image ⊆ W) (Z : Finset (Fin q × Fin h)) (hZ : Z ⊆ W) (φ : Z → U),
    Function.Injective φ →
    (∀ ψ ∈ 𝒞, ∀ hψ : ψ.image ⊆ Z, ψ.comp Z hψ φ ∈ Φ.mem) →
    ∀ 𝒞' : Finset (PartiteMap q h), 𝒞' ⊆ 𝒞 → (∀ ψ ∈ 𝒞', ψ.1.card = k ∧ ¬ ψ.image ⊆ Z) →
      ω * (Fintype.card U : ℝ) ^ (W \ Z).card ≤
        (Nat.card {φp : W → U // Function.Injective φp ∧
          (∀ z : Z, φp ⟨z.1, hZ z.2⟩ = φ z) ∧
          (∀ ψ (hψ : ψ ∈ 𝒞), ψ.comp W (hW ψ hψ) φp ∈ Φ.mem) ∧
          ∀ ψ ∈ 𝒞', ∀ hψ𝒞 : ψ ∈ 𝒞,
            LeGamma k Φ Sg γ (vecAt Sg γ A (ψ.comp W (hW ψ hψ𝒞) φp)) G} : ℝ)

end Keevash

/-- **Theorem 9.2** (Keevash).
For all positive integers `q > k` and `D`, there exist `ω₀ > 0` and `N₀` such that the following
holds with `h = 2^{50 q^3}` and `δ = 2^{-10^3 q^5}`.  Let `N > N₀`, let `N^{-δ} < ω < ω₀`, and
let `0 < c ≤ ω^{h^{20}}`.  Suppose that

* (i) `Σ` is a group of permutations of `R`, and `Φ` is a `Σ`-adapted labelled complex on a set of
  `N` elements,
* (ii) `γ` is an elementary collection of vectors as above
  [in particular, the collections `γ^A`, `A ∈ 𝒜`, are pairwise distinct],
* (iii) `G ∈ (ℤ^D)^{Φ_k}` is an integer linear combination of molecules, and
* (iv) `G` is `(c, ω)`-regular and `(ω, h)`-extendable.

Then `G` has a decomposition into molecules. -/
def Keevash_Theorem : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ q : ℕ, k < q → ∀ D : ℕ, 0 < D →
    ∃ (ω₀ : ℝ) (N₀ : ℕ), 0 < ω₀ ∧
      ∀ (U : Type) [Fintype U] [DecidableEq U], N₀ < Fintype.card U →
      ∀ ω : ℝ, (Fintype.card U : ℝ) ^ (-(2 : ℝ) ^ (-(1000 * (q : ℝ) ^ 5))) < ω → ω < ω₀ →
      ∀ c : ℝ, 0 < c → c ≤ ω ^ ((2 ^ (50 * q ^ 3)) ^ 20) →
      -- (i)
      ∀ (Sg : Subgroup (Equiv.Perm (Fin q))) (Φ : Keevash.LabelledComplex q U),
        Φ.IsAdapted Sg →
      -- (ii)
      ∀ (𝒜 : Type) [Fintype 𝒜] [DecidableEq 𝒜] (γ : Keevash.Gamma q 𝒜 D),
        (∀ A A' : 𝒜, A ≠ A' → ∃ κ : Keevash.LMap q (Fin q), κ.1.card = k ∧
          Keevash.IsRestriction Sg κ ∧ γ A κ ≠ γ A' κ) →
        Keevash.IsElementary k Φ Sg γ →
      -- (iii)
      ∀ G : Keevash.Vec q U D, (∀ ψ, ψ ∉ Φ.level k → G ψ = 0) →
        Keevash.IsIntCombinationOfMolecules k Φ Sg γ G →
      -- (iv)
        Keevash.IsRegular k Φ Sg γ c ω G →
        Keevash.IsExtendable k Φ Sg γ ω (2 ^ (50 * q ^ 3)) G →
        Keevash.HasMoleculeDecomposition k Φ Sg γ G

end TCF
