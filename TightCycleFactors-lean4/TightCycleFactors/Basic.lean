/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Basic.lean`: the basic notions of Section 1 (Introduction) and the notation of
Section 2 (Preliminaries) of the paper.

Conventions.  As in Section 2 of the paper ("We identify a `k`-graph `H` with its set of
edges"), a `k`-graph on a finite vertex type `V` is a `Finset (Finset V)` all of whose
members have `k` elements.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

open Finset

namespace TCF

variable {V : Type*} [DecidableEq V]

/-! ## `k`-graphs, degrees, regularity, codegrees (Section 1) -/

/-- A `k`-uniform hypergraph (`k`-graph) on the vertex type `V`, identified with its set of
edges: every edge is a `k`-element set of vertices. -/
def IsKGraph (k : ℕ) (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, e.card = k

/-- The complete `k`-graph `K_n^{(k)}` on the vertex type `V` (with `n = |V|`). -/
def completeKGraph (k : ℕ) (V : Type*) [Fintype V] : Finset (Finset V) :=
  powersetCard k univ

/-- The degree `d_H(S)`: the number of edges of `H` that contain `S`. -/
def degree (H : Finset (Finset V)) (S : Finset V) : ℕ :=
  (H.filter fun e => S ⊆ e).card

/-- `H` is `r`-regular: every vertex `v` has degree `d_H(v) = d_H({v}) = r`. -/
def IsRegular (H : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ v : V, degree H {v} = r

/-- The minimum codegree `δ_{k-1}(H)`: the smallest value of `d_H(S)` over all sets `S` of
`k-1` vertices. -/
noncomputable def minCodegree (k : ℕ) (H : Finset (Finset V)) : ℕ :=
  sInf (degree H '' {S : Finset V | S.card = k - 1})

/-- The maximum codegree `Δ_{k-1}(H)`: the maximum of `d_H(S)` over all `(k-1)`-sets `S` of
vertices (Section 2). -/
def maxCodegree [Fintype V] (k : ℕ) (H : Finset (Finset V)) : ℕ :=
  (powersetCard (k - 1) (univ : Finset V)).sup (degree H)

/-- The complement `\overline H` of the `k`-graph `H`: the `k`-graph on `V(H)` whose edges are
the `k`-sets of vertices that are not edges of `H` (Section 2). -/
def kCompl [Fintype V] (k : ℕ) (H : Finset (Finset V)) : Finset (Finset V) :=
  completeKGraph k V \ H

/-! ## Tight cycles (Section 1) -/

section Cyclic

variable {t : ℕ}

/-- For a cyclic order `c : ZMod t → V` of `t` vertices (indices modulo `t`), the *window*
starting at position `x`: the set of the `k` consecutive vertices
`c x, c (x+1), …, c (x+k-1)` (Section 2). -/
def cycWindow (k : ℕ) (c : ZMod t → V) (x : ZMod t) : Finset V :=
  (range k).image fun j : ℕ => c (x + (j : ZMod t))

/-- The edge set of the tight cycle with cyclic order `c : ZMod t → V`: the sets of `k`
consecutive vertices. -/
def cycEdges (k : ℕ) (c : ZMod t → V) : Finset (Finset V) :=
  (range t).image fun x : ℕ => cycWindow k c (x : ZMod t)

end Cyclic

/-- `C` is a tight cycle of length `t`, i.e. a copy of `C^{(k)}_t`: a `k`-graph with
`t ≥ k+1` vertices which can be ordered cyclically so that its edges are precisely the sets of
`k` consecutive vertices. -/
def IsTightCycleOfLength (k t : ℕ) (C : Finset (Finset V)) : Prop :=
  k + 1 ≤ t ∧ ∃ c : ZMod t → V, Function.Injective c ∧ C = cycEdges k c

/-- `C` is a tight cycle. -/
def IsTightCycle (k : ℕ) (C : Finset (Finset V)) : Prop :=
  ∃ t, IsTightCycleOfLength k t C

/-- `C` is a tight Hamilton cycle on `V`: a tight cycle through all `n = |V|` vertices. -/
def IsTightHamiltonCycle [Fintype V] (k : ℕ) (C : Finset (Finset V)) : Prop :=
  IsTightCycleOfLength k (Fintype.card V) C

/-! ## Tight cycle factors (Section 1) -/

/-- A *tight cycle factor* (or simply *factor*) on the vertex set `V`: a union of
vertex-disjoint tight cycles covering all vertices.

The factor consists of `numCycles` tight cycles; the `i`-th cycle has length `len i ≥ k+1`
and cyclic order `cyc i : ZMod (len i) → V`.  The field `bijective` says that the cycles are
vertex-disjoint, that each cyclic order consists of distinct vertices, and that the cycles
cover all vertices. -/
structure TightCycleFactor (k : ℕ) (V : Type*) where
  /-- the number of cycles of the factor -/
  numCycles : ℕ
  /-- the lengths of the cycles -/
  len : Fin numCycles → ℕ
  /-- a tight cycle has at least `k+1` vertices -/
  le_len : ∀ i, k + 1 ≤ len i
  /-- the cyclic orders of the cycles -/
  cyc : (i : Fin numCycles) → ZMod (len i) → V
  /-- the cycles are vertex-disjoint and cover all vertices -/
  bijective : Function.Bijective fun p : (i : Fin numCycles) × ZMod (len i) => cyc p.1 p.2

namespace TightCycleFactor

variable {k : ℕ} (F : TightCycleFactor k V)

instance instNeZeroLen (i : Fin F.numCycles) : NeZero (F.len i) :=
  ⟨by have := F.le_len i; omega⟩

/-- The edge set of a factor (the factor regarded as a `k`-graph). -/
def edges : Finset (Finset V) :=
  univ.biUnion fun i => cycEdges k (F.cyc i)

/-- `h(F)`: the number of vertices of `F` that lie on cycles of length at least `k+2`
(defined before Theorem 1.2). -/
def h : ℕ :=
  ∑ i, if k + 2 ≤ F.len i then F.len i else 0

/-- The number of vertices of `F` that lie on cycles of length exactly `b`. -/
def vertsOnLength (b : ℕ) : ℕ :=
  ∑ i, if F.len i = b then F.len i else 0

/-- The number of cycles of `F` of length at least `L`. -/
def numCyclesGE (L : ℕ) : ℕ :=
  (univ.filter fun i => L ≤ F.len i).card

/-- All cycles of `F` have length at least `L`. -/
def AllCyclesGE (L : ℕ) : Prop :=
  ∀ i, L ≤ F.len i

/-- All cycles of `F` have length exactly `L`. -/
def AllCyclesEq (L : ℕ) : Prop :=
  ∀ i, F.len i = L

/-- The image of a factor under a bijection of the vertex sets. -/
def map {W : Type*} (φ : V ≃ W) : TightCycleFactor k W where
  numCycles := F.numCycles
  len := F.len
  le_len := F.le_len
  cyc := fun i x => φ (F.cyc i x)
  bijective := φ.bijective.comp F.bijective

end TightCycleFactor

/-! ## Copies, packings and decompositions (Section 1) -/

/-- `G'` is a *copy* of `G`: the image of `G` under a bijection of the vertex sets. -/
def IsCopy {W : Type*} (G' : Finset (Finset V)) (G : Finset (Finset W)) : Prop :=
  ∃ φ : W ≃ V, G' = G.image (Finset.map φ.toEmbedding)

/-- A *packing* of the list `F` (indexed by `ι`) in `H`: pairwise edge-disjoint subgraphs
`P i` of `H` such that `P i` is a copy of `F i` for every `i`. -/
def IsPacking {ι W : Type*} (H : Finset (Finset V)) (F : ι → Finset (Finset W))
    (P : ι → Finset (Finset V)) : Prop :=
  (∀ i, P i ⊆ H) ∧ (∀ i, IsCopy (P i) (F i)) ∧ ∀ i j, i ≠ j → Disjoint (P i) (P j)

/-- A *decomposition* of `H` into the list `F`: a packing such that every edge of `H` lies in
one of the subgraphs `P i`. -/
def IsDecomposition {ι W : Type*} (H : Finset (Finset V)) (F : ι → Finset (Finset W))
    (P : ι → Finset (Finset V)) : Prop :=
  IsPacking H F P ∧ ∀ e ∈ H, ∃ i, e ∈ P i

/-- `H` has a decomposition into the factors `F i`. -/
def HasFactorDecomposition {ι : Type*} {k : ℕ} (H : Finset (Finset V))
    (F : ι → TightCycleFactor k V) : Prop :=
  ∃ P : ι → Finset (Finset V), IsDecomposition H (fun i => (F i).edges) P

/-- `H` has a decomposition into tight cycles (of arbitrary lengths): its edge set is the
disjoint union of the edge sets of tight cycles. -/
def HasTightCycleDecomposition (k : ℕ) (H : Finset (Finset V)) : Prop :=
  ∃ 𝒞 : Finset (Finset (Finset V)), (∀ C ∈ 𝒞, IsTightCycle k C) ∧
    (𝒞 : Set (Finset (Finset V))).PairwiseDisjoint id ∧ 𝒞.biUnion id = H

/-- `H` has a *tight Hamilton decomposition*: a decomposition into tight Hamilton cycles. -/
def HasTightHamiltonDecomposition [Fintype V] (k : ℕ) (H : Finset (Finset V)) : Prop :=
  ∃ 𝒞 : Finset (Finset (Finset V)), (∀ C ∈ 𝒞, IsTightHamiltonCycle k C) ∧
    (𝒞 : Set (Finset (Finset V))).PairwiseDisjoint id ∧ 𝒞.biUnion id = H

/-! ## Admissibility and `M₀` (equation (1.1)) -/

/-- `n` is *admissible* (for `k`) if `M₀ = \binom{n}{k} / n` is an integer. -/
def Admissible (k n : ℕ) : Prop :=
  n ∣ n.choose k

/-- `M₀ = \frac1n \binom nk`, the number of factors in a decomposition of `K_n^{(k)}`
(equation (1.1)). -/
def M₀ (k n : ℕ) : ℕ :=
  n.choose k / n

/-! ## Wreaths (Section 1) -/

/-- The edge set of the wreath with cyclic order `c : ZMod n → V` (`v_j = c j`, indices modulo
`n`): the edges `{v_{ik}, v_{ik+1}, …, v_{ik+k-1}}` for `0 ≤ i < n / g`, where
`g = gcd(n, k)`. -/
def wreathEdges {n : ℕ} (k : ℕ) (c : ZMod n → V) : Finset (Finset V) :=
  (range (n / Nat.gcd n k)).image fun i : ℕ => cycWindow k c ((i * k : ℕ) : ZMod n)

/-- `W` is a *wreath* on the vertex set `V` with `n = |V| ≥ k`. -/
def IsWreath [Fintype V] (k : ℕ) (W : Finset (Finset V)) : Prop :=
  k ≤ Fintype.card V ∧
    ∃ c : ZMod (Fintype.card V) → V, Function.Bijective c ∧ W = wreathEdges k c

/-- `H` has a decomposition into wreaths. -/
def HasWreathDecomposition [Fintype V] (k : ℕ) (H : Finset (Finset V)) : Prop :=
  ∃ 𝒲 : Finset (Finset (Finset V)), (∀ W ∈ 𝒲, IsWreath k W) ∧
    (𝒲 : Set (Finset (Finset V))).PairwiseDisjoint id ∧ 𝒲.biUnion id = H

end TCF
