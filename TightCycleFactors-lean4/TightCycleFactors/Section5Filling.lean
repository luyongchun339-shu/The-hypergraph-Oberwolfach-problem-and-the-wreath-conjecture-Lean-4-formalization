/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section5Filling.lean`: Stage 4 of Section 5 for one row — the structure of the windows
of a row with respect to its anchors, its segments and its exceptional pieces.

"Consider a reserved row `i = (g, r)`.  By Stages 1 and 2, its anchors occupy `(k-1)m` of the
`n` vertices of `F_i`, and the other `s` vertices of `F_i` are the letters of the words, the
vertices of the remaining cycles without units and the vertices of the `s_i` cycles of length
`k+1` set aside in Stage 1.  In the *uniform filling*, these `s` vertices are mapped to `I_g` by
a uniformly random bijection …  Every reserved row is then a copy of its factor on `V`, and it
has exactly `n` windows.  A window is *exceptional* if it contains a vertex of an exceptional
piece."

A row is given by its data `R : UnitData k V` (the factor `F`, the cycles which are set aside,
and the units, see `Section5Frame.lean`) and by the images `anc q a` (`a < k - 1`) of the
anchors of the block of the unit `q`.

* `ancSrc R`: the anchors of the row, as vertices of its factor; `ancMap R anc`: their images.
  The fillings of the row are the permutations in `Section6.fills (ancSrc R) (ancMap R anc)`
  (`mem_fills_row`).
* `upos_mem_uwin`, `uwin_inj`, `sum_edges`: the windows of the row.
* `bwin R q τ`: the boundary window of type `τ` at the word of the unit `q`; it consists of the
  anchors `bwAnc R q τ` and of the letters `bwLet R q τ` (`bwin_eq`).  "every gap has `k-1`
  boundary windows at each of its two ends" (`card_bdEdges`), and the other windows contain no
  anchors (`disjoint_ancSrc_of_notMem_bdEdges`).
* `segs R`, `sgL R`: "we divide the first `2k⌊t/(2k)⌋` letters of every word of length `t` in an
  unmarked gap into *segments* of `2k` consecutive letters."  They form a system of segments in
  the sense of `Section6Bias.lean` (`segSys`).
* `edge_inv`: "A window which contains exactly one of the two middle letters of a segment
  consists of the first `k` or of the last `k` letters of this segment."
* `bwin_inv`, `excWin_inv`: "the exceptional windows and the boundary windows are unchanged,
  since none contains a middle letter."
* `card_excVerts`, `sum_letters_add`: the vertices of the remaining cycles are the anchors, the
  letters of the words in the gaps which are not marked, and the vertices of the exceptional
  pieces.
* `sum_bias_word_row`: the distribution of the word of an unmarked gap in the biased filling.
-/
module

public import TightCycleFactors.Section5Row
public import TightCycleFactors.Section6Bias

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section5

open Section6

/-! ## The first units of the cycles -/

namespace Distr

variable {D : Distr} {ℓ : ℕ}

/-- If the unit `q > 0` is the first unit of its cycle, then the unit `q - 1` is the last unit
of its cycle. -/
lemma isLast_pred_of_first (hD : D.Valid ℓ) {q : ℕ} (hq : q < D.M) (h0 : 0 < q)
    (hf : D.start (D.cycOf q) = q) : D.IsLast (q - 1) := by
  obtain ⟨hj, h1, h2⟩ := cycOf_spec hD (show q - 1 < D.M by omega)
  unfold IsLast
  have h3 : D.cycOf (q - 1) + 1 ≤ D.cycOf q := by
    by_contra h
    have h4 : D.cycOf q ≤ D.cycOf (q - 1) := by omega
    have h5 := D.start_mono h4
    omega
  have h6 := D.start_mono h3
  omega

/-- The last unit of the row is the last unit of its cycle. -/
lemma isLast_pred_M (hD : D.Valid ℓ) (hM : 0 < D.M) : D.IsLast (D.M - 1) := by
  obtain ⟨hj, h1, h2⟩ := cycOf_spec hD (show D.M - 1 < D.M by omega)
  unfold IsLast
  have h3 := D.start_le (D.cycOf (D.M - 1) + 1)
  omega

/-- "We redirect this gap so that it ends at the first block of the sequence": the unit which
follows the last unit of a cycle is the first unit of this cycle. -/
lemma start_cycOf_next (hD : D.Valid ℓ) {q : ℕ} (hq : q < D.M) (hl : D.IsLast q) :
    D.start (D.cycOf (D.next q)) = D.next q := by
  rw [cycOf_next hD hq, next_of_last hl]

end Distr

lemma seg_index_unique {K c c' j j' : ℕ} (hj : j < K) (hj' : j' < K)
    (h : K * c + j = K * c' + j') : c = c' ∧ j = j' := by
  have hK : 0 < K := by omega
  have h1 : (K * c + j) / K = c := by rw [Nat.mul_add_div hK, Nat.div_eq_of_lt hj, add_zero]
  have h2 : (K * c' + j') / K = c' := by rw [Nat.mul_add_div hK, Nat.div_eq_of_lt hj', add_zero]
  have h3 : c = c' := by rw [← h1, ← h2, h]
  subst h3
  exact ⟨rfl, by omega⟩

lemma le_four_mul_div {K t : ℕ} (hK : 0 < K) (ht : K ≤ t) : t ≤ 2 * K * (t / K) := by
  have h1 : 1 ≤ t / K := (Nat.le_div_iff_mul_le hK).2 (by omega)
  have h2 := Nat.lt_mul_div_succ t hK
  have h3 : K * (t / K + 1) = K * (t / K) + K := by ring
  have h4 : K * 1 ≤ K * (t / K) := Nat.mul_le_mul_left K h1
  have h5 : 2 * K * (t / K) = K * (t / K) + K * (t / K) := by ring
  omega

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k : ℕ}

lemma vert_mod (F : TightCycleFactor k V) (ρ : Fin F.numCycles) (p : ℕ) :
    vert F ρ (p % F.len ρ) = vert F ρ p := by
  unfold vert
  rw [ZMod.natCast_mod]

namespace UnitData

variable {R : UnitData k V} {ℓ : ℕ}

/-! ## The windows of a row -/

/-- The vertices of the window which begins at the `a`-th vertex of the unit `q`: the vertices
of this unit at the positions `a, …, a + k - 1`, and, if the unit ends before, the first
vertices of the next unit. -/
theorem upos_mem_uwin (hR : R.D.Valid ℓ) (hu : ∀ q, k - 1 ≤ R.u q) {q a q₀ p₀ : ℕ}
    (hq : q < R.M) (ha : a < R.D.ulen q) (hq₀ : q₀ < R.M) (hp₀ : p₀ < R.D.ulen q₀) :
    R.upos q₀ p₀ ∈ R.uwin q a ↔
      (q₀ = q ∧ a ≤ p₀ ∧ p₀ < a + k) ∨ (q₀ = R.D.next q ∧ p₀ + R.D.ulen q < a + k) := by
  unfold UnitData.uwin
  rw [mem_image]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [mem_range] at hi
    by_cases h1 : a + i < R.D.ulen q
    · obtain ⟨h2, h3⟩ := upos_inj hR hq hq₀ h1 hp₀ h
      exact Or.inl ⟨h2.symm, by omega, by omega⟩
    · have h2 : a + i = R.D.ulen q + (a + i - R.D.ulen q) := by omega
      rw [h2, upos_ulen_add hR hq] at h
      have hnq := Distr.next_lt hR hq
      have h4 := Distr.u_le_ulen hR hnq
      have h5 := hu (R.D.next q)
      have h5' : R.D.u (R.D.next q) = R.u (R.D.next q) := rfl
      have h3 : a + i - R.D.ulen q < R.D.ulen (R.D.next q) := by omega
      obtain ⟨h6, h7⟩ := upos_inj hR hnq hq₀ h3 hp₀ h
      exact Or.inr ⟨h6.symm, by omega⟩
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1⟩)
    · subst h0
      refine ⟨p₀ - a, mem_range.2 (by omega), ?_⟩
      have h3 : a + (p₀ - a) = p₀ := by omega
      rw [h3]
    · refine ⟨p₀ + R.D.ulen q - a, mem_range.2 (by omega), ?_⟩
      have h2 : a + (p₀ + R.D.ulen q - a) = R.D.ulen q + p₀ := by omega
      rw [h2, upos_ulen_add hR hq, h0]

/-- The windows which begin at distinct vertices are distinct edges. -/
theorem uwin_inj (hR : R.D.Valid ℓ) (hk : 0 < k) {q q' a a' : ℕ} (hq : q < R.M)
    (hq' : q' < R.M) (ha : a < R.D.ulen q) (ha' : a' < R.D.ulen q')
    (h : R.uwin q a = R.uwin q' a') : q = q' ∧ a = a' := by
  obtain ⟨ρ, hρ, -, hcap, hpos⟩ := exists_cyc hR hq
  obtain ⟨ρ', hρ', -, hcap', hpos'⟩ := exists_cyc hR hq'
  have h1 := Distr.off_add_ulen_le hR hq
  have h2 := Distr.off_add_ulen_le hR hq'
  have h3 : R.D.cap (R.D.cycOf q) = R.F.len ρ := hcap
  have h4 : R.D.cap (R.D.cycOf q') = R.F.len ρ' := hcap'
  have hmem : R.upos q a ∈ R.uwin q' a' := by
    rw [← h]
    unfold UnitData.uwin
    exact mem_image.2 ⟨0, mem_range.2 hk, rfl⟩
  obtain ⟨i, -, hi⟩ := mem_image.1 hmem
  rw [hpos, hpos'] at hi
  have hρρ : ρ' = ρ := by
    unfold vert at hi
    exact (Sigma.mk.inj_iff.1 (R.F.cyc_inj hi)).1
  subst hρρ
  rw [uwin_eq_cycWindow hR hq a hρ, uwin_eq_cycWindow hR hq' a' hρ'] at h
  have h5 := cycWindow_injective (R.F.cyc_injective ρ') hk
    (by have := R.F.le_len ρ'; omega) h
  have h6 := natCast_inj_of_lt (by omega) (by omega) h5
  have hc : R.D.cycOf q = R.D.cycOf q' := by rw [← hρ, ← hρ']
  exact Distr.pos_unique hR hq hq' hc ha ha' h6

/-- The edges of the cycles without units. -/
def freeEdges (R : UnitData k V) : Finset (Finset V) :=
  (univ.filter fun ρ : Fin R.F.numCycles => R.D.start ρ = R.D.start (ρ + 1)).biUnion
    fun ρ => cycEdges k (R.F.cyc ρ)

/-- The windows which begin at the vertices of the units. -/
noncomputable def unitEdges (R : UnitData k V) : Finset (Finset V) :=
  (range R.M).biUnion fun q => (range (R.D.ulen q)).image (R.uwin q)

lemma upos_notMem_freeEdge (hR : R.D.Valid ℓ) {q a : ℕ} (hq : q < R.M) (ha : a < R.D.ulen q)
    {e : Finset V} (he : e ∈ freeEdges R) : R.upos q a ∉ e := by
  intro hmem
  unfold freeEdges at he
  rw [mem_biUnion] at he
  obtain ⟨ρ, hρ, he⟩ := he
  rw [mem_filter] at hρ
  rw [mem_cycEdges_iff_vert] at he
  obtain ⟨p, hp, rfl⟩ := he
  obtain ⟨i, -, hi⟩ := mem_image.1 hmem
  rw [← vert_mod] at hi
  exact upos_ne_vert hR hq ha hρ.2 (Nat.mod_lt _ (by have := R.F.le_len ρ; omega)) hi.symm

lemma uwin_mem_edges (hR : R.D.Valid ℓ) {q a : ℕ} (hq : q < R.M) (ha : a < R.D.ulen q) :
    R.uwin q a ∈ R.F.edges := by
  rw [edges_eq hR]
  exact mem_union_left _ (mem_biUnion.2 ⟨q, mem_range.2 hq,
    mem_image.2 ⟨a, mem_range.2 ha, rfl⟩⟩)

lemma mem_edges_cases (hR : R.D.Valid ℓ) {w : Finset V} (hw : w ∈ R.F.edges) :
    (∃ q a, q < R.M ∧ a < R.D.ulen q ∧ R.uwin q a = w) ∨ w ∈ freeEdges R := by
  rw [edges_eq hR, mem_union] at hw
  rcases hw with hw | hw
  · left
    rw [mem_biUnion] at hw
    obtain ⟨q, hq, hw⟩ := hw
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hw
    exact ⟨q, a, mem_range.1 hq, mem_range.1 ha, rfl⟩
  · exact Or.inr hw

/-- The sum of a function over the windows of the row. -/
theorem sum_edges {A : Type*} [AddCommMonoid A] (hR : R.D.Valid ℓ) (hk : 0 < k)
    (g : Finset V → A) :
    ∑ w ∈ R.F.edges, g w =
      ∑ q ∈ range R.M, ∑ a ∈ range (R.D.ulen q), g (R.uwin q a) + ∑ w ∈ freeEdges R, g w := by
  have h1 : R.F.edges = unitEdges R ∪ freeEdges R := edges_eq hR
  have hdisj : Disjoint (unitEdges R) (freeEdges R) := by
    rw [disjoint_left]
    intro w hw hw'
    unfold unitEdges at hw
    rw [mem_biUnion] at hw
    obtain ⟨q, hq, hw⟩ := hw
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hw
    rw [mem_range] at hq ha
    apply upos_notMem_freeEdge hR hq ha hw'
    unfold UnitData.uwin
    exact mem_image.2 ⟨0, mem_range.2 hk, rfl⟩
  rw [h1, sum_union hdisj]
  congr 1
  unfold unitEdges
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro q hq
    rw [mem_range] at hq
    rw [sum_image]
    intro a ha a' ha' h
    rw [mem_coe, mem_range] at ha ha'
    exact (uwin_inj hR hk hq hq ha ha' h).2
  · intro q hq q' hq' hne
    rw [mem_coe, mem_range] at hq hq'
    simp only [Function.onFun]
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hw
    obtain ⟨a', ha', h⟩ := mem_image.1 hw'
    rw [mem_range] at ha ha'
    exact hne (uwin_inj hR hk hq' hq ha' ha h).1.symm

/-! ## The anchors -/

/-- The anchors of the row, as vertices of its factor: the first `k - 1` vertices of every
unit. -/
noncomputable def ancSrc (R : UnitData k V) : Finset V :=
  (range R.M).biUnion fun q => (range (k - 1)).image (R.upos q)

lemma mem_ancSrc {v : V} : v ∈ ancSrc R ↔ ∃ q, q < R.M ∧ ∃ a, a < k - 1 ∧ R.upos q a = v := by
  unfold ancSrc
  simp only [mem_biUnion, mem_range, mem_image]

lemma upos_mem_ancSrc_iff (hR : R.D.Valid ℓ) (hu : ∀ q, k - 1 ≤ R.u q) {q a : ℕ}
    (hq : q < R.M) (ha : a < R.D.ulen q) : R.upos q a ∈ ancSrc R ↔ a < k - 1 := by
  rw [mem_ancSrc]
  constructor
  · rintro ⟨q', hq', a', ha', h⟩
    have h0 : R.D.u q' = R.u q' := rfl
    have h1 : a' < R.D.ulen q' := by
      have := hu q'
      have := Distr.u_le_ulen hR hq'
      omega
    obtain ⟨-, h2⟩ := upos_inj hR hq' hq h1 ha h
    omega
  · intro h
    exact ⟨q, hq, a, h, rfl⟩

lemma lt_ulen_of_lt (hR : R.D.Valid ℓ) (hu : ∀ q, k - 1 ≤ R.u q) {q a : ℕ} (hq : q < R.M)
    (ha : a < k - 1) : a < R.D.ulen q := by
  have h0 : R.D.u q = R.u q := rfl
  have := hu q
  have := Distr.u_le_ulen hR hq
  omega

/-- "its anchors occupy `(k-1)m` of the `n` vertices of `F_i`". -/
lemma card_ancSrc (hR : R.D.Valid ℓ) (hu : ∀ q, k - 1 ≤ R.u q) :
    (ancSrc R).card = (k - 1) * R.M := by
  unfold ancSrc
  rw [card_biUnion]
  · rw [sum_congr rfl (g := fun _ => k - 1)]
    · rw [sum_const, card_range, smul_eq_mul, mul_comm]
    · intro q hq
      rw [mem_range] at hq
      rw [card_image_of_injOn, card_range]
      intro a ha a' ha' h
      rw [mem_coe, mem_range] at ha ha'
      exact (upos_inj hR hq hq (lt_ulen_of_lt hR hu hq ha) (lt_ulen_of_lt hR hu hq ha') h).2
  · intro q hq q' hq' hne
    have hq1 : q < R.M := by simpa using hq
    have hq1' : q' < R.M := by simpa using hq'
    simp only [Function.onFun]
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
    obtain ⟨a', ha', h⟩ := mem_image.1 hv'
    rw [mem_range] at ha ha'
    exact hne (upos_inj hR hq1' hq1 (lt_ulen_of_lt hR hu hq1' ha')
      (lt_ulen_of_lt hR hu hq1 ha) h).1.symm

lemma freeEdge_disjoint_ancSrc (hR : R.D.Valid ℓ) (hu : ∀ q, k - 1 ≤ R.u q) {e : Finset V}
    (he : e ∈ freeEdges R) : Disjoint e (ancSrc R) := by
  rw [disjoint_right]
  intro v hv
  rw [mem_ancSrc] at hv
  obtain ⟨q, hq, a, ha, rfl⟩ := hv
  exact upos_notMem_freeEdge hR hq (lt_ulen_of_lt hR hu hq ha) he

open Classical in
/-- The images of the anchors of the row: the anchor `upos q a` (`a < k - 1`) is mapped to
`anc q a`. -/
noncomputable def ancMap (R : UnitData k V) (anc : ℕ → ℕ → V) (v : V) : V :=
  if h : ∃ q a, q < R.M ∧ a < k - 1 ∧ R.upos q a = v then
    anc (Classical.choose h) (Classical.choose (Classical.choose_spec h))
  else v

lemma ancMap_upos (hR : R.D.Valid ℓ) (hu : ∀ q, k - 1 ≤ R.u q) (anc : ℕ → ℕ → V) {q a : ℕ}
    (hq : q < R.M) (ha : a < k - 1) : ancMap R anc (R.upos q a) = anc q a := by
  have h : ∃ q' a', q' < R.M ∧ a' < k - 1 ∧ R.upos q' a' = R.upos q a := ⟨q, a, hq, ha, rfl⟩
  unfold ancMap
  rw [dite_eq_left h]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (Classical.choose_spec h)
  obtain ⟨h6, h7⟩ := upos_inj hR h1 hq (lt_ulen_of_lt hR hu h1 h2) (lt_ulen_of_lt hR hu hq ha) h3
  exact congrArg₂ anc h6 h7

/-- The images of the anchors are distinct. -/
def AncInj (R : UnitData k V) (anc : ℕ → ℕ → V) : Prop :=
  ∀ q < R.M, ∀ q' < R.M, ∀ a < k - 1, ∀ a' < k - 1, anc q a = anc q' a' → q = q' ∧ a = a'

lemma ancMap_injOn (hR : R.D.Valid ℓ) (hu : ∀ q, k - 1 ≤ R.u q) {anc : ℕ → ℕ → V}
    (hanc : AncInj R anc) : Set.InjOn (ancMap R anc) (ancSrc R : Set V) := by
  intro v hv v' hv' h
  rw [mem_coe, mem_ancSrc] at hv hv'
  obtain ⟨q, hq, a, ha, rfl⟩ := hv
  obtain ⟨q', hq', a', ha', rfl⟩ := hv'
  rw [ancMap_upos hR hu anc hq ha, ancMap_upos hR hu anc hq' ha'] at h
  obtain ⟨h1, h2⟩ := hanc q hq q' hq' a ha a' ha' h
  rw [h1, h2]

/-- The fillings of the row: the permutations of `V` which map every anchor to its image. -/
lemma mem_fills_row (hR : R.D.Valid ℓ) (hu : ∀ q, k - 1 ≤ R.u q) (anc : ℕ → ℕ → V)
    (φ : Equiv.Perm V) :
    φ ∈ fills (ancSrc R) (ancMap R anc) ↔ ∀ q < R.M, ∀ a < k - 1, φ (R.upos q a) = anc q a := by
  rw [mem_fills]
  constructor
  · intro h q hq a ha
    rw [h _ (mem_ancSrc.2 ⟨q, hq, a, ha, rfl⟩), ancMap_upos hR hu anc hq ha]
  · intro h v hv
    rw [mem_ancSrc] at hv
    obtain ⟨q, hq, a, ha, rfl⟩ := hv
    rw [h q hq a ha, ancMap_upos hR hu anc hq ha]

/-- The set of the images of the anchors. -/
lemma image_ancMap (hR : R.D.Valid ℓ) (hu : ∀ q, k - 1 ≤ R.u q) (anc : ℕ → ℕ → V) :
    (ancSrc R).image (ancMap R anc) =
      (range R.M).biUnion fun q => (range (k - 1)).image (anc q) := by
  unfold ancSrc
  rw [biUnion_image]
  apply biUnion_congr rfl
  intro q hq
  rw [mem_range] at hq
  rw [image_image]
  apply image_congr
  intro a ha
  exact ancMap_upos hR hu anc hq (mem_range.1 ha)

/-! ## Boundary windows -/

/-- The boundary window of type `τ` at the word of the unit `q`: for the type `L_j`, the window
which consists of the last `j` anchors of the block of the unit `q` and of the first `k - j`
letters of its word; for the type `R_j`, the window which consists of the last `k - j` letters
of this word and of the first `j` anchors of the next block. -/
noncomputable def bwin (R : UnitData k V) (q : ℕ) (τ : BType k) : Finset V :=
  if τ.1 then R.uwin q (R.D.ulen q - (k - τ.j)) else R.uwin q (k - 1 - τ.j)

/-- The anchors of a boundary window. -/
noncomputable def bwAnc (R : UnitData k V) (q : ℕ) (τ : BType k) : Finset V :=
  if τ.1 then (range τ.j).image (R.upos (R.D.next q))
  else (Ico (k - 1 - τ.j) (k - 1)).image (R.upos q)

/-- The letters of a boundary window. -/
noncomputable def bwLet (R : UnitData k V) (q : ℕ) (τ : BType k) : Finset V :=
  if τ.1 then (Ico (R.D.ulen q - (k - τ.j) - (k - 1)) (R.D.ulen q - (k - 1))).image (R.letterV q)
  else (range (k - τ.j)).image (R.letterV q)

/-- The images of the anchors of a boundary window. -/
def bwTgt (R : UnitData k V) (anc : ℕ → ℕ → V) (q : ℕ) (τ : BType k) : Finset V :=
  if τ.1 then (range τ.j).image (anc (R.D.next q)) else (Ico (k - 1 - τ.j) (k - 1)).image (anc q)

lemma le_ulen (hR : R.D.Valid ℓ) {c : ℕ} (hu : ∀ q, c ≤ R.u q) {q : ℕ} (hq : q < R.M) :
    c ≤ R.D.ulen q := by
  have h0 : R.D.u q = R.u q := rfl
  have := hu q
  have := Distr.u_le_ulen hR hq
  omega

lemma bwin_eq (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) {q : ℕ} (hq : q < R.M)
    (τ : BType k) : bwin R q τ = bwAnc R q τ ∪ bwLet R q τ := by
  have h1 := τ.one_le_j
  have h2 := τ.j_le
  have h3 := le_ulen hR hu hq
  unfold bwin bwAnc bwLet
  split_ifs with hτ
  · rw [uwin_right hR hq (by omega) (by omega) (by omega), union_comm]
    have h4 : R.D.ulen q - (k - τ.j) + k - R.D.ulen q = τ.j := by omega
    rw [h4]
    rfl
  · rw [uwin_left q (by omega : k - 1 - τ.j < k - 1)]
    have h4 : k - 1 - τ.j + 1 = k - τ.j := by omega
    rw [h4]
    rfl

lemma bwAnc_subset (hR : R.D.Valid ℓ) {q : ℕ} (hq : q < R.M) (τ : BType k) :
    bwAnc R q τ ⊆ ancSrc R := by
  have h1 := τ.one_le_j
  have h2 := τ.j_le
  intro v hv
  unfold bwAnc at hv
  rw [mem_ancSrc]
  split_ifs at hv with hτ
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
    rw [mem_range] at ha
    exact ⟨R.D.next q, Distr.next_lt hR hq, a, by omega, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
    rw [mem_Ico] at ha
    exact ⟨q, hq, a, ha.2, rfl⟩

lemma bwAnc_nonempty (τ : BType k) (q : ℕ) : (bwAnc R q τ).Nonempty := by
  have h1 := τ.one_le_j
  have h2 := τ.j_le
  unfold bwAnc
  split_ifs with hτ
  · exact ⟨_, mem_image.2 ⟨0, mem_range.2 (by omega), rfl⟩⟩
  · exact ⟨_, mem_image.2 ⟨k - 1 - τ.j, mem_Ico.2 ⟨le_rfl, by omega⟩, rfl⟩⟩

lemma mem_bwLet (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) {q : ℕ} (hq : q < R.M)
    (τ : BType k) {v : V} (hv : v ∈ bwLet R q τ) :
    ∃ p, k - 1 ≤ p ∧ p < R.D.ulen q ∧ R.upos q p = v := by
  have h1 := τ.one_le_j
  have h2 := τ.j_le
  have h3 := le_ulen hR hu hq
  unfold bwLet at hv
  split_ifs at hv with hτ
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
    rw [mem_Ico] at hp
    exact ⟨k - 1 + p, by omega, by omega, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
    rw [mem_range] at hp
    exact ⟨k - 1 + p, by omega, by omega, rfl⟩

lemma bwLet_disjoint (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) {q : ℕ} (hq : q < R.M)
    (τ : BType k) : Disjoint (bwLet R q τ) (ancSrc R) := by
  rw [disjoint_left]
  intro v hv hv'
  obtain ⟨p, hp1, hp2, rfl⟩ := mem_bwLet hR hu hq τ hv
  rw [upos_mem_ancSrc_iff hR (fun q => by have := hu q; omega) hq hp2] at hv'
  omega

lemma card_bwLet (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) {q : ℕ} (hq : q < R.M)
    (τ : BType k) : (bwLet R q τ).card = k - τ.j := by
  have h1 := τ.one_le_j
  have h2 := τ.j_le
  have h3 := le_ulen hR hu hq
  have hinj : ∀ p p', k - 1 + p < R.D.ulen q → k - 1 + p' < R.D.ulen q →
      R.letterV q p = R.letterV q p' → p = p' := by
    intro p p' hp hp' h
    have h4 := (upos_inj hR hq hq hp hp' h).2
    omega
  unfold bwLet
  split_ifs with hτ
  · rw [card_image_of_injOn, Nat.card_Ico]
    · omega
    · intro p hp p' hp' h
      rw [mem_coe, mem_Ico] at hp hp'
      exact hinj p p' (by omega) (by omega) h
  · rw [card_image_of_injOn, card_range]
    intro p hp p' hp' h
    rw [mem_coe, mem_range] at hp hp'
    exact hinj p p' (by omega) (by omega) h

lemma image_bwAnc (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (anc : ℕ → ℕ → V) {q : ℕ}
    (hq : q < R.M) (τ : BType k) : (bwAnc R q τ).image (ancMap R anc) = bwTgt R anc q τ := by
  have h1 := τ.one_le_j
  have h2 := τ.j_le
  have hu' : ∀ q, k - 1 ≤ R.u q := fun q => by have := hu q; omega
  unfold bwAnc bwTgt
  split_ifs with hτ
  · rw [image_image]
    apply image_congr
    intro a ha
    rw [mem_coe, mem_range] at ha
    exact ancMap_upos hR hu' anc (Distr.next_lt hR hq) (by omega)
  · rw [image_image]
    apply image_congr
    intro a ha
    rw [mem_coe, mem_Ico] at ha
    exact ancMap_upos hR hu' anc hq ha.2

/-- The position at which a boundary window begins. -/
def bpos (R : UnitData k V) (q : ℕ) (τ : BType k) : ℕ :=
  if τ.1 then R.D.ulen q - (k - τ.j) else k - 1 - τ.j

lemma bwin_eq_uwin (q : ℕ) (τ : BType k) : bwin R q τ = R.uwin q (bpos R q τ) := by
  unfold bwin bpos
  split_ifs <;> rfl

lemma bpos_lt (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) {q : ℕ} (hq : q < R.M)
    (τ : BType k) : bpos R q τ < R.D.ulen q := by
  have h1 := τ.one_le_j
  have h2 := τ.j_le
  have h3 := le_ulen hR hu hq
  unfold bpos
  split_ifs <;> omega

lemma bwin_mem_edges (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) {q : ℕ} (hq : q < R.M)
    (τ : BType k) : bwin R q τ ∈ R.F.edges := by
  rw [bwin_eq_uwin]
  exact uwin_mem_edges hR hq (bpos_lt hR hu hq τ)

lemma bpos_inj (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) {q : ℕ} (hq : q < R.M)
    {τ τ' : BType k} (h : bpos R q τ = bpos R q τ') : τ = τ' := by
  have h1 := τ.one_le_j
  have h2 := τ.j_le
  have h1' := τ'.one_le_j
  have h2' := τ'.j_le
  have h3 := le_ulen hR hu hq
  have hj : τ.j = (τ.2 : ℕ) + 1 := rfl
  have hj' : τ'.j = (τ'.2 : ℕ) + 1 := rfl
  unfold bpos at h
  split_ifs at h with hτ hτ' hτ'
  · exact Prod.ext (by rw [hτ, hτ']) (Fin.ext (by omega))
  · omega
  · omega
  · exact Prod.ext (by rw [Bool.eq_false_iff.2 hτ, Bool.eq_false_iff.2 hτ']) (Fin.ext (by omega))

lemma bwin_inj (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 0 < k) {q q' : ℕ}
    (hq : q < R.M) (hq' : q' < R.M) {τ τ' : BType k} (h : bwin R q τ = bwin R q' τ') :
    q = q' ∧ τ = τ' := by
  rw [bwin_eq_uwin, bwin_eq_uwin] at h
  obtain ⟨h1, h2⟩ := uwin_inj hR hk hq hq' (bpos_lt hR hu hq τ) (bpos_lt hR hu hq' τ') h
  subst h1
  exact ⟨rfl, bpos_inj hR hu hq h2⟩

/-- The boundary windows of the row. -/
noncomputable def bdEdges (R : UnitData k V) : Finset (Finset V) :=
  (range R.M ×ˢ (univ : Finset (BType k))).image fun p => bwin R p.1 p.2

lemma bwin_injOn (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 0 < k) :
    Set.InjOn (fun p : ℕ × BType k => bwin R p.1 p.2)
      ((range R.M ×ˢ (univ : Finset (BType k)) : Finset (ℕ × BType k)) : Set (ℕ × BType k)) := by
  rintro ⟨q, τ⟩ hp ⟨q', τ'⟩ hp' h
  rw [mem_coe, mem_product, mem_range] at hp hp'
  obtain ⟨h1, h2⟩ := bwin_inj hR hu hk hp.1 hp'.1 h
  exact Prod.ext h1 h2

/-- "A row with pool `g` has `2(k-1)m` windows with anchors, since every gap has `k-1` boundary
windows at each of its two ends". -/
lemma card_bdEdges (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 0 < k) :
    (bdEdges R).card = R.M * (2 * (k - 1)) := by
  unfold bdEdges
  rw [card_image_of_injOn (bwin_injOn hR hu hk), card_product, card_range, card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

lemma bdEdges_subset (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) :
    bdEdges R ⊆ R.F.edges := by
  intro w hw
  unfold bdEdges at hw
  obtain ⟨⟨q, τ⟩, hp, rfl⟩ := mem_image.1 hw
  rw [mem_product, mem_range] at hp
  exact bwin_mem_edges hR hu hp.1 τ

/-- "each of its other `n - 2(k-1)m` windows" contains no anchor. -/
theorem disjoint_ancSrc_of_notMem_bdEdges (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q)
    (hk : 0 < k) {w : Finset V} (hw : w ∈ R.F.edges) (hw' : w ∉ bdEdges R) :
    Disjoint w (ancSrc R) := by
  have hu' : ∀ q, k - 1 ≤ R.u q := fun q => by have := hu q; omega
  rcases mem_edges_cases hR hw with ⟨q, a, hq, ha, rfl⟩ | hfree
  · have h3 := le_ulen hR hu hq
    by_cases h1 : a < k - 1
    · exfalso
      apply hw'
      refine mem_image.2 ⟨(q, ((false, ⟨k - 2 - a, by omega⟩) : BType k)),
        mem_product.2 ⟨mem_range.2 hq, mem_univ _⟩, ?_⟩
      show R.uwin q (k - 1 - (k - 2 - a + 1)) = R.uwin q a
      congr 1
      omega
    · by_cases h2 : R.D.ulen q < a + k
      · exfalso
        apply hw'
        refine mem_image.2 ⟨(q, ((true, ⟨a + k - R.D.ulen q - 1, by omega⟩) : BType k)),
          mem_product.2 ⟨mem_range.2 hq, mem_univ _⟩, ?_⟩
        show R.uwin q (R.D.ulen q - (k - (a + k - R.D.ulen q - 1 + 1))) = R.uwin q a
        congr 1
        omega
      · rw [disjoint_left]
        intro v hv hv'
        unfold UnitData.uwin at hv
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
        rw [mem_range] at hi
        rw [upos_mem_ancSrc_iff hR hu' hq (by omega)] at hv'
        omega
  · exact freeEdge_disjoint_ancSrc hR hu' hfree

/-! ## Segments -/

/-- The segments of the row: the segment `⟨q, c⟩` consists of the letters
`2kc, …, 2kc + 2k - 1` of the word of the unit `q`, whose gap is not marked. -/
def segs (R : UnitData k V) : Finset (Σ _ : ℕ, ℕ) :=
  ((range R.M).filter fun q => ¬ R.D.IsLast q).sigma
    fun q => range ((R.u q - (k - 1)) / (2 * k))

/-- The `j`-th letter of a segment. -/
noncomputable def sgL (R : UnitData k V) (σ : Σ _ : ℕ, ℕ) (j : ℕ) : V :=
  R.letterV σ.1 (2 * k * σ.2 + j)

lemma mem_segs {σ : Σ _ : ℕ, ℕ} :
    σ ∈ segs R ↔ (σ.1 < R.M ∧ ¬ R.D.IsLast σ.1) ∧ σ.2 < (R.u σ.1 - (k - 1)) / (2 * k) := by
  unfold segs
  rw [mem_sigma, mem_filter, mem_range, mem_range]

lemma seg_spec (_ : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 0 < k) {σ : Σ _ : ℕ, ℕ}
    (hσ : σ ∈ segs R) :
    σ.1 < R.M ∧ ¬ R.D.IsLast σ.1 ∧ ∀ j < 2 * k, k - 1 + (2 * k * σ.2 + j) < R.D.ulen σ.1 := by
  rw [mem_segs] at hσ
  obtain ⟨⟨h1, h2⟩, h3⟩ := hσ
  refine ⟨h1, h2, ?_⟩
  intro j hj
  rw [Distr.ulen_of_not_last h2]
  have h4 : (σ.2 + 1) * (2 * k) ≤ R.u σ.1 - (k - 1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).1 h3
  have h5 : (σ.2 + 1) * (2 * k) = 2 * k * σ.2 + 2 * k := by ring
  have h6 := hu σ.1
  show k - 1 + (2 * k * σ.2 + j) < R.u σ.1
  omega

/-- The number of segments of the row. -/
lemma card_segs : (segs R).card =
    ∑ q ∈ (range R.M).filter (fun q => ¬ R.D.IsLast q), (R.u q - (k - 1)) / (2 * k) := by
  unfold segs
  rw [card_sigma]
  apply sum_congr rfl
  intro q _
  rw [card_range]

/-- "a word with `t ≥ 2k` letters has `⌊t/(2k)⌋ ≥ t/(4k)` segments." -/
lemma sum_letters_le_card_segs (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 0 < k) :
    ∑ q ∈ (range R.M).filter (fun q => ¬ R.D.IsLast q), (R.u q - (k - 1)) ≤
      4 * k * (segs R).card := by
  rw [card_segs, mul_sum]
  apply sum_le_sum
  intro q _
  have h1 := hu q
  have h2 := le_four_mul_div (by omega : 0 < 2 * k) (show 2 * k ≤ R.u q - (k - 1) by omega)
  have h3 : 2 * (2 * k) * ((R.u q - (k - 1)) / (2 * k)) =
      4 * k * ((R.u q - (k - 1)) / (2 * k)) := by ring
  omega

/-- The segments of a row form a system of segments in the sense of `Section6Bias.lean`. -/
theorem segSys (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 0 < k) :
    SegSys k (ancSrc R) (segs R) (sgL R) where
  inj := by
    intro σ hσ σ' hσ' j hj j' hj' h
    obtain ⟨hq, hl, hpos⟩ := seg_spec hR hu hk hσ
    obtain ⟨hq', hl', hpos'⟩ := seg_spec hR hu hk hσ'
    obtain ⟨h1, h2⟩ := upos_inj hR hq hq' (hpos j hj) (hpos' j' hj') h
    have h3 : 2 * k * σ.2 + j = 2 * k * σ'.2 + j' := by omega
    obtain ⟨h4, h5⟩ := seg_index_unique hj hj' h3
    exact ⟨Sigma.ext h1 (heq_of_eq h4), h5⟩
  notMem := by
    intro σ hσ j hj
    obtain ⟨hq, hl, hpos⟩ := seg_spec hR hu hk hσ
    show R.upos σ.1 (k - 1 + (2 * k * σ.2 + j)) ∉ ancSrc R
    rw [upos_mem_ancSrc_iff hR (fun q => by have := hu q; omega) hq (hpos j hj)]
    omega

/-- The window of the first `k` letters of a segment. -/
lemma fhS_sgL (σ : Σ _ : ℕ, ℕ) : fhS k (sgL R) σ = R.uwin σ.1 (k - 1 + 2 * k * σ.2) := by
  unfold fhS UnitData.uwin
  apply image_congr
  intro i _
  show R.upos σ.1 (k - 1 + (2 * k * σ.2 + i)) = R.upos σ.1 (k - 1 + 2 * k * σ.2 + i)
  rw [add_assoc]

/-- The window of the last `k` letters of a segment. -/
lemma lhS_sgL (σ : Σ _ : ℕ, ℕ) : lhS k (sgL R) σ = R.uwin σ.1 (k - 1 + 2 * k * σ.2 + k) := by
  unfold lhS UnitData.uwin
  ext v
  simp only [mem_image, mem_Ico, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j - k, by omega, ?_⟩
    show R.upos σ.1 (k - 1 + 2 * k * σ.2 + k + (j - k)) = R.upos σ.1 (k - 1 + (2 * k * σ.2 + j))
    congr 1
    omega
  · rintro ⟨i, hi, rfl⟩
    refine ⟨k + i, by omega, ?_⟩
    show R.upos σ.1 (k - 1 + (2 * k * σ.2 + (k + i))) = R.upos σ.1 (k - 1 + 2 * k * σ.2 + k + i)
    congr 1
    omega

lemma half_mem_edges (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 0 < k)
    {σ : Σ _ : ℕ, ℕ} (hσ : σ ∈ segs R) :
    fhS k (sgL R) σ ∈ R.F.edges ∧ lhS k (sgL R) σ ∈ R.F.edges := by
  obtain ⟨hq, hl, hpos⟩ := seg_spec hR hu hk hσ
  rw [fhS_sgL, lhS_sgL]
  have h1 := hpos 0 (by omega)
  have h2 := hpos k (by omega)
  exact ⟨uwin_mem_edges hR hq (by omega), uwin_mem_edges hR hq (by omega)⟩

/-- **"A window which contains exactly one of the two middle letters of a segment consists of
the first `k` or of the last `k` letters of this segment."** -/
theorem edge_inv (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 0 < k) {w : Finset V}
    (hw : w ∈ R.F.edges) {σ : Σ _ : ℕ, ℕ} (hσ : σ ∈ segs R) (h1 : w ≠ fhS k (sgL R) σ)
    (h2 : w ≠ lhS k (sgL R) σ) : (sgL R σ (k - 1) ∈ w ↔ sgL R σ k ∈ w) := by
  have hu' : ∀ q, k - 1 ≤ R.u q := fun q => by have := hu q; omega
  obtain ⟨hq, hl, hpos⟩ := seg_spec hR hu hk hσ
  have hPa := hpos (k - 1) (by omega)
  have hPb := hpos k (by omega)
  rw [fhS_sgL] at h1
  rw [lhS_sgL] at h2
  rcases mem_edges_cases hR hw with ⟨q', a', hq', ha', rfl⟩ | hfree
  · show R.upos σ.1 (k - 1 + (2 * k * σ.2 + (k - 1))) ∈ R.uwin q' a' ↔
      R.upos σ.1 (k - 1 + (2 * k * σ.2 + k)) ∈ R.uwin q' a'
    rw [upos_mem_uwin hR hu' hq' ha' hq hPa, upos_mem_uwin hR hu' hq' ha' hq hPb]
    by_cases hqq : σ.1 = q'
    · have h3 : a' ≠ k - 1 + 2 * k * σ.2 := by
        intro h
        apply h1
        rw [h, hqq]
      have h4 : a' ≠ k - 1 + 2 * k * σ.2 + k := by
        intro h
        apply h2
        rw [h, hqq]
      constructor
      · rintro (⟨-, h5, h6⟩ | ⟨-, h5⟩)
        · exact Or.inl ⟨hqq, by omega, by omega⟩
        · omega
      · rintro (⟨-, h5, h6⟩ | ⟨-, h5⟩)
        · exact Or.inl ⟨hqq, by omega, by omega⟩
        · omega
    · constructor
      · rintro (⟨h5, -⟩ | ⟨-, h5⟩)
        · exact absurd h5 hqq
        · omega
      · rintro (⟨h5, -⟩ | ⟨-, h5⟩)
        · exact absurd h5 hqq
        · omega
  · exact ⟨fun h => absurd h (upos_notMem_freeEdge hR hq hPa hfree),
      fun h => absurd h (upos_notMem_freeEdge hR hq hPb hfree)⟩

/-- The half windows of the segments contain no anchors. -/
lemma half_disjoint_ancSrc (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 0 < k)
    {σ : Σ _ : ℕ, ℕ} (hσ : σ ∈ segs R) :
    Disjoint (fhS k (sgL R) σ) (ancSrc R) ∧ Disjoint (lhS k (sgL R) σ) (ancSrc R) := by
  have hsys := segSys hR hu hk
  constructor
  · rw [disjoint_left]
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
    rw [mem_range] at hj
    exact hsys.notMem σ hσ j (by omega)
  · rw [disjoint_left]
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
    rw [mem_Ico] at hj
    exact hsys.notMem σ hσ j hj.2

/-- "the … boundary windows are unchanged, since none contains a middle letter." -/
theorem bwin_inv (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 0 < k) {q : ℕ}
    (hq : q < R.M) (τ : BType k) {σ : Σ _ : ℕ, ℕ} (hσ : σ ∈ segs R) :
    (sgL R σ (k - 1) ∈ bwin R q τ ↔ sgL R σ k ∈ bwin R q τ) := by
  obtain ⟨v, hv⟩ := bwAnc_nonempty (R := R) τ q
  have hv1 : v ∈ bwin R q τ := by
    rw [bwin_eq hR hu hq]
    exact mem_union_left _ hv
  have hv2 : v ∈ ancSrc R := bwAnc_subset hR hq τ hv
  obtain ⟨hd1, hd2⟩ := half_disjoint_ancSrc hR hu hk hσ
  apply edge_inv hR hu hk (bwin_mem_edges hR hu hq τ) hσ
  · intro h
    rw [h] at hv1
    exact disjoint_left.1 hd1 hv1 hv2
  · intro h
    rw [h] at hv1
    exact disjoint_left.1 hd2 hv1 hv2

/-! ## The exceptional pieces -/

/-- The exceptional pieces are the words in the marked gaps and the remaining cycles without
units: a vertex of a unit belongs to an exceptional piece if and only if it is a letter of the
word of a unit whose gap is marked. -/
lemma upos_mem_excVerts_iff (hR : R.D.Valid ℓ) {q a : ℕ} (hq : q < R.M)
    (ha : a < R.D.ulen q) : R.upos q a ∈ R.excVerts ↔ R.D.IsLast q ∧ k - 1 ≤ a := by
  unfold excVerts
  rw [mem_union, mem_biUnion, mem_biUnion]
  constructor
  · rintro (⟨q', hq', hv⟩ | ⟨ρ, hρ, hv⟩)
    · rw [mem_filter, mem_range] at hq'
      obtain ⟨a', ha', h⟩ := mem_image.1 hv
      rw [mem_Ico] at ha'
      obtain ⟨h1, h2⟩ := upos_inj hR hq'.1 hq ha'.2 ha h
      subst h1
      exact ⟨hq'.2, by omega⟩
    · rw [mem_filter] at hρ
      obtain ⟨p, hp, h⟩ := mem_image.1 hv
      rw [mem_range] at hp
      exact absurd h.symm (upos_ne_vert hR hq ha hρ.2.2 hp)
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨q, mem_filter.2 ⟨mem_range.2 hq, h1⟩, mem_image.2 ⟨a, mem_Ico.2 ⟨h2, ha⟩, rfl⟩⟩

/-- The number of vertices of the exceptional pieces. -/
theorem card_excVerts (hR : R.D.Valid ℓ) :
    R.excVerts.card =
      ∑ q ∈ (range R.M).filter (fun q => R.D.IsLast q), (R.D.ulen q - (k - 1)) +
        ∑ ρ ∈ univ.filter (fun ρ : Fin R.F.numCycles =>
          ρ ∉ R.SA ∧ R.D.start ρ = R.D.start (ρ + 1)), R.F.len ρ := by
  have hA : (((range R.M).filter fun q => R.D.IsLast q).biUnion fun q =>
      (Ico (k - 1) (R.D.ulen q)).image (R.upos q)).card =
      ∑ q ∈ (range R.M).filter (fun q => R.D.IsLast q), (R.D.ulen q - (k - 1)) := by
    rw [card_biUnion]
    · apply sum_congr rfl
      intro q hq
      rw [mem_filter, mem_range] at hq
      rw [card_image_of_injOn, Nat.card_Ico]
      intro a ha a' ha' h
      rw [mem_coe, mem_Ico] at ha ha'
      exact (upos_inj hR hq.1 hq.1 ha.2 ha'.2 h).2
    · intro q hq q' hq' hne
      rw [mem_coe, mem_filter, mem_range] at hq hq'
      have hq1 : q < R.M := hq.1
      have hq1' : q' < R.M := hq'.1
      simp only [Function.onFun]
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
      obtain ⟨a', ha', h⟩ := mem_image.1 hv'
      rw [mem_Ico] at ha ha'
      exact hne (upos_inj hR hq1' hq1 ha'.2 ha.2 h).1.symm
  have hB : ((univ.filter fun ρ : Fin R.F.numCycles =>
      ρ ∉ R.SA ∧ R.D.start ρ = R.D.start (ρ + 1)).biUnion fun ρ =>
        (range (R.F.len ρ)).image (vert R.F ρ)).card =
      ∑ ρ ∈ univ.filter (fun ρ : Fin R.F.numCycles =>
        ρ ∉ R.SA ∧ R.D.start ρ = R.D.start (ρ + 1)), R.F.len ρ := by
    rw [card_biUnion]
    · apply sum_congr rfl
      intro ρ _
      rw [card_image_of_injOn, card_range]
      intro p hp p' hp' h
      rw [mem_coe, mem_range] at hp hp'
      exact (vert_inj R.F hp hp' h).2
    · intro ρ _ ρ' _ hne
      simp only [Function.onFun]
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      obtain ⟨p', hp', h⟩ := mem_image.1 hv'
      rw [mem_range] at hp hp'
      exact hne (vert_inj R.F hp' hp h).1.symm
  have hAB : Disjoint (((range R.M).filter fun q => R.D.IsLast q).biUnion fun q =>
      (Ico (k - 1) (R.D.ulen q)).image (R.upos q))
      ((univ.filter fun ρ : Fin R.F.numCycles =>
        ρ ∉ R.SA ∧ R.D.start ρ = R.D.start (ρ + 1)).biUnion fun ρ =>
          (range (R.F.len ρ)).image (vert R.F ρ)) := by
    rw [disjoint_left]
    intro v hv hv'
    rw [mem_biUnion] at hv hv'
    obtain ⟨q, hq, hv⟩ := hv
    obtain ⟨ρ, hρ, hv'⟩ := hv'
    rw [mem_filter, mem_range] at hq
    rw [mem_filter] at hρ
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
    obtain ⟨p, hp, h⟩ := mem_image.1 hv'
    rw [mem_Ico] at ha
    rw [mem_range] at hp
    exact upos_ne_vert hR hq.1 ha.2 hρ.2.2 hp h.symm
  unfold excVerts
  rw [card_union_of_disjoint hAB, hA, hB]

/-- "The remaining cycles of a reserved row `i` have `h_i` vertices, of which `(k-1)m` are
anchors and `o(n)` belong to exceptional pieces", and the others "are … letters of words in gaps
which are not marked". -/
theorem sum_letters_add (hR : R.D.Valid ℓ) (hu : ∀ q, k - 1 ≤ R.u q) :
    ∑ q ∈ (range R.M).filter (fun q => ¬ R.D.IsLast q), (R.u q - (k - 1)) + (k - 1) * R.M +
        R.excVerts.card =
      ∑ ρ ∈ univ.filter (fun ρ : Fin R.F.numCycles => ρ ∉ R.SA), R.F.len ρ := by
  rw [card_excVerts hR]
  have h2 := Distr.sum_ulen hR
  have h3 : ∑ i ∈ range R.D.N, R.D.cap i =
      ∑ ρ ∈ univ.filter (fun ρ : Fin R.F.numCycles => ρ ∉ R.SA), R.F.len ρ := R.sum_cap
  have h4 : ∑ i ∈ (range R.D.N).filter (fun i => R.D.start i = R.D.start (i + 1)), R.D.cap i =
      ∑ ρ ∈ univ.filter (fun ρ : Fin R.F.numCycles =>
        ρ ∉ R.SA ∧ R.D.start ρ = R.D.start (ρ + 1)), R.F.len ρ := R.sum_cap_free
  have h5 : ∑ q ∈ range R.D.M, R.D.ulen q =
      ∑ q ∈ (range R.M).filter (fun q => ¬ R.D.IsLast q), (R.u q - (k - 1)) +
        ∑ q ∈ (range R.M).filter (fun q => R.D.IsLast q), (R.D.ulen q - (k - 1)) +
          (k - 1) * R.M := by
    have h6 : ∀ q ∈ range R.M, R.D.ulen q =
        (if ¬ R.D.IsLast q then R.u q - (k - 1) else 0) +
          (if R.D.IsLast q then R.D.ulen q - (k - 1) else 0) + (k - 1) := by
      intro q hq
      rw [mem_range] at hq
      have h7 := Distr.u_le_ulen hR hq
      have h8 := hu q
      have h9 : R.D.u q = R.u q := rfl
      by_cases hl : R.D.IsLast q
      · rw [ite_eq_right (not_not.2 hl), ite_eq_left hl]
        omega
      · rw [ite_eq_left hl, ite_eq_right hl, Distr.ulen_of_not_last hl]
        omega
    have h10 : ∑ q ∈ range R.D.M, R.D.ulen q = ∑ q ∈ range R.M, R.D.ulen q := rfl
    rw [h10, sum_congr rfl h6, sum_add_distrib, sum_add_distrib, sum_filter, sum_filter,
      sum_const, card_range, smul_eq_mul, mul_comm]
  omega

/-- "A window is *exceptional* if it contains a vertex of an exceptional piece." -/
noncomputable def excWins (R : UnitData k V) : Finset (Finset V) :=
  R.F.edges.filter fun w => ¬ Disjoint w R.excVerts

/-- A row has at most `k` times as many exceptional windows as its exceptional pieces have
vertices ("A row has `o(n)` exceptional windows"). -/
lemma card_excWins_le (hk : 0 < k) : (excWins R).card ≤ k * R.excVerts.card := by
  have h1 : excWins R ⊆ R.excVerts.biUnion fun v => R.F.edges.filter fun w => {v} ⊆ w := by
    intro w hw
    unfold excWins at hw
    rw [mem_filter, not_disjoint_iff] at hw
    obtain ⟨hw1, v, hv1, hv2⟩ := hw
    exact mem_biUnion.2 ⟨v, hv2, mem_filter.2 ⟨hw1, singleton_subset_iff.2 hv1⟩⟩
  refine le_trans (card_le_card h1) (le_trans card_biUnion_le ?_)
  have h2 : ∀ v ∈ R.excVerts, (R.F.edges.filter fun w => {v} ⊆ w).card = k := by
    intro v _
    exact R.F.degree_edges_singleton hk v
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

/-- "the exceptional windows … are unchanged, since none contains a middle letter." -/
theorem excWin_inv (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 0 < k)
    {w : Finset V} (hw : w ∈ excWins R) {σ : Σ _ : ℕ, ℕ} (hσ : σ ∈ segs R) :
    (sgL R σ (k - 1) ∈ w ↔ sgL R σ k ∈ w) := by
  unfold excWins at hw
  rw [mem_filter, not_disjoint_iff] at hw
  obtain ⟨hw1, v, hv1, hv2⟩ := hw
  obtain ⟨hq, hl, hpos⟩ := seg_spec hR hu hk hσ
  -- the letters of a segment do not belong to exceptional pieces
  have hletters : ∀ j < 2 * k, sgL R σ j ∉ R.excVerts := by
    intro j hj h
    have h1 : R.upos σ.1 (k - 1 + (2 * k * σ.2 + j)) ∈ R.excVerts := h
    rw [upos_mem_excVerts_iff hR hq (hpos j hj)] at h1
    exact hl h1.1
  apply edge_inv hR hu hk hw1 hσ
  · intro h
    rw [h] at hv1
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hv1
    rw [mem_range] at hj
    exact hletters j (by omega) hv2
  · intro h
    rw [h] at hv1
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hv1
    rw [mem_Ico] at hj
    exact hletters j hj.2 hv2

/-- A boundary window can only be exceptional if the gap of its word is marked. -/
lemma isLast_of_bwin_exc (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) {q : ℕ}
    (hq : q < R.M) (τ : BType k) (h : ¬ Disjoint (bwin R q τ) R.excVerts) : R.D.IsLast q := by
  have hu' : ∀ q, k - 1 ≤ R.u q := fun q => by have := hu q; omega
  rw [not_disjoint_iff] at h
  obtain ⟨v, hv1, hv2⟩ := h
  rw [bwin_eq hR hu hq, mem_union] at hv1
  rcases hv1 with hv1 | hv1
  · have h1 := bwAnc_subset hR hq τ hv1
    rw [mem_ancSrc] at h1
    obtain ⟨q', hq', a, ha, rfl⟩ := h1
    rw [upos_mem_excVerts_iff hR hq' (lt_ulen_of_lt hR hu' hq' ha)] at hv2
    omega
  · obtain ⟨p, hp1, hp2, rfl⟩ := mem_bwLet hR hu hq τ hv1
    rw [upos_mem_excVerts_iff hR hq hp2] at hv2
    exact hv2.1

/-! ## Words -/

/-- The segments of the word of the unit `q`. -/
def wordSegs (R : UnitData k V) (q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range ((R.u q - (k - 1)) / (2 * k))).image fun c => (⟨q, c⟩ : Σ _ : ℕ, ℕ)

/-- The position in a word with `t` letters of the `j`-th letter of a segment. -/
def wordIdx (k : ℕ) {t : ℕ} (ht : 0 < t) (σ : Σ _ : ℕ, ℕ) (j : Fin (2 * k)) : Fin t :=
  if h : 2 * k * σ.2 + j < t then ⟨2 * k * σ.2 + j, h⟩ else ⟨0, ht⟩

lemma card_wordSegs (q : ℕ) : (wordSegs R q).card = (R.u q - (k - 1)) / (2 * k) := by
  unfold wordSegs
  rw [card_image_of_injective, card_range]
  intro c c' h
  exact eq_of_heq (Sigma.mk.inj_iff.1 h).2

/-- **The distribution of the word of an unmarked gap in the biased filling**: a sequence `y` of
`t` distinct vertices which are not images of anchors is the word in the gap with the
probability `(s-t)!/s!` of the uniform filling, multiplied by the factor `1 + ε_T` for each
segment of the word. -/
theorem sum_bias_word_row (hR : R.D.Valid ℓ) (hu : ∀ q, 3 * k - 1 ≤ R.u q) (hk : 0 < k)
    {anc : ℕ → ℕ → V} (hanc : AncInj R anc) {ε : (Fin (2 * k) → V) → ℝ}
    (hε : ∀ T, ε (tau T) = - ε T) {q : ℕ} (hq : q < R.M) (hl : ¬ R.D.IsLast q)
    (ht : 0 < R.u q - (k - 1)) (y : Fin (R.u q - (k - 1)) → V) (hy : Function.Injective y)
    (hyA : ∀ p, y p ∉ (ancSrc R).image (ancMap R anc)) :
    ∑ φ ∈ fills (ancSrc R) (ancMap R anc),
        (if ∀ p : Fin (R.u q - (k - 1)), φ (R.letterV q p) = y p then (1 : ℝ) else 0) *
          biasW k ε (segs R) (sgL R) φ =
      ((Fintype.card V - (ancSrc R).card - (R.u q - (k - 1))).factorial : ℝ) *
        ∏ σ ∈ wordSegs R q, (1 + ε (fun j => y (wordIdx k ht σ j))) := by
  have hu' : ∀ q, k - 1 ≤ R.u q := fun q => by have := hu q; omega
  have hsys := segSys hR hu hk
  have hulen : R.D.ulen q = R.u q := Distr.ulen_of_not_last hl
  have huq := hu q
  have hpos : ∀ p : Fin (R.u q - (k - 1)), k - 1 + (p : ℕ) < R.D.ulen q := by
    intro p
    have := p.2
    omega
  have hsub : wordSegs R q ⊆ segs R := by
    intro σ hσ
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hσ
    rw [mem_range] at hc
    exact mem_segs.2 ⟨⟨hq, hl⟩, hc⟩
  apply sum_bias_word hsys hk hε (ancMap_injOn hR hu' hanc)
    (fun p : Fin (R.u q - (k - 1)) => R.letterV q p) ?_ ?_ (wordSegs R q) hsub
    (wordIdx k ht) ?_ ?_ y hy ?_
  · intro p p' h
    have h1 := (upos_inj hR hq hq (hpos p) (hpos p') h).2
    exact Fin.ext (by omega)
  · intro p
    show R.upos q (k - 1 + p) ∉ ancSrc R
    rw [upos_mem_ancSrc_iff hR hu' hq (hpos p)]
    omega
  · intro σ hσ j
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hσ
    rw [mem_range] at hc
    have h4 : (c + 1) * (2 * k) ≤ R.u q - (k - 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).1 hc
    have h5 : (c + 1) * (2 * k) = 2 * k * c + 2 * k := by ring
    have hj := j.2
    have h6 : 2 * k * c + (j : ℕ) < R.u q - (k - 1) := by omega
    unfold wordIdx
    rw [dite_eq_left h6]
    rfl
  · intro σ hσ hσ' p
    obtain ⟨hq', hl', hpos'⟩ := seg_spec hR hu hk hσ
    have hne : σ.1 ≠ q := by
      intro h
      apply hσ'
      rw [mem_segs] at hσ
      refine mem_image.2 ⟨σ.2, mem_range.2 ?_, ?_⟩
      · rw [← h]
        exact hσ.2
      · rw [← h]
    constructor
    · intro h
      exact hne (upos_inj hR hq' hq (hpos' (k - 1) (by omega)) (hpos p) h).1
    · intro h
      exact hne (upos_inj hR hq' hq (hpos' k (by omega)) (hpos p) h).1
  · intro p a ha h
    exact hyA p (h ▸ mem_image_of_mem _ ha)

end UnitData

end TCF.Section5
