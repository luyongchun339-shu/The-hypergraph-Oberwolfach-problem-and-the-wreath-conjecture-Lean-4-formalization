/-
Formalization of

  L. Fan and Y. Lu, *Decomposing complete hypergraphs into tight cycle factors*.

File `Section4Assembly.lean`: Section 4 of the paper, "Proof of Lemma 3.1" — the last
paragraph of the proof.

"Lemma 2.2 now yields a decomposition of the host into the template.  By the edges of colour
`X`, the placements with a given row `r` are copies of `C^{(k)}_b` on pairwise disjoint subsets
of `I(r)` whose union is `I(r)`.  They serve as the `u/b` reserved cycles of row `r`, and,
together with the copy of `F'_r` on `V ∖ I(r)`, they form a copy of the factor of row `r`.  By
the edges of colour `P`, these copies use every member of `(R ∩ H) ∪ L` exactly once.  Together
with the packings found above, this is a decomposition of `H` into `F_1, …, F_M`, which proves
Lemma 3.1."

* `IsPartialCopy k b u F I P`: `P` is a copy, on the vertex set `V ∖ I`, of the factor `F'`
  which consists of the cycles of `F` other than `u/b` reserved cycles of length `b`.
* `cyclesOf 𝒟 r`: the cyclic orders of the placements with row `r` of a decomposition `𝒟` of
  the host.
* `isCopy_union_cycles`: the reserved cycles and the copy of `F'` form a copy of `F`.
* `hasFactorDecomposition_of_design`: the decomposition of `H` into the factors.
-/
module

public import TightCycleFactors.Section4Design
public import TightCycleFactors.Section8c

@[expose] public section

set_option linter.unusedSectionVars false

open Finset

namespace TCF.Section4

open Design

variable {V : Type*} [DecidableEq V] {k b m : ℕ} [NeZero b]

/-! ## Cyclic orders -/

lemma cycEdges_comp {W : Type*} [DecidableEq W] {t : ℕ} (g : W → V) (c : ZMod t → W) :
    cycEdges k (fun y => g (c y)) = (cycEdges k c).image (Finset.image g) := by
  unfold cycEdges
  rw [image_image]
  apply image_congr
  intro x _
  exact cycWindow_comp g c _

lemma cycWindow_comp_ringEquiv {t t' : ℕ} (e : ZMod t ≃+* ZMod t') (c : ZMod t' → V)
    (z : ZMod t) : cycWindow k (fun x => c (e x)) z = cycWindow k c (e z) := by
  unfold cycWindow
  apply image_congr
  intro j _
  simp only [map_add, map_natCast]

lemma cycEdges_comp_ringEquiv {t t' : ℕ} [NeZero t] [NeZero t'] (e : ZMod t ≃+* ZMod t')
    (c : ZMod t' → V) : cycEdges k (fun x => c (e x)) = cycEdges k c := by
  rw [cycEdges_eq_image_univ, cycEdges_eq_image_univ]
  ext w
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨e z, (cycWindow_comp_ringEquiv e c z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨e.symm z, by rw [cycWindow_comp_ringEquiv, RingEquiv.apply_symm_apply]⟩

/-! ## The copy of `F'_r` -/

/-- `P` is a copy, on the vertex set `V ∖ I`, of the factor `F'` "which consists of the other
cycles" of `F` when `u/b` cycles of length `b` of `F` are reserved.

Here `Res` is the set of the reserved cycles, and `ψ` maps the vertices of the other cycles
injectively to vertices outside `I`. -/
def IsPartialCopy (k b u : ℕ) (F : TightCycleFactor k V) (I : Finset V)
    (P : Finset (Finset V)) : Prop :=
  ∃ Res : Finset (Fin F.numCycles), Res.card * b = u ∧ (∀ ρ ∈ Res, F.len ρ = b) ∧
    ∃ ψ : V → V, Set.InjOn ψ {v | F.cycleIndex v ∉ Res} ∧
      (∀ v, F.cycleIndex v ∉ Res → ψ v ∉ I) ∧
      P = (Resᶜ.biUnion fun ρ => cycEdges k (F.cyc ρ)).image (Finset.image ψ)

/-- "They serve as the `u/b` reserved cycles of row `r`, and, together with the copy of `F'_r`
on `V ∖ I(r)`, they form a copy of the factor of row `r`."

Here `𝒞` is a set of cyclic orders of `b` distinct vertices each, on pairwise disjoint subsets
of `I` whose union is `I`. -/
theorem isCopy_union_cycles [Fintype V] {u : ℕ} (F : TightCycleFactor k V) (I : Finset V)
    (hI : I.card = u) (P : Finset (Finset V)) (hP : IsPartialCopy k b u F I P)
    (𝒞 : Finset (ZMod b → V)) (h1 : ∀ c ∈ 𝒞, Function.Injective c)
    (h2 : ∀ c ∈ 𝒞, ∀ y, c y ∈ I)
    (h3 : ∀ c ∈ 𝒞, ∀ c' ∈ 𝒞, ∀ y y', c y = c' y' → c = c')
    (h4 : ∀ v ∈ I, ∃ c ∈ 𝒞, ∃ y, c y = v) :
    IsCopy (P ∪ 𝒞.biUnion fun c => cycEdges k c) F.edges := by
  classical
  obtain ⟨Res, hRes, hlen, ψ, hψinj, hψI, rfl⟩ := hP
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  -- there are `u/b` cycles in `𝒞`
  have hcard : 𝒞.card * b = u := by
    have hIeq : I = 𝒞.biUnion fun c => univ.image c := by
      ext v
      rw [mem_biUnion]
      constructor
      · intro hv
        obtain ⟨c, hc, y, rfl⟩ := h4 v hv
        exact ⟨c, hc, mem_image_of_mem _ (mem_univ y)⟩
      · rintro ⟨c, hc, hv⟩
        obtain ⟨y, -, rfl⟩ := mem_image.1 hv
        exact h2 c hc y
    rw [← hI, hIeq, card_biUnion]
    · rw [sum_congr rfl (fun c hc => by
        rw [card_image_of_injective _ (h1 c hc), card_univ, ZMod.card]), sum_const, smul_eq_mul]
    · intro c hc c' hc' hcc'
      rw [Function.onFun, disjoint_left]
      intro v hv hv'
      obtain ⟨y, -, rfl⟩ := mem_image.1 hv
      obtain ⟨y', -, hy'⟩ := mem_image.1 hv'
      exact hcc' (h3 c hc c' hc' y y' hy'.symm)
  have hRC : Res.card = 𝒞.card := Nat.eq_of_mul_eq_mul_right hb (hRes.trans hcard.symm)
  -- the reserved cycles are mapped to the cycles of `𝒞`
  let g : {ρ // ρ ∈ Res} ≃ {c // c ∈ 𝒞} := Finset.equivOfCardEq hRC
  let φ' : ((ρ : Fin F.numCycles) × ZMod (F.len ρ)) → V := fun p =>
    if h : p.1 ∈ Res then (g ⟨p.1, h⟩ : ZMod b → V) (ZMod.ringEquivCongr (hlen p.1 h) p.2)
    else ψ (F.cyc p.1 p.2)
  have hφ'1 : ∀ (ρ : Fin F.numCycles) (x : ZMod (F.len ρ)) (h : ρ ∈ Res),
      φ' ⟨ρ, x⟩ = (g ⟨ρ, h⟩ : ZMod b → V) (ZMod.ringEquivCongr (hlen ρ h) x) := by
    intro ρ x h
    simp only [φ', h, ↓reduceDIte]
  have hφ'2 : ∀ (ρ : Fin F.numCycles) (x : ZMod (F.len ρ)), ρ ∉ Res →
      φ' ⟨ρ, x⟩ = ψ (F.cyc ρ x) := by
    intro ρ x h
    simp only [φ', h, ↓reduceDIte]
  have hφ'inj : Function.Injective φ' := by
    rintro ⟨ρ, x⟩ ⟨ρ', x'⟩ h
    by_cases hρ : ρ ∈ Res <;> by_cases hρ' : ρ' ∈ Res
    · rw [hφ'1 ρ x hρ, hφ'1 ρ' x' hρ'] at h
      have hg : (g ⟨ρ, hρ⟩ : ZMod b → V) = g ⟨ρ', hρ'⟩ :=
        h3 _ (g ⟨ρ, hρ⟩).2 _ (g ⟨ρ', hρ'⟩).2 _ _ h
      have hρρ' : ρ = ρ' := congrArg Subtype.val (g.injective (Subtype.ext hg))
      subst hρρ'
      have hx := h1 _ (g ⟨ρ, hρ⟩).2 h
      rw [(ZMod.ringEquivCongr (hlen ρ hρ)).injective hx]
    · exfalso
      rw [hφ'1 ρ x hρ, hφ'2 ρ' x' hρ'] at h
      have ha := h2 _ (g ⟨ρ, hρ⟩).2 ((ZMod.ringEquivCongr (hlen ρ hρ)) x)
      rw [h] at ha
      exact hψI _ (by rw [F.cycleIndex_cyc]; exact hρ') ha
    · exfalso
      rw [hφ'2 ρ x hρ, hφ'1 ρ' x' hρ'] at h
      have ha := h2 _ (g ⟨ρ', hρ'⟩).2 ((ZMod.ringEquivCongr (hlen ρ' hρ')) x')
      rw [← h] at ha
      exact hψI _ (by rw [F.cycleIndex_cyc]; exact hρ) ha
    · rw [hφ'2 ρ x hρ, hφ'2 ρ' x' hρ'] at h
      have h5 : F.cyc ρ x = F.cyc ρ' x' :=
        hψinj (by show F.cycleIndex _ ∉ Res; rw [F.cycleIndex_cyc]; exact hρ)
          (by show F.cycleIndex _ ∉ Res; rw [F.cycleIndex_cyc]; exact hρ') h
      exact F.cyc_inj h5
  let Φ : V ≃ V := Equiv.ofBijective (fun v => φ' (F.vertexEquiv.symm v))
    ((hφ'inj.comp F.vertexEquiv.symm.injective).bijective_of_finite)
  have hΦ : ∀ (ρ : Fin F.numCycles) (x : ZMod (F.len ρ)), Φ (F.cyc ρ x) = φ' ⟨ρ, x⟩ := by
    intro ρ x
    show φ' (F.vertexEquiv.symm (F.cyc ρ x)) = φ' ⟨ρ, x⟩
    congr 1
    rw [Equiv.symm_apply_eq]
    rfl
  -- the images of the cycles of `F`
  have hkey1 : ∀ (ρ : Fin F.numCycles) (h : ρ ∈ Res),
      (cycEdges k (F.cyc ρ)).image (Finset.map Φ.toEmbedding) =
        cycEdges k (g ⟨ρ, h⟩ : ZMod b → V) := by
    intro ρ h
    rw [← cycEdges_map Φ k (F.cyc ρ)]
    have hfun : (fun y => Φ (F.cyc ρ y)) =
        fun y => (g ⟨ρ, h⟩ : ZMod b → V) (ZMod.ringEquivCongr (hlen ρ h) y) := by
      funext y
      rw [hΦ, hφ'1 ρ y h]
    rw [hfun]
    have : NeZero (F.len ρ) := F.instNeZeroLen ρ
    exact cycEdges_comp_ringEquiv (ZMod.ringEquivCongr (hlen ρ h)) _
  have hkey2 : ∀ ρ : Fin F.numCycles, ρ ∉ Res →
      (cycEdges k (F.cyc ρ)).image (Finset.map Φ.toEmbedding) =
        (cycEdges k (F.cyc ρ)).image (Finset.image ψ) := by
    intro ρ h
    rw [← cycEdges_map Φ k (F.cyc ρ), ← cycEdges_comp ψ (F.cyc ρ)]
    congr 1
    funext y
    rw [hΦ, hφ'2 ρ y h]
  refine ⟨Φ, ?_⟩
  ext e
  rw [mem_union, mem_image, mem_biUnion, mem_image]
  constructor
  · rintro (⟨e₀, he₀, rfl⟩ | ⟨c, hc, hec⟩)
    · -- an edge of the copy of `F'`
      obtain ⟨ρ, hρ, he₀ρ⟩ := mem_biUnion.1 he₀
      rw [mem_compl] at hρ
      have h5 : Finset.image ψ e₀ ∈ (cycEdges k (F.cyc ρ)).image (Finset.map Φ.toEmbedding) := by
        rw [hkey2 ρ hρ]
        exact mem_image_of_mem _ he₀ρ
      obtain ⟨e₁, he₁, he₁e⟩ := mem_image.1 h5
      exact ⟨e₁, F.mem_edges.2 (by
        obtain ⟨x, hx⟩ := mem_cycEdges.1 he₁
        exact ⟨ρ, x, hx⟩), he₁e⟩
    · -- an edge of one of the reserved cycles
      obtain ⟨⟨ρ, hρ⟩, hgρ⟩ := g.surjective ⟨c, hc⟩
      have h5 : e ∈ (cycEdges k (F.cyc ρ)).image (Finset.map Φ.toEmbedding) := by
        rw [hkey1 ρ hρ, hgρ]
        exact hec
      obtain ⟨e₁, he₁, he₁e⟩ := mem_image.1 h5
      exact ⟨e₁, F.mem_edges.2 (by
        obtain ⟨x, hx⟩ := mem_cycEdges.1 he₁
        exact ⟨ρ, x, hx⟩), he₁e⟩
  · rintro ⟨e₁, he₁, rfl⟩
    obtain ⟨ρ, x, hx⟩ := F.mem_edges.1 he₁
    have h5 : Finset.map Φ.toEmbedding e₁ ∈
        (cycEdges k (F.cyc ρ)).image (Finset.map Φ.toEmbedding) :=
      mem_image_of_mem _ (mem_cycEdges.2 ⟨x, hx⟩)
    by_cases hρ : ρ ∈ Res
    · right
      rw [hkey1 ρ hρ] at h5
      exact ⟨_, (g ⟨ρ, hρ⟩).2, h5⟩
    · left
      rw [hkey2 ρ hρ] at h5
      obtain ⟨e₀, he₀, he₀e⟩ := mem_image.1 h5
      exact ⟨e₀, mem_biUnion.2 ⟨ρ, mem_compl.2 hρ, he₀⟩, he₀e⟩

/-! ## The placements of a decomposition of the host -/

lemma place_inj {c c' : ZMod b → V} {hc : Function.Injective c} {hc' : Function.Injective c'}
    {r r' : Fin (k - 1) → Fin m}
    (h : (⟨(), place b c hc r⟩ : (τ : (T4 k b).Tmpl) × (T4 k b).Placement (cl4 V k b m) τ) =
      ⟨(), place b c' hc' r'⟩) : c = c' ∧ r = r' := by
  have h1 : place b c hc r = place b c' hc' r' := by
    simpa using h
  have h2 : placeFun c r = placeFun c' r' := congrArg Subtype.val h1
  constructor
  · funext y
    have h3 := congrFun h2 (Sum.inl y)
    simpa [placeFun] using h3
  · funext i
    have h3 := congrFun h2 (Sum.inr i)
    simpa [placeFun] using h3

section Decomp

variable [Fintype V] {I : (Fin (k - 1) → Fin m) → Finset V} {Hrem : Finset (Finset V)}
  {𝒟 : Set ((τ : (T4 k b).Tmpl) × (T4 k b).Placement (cl4 V k b m) τ)}

open Classical in
/-- The cyclic orders of the placements with the row `r` of a decomposition `𝒟` of the host:
"the placements with a given row `r` are copies of `C^{(k)}_b`". -/
noncomputable def cyclesOf
    (𝒟 : Set ((τ : (T4 k b).Tmpl) × (T4 k b).Placement (cl4 V k b m) τ))
    (r : Fin (k - 1) → Fin m) : Finset (ZMod b → V) :=
  univ.filter fun c => ∃ hc : Function.Injective c,
    (⟨(), place b c hc r⟩ : (τ : (T4 k b).Tmpl) × (T4 k b).Placement (cl4 V k b m) τ) ∈ 𝒟

lemma mem_cyclesOf {r : Fin (k - 1) → Fin m} {c : ZMod b → V} :
    c ∈ cyclesOf 𝒟 r ↔ ∃ hc : Function.Injective c,
      (⟨(), place b c hc r⟩ : (τ : (T4 k b).Tmpl) × (T4 k b).Placement (cl4 V k b m) τ) ∈ 𝒟 := by
  classical
  rw [cyclesOf, mem_filter]
  simp

/-- "By the edges of colour `X`, the placements with a given row `r` are copies of
`C^{(k)}_b` on … subsets of `I(r)`"; their edges are edges of colour `P` of the host. -/
lemma cyclesOf_spec (h𝒟 : (T4 k b).IsDecompositionOf (cl4 V k b m) (host4 b I Hrem) 𝒟)
    (hk : 2 ≤ k) (hkb : k < b) {r : Fin (k - 1) → Fin m} {c : ZMod b → V}
    (hc𝒞 : c ∈ cyclesOf 𝒟 r) :
    Function.Injective c ∧ (∀ y, c y ∈ I r) ∧ ∀ z, cycWindow k c z ∈ Hrem := by
  obtain ⟨hc, hmem⟩ := mem_cyclesOf.1 hc𝒞
  have hall := h𝒟.1 _ hmem
  refine ⟨hc, ?_, ?_⟩
  · intro y
    have h1 : xE b (c y) r ∈ host4 b I Hrem :=
      hall ((mem_pEdges_place b hk hkb.le hc r _).2 (Or.inr ⟨y, rfl⟩))
    exact (xE_mem_host4 b).1 h1
  · intro z
    have h1 : pE k b m (cycWindow k c z) ∈ host4 b I Hrem :=
      hall ((mem_pEdges_place b hk hkb.le hc r _).2 (Or.inl ⟨z, rfl⟩))
    exact (pE_mem_host4 b).1 h1

/-- "on pairwise disjoint subsets of `I(r)`" -/
lemma cyclesOf_eq_of_common_vertex
    (h𝒟 : (T4 k b).IsDecompositionOf (cl4 V k b m) (host4 b I Hrem) 𝒟)
    (hk : 2 ≤ k) (hkb : k < b) {r : Fin (k - 1) → Fin m} {c c' : ZMod b → V}
    (hc : c ∈ cyclesOf 𝒟 r) (hc' : c' ∈ cyclesOf 𝒟 r) {y y' : ZMod b} (h : c y = c' y') :
    c = c' := by
  have hI := (cyclesOf_spec h𝒟 hk hkb hc).2.1 y
  obtain ⟨hci, hm⟩ := mem_cyclesOf.1 hc
  obtain ⟨hci', hm'⟩ := mem_cyclesOf.1 hc'
  have hf : xE b (c y) r ∈ host4 b I Hrem := (xE_mem_host4 b).2 hI
  have h1 : xE b (c y) r ∈ (T4 k b).pEdges (cl4 V k b m) (place b c hci r) :=
    (mem_pEdges_place b hk hkb.le hci r _).2 (Or.inr ⟨y, rfl⟩)
  have h2 : xE b (c y) r ∈ (T4 k b).pEdges (cl4 V k b m) (place b c' hci' r) :=
    (mem_pEdges_place b hk hkb.le hci' r _).2 (Or.inr ⟨y', by rw [h]⟩)
  exact (place_inj ((h𝒟.2 _ hf).unique ⟨hm, h1⟩ ⟨hm', h2⟩)).1

/-- "whose union is `I(r)`" -/
lemma exists_cyclesOf_of_mem (h𝒟 : (T4 k b).IsDecompositionOf (cl4 V k b m) (host4 b I Hrem) 𝒟)
    (hk : 2 ≤ k) (hkb : k < b) {r : Fin (k - 1) → Fin m} {v : V} (hv : v ∈ I r) :
    ∃ c ∈ cyclesOf 𝒟 r, ∃ y, c y = v := by
  have hf : xE b v r ∈ host4 b I Hrem := (xE_mem_host4 b).2 hv
  obtain ⟨⟨⟨⟩, φ⟩, ⟨hP, hfP⟩, -⟩ := h𝒟.2 _ hf
  obtain ⟨c, hc, r', rfl⟩ := placement_eq_place b φ
  rcases (mem_pEdges_place b hk hkb.le hc r' _).1 hfP with ⟨z, hz⟩ | ⟨y, hy⟩
  · exact absurd hz.symm (pE_ne_xE b _ v r)
  · obtain ⟨hv', hr⟩ := xE_inj b hy
    rw [← hr] at hP
    exact ⟨c, mem_cyclesOf.2 ⟨hc, hP⟩, y, hv'.symm⟩

/-- "By the edges of colour `P`, these copies use every member of `(R ∩ H) ∪ L` …" -/
lemma exists_cyclesOf_of_mem_Hrem
    (h𝒟 : (T4 k b).IsDecompositionOf (cl4 V k b m) (host4 b I Hrem) 𝒟)
    (hk : 2 ≤ k) (hkb : k < b) {e : Finset V} (he : e ∈ Hrem) :
    ∃ r, ∃ c ∈ cyclesOf 𝒟 r, e ∈ cycEdges k c := by
  have hf : pE k b m e ∈ host4 b I Hrem := (pE_mem_host4 b).2 he
  obtain ⟨⟨⟨⟩, φ⟩, ⟨hP, hfP⟩, -⟩ := h𝒟.2 _ hf
  obtain ⟨c, hc, r, rfl⟩ := placement_eq_place b φ
  rcases (mem_pEdges_place b hk hkb.le hc r _).1 hfP with ⟨z, hz⟩ | ⟨y, hy⟩
  · have h1 := pE_injective b hz
    exact ⟨r, c, mem_cyclesOf.2 ⟨hc, hP⟩, mem_cycEdges.2 ⟨z, h1.symm⟩⟩
  · exact absurd hy (pE_ne_xE b _ _ _)

/-- "… exactly once." -/
lemma cyclesOf_eq_of_common_edge
    (h𝒟 : (T4 k b).IsDecompositionOf (cl4 V k b m) (host4 b I Hrem) 𝒟)
    (hk : 2 ≤ k) (hkb : k < b) {r r' : Fin (k - 1) → Fin m} {c c' : ZMod b → V}
    (hc : c ∈ cyclesOf 𝒟 r) (hc' : c' ∈ cyclesOf 𝒟 r') {e : Finset V}
    (he : e ∈ cycEdges k c) (he' : e ∈ cycEdges k c') : r = r' ∧ c = c' := by
  obtain ⟨z, rfl⟩ := mem_cycEdges.1 he
  obtain ⟨z', hz'⟩ := mem_cycEdges.1 he'
  have hrem := (cyclesOf_spec h𝒟 hk hkb hc).2.2 z
  obtain ⟨hci, hm⟩ := mem_cyclesOf.1 hc
  obtain ⟨hci', hm'⟩ := mem_cyclesOf.1 hc'
  have hf : pE k b m (cycWindow k c z) ∈ host4 b I Hrem := (pE_mem_host4 b).2 hrem
  have h1 : pE k b m (cycWindow k c z) ∈ (T4 k b).pEdges (cl4 V k b m) (place b c hci r) :=
    (mem_pEdges_place b hk hkb.le hci r _).2 (Or.inl ⟨z, rfl⟩)
  have h2 : pE k b m (cycWindow k c z) ∈ (T4 k b).pEdges (cl4 V k b m) (place b c' hci' r') :=
    (mem_pEdges_place b hk hkb.le hci' r' _).2 (Or.inl ⟨z', by rw [hz']⟩)
  obtain ⟨h3, h4⟩ := place_inj ((h𝒟.2 _ hf).unique ⟨hm, h1⟩ ⟨hm', h2⟩)
  exact ⟨h4, h3⟩

end Decomp

/-! ## The decomposition of `H` -/

/-- **The last paragraph of the proof of Lemma 3.1.**

Let `rows r`, for `r : Fin (k-1) → Fin m`, be the chosen rows, and let `I r` be the set of `u`
vertices on which the reserved cycles of the row `r` are embedded.  Suppose that the sets
`P i ⊆ H` are pairwise disjoint, that `P i` is a copy of the factor `F i` for every row `i`
which is not chosen, and that `P (rows r)` is a copy of `F'_r` on `V ∖ I r` for every chosen
row `r`.  If the host whose edges of colour `P` are the edges of `H` outside these packings has
a decomposition into the template, then `H` has a decomposition into the factors `F i`. -/
theorem hasFactorDecomposition_of_design [Fintype V] {ι : Type*} [Fintype ι] {u : ℕ}
    (hk : 2 ≤ k) (hkb : k < b) (H : Finset (Finset V)) (F : ι → TightCycleFactor k V)
    (rows : (Fin (k - 1) → Fin m) → ι) (hrows : Function.Injective rows)
    (I : (Fin (k - 1) → Fin m) → Finset V) (hI : ∀ r, (I r).card = u)
    (P : ι → Finset (Finset V)) (hPH : ∀ i, P i ⊆ H)
    (hPdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hcopy : ∀ i, (∀ r, rows r ≠ i) → IsCopy (P i) (F i).edges)
    (hpart : ∀ r, IsPartialCopy k b u (F (rows r)) (I r) (P (rows r)))
    (hdec : (T4 k b).HasDecomposition (cl4 V k b m) (host4 b I (H \ univ.biUnion P))) :
    HasFactorDecomposition H F := by
  classical
  obtain ⟨𝒟, h𝒟⟩ := hdec
  -- the reserved cycles of the chosen rows
  let extra : ι → Finset (Finset V) := fun i =>
    if h : ∃ r, rows r = i then (cyclesOf 𝒟 h.choose).biUnion fun c => cycEdges k c else ∅
  have hextra1 : ∀ r, extra (rows r) = (cyclesOf 𝒟 r).biUnion fun c => cycEdges k c := by
    intro r
    have h : ∃ r', rows r' = rows r := ⟨r, rfl⟩
    have hr : h.choose = r := hrows h.choose_spec
    simp only [extra, h, ↓reduceDIte, hr]
  have hextra2 : ∀ i, (∀ r, rows r ≠ i) → extra i = ∅ := by
    intro i hi
    have h : ¬ ∃ r, rows r = i := fun ⟨r, hr⟩ => hi r hr
    simp only [extra, h, ↓reduceDIte]
  have hextra3 : ∀ i e, e ∈ extra i → ∃ r, rows r = i ∧ ∃ c ∈ cyclesOf 𝒟 r, e ∈ cycEdges k c := by
    intro i e he
    by_cases h : ∃ r, rows r = i
    · obtain ⟨r, rfl⟩ := h
      rw [hextra1 r, mem_biUnion] at he
      exact ⟨r, rfl, he⟩
    · rw [hextra2 i (fun r hr => h ⟨r, hr⟩)] at he
      exact absurd he (notMem_empty e)
  have hextraRem : ∀ i e, e ∈ extra i → e ∈ H \ univ.biUnion P := by
    intro i e he
    obtain ⟨r, -, c, hc, hec⟩ := hextra3 i e he
    obtain ⟨z, rfl⟩ := mem_cycEdges.1 hec
    exact (cyclesOf_spec h𝒟 hk hkb hc).2.2 z
  refine ⟨fun i => P i ∪ extra i, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · -- the copies are subgraphs of `H`
    intro i e he
    rcases mem_union.1 he with h | h
    · exact hPH i h
    · exact (mem_sdiff.1 (hextraRem i e h)).1
  · -- they are copies of the factors
    intro i
    by_cases h : ∃ r, rows r = i
    · obtain ⟨r, rfl⟩ := h
      show IsCopy (P (rows r) ∪ extra (rows r)) (F (rows r)).edges
      rw [hextra1 r]
      exact isCopy_union_cycles (F (rows r)) (I r) (hI r) (P (rows r)) (hpart r) (cyclesOf 𝒟 r)
        (fun c hc => (cyclesOf_spec h𝒟 hk hkb hc).1)
        (fun c hc => (cyclesOf_spec h𝒟 hk hkb hc).2.1)
        (fun c hc c' hc' y y' hyy' => cyclesOf_eq_of_common_vertex h𝒟 hk hkb hc hc' hyy')
        (fun v hv => exists_cyclesOf_of_mem h𝒟 hk hkb hv)
    · have hi : ∀ r, rows r ≠ i := fun r hr => h ⟨r, hr⟩
      show IsCopy (P i ∪ extra i) (F i).edges
      rw [hextra2 i hi, union_empty]
      exact hcopy i hi
  · -- they are pairwise edge-disjoint
    intro i j hij
    rw [disjoint_left]
    intro e hei hej
    rcases mem_union.1 hei with h | h
    · rcases mem_union.1 hej with h' | h'
      · exact (disjoint_left.1 (hPdisj i j hij)) h h'
      · exact (mem_sdiff.1 (hextraRem j e h')).2 (mem_biUnion.2 ⟨i, mem_univ _, h⟩)
    · rcases mem_union.1 hej with h' | h'
      · exact (mem_sdiff.1 (hextraRem i e h)).2 (mem_biUnion.2 ⟨j, mem_univ _, h'⟩)
      · obtain ⟨r, hr, c, hc, hec⟩ := hextra3 i e h
        obtain ⟨r', hr', c', hc', hec'⟩ := hextra3 j e h'
        obtain ⟨hrr', -⟩ := cyclesOf_eq_of_common_edge h𝒟 hk hkb hc hc' hec hec'
        exact hij (by rw [← hr, ← hr', hrr'])
  · -- every edge of `H` is used
    intro e he
    by_cases hP : e ∈ univ.biUnion P
    · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hP
      exact ⟨i, mem_union_left _ hi⟩
    · obtain ⟨r, c, hc, hec⟩ :=
        exists_cyclesOf_of_mem_Hrem h𝒟 hk hkb (mem_sdiff.2 ⟨he, hP⟩)
      refine ⟨rows r, mem_union_right _ ?_⟩
      rw [hextra1 r]
      exact mem_biUnion.2 ⟨c, hc, hec⟩

end TCF.Section4
