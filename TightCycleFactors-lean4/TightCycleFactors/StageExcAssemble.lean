/- Stage 5. Choose the relabelling and the exceptional embeddings
for the labelled host used in the final step. -/
module

public import TightCycleFactors.StageExc
public import TightCycleFactors.StageRecoverTransport

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TCF.Section5
open Section6 UnitData Sparse Recover

theorem sparse_stage (k J : ℕ) (simp : Bool) (hk : 3 ≤ k) (hJ : 2*k ≤ 5*J)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V],
      n₀ ≤ Fintype.card V →
    ∀ (hm C m : ℕ) [NeZero m], m = 2 * hm → 2 * J * m ≤ Fintype.card V →
      C ≤ capC k J * Fintype.card V →
    ∀ (α : Fin J × ZMod m ↪ V) (H : Finset (Finset V)),
      (maxCodegree k (kCompl k H) : ℝ) ≤ η * Fintype.card V →
    ∀ (F : RRow k J hm C → TightCycleFactor k V)
      (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
      (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (ℓ : ℕ),
      RowsOK F SA ω ℓ →
      (∀ i, ((rowData F SA i (ω i)).excVerts.card : ℝ) ≤ η * Fintype.card V) →
      (∀ e : Finset V, e.card = k → excWin α F SA ω 0 e ≤ η) →
      ∃ (σ : Equiv.Perm V) (Φ : RRow k J hm C → Equiv.Perm V),
      (maxCodegree k (kCompl k (pull σ H)) : ℝ) ≤ δ * Fintype.card V ∧
      (∀ i, Φ i ∈ rowFills α F SA ω i) ∧
      (∀ i w, w ∈ excWins (rowData F SA i (ω i)) → ∀ j t, t ∈ excWins (rowData F SA j (ω j)) →
        w.image (Φ i) = t.image (Φ j) → i = j) ∧
      excUnion5 F SA ω Φ ⊆ pull σ H ∧
      (maxCodegree k (kCompl k (pull σ H \ excUnion5 F SA ω Φ)) : ℝ) ≤ δ * Fintype.card V ∧
      (∀ (s : Finset (U5 V k hm C m)) (κ : Cls5 k J) (b : Col5 k J),
        s.card = k-1 → b.aux = false →
        (((line5 simp α s κ b).filter fun e => e ∉ pull σ H \ excUnion5 F SA ω Φ).card : ℝ) ≤
          δ * Fintype.card V) ∧
      (∀ (s : Finset (U5 V k hm C m)) (κ : Cls5 k J) (b : Col5 k J), s.card = k-1 →
        (((haux5 α (markOf F SA) ω \ auxAfter α F SA ω Φ).filter fun f =>
          f ∈ (T5 k J simp).line (cl5 α) s κ b).card : ℝ) ≤ δ * Fintype.card V) := by
  have hδ' : 0 < δ/2 := by positivity
  obtain ⟨η₁,hη₁,n₁,h₁⟩ := sparse_T5 k J (capC k J) simp hk hJ hδ'
  obtain ⟨η₂,hη₂,n₂,h₂⟩ := sparse_exceptional k J (capC k J) simp hk hJ hδ'
  let η := min (min η₁ η₂) (δ/2)
  have hη : 0 < η := by unfold η; positivity
  have h₁' : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h₂' : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ'' : η ≤ δ/2 := min_le_right _ _
  refine ⟨η,hη,max n₁ n₂,?_⟩
  intro V _ _ _ hn hm C m inst hm2 hsize hC α H hH F SA ω ℓ h hE hM
  rw [mul_assoc] at hsize
  have hn₀ : 0 ≤ (Fintype.card V : ℝ) := by positivity
  obtain ⟨σ,hσ⟩ := h₁ V (le_of_max_le_left hn) hm C m hm2 hsize hC α H
    (hH.trans (mul_le_mul_of_nonneg_right h₁' hn₀))
  let H₀ := pull σ H
  have hd : (maxCodegree k (kCompl k H₀) : ℝ) ≤ η * Fintype.card V :=
    (Nat.cast_le.mpr (dense_pull σ H)).trans hH
  have h2n := mul_le_mul_of_nonneg_right h₂' hn₀
  obtain ⟨Φ,hΦ,hi,hs,hΔ,hmain,ha⟩ := h₂ V (le_of_max_le_right hn) hm C m hm2 hsize hC α H₀
    (hd.trans h2n) F SA ω ℓ h (fun i => (hE i).trans h2n) (fun e he => (hM e he).trans h₂')
  let E := excUnion5 F SA ω Φ
  have hhalf : δ/2 * Fintype.card V ≤ δ * Fintype.card V :=
    mul_le_mul_of_nonneg_right (by linarith) hn₀
  refine ⟨σ,Φ,hd.trans ((mul_le_mul_of_nonneg_right hδ'' hn₀).trans hhalf),hΦ,hi,hs,?_,?_,
    fun s κ b h => (ha s κ b h).trans hhalf⟩
  · have hsum : maxCodegree k (kCompl k (H₀ \ E)) ≤
        maxCodegree k (kCompl k H₀) + maxCodegree k E := by
      apply maxCodegree_le
      intro S hS
      apply le_trans _ (Nat.add_le_add (degree_le_maxCodegree _ hS) (degree_le_maxCodegree _ hS))
      unfold degree
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro e he
      obtain ⟨he,hse⟩ := mem_filter.mp he
      obtain ⟨hk',hno⟩ := mem_sdiff.mp he
      by_cases h : e ∈ E
      · exact mem_union_right _ (mem_filter.mpr ⟨h,hse⟩)
      exact mem_union_left _ (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨hk',fun hh => hno (mem_sdiff.mpr ⟨hh,h⟩)⟩,hse⟩)
    apply (Nat.cast_le.mpr hsum).trans
    rw [Nat.cast_add]
    exact (add_le_add (hd.trans (mul_le_mul_of_nonneg_right hδ'' hn₀)) hΔ).trans (by linarith)
  · intro s κ b hs' hb
    let L := line5 simp α s κ b
    have hsum : (L.filter fun e => e ∉ H₀ \ E).card ≤
        (L.filter fun e => e.map σ.toEmbedding ∉ H).card + (L.filter (· ∈ E)).card := by
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro e he
      obtain ⟨hel,hno⟩ := mem_filter.mp he
      by_cases h : e ∈ E
      · exact mem_union_right _ (mem_filter.mpr ⟨hel,h⟩)
      exact mem_union_left _ (mem_filter.mpr
        ⟨hel,fun hh => hno (mem_sdiff.mpr ⟨(mem_pull σ H e).mpr hh,h⟩)⟩)
    apply (Nat.cast_le.mpr hsum).trans
    rw [Nat.cast_add]
    exact (add_le_add (hσ s κ b hs' hb) (hmain s κ b hs' hb)).trans (by linarith)

/-- The class sizes supply the physical extensions and the empty
coordinate tests. Nonempty coordinate families are controlled by M2. -/
theorem template_stage {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {k J hm C m : ℕ} [NeZero hm] [NeZero C] [NeZero m] (simp : Bool)
    (α : Fin J × ZMod m ↪ V)
    (mark : RRow k J hm C → Finset (ZMod m) × ZMod m → Finset (ZMod m))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (h : ℕ) (c c₃ : ℝ)
    (hk : 3 ≤ k) (hJ : 2*k ≤ J) (hm2 : m = 2*hm) (h1 : 2*J*m ≤ Fintype.card V)
    (hlo : c*Fintype.card V ≤ (hm:ℝ)) (hclo : c*Fintype.card V ≤ (C:ℝ))
    (hchi : C ≤ capC k J*Fintype.card V)
    (hbudget : c₃*Fintype.card V + ((h * (3 * k + 5 * J + 1) : ℕ) : ℝ) ≤ c * Fintype.card V)
    (hM2 : ∀ (g : Pool k J) (dir : Dir k) (pos : Bool)
      (base : Fin (2^(h*(3*k+5*J+1))) → CellC k hm C m),
      c₃*Fintype.card V + ((h * (3 * k + 5 * J + 1) : ℕ) : ℝ) ≤
        ((univ.filter fun y : Fin (dirSize hm C m dir) => ∀ i : Fin (2^(h*(3*k+5*J+1))),
          (ChosenAt ω g (cellAt dir (base i) y) ↔ pos = true) ∧
          ¬ MarkedAt mark ω g (cellAt dir (base i) y)).card : ℝ)) :
    (∀ κ, c * Fintype.card V ≤
      ((univ.filter fun u : U5 V k hm C m => cl5 α u = κ).card : ℝ) ∧
      (univ.filter fun u : U5 V k hm C m => cl5 α u = κ).card ≤
        capC k J * Fintype.card V) ∧
    (T5 k J simp).AuxExtension (cl5 α : U5 V k hm C m → _) h c₃
      (Fintype.card V) (haux5 α mark ω) ∧
    (T5 k J simp).DecodeInjective (cl5 α : U5 V k hm C m → _) h (dec5 α) := by
  have hJ' : 2*k ≤ 5*J := by omega
  have hpos : 0 < capC k J := Nat.pow_pos (show 0 < 8*J by omega)
  have hcap : Fintype.card V ≤ capC k J*Fintype.card V :=
    Nat.le_mul_of_pos_left _ hpos
  have hmm : m ≤ J*m := Nat.le_mul_of_pos_left _ (by omega)
  rw [mul_assoc] at h1
  have hl : c * Fintype.card V ≤ (m:ℝ) := hlo.trans (Nat.cast_le.mpr (by omega))
  have hp (a : Option (Fin J)) :
      c * Fintype.card V ≤ ((univ.filter fun v : V => physCls α v = a).card : ℝ) := by
    cases a with
    | none =>
      rw [card_physCls_none]
      exact hl.trans (Nat.cast_le.mpr (by omega))
    | some a => rwa [card_physCls_some]
  have hd (d : Dir k) :
      c * Fintype.card V ≤ (dirSize hm C m d : ℝ) ∧
        dirSize hm C m d ≤ capC k J * Fintype.card V := by
    cases d with
    | b a => exact ⟨hlo,by change hm ≤ _; omega⟩
    | c => exact ⟨hclo,hchi⟩
    | z => exact ⟨hl,by change m ≤ _; omega⟩
  refine ⟨?_,?_,decodeInjective_T5 hk hJ' hm2 α h⟩
  · rintro (a|d)
    · rw [card_cl5_phys]
      exact ⟨hp a, (card_le_univ _).trans hcap⟩
    rw [card_cl5_dir]
    exact hd d
  · apply auxExtension_T5 hk hJ' α mark ω h c₃ _ (fun a => hbudget.trans (hp a))
    intro g dir pos
    exact M2_finset mark ω g dir pos _ _ (hM2 g dir pos) (hbudget.trans (hd dir).1)

end TCF.Section5
