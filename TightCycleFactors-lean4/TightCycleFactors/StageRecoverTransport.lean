/- Quantitative slot bounds and transport of the list and host. -/
module

public import TightCycleFactors.StageRecoverGoal

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TCF.Section5

open Section6 UnitData Sparse

set_option linter.unusedSectionVars false

variable {V ι : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι]
  {k J hm C m : ℕ} [NeZero m] {simp : Bool} {δ c c₃ δ₀ : ℝ} {a : ℕ}

def slotLo (k J : ℕ) (c : ℝ) : ℝ := c / 2 * (1 / (8 * (J : ℝ))) ^ k

/-- Uniform lower bound in (5.7), including the slots with one varying vertex. -/
theorem Ready.mslot_ge {α : Fin J × ZMod m ↪ V} {F : RRow k J hm C → TightCycleFactor k V}
    {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
    {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {β : (Fin (2*k) → V) → ℝ}
    {H : Finset (Finset V)} {G : ι → TightCycleFactor k V}
    {Φ : RRow k J hm C → Equiv.Perm V} (h : Ready simp c c₃ δ₀ δ a α F SA ω β H G Φ)
    (hc : 0 < c) (g : Pool k J) (τ : BType k) (b : BCoord k hm) (z : ZMod m) :
    slotLo k J c * (Fintype.card V : ℝ) ^ (k-τ.j) ≤
      (mslot (markOf F SA) ω g τ b z : ℝ) := by
  have hk := h.rows.hk
  have hJ := h.rows.hJ
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have hC : 0 < C := by exact_mod_cast lt_of_lt_of_le (by positivity : (0:ℝ) < c * Fintype.card V) h.clo
  let d := k - 1 - τ.j
  let n : ℝ := Fintype.card V
  let u := 1 / (8 * (J : ℝ))
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < 8 * J)).mpr (by linarith)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hl : u * n ≤ hm := by
    have hl : Fintype.card V ≤ 8 * J * hm := by
      have hx := h.large
      rw [h.rows.hm2] at hx
      nlinarith
    have hl' : (Fintype.card V : ℝ) ≤ 8 * J * (hm : ℝ) := by exact_mod_cast hl
    rw [show u * n = n / (8 * J) by unfold u; ring]
    exact (div_le_iff₀ (by positivity)).mpr (hl'.trans_eq (mul_comm _ _))
  have hj := τ.j_le
  have hd : d ≤ k := by unfold d; omega
  have hd' : k - τ.j = d + 1 := by unfold d; omega
  calc
    _ = c / 2 * u ^ k * n ^ (d + 1) := by rw [hd']; rfl
    _ ≤ c / 2 * u ^ d * n ^ (d + 1) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hu.le hu1 hd) (by positivity)) (by positivity)
    _ = c * n / 2 * (u * n) ^ d := by rw [mul_pow, pow_succ]; ring
    _ ≤ (C : ℝ) / 2 * (hm : ℝ) ^ d := by
      exact mul_le_mul (by exact div_le_div_of_nonneg_right h.clo (by norm_num))
        (pow_le_pow_left₀ (mul_nonneg hu.le hn) hl d) (by positivity) (by positivity)
    _ ≤ _ := by
      have hx := le_mslot hC (markOf F SA) ω g ((C : ℝ)/2)
        (fun x => h.marked g x.1 x.2.2) τ b z
      unfold d
      linarith

namespace Recover

def pull (σ : Equiv.Perm V) (H : Finset (Finset V)) := H.image (Finset.map σ.symm.toEmbedding)

lemma mem_pull (σ : Equiv.Perm V) (H : Finset (Finset V)) (e : Finset V) :
    e ∈ pull σ H ↔ e.map σ.toEmbedding ∈ H := by
  have he (t : Finset V) : (t.map σ.symm.toEmbedding).map σ.toEmbedding = t := by
    ext v; simp
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    rwa [he]
  · intro h
    exact mem_image.mpr ⟨_,h,by ext; simp⟩

lemma dense_pull (σ : Equiv.Perm V) (H : Finset (Finset V)) :
    maxCodegree k (kCompl k (pull σ H)) ≤ maxCodegree k (kCompl k H) := by
  have he : kCompl k (pull σ H) = pull σ (kCompl k H) := by
    ext e
    rw [mem_pull, kCompl, kCompl, mem_sdiff, mem_sdiff, mem_completeKGraph,
      mem_completeKGraph, mem_pull, card_map]
  rw [he]
  refine maxCodegree_le fun S hS => ?_
  unfold pull
  rw [degree_image_map']
  exact degree_le_maxCodegree _ (by rw [card_map,hS])

/-- Return from the abstract vertex order to the original host. -/
theorem undo_pull (σ : Equiv.Perm V) (H : Finset (Finset V)) (F : ι → TightCycleFactor k V)
    (hp : HasFactorDecomposition (pull σ H) F) : HasFactorDecomposition H F := by
  obtain ⟨P,⟨hsub,hcopy,hdisj⟩,hcov⟩ := hp
  refine ⟨fun i => (P i).image (Finset.map σ.toEmbedding), ⟨?_,?_,?_⟩,?_⟩
  · intro i e he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    exact (mem_pull σ H w).mp (hsub i hw)
  · intro i
    obtain ⟨φ,hφ⟩ := hcopy i
    refine ⟨φ.trans σ, ?_⟩
    dsimp only
    rw [hφ,image_image]
    exact image_congr (fun w _ => map_map _ _ w)
  · intro i j hij
    refine disjoint_left.mpr ?_
    intro e hi hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    obtain ⟨t,ht,he⟩ := mem_image.mp hj
    obtain rfl := map_injective _ he
    exact disjoint_left.mp (hdisj i j hij) hw ht
  · intro e he
    obtain ⟨i,hi⟩ := hcov _ (show e.map σ.symm.toEmbedding ∈ pull σ H from mem_image_of_mem _ he)
    exact ⟨i,mem_image.mpr ⟨_,hi,by ext; simp⟩⟩

/-- Undo the permutation separating the reserved and unreserved rows. -/
theorem undo_rows {I : Type} (e : I ≃ ι) (H : Finset (Finset V)) (F : ι → TightCycleFactor k V)
    (hp : HasFactorDecomposition H (F ∘ e)) : HasFactorDecomposition H F := by
  obtain ⟨P,⟨hsub,hcopy,hdisj⟩,hcov⟩ := hp
  refine ⟨P ∘ e.symm,⟨fun i => hsub _,?_,?_⟩,?_⟩
  · intro i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hcopy (e.symm i)
  · exact fun _ _ h => hdisj _ _ (e.symm.injective.ne h)
  intro w hw
  obtain ⟨i,hi⟩ := hcov _ hw
  exact ⟨e i, by simpa using hi⟩

/-- The reserved rows occupy the image of the given embedding. -/
def splitRows {I : Type} (ρ : I ↪ ι) :
    I ⊕ {i // i ∉ Set.range ρ} ≃ ι :=
  (Equiv.sumCongr (Equiv.ofInjective ρ ρ.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl fun i => i ∈ Set.range ρ)

lemma splitRows_left {I : Type} (ρ : I ↪ ι) (i : I) : splitRows ρ (.inl i) = ρ i := rfl

end Recover
end TCF.Section5
