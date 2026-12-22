/-
Stage 5 of Fan and Lu. Every decoded line of the word and simplex
templates is a sunflower. Applying the simultaneous sparse host bound
then gives the required bijection on the physical vertices.
-/
module

public import TightCycleFactors.StageLineCore

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TCF.Section5.Sparse

variable {V : Type} [DecidableEq V] [Fintype V] {k J hm C m : ℕ} [NeZero m]
  {simp : Bool} {α : Fin J × ZMod m ↪ V} {s : Finset (U5 V k hm C m)}

/-- A physical vertex varies in each nonempty internal line. -/
lemma core_P (hk : 3 ≤ k) (hJ : 2*k ≤ 5*J) (κ : Cls5 k J) :
    HasCore k (univ.map α) (line5 simp α s κ .P) := by
  apply core_physical (by omega) _ (uniform_line5 hk hJ rfl)
  intro e he
  obtain ⟨u,-,hu⟩ := read_P hk hJ he
  have hmem : u ∈ e.map (Function.Embedding.inl : V ↪ U5 V k hm C m) := by
    rw [hu]
    exact mem_insert_self _ _
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hmem
  refine ⟨v,hv,?_⟩
  intro f hf w hw
  obtain ⟨a,-,ha⟩ := read_P hk hJ hf
  obtain ⟨hne, hw'⟩ := mem_erase.mp hw
  apply (mem_map' (Function.Embedding.inl : V ↪ U5 V k hm C m)).mp
  rw [ha]
  apply mem_insert_of_mem
  have hm := mem_map_of_mem (Function.Embedding.inl : V ↪ U5 V k hm C m) hw'
  rw [hu] at hm
  exact (mem_insert.mp hm).resolve_left (fun heq => hne (Function.Embedding.inl.injective heq))

/-- When a physical vertex varies in a boundary line, the slot is fixed. -/
lemma core_B_physical (hk : 3 ≤ k) (hJ : 2*k ≤ 5*J) (a : Option (Fin J))
    (g : Pool k J) (τ : BType k) :
    HasCore k (univ.map α) (line5 simp α s (.inl a) (.B g τ)) := by
  apply core_physical (by omega) _ (uniform_line5 hk hJ rfl)
  intro e he
  obtain ⟨x,E,hx,rfl⟩ := read_B hk hJ he
  obtain ⟨v, hv, hs⟩ : ∃ v ∈ E, boundary τ x E = insert (Sum.inl v) s := by
    obtain ⟨u,hu,h⟩ := hx
    rcases u with v | u
    · refine ⟨v,(inl_boundary (τ := τ) (x := x) _).mp ?_,h⟩
      rw [h]
      exact mem_insert_self _ _
    exact absurd hu nofun
  refine ⟨v,mem_union_left _ hv,?_⟩
  intro f hf w hw
  obtain ⟨y,F,hy,rfl⟩ := read_B hk hJ hf
  obtain ⟨hne,hw⟩ := mem_erase.mp hw
  rcases mem_union.mp hw with hw | hw
  · apply mem_union_left
    apply (inl_boundary (τ := τ) (x := y) _).mp
    have hm := (inl_boundary (τ := τ) (x := x) _).mpr hw
    rw [hs] at hm
    obtain ⟨u,-,hu⟩ := hy
    rw [hu]
    exact mem_insert_of_mem ((mem_insert.mp hm).resolve_left (fun h => hne (Sum.inl.inj h)))
  · have heq : SlotAgree τ x y :=
      slotAgree_iff.mpr fun _ hj => boundary_move hx hy hj (by simp)
    rw [anchorVerts_eq_of_agree α g heq] at hw
    exact mem_union_right _ hw

/-- For coordinate lines the interior is fixed. An anchor present in two
different decoded sets belongs to every decoded set of the line. -/
lemma core_B_coordinate (hk : 3 ≤ k) (hJ : 2*k ≤ 5*J) (hm2 : m = 2 * hm)
    (d : Dir k) (g : Pool k J) (τ : BType k) :
    HasCore k (univ.map α) (line5 simp α s (.inr d) (.B g τ)) := by
  apply core_anchor (by omega) _ (uniform_line5 hk hJ rfl)
  · intro e he f hf v hv
    obtain ⟨x,E,hx,rfl⟩ := read_B hk hJ he
    obtain ⟨y,F,hy,rfl⟩ := read_B hk hJ hf
    have heq := boundary_const hx hy
    subst F
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    have ha := (mem_union.mp hv).resolve_left (fun h => hn (mem_union_left _ h))
    obtain ⟨p,-,rfl⟩ := mem_map.mp ha
    exact mem_map_of_mem _ (mem_univ _)
  · intro e he f hf hne t ht v hv
    obtain ⟨x,E,hx,rfl⟩ := read_B hk hJ he
    obtain ⟨y,F,hy,rfl⟩ := read_B hk hJ hf
    obtain ⟨z,R,hz,rfl⟩ := read_B hk hJ ht
    have heq := boundary_const hx hy
    have heq' := boundary_const hx hz
    subst F R
    have hd : ¬SlotAgree τ x y := fun h => hne (by rw [anchorVerts_eq_of_agree α g h])
    obtain ⟨he,hf⟩ := mem_inter.mp hv
    by_cases hvE : v ∈ E
    · exact mem_union_left _ hvE
    exact mem_union_right _ (fixed_anchor hm2 (boundary_align hx hy) (boundary_align hx hz) hd
      ((mem_union.mp he).resolve_left hvE) ((mem_union.mp hf).resolve_left hvE))

theorem line5_core (hk : 3 ≤ k) (hJ : 2*k ≤ 5*J) (hm2 : m = 2 * hm)
    (κ : Cls5 k J) (c : Col5 k J) (hc : c.aux = false) :
    HasCore k (univ.map α) (line5 simp α s κ c) := by
  cases c with
  | P => exact core_P hk hJ κ
  | B g τ =>
    cases κ with
    | inl a => exact core_B_physical hk hJ a g τ
    | inr d => exact core_B_coordinate hk hJ hm2 d g τ
  | S | X => contradiction

/-- Every decoded line has at most n distinct members. -/
theorem card_line5 (hk : 3 ≤ k) (hJ : 2*k ≤ 5*J) (hm2 : m = 2 * hm)
    (κ : Cls5 k J) (c : Col5 k J) (hc : c.aux = false) :
    (line5 simp α s κ c).card ≤ Fintype.card V := by
  obtain ⟨L,hL,-⟩ := line5_core (simp := simp) (α := α) (s := s) hk hJ hm2 κ c hc
  rw [← hL]
  exact L.card_le

omit [DecidableEq V] [NeZero m] in
lemma card_U5 (k B : ℕ) (hm2 : m = 2 * hm)
    (hmn : m ≤ Fintype.card V) (hC : C ≤ B * Fintype.card V) :
    Fintype.card (U5 V k hm C m) ≤
      (1 + Fintype.card (Dir k) * (B+1)) * Fintype.card V := by
  rw [Fintype.card_sum,Fintype.card_sigma,add_mul,one_mul,mul_assoc]
  apply Nat.add_le_add_left
  have hb (d : Dir k) : Fintype.card (Fin (dirSize hm C m d)) ≤ (B+1) * Fintype.card V := by
    rw [Fintype.card_fin,add_mul,one_mul]
    cases d <;> simp only [dirSize] <;> omega
  simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum (s := univ) (fun d _ => hb d)

/-- Stage 5, first application of Lemma 2.5. Here B can be taken to be
the upper constant in the bound for C from Stage 1. -/
theorem sparse_T5 (k J B : ℕ) (simp : Bool) (hk : 3 ≤ k) (hJ : 2*k ≤ 5*J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V →
    ∀ (hm C m : ℕ) [NeZero m], m = 2 * hm → 2 * (J*m) ≤ Fintype.card V →
      C ≤ B * Fintype.card V →
    ∀ (α : Fin J × ZMod m ↪ V) (H : Finset (Finset V)),
      (maxCodegree k (kCompl k H) : ℝ) ≤ η * Fintype.card V →
      ∃ σ : Equiv.Perm V, ∀ (s : Finset (U5 V k hm C m)) (κ : Cls5 k J) (c : Col5 k J),
        s.card = k-1 → c.aux = false →
        (((line5 simp α s κ c).filter fun e => e.map σ.toEmbedding ∉ H).card : ℝ) ≤
          ε * Fintype.card V := by
  obtain ⟨η,hη,n₀,h⟩ := sparse_design (T5 k J simp) (by omega)
    (1 + Fintype.card (Dir k) * (B+1)) hε
  refine ⟨η,hη,n₀,?_⟩
  intro V _ _ hn hm C m _ hm2 hs hC α H hΔ
  have hA : 2 * (univ.map α).card ≤ Fintype.card V := by
    rwa [card_map,card_univ,Fintype.card_prod,Fintype.card_fin,ZMod.card]
  have hm' := Nat.le_mul_of_pos_left m (show 0 < J by omega)
  exact h V hn _ hA H hΔ (U5 V k hm C m) (cl5 α) (physicalEdge α)
    (card_U5 k B hm2 (by omega) hC) (fun _ κ c _ hc => line5_core hk hJ hm2 κ c hc)

end TCF.Section5.Sparse
