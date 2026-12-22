/-
Stage 7. The three changes of the host affect few edges on every line.
For a fixed line the two directions of the symmetric difference are
counted separately, so that decoding is injective on each main part.
-/
module

public import TightCycleFactors.StageThinTrial
public import TightCycleFactors.StageRecoverGoal

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TCF.Section5.Thin
open Section6 Sparse FinProb

private lemma line_size {k : ℕ} {T : Design.TemplateSystem k} {U : Type}
    [Fintype U] [DecidableEq U] {cl : U → T.Cls} {s : Finset U} {κ : T.Cls} {b : T.Col}
    {f : T.CEdge U} (hf : f ∈ T.line cl s κ b) : s.card = k-1 := by
  obtain ⟨⟨τ,φ,hp⟩, -,u,hu,-,he⟩ := hf
  obtain ⟨⟨p,c⟩,hpc,rfl⟩ := mem_image.mp hp
  have hk := T.col_card τ p c (mem_filter.mp hpc).2
  change p.image φ.val = insert u s at he
  have h := congrArg Finset.card he
  rw [card_image_of_injective _ φ.property.1,hk,card_insert_of_notMem hu] at h
  omega

private lemma split_card {U : Type} (M : Finset U) (p : U → Prop) [DecidablePred p] :
    (M.card : ℝ) = ((M.filter p).card : ℝ) + ((M.filter fun a => ¬p a).card : ℝ) := by
  exact_mod_cast (card_filter_add_card_filter_not (s := M) p).symm

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {k J hm C m : ℕ} [NeZero m] {simp : Bool} (α : Fin J × ZMod m ↪ V)

omit [Nonempty V] in
private lemma count_decode {s : Finset (U5 V k hm C m)} {κ : Cls5 k J} {b : Col5 k J}
    (M : Finset (Edge5 V k J hm C m))
    (hl : ∀ f ∈ M, f ∈ (T5 k J simp).line (cl5 α) s κ b)
    (hi : Set.InjOn (physicalEdge α) (M : Set (Edge5 V k J hm C m)))
    (p : Finset V → Prop) [DecidablePred p] (hp : ∀ f ∈ M, p (physicalEdge α f)) :
    (M.card : ℝ) ≤ (((line5 simp α s κ b).filter p).card : ℝ) := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn _ _ hi
  exact fun f hf => mem_filter.mpr ⟨mem_image_of_mem _
    ((mem_filter' _).mpr ⟨mem_univ _,hl _ hf⟩), hp _ hf⟩

private lemma count_internal {s : Finset (U5 V k hm C m)} {κ : Cls5 k J} {b : Col5 k J}
    (M : Finset (Edge5 V k J hm C m))
    (hl : ∀ f ∈ M, f ∈ (T5 k J simp).line (cl5 α) s κ b)
    (hi : Set.InjOn (physicalEdge α) (M : Set (Edge5 V k J hm C m)))
    (L : Finset (Finset V)) (hp : ∀ f ∈ M, ∃ e ∈ L, f = pE e) :
    M.card ≤ maxCodegree k L := by
  by_cases h : M.Nonempty
  · obtain ⟨f,hf⟩ := h
    have hc := line_size (hl _ hf)
    have hs (g) (hg : g ∈ M) : physicalEdge α g ∈ L ∧
        s ⊆ (physicalEdge α g).map Function.Embedding.inl := by
      obtain ⟨e,he,rfl⟩ := hp _ hg
      obtain ⟨-,-,u,-,-,hu⟩ := hl _ hg
      rw [physicalEdge_pE]
      change e.map Function.Embedding.inl = insert u s at hu
      exact ⟨he,hu.symm ▸ (subset_insert u s)⟩
    have heq := map_raw ((hs f hf).2.trans (map_subset_map.mpr (subset_univ _)))
    have hs' : (raw s).card = k-1 := by rw [← card_map Function.Embedding.inl,heq,hc]
    apply le_trans _ (degree_le_maxCodegree L hs')
    apply card_le_card_of_injOn _ _ hi
    intro g hg
    exact mem_filter.mpr ⟨(hs g hg).1,map_subset_map.mp (heq.symm ▸ (hs g hg).2)⟩
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

variable {ι : Type} [Fintype ι] {c c₃ δ₀ δ : ℝ} {a : ℕ}
  {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m}
  {β : (Fin (2*k) → V) → ℝ} {H : Finset (Finset V)} {G : ι → TightCycleFactor k V}
  {Φ : RRow k J hm C → Equiv.Perm V}

set_option maxHeartbeats 800000 in
/-- The final host meets the perturbation tolerance of Lemma 2.2. -/
lemma perturb (R : Ready simp c c₃ δ₀ δ a α F SA ω β H G Φ)
    (x : Trial V k J hm C m) (S : Finset (Edge5 V k J hm C m))
    (L : Finset (Finset V)) (γ d ε : ℝ) (hd : 0 < d) (_hg : 0 < γ) (hδ : 0 < δ)
    (he : 3*δ + 6*d + γ ≤ ε) (hS : ∀ f ∈ S, Main5 α simp f)
    (hinj : Set.InjOn (physicalEdge α) (↑S : Set (Edge5 V k J hm C m)))
    (hL : (maxCodegree k L : ℝ) ≤ γ * Fintype.card V)
    (hflag : ∀ (s : Finset (U5 V k hm C m)) (κ : Cls5 k J) (b : Col5 k J),
      s.card = k-1 → b.aux = false →
      (((line5 simp α s κ b).filter fun e => marked (x e)).card : ℝ) ≤ 3*d*Fintype.card V)
    (hminus : ∀ f, Main5 α simp f → chose f (x (physicalEdge α f)) →
      physicalEdge α f ∈ H \ excUnion5 F SA ω Φ → ¬ marked (x (physicalEdge α f)) → f ∈ S)
    (hplus : ∀ f ∈ S, ¬ chose f (x (physicalEdge α f)) →
      marked (x (physicalEdge α f)) ∨ ∃ e ∈ L, f = pE e) :
    (T5 k J simp).Perturbed (cl5 α) ε (Fintype.card V)
      ((T5 k J simp).randomHost (cl5 α) (haux5 α (markOf F SA) ω) (dec5 α) (select x))
      (auxAfter α F SA ω Φ ∪ S) := by
  let A := haux5 α (markOf F SA) ω
  let B := auxAfter α F SA ω Φ
  let W := (T5 k J simp).randomHost (cl5 α) A (dec5 α) (select x)
  let U := B ∪ S
  let n := (Fintype.card V : ℝ)
  have hn : 0 < n := by unfold n; positivity
  have hnew (f) (hf : f ∈ U \ W) : f ∈ S ∧ ¬ chose f (x (physicalEdge α f)) := by
    obtain ⟨hu,hw⟩ := mem_sdiff.mp hf
    have hs := (mem_union.mp hu).resolve_left
      (fun hb => hw (mem_union_left _ (mem_sdiff.mp hb).1))
    exact ⟨hs,fun h => hw (mem_union_right _ ((mem_filter' _).mpr
      ⟨mem_univ _,(hS f hs).1,(hS f hs).2,h⟩))⟩
  refine ⟨fun f hf => hS f (hnew f hf).1, ?_⟩
  intro s κ b
  let line := (T5 k J simp).line (cl5 α) s κ b
  let plus := (U \ W).filter (· ∈ line)
  let minus := (W \ U).filter (· ∈ line)
  have hnew' (f) (hf : f ∈ plus) := hnew f ((mem_filter' _).mp hf).1
  have htest (M : Finset (Edge5 V k J hm C m))
      (hl : ∀ f ∈ M, f ∈ line) (hma : ∀ f ∈ M, Main5 α simp f)
      (hi : Set.InjOn (physicalEdge α) (M : Set (Edge5 V k J hm C m)))
      (hp : ∀ f ∈ M, marked (x (physicalEdge α f))) : (M.card : ℝ) ≤ 3*d*n := by
    by_cases h : M.Nonempty
    · obtain ⟨f,hf⟩ := h
      have hb : b.aux = false := (hl f hf).2.1 ▸ (hma f hf).2
      exact (count_decode α M hl hi (fun e => marked (x e)) hp).trans
        (hflag _ _ _ (line_size (hl f hf)) hb)
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity
  let p := fun f : Edge5 V k J hm C m => marked (x (physicalEdge α f))
  have hp : (plus.card : ℝ) ≤ 3*d*n + γ*n := by
    rw [split_card plus p]
    apply add_le_add
    · apply htest
      · exact fun _ hf => ((mem_filter' _).mp ((mem_filter' _).mp hf).1).2
      · exact fun f hf => hS f (hnew' f ((mem_filter' _).mp hf).1).1
      · exact hinj.mono (fun f hf => (hnew' f ((mem_filter' _).mp hf).1).1)
      exact fun _ hf => ((mem_filter' _).mp hf).2
    apply le_trans _ hL
    apply Nat.cast_le.mpr
    apply count_internal α (simp := simp) (s := s) (κ := κ) (b := b)
    · exact fun _ hf => ((mem_filter' _).mp ((mem_filter' _).mp hf).1).2
    · exact hinj.mono (fun f hf => (hnew' f ((mem_filter' _).mp hf).1).1)
    intro f hf
    obtain ⟨hf,hn⟩ := (mem_filter' _).mp hf
    exact (hplus f (hnew' f hf).1 (hnew' f hf).2).resolve_left hn
  have hm : (minus.card : ℝ) ≤ δ*n + (3*d*n + δ*n) := by
    rw [split_card minus (· ∈ A)]
    by_cases hmin : minus.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hmin]
      simp only [filter_empty,card_empty,Nat.cast_zero,add_zero]
      positivity
    obtain ⟨f,hf⟩ := hmin
    have hs := line_size ((mem_filter' _).mp hf).2
    apply add_le_add
    · apply le_trans _ (R.auxLines s κ b hs)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro g hg
      obtain ⟨hg,ha⟩ := (mem_filter' _).mp hg
      obtain ⟨hg,hl⟩ := (mem_filter' _).mp hg
      exact (mem_filter' _).mpr ⟨mem_sdiff.mpr ⟨ha,fun hb =>
        (mem_sdiff.mp hg).2 (mem_union_left _ hb)⟩,hl⟩
    let M := minus.filter (fun f => f ∉ A)
    have hl (g) (hg : g ∈ M) : g ∈ line := ((mem_filter' _).mp ((mem_filter' _).mp hg).1).2
    have hmem (g) (hg : g ∈ M) : Main5 α simp g ∧ chose g (x (physicalEdge α g)) ∧ g ∉ S := by
      obtain ⟨hg,ha⟩ := (mem_filter' _).mp hg
      obtain ⟨hg,hu⟩ := mem_sdiff.mp ((mem_filter' _).mp hg).1
      obtain ⟨-,h1,h2,h3⟩ := (mem_filter' _).mp ((mem_union.mp hg).resolve_left ha)
      exact ⟨⟨h1,h2⟩,h3,fun hs => hu (mem_union_right _ hs)⟩
    have hi : Set.InjOn (physicalEdge α) (M : Set (Edge5 V k J hm C m)) := by
      intro g hg t ht heq
      have hh := (hmem g hg).2.1
      rw [heq] at hh
      exact Option.some.inj (Eq.trans (Eq.symm hh) (hmem t ht).2.1)
    rw [split_card M p]
    apply add_le_add
    · exact htest _ (fun _ h => hl _ ((mem_filter' _).mp h).1)
        (fun _ h => (hmem _ ((mem_filter' _).mp h).1).1)
        (hi.mono (filter_subset _ _)) (fun _ h => ((mem_filter' _).mp h).2)
    by_cases hn' : M.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hn',filter_empty,card_empty,Nat.cast_zero]
      positivity
    obtain ⟨g,hg⟩ := hn'
    have hb : b.aux = false := (hl g hg).2.1 ▸ (hmem g hg).1.2
    apply le_trans _ (R.mainLines s κ b hs hb)
    apply count_decode α _ (fun _ h => hl _ ((mem_filter' _).mp h).1)
      (hi.mono (filter_subset _ _))
    intro f hf h
    obtain ⟨hf,hn⟩ := (mem_filter' _).mp hf
    obtain ⟨hf1,hf2,hf3⟩ := hmem f hf
    exact hf3 (hminus f hf1 hf2 h hn)
  rw [filter_union]
  apply (Nat.cast_le.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]
  apply (add_le_add hp hm).trans
  change _ ≤ ε * n
  linarith only [mul_le_mul_of_nonneg_right he hn.le, mul_nonneg hδ.le hn.le]

end TCF.Section5.Thin
