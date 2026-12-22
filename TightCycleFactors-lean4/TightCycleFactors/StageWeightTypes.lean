/-
The ordered placements used as outcomes of the Stage 4 trial. A word
placement determines the gap as well as its letters. A simplex placement
determines its row and its letters.
-/
module

public import TightCycleFactors.StageCompareIncidence

@[expose] public section
set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace TCF.Section5.StageWeight
open Section6 UnitData

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k J hm C m : ℕ} [NeZero m]
variable (α : Fin J × ZMod m ↪ V) {F : RRow k J hm C → TightCycleFactor k V}
  {SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles)}
  {ω : RRow k J hm C → Finset (ZMod m) × ZMod m} {ℓ : ℕ} {simp : Bool}

abbrev Pack (k hm C : ℕ) (simp : Bool) :=
  (τ : Tmpl5 k J simp) × (T5 k J simp).Placement (cl5 α : U5 V k hm C m → _) τ

def make (g : Pool k J) (t : TKind) (ok : t = TKind.simplex → simp = true)
    (x : CellC k hm C m) (w : Fin (t.len k J) → V)
    (hw : Function.Injective w) (hi : ∀ a, w a ∈ interior α g) : Pack α k hm C simp :=
  ⟨_,plOf α g t ok x w hw hi⟩

def word (simp : Bool) (ω : RRow k J hm C → Finset (ZMod m) × ZMod m)
    (i : RRow k J hm C) (q : Fin m)
    (w : Fin (wlen k J (longWord ω i q)) → V) (hw : Function.Injective w)
    (hi : ∀ a, w a ∈ interior α i.1) : Pack α k hm C simp :=
  make α i.1 (.word (longWord ω i q)) nofun (wordCell ω i q) w hw hi

def cycle (ok : simp = true) (i : RRow k J hm C)
    (w : Fin (k+1) → V) (hw : Function.Injective w)
    (hi : ∀ a, w a ∈ interior α i.1) : Pack α k hm C simp :=
  make α i.1 .simplex (fun _ => ok) (i.2.1,i.2.2,0) w hw hi

variable {α}

def coordOut (p : Pack α k hm C simp) (d : Dir k) : Option (U5 V k hm C m) :=
  if h : p.1.kind ≠ TKind.simplex ∨ d ≠ Dir.z then some (p.2.val (.inl ⟨d,h⟩)) else none

def letterOut (p : Pack α k hm C simp) (a : ℕ) : Option (U5 V k hm C m) :=
  if h : a < p.1.kind.len k J then some (p.2.val (.inr ⟨a,h⟩)) else none

lemma sameWord {g : Pool k J} {t : TKind} {ok : t = TKind.simplex → simp = true}
    {x : CellC k hm C m} {w w' : Fin (t.len k J) → V}
    {hw : Function.Injective w} {hw' : Function.Injective w'}
    {hi : ∀ a, w a ∈ interior α g} {hi' : ∀ a, w' a ∈ interior α g} :
    make α g t ok x w hw hi = make α g t ok x w' hw' hi' ↔ w = w' := by
  constructor
  · intro he
    funext a
    have e := congrArg (fun p => letterOut p a.val) he
    unfold letterOut at e
    erw [dite_eq_left a.isLt, dite_eq_left a.isLt] at e
    exact Sum.inl.inj (Option.some.inj e)
  · rintro rfl
    rfl

lemma sameRow {g g' : Pool k J} {t t' : TKind}
    {ok : t = TKind.simplex → simp = true} {ok' : t' = TKind.simplex → simp = true}
    {x x' : CellC k hm C m} {w : Fin (t.len k J) → V} {w' : Fin (t'.len k J) → V}
    {hw : Function.Injective w} {hw' : Function.Injective w'}
    {hi : ∀ a, w a ∈ interior α g} {hi' : ∀ a, w' a ∈ interior α g'}
    (he : make α g t ok x w hw hi = make α g' t' ok' x' w' hw' hi') :
    cellRow g x = cellRow g' x' ∧ (t ≠ .simplex → x = x') := by
  have hg : g = g' := congrArg (fun p : Pack α k hm C simp => p.1.g) he
  have ht : t = t' := congrArg (fun p : Pack α k hm C simp => p.1.kind) he
  subst t'
  have hc (d : Dir k) (hd : t ≠ .simplex ∨ d ≠ Dir.z) : coord x d = coord x' d := by
    have e := congrArg (fun p => coordOut p d) he
    unfold coordOut at e
    erw [dite_eq_left hd, dite_eq_left hd] at e
    exact cvert_eq_iff.mp (Option.some.inj e)
  exact ⟨Prod.ext hg (Prod.ext (funext fun a => hc (.b a) (.inr nofun)) (hc .c (.inr nofun))),
    fun h => cell_ext fun d => hc d (.inl h)⟩

lemma word_index (h : RowsOK F SA ω ℓ) {i j : RRow k J hm C} {q r : Fin m}
    {w : Fin (wlen k J (longWord ω i q)) → V} {w' : Fin (wlen k J (longWord ω j r)) → V}
    {hw : Function.Injective w} {hw' : Function.Injective w'}
    {hi : ∀ a, w a ∈ interior α i.1} {hi' : ∀ a, w' a ∈ interior α j.1}
    (he : word α simp ω i q w hw hi = word α simp ω j r w' hw' hi') :
    i = j ∧ q = r := by
  unfold word at he
  obtain ⟨hj,hcell⟩ := sameRow he
  change i = j at hj
  subst j
  have hz : unitBlock (bsum m i.2.1) (ω i).2 (q + 1) =
      unitBlock (bsum m i.2.1) (ω i).2 (r + 1) :=
    congrArg (fun x => x.2.2) (hcell nofun)
  rw [unitBlock_succ,unitBlock_succ] at hz
  exact ⟨rfl, Fin.ext (unitBlock_injOn (h.unit _) _ q.2 r.2 (add_right_cancel hz))⟩

def Allowed (F : RRow k J hm C → TightCycleFactor k V)
    (SA : (i : RRow k J hm C) → Finset (Fin (F i).numCycles))
    (ω : RRow k J hm C → Finset (ZMod m) × ZMod m) (p : Pack α k hm C simp) :=
  (T5 k J simp).AuxAllowed (cl5 α) (haux5 α (markOf F SA) ω) p.2

variable (α)

lemma make_allowed (h : RowsOK F SA ω ℓ) (g : Pool k J) (t : TKind)
    (ok : t = TKind.simplex → simp = true) (x : CellC k hm C m) (w : Fin (t.len k J) → V)
    (hw : Function.Injective w) (hi : ∀ a, w a ∈ interior α g) :
    Allowed F SA ω (make α g t ok x w hw hi) ↔
      ∀ b, t = .word b → sE g b x ∈ haux5 α (markOf F SA) ω := by
  unfold Allowed make plOf
  constructor
  · intro hp b ht
    apply hp _ _ rfl
    erw [mem_pEdges_mkPl (J := J) h.hk (by have := h.hJ; omega) α (tmplOf α g t ok w hi) x w hw (fun _ => rfl)]
    exact .inl ⟨b,ht,rfl⟩
  · intro hb f hf ha
    erw [mem_pEdges_mkPl (J := J) h.hk (by have := h.hJ; omega) α (tmplOf α g t ok w hi) x w hw (fun _ => rfl)] at hf
    rcases hf with ⟨b,ht,rfl⟩ | ⟨a,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
    · exact hb b ht
    · exact xE_mem_haux5.mpr (hi a)
    · exact absurd ha nofun
    · exact absurd ha nofun

lemma word_allowed (h : RowsOK F SA ω ℓ)
    (i : RRow k J hm C) (q : Fin m) (hl : ¬(rowData F SA i (ω i)).D.IsLast q)
    (w : Fin (wlen k J (longWord ω i q)) → V) (hw : Function.Injective w)
    (hi : ∀ a, w a ∈ interior α i.1) :
    Allowed F SA ω (word α simp ω i q w hw hi) := by
  unfold word
  apply (make_allowed α h _ _ _ _ _ _ _).mpr
  intro b hb
  obtain rfl := TKind.word.inj hb
  exact sE_mem_haux5.mpr ⟨(word_unmarked h i q.2).mpr hl, decide_eq_true_iff.symm⟩

lemma cycle_allowed (h : RowsOK F SA ω ℓ) (ok : simp = true)
    (i : RRow k J hm C) (w : Fin (k+1) → V) (hw : Function.Injective w)
    (hi : ∀ a, w a ∈ interior α i.1) :
    Allowed F SA ω (cycle α ok i w hw hi) := by
  unfold cycle
  exact (make_allowed α h _ _ _ _ _ _ _).mpr fun _ => nofun

lemma normal (p : Pack α k hm C simp) :
    ∃ (g : Pool k J) (t : TKind) (ok : t = .simplex → simp = true)
      (x : CellC k hm C m) (w : Fin (t.len k J) → V)
      (hw : Function.Injective w) (hi : ∀ a, w a ∈ interior α g), p = make α g t ok x w hw hi := by
  obtain ⟨τ,φ⟩ := p
  obtain ⟨x,w,hw,hc,rfl⟩ := placement_eq_mkPl α τ φ
  have hi := mem_interior_of_cls α τ w hc
  refine ⟨τ.g,τ.kind,τ.ok,x,w,hw,hi,?_⟩
  obtain ⟨g,t,ok,seq⟩ := τ
  dsimp only at w hc hi ⊢
  have he : seq = fun i => (⟨physCls α (w i), mem_interior_iff.mp (hi i)⟩ : IntCls g) :=
    funext fun i => Subtype.ext (hc i).symm
  subst seq
  rfl

lemma cell_rep (h : RowsOK F SA ω ℓ) (g : Pool k J) (x : CellC k hm C m) :
    ∃ (i : RRow k J hm C) (q : Fin m), i.1 = g ∧ wordCell ω i q = x := by
  let i := cellRow g x
  let β := bsum m i.2.1
  let q : Fin m := ⟨unitIdx β (ω i).2 (x.2.2 - β), unitIdx_lt _ _ _⟩
  refine ⟨i,q,rfl, cellRow_gap_injective g rfl ?_⟩
  change unitBlock β (ω i).2 (unitIdx β (ω i).2 (x.2.2 - β) + 1) = x.2.2
  rw [unitBlock_succ, unitBlock_unitIdx (h.unit _), sub_add_cancel]

lemma allowed_cases (h : RowsOK F SA ω ℓ) (p : Pack α k hm C simp)
    (hp : Allowed F SA ω p) :
    (∃ (i : RRow k J hm C) (q : Fin m), ¬(rowData F SA i (ω i)).D.IsLast q ∧
      ∃ (w : Fin (wlen k J (longWord ω i q)) → V) (hw : Function.Injective w)
        (hi : ∀ a, w a ∈ interior α i.1), p = word α simp ω i q w hw hi) ∨
    (∃ (ok : simp = true) (i : RRow k J hm C) (w : Fin (k+1) → V)
      (hw : Function.Injective w) (hi : ∀ a, w a ∈ interior α i.1), p = cycle α ok i w hw hi) := by
  obtain ⟨g,t,ok,x,w,hw,hi,rfl⟩ := normal α p
  cases t with
  | word b =>
    obtain ⟨i,q,rfl,rfl⟩ := cell_rep h g x
    have he := (make_allowed α h _ _ _ _ _ _ _).mp hp b rfl
    obtain ⟨hn,hb⟩ := sE_mem_haux5.mp he
    have hh : longWord ω i q = b := by
      change decide (ChosenAt ω i.1 (wordCell ω i q)) = b
      cases b <;> simp_all only [Bool.false_eq_true, iff_false, iff_true,
        decide_eq_false_iff_not, decide_eq_true_eq, not_false_eq_true]
    subst b
    exact .inl ⟨i,q,(word_unmarked h i q.2).mp hn,w,hw,hi,rfl⟩
  | simplex =>
    refine .inr ⟨ok rfl,cellRow g x,w,hw,hi,?_⟩
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    funext i
    rcases i with ⟨d,hd⟩ | a
    · cases d with
      | b => rfl
      | c => rfl
      | z => exact absurd rfl (hd.resolve_left (not_not.mpr rfl))
    · rfl

end
end TCF.Section5.StageWeight
