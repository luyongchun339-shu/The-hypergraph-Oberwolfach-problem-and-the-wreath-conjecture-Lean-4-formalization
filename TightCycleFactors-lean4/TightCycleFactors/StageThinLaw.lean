/- A finite random choice for Stage 7. The Boolean flags a removable selection. -/
module

public import TightCycleFactors.StageThinCount
public import TightCycleFactors.Section4Assign

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace TCF.Section5.Thin
open FinProb

set_option linter.unusedSectionVars false


abbrev Draw (F : Type) := Option (F × Bool)

variable {F E : Type} [Fintype F] [DecidableEq F]
variable (enc : E → Finset F) (π : F → ℝ) (d : ℝ)

structure Valid : Prop where
  pos : 0 < d
  small : 2 * d ≤ 1
  nonneg : ∀ e, ∀ f ∈ enc e, 0 ≤ π f
  bounded : ∀ e, ∑ f ∈ enc e, π f ≤ 1

def mass (e : E) (f : F) := if f ∈ enc e then π f else 0

def branch (e : E) (x : F × Bool) :=
  (if x.2 then 2*d else 1-2*d) * mass enc π e x.1

theorem branch_sum (e : E) :
    ∑ x, branch enc π d e x = ∑ f ∈ enc e, π f := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, branch, Bool.false_eq_true, ↓reduceIte]
  simp_rw [← add_mul, add_sub_cancel, one_mul]
  simp [mass]

variable (h : Valid enc π d)

def law (h : Valid enc π d) (e : E) : PDist (Draw F) :=
  PDist.ofSub (branch enc π d e)
    (by
      intro x
      have hx : 0 ≤ mass enc π e x.1 := by
        unfold mass
        split
        · exact h.nonneg _ _ ‹_›
        · exact le_rfl
      exact mul_nonneg (by split <;> linarith [h.pos,h.small]) hx)
    ((branch_sum enc π d e).le.trans (h.bounded e))

theorem law_none (e : E) : (law enc π d h e).p none = 1 - ∑ f ∈ enc e, π f := by
  simp [law, branch_sum]

def marked (a : Draw F) : Prop := ∃ f, a = some (f,true)
def chose (f : F) (a : Draw F) : Prop := a.map Prod.fst = some f
def keep (f : F) (a : Draw F) : Prop := a = some (f,false)

theorem law_chose (e : E) (f : F) :
    ∑ a ∈ univ.filter (chose f), (law enc π d h e).p a = mass enc π e f := by
  have heq : univ.filter (chose f) = {some (f,true),some (f,false)} := by
    ext a
    rcases a with _ | ⟨g,b⟩
    · simp [chose]
    · cases b <;> simp [chose]
  rw [heq, sum_insert (by simp), sum_singleton]
  change 2*d * mass enc π e f + (1-2*d) * mass enc π e f = _
  ring

theorem law_keep (e : E) (f : F) :
    ∑ a ∈ univ.filter (keep f), (law enc π d h e).p a = (1-2*d) * mass enc π e f := by
  have heq : univ.filter (keep f) = {some (f,false)} := by ext; simp [keep]
  rw [heq,sum_singleton]
  rfl

theorem law_mark (e : E) :
    ∑ a ∈ univ.filter marked, (law enc π d h e).p a ≤ 2*d := by
  have heq : univ.filter marked = univ.image (fun f : F => some (f,true)) := by
    ext a
    simp [marked,eq_comm]
  rw [heq,sum_image (by intro a _ b _ he; simpa using he)]
  change ∑ f, 2*d * mass enc π e f ≤ 2*d
  rw [← mul_sum]
  apply mul_le_of_le_one_right (by linarith [h.pos])
  simpa [mass, ← sum_filter] using h.bounded e

theorem law_support (e : E) (f : F) (b : Bool)
    (hp : (law enc π d h e).p (some (f,b)) ≠ 0) : f ∈ enc e := by
  by_contra hh
  apply hp
  simp [law,branch,mass,hh]

theorem law_value (e : E) (v : Option F) :
    ∑ a ∈ univ.filter (fun a : Draw F => a.map Prod.fst = v), (law enc π d h e).p a =
      v.elim (1 - ∑ f ∈ enc e, π f) (mass enc π e) := by
  cases v with
  | some f =>
    have ht : univ.filter (fun a : Draw F => a.map Prod.fst = some f) =
        univ.filter (chose f) := filter_congr' _ _ (fun _ _ => Iff.rfl)
    rw [ht, law_chose]
    rfl
  | none =>
    have h0 : univ.filter (fun a : Draw F => a.map Prod.fst = none) = {none} := by
      ext a; cases a <;> simp
    rw [h0,sum_singleton]
    exact law_none enc π d h e

end TCF.Section5.Thin
