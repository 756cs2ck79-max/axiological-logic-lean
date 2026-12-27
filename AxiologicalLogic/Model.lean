import AxiologicalLogic.Syntax
import Mathlib.Order.Basic

/-!
# Models (Sections 2.1 to 2.3)

Definition 2.1 is split into two structures.  A `Frame` has the propositions, the operations
`neg`, `or`, `nec` and the worlds.  A `Model` adds the operations `good`, `evil`, `neut`,
the interpretation and the value assignment.  Together their fields are the components
`(P_M, neg, or, nec, good, evil, neut, I_M, A_M, W_M)` of Definition 2.1 and its clauses.
The split is needed for Section 5.5.2, where several value assignments share one frame.

The scale of values `V` is an arbitrary type with a linear (= total) order.
-/

namespace AL

universe u v

/-- The part of Definition 2.1 that does not mention values: a set `Prp` of propositions, closed
under the operations, and a non-empty set `W` of worlds.  A world is a *set of propositions*. -/
structure Frame where
  /-- the set `P_M` of propositions -/
  Prp : Type u
  /-- the operation `neg` -/
  neg : Prp → Prp
  /-- the operation `or` -/
  or : Prp → Prp → Prp
  /-- the operation `nec` -/
  nec : Prp → Prp
  /-- the set `W_M` of worlds, a set of subsets of `P_M` -/
  W : Set (Set Prp)
  nonempty : W.Nonempty
  neg_mem : ∀ w ∈ W, ∀ p, neg p ∈ w ↔ p ∉ w
  or_mem : ∀ w ∈ W, ∀ p q, or p q ∈ w ↔ p ∈ w ∨ q ∈ w
  nec_mem : ∀ w ∈ W, ∀ p, nec p ∈ w ↔ ∀ w' ∈ W, p ∈ w'

/-- **Definition 2.1 (Model)** [def:model]. -/
structure Model (V : Type v) [LinearOrder V] extends Frame.{u} where
  /-- the operation `good` -/
  good : Prp → Prp
  /-- the operation `evil` -/
  evil : Prp → Prp
  /-- the operation `neut` -/
  neut : Prp → Prp
  /-- `I_M` on the propositional variables -/
  I : ℕ → Prp
  /-- `I_M(𝔤)` -/
  Iwit : Prp
  /-- the value assignment `A_M` -/
  A : Prp → V
  good_mem : ∀ w ∈ W, ∀ p, good p ∈ w ↔ A (neg p) < A p
  evil_mem : ∀ w ∈ W, ∀ p, evil p ∈ w ↔ A p < A (neg p)
  neut_mem : ∀ w ∈ W, ∀ p, neut p ∈ w ↔ A p = A (neg p)

namespace Model

variable {V : Type v} [LinearOrder V] (M : Model.{u} V)

/-- The interpretation `⟦·⟧_M : WFF → P_M`, which extends `I_M` by recursion on formulas. -/
def den : Fml → M.Prp
  | .var n => M.I n
  | .wit => M.Iwit
  | .neg φ => M.neg (den φ)
  | .or φ ψ => M.or (den φ) (den ψ)
  | .box φ => M.nec (den φ)
  | .good φ => M.good (den φ)
  | .evil φ => M.evil (den φ)
  | .neut φ => M.neut (den φ)

/-- `A⟦φ⟧_M`, the value in `M` of the proposition that `φ` expresses. -/
def val (φ : Fml) : V := M.A (M.den φ)

/-- `M, w ⊨ φ`: satisfaction is membership, `⟦φ⟧_M ∈ w`. -/
def Sat (w : M.W) (φ : Fml) : Prop := M.den φ ∈ w.1

/-- `M ⊨ φ`: the formula `φ` holds at every world of `M`. -/
def Valid (φ : Fml) : Prop := ∀ w : M.W, M.Sat w φ

@[inherit_doc] scoped[AL] notation:50 M:51 " ⊨ " φ:51 => Model.Valid M φ

instance : Nonempty M.W := M.nonempty.to_subtype

variable {M} {w w' : M.W} {φ ψ χ : Fml}

/-! ### The clauses for the connectives and operators -/

@[simp] theorem sat_neg : M.Sat w (∼φ) ↔ ¬ M.Sat w φ := M.neg_mem _ w.2 _

@[simp] theorem sat_or : M.Sat w (φ ⋎ ψ) ↔ M.Sat w φ ∨ M.Sat w ψ := M.or_mem _ w.2 _ _

/-- `M, w ⊨ □φ` iff `φ` holds at every world: the clause of S5 with universal accessibility. -/
@[simp] theorem sat_box : M.Sat w (□φ) ↔ M ⊨ φ :=
  (M.nec_mem _ w.2 _).trans ⟨fun h w' => h w'.1 w'.2, fun h w' hw' => h ⟨w', hw'⟩⟩

/-- Section 2.1: `M, w ⊨ □φ` iff `⟦φ⟧_M ∈ ⋂ W_M`. -/
theorem sat_box_iff_mem_sInter : M.Sat w (□φ) ↔ M.den φ ∈ ⋂₀ M.W :=
  (M.nec_mem _ w.2 _).trans Set.mem_sInter.symm

/-- The clause for `δ` (Section 2.3): `A⟦φ⟧ > A⟦¬φ⟧`. -/
@[simp] theorem sat_good : M.Sat w (δ φ) ↔ M.val (∼φ) < M.val φ := M.good_mem _ w.2 _

/-- The clause for `ε` (Section 2.3): `A⟦¬φ⟧ > A⟦φ⟧`. -/
@[simp] theorem sat_evil : M.Sat w (ε φ) ↔ M.val φ < M.val (∼φ) := M.evil_mem _ w.2 _

/-- The clause for `η` (Section 2.3): `A⟦¬φ⟧ = A⟦φ⟧`. -/
@[simp] theorem sat_neut : M.Sat w (η φ) ↔ M.val φ = M.val (∼φ) := M.neut_mem _ w.2 _

@[simp] theorem sat_imp : M.Sat w (φ ➝ ψ) ↔ (M.Sat w φ → M.Sat w ψ) := by
  rw [Fml.imp, sat_or, sat_neg]; tauto

@[simp] theorem sat_and : M.Sat w (φ ⋏ ψ) ↔ M.Sat w φ ∧ M.Sat w ψ := by
  rw [Fml.and, sat_neg, sat_or, sat_neg, sat_neg]; tauto

@[simp] theorem sat_iff : M.Sat w (φ ⭤ ψ) ↔ (M.Sat w φ ↔ M.Sat w ψ) := by
  rw [Fml.iff, sat_and, sat_imp, sat_imp]; tauto

@[simp] theorem sat_dia : M.Sat w (◇φ) ↔ ∃ w', M.Sat w' φ := by
  rw [Fml.dia, sat_neg, sat_box, Valid]; simp

@[simp] theorem sat_top : M.Sat w ⊤' := by rw [Fml.top, sat_or, sat_neg]; tauto

@[simp] theorem not_sat_bot : ¬ M.Sat w ⊥' := by rw [Fml.bot, sat_neg]; simp

@[simp] theorem sat_conj {l : List Fml} : M.Sat w (Fml.conj l) ↔ ∀ φ ∈ l, M.Sat w φ := by
  induction l with
  | nil => simp [Fml.conj]
  | cons φ l ih =>
    cases l with
    | nil => simp [Fml.conj]
    | cons ψ l => rw [Fml.conj, sat_and, ih]; simp

@[simp] theorem sat_disj {l : List Fml} : M.Sat w (Fml.disj l) ↔ ∃ φ ∈ l, M.Sat w φ := by
  induction l with
  | nil => simp [Fml.disj]
  | cons φ l ih =>
    cases l with
    | nil => simp [Fml.disj]
    | cons ψ l => rw [Fml.disj, sat_or, ih]; simp

@[simp] theorem valid_top : M ⊨ ⊤' := fun _ => sat_top

@[simp] theorem valid_box : M ⊨ □φ ↔ M ⊨ φ := by simp [Valid]

theorem valid_good : M ⊨ δ φ ↔ M.val (∼φ) < M.val φ := by simp [Valid]

theorem valid_evil : M ⊨ ε φ ↔ M.val φ < M.val (∼φ) := by simp [Valid]

theorem valid_neut : M ⊨ η φ ↔ M.val φ = M.val (∼φ) := by simp [Valid]

theorem valid_box_imp : M ⊨ □(φ ➝ ψ) ↔ ∀ w, M.Sat w φ → M.Sat w ψ := by simp [Valid]

theorem valid_imp : M ⊨ (φ ➝ ψ) ↔ ∀ w, M.Sat w φ → M.Sat w ψ := by simp [Valid]

/-- A formula and its negation are not both valid in a model. -/
theorem not_valid_and_neg : ¬ (M ⊨ φ ∧ M ⊨ ∼φ) := by
  rintro ⟨h, h'⟩
  obtain ⟨w⟩ : Nonempty M.W := inferInstance
  exact sat_neg.1 (h' w) (h w)

/-! ### Facts stated in Section 2.1 -/

/-- Section 2.1: each world contains exactly one of `p` and `neg p`. -/
theorem exactly_one_mem (p : M.Prp) (hw : w.1 ∈ M.W) :
    (p ∈ w.1 ∧ M.neg p ∉ w.1) ∨ (p ∉ w.1 ∧ M.neg p ∈ w.1) := by
  have := M.neg_mem _ hw p; tauto

/-- Section 2.1: no world is a proper subset of another. -/
theorem no_world_ssubset (w w' : M.W) : ¬ w.1 ⊂ w'.1 := by
  rintro ⟨hsub, hne⟩
  refine hne fun p hp => ?_
  by_contra hpw
  exact (M.neg_mem _ w'.2 p).1 (hsub ((M.neg_mem _ w.2 p).2 hpw)) hp

variable (M) in
/-- Section 2.1, "Scope": the language expresses at most `ℵ₀` propositions in any model. -/
theorem countable_expressed : (Set.range M.den).Countable := Set.countable_range _

variable (M) in
/-- `φ` and `ψ` are *logically related* in `M` (Section 2.1). -/
def Related (φ ψ : Fml) : Prop :=
  M ⊨ □(φ ➝ ψ) ∨ M ⊨ □(ψ ➝ φ) ∨ M ⊨ □(φ ➝ ∼ψ) ∨ M ⊨ □(∼φ ➝ ψ)

variable (M) in
/-- `φ` and `ψ` are *logically independent* in `M` (Section 2.1). -/
def Independent (φ ψ : Fml) : Prop := ¬ M.Related φ ψ

/-- Section 2.1: a formula `□χ`, and so each of the four formulas in the definition of logical
relatedness, holds at every world of `M` or at none. -/
theorem box_all_or_none (χ : Fml) : (∀ w, M.Sat w (□χ)) ∨ (∀ w, ¬ M.Sat w (□χ)) := by
  by_cases h : M ⊨ χ
  · exact Or.inl fun _ => sat_box.2 h
  · exact Or.inr fun _ h' => h (sat_box.1 h')

theorem related_iff : M.Related φ ψ ↔
    (∀ w, M.Sat w φ → M.Sat w ψ) ∨ (∀ w, M.Sat w ψ → M.Sat w φ) ∨
    (∀ w, M.Sat w φ → ¬ M.Sat w ψ) ∨ (∀ w, ¬ M.Sat w φ → M.Sat w ψ) := by
  unfold Related
  rw [valid_box_imp, valid_box_imp, valid_box_imp, valid_box_imp]
  simp only [sat_neg]

theorem Related.symm (h : M.Related φ ψ) : M.Related ψ φ := by
  rw [related_iff] at *
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl fun w h₁ h₂ => h w h₂ h₁))
  · refine Or.inr (Or.inr (Or.inr fun w h₁ => ?_))
    by_contra h₂; exact h₁ (h w h₂)

/-- A formula is logically related to its negation (used in Proposition 3.6). -/
theorem related_neg : M.Related φ (∼φ) := by
  rw [related_iff]; exact Or.inr (Or.inr (Or.inl fun w h h' => sat_neg.1 h' h))

/-! ### Valuational Independence (Section 2.2.1) -/

variable (M) in
/-- **Definition 2.3 (Valuational Independence)**, for a family `A w` of value assignments that
is indexed by the worlds: the value of each formula is the same at any two worlds. -/
def VI (Aw : M.W → M.Prp → V) : Prop := ∀ (φ : Fml) (w w' : M.W), Aw w (M.den φ) = Aw w' (M.den φ)

variable (M) in
/-- After Definition 2.3: every model satisfies VI, because `A_M` takes no world as argument. -/
theorem vi_of_model : M.VI fun _ => M.A := fun _ _ _ => rfl

/-- **Proposition 2.4 (Semantic Independence)** [prop:semantic-independence], first part. -/
theorem proposition_2_4 : M.Sat w (δ φ) ↔ ∀ w', M.Sat w' (δ φ) := by simp

/-- **Proposition 2.4 (Semantic Independence)** [prop:semantic-independence], second part. -/
theorem proposition_2_4_box (h : M.Sat w (δ φ)) : M.Sat w (□(δ φ)) :=
  sat_box.2 (proposition_2_4.1 h)

/-- Each evaluative formula `δφ`, `εφ`, `ηφ` holds at every world or at none, and formulas built
from them by `¬`, `∨`, `□` inherit this.  This is the first claim of Proposition 5.7(1); it needs
no condition on the model. -/
theorem evaluative_all_or_none (h : φ.Evaluative) :
    (∀ w, M.Sat w φ) ∨ (∀ w, ¬ M.Sat w φ) := by
  induction h with
  | good φ => simp only [sat_good]; tauto
  | evil φ => simp only [sat_evil]; tauto
  | neut φ => simp only [sat_neut]; tauto
  | neg _ ih => simp only [sat_neg]; rcases ih with h | h
                · exact Or.inr fun w h' => h' (h w)
                · exact Or.inl h
  | or _ _ ih₁ ih₂ =>
    simp only [sat_or]
    rcases ih₁ with h | h
    · exact Or.inl fun w => Or.inl (h w)
    · rcases ih₂ with h' | h'
      · exact Or.inl fun w => Or.inr (h' w)
      · exact Or.inr fun w h'' => h''.elim (h w) (h' w)
  | box _ _ => exact box_all_or_none _

end Model

end AL
