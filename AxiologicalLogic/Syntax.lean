import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.Tauto

/-!
# The language of axiological logic (Section 2.1)

`Fml` is the set `WFF` of well-formed formulas.  The primitive symbols are those of the
paper: countably many propositional variables, the constant `𝔤`, `¬`, `∨`, `□`, `δ`, `ε`, `η`.
The other connectives are abbreviations.  The paper fixes two of them explicitly
(before Theorem 2.12): `φ → ψ` abbreviates `¬φ ∨ ψ` and `φ ∧ ψ` abbreviates `¬(¬φ ∨ ¬ψ)`.
-/

namespace AL

/-- Well-formed formulas (Section 2.1, "Formation Rules"). -/
inductive Fml : Type
  /-- propositional variables -/
  | var : ℕ → Fml
  /-- the constant `𝔤`, the contingent witness -/
  | wit : Fml
  /-- negation -/
  | neg : Fml → Fml
  /-- disjunction -/
  | or : Fml → Fml → Fml
  /-- the modal operator `□` -/
  | box : Fml → Fml
  /-- the evaluative operator `δ`, "it is good that" -/
  | good : Fml → Fml
  /-- the evaluative operator `ε`, "it is evil that" -/
  | evil : Fml → Fml
  /-- the evaluative operator `η`, "it is neutral that" -/
  | neut : Fml → Fml
  deriving DecidableEq, Countable

@[inherit_doc] scoped prefix:max "∼" => Fml.neg
@[inherit_doc] scoped infixr:65 " ⋎ " => Fml.or
@[inherit_doc] scoped prefix:max "□" => Fml.box
@[inherit_doc] scoped prefix:max "δ" => Fml.good
@[inherit_doc] scoped prefix:max "ε" => Fml.evil
@[inherit_doc] scoped prefix:max "η" => Fml.neut
@[inherit_doc] scoped notation "𝔤" => Fml.wit

namespace Fml

/-- `φ → ψ` abbreviates `¬φ ∨ ψ`. -/
def imp (φ ψ : Fml) : Fml := ∼φ ⋎ ψ

/-- `φ ∧ ψ` abbreviates `¬(¬φ ∨ ¬ψ)`. -/
def and (φ ψ : Fml) : Fml := ∼(∼φ ⋎ ∼ψ)

/-- `φ ↔ ψ` abbreviates `(φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : Fml) : Fml := (φ.imp ψ).and (ψ.imp φ)

/-- `◇φ` abbreviates `¬□¬φ`. -/
def dia (φ : Fml) : Fml := ∼□∼φ

/-- A fixed tautology, for the statements that mention `⊤`. -/
def top : Fml := .var 0 ⋎ ∼(.var 0)

/-- A fixed contradiction, for the statements that mention `⊥`. -/
def bot : Fml := ∼top

/-- The conjunction `γ₁ ∧ … ∧ γₙ` of a finite list of formulas; for the empty list it is `⊤`. -/
def conj : List Fml → Fml
  | [] => top
  | [φ] => φ
  | φ :: ψ :: l => φ.and (conj (ψ :: l))

/-- The disjunction `γ₁ ∨ … ∨ γₙ` of a finite list of formulas; for the empty list it is `⊥`. -/
def disj : List Fml → Fml
  | [] => bot
  | [φ] => φ
  | φ :: ψ :: l => φ.or (disj (ψ :: l))

end Fml

@[inherit_doc] scoped infixr:60 " ➝ " => Fml.imp
@[inherit_doc] scoped infixr:67 " ⋏ " => Fml.and
@[inherit_doc] scoped infix:58 " ⭤ " => Fml.iff
@[inherit_doc] scoped prefix:max "◇" => Fml.dia
@[inherit_doc] scoped notation "⊤'" => Fml.top
@[inherit_doc] scoped notation "⊥'" => Fml.bot

/-- *Descriptive* formulas: none of `δ`, `ε`, `η` occurs (Section 5.1). -/
def Fml.Descriptive : Fml → Prop
  | .var _ => True
  | .wit => True
  | .neg φ => φ.Descriptive
  | .or φ ψ => φ.Descriptive ∧ ψ.Descriptive
  | .box φ => φ.Descriptive
  | .good _ => False
  | .evil _ => False
  | .neut _ => False

/-- The set `L_ev` of *evaluative* formulas: the smallest set that contains `δφ`, `εφ`, `ηφ`
for every formula `φ` and is closed under `¬`, `∨` and `□` (Section 5.1). -/
inductive Fml.Evaluative : Fml → Prop
  | good (φ : Fml) : Evaluative (δ φ)
  | evil (φ : Fml) : Evaluative (ε φ)
  | neut (φ : Fml) : Evaluative (η φ)
  | neg {φ : Fml} : Evaluative φ → Evaluative (∼φ)
  | or {φ ψ : Fml} : Evaluative φ → Evaluative ψ → Evaluative (φ ⋎ ψ)
  | box {φ : Fml} : Evaluative φ → Evaluative (□φ)

/-- Uniform substitution for propositional variables.  It leaves `𝔤` unchanged (Section 2.1). -/
def Fml.subst (σ : ℕ → Fml) : Fml → Fml
  | .var n => σ n
  | .wit => .wit
  | .neg φ => ∼(φ.subst σ)
  | .or φ ψ => φ.subst σ ⋎ ψ.subst σ
  | .box φ => □(φ.subst σ)
  | .good φ => δ (φ.subst σ)
  | .evil φ => ε (φ.subst σ)
  | .neut φ => η (φ.subst σ)

section Descriptive
variable {φ ψ : Fml}

@[simp] theorem Fml.descriptive_var (n : ℕ) : (Fml.var n).Descriptive := trivial
@[simp] theorem Fml.descriptive_wit : (𝔤).Descriptive := trivial
@[simp] theorem Fml.descriptive_neg : (∼φ).Descriptive ↔ φ.Descriptive := Iff.rfl
@[simp] theorem Fml.descriptive_or :
    (φ ⋎ ψ).Descriptive ↔ φ.Descriptive ∧ ψ.Descriptive := Iff.rfl
@[simp] theorem Fml.descriptive_box : (□φ).Descriptive ↔ φ.Descriptive := Iff.rfl
@[simp] theorem Fml.descriptive_imp :
    (φ ➝ ψ).Descriptive ↔ φ.Descriptive ∧ ψ.Descriptive := Iff.rfl
@[simp] theorem Fml.descriptive_and :
    (φ ⋏ ψ).Descriptive ↔ φ.Descriptive ∧ ψ.Descriptive := Iff.rfl
@[simp] theorem Fml.descriptive_dia : (◇φ).Descriptive ↔ φ.Descriptive := Iff.rfl
@[simp] theorem Fml.descriptive_iff :
    (φ ⭤ ψ).Descriptive ↔ φ.Descriptive ∧ ψ.Descriptive := by
  simp only [Fml.iff, Fml.descriptive_and, Fml.descriptive_imp]; tauto
@[simp] theorem Fml.not_descriptive_good : ¬ (δ φ).Descriptive := id
@[simp] theorem Fml.not_descriptive_evil : ¬ (ε φ).Descriptive := id
@[simp] theorem Fml.not_descriptive_neut : ¬ (η φ).Descriptive := id

/-- No formula is both evaluative and descriptive. -/
theorem Fml.Evaluative.not_descriptive (h : φ.Evaluative) : ¬ φ.Descriptive := by
  induction h with
  | good | evil | neut => exact id
  | neg _ ih => exact ih
  | or _ _ ih _ => exact fun h => ih h.1
  | box _ ih => exact ih

/-- Some formulas, such as `p ∨ δq`, are neither evaluative nor descriptive (Section 5.1). -/
theorem mixed_formula (m n : ℕ) :
    ¬ (Fml.var m ⋎ δ (Fml.var n)).Evaluative ∧ ¬ (Fml.var m ⋎ δ (Fml.var n)).Descriptive := by
  refine ⟨?_, fun h => h.2⟩
  intro h
  cases h with
  | or h₁ _ => cases h₁

end Descriptive

end AL
