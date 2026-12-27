import AxiologicalLogic.Model
import Mathlib.Order.OrderDual
import Mathlib.Tactic.TFAE

/-!
# The semantic principles and "Necessity Implies Goodness" (Sections 2.3 and 2.4)
-/

namespace AL

universe u v

namespace Model

variable {V : Type v} [LinearOrder V] (M : Model.{u} V)

/-! ### Conditions on models -/

/-- Condition (DN) (Section 2.3): `A⟦¬¬φ⟧ = A⟦φ⟧` for every formula `φ`. -/
def DN : Prop := ∀ φ, M.val (∼(∼φ)) = M.val φ

/-- `φ` is *good in* `M`: `δφ` holds at every world of `M`. -/
def Good (φ : Fml) : Prop := M ⊨ δ φ

/-- `φ` is *evil in* `M`: `εφ` holds at every world of `M`. -/
def Evil (φ : Fml) : Prop := M ⊨ ε φ

/-- `φ` is *neutral in* `M`: `ηφ` holds at every world of `M`. -/
def Neutral (φ : Fml) : Prop := M ⊨ η φ

/-- **Definition 2.5 (Non-Degeneracy)** [def:non-degeneracy]. -/
def NonDegeneracy : Prop := ∃ φ, M.val φ ≠ M.val (∼φ)

/-- **Definition 2.6 (Common Conditions)** [def:common-conditions]. -/
def CommonConditions : Prop :=
  M.NonDegeneracy → ∀ φ,
    (∀ ψ, M.val ψ ≠ M.val (∼ψ) → M ⊨ □(ψ ➝ φ)) → M.val φ ≠ M.val (∼φ)

/-- **Definition 2.7 (No Necessary Evil)** [def:no-necessary-evil]. -/
def NoNecessaryEvil : Prop := ∀ φ, M ⊨ □φ → M.val (∼φ) ≤ M.val φ

/-- The condition *Necessity Implies Goodness*: every necessary truth of `M` is good in `M`. -/
def NecImpGood : Prop := ∀ φ, M ⊨ □φ → M.Good φ

/-- Condition (MV), monotonicity of value (Definition 2.18). -/
def MV : Prop := ∀ φ ψ, M ⊨ □(φ ➝ ψ) → M.val φ ≤ M.val ψ

variable {M} {φ ψ χ : Fml} {w : M.W}

/-! ### Status of a formula in a model -/

theorem good_iff : M.Good φ ↔ M.val (∼φ) < M.val φ := valid_good
theorem evil_iff : M.Evil φ ↔ M.val φ < M.val (∼φ) := valid_evil
theorem neutral_iff : M.Neutral φ ↔ M.val φ = M.val (∼φ) := valid_neut

theorem sat_good_iff_good : M.Sat w (δ φ) ↔ M.Good φ := by rw [sat_good, good_iff]
theorem sat_evil_iff_evil : M.Sat w (ε φ) ↔ M.Evil φ := by rw [sat_evil, evil_iff]
theorem sat_neut_iff_neutral : M.Sat w (η φ) ↔ M.Neutral φ := by rw [sat_neut, neutral_iff]

/-- Section 2.4: `φ` is not neutral in `M` iff `A⟦φ⟧ ≠ A⟦¬φ⟧`. -/
theorem not_neutral_iff : ¬ M.Neutral φ ↔ M.val φ ≠ M.val (∼φ) := by rw [neutral_iff]

/-- Section 2.4: `φ` is not evil in `M` iff `A⟦φ⟧ ≥ A⟦¬φ⟧`. -/
theorem not_evil_iff : ¬ M.Evil φ ↔ M.val (∼φ) ≤ M.val φ := by rw [evil_iff, not_lt]

/-- *Trichotomy* (Section 2.3): every formula has at least one of the statuses. -/
theorem trichotomy (φ : Fml) : M.Good φ ∨ M.Evil φ ∨ M.Neutral φ := by
  rw [good_iff, evil_iff, neutral_iff]
  rcases lt_trichotomy (M.val (∼φ)) (M.val φ) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)
  · exact Or.inr (Or.inl h)

/-- *Trichotomy* (Section 2.3) and condition 3 of Section 2.4.2: at most one of the statuses. -/
theorem status_exclusive (φ : Fml) :
    ¬ (M.Good φ ∧ M.Evil φ) ∧ ¬ (M.Good φ ∧ M.Neutral φ) ∧ ¬ (M.Evil φ ∧ M.Neutral φ) := by
  rw [good_iff, evil_iff, neutral_iff]
  exact ⟨fun h => lt_asymm h.1 h.2, fun h => h.1.ne' h.2, fun h => h.1.ne h.2⟩

/-- Section 2.4.1, first clause for negation. -/
theorem sat_neg_good : M.Sat w (∼(δ φ)) ↔ M.Sat w (η φ) ∨ M.Sat w (ε φ) := by
  simp only [sat_neg, sat_good_iff_good, sat_neut_iff_neutral, sat_evil_iff_evil]
  have h₁ := trichotomy (M := M) φ; have h₂ := status_exclusive (M := M) φ; tauto

/-- Section 2.4.1, second clause for negation. -/
theorem sat_neg_evil : M.Sat w (∼(ε φ)) ↔ M.Sat w (η φ) ∨ M.Sat w (δ φ) := by
  simp only [sat_neg, sat_good_iff_good, sat_neut_iff_neutral, sat_evil_iff_evil]
  have h₁ := trichotomy (M := M) φ; have h₂ := status_exclusive (M := M) φ; tauto

/-- Section 2.4.1, third clause for negation. -/
theorem sat_neg_neut : M.Sat w (∼(η φ)) ↔ M.Sat w (δ φ) ∨ M.Sat w (ε φ) := by
  simp only [sat_neg, sat_good_iff_good, sat_neut_iff_neutral, sat_evil_iff_evil]
  have h₁ := trichotomy (M := M) φ; have h₂ := status_exclusive (M := M) φ; tauto

/-! ### Double negation (Section 2.3) -/

/-- Section 2.3: with (DN), `ε(φ)` and `δ(¬φ)` hold at the same worlds. -/
theorem DN.sat_evil_iff (h : M.DN) : M.Sat w (ε φ) ↔ M.Sat w (δ (∼φ)) := by
  rw [sat_evil, sat_good, h φ]

theorem DN.evil_iff_good_neg (h : M.DN) : M.Evil φ ↔ M.Good (∼φ) := by
  rw [evil_iff, good_iff, h φ]

theorem DN.good_iff_evil_neg (h : M.DN) : M.Good φ ↔ M.Evil (∼φ) := by
  rw [evil_iff, good_iff, h φ]

theorem DN.neutral_neg_iff (h : M.DN) : M.Neutral (∼φ) ↔ M.Neutral φ := by
  rw [neutral_iff, neutral_iff, h φ, eq_comm]

/-- With (DN), a formula and its negation are not both good. -/
theorem DN.not_good_and_good_neg (h : M.DN) : ¬ (M.Good φ ∧ M.Good (∼φ)) := by
  rw [← h.evil_iff_good_neg]; exact (status_exclusive φ).1

/-- Section 2.3: if `A⟦φ⟧ > A⟦¬φ⟧ > A⟦¬¬φ⟧`, then both `δφ` and `δ¬φ` hold.
`without_dn` in `SideClaims.lean` gives a model in which this happens. -/
theorem both_good_of_lt (h₁ : M.val (∼φ) < M.val φ) (h₂ : M.val (∼(∼φ)) < M.val (∼φ)) :
    M ⊨ δ φ ∧ M ⊨ δ (∼φ) := ⟨valid_good.2 h₁, valid_good.2 h₂⟩

/-- Section 2.3: (MV) gives the same value to any two formulas that are necessarily equivalent. -/
theorem MV.val_eq (h : M.MV) (heq : ∀ w, M.Sat w φ ↔ M.Sat w ψ) : M.val φ = M.val ψ :=
  le_antisymm (h _ _ (valid_box_imp.2 fun w => (heq w).1))
    (h _ _ (valid_box_imp.2 fun w => (heq w).2))

/-! ### Theorem 2.8 -/

/-- **Theorem 2.8(1) (Necessity Implies Goodness)** [thm:necessity-goodness]. -/
theorem theorem_2_8_1 (h₁ : M.NonDegeneracy) (h₂ : M.CommonConditions) (h₃ : M.NoNecessaryEvil)
    (φ : Fml) (w : M.W) (h : M.Sat w (□φ)) : M.val (∼φ) < M.val φ := by
  have hφ : M ⊨ φ := sat_box.1 h
  -- (N2) `φ` follows from every formula; (N3) so it is not neutral, by Common Conditions
  have hN3 : M.val φ ≠ M.val (∼φ) := h₂ h₁ φ fun ψ _ => valid_box_imp.2 fun w _ => hφ w
  -- (N4) it is not evil, by No Necessary Evil; (N5) so it is good
  exact lt_of_le_of_ne (h₃ φ (valid_box.2 hφ)) hN3.symm

theorem necImpGood_of_principles (h₁ : M.NonDegeneracy) (h₂ : M.CommonConditions)
    (h₃ : M.NoNecessaryEvil) : M.NecImpGood := fun φ h => by
  obtain ⟨w⟩ : Nonempty M.W := inferInstance
  exact good_iff.2 (theorem_2_8_1 h₁ h₂ h₃ φ w (h w))

/-- **Theorem 2.8(2)** [thm:necessity-goodness]: the converse. -/
theorem theorem_2_8_2 (h : M.NecImpGood) :
    M.NonDegeneracy ∧ M.CommonConditions ∧ M.NoNecessaryEvil := by
  have htop : M.Good ⊤' := h _ (valid_box.2 valid_top)
  refine ⟨⟨⊤', (good_iff.1 htop).ne'⟩, fun _ φ hφ => ?_, fun φ hφ => (good_iff.1 (h φ hφ)).le⟩
  -- `φ` follows from `⊤`, so it is a necessary truth, and it is good
  have : M ⊨ φ := fun w => valid_box_imp.1 (hφ ⊤' (good_iff.1 htop).ne') w sat_top
  exact (good_iff.1 (h φ (valid_box.2 this))).ne'

/-- **Theorem 2.8(3)** [thm:necessity-goodness], first part: (MV) implies (DN). -/
theorem MV.dn (h : M.MV) : M.DN := fun φ => h.val_eq fun w => by simp

/-- (MV): the values of all formulas lie between those of `¬φ` and `φ`, if `φ` is necessary. -/
theorem MV.bounds (h : M.MV) (hφ : M ⊨ φ) (χ : Fml) :
    M.val (∼φ) ≤ M.val χ ∧ M.val χ ≤ M.val φ :=
  ⟨h _ _ (valid_box_imp.2 fun w hw => absurd (hφ w) (sat_neg.1 hw)),
   h _ _ (valid_box_imp.2 fun w _ => hφ w)⟩

/-- **Theorem 2.8(3)** [thm:necessity-goodness]. -/
theorem theorem_2_8_3 (h : M.MV) : M.DN ∧ M.CommonConditions ∧ M.NoNecessaryEvil := by
  refine ⟨h.dn, ?_, fun φ hφ => (h.bounds (valid_box.1 hφ) (∼φ)).2⟩
  rintro ⟨ψ, hψ⟩ φ hφ hneut
  -- `φ` follows from `ψ` and from `¬ψ`, so it is a necessary truth
  have hψ' : M.val (∼ψ) ≠ M.val (∼(∼ψ)) := by rw [h.dn ψ]; exact hψ.symm
  have hnec : M ⊨ φ := fun w => by
    by_cases hw : M.Sat w ψ
    · exact valid_box_imp.1 (hφ ψ hψ) w hw
    · exact valid_box_imp.1 (hφ (∼ψ) hψ') w (sat_neg.2 hw)
  -- if `φ` were neutral, all values would coincide, and `ψ` would be neutral
  have b₁ := h.bounds hnec ψ
  have b₂ := h.bounds hnec (∼ψ)
  rw [← hneut] at b₁ b₂
  exact hψ ((le_antisymm b₁.2 b₁.1).trans (le_antisymm b₂.2 b₂.1).symm)

/-- After Theorem 2.8 and Section 4.2: given (MV), Non-Degeneracy and Necessity Implies Goodness
are equivalent. -/
theorem MV.nonDegeneracy_iff (h : M.MV) : M.NonDegeneracy ↔ M.NecImpGood :=
  ⟨fun hn => necImpGood_of_principles hn (theorem_2_8_3 h).2.1 (theorem_2_8_3 h).2.2,
   fun hn => (theorem_2_8_2 hn).1⟩

/-- By (2) of Theorem 2.8, the three principles together are exactly as strong as Necessity Implies
Goodness (text after the theorem). -/
theorem necImpGood_iff :
    M.NecImpGood ↔ M.NonDegeneracy ∧ M.CommonConditions ∧ M.NoNecessaryEvil :=
  ⟨theorem_2_8_2, fun h => necImpGood_of_principles h.1 h.2.1 h.2.2⟩

/-! ### The text around Theorem 2.8 -/

/-- Section 2.4, after Definition 2.7: given (DN), No Necessary Evil excludes an evil formula that
every good formula requires. -/
theorem no_evil_required_by_all_goods (hDN : M.DN) (h : M.NoNecessaryEvil) :
    ¬ ∃ φ, M.Evil φ ∧ ∀ ψ, M.Good ψ → M ⊨ □(ψ ➝ φ) := by
  rintro ⟨φ, hφ, hall⟩
  -- `¬φ` is good, so `φ` follows from its own negation and is a necessary truth
  have h₁ := valid_box_imp.1 (hall (∼φ) (hDN.evil_iff_good_neg.1 hφ))
  have h₂ : M ⊨ φ := fun w => by
    by_contra hw; exact hw (h₁ w (sat_neg.2 hw))
  exact not_evil_iff.2 (h φ (valid_box.2 h₂)) hφ

/-- Section 2.4, after Definition 2.7: given (DN), the stronger claim "[t]hat no good formula at all
requires an evil one" says that no two goods are incompatible. -/
theorem no_good_requires_evil_iff (hDN : M.DN) :
    (∀ φ ψ, M.Good φ → M.Evil ψ → ¬ M ⊨ □(φ ➝ ψ)) ↔
      ∀ φ ψ, M.Good φ → M.Good ψ → ∃ w, M.Sat w φ ∧ M.Sat w ψ := by
  constructor
  · intro h φ ψ hφ hψ
    by_contra hne
    refine h φ (∼ψ) hφ (hDN.good_iff_evil_neg.1 hψ) (valid_box_imp.2 fun w hw => ?_)
    exact sat_neg.2 fun hw' => hne ⟨w, hw, hw'⟩
  · intro h φ ψ hφ hψ himp
    obtain ⟨w, h₁, h₂⟩ := h φ (∼ψ) hφ (hDN.evil_iff_good_neg.1 hψ)
    exact sat_neg.1 h₂ (valid_box_imp.1 himp w h₁)

/-- Text at Figure 1: if a necessary truth is neutral, then every formula is, by Common
Conditions. -/
theorem neutrality_spreads (h : M.CommonConditions) (hφ : M ⊨ □φ) (hn : M.Neutral φ) (ψ : Fml) :
    M.Neutral ψ := by
  by_contra hψ
  exact h ⟨ψ, not_neutral_iff.1 hψ⟩ φ
    (fun χ _ => valid_box_imp.2 fun w _ => valid_box.1 hφ w) (neutral_iff.1 hn)

/-- After Theorem 2.8: given (DN), Common Conditions applies to necessary truths only, "because
whatever follows both from a formula and from its negation is one". -/
theorem commonCondition_is_necessary (hDN : M.DN) (hn : M.NonDegeneracy)
    (hφ : ∀ ψ, M.val ψ ≠ M.val (∼ψ) → M ⊨ □(ψ ➝ φ)) : M ⊨ □φ := by
  obtain ⟨ψ, hψ⟩ := hn
  refine valid_box.2 fun w => ?_
  by_cases hw : M.Sat w ψ
  · exact valid_box_imp.1 (hφ ψ hψ) w hw
  · refine valid_box_imp.1 (hφ (∼ψ) ?_) w (sat_neg.2 hw)
    rw [hDN ψ]; exact hψ.symm

/-- After Theorem 2.8: given Common Conditions and No Necessary Evil, four conditions are
equivalent. -/
theorem one_good_necessary_truth_is_enough (h₂ : M.CommonConditions) (h₃ : M.NoNecessaryEvil) :
    List.TFAE [∀ φ, M ⊨ □φ → M.Good φ, ∃ φ, M ⊨ □φ ∧ M.Good φ, ∃ φ, M.Good φ,
      M.NonDegeneracy] := by
  tfae_have 1 → 2 := fun h => ⟨⊤', valid_box.2 valid_top, h _ (valid_box.2 valid_top)⟩
  tfae_have 2 → 3 := fun ⟨φ, _, h⟩ => ⟨φ, h⟩
  tfae_have 3 → 4 := fun ⟨φ, h⟩ => ⟨φ, (good_iff.1 h).ne'⟩
  tfae_have 4 → 1 := fun h => necImpGood_of_principles h h₂ h₃
  tfae_finish

/-- After Theorem 2.8: if `φ` is good in `M`, then `◇δ(φ)` holds at every world of `M`. -/
theorem valid_dia_good (h : M.Good φ) : M ⊨ ◇(δ φ) := fun w => sat_dia.2 ⟨w, h w⟩

/-- After Theorem 2.8: given (MV), whatever follows from a good formula is good. -/
theorem MV.good_of_imp (h : M.MV) (hφ : M.Good φ) (himp : ∀ w, M.Sat w φ → M.Sat w ψ) :
    M.Good ψ := by
  rw [good_iff] at *
  calc M.val (∼ψ) ≤ M.val (∼φ) := h _ _ (valid_box_imp.2 fun w => by
          rw [sat_neg, sat_neg]; exact mt (himp w))
    _ < M.val φ := hφ
    _ ≤ M.val ψ := h _ _ (valid_box_imp.2 himp)

/-! ### Independence of the three principles (text after Theorem 2.8) -/

/-- If all propositions have the same value, only Non-Degeneracy fails. -/
theorem only_nonDegeneracy_fails (h : ∀ p q : M.Prp, M.A p = M.A q) :
    ¬ M.NonDegeneracy ∧ M.CommonConditions ∧ M.NoNecessaryEvil := by
  have hn : ¬ M.NonDegeneracy := fun ⟨φ, hφ⟩ => hφ (h _ _)
  exact ⟨hn, fun h' => absurd h' hn, fun φ _ => (h _ _).le⟩

/-- If all necessary and all impossible propositions have one value, and some contingent formula is
better than its negation, only Common Conditions fails. -/
theorem only_commonConditions_fails (c : V)
    (hnec : ∀ p : M.Prp, (∀ w ∈ M.W, p ∈ w) → M.A p = c)
    (himp : ∀ p : M.Prp, (∀ w ∈ M.W, p ∉ w) → M.A p = c)
    (hφ : M.val (∼φ) < M.val φ) :
    M.NonDegeneracy ∧ ¬ M.CommonConditions ∧ M.NoNecessaryEvil := by
  have key : ∀ χ, M ⊨ χ → M.val χ = M.val (∼χ) := fun χ hχ => by
    have h₁ : M.val χ = c := hnec _ fun w hw => hχ ⟨w, hw⟩
    have h₂ : M.val (∼χ) = c := himp _ fun w hw h => (M.neg_mem w hw _).1 h (hχ ⟨w, hw⟩)
    rw [h₁, h₂]
  refine ⟨⟨φ, hφ.ne'⟩, fun h => ?_, fun χ hχ => (key χ (valid_box.1 hχ)).ge⟩
  exact h ⟨φ, hφ.ne'⟩ ⊤' (fun ψ _ => valid_box_imp.2 fun w _ => sat_top) (key _ valid_top)

variable (M) in
/-- The model with the reversed order of values.  The operations `good` and `evil` change places,
as the clauses of Definition 2.1 require. -/
def reverse : Model.{u} Vᵒᵈ where
  toFrame := M.toFrame
  good := M.evil
  evil := M.good
  neut := M.neut
  I := M.I
  Iwit := M.Iwit
  A := fun p => OrderDual.toDual (M.A p)
  good_mem := fun w hw p => (M.evil_mem w hw p).trans Iff.rfl
  evil_mem := fun w hw p => (M.good_mem w hw p).trans Iff.rfl
  neut_mem := fun w hw p => (M.neut_mem w hw p).trans OrderDual.toDual_inj.symm

/-- Exchange `δ` and `ε`. -/
def _root_.AL.Fml.swap : Fml → Fml
  | .var n => .var n
  | .wit => .wit
  | .neg φ => ∼φ.swap
  | .or φ ψ => φ.swap ⋎ ψ.swap
  | .box φ => □φ.swap
  | .good φ => ε φ.swap
  | .evil φ => δ φ.swap
  | .neut φ => η φ.swap

theorem _root_.AL.Fml.swap_swap (φ : Fml) : φ.swap.swap = φ := by
  induction φ <;> simp_all [Fml.swap]

theorem den_reverse (φ : Fml) : M.reverse.den φ = M.den φ.swap := by
  induction φ with
  | var n => rfl
  | wit => rfl
  | neg φ ih => exact congrArg M.neg ih
  | or φ ψ ih₁ ih₂ => exact congrArg₂ M.or ih₁ ih₂
  | box φ ih => exact congrArg M.nec ih
  | good φ ih => exact congrArg M.evil ih
  | evil φ ih => exact congrArg M.good ih
  | neut φ ih => exact congrArg M.neut ih

theorem val_reverse (φ : Fml) : M.reverse.val φ = OrderDual.toDual (M.val φ.swap) :=
  congrArg (fun p => OrderDual.toDual (M.A p)) (den_reverse φ)

theorem valid_reverse (φ : Fml) : M.reverse ⊨ φ ↔ M ⊨ φ.swap := by
  constructor
  · intro h w; have := h w; unfold Sat at *; rwa [den_reverse] at this
  · intro h w; have := h w; unfold Sat at *; rwa [den_reverse]

/-- If the order of values is reversed in a model that satisfies all three principles, only No
Necessary Evil fails. -/
theorem only_noNecessaryEvil_fails (h₁ : M.NonDegeneracy) (h₂ : M.CommonConditions)
    (h₃ : M.NoNecessaryEvil) :
    M.reverse.NonDegeneracy ∧ M.reverse.CommonConditions ∧ ¬ M.reverse.NoNecessaryEvil := by
  have hne : ∀ χ, M.reverse.val χ ≠ M.reverse.val (∼χ) ↔ M.val χ.swap ≠ M.val (∼χ.swap) :=
    fun χ => by rw [val_reverse, val_reverse]; exact not_congr OrderDual.toDual_inj
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := h₁
    exact ⟨φ.swap, (hne _).2 (by rwa [Fml.swap_swap])⟩
  · intro _ φ hφ
    refine (hne φ).2 (h₂ h₁ _ fun ψ hψ => ?_)
    have := hφ ψ.swap ((hne _).2 (by rwa [Fml.swap_swap]))
    rw [valid_reverse] at this
    simpa [Fml.swap, Fml.imp, Fml.swap_swap] using this
  · intro h
    have htop : M.Good ⊤' := necImpGood_of_principles h₁ h₂ h₃ _ (valid_box.2 valid_top)
    have := h ⊤' (valid_box.2 valid_top)
    rw [val_reverse, val_reverse, OrderDual.toDual_le_toDual] at this
    exact absurd (good_iff.1 htop) (not_lt.2 this)

end Model

end AL
