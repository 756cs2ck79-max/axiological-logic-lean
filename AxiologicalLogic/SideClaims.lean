import AxiologicalLogic.Range
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Side claims of Sections 2 to 5 that need hyperintensional models

In a *syntactic model* the propositions are the formulas themselves, `⟦φ⟧ = φ`, and the value assignment is
an arbitrary function on formulas.  These models show what fails without (DN).

The file also has the independence of the three principles of Section 2.4, a model in which the minima and
maxima of Lemma 3.15 do not exist, an intended model with a neutral proposition that no formula expresses,
the claim on the factive compound `δ^f` (Section 2.3), the claim that it is good that goodness is
exemplified (Section 2.4), the remark on the weaker principle for value gaps (Section 5.5.3), and the
representation of the scale of values by ordinals or by the unit interval (Section 2.2).
-/

namespace AL

universe u v

/-! ### Syntactic models -/

section Syntactic

variable {V : Type v} [LinearOrder V] {S : Type u}

/-- Truth of a formula at an index `s`, given the truth values of the variables and of `𝔤` at the indices
and the values of formulas. -/
def SynSat (a : S → ℕ → Prop) (g : S → Prop) (A : Fml → V) : Fml → S → Prop
  | .var n, s => a s n
  | .wit, s => g s
  | .neg φ, s => ¬ SynSat a g A φ s
  | .or φ ψ, s => SynSat a g A φ s ∨ SynSat a g A ψ s
  | .box φ, _ => ∀ s', SynSat a g A φ s'
  | .good φ, _ => A (∼φ) < A φ
  | .evil φ, _ => A φ < A (∼φ)
  | .neut φ, _ => A φ = A (∼φ)

/-- The *syntactic model* with the propositions `Fml` and the value assignment `A`. -/
def syntacticModel [Nonempty S] (a : S → ℕ → Prop) (g : S → Prop) (A : Fml → V) : Model.{0} V where
  Prp := Fml
  neg := .neg
  or := .or
  nec := .box
  good := .good
  evil := .evil
  neut := .neut
  I := .var
  Iwit := .wit
  A := A
  W := Set.range fun s => {φ | SynSat a g A φ s}
  nonempty := Set.range_nonempty _
  neg_mem := by rintro _ ⟨s, rfl⟩ φ; exact Iff.rfl
  or_mem := by rintro _ ⟨s, rfl⟩ φ ψ; exact Iff.rfl
  nec_mem := by
    rintro _ ⟨s, rfl⟩ φ
    exact ⟨by rintro h _ ⟨s', rfl⟩; exact h s', fun h s' => h _ ⟨s', rfl⟩⟩
  good_mem := by rintro _ ⟨s, rfl⟩ φ; exact Iff.rfl
  evil_mem := by rintro _ ⟨s, rfl⟩ φ; exact Iff.rfl
  neut_mem := by rintro _ ⟨s, rfl⟩ φ; exact Iff.rfl

variable [Nonempty S] {a : S → ℕ → Prop} {g : S → Prop} {A : Fml → V}

@[simp] theorem den_syntactic (φ : Fml) : (syntacticModel a g A).den φ = φ := by
  induction φ with
  | var | wit => rfl
  | neg φ ih => exact congrArg Fml.neg ih
  | or φ ψ ih₁ ih₂ => exact congrArg₂ Fml.or ih₁ ih₂
  | box φ ih => exact congrArg Fml.box ih
  | good φ ih => exact congrArg Fml.good ih
  | evil φ ih => exact congrArg Fml.evil ih
  | neut φ ih => exact congrArg Fml.neut ih

theorem val_syntactic (φ : Fml) : (syntacticModel a g A).val φ = A φ :=
  congrArg A (den_syntactic φ)

theorem Fml.ne_neg_neg (φ : Fml) : φ ≠ ∼(∼φ) := fun h => by
  have := congrArg sizeOf h
  simp only [Fml.neg.sizeOf_spec] at this
  omega

/-- Section 2.3: "Hyperintensionality permits `⟦¬¬φ⟧ ≠ ⟦φ⟧`; (DN) requires only that the two propositions
have the same value." -/
theorem dn_without_identity (c : V) : ∃ M : Model.{0} V, M.DN ∧ ∀ φ, M.den (∼(∼φ)) ≠ M.den φ := by
  refine ⟨syntacticModel (S := Unit) (fun _ _ => True) (fun _ => True) fun _ => c, fun φ => rfl,
    fun φ => ?_⟩
  rw [den_syntactic, den_syntactic]
  exact (Fml.ne_neg_neg φ).symm

open Classical in
/-- Section 2.3: (DN) "does not follow from the clauses for `δ`, `ε` and `η`".  If
`A⟦p⟧ > A⟦¬p⟧ > A⟦¬¬p⟧`, both `δ(p)` and `δ(¬p)` hold, and `ε(p) ↔ δ(¬p)` fails at every world.  Such a model
exists over every scale with three values. -/
theorem without_dn {x y z : V} (hxy : x < y) (hyz : y < z) : ∃ M : Model.{0} V, ¬ M.DN ∧
    M ⊨ δ (Fml.var 0) ∧ M ⊨ δ (∼(Fml.var 0)) ∧
      ∀ w, ¬ M.Sat w (ε (Fml.var 0) ⭤ δ (∼(Fml.var 0))) := by
  let A : Fml → V := fun φ => if φ = .var 0 then z else if φ = ∼(.var 0) then y else x
  let M := syntacticModel (S := Unit) (fun _ _ => True) (fun _ => True) A
  have h₀ : M.val (.var 0) = z := by rw [val_syntactic]; simp [A]
  have h₁ : M.val (∼(.var 0)) = y := by rw [val_syntactic]; simp [A]
  have h₂ : M.val (∼(∼(.var 0))) = x := by rw [val_syntactic]; simp [A]
  have hb := Model.both_good_of_lt (M := M) (φ := .var 0) (by rw [h₀, h₁]; exact hyz)
    (by rw [h₁, h₂]; exact hxy)
  refine ⟨M, fun h => ?_, hb.1, hb.2, fun w h => ?_⟩
  · have := h (.var 0)
    rw [h₂, h₀] at this
    exact absurd this (hxy.trans hyz).ne
  · rw [Model.sat_iff] at h
    have h' := h.2 (hb.2 w)
    rw [Model.sat_evil, h₀, h₁] at h'
    exact lt_asymm h' hyz

open Classical in
/-- Section 4.6, soundness of A3 (`η(φ) ↔ η(¬φ)`): the text uses (DN) and the symmetry of equality.  The
symmetry of equality alone is not enough: over every scale with two values there is a model without (DN) in
which `η(p) ↔ η(¬p)` fails at every world. -/
theorem a3_fails_without_dn {x y : V} (h : x < y) : ∃ M : Model.{0} V, ¬ M.DN ∧
    ∀ w, ¬ M.Sat w (η (Fml.var 0) ⭤ η (∼(Fml.var 0))) := by
  let A : Fml → V := fun φ => if φ = ∼(∼(.var 0)) then x else y
  let M := syntacticModel (S := Unit) (fun _ _ => True) (fun _ => True) A
  have h₀ : M.val (.var 0) = y := by rw [val_syntactic]; simp [A]
  have h₁ : M.val (∼(.var 0)) = y := by rw [val_syntactic]; simp [A]
  have h₂ : M.val (∼(∼(.var 0))) = x := by rw [val_syntactic]; simp [A]
  refine ⟨M, fun hDN => ?_, fun w hw => ?_⟩
  · have := hDN (.var 0)
    rw [h₂, h₀] at this
    exact h.ne this
  · rw [Model.sat_iff, Model.sat_neut, Model.sat_neut, h₀, h₁, h₂] at hw
    exact h.ne' (hw.1 rfl)

/-- The value of `φ ∨ pₙ` is `n`, that of `φ ∨ ¬pₙ` is `-n`, and `¬¬φ` has the value of `φ`. -/
def unboundedValue : Fml → ℤ
  | .neg (.neg φ) => unboundedValue φ
  | .or _ (.var n) => n
  | .or _ (.neg (.var n)) => -n
  | _ => 0

/-- Lemma 3.15 presupposes that the minimum and the maximum of `φ^⇒` exist.  (MV) guarantees this
(`Model.MV.min_max_exist`), but (DN) does not: here is a model with (DN) in which they exist for no
formula. -/
theorem min_max_need_not_exist : ∃ M : Model.{0} ℤ, M.DN ∧ ∀ φ,
    (¬ ∃ c, M.IsMin (M.conseq φ) c) ∧ ¬ ∃ c, M.IsMax (M.conseq φ) c := by
  let M := syntacticModel (S := Unit) (fun _ _ => True) (fun _ => True) unboundedValue
  have hor : ∀ φ χ, (φ ⋎ χ) ∈ M.conseq φ := fun φ χ =>
    Model.valid_box.2 fun w => Model.sat_imp.2 fun h => Model.sat_or.2 (Or.inl h)
  refine ⟨M, fun φ => ?_, fun φ => ⟨?_, ?_⟩⟩
  · rw [val_syntactic, val_syntactic, unboundedValue]
  · rintro ⟨v, _, h⟩
    have := h _ (hor φ (∼(.var (v.natAbs + 1))))
    rw [val_syntactic (φ ⋎ _), unboundedValue] at this
    omega
  · rintro ⟨v, _, h⟩
    have := h _ (hor φ (.var (v.natAbs + 1)))
    rw [val_syntactic (φ ⋎ _), unboundedValue] at this
    omega

end Syntactic

/-! ### Independence of the three principles (Section 2.4) -/

/-- After Theorem 2.8: the three principles are exactly as strong as Necessity Implies Goodness, "and none
of them follows from the other two".  The models are of the kinds that the text describes. -/
theorem three_principles_independent :
    (∃ M : Model.{0} ℕ, ¬ M.NonDegeneracy ∧ M.CommonConditions ∧ M.NoNecessaryEvil) ∧
      (∃ M : Model.{0} ℕ, M.NonDegeneracy ∧ ¬ M.CommonConditions ∧ M.NoNecessaryEvil) ∧
      ∃ M : Model.{0} ℕᵒᵈ, M.NonDegeneracy ∧ M.CommonConditions ∧ ¬ M.NoNecessaryEvil := by
  refine ⟨⟨intensional (fun _ : Set (Fin 2) => 0) (fun _ => ∅) ∅,
      Model.only_nonDegeneracy_fails fun _ _ => rfl⟩, ⟨intensional (onTwo 1 0 2 1) (fun _ => {0}) {0},
      Model.only_commonConditions_fails 1 (fun S hS => ?_) (fun S hS => ?_) (φ := 𝔤) ?_⟩, ?_⟩
  · have : S = Set.univ := Set.eq_univ_of_forall fun w => hS _ ⟨w, rfl⟩
    rw [this]; exact onTwo_univ 1 0 2 1
  · have : S = (∅ : Set (Fin 2)) := Set.eq_empty_of_forall_notMem fun w => hS _ ⟨w, rfl⟩
    rw [this]; exact onTwo_empty 1 0 2 1
  · change onTwo 1 0 2 1 ({0} : Set (Fin 2))ᶜ < onTwo 1 0 2 1 {0}
    rw [compl_singleton_zero, onTwo_one, onTwo_zero]; decide
  · have h := modelOne_intended.principles
    exact ⟨modelOne.reverse, Model.only_noNecessaryEvil_fails h.1 h.2.1 h.2.2⟩

/-! ### A neutral proposition that is not expressible (Sections 2.5 and 3.1) -/

open Classical in
/-- The conditions on intended models concern the propositions that are expressible by formulas.  So "no
proposition is neutral" (Section 1, Proposition 3.1) holds for these, and not for every proposition of every
intended model (`Expressible.lean`).  In the model of this theorem all atoms express `{w₁, w₂}`, and the
value of a set of worlds is the number of its members among `w₁` and `w₂`; the model is intended and
satisfies (MV) even for all propositions, but `{w₁}`, which is not expressible, is neutral. -/
theorem unexpressed_neutral_proposition : ∃ M : Model.{0} ℕ, M.Intended ∧ M.toFrame.PMV M.A ∧
    ∃ p : M.Prp, M.toFrame.NeutralOn M.A p := by
  let a : Set (Fin 3) → ℕ := fun S => (if 0 ∈ S then 1 else 0) + if 1 ∈ S then 1 else 0
  let g : Set (Fin 3) := {0, 1}
  have hmono : Monotone a := fun S T hST => by
    have h₀ : (0 : Fin 3) ∈ S → 0 ∈ T := fun h => hST h
    have h₁ : (1 : Fin 3) ∈ S → 1 ∈ T := fun h => hST h
    by_cases h : (0 : Fin 3) ∈ S <;> by_cases h' : (1 : Fin 3) ∈ S <;> simp [a, h, h', h₀, h₁]
  have key : ∀ φ, (0 : Fin 3) ∈ dens a (fun _ => g) g φ ↔ 1 ∈ dens a (fun _ => g) g φ := by
    intro φ
    induction φ with
    | var n => simp [g]
    | wit => simp [g]
    | neg φ ih => simp [ih]
    | or φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
    | box φ _ | good φ _ | evil φ _ | neut φ _ => exact Iff.rfl
  have hideal : (intensional a (fun _ => g) g).IdealAt (hat _ _ _ 0) := fun φ => by
    rw [sat_hat, intensional_good_iff]
    have hk := key φ
    by_cases h : (0 : Fin 3) ∈ dens a (fun _ => g) g φ
    · simp [a, h, hk.1 h]
    · simp [a, h, mt hk.2 h]
  have hI := hideal.hasIdeal intensional_dn
  have hMV : (intensional a (fun _ => g) g).MV := intensional_mv hmono
  refine ⟨_, ⟨intensional_dn, hMV.nonDegeneracy_iff.2 hI.nig, hI.dist, hMV,
    intensional_witContingent ⟨0, by simp [g]⟩ fun h => ?_⟩, intensional_pmv hmono _ _,
    ({0} : Set (Fin 3)), ?_⟩
  · have : (2 : Fin 3) ∈ g := h ▸ Set.mem_univ _
    simp [g] at this
  · change a {0} = a ({0} : Set (Fin 3))ᶜ
    simp [a]

/-! ### The factive compound (Section 2.3) -/

section Factive

variable {V : Type v} [LinearOrder V]

/-- `δ^f(φ) := δ(φ) ∧ φ`. -/
def Fml.factive (φ : Fml) : Fml := δ φ ⋏ φ

/-- `δ^f` is "true exactly when `φ` is true and its truth is more valuable than its falsity". -/
theorem sat_factive {M : Model.{u} V} {w : M.W} {φ : Fml} :
    M.Sat w φ.factive ↔ M.Sat w φ ∧ M.val (∼φ) < M.val φ := by
  rw [Fml.factive, Model.sat_and, Model.sat_good, and_comm]

/-- "Suppose … that `φ` is good but false at a world and that `ψ` is true there but evil.  In an intended
model `φ ∨ ψ` is then good, and it is true at that world; so `δ^f(φ ∨ ψ)` holds there although neither
`δ^f(φ)` nor `δ^f(ψ)` does." -/
theorem factive_distribution_fails {M : Model.{u} V} (hM : M.Intended) {φ ψ : Fml} {w : M.W}
    (h₁ : M.Good φ) (h₂ : ¬ M.Sat w φ) (h₃ : M.Sat w ψ) (h₄ : M.Evil ψ) :
    M.Sat w (φ ⋎ ψ).factive ∧ ¬ M.Sat w φ.factive ∧ ¬ M.Sat w ψ.factive := by
  refine ⟨?_, fun h => h₂ (sat_factive.1 h).1, fun h => ?_⟩
  · rw [Fml.factive, Model.sat_and, Model.sat_good_iff_good, Model.sat_or]
    exact ⟨hM.hasIdeal.good_or.2 (Or.inl h₁), Or.inr h₃⟩
  · exact lt_asymm (sat_factive.1 h).2 (Model.evil_iff.1 h₄)

/-- The situation occurs: in every intended model, at every world at which `𝔤`, if it is good, or `¬𝔤`, if
that is good, fails.  Such a world exists because `𝔤` is contingent. -/
theorem factive_example {M : Model.{u} V} (hM : M.Intended) : ∃ (φ ψ : Fml) (w : M.W),
    M.Good φ ∧ ¬ M.Sat w φ ∧ M.Sat w ψ ∧ M.Evil ψ := by
  obtain ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩ := hM.wit
  have hdn := hM.hasIdeal.dn
  by_cases hg : M.Good 𝔤
  · exact ⟨𝔤, ∼𝔤, w₂, hg, h₂, Model.sat_neg.2 h₂, hdn.good_iff_evil_neg.1 hg⟩
  · have hg' : M.Good (∼𝔤) := hM.hasIdeal.good_neg.2 hg
    exact ⟨∼𝔤, 𝔤, w₁, hg', fun h => Model.sat_neg.1 h h₁, h₁, hdn.evil_iff_good_neg.2 hg'⟩

end Factive

/-! ### Goodness is exemplified (Section 2.4) -/

/-- "In intended models … whatever follows from a good is good, by (MV).  If we read this for all
propositions … it is good that goodness is exemplified, in the sense that some good proposition is true;
for this follows from each good proposition."  Here `e` is a proposition that belongs to a world iff some
good proposition does. -/
theorem good_that_goodness_is_exemplified {F : Frame.{u}} {V : Type v} [LinearOrder V] {A : F.Prp → V}
    (h : F.PMV A) {e : F.Prp} (he : ∀ w ∈ F.W, e ∈ w ↔ ∃ q ∈ w, F.GoodOn A q)
    (hsome : ∃ p, F.GoodOn A p) : F.GoodOn A e := by
  obtain ⟨p, hp⟩ := hsome
  exact Frame.PMV.good_of_follows h hp fun w hw hpw => (he w hw).2 ⟨p, hpw, hp⟩

/-! ### Value gaps and the principle for alternatives that share a good part (Section 5.5.3) -/

section SharedPart

variable {V : Type v} [LinearOrder V]

/-- The formulas `p`, `¬¬p`, `¬¬¬¬p`, … for the variable `p = var 0`. -/
inductive GapFml : Fml → Prop
  | base : GapFml (.var 0)
  | step {φ : Fml} : GapFml φ → GapFml (∼(∼φ))

theorem gapFml_neg_neg {φ : Fml} : GapFml (∼(∼φ)) ↔ GapFml φ := by
  refine ⟨fun h => ?_, .step⟩
  cases h with
  | step h => exact h

open Classical in
/-- "It excludes a value gap of `χ` **only on the further assumption** that `φ ∧ χ` then has a value gap as
well."  Without the assumption it does not: there is a partial value assignment that satisfies (DN), makes
some proposition good, gives every necessary proposition without a gap the greatest value, and satisfies
the principle, although some proposition has a value gap. -/
theorem shared_good_part_allows_gaps {x y z : V} (hxy : x < y) (hyz : y < z) :
    ∃ (F : Frame.{0}) (A : F.Prp → Option V), PartialDN A ∧ (∃ p, PGood A p) ∧ (∃ p, Gap A p) ∧
      (∀ p, F.Necessary p → A p = some z) ∧
      ∀ p q r, PGood A p → PGood A q → ¬ PGood A r →
        ValLT (A (F.neg (F.or (F.neg p) (F.neg r)))) (A (F.neg (F.or (F.neg p) (F.neg q)))) := by
  -- two worlds; the variables and `𝔤` hold at one of them
  let sat : Fml → Bool → Prop := SynSat (fun s _ => s = true) (fun s => s = true) fun _ => x
  let F : Frame := (syntacticModel (S := Bool) (fun s _ => s = true) (fun s => s = true)
    fun _ => x).toFrame
  let A : Fml → Option V := fun φ => if GapFml φ then none else
    if ∀ s, sat φ s then some z else if ∀ s, ¬ sat φ s then some x else some y
  -- formulas in the gap are contingent
  have hgap : ∀ φ, GapFml φ → sat φ true ∧ ¬ sat φ false := fun φ h => by
    induction h with
    | base => exact ⟨rfl, Bool.false_ne_true⟩
    | step _ ih => exact ⟨fun h => h ih.1, fun h => h ih.2⟩
  have hnec : ∀ φ, (∀ s, sat φ s) → A φ = some z := fun φ h => by
    have : ¬ GapFml φ := fun hg => (hgap φ hg).2 (h false)
    simp [A, this, h]
  have himp : ∀ φ, (∀ s, ¬ sat φ s) → A φ = some x := fun φ h => by
    have h₁ : ¬ GapFml φ := fun hg => h true (hgap φ hg).1
    have h₂ : ¬ ∀ s, sat φ s := fun h' => h true (h' true)
    simp only [A, ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h]
  -- good are exactly the necessary formulas
  have hgood : ∀ φ : Fml, ValLT (A (∼φ)) (A φ) ↔ ∀ s, sat φ s := fun φ => by
    constructor
    · rintro ⟨b, c, hb, hc, hbc⟩
      by_contra hn
      have hcy : c ≤ y := by
        by_cases hg : GapFml φ
        · simp only [A, ite_eq_left hg] at hc; exact absurd hc (by simp)
        · simp only [A, ite_eq_right hg, ite_eq_right hn] at hc
          split at hc
          · rw [← Option.some.inj hc]; exact hxy.le
          · rw [← Option.some.inj hc]
      by_cases hi : ∀ s, ¬ sat φ s
      · rw [himp φ hi] at hc
        rw [hnec (∼φ) hi] at hb
        rw [← Option.some.inj hc, ← Option.some.inj hb] at hbc
        exact lt_asymm hbc (hxy.trans hyz)
      · -- `φ` and `¬φ` are contingent
        have hb' : y ≤ b := by
          have h₁ : ¬ ∀ s, ¬ sat (∼φ) s := fun h => hn fun s => not_not.1 (h s)
          by_cases hg : GapFml (∼φ)
          · simp only [A, ite_eq_left hg] at hb; exact absurd hb (by simp)
          · simp only [A, ite_eq_right hg, ite_eq_right h₁] at hb
            split at hb
            · rw [← Option.some.inj hb]; exact hyz.le
            · rw [← Option.some.inj hb]
        exact absurd hbc (not_lt.2 (hcy.trans hb'))
    · intro h
      exact ⟨x, z, himp (∼φ) fun s h' => h' (h s), hnec φ h, hxy.trans hyz⟩
  have hdn : ∀ φ : Fml, A (∼(∼φ)) = A φ := fun φ => by
    have h : ∀ s, sat (∼(∼φ)) s ↔ sat φ s := fun s => not_not
    simp only [A, gapFml_neg_neg, h]
  refine ⟨F, A, hdn, ⟨(⊤' : Fml), (hgood _).2 fun s => ?_⟩, ⟨Fml.var 0, ite_eq_left .base⟩,
    fun φ hφ => hnec φ fun s => hφ _ ⟨s, rfl⟩, fun φ ψ χ hφ hψ hχ => ?_⟩
  · exact Classical.em (sat (.var 0) s)
  · have hφ' := (hgood φ).1 hφ
    have hψ' := (hgood ψ).1 hψ
    have hχ' : ¬ ∀ s, sat χ s := fun h => hχ ((hgood χ).2 h)
    have h₁ : A (∼(∼φ ⋎ ∼ψ)) = some z := hnec _ fun s h => h.elim (· (hφ' s)) (· (hψ' s))
    have h₂ : ¬ ∀ s, sat (∼(∼φ ⋎ ∼χ)) s := fun h => hχ' fun s => by
      by_contra hn; exact h s (Or.inr hn)
    have h₃ : ¬ GapFml (∼(∼φ ⋎ ∼χ)) := fun h => by cases h
    change ValLT (A (∼(∼φ ⋎ ∼χ))) (A (∼(∼φ ⋎ ∼ψ)))
    rw [h₁]
    simp only [A, ite_eq_right h₃, ite_eq_right h₂]
    split
    · exact ⟨x, z, rfl, rfl, hxy.trans hyz⟩
    · exact ⟨y, z, rfl, rfl, hyz⟩

end SharedPart

/-! ### Representations of the scale of values (Section 2.2) -/

/-- Section 2.2: "a well-ordered scale `(V, ≤_V)` may be represented by order-embedding into ordinals, and a
countable one by order-embedding into `[0, 1]`".  This is the second claim.  Since the language is countable,
the values of its formulas in a model always form a countable scale. -/
theorem countable_scale_in_unit_interval (V : Type v) [LinearOrder V] [Countable V] :
    Nonempty (V ↪o Set.Icc (0 : ℝ) 1) :=
  Order.embedding_from_countable_to_dense V (Set.Icc (0 : ℝ) 1)

/-- The first claim, with its converse: a scale embeds into the ordinals iff it is well-ordered. -/
theorem scale_in_ordinals_iff (V : Type u) [LinearOrder V] :
    Nonempty (V ↪o Ordinal.{u}) ↔ WellFoundedLT V := by
  constructor
  · rintro ⟨f⟩
    exact f.ltEmbedding.wellFounded'
  · intro h
    have : IsWellOrder V (· < ·) := {}
    exact ⟨OrderEmbedding.ofStrictMono (fun x => Ordinal.typein (· < ·) x) fun x y hxy =>
      (Ordinal.typein_lt_typein _).2 hxy⟩

/-- So neither representation exists for every scale: the integers do not embed into the ordinals … -/
theorem integers_not_in_ordinals : ¬ Nonempty (ℤ ↪o Ordinal.{0}) := fun h => by
  have hw := (scale_in_ordinals_iff ℤ).1 h
  exact WellFounded.induction (C := fun _ => False) hw (0 : ℤ) fun n ih => ih (n - 1) (by omega)

/-- … and a well-order with more elements than there are real numbers does not embed into the unit
interval. -/
theorem large_scale_not_in_unit_interval :
    ¬ Nonempty ((Order.succ Cardinal.continuum.{0}).ord.ToType ↪o Set.Icc (0 : ℝ) 1) := by
  rintro ⟨f⟩
  have h₁ := Cardinal.mk_le_of_injective f.injective
  have h₂ : Cardinal.mk (Set.Icc (0 : ℝ) 1) ≤ Cardinal.continuum := by
    rw [← Cardinal.mk_real]; exact Cardinal.mk_set_le _
  rw [Cardinal.mk_ord_toType] at h₁
  exact absurd (h₁.trans h₂) (not_le.2 (Order.lt_succ _))

end AL
