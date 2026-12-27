import AxiologicalLogic.Principles
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Disjunction semantics, the Ideal World Theorem, absence of conflict and completion

Section 2.4.2 (Definition 2.9, conditions 1 to 3, the table of statuses), Theorem 2.12,
Definition 2.18 and Proposition 2.20.
-/

namespace AL

universe u v

namespace Model

variable {V : Type v} [LinearOrder V] (M : Model.{u} V)

/-! ### Definition 2.9 -/

/-- *Distribution*, the first clause of **Definition 2.9 (Disjunction Semantics)**
[def:distribution]. -/
def Distribution : Prop := ∀ (φ ψ : Fml) (w : M.W),
  M.Sat w (δ (φ ⋎ ψ)) ↔ M.val (∼φ) < M.val φ ∨ M.val (∼ψ) < M.val ψ

/-- The *clause for evil disjunctions*, the second clause of **Definition 2.9**
[def:distribution]. -/
def EvilClause : Prop := ∀ (φ ψ : Fml) (w : M.W),
  M.Sat w (ε (φ ⋎ ψ)) ↔ M.val φ < M.val (∼φ) ∧ M.val ψ < M.val (∼ψ)

/-- Condition 1 of Section 2.4.2, read as a condition on `M`. -/
def Condition1 : Prop := ∀ φ ψ, M ⊨ (δ (φ ⋏ ψ) ➝ δ (φ ⋎ ψ))

/-- Condition 2 of Section 2.4.2, read as a condition on `M`: some instance of the converse of
condition 1 is not valid. -/
def Condition2 : Prop := ∃ φ ψ, ¬ M ⊨ (δ (φ ⋎ ψ) ➝ δ (φ ⋏ ψ))

/-- Condition 3 of Section 2.4.2: no formula has two of the three statuses. -/
def Condition3 : Prop := ∀ φ,
  ¬ (M.Good φ ∧ M.Evil φ) ∧ ¬ (M.Good φ ∧ M.Neutral φ) ∧ ¬ (M.Evil φ ∧ M.Neutral φ)

variable {M} {φ ψ χ : Fml} {w : M.W}

/-- Distribution in the form in which Theorem 2.12 states it. -/
theorem distribution_iff :
    M.Distribution ↔ ∀ φ ψ, M.Good (φ ⋎ ψ) ↔ M.Good φ ∨ M.Good ψ := by
  simp only [Distribution, sat_good_iff_good, good_iff]
  exact ⟨fun h φ ψ => h φ ψ (Classical.arbitrary _), fun h φ ψ _ => h φ ψ⟩

theorem evilClause_iff :
    M.EvilClause ↔ ∀ φ ψ, M.Evil (φ ⋎ ψ) ↔ M.Evil φ ∧ M.Evil ψ := by
  simp only [EvilClause, sat_evil_iff_evil, evil_iff]
  exact ⟨fun h φ ψ => h φ ψ (Classical.arbitrary _), fun h φ ψ _ => h φ ψ⟩

theorem valid_good_imp_good : M ⊨ (δ φ ➝ δ ψ) ↔ (M.Good φ → M.Good ψ) := by
  rw [valid_imp]
  simp only [sat_good_iff_good]
  exact ⟨fun h => h (Classical.arbitrary _), fun h _ => h⟩

/-- Condition 3 holds in every model, because `≤` is a total order. -/
theorem condition3 : M.Condition3 := status_exclusive

/-! ### Conditions 1 to 3 and the clauses -/

/-- With (DN) and both clauses, a conjunction is good iff both conjuncts are. -/
theorem good_and_iff (hDN : M.DN) (hE : M.EvilClause) :
    M.Good (φ ⋏ ψ) ↔ M.Good φ ∧ M.Good ψ := by
  rw [Fml.and, ← hDN.evil_iff_good_neg, evilClause_iff.1 hE, ← hDN.good_iff_evil_neg,
    ← hDN.good_iff_evil_neg]

/-- Section 2.4.2, "Conditions 1–3 are necessary for the clauses": condition 1.  The proof uses
(DN), which the paper requires of every model. -/
theorem condition1_of_clauses (hDN : M.DN) (hD : M.Distribution) (hE : M.EvilClause) :
    M.Condition1 := fun φ ψ => valid_good_imp_good.2 fun h =>
  (distribution_iff.1 hD φ ψ).2 (Or.inl ((good_and_iff hDN hE).1 h).1)

/-- Section 2.4.2, "Conditions 1–3 are necessary for the clauses": condition 2.
**This needs Non-Degeneracy**, see `condition2_fails_of_degenerate`. -/
theorem condition2_of_clauses (hDN : M.DN) (hS : M.NonDegeneracy) (hD : M.Distribution)
    (hE : M.EvilClause) : M.Condition2 := by
  obtain ⟨φ, hφ⟩ := hS
  refine ⟨φ, ∼φ, fun h => ?_⟩
  have hgood : M.Good φ ∨ M.Good (∼φ) := by
    rcases trichotomy (M := M) φ with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (hDN.evil_iff_good_neg.1 h')
    · exact absurd (neutral_iff.1 h') hφ
  exact hDN.not_good_and_good_neg
    ((good_and_iff hDN hE).1 (valid_good_imp_good.1 h ((distribution_iff.1 hD _ _).2 hgood)))

/-- In a model in which every formula is neutral both clauses hold, and condition 2 fails.  So the
sentence "Conditions 1–3 are necessary for the clauses" presupposes Non-Degeneracy. -/
theorem condition2_fails_of_degenerate (h : ¬ M.NonDegeneracy) :
    M.Distribution ∧ M.EvilClause ∧ ¬ M.Condition2 := by
  have key : ∀ φ, M.val φ = M.val (∼φ) := fun φ => by
    by_contra hne; exact h ⟨φ, hne⟩
  have hg : ∀ φ, ¬ M.Good φ := fun φ hφ => (good_iff.1 hφ).ne' (key φ)
  have he : ∀ φ, ¬ M.Evil φ := fun φ hφ => (evil_iff.1 hφ).ne (key φ)
  refine ⟨distribution_iff.2 fun φ ψ => ?_, evilClause_iff.2 fun φ ψ => ?_, ?_⟩
  · simp [hg]
  · simp [he]
  · rintro ⟨φ, ψ, hne⟩
    exact hne (valid_good_imp_good.2 fun h' => absurd h' (hg _))

/-- Section 2.4.2, the table of statuses: the clauses, together with trichotomy, determine the
status of `φ ∨ ψ` from the statuses of `φ` and `ψ`.  The nine entries are listed row by row. -/
theorem status_table (hD : M.Distribution) (hE : M.EvilClause) (φ ψ : Fml) :
    (M.Good φ → M.Good ψ → M.Good (φ ⋎ ψ)) ∧
    (M.Good φ → M.Neutral ψ → M.Good (φ ⋎ ψ)) ∧
    (M.Good φ → M.Evil ψ → M.Good (φ ⋎ ψ)) ∧
    (M.Neutral φ → M.Good ψ → M.Good (φ ⋎ ψ)) ∧
    (M.Neutral φ → M.Neutral ψ → M.Neutral (φ ⋎ ψ)) ∧
    (M.Neutral φ → M.Evil ψ → M.Neutral (φ ⋎ ψ)) ∧
    (M.Evil φ → M.Good ψ → M.Good (φ ⋎ ψ)) ∧
    (M.Evil φ → M.Neutral ψ → M.Neutral (φ ⋎ ψ)) ∧
    (M.Evil φ → M.Evil ψ → M.Evil (φ ⋎ ψ)) := by
  have n : ∀ χ, M.Neutral χ ↔ ¬ M.Good χ ∧ ¬ M.Evil χ := fun χ => by
    have t := trichotomy (M := M) χ
    have e := status_exclusive (M := M) χ
    tauto
  have x : ∀ χ, M.Good χ → ¬ M.Evil χ := fun χ hg he => (status_exclusive χ).1 ⟨hg, he⟩
  have xφ := x φ
  have xψ := x ψ
  simp only [n, distribution_iff.1 hD φ ψ, evilClause_iff.1 hE φ ψ]
  clear n x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> tauto

/-! ### Theorem 2.12 (Ideal World) -/

variable (M) in
/-- The set `G_M` of the formulas that are good in `M` (Theorem 2.12). -/
def goodSet : Set Fml := {φ | M.Good φ}

variable (M) in
/-- The hypotheses of Theorem 2.12: (DN), Necessity Implies Goodness and Distribution. -/
structure HasIdeal : Prop where
  dn : M.DN
  nig : M.NecImpGood
  dist : M.Distribution

namespace HasIdeal

variable (h : M.HasIdeal)
include h

theorem good_or : M.Good (φ ⋎ ψ) ↔ M.Good φ ∨ M.Good ψ := distribution_iff.1 h.dist φ ψ

theorem good_of_valid (hφ : M ⊨ φ) : M.Good φ := h.nig φ (valid_box.2 hφ)

/-- **Theorem 2.12(1) (Ideal World)** [thm:ideal]: exactly one of `φ` and `¬φ` is good. -/
theorem _root_.AL.Model.theorem_2_12_1 (φ : Fml) :
    (φ ∈ M.goodSet ∧ ∼φ ∉ M.goodSet) ∨ (φ ∉ M.goodSet ∧ ∼φ ∈ M.goodSet) := by
  have h₁ : M.Good φ ∨ M.Good (∼φ) :=
    h.good_or.1 (h.good_of_valid fun w => by rw [sat_or, sat_neg]; exact em _)
  have h₂ : ¬ (M.Good φ ∧ M.Good (∼φ)) := h.dn.not_good_and_good_neg
  simp only [goodSet, Set.mem_ofPred_eq]
  tauto

theorem good_neg : M.Good (∼φ) ↔ ¬ M.Good φ := by
  have := theorem_2_12_1 h φ
  simp only [goodSet, Set.mem_ofPred_eq] at this
  tauto

/-- **Theorem 2.12(2) (Ideal World)** [thm:ideal]: closure under necessary implication. -/
theorem _root_.AL.Model.theorem_2_12_2 (hφ : φ ∈ M.goodSet) (himp : M ⊨ □(φ ➝ ψ)) :
    ψ ∈ M.goodSet :=
  (h.good_or.1 (h.nig _ himp)).resolve_left fun hn => h.good_neg.1 hn hφ

theorem good_of_imp (hφ : M.Good φ) (himp : ∀ w, M.Sat w φ → M.Sat w ψ) : M.Good ψ :=
  theorem_2_12_2 h hφ (valid_box_imp.2 himp)

/-- **Theorem 2.12(3) (Ideal World)** [thm:ideal], first part. -/
theorem _root_.AL.Model.theorem_2_12_3 (hφ : φ ∈ M.goodSet) (hψ : ψ ∈ M.goodSet) :
    φ ⋏ ψ ∈ M.goodSet := by
  by_contra hne
  have h₁ : M.Good (∼φ ⋎ ∼ψ) :=
    h.good_of_imp (h.good_neg.2 hne) fun w hw => by
      rw [sat_neg, sat_and] at hw; rw [sat_or, sat_neg, sat_neg]; tauto
  rcases h.good_or.1 h₁ with h' | h'
  · exact h.good_neg.1 h' hφ
  · exact h.good_neg.1 h' hψ

/-- **Theorem 2.12(3) (Ideal World)** [thm:ideal], second part: no formula that is false at every
world is good. -/
theorem _root_.AL.Model.theorem_2_12_3' (hχ : ∀ w, ¬ M.Sat w χ) : χ ∉ M.goodSet := fun hg => by
  have h₁ := h.good_of_imp (ψ := χ) hg fun w hw => absurd hw (hχ w)
  have h₂ := h.good_of_imp (ψ := ∼χ) hg fun w hw => absurd hw (hχ w)
  exact h.good_neg.1 h₂ h₁

theorem good_and : M.Good (φ ⋏ ψ) ↔ M.Good φ ∧ M.Good ψ :=
  ⟨fun hg => ⟨h.good_of_imp hg fun _ hw => (sat_and.1 hw).1,
    h.good_of_imp hg fun _ hw => (sat_and.1 hw).2⟩, fun hg => theorem_2_12_3 h hg.1 hg.2⟩

theorem good_conj (l : List Fml) (hl : ∀ φ ∈ l, M.Good φ) : M.Good (Fml.conj l) := by
  induction l with
  | nil => exact h.good_of_valid valid_top
  | cons φ l ih =>
    refine h.good_of_imp (theorem_2_12_3 h (hl φ (by simp)) (ih fun ψ hψ => hl ψ (by simp [hψ])))
      fun w hw => ?_
    rw [sat_and] at hw
    simpa using hw

/-- **Theorem 2.12(4) (Ideal World)** [thm:ideal]: every finite set of good formulas is satisfied at
some single world. -/
theorem _root_.AL.Model.theorem_2_12_4 (s : Finset Fml) (hs : ↑s ⊆ M.goodSet) :
    ∃ w, ∀ φ ∈ s, M.Sat w φ := by
  by_contra hne
  refine theorem_2_12_3' h (χ := Fml.conj s.toList) (fun w hw => hne ⟨w, fun φ hφ => ?_⟩)
    (h.good_conj _ fun φ hφ => hs (by simpa using hφ))
  exact sat_conj.1 hw φ (by simpa using hφ)

/-- **Theorem 2.12(5) (Ideal World)** [thm:ideal]: in a model with finitely many worlds the good
formulas are the truths of a single world. -/
theorem _root_.AL.Model.theorem_2_12_5 (hfin : M.W.Finite) :
    ∃ w₀ : M.W, ∀ φ, M.Good φ ↔ M.Sat w₀ φ := by
  have : Finite M.W := hfin
  have : Fintype M.W := Fintype.ofFinite _
  -- some world satisfies every good formula
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : M.W, ∀ φ, M.Good φ → M.Sat w₀ φ := by
    by_contra hne
    push Not at hne
    choose f hf₁ hf₂ using hne
    classical
    obtain ⟨w, hw⟩ := theorem_2_12_4 h (Finset.univ.image f) (by
      intro φ hφ
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hφ
      exact hf₁ w)
    exact hf₂ w (hw _ (Finset.mem_image_of_mem f (Finset.mem_univ w)))
  refine ⟨w₀, fun φ => ⟨hw₀ φ, fun hφ => ?_⟩⟩
  by_contra hg
  exact sat_neg.1 (hw₀ _ (h.good_neg.2 hg)) hφ

theorem evil_iff_not_good : M.Evil φ ↔ ¬ M.Good φ := by
  rw [h.dn.evil_iff_good_neg, h.good_neg]

/-- **Theorem 2.12(6) (Ideal World)** [thm:ideal]: the clause for evil disjunctions follows. -/
theorem _root_.AL.Model.theorem_2_12_6 (φ ψ : Fml) :
    M.Evil (φ ⋎ ψ) ↔ M.Evil φ ∧ M.Evil ψ := by
  rw [h.evil_iff_not_good, h.evil_iff_not_good, h.evil_iff_not_good, h.good_or, not_or]

/-- Remark 2.13: "the clause for evil disjunctions adds nothing to Distribution". -/
theorem evilClause : M.EvilClause := evilClause_iff.2 (theorem_2_12_6 h)

/-- No formula is neutral (compare Proposition 3.6). -/
theorem not_neutral : ¬ M.Neutral φ := fun hn => by
  have h₁ := status_exclusive (M := M) φ
  have h₂ : M.Good φ ∨ M.Evil φ := by rw [h.evil_iff_not_good]; exact em _
  tauto

theorem conditions : M.Condition1 ∧ M.Condition2 ∧ M.Condition3 :=
  ⟨condition1_of_clauses h.dn h.dist h.evilClause,
   condition2_of_clauses h.dn (theorem_2_8_2 h.nig).1 h.dist h.evilClause, condition3⟩

end HasIdeal

/-! ### Models whose good formulas are the truths of one world -/

variable (M) in
/-- `w₀` realizes the ideal of `M`: the good formulas are exactly the truths of `w₀`. -/
def IdealAt (w₀ : M.W) : Prop := ∀ φ, M.Good φ ↔ M.Sat w₀ φ

/-- The converse of Theorem 2.12(5): if the good formulas are the truths of one world, then Necessity
Implies Goodness and Distribution hold. -/
theorem IdealAt.hasIdeal {w₀ : M.W} (h : M.IdealAt w₀) (hDN : M.DN) : M.HasIdeal where
  dn := hDN
  nig := fun φ hφ => (h φ).2 (valid_box.1 hφ w₀)
  dist := distribution_iff.2 fun φ ψ => by rw [h, h, h, sat_or]

/-! ### Definition 2.18 (Intended Model) -/

variable (M) in
/-- `𝔤` is contingent in `M`: `I_M(𝔤)` belongs to some but not all worlds of `M`. -/
def WitContingent : Prop := (∃ w, M.Sat w 𝔤) ∧ ∃ w, ¬ M.Sat w 𝔤

variable (M) in
/-- **Definition 2.18 (Intended Model)** [def:intended]. -/
structure Intended : Prop where
  dn : M.DN
  nonDegeneracy : M.NonDegeneracy
  dist : M.Distribution
  mv : M.MV
  wit : M.WitContingent

/-- Section 2.5: every intended model satisfies Necessity Implies Goodness. -/
theorem Intended.nig (h : M.Intended) : M.NecImpGood :=
  h.mv.nonDegeneracy_iff.1 h.nonDegeneracy

theorem Intended.hasIdeal (h : M.Intended) : M.HasIdeal := ⟨h.dn, h.nig, h.dist⟩

/-- Section 2.5: every intended model satisfies the three principles of Section 2.4. -/
theorem Intended.principles (h : M.Intended) :
    M.NonDegeneracy ∧ M.CommonConditions ∧ M.NoNecessaryEvil := theorem_2_8_2 h.nig

/-- Section 2.5: "the definition would determine the same models if it required Necessity Implies
Goodness in place of Non-Degeneracy".  (DN) may also be left out, because (MV) implies it. -/
theorem intended_iff :
    M.Intended ↔ M.NecImpGood ∧ M.Distribution ∧ M.MV ∧ M.WitContingent :=
  ⟨fun h => ⟨h.nig, h.dist, h.mv, h.wit⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₃.dn, (theorem_2_8_2 h₁).1, h₂, h₃, h₄⟩⟩

/-! ### Proposition 2.20: absence of conflict and completion -/

variable (M) in
/-- A set of formulas *conflicts* in `M` when no world of `M` satisfies all its members. -/
def Conflicts (s : Set Fml) : Prop := ¬ ∃ w, ∀ φ ∈ s, M.Sat w φ

variable (M) in
/-- Condition (NC), *absence of conflict*: no finite (non-empty) set of good formulas conflicts. -/
def NC : Prop := ∀ s : Finset Fml, s.Nonempty → (∀ φ ∈ s, M.Good φ) → ¬ M.Conflicts s

variable (M) in
/-- Condition (CO), *completion*: a formula that conflicts with no good formula is good. -/
def CO : Prop := ∀ φ, (∀ ψ, M.Good ψ → ¬ M.Conflicts {φ, ψ}) → M.Good φ

variable (M) in
/-- (NC) for sets with at most `n` members. -/
def NCle (n : ℕ) : Prop :=
  ∀ s : Finset Fml, s.Nonempty → s.card ≤ n → (∀ φ ∈ s, M.Good φ) → ¬ M.Conflicts s

theorem NC.ncle (h : M.NC) (n : ℕ) : M.NCle n := fun s hs _ hg => h s hs hg

theorem conflicts_pair : M.Conflicts {φ, ψ} ↔ ∀ w, M.Sat w φ → ¬ M.Sat w ψ := by
  simp only [Conflicts, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  push Not; rfl

theorem conflicts_singleton : M.Conflicts {φ} ↔ ∀ w, ¬ M.Sat w φ := by
  simp only [Conflicts, Set.mem_singleton_iff, forall_eq]; push Not; rfl

theorem NCle.one (h : M.NCle 1) (hφ : M.Good φ) : ∃ w, M.Sat w φ := by
  have := h {φ} (by simp) (by simp) (by simpa using hφ)
  rw [Finset.coe_singleton, conflicts_singleton] at this
  push Not at this; exact this

theorem NCle.two (h : M.NCle 2) (hφ : M.Good φ) (hψ : M.Good ψ) :
    ∃ w, M.Sat w φ ∧ M.Sat w ψ := by
  classical
  have := h {φ, ψ} (by simp) Finset.card_le_two (by simp [hφ, hψ])
  simp only [Conflicts, not_not] at this
  simpa using this

theorem NCle.three (h : M.NCle 3) (hφ : M.Good φ) (hψ : M.Good ψ) (hχ : M.Good χ) :
    ∃ w, M.Sat w φ ∧ M.Sat w ψ ∧ M.Sat w χ := by
  classical
  have := h {φ, ψ, χ} (by simp) Finset.card_le_three (by simp [hφ, hψ, hχ])
  simp only [Conflicts, not_not] at this
  simpa using this

theorem NCle.mono {m n : ℕ} (hmn : m ≤ n) (h : M.NCle n) : M.NCle m :=
  fun s hs hc => h s hs (hc.trans hmn)

theorem HasIdeal.nc (h : M.HasIdeal) : M.NC := fun s _ hs hc => hc (theorem_2_12_4 h s hs)

theorem HasIdeal.co (h : M.HasIdeal) : M.CO := fun φ hφ => by
  by_contra hg
  refine hφ (∼φ) (h.good_neg.2 hg) (conflicts_pair.2 fun w hw => ?_)
  rw [sat_neg, not_not]; exact hw

/-- The converse direction of Proposition 2.20(1), from (NC) for at most three formulas
(remark after the proof of Proposition 2.20). -/
theorem nig_and_distribution_of_ncle (h₁ : M.NCle 3) (h₂ : M.CO) :
    M.NecImpGood ∧ M.Distribution := by
  have h₁₁ : M.NCle 1 := h₁.mono (by omega)
  have h₁₂ : M.NCle 2 := h₁.mono (by omega)
  have mono : ∀ {φ ψ}, M.Good φ → (∀ w, M.Sat w φ → M.Sat w ψ) → M.Good ψ := by
    intro φ ψ hφ himp
    refine h₂ ψ fun χ hχ hc => ?_
    obtain ⟨w, hw₁, hw₂⟩ := h₁₂.two hφ hχ
    exact conflicts_pair.1 hc w (himp w hw₁) hw₂
  refine ⟨fun φ hφ => h₂ φ fun ψ hψ hc => ?_, distribution_iff.2 fun φ ψ => ⟨fun hg => ?_, ?_⟩⟩
  · obtain ⟨w, hw⟩ := h₁₁.one hψ
    exact conflicts_pair.1 hc w (valid_box.1 hφ w) hw
  · by_contra hne
    push Not at hne
    have aux : ∀ χ, ¬ M.Good χ → ∃ θ, M.Good θ ∧ M.Conflicts {χ, θ} := fun χ hχ => by
      by_contra hn; push Not at hn; exact hχ (h₂ χ hn)
    obtain ⟨χ₁, hg₁, hc₁⟩ := aux φ hne.1
    obtain ⟨χ₂, hg₂, hc₂⟩ := aux ψ hne.2
    obtain ⟨w, hw, hw₁, hw₂⟩ := h₁.three hg hg₁ hg₂
    rcases sat_or.1 hw with hw | hw
    · exact conflicts_pair.1 hc₁ w hw hw₁
    · exact conflicts_pair.1 hc₂ w hw hw₂
  · rintro (h' | h')
    · exact mono h' fun w hw => sat_or.2 (Or.inl hw)
    · exact mono h' fun w hw => sat_or.2 (Or.inr hw)

/-- **Proposition 2.20(1) (Absence of Conflict and Completion)** [prop:two-conditions]. -/
theorem proposition_2_20_1 (hDN : M.DN) : M.NecImpGood ∧ M.Distribution ↔ M.NC ∧ M.CO :=
  ⟨fun h => ⟨HasIdeal.nc ⟨hDN, h.1, h.2⟩, HasIdeal.co ⟨hDN, h.1, h.2⟩⟩,
   fun h => nig_and_distribution_of_ncle (h.1.ncle 3) h.2⟩

/-- (MV) excludes a conflict between two good formulas (proof of Proposition 2.20(2)). -/
theorem MV.exists_common_world (h : M.MV) (hφ : M.Good φ) (hψ : M.Good ψ) :
    ∃ w, M.Sat w φ ∧ M.Sat w ψ := by
  by_contra hne
  push Not at hne
  have h₁ : M.val φ ≤ M.val (∼ψ) :=
    h _ _ (valid_box_imp.2 fun w hw => sat_neg.2 (hne w hw))
  have h₂ : M.val ψ ≤ M.val (∼φ) :=
    h _ _ (valid_box_imp.2 fun w hw => sat_neg.2 fun hw' => hne w hw' hw)
  exact lt_irrefl _ (calc
    M.val φ ≤ M.val (∼ψ) := h₁
    _ < M.val ψ := good_iff.1 hψ
    _ ≤ M.val (∼φ) := h₂
    _ < M.val φ := good_iff.1 hφ)

/-- **Proposition 2.20(2) (Absence of Conflict and Completion)** [prop:two-conditions]. -/
theorem proposition_2_20_2 (h : M.MV) : M.CO ↔ ∀ φ, ¬ M.Neutral φ := by
  constructor
  · intro hCO φ hn
    have aux : ∀ χ, ¬ M.Good χ → ∃ θ, M.Good θ ∧ M.Conflicts {χ, θ} := fun χ hχ => by
      by_contra hne; push Not at hne; exact hχ (hCO χ hne)
    have h₁ : ¬ M.Good φ := fun hg => (status_exclusive φ).2.1 ⟨hg, hn⟩
    have h₂ : ¬ M.Good (∼φ) := fun hg =>
      (status_exclusive (∼φ)).2.1 ⟨hg, h.dn.neutral_neg_iff.2 hn⟩
    obtain ⟨ψ₁, hg₁, hc₁⟩ := aux φ h₁
    obtain ⟨ψ₂, hg₂, hc₂⟩ := aux (∼φ) h₂
    obtain ⟨w, hw₁, hw₂⟩ := h.exists_common_world hg₁ hg₂
    by_cases hw : M.Sat w φ
    · exact conflicts_pair.1 hc₁ w hw hw₁
    · exact conflicts_pair.1 hc₂ w (sat_neg.2 hw) hw₂
  · intro hn φ hφ
    rcases trichotomy (M := M) φ with h' | h' | h'
    · exact h'
    · refine absurd (conflicts_pair.2 fun w hw => ?_) (hφ (∼φ) (h.dn.evil_iff_good_neg.1 h'))
      rw [sat_neg, not_not]; exact hw
    · exact absurd h' (hn φ)

/-! ### Text after Proposition 2.20 -/

/-- "A model is therefore intended iff it satisfies (MV), (NC) and (CO) and `𝔤` is contingent in
it." -/
theorem intended_iff_nc_co : M.Intended ↔ M.MV ∧ M.NC ∧ M.CO ∧ M.WitContingent := by
  rw [intended_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₃, ((proposition_2_20_1 h₃.dn).1 ⟨h₁, h₂⟩).1,
      ((proposition_2_20_1 h₃.dn).1 ⟨h₁, h₂⟩).2, h₄⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨((proposition_2_20_1 h₁.dn).2 ⟨h₂, h₃⟩).1,
      ((proposition_2_20_1 h₁.dn).2 ⟨h₂, h₃⟩).2, h₁, h₄⟩

/-- "Given (DN), No Necessary Evil is (NC) for sets with one member." -/
theorem noNecessaryEvil_iff_ncle_one (hDN : M.DN) : M.NoNecessaryEvil ↔ M.NCle 1 := by
  constructor
  · intro h s hs hc hg hconf
    obtain ⟨φ, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hc hs.card_pos)
    rw [Finset.coe_singleton, conflicts_singleton] at hconf
    have h₁ : M ⊨ □(∼φ) := valid_box.2 fun w => sat_neg.2 (hconf w)
    exact not_evil_iff.2 (h _ h₁) (hDN.good_iff_evil_neg.1 (hg φ (by simp)))
  · intro h φ hφ
    rw [← not_evil_iff, hDN.evil_iff_good_neg]
    intro hg
    obtain ⟨w, hw⟩ := h.one hg
    exact sat_neg.1 hw (valid_box.1 hφ w)

/-- "Given (DN) and No Necessary Evil, (CO) yields that every necessary truth is good, and with this
Non-Degeneracy and Common Conditions." -/
theorem nig_of_co (hDN : M.DN) (h : M.NoNecessaryEvil) (hCO : M.CO) :
    M.NecImpGood ∧ M.NonDegeneracy ∧ M.CommonConditions := by
  have key : M.NecImpGood := fun φ hφ => hCO φ fun ψ hψ hc => by
    obtain ⟨w, hw⟩ := ((noNecessaryEvil_iff_ncle_one hDN).1 h).one hψ
    exact conflicts_pair.1 hc w (valid_box.1 hφ w) hw
  exact ⟨key, (theorem_2_8_2 key).1, (theorem_2_8_2 key).2.1⟩

/-- "In an intended model a formula is good iff it conflicts with no good formula, and evil iff it
conflicts with some good formula." -/
theorem HasIdeal.good_iff_no_conflict (h : M.HasIdeal) (φ : Fml) :
    (M.Good φ ↔ ∀ ψ, M.Good ψ → ¬ M.Conflicts {φ, ψ}) ∧
      (M.Evil φ ↔ ∃ ψ, M.Good ψ ∧ M.Conflicts {φ, ψ}) := by
  have key : M.Good φ ↔ ∀ ψ, M.Good ψ → ¬ M.Conflicts {φ, ψ} :=
    ⟨fun hφ ψ hψ hc => by
      obtain ⟨w, hw₁, hw₂⟩ := (h.nc.ncle 2).two hφ hψ
      exact conflicts_pair.1 hc w hw₁ hw₂, h.co φ⟩
  refine ⟨key, ?_⟩
  rw [h.evil_iff_not_good, key]
  push Not; rfl

/-- "Since (MV) excludes a conflict between two good formulas, what (NC) adds to (MV) and (CO) is
that no three good formulas conflict." -/
theorem nc_iff_no_three_conflict (h : M.MV) (hCO : M.CO) :
    M.NC ↔ ∀ φ ψ χ, M.Good φ → M.Good ψ → M.Good χ →
      ∃ w, M.Sat w φ ∧ M.Sat w ψ ∧ M.Sat w χ := by
  constructor
  · exact fun hNC φ ψ χ hφ hψ hχ => (hNC.ncle 3).three hφ hψ hχ
  · intro h₃
    -- (NC) for at most three formulas suffices, by the proof of Proposition 2.20(1)
    have hle : M.NCle 3 := by
      intro s hs hc hg hconf
      classical
      obtain ⟨φ, ψ, χ, rfl⟩ : ∃ φ ψ χ, s = {φ, ψ, χ} := by
        have hpos := hs.card_pos
        have : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
        rcases this with h' | h' | h'
        · obtain ⟨φ, rfl⟩ := Finset.card_eq_one.1 h'; exact ⟨φ, φ, φ, by simp⟩
        · obtain ⟨φ, ψ, _, rfl⟩ := Finset.card_eq_two.1 h'; exact ⟨φ, ψ, ψ, by simp⟩
        · obtain ⟨φ, ψ, χ, _, _, _, rfl⟩ := Finset.card_eq_three.1 h'; exact ⟨φ, ψ, χ, rfl⟩
      obtain ⟨w, h₁, h₂, h₄⟩ := h₃ φ ψ χ (hg φ (by simp)) (hg ψ (by simp)) (hg χ (by simp))
      exact hconf ⟨w, by simp [h₁, h₂, h₄]⟩
    exact ((proposition_2_20_1 h.dn).1 (nig_and_distribution_of_ncle hle hCO)).1

end Model

end AL
