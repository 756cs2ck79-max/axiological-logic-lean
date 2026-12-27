import AxiologicalLogic.Intensional
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Examples and countermodels of Sections 2 and 3

Lemma 2.2, Example 2.11, the two-valued models of Remark 2.13, Remark 2.17, Remark 2.19 (first model),
Proposition 2.20(3), Propositions 3.7 and 3.13(3), (4), and the models mentioned in the text.

Where the paper names numerals or the values `lo < hi`, the models below use an arbitrary linear
order with values `lo < hi` (or `lo < mid < hi`), or `ℕ` with the paper's numerals.
-/

namespace AL

universe u v

/-! ### Two-valued models (Remark 2.13) -/

section TwoValued

variable {V : Type v} [LinearOrder V] {W : Type u} [Nonempty W] {lo hi : V} {w₀ : W}

open Classical in
/-- The value assignment of Remark 2.13: `hi` for the propositions true at `w*`, `lo` for the
others. -/
noncomputable def twoValued (lo hi : V) (w₀ : W) (S : Set W) : V := if w₀ ∈ S then hi else lo

theorem twoValued_lt_iff (h : lo < hi) (S : Set W) :
    twoValued lo hi w₀ Sᶜ < twoValued lo hi w₀ S ↔ w₀ ∈ S := by
  by_cases hS : w₀ ∈ S <;> simp [twoValued, hS, h, h.le]

theorem twoValued_mono (h : lo < hi) : Monotone (twoValued lo hi w₀) := fun S T hST => by
  by_cases hS : w₀ ∈ S
  · simp [twoValued, hS, hST hS]
  · by_cases hT : w₀ ∈ T <;> simp [twoValued, hS, hT, h.le]

theorem twoValued_peak (h : lo < hi) {S : Set W} (hS : w₀ ∈ S) (T : Set W) :
    twoValued lo hi w₀ T ≤ twoValued lo hi w₀ S := by
  by_cases hT : w₀ ∈ T <;> simp [twoValued, hS, hT, h.le]

/-- **Remark 2.13** [rem:ideal], "Conversely, for every finite `W` and `w* ∈ W` …": the two-valued
model satisfies (DN), Necessity Implies Goodness and both disjunction clauses, and its good formulas
are the truths of `w*`.  Finiteness of `W` is not needed. -/
theorem remark_2_13_twoValued (h : lo < hi) (I : ℕ → Set W) (g : Set W) :
    let M := intensional (twoValued lo hi w₀) I g
    M.DN ∧ M.NecImpGood ∧ M.Distribution ∧ M.EvilClause ∧ M.IdealAt (hat _ I g w₀) := by
  intro M
  have hI : M.HasIdeal := intensional_hasIdeal (twoValued_lt_iff h)
  exact ⟨hI.dn, hI.nig, hI.dist, hI.evilClause, intensional_idealAt (twoValued_lt_iff h)⟩

/-- Section 2.5: the two-valued models satisfy (MV); they are intended if `𝔤` is contingent. -/
theorem twoValued_intended (h : lo < hi) (I : ℕ → Set W) {g : Set W} (h₁ : g.Nonempty)
    (h₂ : g ≠ Set.univ) : (intensional (twoValued lo hi w₀) I g).Intended :=
  intensional_intended (twoValued_lt_iff h) (twoValued_mono h) h₁ h₂

/-- **Proposition 3.13(3)** [prop:peak-intended], the two-valued models satisfy LPP. -/
theorem proposition_3_13_3_twoValued (h : lo < hi) (I : ℕ → Set W) (g : Set W) :
    (intensional (twoValued lo hi w₀) I g).LPP :=
  intensional_lpp (twoValued_lt_iff h) fun _ hS T => twoValued_peak h hS T

/-- **Proposition 3.13(3)** [prop:peak-intended], the best-realization models satisfy LPP. -/
theorem proposition_3_13_3_best [Finite W] {v : W → V} {b : V}
    (hmax : ∀ w, w ≠ w₀ → v w < v w₀) (hb : ∀ w, b < v w) (I : ℕ → Set W) (g : Set W) :
    (intensional (best v b) I g).LPP := (proposition_2_15 hmax hb I g).2.2.2.2.1

end TwoValued

/-! ### Lemma 2.2 (Underdetermination) -/

/-- **Lemma 2.2 (Underdetermination)** [lem:underdetermination], with the numerals of the paper:
`W = {w₁, w₂}`, `p` and `𝔤` express `{w₁}`, `v₁ = (10, 3)`, `v₂ = (5, 10)`; `⊥_V` is `0`. -/
theorem lemma_2_2 (n : ℕ) :
    let M₁ := intensional (best (![10, 3] : Fin 2 → ℕ) 0) (fun _ => {0}) {0}
    let M₂ := intensional (best (![5, 10] : Fin 2 → ℕ) 0) (fun _ => {0}) {0}
    M₁.Intended ∧ M₂.Intended ∧ M₁ ⊨ δ (Fml.var n) ∧ M₂ ⊨ δ (∼(Fml.var n)) := by
  intro M₁ M₂
  have hg : ({0} : Set (Fin 2)) ≠ Set.univ := fun h => by
    have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Set.mem_univ _
    simp at this
  have max₁ : ∀ w : Fin 2, w ≠ 0 → (![10, 3] : Fin 2 → ℕ) w < ![10, 3] 0 := by decide
  have max₂ : ∀ w : Fin 2, w ≠ 1 → (![5, 10] : Fin 2 → ℕ) w < ![5, 10] 1 := by decide
  have pos₁ : ∀ w : Fin 2, 0 < (![10, 3] : Fin 2 → ℕ) w := by decide
  have pos₂ : ∀ w : Fin 2, 0 < (![5, 10] : Fin 2 → ℕ) w := by decide
  refine ⟨best_intended max₁ pos₁ _ (Set.singleton_nonempty _) hg,
    best_intended max₂ pos₂ _ (Set.singleton_nonempty _) hg, ?_, ?_⟩
  · refine (intensional_idealAt (best_lt_iff max₁ pos₁) _).2 ?_
    rw [sat_hat]; exact Set.mem_singleton _
  · refine (intensional_idealAt (best_lt_iff max₂ pos₂) _).2 ?_
    rw [sat_hat, dens_neg, dens_var]; simp

/-- Lemma 2.2 for an arbitrary scale with at least two values.  (With fewer than two values there is
no intended model at all, see `no_intended_model_of_subsingleton`.) -/
theorem lemma_2_2_general {V : Type v} [LinearOrder V] {lo hi : V} (h : lo < hi) (n : ℕ) :
    ∃ M₁ M₂ : Model.{0} V, M₁.Intended ∧ M₂.Intended ∧
      M₁ ⊨ δ (Fml.var n) ∧ M₂ ⊨ δ (∼(Fml.var n)) := by
  have hg : ({0} : Set (Fin 2)) ≠ Set.univ := fun h => by
    have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Set.mem_univ _
    simp at this
  refine ⟨intensional (twoValued lo hi 0) (fun _ => {0}) {0},
    intensional (twoValued lo hi 1) (fun _ => {0}) {0},
    twoValued_intended h _ (Set.singleton_nonempty _) hg,
    twoValued_intended h _ (Set.singleton_nonempty _) hg, ?_, ?_⟩
  · refine (intensional_idealAt (twoValued_lt_iff h) _).2 ?_
    rw [sat_hat]; exact Set.mem_singleton _
  · refine (intensional_idealAt (twoValued_lt_iff h) _).2 ?_
    rw [sat_hat, dens_neg, dens_var]; simp

/-- An intended model needs at least two values, by Non-Degeneracy. -/
theorem no_intended_model_of_subsingleton {V : Type v} [LinearOrder V] [Subsingleton V]
    (M : Model.{u} V) : ¬ M.Intended := fun h => by
  obtain ⟨φ, hφ⟩ := h.nonDegeneracy
  exact hφ (Subsingleton.elim _ _)

/-! ### Local and global constraint (Section 2.2) -/

section Constraint

variable (V : Type v) [LinearOrder V]

/-- Section 2.2: "the axioms fix the value ordering on `Γ`".  *Entailed by the axioms* is read as:
true in all intended models (over the scale `V`). -/
def FixesOrder (Γ : Set Fml) : Prop := ∀ φ ∈ Γ, ∀ ψ ∈ Γ,
  (∀ M : Model.{0} V, M.Intended → M.val φ ≤ M.val ψ) ∨
    ∀ M : Model.{0} V, M.Intended → M.val ψ ≤ M.val φ

/-- Section 2.2: *locally constrained*.  The axioms fix the ordering on some fragment `Γ` and make one member
of `Γ` more valuable than another, but do not fix the ordering on all formulas. -/
def LocallyConstrained : Prop :=
  ∃ Γ : Set Fml, Γ ⊂ Set.univ ∧ FixesOrder V Γ ∧
    (∃ φ ∈ Γ, ∃ ψ ∈ Γ, ∀ M : Model.{0} V, M.Intended → M.val φ < M.val ψ) ∧ ¬ FixesOrder V Set.univ

/-- Section 2.2: *globally constrained*. -/
def GloballyConstrained : Prop := FixesOrder V Set.univ

variable {V}

/-- The axioms do not fix the ordering on all formulas, by Lemma 2.2. -/
theorem not_globallyConstrained {lo hi : V} (h : lo < hi) : ¬ GloballyConstrained V := fun hf => by
  obtain ⟨M₁, M₂, h₁, h₂, hp₁, hp₂⟩ := lemma_2_2_general h 0
  rcases hf (.var 0) trivial (∼(.var 0)) trivial with hle | hle
  · exact absurd (hle M₁ h₁) (not_le.2 (Model.good_iff.1 hp₁))
  · have := Model.good_iff.1 hp₂
    rw [h₂.dn] at this
    exact absurd (hle M₂ h₂) (not_le.2 this)

/-- Text after Lemma 2.2: "for a tautology `⊤`, Necessity Implies Goodness … gives `A⟦¬⊤⟧ < A⟦⊤⟧`". -/
theorem val_neg_top_lt (M : Model.{0} V) (hM : M.Intended) : M.val (∼⊤') < M.val ⊤' :=
  Model.good_iff.1 (hM.nig _ (Model.valid_box.2 Model.valid_top))

/-- The fragment `{⊤, ¬⊤}` does not contain all formulas. -/
theorem topFragment_ssubset : ({⊤', ∼⊤'} : Set Fml) ⊂ Set.univ := by
  refine Set.ssubset_univ_iff.2 fun he => ?_
  have : Fml.wit ∈ ({⊤', ∼⊤'} : Set Fml) := he ▸ Set.mem_univ _
  simp [Fml.top] at this

/-- The axioms fix the ordering on the fragment `{⊤, ¬⊤}`. -/
theorem fixesOrder_topFragment : FixesOrder V {⊤', ∼⊤'} := by
  rintro φ (rfl | rfl) ψ (rfl | rfl)
  · exact Or.inl fun _ _ => le_rfl
  · exact Or.inr fun M hM => (val_neg_top_lt M hM).le
  · exact Or.inl fun M hM => (val_neg_top_lt M hM).le
  · exact Or.inl fun _ _ => le_rfl

/-- The valuations of intended models are locally constrained.  The fragment is `{⊤, ¬⊤}`. -/
theorem locallyConstrained_strict {lo hi : V} (h : lo < hi) : LocallyConstrained V :=
  ⟨{⊤', ∼⊤'}, topFragment_ssubset, fixesOrder_topFragment,
    ⟨∼⊤', by simp, ⊤', by simp, val_neg_top_lt⟩, not_globallyConstrained h⟩

/-- After Lemma 2.2: "The valuations of intended models are therefore locally, not globally,
constrained." -/
theorem locally_not_globally_constrained {lo hi : V} (h : lo < hi) :
    LocallyConstrained V ∧ ¬ GloballyConstrained V :=
  ⟨locallyConstrained_strict h, not_globallyConstrained h⟩

/-- Why the definition requires that one member of the fragment be more valuable than another.  Without this
condition "locally constrained" would mean the same as "not globally constrained", whatever the axioms are,
because the ordering on a fragment with one member is always fixed. -/
theorem locallyConstrained_iff :
    (∃ Γ : Set Fml, Γ.Nonempty ∧ Γ ⊂ Set.univ ∧ FixesOrder V Γ ∧ ¬ FixesOrder V Set.univ) ↔
      ¬ GloballyConstrained V := by
  refine ⟨fun ⟨_, _, _, _, h⟩ => h, fun h => ⟨{⊤'}, ⟨_, rfl⟩, ?_, ?_, h⟩⟩
  · refine Set.ssubset_univ_iff.2 fun he => ?_
    have : Fml.wit ∈ ({⊤'} : Set Fml) := he ▸ Set.mem_univ _
    simp [Fml.top] at this
  · rintro φ rfl ψ rfl
    exact Or.inl fun _ _ => le_rfl

/-- With the condition the two notions still coincide for `AL`, but now for a reason that lies in the axioms:
they make `⊤` more valuable than `¬⊤`. -/
theorem locallyConstrained_iff_not_globally : LocallyConstrained V ↔ ¬ GloballyConstrained V :=
  ⟨fun ⟨_, _, _, _, h⟩ => h, fun h => ⟨{⊤', ∼⊤'}, topFragment_ssubset, fixesOrder_topFragment,
    ⟨∼⊤', by simp, ⊤', by simp, val_neg_top_lt⟩, h⟩⟩

end Constraint

/-! ### Example 2.11 (Majority Model) -/

section Majority

variable {V : Type v} [LinearOrder V] {lo hi : V}

/-- A set of three worlds has at least two members iff it contains one of the three pairs. -/
theorem nontrivial_fin3 (S : Set (Fin 3)) :
    S.Nontrivial ↔ (0 ∈ S ∧ 1 ∈ S) ∨ (0 ∈ S ∧ 2 ∈ S) ∨ (1 ∈ S ∧ 2 ∈ S) := by
  constructor
  · rintro ⟨x, hx, y, hy, hne⟩
    fin_cases x <;> fin_cases y <;> simp_all
  · rintro (h | h | h)
    · exact ⟨0, h.1, 1, h.2, by decide⟩
    · exact ⟨0, h.1, 2, h.2, by decide⟩
    · exact ⟨1, h.1, 2, h.2, by decide⟩

open Classical in
/-- The value assignment of Example 2.11: `hi` for the sets with at least two members. -/
noncomputable def majority (lo hi : V) (S : Set (Fin 3)) : V := if S.Nontrivial then hi else lo

theorem majority_compl (S : Set (Fin 3)) : Sᶜ.Nontrivial ↔ ¬ S.Nontrivial := by
  rw [nontrivial_fin3, nontrivial_fin3]
  simp only [Set.mem_compl_iff]
  tauto

theorem majority_lt_iff (h : lo < hi) (S : Set (Fin 3)) :
    majority lo hi Sᶜ < majority lo hi S ↔ S.Nontrivial := by
  by_cases hS : S.Nontrivial <;> simp [majority, majority_compl, hS, h, h.le]

theorem majority_mono (h : lo < hi) : Monotone (majority lo hi) := fun S T hST => by
  by_cases hS : S.Nontrivial
  · simp [majority, hS, hS.mono hST]
  · by_cases hT : T.Nontrivial <;> simp [majority, hS, hT, h.le]

theorem majority_ne (h : lo < hi) (S : Set (Fin 3)) : majority lo hi S ≠ majority lo hi Sᶜ := by
  by_cases hS : S.Nontrivial <;> simp [majority, majority_compl, hS, h.ne, h.ne']

/-- **Example 2.11 (Majority Model)** [ex:majority], positive part: Necessity Implies Goodness,
conditions 1–3, LPP, and no proposition is neutral; also (MV) (Proposition 2.20(3)). -/
theorem example_2_11 (h : lo < hi) (I : ℕ → Set (Fin 3)) (g : Set (Fin 3)) :
    let M := intensional (majority lo hi) I g
    M.NecImpGood ∧ (M.Condition1 ∧ M.Condition2 ∧ M.Condition3) ∧ M.LPP ∧
      (∀ S, majority lo hi S ≠ majority lo hi Sᶜ) ∧ M.MV := by
  intro M
  have hN : M.NecImpGood := intensional_nig_iff.2 (by
    have := (majority_lt_iff h Set.univ).2 ((nontrivial_fin3 _).2 (by simp))
    rwa [Set.compl_univ] at this)
  have hMV : M.MV := intensional_mv (majority_mono h)
  refine ⟨hN, ⟨hMV.condition1, Model.condition2_of_nig intensional_dn hN, Model.condition3⟩, ?_,
    majority_ne h, hMV⟩
  rw [Model.lpp_iff]
  refine fun φ => ⟨fun hφ ψ _ => ?_, fun hp => Model.good_iff.2 (Model.proposition_3_6
    (fun φ hn => majority_ne h _ (intensional_neutral_iff.1 hn)) hp)⟩
  -- a good proposition has the value `hi`, the greatest value of the model
  have hS : (dens (majority lo hi) I g φ).Nontrivial :=
    (majority_lt_iff h _).1 (intensional_good_iff.1 hφ)
  change majority lo hi (dens _ I g ψ) ≤ majority lo hi (dens _ I g φ)
  by_cases hT : (dens (majority lo hi) I g ψ).Nontrivial <;> simp [majority, hS, hT, h.le]

/-- **Example 2.11 (Majority Model)** [ex:majority], negative part: `{w₁}` and `{w₂}` are evil, their
union is good, so both disjunction clauses fail.  At the level of formulas this presupposes that
some formulas express `{w₁}` and `{w₂}`, see `majority_trivial_interpretation`. -/
theorem example_2_11_clauses_fail (h : lo < hi) (I : ℕ → Set (Fin 3)) (g : Set (Fin 3)) {φ ψ : Fml}
    (hφ : dens (majority lo hi) I g φ = {0}) (hψ : dens (majority lo hi) I g ψ = {1}) :
    let M := intensional (majority lo hi) I g
    M.Evil φ ∧ M.Evil ψ ∧ M.Good (φ ⋎ ψ) ∧ ¬ M.Distribution ∧ ¬ M.EvilClause := by
  intro M
  have h₀ : M.Evil φ := by
    rw [intensional_evil_iff, hφ]
    have := (majority_lt_iff h ({0} : Set (Fin 3))ᶜ).2 ((nontrivial_fin3 _).2 (by simp))
    rwa [compl_compl] at this
  have h₁ : M.Evil ψ := by
    rw [intensional_evil_iff, hψ]
    have := (majority_lt_iff h ({1} : Set (Fin 3))ᶜ).2 ((nontrivial_fin3 _).2 (by simp))
    rwa [compl_compl] at this
  have h₂ : M.Good (φ ⋎ ψ) := by
    rw [intensional_good_iff, dens_or, hφ, hψ]
    exact (majority_lt_iff h _).2 ((nontrivial_fin3 _).2 (by simp))
  refine ⟨h₀, h₁, h₂, fun hD => ?_, fun hE => ?_⟩
  · rcases (Model.distribution_iff.1 hD φ ψ).1 h₂ with h' | h'
    · exact (Model.status_exclusive φ).1 ⟨h', h₀⟩
    · exact (Model.status_exclusive ψ).1 ⟨h', h₁⟩
  · exact (Model.status_exclusive (φ ⋎ ψ)).1 ⟨h₂, (Model.evilClause_iff.1 hE φ ψ).2 ⟨h₀, h₁⟩⟩

/-- If all atoms express the necessary proposition, every formula expresses `W` or `∅`, and then both
disjunction clauses, stated for formulas as in Definition 2.9, hold even in the majority model. -/
theorem majority_trivial_interpretation (h : lo < hi) :
    let M := intensional (majority lo hi) (fun _ => Set.univ) Set.univ
    M.Distribution ∧ M.EvilClause := by
  intro M
  have key : ∀ φ, dens (majority lo hi) (fun _ => Set.univ) Set.univ φ = Set.univ ∨
      dens (majority lo hi) (fun _ => Set.univ) Set.univ φ = ∅ := by
    intro φ
    have hall : ∀ S : Set (Fin 3), (∃ P : Prop, S = {_w | P}) → S = Set.univ ∨ S = ∅ := by
      rintro _ ⟨P, rfl⟩; by_cases hP : P <;> simp [hP]
    induction φ with
    | var n => exact Or.inl rfl
    | wit => exact Or.inl rfl
    | neg φ ih => rcases ih with ih | ih <;> simp [ih]
    | or φ ψ ih₁ ih₂ => rcases ih₁ with ih₁ | ih₁ <;> rcases ih₂ with ih₂ | ih₂ <;> simp [ih₁, ih₂]
    | box φ _ | good φ _ | evil φ _ | neut φ _ => exact hall _ ⟨_, rfl⟩
  have huniv : majority lo hi (∅ : Set (Fin 3)) < majority lo hi Set.univ := by
    have := (majority_lt_iff h Set.univ).2 ((nontrivial_fin3 _).2 (by simp))
    rwa [Set.compl_univ] at this
  have hI : M.HasIdeal := by
    refine Model.IdealAt.hasIdeal (w₀ := hat _ _ _ 0) (fun φ => ?_) intensional_dn
    rw [sat_hat, intensional_good_iff]
    rcases key φ with hφ | hφ <;> rw [hφ] <;> simp [huniv, huniv.le]
  exact ⟨hI.dist, hI.evilClause⟩

/-- **Proposition 2.20(3)** [prop:two-conditions], first half: the majority model satisfies Necessity
Implies Goodness, (MV) and (CO), but not (NC) if three variables express the three pairs. -/
theorem proposition_2_20_3a (h : lo < hi) (I : ℕ → Set (Fin 3)) (g : Set (Fin 3))
    (h₀ : I 0 = {0, 1}) (h₁ : I 1 = {0, 2}) (h₂ : I 2 = {1, 2}) :
    let M := intensional (majority lo hi) I g
    M.NecImpGood ∧ M.MV ∧ M.CO ∧ ¬ M.NC ∧
      ∀ i j : Fin 3, ∃ w, M.Sat w (.var i) ∧ M.Sat w (.var j) := by
  intro M
  have hN := (example_2_11 h I g).1
  have hMV : M.MV := intensional_mv (majority_mono h)
  have good : ∀ n S, I n = S → S.Nontrivial → M.Good (.var n) := by
    rintro n S rfl hS
    exact intensional_good_iff.2 ((majority_lt_iff h _).2 hS)
  have g₀ := good 0 _ h₀ ((nontrivial_fin3 _).2 (by simp))
  have g₁ := good 1 _ h₁ ((nontrivial_fin3 _).2 (by simp))
  have g₂ := good 2 _ h₂ ((nontrivial_fin3 _).2 (by simp))
  have hCO : M.CO := (Model.proposition_2_20_2 hMV).2 fun φ hn =>
    majority_ne h _ (intensional_neutral_iff.1 hn)
  refine ⟨hN, hMV, hCO, fun hNC => ?_, fun i j => ?_⟩
  · obtain ⟨w, hw₀, hw₁, hw₂⟩ := (hNC.ncle 3).three g₀ g₁ g₂
    obtain ⟨_, w, rfl⟩ := w
    have e₀ : w ∈ I 0 := hw₀
    have e₁ : w ∈ I 1 := hw₁
    have e₂ : w ∈ I 2 := hw₂
    rw [h₀] at e₀; rw [h₁] at e₁; rw [h₂] at e₂
    fin_cases w <;> simp at e₀ e₁ e₂
  · refine hMV.exists_common_world ?_ ?_
    · fin_cases i <;> assumption
    · fin_cases j <;> assumption

end Majority

/-! ### Models with two worlds -/

section TwoWorlds

variable {V : Type v} [LinearOrder V]

open Classical in
/-- A function on the subsets of `{w₁, w₂}`, given by its values for `∅`, `{w₂}`, `{w₁}`, `W`. -/
noncomputable def onTwo (c₀ c₂ c₁ c : V) (S : Set (Fin 2)) : V :=
  if 0 ∈ S then (if 1 ∈ S then c else c₁) else (if 1 ∈ S then c₂ else c₀)

variable (c₀ c₂ c₁ c : V)

@[simp] theorem onTwo_empty : onTwo c₀ c₂ c₁ c ∅ = c₀ := by simp [onTwo]
@[simp] theorem onTwo_one : onTwo c₀ c₂ c₁ c {1} = c₂ := by simp [onTwo]
@[simp] theorem onTwo_zero : onTwo c₀ c₂ c₁ c {0} = c₁ := by simp [onTwo]
@[simp] theorem onTwo_univ : onTwo c₀ c₂ c₁ c Set.univ = c := by simp [onTwo]

variable {c₀ c₂ c₁ c}

theorem onTwo_lt_iff (h₁ : c₀ < c) (h₂ : c₂ < c₁) (S : Set (Fin 2)) :
    onTwo c₀ c₂ c₁ c Sᶜ < onTwo c₀ c₂ c₁ c S ↔ 0 ∈ S := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
    simp [onTwo, h0, h1, h₁, h₂, h₁.le, h₂.le]

theorem onTwo_mono (h₁ : c₀ ≤ c₂) (h₂ : c₀ ≤ c₁) (h₃ : c₂ ≤ c) (h₄ : c₁ ≤ c) :
    Monotone (onTwo c₀ c₂ c₁ c) := fun S T hST => by
  have h0 : (0 : Fin 2) ∈ S → (0 : Fin 2) ∈ T := fun h => hST h
  have h1 : (1 : Fin 2) ∈ S → (1 : Fin 2) ∈ T := fun h => hST h
  by_cases s0 : (0 : Fin 2) ∈ S <;> by_cases s1 : (1 : Fin 2) ∈ S <;>
    by_cases t0 : (0 : Fin 2) ∈ T <;> by_cases t1 : (1 : Fin 2) ∈ T <;>
    simp_all [onTwo]
  exact h₁.trans h₃

theorem singleton_zero_ne_univ : ({0} : Set (Fin 2)) ≠ Set.univ := fun h => by
  have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Set.mem_univ _
  simp at this

theorem compl_singleton_zero : ({0} : Set (Fin 2))ᶜ = {1} := by
  ext w; fin_cases w <;> simp

/-- **Remark 2.19 (What Monotonicity Adds)** [rem:monotonicity], first model: `a(∅) = 1`,
`a({w₂}) = 2`, `a(W) = 3`, `a({w₁}) = 4`, and `𝔤` expresses `{w₁}`.  (DN), Necessity Implies Goodness
and Distribution hold; `𝔤` is more valuable than `⊤`, so (MV) fails. -/
theorem remark_2_19_first (I : ℕ → Set (Fin 2)) :
    let M := intensional (onTwo 1 2 4 3 : Set (Fin 2) → ℕ) I {0}
    M.DN ∧ M.NecImpGood ∧ M.NonDegeneracy ∧ M.Distribution ∧ M.WitContingent ∧
      M.val ⊤' < M.val 𝔤 ∧ M ⊨ □(𝔤 ➝ ⊤') ∧ ¬ M.MV := by
  intro M
  have hI : M.HasIdeal := intensional_hasIdeal (onTwo_lt_iff (by norm_num) (by norm_num))
  have hlt : M.val ⊤' < M.val 𝔤 := by
    change onTwo 1 2 4 3 (dens _ I {0} ⊤') < onTwo 1 2 4 3 (dens _ I {0} 𝔤)
    rw [dens_top, dens_wit]; simp
  have himp : M ⊨ □(𝔤 ➝ ⊤') := Model.valid_box_imp.2 fun _ _ => Model.sat_top
  exact ⟨hI.dn, hI.nig, (Model.theorem_2_8_2 hI.nig).1, hI.dist,
    intensional_witContingent (Set.singleton_nonempty _) singleton_zero_ne_univ, hlt, himp,
    fun h => absurd (h _ _ himp) (not_le.2 hlt)⟩

/-- **Proposition 2.20(3)** [prop:two-conditions], second half: `W = {w₁, w₂}`, `a(∅) = lo`,
`a(W₁) = hi` for every non-empty `W₁`.  (MV), Necessity Implies Goodness and (NC) hold, (CO) fails if
`𝔤` expresses `{w₁}`. -/
theorem proposition_2_20_3b {lo hi : V} (h : lo < hi) (I : ℕ → Set (Fin 2)) :
    let M := intensional (onTwo lo hi hi hi) I {0}
    M.MV ∧ M.NecImpGood ∧ M.NC ∧ ¬ M.CO ∧ M.Neutral 𝔤 := by
  intro M
  have hMV : M.MV := intensional_mv (onTwo_mono h.le h.le le_rfl le_rfl)
  have hn : M.Neutral 𝔤 := by
    rw [intensional_neutral_iff, dens_wit, compl_singleton_zero]; simp
  refine ⟨hMV, intensional_nig_iff.2 (by simpa using h), ?_, ?_, hn⟩
  · -- the only good proposition is `W`
    have hgood : ∀ φ, M.Good φ → dens (onTwo lo hi hi hi) I {0} φ = Set.univ := by
      intro φ hφ
      have hφ := intensional_good_iff.1 hφ
      generalize dens (onTwo lo hi hi hi) I {0} φ = S at hφ
      rw [Set.eq_univ_iff_forall]
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
        simp [onTwo, h0, h1, h.le.not_gt] at hφ ⊢
    intro s _ hs hc
    refine hc ⟨hat _ I {0} 0, fun φ hφ => ?_⟩
    rw [sat_hat, hgood φ (hs φ hφ)]; trivial
  · exact fun hCO => (Model.proposition_2_20_2 hMV).1 hCO 𝔤 hn

/-- **Proposition 3.13(4)** [prop:peak-intended]: `a(∅) = 3`, `a({w₂}) = 5`, `a({w₁}) = 8`,
`a(W) = 10`, and `𝔤` and `q` express `{w₁}`.  The model is intended, `δ(⊤)` and `δ(q)` hold, the
values of `⊤` and `q` are 10 and 8, and LPP fails. -/
theorem proposition_3_13_4 (I : ℕ → Set (Fin 2)) (n : ℕ) (hq : I n = {0}) :
    let M := intensional (onTwo 3 5 8 10 : Set (Fin 2) → ℕ) I {0}
    M.Intended ∧ M ⊨ δ ⊤' ∧ M ⊨ δ (Fml.var n) ∧ M.val ⊤' = 10 ∧ M.val (Fml.var n) = 8 ∧
      M.val (∼⊤') = 3 ∧ M.val (∼(Fml.var n)) = 5 ∧ ¬ M.LPP := by
  intro M
  have hlt := onTwo_lt_iff (c₀ := 3) (c₂ := 5) (c₁ := 8) (c := 10) (by norm_num) (by norm_num)
  have hM : M.Intended := intensional_intended hlt
    (onTwo_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (Set.singleton_nonempty _) singleton_zero_ne_univ
  have v₁ : M.val ⊤' = 10 := by
    change onTwo 3 5 8 10 (dens _ I {0} ⊤') = 10; rw [dens_top]; simp
  have v₂ : M.val (Fml.var n) = 8 := by
    change onTwo 3 5 8 10 (dens _ I {0} (.var n)) = 8; rw [dens_var, hq]; simp
  have v₃ : M.val (∼⊤') = 3 := by
    change onTwo 3 5 8 10 (dens _ I {0} (∼⊤')) = 3; rw [dens_neg, dens_top]; simp
  have v₄ : M.val (∼(Fml.var n)) = 5 := by
    change onTwo 3 5 8 10 (dens _ I {0} (∼(Fml.var n))) = 5
    rw [dens_neg, dens_var, hq, compl_singleton_zero]; simp
  have g₁ : M ⊨ δ ⊤' := Model.good_iff.2 (by rw [v₁, v₃]; norm_num)
  have g₂ : M ⊨ δ (Fml.var n) := Model.good_iff.2 (by rw [v₂, v₄]; norm_num)
  refine ⟨hM, g₁, g₂, v₁, v₂, v₃, v₄, fun hL => ?_⟩
  have := (Model.proposition_3_13_2 hM).1 hL _ _ g₁ g₂
  rw [v₁, v₂] at this
  norm_num at this

/-- **Proposition 3.7 (Counterexample)** [prop:delta-not-lpp]: `δ` does not imply LPP.  In an intended
model with the values 10, 3, 8, 5 of the paper, `ψ` is good, `ψ` is logically related to `φ`, and
`φ` is more valuable; so `ψ` is good without being a local peak. -/
theorem proposition_3_7 : ∃ (M : Model.{0} ℕ) (φ ψ : Fml), M.Intended ∧
    M.val φ = 10 ∧ M.val (∼φ) = 3 ∧ M.val ψ = 8 ∧ M.val (∼ψ) = 5 ∧
    M ⊨ δ φ ∧ M ⊨ δ ψ ∧ M ⊨ □(ψ ➝ φ) ∧ ¬ M.LocalPeak ψ ∧ ¬ M.LPP := by
  obtain ⟨h, g₁, g₂, v₁, v₂, v₃, v₄, hL⟩ := proposition_3_13_4 (fun _ => {0}) 0 rfl
  refine ⟨_, ⊤', .var 0, h, v₁, v₃, v₂, v₄, g₁, g₂,
    Model.valid_box_imp.2 fun _ _ => Model.sat_top, fun hp => ?_, hL⟩
  have := hp ⊤' (Model.lemma_3_8 (Model.valid_box.2 Model.valid_top) _)
  rw [v₁, v₂] at this
  norm_num at this

end TwoWorlds

/-! ### Remark 2.17: ties, infinite models -/

section Scope

variable {V : Type v} [LinearOrder V] {W : Type u} [Nonempty W]

/-- A set that contains a world of greatest value has that value. -/
theorem best_eq_of_greatest [Finite W] {v : W → V} {b : V} {w : W} (hmax : ∀ w', v w' ≤ v w) {S : Set W}
    (hw : w ∈ S) : best v b S = v w := by
  obtain ⟨w', _, he⟩ := (best_isGreatest (v := v) (b := b) ⟨w, hw⟩).1
  exact le_antisymm (he ▸ hmax w') (le_best hw)

/-- **Remark 2.17** [rem:best-scope]: if exactly the two worlds `w₁`, `w₂` share the greatest value,
then `{w₁}` and `{w₂}` are neutral and `{w₁, w₂}` is good. -/
theorem remark_2_17_tie [Finite W] {v : W → V} {b : V} {w₁ w₂ : W} (hne : w₁ ≠ w₂)
    (heq : v w₁ = v w₂) (hmax : ∀ w, w ≠ w₁ → w ≠ w₂ → v w < v w₁) (hb : ∀ w, b < v w) :
    best v b {w₁} = best v b ({w₁} : Set W)ᶜ ∧ best v b {w₂} = best v b ({w₂} : Set W)ᶜ ∧
      best v b ({w₁, w₂} : Set W)ᶜ < best v b {w₁, w₂} := by
  have hle : ∀ w, v w ≤ v w₁ := fun w => by
    by_cases h₁ : w = w₁
    · rw [h₁]
    · by_cases h₂ : w = w₂
      · rw [h₂, heq]
      · exact (hmax w h₁ h₂).le
  have top : ∀ S : Set W, w₁ ∈ S ∨ w₂ ∈ S → best v b S = v w₁ := fun S hS =>
    hS.elim (best_eq_of_greatest hle) fun h => by
      rw [heq]; exact best_eq_of_greatest (fun w => heq ▸ hle w) h
  refine ⟨?_, ?_, ?_⟩
  · rw [top _ (by simp), top _ (by simp [hne.symm])]
  · rw [top _ (by simp), top _ (by simp [hne])]
  · rw [top {w₁, w₂} (by simp)]
    rcases (({w₁, w₂} : Set W)ᶜ).eq_empty_or_nonempty with he | he
    · rw [he, best_empty]; exact hb w₁
    · obtain ⟨w, hw, he⟩ := (best_isGreatest (v := v) (b := b) he).1
      rw [← he]
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
      exact hmax w hw.1 hw.2

/-- Remark 2.17 needs that *exactly* two worlds share the greatest value: if a third world has it as well,
then `{w₁, w₂}` is neutral. -/
theorem remark_2_17_third_world [Finite W] {v : W → V} {b : V} {w₁ w₂ w₃ : W} (hmax : ∀ w, v w ≤ v w₁)
    (h₃ : v w₃ = v w₁) (h₃₁ : w₃ ≠ w₁) (h₃₂ : w₃ ≠ w₂) :
    best v b {w₁, w₂} = best v b ({w₁, w₂} : Set W)ᶜ := by
  rw [best_eq_of_greatest hmax (by simp), ← h₃]
  exact (best_eq_of_greatest (fun w => h₃ ▸ hmax w) (by simp [h₃₁, h₃₂])).symm

/-- Remark 2.17 and the introduction of Section 3: so Distribution and (CO) fail, if formulas express
`{w₁}` and `{w₂}`. -/
theorem remark_2_17_tie_fails [Finite W] {v : W → V} {b : V} {w₁ w₂ : W} (hne : w₁ ≠ w₂)
    (heq : v w₁ = v w₂) (hmax : ∀ w, w ≠ w₁ → w ≠ w₂ → v w < v w₁) (hb : ∀ w, b < v w)
    {I : ℕ → Set W} {g : Set W} {φ ψ : Fml} (hφ : dens (best v b) I g φ = {w₁})
    (hψ : dens (best v b) I g ψ = {w₂}) :
    let M := intensional (best v b) I g
    ¬ M.Distribution ∧ ¬ M.CO := by
  intro M
  obtain ⟨h₁, h₂, h₃⟩ := remark_2_17_tie hne heq hmax hb
  have n₁ : M.Neutral φ := intensional_neutral_iff.2 (by rw [hφ]; exact h₁)
  have n₂ : M.Neutral ψ := intensional_neutral_iff.2 (by rw [hψ]; exact h₂)
  refine ⟨fun hD => ?_, fun hCO => ?_⟩
  · have hg : M.Good (φ ⋎ ψ) := intensional_good_iff.2 (by
      rw [dens_or, hφ, hψ, Set.singleton_union]; exact h₃)
    rcases (Model.distribution_iff.1 hD _ _).1 hg with h | h
    · exact (Model.status_exclusive φ).2.1 ⟨h, n₁⟩
    · exact (Model.status_exclusive ψ).2.1 ⟨h, n₂⟩
  · exact (Model.proposition_2_20_2 (intensional_mv (best_mono hb))).1 hCO φ n₁

/-- Section 2.2.1 and Remark 2.17, best realization by suprema in a possibly infinite model: if `v(w*)`
exceeds a bound of the values of all other worlds, the good propositions are those true at `w*`. -/
theorem sup_realization {v : W → V} {a : Set W → V} {w₀ : W} (h₀ : ∀ w, a ∅ < v w)
    (hsup : ∀ S : Set W, S.Nonempty → IsLUB (v '' S) (a S))
    (hgap : ∃ c < v w₀, ∀ w, w ≠ w₀ → v w ≤ c) (S : Set W) : a Sᶜ < a S ↔ w₀ ∈ S := by
  obtain ⟨c, hc, hle⟩ := hgap
  have key : ∀ T : Set W, w₀ ∈ T → a Tᶜ < a T := fun T hT => by
    refine lt_of_lt_of_le ?_ ((hsup T ⟨_, hT⟩).1 ⟨w₀, hT, rfl⟩)
    rcases (Tᶜ).eq_empty_or_nonempty with he | hne
    · rw [he]; exact h₀ w₀
    · refine lt_of_le_of_lt ((hsup _ hne).2 ?_) hc
      rintro _ ⟨w, hw, rfl⟩
      exact hle w fun h => hw (h ▸ hT)
  refine ⟨fun h => ?_, key S⟩
  by_contra hS
  have := key Sᶜ hS
  rw [compl_compl] at this
  exact lt_asymm h this

/-- The values of Remark 2.17: `v(wₙ) = 1 - 1/(n+1)` and `v(w_ω) = 1`; `none` is `w_ω`. -/
noncomputable def limitValue : Option ℕ → ℝ
  | none => 1
  | some n => 1 - 1 / ((n : ℝ) + 1)

theorem limitValue_lt (n : ℕ) : limitValue (some n) < limitValue none := by
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  simp only [limitValue]; linarith

/-- **Remark 2.17** [rem:best-scope], infinite models: `w_ω` has the greatest value and no other world
has it, but with suprema the proposition that is true exactly at the `wₙ` with even `n` is neutral:
it and its negation have the same supremum. -/
theorem remark_2_17_infinite {a : Set (Option ℕ) → ℝ}
    (hsup : ∀ S : Set (Option ℕ), S.Nonempty → IsLUB (limitValue '' S) (a S)) :
    let E : Set (Option ℕ) := {w | ∃ n, w = some (2 * n)}
    (∀ w, w ≠ none → limitValue w < limitValue none) ∧ a E = a Eᶜ := by
  intro E
  have hle : ∀ w, limitValue w ≤ 1 := by
    rintro (_ | n)
    · exact le_rfl
    · exact (limitValue_lt n).le
  refine ⟨fun w hw => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Option.ne_none_iff_exists'.1 hw
    exact limitValue_lt n
  -- both suprema are `1`
  have h₁ : IsLUB (limitValue '' E) 1 := by
    refine ⟨?_, fun c hc => ?_⟩
    · rintro _ ⟨w, _, rfl⟩; exact hle w
    · by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have hmem : limitValue (some (2 * n)) ∈ limitValue '' E := ⟨_, ⟨n, rfl⟩, rfl⟩
      have h₂ := hc hmem
      have h₃ : 1 / (((2 * n : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      simp only [limitValue] at h₂
      linarith
  have h₂ : IsLUB (limitValue '' Eᶜ) 1 := by
    refine ⟨?_, fun c hc => hc ⟨none, ?_, rfl⟩⟩
    · rintro _ ⟨w, _, rfl⟩; exact hle w
    · rintro ⟨n, hn⟩; exact Option.some_ne_none _ hn.symm
  rw [(hsup E ⟨some 0, 0, rfl⟩).unique h₁,
    (hsup Eᶜ ⟨none, by rintro ⟨n, hn⟩; exact Option.some_ne_none _ hn.symm⟩).unique h₂]

/-! ### Worst realization (Sections 2.2.1, 2.4.2, 3.2 and 3.4.1) -/

/-- Sections 2.2.1 and 2.4.2, *worst realization*: let `a(S)` be the infimum of the values of the
members of `S`, for non-empty `S`, and let `w₀` be the unique worst world.  If there are at least
three worlds, there are propositions `S`, `T` such that `S` is good and `S ∪ T` is not, against
Distribution, and `S ∩ T'` is good and `S ∪ T'` is not, against condition 1.  `W` may be infinite, and
the value of `∅` plays no role. -/
theorem worst_realization_fails {v : W → V} {a : Set W → V}
    (hinf : ∀ S : Set W, S.Nonempty → IsGLB (v '' S) (a S)) {w₀ w₁ w₂ : W}
    (hmin : ∀ w, w ≠ w₀ → v w₀ < v w) (h₁ : w₁ ≠ w₀) (h₂ : w₂ ≠ w₀) (h₁₂ : w₁ ≠ w₂) :
    (a ({w₁} : Set W)ᶜ < a {w₁} ∧ ¬ a (({w₁} ∪ {w₀} : Set W))ᶜ < a ({w₁} ∪ {w₀})) ∧
      (a (({w₁} ∩ {w₀, w₁} : Set W))ᶜ < a ({w₁} ∩ {w₀, w₁}) ∧
        ¬ a (({w₁} ∪ {w₀, w₁} : Set W))ᶜ < a ({w₁} ∪ {w₀, w₁})) := by
  have hbot : ∀ w, v w₀ ≤ v w := fun w => by
    by_cases h : w = w₀
    · rw [h]
    · exact (hmin w h).le
  have h₀ : ∀ S : Set W, w₀ ∈ S → a S = v w₀ := fun S hS =>
    le_antisymm ((hinf S ⟨_, hS⟩).1 ⟨w₀, hS, rfl⟩) ((hinf S ⟨_, hS⟩).2 (by
      rintro _ ⟨w, _, rfl⟩; exact hbot w))
  have hge : ∀ S : Set W, S.Nonempty → v w₀ ≤ a S := fun S hS => (hinf S hS).2 (by
    rintro _ ⟨w, _, rfl⟩; exact hbot w)
  have e₁ : a {w₁} = v w₁ := (hinf _ ⟨_, rfl⟩).unique (by simp)
  have good₁ : a ({w₁} : Set W)ᶜ < a {w₁} := by
    rw [h₀ _ (by simpa using h₁.symm), e₁]; exact hmin _ h₁
  have bad : ¬ a (({w₁} ∪ {w₀} : Set W))ᶜ < a ({w₁} ∪ {w₀}) := by
    rw [h₀ ({w₁} ∪ {w₀}) (by simp), not_lt]
    exact hge _ ⟨w₂, by simp [h₁₂.symm, h₂]⟩
  have e₂ : ({w₁} ∩ {w₀, w₁} : Set W) = {w₁} := by ext w; simp
  have e₃ : ({w₁} ∪ {w₀, w₁} : Set W) = {w₁} ∪ {w₀} := by ext w; simp
  rw [e₂, e₃]
  exact ⟨⟨good₁, bad⟩, good₁, bad⟩

/-- The same at the level of formulas: Distribution and condition 1 fail if formulas express the
propositions in question. -/
theorem worst_realization_fails_formulas {v : W → V} {a : Set W → V}
    (hinf : ∀ S : Set W, S.Nonempty → IsGLB (v '' S) (a S)) {w₀ w₁ w₂ : W}
    (hmin : ∀ w, w ≠ w₀ → v w₀ < v w) (h₁ : w₁ ≠ w₀) (h₂ : w₂ ≠ w₀) (h₁₂ : w₁ ≠ w₂)
    {I : ℕ → Set W} {g : Set W} (hs : Function.Surjective (dens a I g)) :
    ¬ (intensional a I g).Distribution ∧ ¬ (intensional a I g).Condition1 := by
  obtain ⟨⟨g₁, b₁⟩, g₂, b₂⟩ := worst_realization_fails hinf hmin h₁ h₂ h₁₂
  obtain ⟨φ, hφ⟩ := hs {w₁}
  obtain ⟨ψ, hψ⟩ := hs {w₀}
  obtain ⟨χ, hχ⟩ := hs {w₀, w₁}
  refine ⟨fun hD => b₁ ?_, fun hC => b₂ ?_⟩
  · have := (Model.distribution_iff.1 hD φ ψ).2 (Or.inl (intensional_good_iff.2 (by rwa [hφ])))
    rwa [intensional_good_iff, dens_or, hφ, hψ] at this
  · have := Model.valid_good_imp_good.1 (hC φ χ)
      (intensional_good_iff.2 (by rwa [dens_and, hφ, hχ]))
    rwa [intensional_good_iff, dens_or, hφ, hχ] at this

/-- Sections 3.2 and 3.4.1: valuations by worst realization violate (MV) "as soon as two worlds
differ in value". -/
theorem worst_realization_not_mono {v : W → V} {a : Set W → V}
    (hinf : ∀ S : Set W, S.Nonempty → IsGLB (v '' S) (a S)) {w₀ w₁ : W} (h : v w₀ < v w₁) :
    ¬ Monotone a := fun hmono => by
  have h₁ : a {w₁} = v w₁ := (hinf _ ⟨_, rfl⟩).unique (by simp)
  have h₂ : a {w₀, w₁} ≤ v w₀ := (hinf _ ⟨w₀, by simp⟩).1 ⟨w₀, by simp, rfl⟩
  have h₃ := hmono (show ({w₁} : Set W) ⊆ {w₀, w₁} by simp)
  rw [h₁] at h₃
  exact absurd (h₃.trans h₂) (not_le.2 h)

/-- The same at the level of formulas, for (MV) and for BPP (Remark 3.17), if every set of worlds is
expressed by a formula. -/
theorem worst_realization_violates_mv {v : W → V} {a : Set W → V}
    (hinf : ∀ S : Set W, S.Nonempty → IsGLB (v '' S) (a S)) {w₀ w₁ : W} (h : v w₀ < v w₁)
    {I : ℕ → Set W} {g : Set W} (hs : Function.Surjective (dens a I g)) :
    ¬ (intensional a I g).MV ∧ ¬ (intensional a I g).BPP :=
  have hmv : ¬ (intensional a I g).MV := fun hmv =>
    worst_realization_not_mono hinf h ((intensional_mv_iff hs).1 hmv)
  ⟨hmv, mt Model.remark_3_17.1 hmv⟩

end Scope

/-! ### Section 3.1: neutral propositions and conditions 1 to 3 -/

/-- Section 3.1: `M(W, a)` with four worlds and `a(W₁)` the number of members of `W₁` satisfies
conditions 1–3 (and (MV) and Necessity Implies Goodness) and has neutral propositions. -/
theorem four_worlds_cardinality (I : ℕ → Set (Fin 4)) (g : Set (Fin 4)) :
    let M := intensional (fun S : Set (Fin 4) => S.ncard) I g
    (M.Condition1 ∧ M.Condition2 ∧ M.Condition3) ∧ M.MV ∧ M.NecImpGood ∧
      ({0, 1} : Set (Fin 4)).ncard = (({0, 1} : Set (Fin 4))ᶜ).ncard := by
  intro M
  have hMV : M.MV := intensional_mv fun S T hST => Set.ncard_le_ncard hST (Set.toFinite T)
  have hN : M.NecImpGood := intensional_nig_iff.2 (by simp [Set.ncard_univ])
  refine ⟨⟨hMV.condition1, Model.condition2_of_nig intensional_dn hN, Model.condition3⟩, hMV, hN, ?_⟩
  have h₁ : ({0, 1} : Set (Fin 4)).ncard = 2 := Set.ncard_pair (by decide)
  have h₂ := Set.ncard_add_ncard_compl ({0, 1} : Set (Fin 4))
  rw [h₁, Nat.card_eq_fintype_card, Fintype.card_fin] at h₂
  rw [h₁]
  omega

/-! ### Section 3.2: LPP in finite intensional models -/

/-- Section 3.2, after Proposition 3.13: let `M(W, a)` be an intended model in which every set of
worlds is expressed by a formula, and let `w*` be its ideal world.  Then LPP holds iff
`a({w*}) = a(W)`. -/
theorem lpp_iff_singleton_value {V : Type v} [LinearOrder V] {W : Type u} [Nonempty W]
    {a : Set W → V} {I : ℕ → Set W} {g : Set W} (hM : (intensional a I g).Intended)
    (hs : Function.Surjective (dens a I g)) {w₀ : W}
    (h₀ : (intensional a I g).IdealAt (hat a I g w₀)) :
    (intensional a I g).LPP ↔ a {w₀} = a Set.univ := by
  have hmono : Monotone a := (intensional_mv_iff hs).1 hM.mv
  rw [Model.proposition_3_13_2 hM]
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := hs {w₀}
    obtain ⟨ψ, hψ⟩ := hs Set.univ
    have := h φ ψ ((h₀ φ).2 (by rw [sat_hat, hφ]; rfl)) ((h₀ ψ).2 (by rw [sat_hat, hψ]; trivial))
    change a (dens a I g φ) = a (dens a I g ψ) at this
    rwa [hφ, hψ] at this
  · intro h φ ψ hφ hψ
    have key : ∀ χ, intensional a I g ⊨ δ χ → a (dens a I g χ) = a Set.univ := fun χ hχ => by
      have hmem : w₀ ∈ dens a I g χ := (h₀ χ).1 hχ
      exact le_antisymm (hmono (Set.subset_univ _))
        (h ▸ hmono (Set.singleton_subset_iff.2 hmem))
    exact (key φ hφ).trans (key ψ hψ).symm

/-! ### Section 3.5: domain-relative value -/

section Domains

variable {W : Type u} [Nonempty W]

/-- Section 3.5: a global valuation from domain values.  If the aggregation function `F` is monotone,
then a world that is at least as good as another in every domain has at least its global value. -/
theorem monotone_aggregation {C : Type*} {Vc : C → Type*} [∀ c, Preorder (Vc c)] {V : Type v}
    [LinearOrder V] {F : (∀ c, Vc c) → V} (hF : Monotone F) (vc : ∀ c, W → Vc c) {w w' : W}
    (h : ∀ c, vc c w ≤ vc c w') : F (fun c => vc c w) ≤ F fun c => vc c w' := hF h

/-- Section 3.5: Pareto dominance is not a total order. -/
theorem pareto_not_total : ¬ ∀ x y : ℕ × ℕ, x ≤ y ∨ y ≤ x := fun h => by
  have := h (1, 0) (0, 1); simp at this

open Classical in
/-- The sum of the three domain valuations of Section 3.5: each assigns `1` to the propositions that
hold at its ideal world and `0` to the others. -/
noncomputable def domainSum (w₁ w₂ w₃ : W) (S : Set W) : ℕ :=
  twoValued 0 1 w₁ S + twoValued 0 1 w₂ S + twoValued 0 1 w₃ S

/-- Section 3.5: each domain valuation satisfies Distribution. -/
theorem domain_distribution (w₁ : W) (I : ℕ → Set W) (g : Set W) :
    (intensional (twoValued (0 : ℕ) 1 w₁) I g).Distribution :=
  (remark_2_13_twoValued Nat.zero_lt_one I g).2.2.1

/-- Section 3.5: on the sum a proposition is good iff it holds at two or more of the three ideals. -/
theorem domainSum_lt_iff (w₁ w₂ w₃ : W) (S : Set W) :
    domainSum w₁ w₂ w₃ Sᶜ < domainSum w₁ w₂ w₃ S ↔
      (w₁ ∈ S ∧ w₂ ∈ S) ∨ (w₁ ∈ S ∧ w₃ ∈ S) ∨ (w₂ ∈ S ∧ w₃ ∈ S) := by
  by_cases h₁ : w₁ ∈ S <;> by_cases h₂ : w₂ ∈ S <;> by_cases h₃ : w₃ ∈ S <;>
    simp [domainSum, twoValued, h₁, h₂, h₃]

/-- Section 3.5: with three worlds the sum makes the same propositions good as the majority model. -/
theorem domainSum_majority {V : Type v} [LinearOrder V] {lo hi : V} (h : lo < hi)
    (S : Set (Fin 3)) :
    domainSum 0 1 2 Sᶜ < domainSum 0 1 2 S ↔ majority lo hi Sᶜ < majority lo hi S := by
  rw [domainSum_lt_iff, majority_lt_iff h, nontrivial_fin3]

end Domains

end AL
