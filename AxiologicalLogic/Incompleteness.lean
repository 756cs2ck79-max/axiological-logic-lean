import AxiologicalLogic.Completeness

/-!
# Incompleteness (Sections 5.1 to 5.4, 5.5.1 and 5.7)

Definition 5.1, the Gap Theorem 5.2, Proposition 5.3, Theorem 5.4, Corollaries 5.5 and 5.6,
Proposition 5.7, Lemma 5.8, Proposition 5.10, Proposition 5.29 and the claims of the text between them.

The necessary-values conjecture (Definition 5.9) is a philosophical claim about "the genuine order of
values" and "all the possible worlds".  It is not formalized.  Proposition 5.10 uses only its
consequence (NV3), that `M_true` is an intended model, and is proved here for every intended model.
-/

namespace AL

universe u v

variable {Γ : Set Fml} {φ ψ : Fml}

/-! ### Section 5.1: two notions of incompleteness -/

/-- A set of formulas "that contains the negation of each of its members" (Definition 5.1). -/
def NegClosed (F : Set Fml) : Prop := ∀ φ ∈ F, ∼φ ∈ F

/-- **Definition 5.1(1) (Two Notions of Incompleteness)** [def:incompleteness]: `T` is
*negation-incomplete on `F`*. -/
def NegationIncomplete (T F : Set Fml) : Prop := ∃ φ ∈ F, φ ∉ T ∧ ∼φ ∉ T

/-- **Definition 5.1(2) (Two Notions of Incompleteness)** [def:incompleteness]: `T` is *semantically
incomplete* relative to the class `𝒞` of models. -/
def SemanticallyIncomplete {V : Type v} [LinearOrder V] (T : Set Fml) (𝒞 : Model.{u} V → Prop) :
    Prop := ∃ φ, (∀ M, 𝒞 M → M ⊨ φ) ∧ φ ∉ T

/-- The set of theorems of `AL`. -/
def theorems : Set Fml := {φ | ⊢ φ}

/-- The set `L_ev` of evaluative formulas. -/
def Lev : Set Fml := {φ | φ.Evaluative}

theorem Lev_negClosed : NegClosed Lev := fun _ h => h.neg

/-- Soundness for designation structures: a corollary of soundness and Lemma 4.10. -/
theorem Designation.sound {W : Type u} (D : Designation W) (h : Derives ALax Γ φ) (w : W)
    (hΓ : ∀ γ ∈ Γ, w ∈ D.truthSet γ) : w ∈ D.truthSet φ :=
  (lemma_4_10_2' D Nat.zero_lt_one (Equiv.refl _) φ w).1 <|
    Model.soundness_derives (lemma_4_10_3 D Nat.zero_lt_one (Equiv.refl _)) h _ fun γ hγ =>
      (lemma_4_10_2' D Nat.zero_lt_one (Equiv.refl _) γ w).2 (hΓ γ hγ)

theorem Designation.sound_thm {W : Type u} (D : Designation W) (h : ⊢ φ) (w : W) :
    w ∈ D.truthSet φ := D.sound (Γ := ∅) (.of_prov h) w (by simp)

/-- The designation structure on two worlds in which every variable and `𝔤` hold at `0` only. -/
def twoWorlds (star : Fin 2) : Designation (Fin 2) where
  ι _ := {0}
  g := {0}
  g_nonempty := Set.singleton_nonempty _
  g_ne_univ := singleton_zero_ne_univ
  star := star

/-- Section 5.1: `AL` proves neither `p` nor `¬p`, if `p` is a propositional variable. -/
theorem not_thm_var (n : ℕ) : ¬ ⊢ Fml.var n ∧ ¬ ⊢ ∼(Fml.var n) := by
  refine ⟨fun h => ?_, fun h => (twoWorlds 0).sound_thm h 0 (Set.mem_singleton _)⟩
  have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := (twoWorlds 0).sound_thm h 1
  simp at this

/-- Section 5.1: on the set of all formulas negation incompleteness is trivial. -/
theorem negationIncomplete_univ : NegationIncomplete theorems Set.univ :=
  ⟨.var 0, trivial, (not_thm_var 0).1, (not_thm_var 0).2⟩

/-! ### Section 5.2: the Gap Theorem -/

/-- Neither `δ(p)` nor `δ(¬p)` is a theorem of `AL` (Gap Theorem 5.2, first part), and neither is the
negation of `δ(p)`. -/
theorem gap_syntactic (n : ℕ) :
    ¬ ⊢ δ (Fml.var n) ∧ ¬ ⊢ δ (∼(Fml.var n)) ∧ ¬ ⊢ ∼(δ (Fml.var n)) := by
  obtain ⟨M₁, M₂, h₁, h₂, hp₁, hp₂⟩ := lemma_2_2_general Nat.zero_lt_one n
  have hneg : ¬ ⊢ δ (∼(Fml.var n)) := fun h =>
    h₁.dn.not_good_and_good_neg ⟨hp₁, Model.soundness h₁ h⟩
  exact ⟨fun h => h₂.dn.not_good_and_good_neg ⟨Model.soundness h₂ h, hp₂⟩, hneg,
    fun h => hneg (h.tc2 (thm_not_good _) (by bool_taut))⟩

/-- **Theorem 5.2 (The Gap)** [thm:gap]: there is a formula `φ` such that `AL ⊬ δ(φ)` and
`AL ⊬ δ(¬φ)`, while every intended model makes one of the two true at every world. -/
theorem theorem_5_2 : ∃ φ : Fml, ¬ ⊢ δ φ ∧ ¬ ⊢ δ (∼φ) ∧
    ∀ (V : Type v) [LinearOrder V] (M : Model.{u} V), M.Intended →
      ∀ w : M.W, M.Sat w (δ φ) ∨ M.Sat w (δ (∼φ)) :=
  ⟨.var 0, (gap_syntactic 0).1, (gap_syntactic 0).2.1, fun _ _ _ hM w =>
    Model.sat_or.1 (Model.soundness hM (lemma_4_11_1 (axioms_subset _) (.var 0)) w)⟩

/-- Proof of Theorem 5.2, part (I): `⊢ □(δ(φ) ∨ δ(¬φ))`, for every `φ`. -/
theorem gap_boxed (φ : Fml) : ⊢ □(δ φ ⋎ δ (∼φ)) := Prov.nec (lemma_4_11_1 (axioms_subset _) φ)

/-- After Theorem 5.2: the derivation of `δ(φ) ∨ δ(¬φ)` does not use DISJ-SEM. -/
theorem gap_disjunction_without_DISJ (φ : Fml) :
    Prov (axioms {.A1t, .A3, .A4, .BP, .CW, .NW}) (δ φ ⋎ δ (∼φ)) := lemma_4_11_1 subset_rfl φ

section Models

variable {V : Type v} [LinearOrder V] {M : Model.{u} V}

/-- Proof of Theorem 5.2, part (I'), "from boxed disjunction to boxed disjunct".  It holds in every
model. -/
theorem gap_boxed_disjunct (w : M.W) (h : M.Sat w (□(δ φ ⋎ δ (∼φ)))) :
    M.Sat w (□(δ φ)) ∨ M.Sat w (□(δ (∼φ))) :=
  (Model.sat_or.1 (Model.sat_box.1 h w)).imp Model.proposition_2_4_box Model.proposition_2_4_box

/-- After Theorem 5.2: every intended model makes exactly one of `δ(φ)`, `δ(¬φ)` true throughout its
worlds. -/
theorem exactly_one_good (hM : M.Intended) (φ : Fml) :
    (M ⊨ δ φ ∧ ∀ w, ¬ M.Sat w (δ (∼φ))) ∨ (M ⊨ δ (∼φ) ∧ ∀ w, ¬ M.Sat w (δ φ)) := by
  by_cases h : M.Good φ
  · exact Or.inl ⟨h, fun w hw => hM.dn.not_good_and_good_neg ⟨h, Model.sat_good_iff_good.1 hw⟩⟩
  · exact Or.inr ⟨hM.hasIdeal.good_neg.2 h, fun w hw => h (Model.sat_good_iff_good.1 hw)⟩

end Models

/-- Proof of Theorem 5.2, part (II): the values displayed for the representations `R₁` and `R₂` are
those of the best-realization valuations for `v₁ = (10, 3)` and `v₂ = (5, 10)`, with `⊥_V = 0`.  The
sets are those of `⊤`, `φ`, `¬φ`, `⊥`. -/
theorem gap_values :
    let A₁ := best (![10, 3] : Fin 2 → ℕ) 0
    let A₂ := best (![5, 10] : Fin 2 → ℕ) 0
    (A₁ Set.univ = 10 ∧ A₁ {0} = 10 ∧ A₁ {0}ᶜ = 3 ∧ A₁ ∅ = 0) ∧
      (A₂ Set.univ = 10 ∧ A₂ {0} = 5 ∧ A₂ {0}ᶜ = 10 ∧ A₂ ∅ = 0) := by
  have key : ∀ (v : Fin 2 → ℕ) (S : Set (Fin 2)) (w : Fin 2), w ∈ S → (∀ w' ∈ S, v w' ≤ v w) →
      best v 0 S = v w := fun v S w hw hmax =>
    (best_isGreatest ⟨w, hw⟩).unique ⟨⟨w, hw, rfl⟩, by rintro _ ⟨w', hw', rfl⟩; exact hmax w' hw'⟩
  have hc : ∀ w : Fin 2, w ∈ ({0}ᶜ : Set (Fin 2)) → w = 1 := fun w hw => by
    fin_cases w
    · exact absurd rfl hw
    · rfl
  intro A₁ A₂
  refine ⟨⟨key _ _ 0 trivial ?_, key _ _ 0 rfl ?_, key _ _ 1 (by simp) ?_, best_empty⟩,
    ⟨key _ _ 1 trivial ?_, key _ _ 0 rfl ?_, key _ _ 1 (by simp) ?_, best_empty⟩⟩
  · intro w _; revert w; decide
  · rintro w rfl; rfl
  · intro w hw; rw [hc w hw]
  · intro w _; revert w; decide
  · rintro w rfl; rfl
  · intro w hw; rw [hc w hw]

/-- After Theorem 5.2: `AL` is negation-incomplete on evaluative formulas. -/
theorem negationIncomplete_Lev : NegationIncomplete theorems Lev :=
  ⟨δ (.var 0), .good _, (gap_syntactic 0).1, (gap_syntactic 0).2.2⟩

/-- Sections 5.1 and 5.3: `AL` is not semantically incomplete relative to the class of its intended
models (over a scale with at least two values). -/
theorem not_semanticallyIncomplete {V : Type v} [LinearOrder V] {lo hi : V} (hlt : lo < hi) :
    ¬ SemanticallyIncomplete theorems (Model.Intended (V := V) : Model.{u} V → Prop) :=
  fun ⟨_, h, hn⟩ => hn ((theorem_4_12_theorems.{u} hlt).2 h)

/-! ### Weakly intended models and Proposition 5.3 -/

/-- *Weakly intended* models: the conditions of Definition 2.18 without Distribution (Section 5.2). -/
structure Model.WeaklyIntended {V : Type v} [LinearOrder V] (M : Model.{u} V) : Prop where
  dn : M.DN
  nonDegeneracy : M.NonDegeneracy
  mv : M.MV
  wit : M.WitContingent

section Weakly

variable {V : Type v} [LinearOrder V] {M : Model.{u} V}

theorem Model.Intended.weakly (h : M.Intended) : M.WeaklyIntended :=
  ⟨h.dn, h.nonDegeneracy, h.mv, h.wit⟩

/-- A weakly intended model is intended iff it satisfies Distribution. -/
theorem Model.intended_iff_weakly : M.Intended ↔ M.WeaklyIntended ∧ M.Distribution :=
  ⟨fun h => ⟨h.weakly, h.dist⟩, fun ⟨h, hD⟩ => ⟨h.dn, h.nonDegeneracy, hD, h.mv, h.wit⟩⟩

theorem Model.WeaklyIntended.nig (h : M.WeaklyIntended) : M.NecImpGood :=
  h.mv.nonDegeneracy_iff.1 h.nonDegeneracy

/-- **Proposition 5.3(1) (The Gap with Neutrality)** [prop:gap-neutrality]: in a weakly intended model
exactly one of `δ(φ)`, `δ(¬φ)`, `η(φ)` holds, and it holds at every world.  Only (DN) is used. -/
theorem proposition_5_3_1 (hM : M.WeaklyIntended) (φ : Fml) :
    (M ⊨ δ φ ∧ ∀ w, ¬ M.Sat w (δ (∼φ)) ∧ ¬ M.Sat w (η φ)) ∨
      (M ⊨ δ (∼φ) ∧ ∀ w, ¬ M.Sat w (δ φ) ∧ ¬ M.Sat w (η φ)) ∨
      (M ⊨ η φ ∧ ∀ w, ¬ M.Sat w (δ φ) ∧ ¬ M.Sat w (δ (∼φ))) := by
  simp only [Model.sat_good_iff_good, Model.sat_neut_iff_neutral, ← hM.dn.evil_iff_good_neg,
    forall_const]
  change (M.Good φ ∧ _) ∨ (M.Good (∼φ) ∧ _) ∨ (M.Neutral φ ∧ _)
  rw [← hM.dn.evil_iff_good_neg]
  have h₁ := M.trichotomy φ
  have h₂ := Model.status_exclusive (M := M) φ
  tauto

open Classical in
/-- The value assignment of `M₃` in the proof of Proposition 5.3(2). -/
noncomputable def threeValues (lo mid hi : V) (S : Set (Fin 2)) : V :=
  if S = ∅ then lo else if S = Set.univ then hi else mid

variable {lo mid hi : V}

theorem threeValues_mono (h₁ : lo < mid) (h₂ : mid < hi) : Monotone (threeValues lo mid hi) := by
  intro S T hST
  unfold threeValues
  by_cases hS : S = ∅
  · rw [ite_eq_left hS]
    split_ifs
    · exact le_rfl
    · exact (h₁.trans h₂).le
    · exact h₁.le
  · have hT : T ≠ ∅ := fun h => hS (Set.eq_empty_of_subset_empty (h ▸ hST))
    rw [ite_eq_right hS, ite_eq_right hT]
    by_cases hSu : S = Set.univ
    · rw [ite_eq_left hSu, ite_eq_left (Set.eq_univ_of_univ_subset (hSu ▸ hST))]
    · rw [ite_eq_right hSu]
      split_ifs
      · exact h₂.le
      · exact le_rfl

theorem threeValues_univ : threeValues lo mid hi Set.univ = hi := by
  simp [threeValues, Set.univ_nonempty.ne_empty]

theorem threeValues_empty : threeValues lo mid hi ∅ = lo := by simp [threeValues]

theorem threeValues_singleton : threeValues lo mid hi {0} = mid ∧ threeValues lo mid hi {0}ᶜ = mid := by
  have h₁ : ({0} : Set (Fin 2)) ≠ ∅ := (Set.singleton_nonempty _).ne_empty
  have h₂ : ({0}ᶜ : Set (Fin 2)) ≠ ∅ := fun h => singleton_zero_ne_univ (Set.compl_empty_iff.1 h)
  have h₃ : ({0}ᶜ : Set (Fin 2)) ≠ Set.univ := fun h => h₁ (Set.compl_univ_iff.1 h)
  simp [threeValues, h₂, h₃]

/-- The model `M₃` of the proof of Proposition 5.3(2): `W = {w₁, w₂}`, the value of `∅` is `lo`, that of
`{w₁}` and `{w₂}` is `mid`, that of `W` is `hi`; every variable and `𝔤` express `{w₁}`. -/
noncomputable def modelThree (lo mid hi : V) : Model.{0} V :=
  intensional (threeValues lo mid hi) (fun _ => {0}) {0}

theorem modelThree_weakly (h₁ : lo < mid) (h₂ : mid < hi) : (modelThree lo mid hi).WeaklyIntended where
  dn := intensional_dn
  nonDegeneracy := by
    refine ⟨⊤', ?_⟩
    change threeValues lo mid hi (dens _ _ _ ⊤') ≠ threeValues lo mid hi (dens _ _ _ (∼⊤'))
    rw [dens_neg, dens_top, Set.compl_univ, threeValues_univ, threeValues_empty]
    exact (h₁.trans h₂).ne'
  mv := intensional_mv (threeValues_mono h₁ h₂)
  wit := intensional_witContingent (Set.singleton_nonempty _) singleton_zero_ne_univ

theorem modelThree_neutral (n : ℕ) :
    modelThree lo mid hi ⊨ η (Fml.var n) ∧ modelThree lo mid hi ⊨ η 𝔤 := by
  have h : threeValues lo mid hi {0} = threeValues lo mid hi {0}ᶜ :=
    threeValues_singleton.1.trans threeValues_singleton.2.symm
  exact ⟨intensional_neutral_iff.2 h, intensional_neutral_iff.2 h⟩

/-- **Proposition 5.3(2) (The Gap with Neutrality)** [prop:gap-neutrality], first sentence: each of
`δ(p)`, `δ(¬p)`, `η(p)` is valid in some weakly intended model, over a scale with three values. -/
theorem proposition_5_3_2 (h₁ : lo < mid) (h₂ : mid < hi) (n : ℕ) :
    ∃ M₁ M₂ M₃ : Model.{0} V, M₁.WeaklyIntended ∧ M₂.WeaklyIntended ∧ M₃.WeaklyIntended ∧
      M₁ ⊨ δ (Fml.var n) ∧ M₂ ⊨ δ (∼(Fml.var n)) ∧ M₃ ⊨ η (Fml.var n) := by
  obtain ⟨M₁, M₂, k₁, k₂, hp₁, hp₂⟩ := lemma_2_2_general (h₁.trans h₂) n
  exact ⟨M₁, M₂, _, k₁.weakly, k₂.weakly, modelThree_weakly h₁ h₂, hp₁, hp₂,
    (modelThree_neutral n).1⟩

/-- **Proposition 5.3(2) (The Gap with Neutrality)** [prop:gap-neutrality], second sentence: a system
whose theorems are valid in all weakly intended models proves none of the three formulas and the
negation of none. -/
theorem proposition_5_3_2' (h₁ : lo < mid) (h₂ : mid < hi) (T : Set Fml)
    (hT : ∀ χ ∈ T, ∀ M : Model.{0} V, M.WeaklyIntended → M ⊨ χ) (n : ℕ) :
    ∀ χ ∈ ({δ (Fml.var n), δ (∼(Fml.var n)), η (Fml.var n)} : Set Fml), χ ∉ T ∧ ∼χ ∉ T := by
  obtain ⟨M₁, M₂, M₃, k₁, k₂, k₃, hp₁, hp₂, hp₃⟩ := proposition_5_3_2 h₁ h₂ n
  -- each of the three formulas is valid in one of the models and holds at no world of the other two
  have excl : ∀ {M : Model.{0} V}, M.WeaklyIntended →
      ¬ (M ⊨ δ (Fml.var n) ∧ M ⊨ δ (∼(Fml.var n))) ∧
      ¬ (M ⊨ δ (Fml.var n) ∧ M ⊨ η (Fml.var n)) ∧
      ¬ (M ⊨ δ (∼(Fml.var n)) ∧ M ⊨ η (Fml.var n)) := fun {M} hM => by
    obtain ⟨w⟩ : Nonempty M.W := inferInstance
    rcases proposition_5_3_1 hM (.var n) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      exact ⟨fun h' => by have := h w; have := h'.1 w; have := h'.2 w; tauto,
        fun h' => by have := h w; have := h'.1 w; have := h'.2 w; tauto,
        fun h' => by have := h w; have := h'.1 w; have := h'.2 w; tauto⟩
  rintro χ (rfl | rfl | rfl)
  · exact ⟨fun h => (excl k₂).1 ⟨hT _ h _ k₂, hp₂⟩,
      fun h => Model.not_valid_and_neg ⟨hp₁, hT _ h _ k₁⟩⟩
  · exact ⟨fun h => (excl k₁).1 ⟨hp₁, hT _ h _ k₁⟩,
      fun h => Model.not_valid_and_neg ⟨hp₂, hT _ h _ k₂⟩⟩
  · exact ⟨fun h => (excl k₁).2.1 ⟨hp₁, hT _ h _ k₁⟩,
      fun h => Model.not_valid_and_neg ⟨hp₃, hT _ h _ k₃⟩⟩

/-- The schemata of `AL` other than BP, NW and DISJ-SEM. -/
def weakSchemata : Set Schema := {.BP, .NW, .DISJ}ᶜ

/-- After Proposition 5.3: the axioms of `AL` other than BP, NW and DISJ-SEM are valid in all weakly
intended models. -/
theorem weakly_valid_axioms (hM : M.WeaklyIntended) : ∀ χ ∈ axioms weakSchemata, M ⊨ χ := by
  rintro χ ⟨s, hs, hχ⟩
  have hmono : ∀ φ ψ, M.Good φ → (∀ w, M.Sat w φ → M.Sat w ψ) → M.Good ψ :=
    fun φ ψ => hM.mv.good_of_imp
  cases s
  case BP | NW | DISJ => simp [weakSchemata] at hs
  case A1t => obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_A1t φ
  case A1e => obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_A1e φ
  case A2 => obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_A2_iff.2 (Model.theorem_2_8_3 hM.mv).2.2 φ
  case A3 => obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_A3 hM.dn φ
  case A4 => obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_A4 hM.dn φ
  case CW => cases hχ; exact Model.valid_CW_iff.2 hM.wit
  case EXT => obtain ⟨φ, ψ, rfl⟩ := hχ; exact Model.valid_EXT hmono φ ψ
  case MONO => obtain ⟨φ, ψ, rfl⟩ := hχ; exact Model.valid_MONO hmono φ ψ
  case CIPd => obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_CIPd φ
  case CIPe => obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_CIPe φ
  case IP => obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_IP φ

/-- After Proposition 5.3: that system proves the disjunction of the three verdicts, by A1 and A4, and
for a propositional variable it proves none of the three. -/
theorem weak_system (φ : Fml) (n : ℕ) :
    Prov (axioms weakSchemata) (δ φ ⋎ δ (∼φ) ⋎ η φ) ∧
      ¬ Prov (axioms weakSchemata) (δ (Fml.var n)) ∧
      ¬ Prov (axioms weakSchemata) (δ (∼(Fml.var n))) ∧
      ¬ Prov (axioms weakSchemata) (η (Fml.var n)) := by
  have h : axioms {.A1t, .A4} ⊆ axioms weakSchemata :=
    axioms_mono (by rintro s (rfl | rfl) <;> simp [weakSchemata])
  have key := proposition_5_3_2' (V := ℕ) (lo := 0) (mid := 1) (hi := 2) (by decide) (by decide)
    {χ | Prov (axioms weakSchemata) χ}
    (fun χ hχ M hM => Model.sound_of_axioms (weakly_valid_axioms hM) hχ) n
  exact ⟨.tc2 (.a1t h φ) (.a4 h φ) (by bool_taut), (key _ (by simp)).1, (key _ (by simp)).1,
    (key _ (by simp)).1⟩

/-- After Proposition 5.3: `AL` itself is not sound for the weakly intended models, because it proves
that no proposition is neutral.  NW and DISJ-SEM fail in `M₃`. -/
theorem not_sound_for_weakly (h₁ : lo < mid) (h₂ : mid < hi) :
    ∃ M : Model.{0} V, M.WeaklyIntended ∧ (∃ φ, ⊢ φ ∧ ¬ M ⊨ φ) ∧ ¬ M ⊨ ∼(η 𝔤) ∧
      ¬ M ⊨ (δ (Fml.var 0 ⋎ ∼(Fml.var 0)) ➝ δ (Fml.var 0) ⋎ δ (∼(Fml.var 0))) := by
  have hw := modelThree_weakly h₁ h₂
  have hn := modelThree_neutral (lo := lo) (mid := mid) (hi := hi) 0
  refine ⟨_, hw, ⟨_, thm_unn 𝔤, fun h => Model.not_valid_and_neg ⟨hn.2, h⟩⟩,
    fun h => Model.not_valid_and_neg ⟨hn.2, h⟩, fun h => ?_⟩
  obtain ⟨w⟩ : Nonempty (modelThree lo mid hi).W := inferInstance
  have h' := Model.sat_or.1 (Model.sat_imp.1 (h w)
    (Model.sat_good_iff_good.2 (hw.nig _ (Model.valid_box.2 Model.valid_top))))
  rcases proposition_5_3_1 hw (.var 0) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact (h w).2 (hn.1 w)
  · exact (h w).2 (hn.1 w)
  · exact h'.elim (h w).1 (h w).2

open Classical in
/-- BP, too, fails in some weakly intended model: three worlds, `φ` holds at the first and `ψ` at the
first two, and a set has the value `hi` iff it contains the first world or both others. -/
theorem BP_fails_weakly (h : lo < hi) : ∃ M : Model.{0} V, M.WeaklyIntended ∧
    ¬ M ⊨ (□(Fml.var 0 ➝ 𝔤) ⋏ ∼□(∼(Fml.var 0) ➝ 𝔤) ⋏ ∼(η 𝔤) ➝ ∼(η (Fml.var 0))) := by
  let a : Set (Fin 3) → V := fun S => if 0 ∈ S ∨ (1 ∈ S ∧ 2 ∈ S) then hi else lo
  have hmono : Monotone a := fun S T hST => by
    by_cases hS : 0 ∈ S ∨ (1 ∈ S ∧ 2 ∈ S)
    · have hT : 0 ∈ T ∨ (1 ∈ T ∧ 2 ∈ T) := hS.imp (@hST 0) (And.imp (@hST 1) (@hST 2))
      simp [a, hS, hT]
    · by_cases hT : 0 ∈ T ∨ (1 ∈ T ∧ 2 ∈ T) <;> simp [a, hS, hT, h.le]
  let I : ℕ → Set (Fin 3) := fun _ => {0}
  let g : Set (Fin 3) := {0, 1}
  have ha0 : a {0} = hi := by simp [a]
  have ha0' : a {0}ᶜ = hi := by simp [a]
  have hag : a g = hi := by simp [a, g]
  have hag' : a gᶜ = lo := by simp [a, g]
  have hau : a Set.univ = hi := by simp [a]
  have hae : a ∅ = lo := by simp [a]
  refine ⟨intensional a I g, ⟨intensional_dn, ⟨𝔤, ?_⟩, intensional_mv hmono,
    intensional_witContingent ⟨0, by simp [g]⟩ fun hu => ?_⟩, fun hv => ?_⟩
  · change a g ≠ a gᶜ
    rw [hag, hag']; exact h.ne'
  · have : (2 : Fin 3) ∈ g := hu ▸ Set.mem_univ _
    simp [g] at this
  · have hv' := hv (hat a I g 0)
    rw [Model.sat_imp, Model.sat_and, Model.sat_and, Model.sat_neg, Model.sat_neg, Model.sat_neg,
      Model.sat_neut_iff_neutral, Model.sat_neut_iff_neutral, intensional_neutral_iff,
      intensional_neutral_iff, Model.sat_box, Model.sat_box, ← Model.valid_box,
      ← Model.valid_box (φ := ∼(Fml.var 0) ➝ 𝔤), valid_box_imp_intensional,
      valid_box_imp_intensional] at hv'
    refine hv' ⟨?_, fun hsub => ?_, ?_⟩ ?_
    · intro w hw; exact Or.inl hw
    · have : (2 : Fin 3) ∈ g := hsub (by simp [I])
      simp [g] at this
    · change ¬ a g = a gᶜ
      rw [hag, hag']; exact h.ne'
    · change a {0} = a {0}ᶜ
      rw [ha0, ha0']

end Weakly

/-! ### Section 5.2.2: descriptive premises -/

section Descriptive

/-- The structure that differs from `D` only in the designated world (the `D₁` of the proof of Theorem
5.4). -/
def Designation.move {W : Type u} (D : Designation W) (w₁ : W) : Designation W := { D with star := w₁ }

/-- Descriptive formulas have the same truth set, whichever world is designated. -/
theorem Designation.truthSet_move {W : Type u} (D : Designation W) (w₁ : W) (hφ : φ.Descriptive) :
    (D.move w₁).truthSet φ = D.truthSet φ := by
  induction φ with
  | var n => rfl
  | wit => rfl
  | neg φ ih => exact congrArg _ (ih hφ)
  | or φ ψ ih₁ ih₂ => exact congrArg₂ (· ∪ ·) (ih₁ hφ.1) (ih₂ hφ.2)
  | box φ ih => change {_w | _ = _} = {_w | _ = _}; rw [ih hφ]
  | good | evil | neut => exact hφ.elim

/-- **Theorem 5.4 (Descriptive Premises)** [thm:descriptive-premises]: for descriptive `Γ` and `φ`,
`Γ ⊢ δ(φ)` iff `Γ ⊢ □φ`. -/
theorem theorem_5_4 (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hφ : φ.Descriptive) :
    Derives ALax Γ (δ φ) ↔ Derives ALax Γ (□φ) := by
  refine ⟨fun h => ?_, .mp' (thm_nig φ)⟩
  by_contra hn
  obtain ⟨W, D, w, hw, hbox⟩ := exists_designation hn
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ ∉ D.truthSet φ := by
    by_contra hne; push Not at hne; exact hbox (Set.eq_univ_of_forall hne)
  have : w₁ ∈ (D.move w₁).truthSet φ :=
    (D.move w₁).sound h w fun γ hγ => by rw [D.truthSet_move w₁ (hΓ γ hγ)]; exact hw γ hγ
  rw [D.truthSet_move w₁ hφ] at this
  exact hw₁ this

/-- The corresponding claim for `δ(¬φ)`, and so for `¬δ(φ)`. -/
theorem theorem_5_4_neg (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hφ : φ.Descriptive) :
    Derives ALax Γ (∼(δ φ)) ↔ Derives ALax Γ (□(∼φ)) := by
  rw [← theorem_5_4 (φ := ∼φ) hΓ hφ]
  exact ⟨fun h => h.tc2 (.of_prov (thm_not_good φ)) (by bool_taut),
    fun h => h.tc2 (.of_prov (thm_not_good φ)) (by bool_taut)⟩

/-- Section 1: "Descriptive premises do not close this gap unless they entail `□p` or entail
`□¬p`." -/
theorem gap_closed_iff (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hφ : φ.Descriptive) :
    Derives ALax Γ (δ φ) ∨ Derives ALax Γ (∼(δ φ)) ↔
      Derives ALax Γ (□φ) ∨ Derives ALax Γ (□(∼φ)) :=
  or_congr (theorem_5_4 hΓ hφ) (theorem_5_4_neg hΓ hφ)

/-- **Corollary 5.5 (Descriptive Silence)** [cor:descriptive-information]. -/
theorem corollary_5_5 (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hc : Consistent ALax Γ) (hφ : φ.Descriptive)
    (h : Derives ALax Γ (◇φ ⋏ ◇(∼φ))) :
    ¬ Derives ALax Γ (δ φ) ∧ ¬ Derives ALax Γ (∼(δ φ)) := by
  rw [consistent_iff] at hc
  constructor
  · intro h'
    have h₁ : Derives ALax Γ (□(∼(∼φ))) :=
      .mp' (.box_mono (.taut (by bool_taut))) ((theorem_5_4 hΓ hφ).1 h')
    exact hc (h.tc2 h₁ (by unfold Fml.dia; bool_taut))
  · intro h'
    exact hc (h.tc2 ((theorem_5_4_neg hΓ hφ).1 h') (by unfold Fml.dia; bool_taut))

/-- **Corollary 5.6 (No Descriptive Definition)** [cor:no-definition]. -/
theorem corollary_5_6 (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hφ : φ.Descriptive) (hψ : ψ.Descriptive)
    (hc : Consistent ALax (insert (◇φ ⋏ ◇(∼φ)) Γ)) : ¬ Derives ALax Γ (δ φ ⭤ ψ) := by
  intro h
  set Γ' := insert (◇φ ⋏ ◇(∼φ)) Γ with hΓ'
  have hdesc : ∀ γ ∈ Γ', γ.Descriptive := by
    rintro γ (rfl | hγ)
    · simp [hφ]
    · exact hΓ γ hγ
  -- `Γ' ∪ {ψ}` or `Γ' ∪ {¬ψ}` is consistent
  have key : Consistent ALax (insert ψ Γ') ∨ Consistent ALax (insert (∼ψ) Γ') := by
    by_contra hne
    rw [not_or, consistent_iff, consistent_iff, not_not, not_not,
      Derives.deduction (φ := ψ), Derives.deduction (φ := ∼ψ)] at hne
    exact consistent_iff.1 hc (hne.1.tc2 hne.2 (by bool_taut))
  rcases key with hk | hk
  · have hs : Γ' ⊆ insert ψ Γ' := Set.subset_insert _ _
    refine (corollary_5_5 (φ := φ) ?_ hk hφ (.of_mem (hs (Set.mem_insert _ _)))).1 ?_
    · rintro γ (rfl | hγ)
      · exact hψ
      · exact hdesc γ hγ
    · exact (h.mono ((Set.subset_insert _ _).trans hs)).tc2 (.of_mem (Set.mem_insert _ _))
        (by bool_taut)
  · have hs : Γ' ⊆ insert (∼ψ) Γ' := Set.subset_insert _ _
    refine (corollary_5_5 (φ := φ) ?_ hk hφ (.of_mem (hs (Set.mem_insert _ _)))).2 ?_
    · rintro γ (rfl | hγ)
      · exact hψ
      · exact hdesc γ hγ
    · exact (h.mono ((Set.subset_insert _ _).trans hs)).tc2 (.of_mem (Set.mem_insert _ _))
        (by bool_taut)

/-- After Corollary 5.6: complete descriptive information.  If `Γ` is a consistent set of descriptive
formulas that contains `φ` or `¬φ` for every descriptive `φ`, then for every descriptive `φ` it proves
`□φ` and `δ(φ)`, or `□¬φ` and `¬δ(φ)`, or it proves that `φ` is contingent and leaves `δ(φ)` open. -/
theorem complete_description (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hc : Consistent ALax Γ)
    (hcomp : ∀ φ : Fml, φ.Descriptive → φ ∈ Γ ∨ ∼φ ∈ Γ) (hφ : φ.Descriptive) :
    (Derives ALax Γ (□φ) ∧ Derives ALax Γ (δ φ)) ∨
      (Derives ALax Γ (□(∼φ)) ∧ Derives ALax Γ (∼(δ φ))) ∨
      (Derives ALax Γ (◇φ ⋏ ◇(∼φ)) ∧ ¬ Derives ALax Γ (δ φ) ∧ ¬ Derives ALax Γ (∼(δ φ))) := by
  rcases hcomp (□φ) hφ with h | h
  · exact Or.inl ⟨.of_mem h, (theorem_5_4 hΓ hφ).2 (.of_mem h)⟩
  rcases hcomp (□(∼φ)) hφ with h' | h'
  · exact Or.inr (Or.inl ⟨.of_mem h', (theorem_5_4_neg hΓ hφ).2 (.of_mem h')⟩)
  · have hd : Derives ALax Γ (◇φ ⋏ ◇(∼φ)) := by
      have h₁ : Prov ALax (□(∼(∼φ)) ➝ □φ) := .box_mono (.taut (by bool_taut))
      exact (Derives.of_mem h').tc2 (Derives.tc2 (.of_mem h) (.of_prov h₁) (φ := ◇(∼φ))
        (by unfold Fml.dia; bool_taut)) (by unfold Fml.dia; bool_taut)
    exact Or.inr (Or.inr ⟨hd, corollary_5_5 hΓ hc hφ hd⟩)

/-- After Corollary 5.6: the operator "actually" behaves differently.  Two models of S5 with a
designated world that agree at that world on the descriptive formulas (without `𝔤`) agree on
"actually `φ`" for all these `φ`, at every world. -/
theorem actually_settled {W W' : Type u} (ι : ℕ → Set W) (ι' : ℕ → Set W') (star : W) (star' : W')
    (h : ∀ φ : Fml, φ.Descriptive → (satActually ι star star φ ↔ satActually ι' star' star' φ))
    (hφ : φ.Descriptive) (w : W) (w' : W') :
    satActually ι star w (δ φ) ↔ satActually ι' star' w' (δ φ) := h φ hφ

/-- Section 5.2.2: "`actually p` or actually not `p`" is provable in the logic of "actually" although
neither disjunct is (Remark 4.13 identifies the two logics on formulas without `𝔤`, `ε`, `η`). -/
theorem actually_gap (n : ℕ) :
    (∀ (W : Type) (ι : ℕ → Set W) (star w : W),
      satActually ι star w (δ (Fml.var n) ⋎ δ (∼(Fml.var n)))) ∧
    (¬ ∀ (W : Type) (ι : ℕ → Set W) (star w : W), satActually ι star w (δ (Fml.var n))) ∧
    ¬ ∀ (W : Type) (ι : ℕ → Set W) (star w : W), satActually ι star w (δ (∼(Fml.var n))) := by
  refine ⟨fun W ι star w => em _, ?_, ?_⟩
  · rw [← remark_4_13 (φ := δ (.var n)) trivial]; exact (gap_syntactic n).1
  · rw [← remark_4_13 (φ := δ (∼(.var n))) trivial]; exact (gap_syntactic n).2.1

/-! #### Descriptive premises over the weakly intended models -/

section WeakDescriptive

variable {V : Type v} [LinearOrder V]

/-- "Take the designation structure that has the same worlds, assigns the same truth sets to the
propositional variables and to `𝔤`, and has `w₁` as its designated world." -/
def Model.toDesignation (M : Model.{u} V) (h : M.WitContingent) (w₁ : M.W) : Designation M.W where
  ι n := {w | M.Sat w (.var n)}
  g := {w | M.Sat w 𝔤}
  g_nonempty := h.1
  g_ne_univ := fun he => by
    obtain ⟨w, hw⟩ := h.2
    exact hw (he ▸ Set.mem_univ w : w ∈ {w | M.Sat w 𝔤})
  star := w₁

/-- "Its model agrees with the first one on all descriptive formulas." -/
theorem Model.toDesignation_descriptive (M : Model.{u} V) (h : M.WitContingent) (w₁ w : M.W)
    (hφ : φ.Descriptive) : w ∈ (M.toDesignation h w₁).truthSet φ ↔ M.Sat w φ := by
  induction φ generalizing w with
  | var n => rfl
  | wit => rfl
  | neg φ ih => rw [Model.sat_neg]; exact not_congr (ih w hφ)
  | or φ ψ ih₁ ih₂ => rw [Model.sat_or]; exact or_congr (ih₁ w hφ.1) (ih₂ w hφ.2)
  | box φ ih =>
    rw [Model.sat_box]
    exact Set.eq_univ_iff_forall.trans (forall_congr' fun w => ih w hφ)
  | good | evil | neut => exact hφ.elim

/-- After Corollary 5.6: over the weakly intended models, too, `δ(φ)` follows from descriptive premises
iff `□φ` does, for descriptive `φ`. -/
theorem weakly_descriptive_premises {lo hi : V} (hlt : lo < hi) (hΓ : ∀ γ ∈ Γ, γ.Descriptive)
    (hφ : φ.Descriptive) :
    (∀ M : Model.{u} V, M.WeaklyIntended → ∀ w, (∀ γ ∈ Γ, M.Sat w γ) → M.Sat w (δ φ)) ↔
      ∀ M : Model.{u} V, M.WeaklyIntended → ∀ w, (∀ γ ∈ Γ, M.Sat w γ) → M.Sat w (□φ) := by
  refine ⟨fun h M hM w hw => Model.sat_box.2 fun w₁ => ?_, fun h M hM w hw => ?_⟩
  · -- the designation model of the same facts with `w₁` as the ideal
    let D := M.toDesignation hM.wit w₁
    have hI := (lemma_4_10_3 D hlt (Equiv.refl _)).weakly
    have := h _ hI (D.world hlt (Equiv.refl _) w) fun γ hγ =>
      (lemma_4_10_2' D hlt _ γ w).2 ((M.toDesignation_descriptive _ _ _ (hΓ γ hγ)).2 (hw γ hγ))
    have h₂ : w₁ ∈ D.truthSet φ := (lemma_4_10_2' D hlt _ (δ φ) w).1 this
    exact (M.toDesignation_descriptive _ _ _ hφ).1 h₂
  · exact Model.sat_good_iff_good.2 (hM.nig φ (Model.valid_box.2 (Model.sat_box.1 (h M hM w hw))))

/-- After Corollary 5.6: `η(φ)` does not follow, over the weakly intended models, from descriptive
premises that hold together at some world of such a model. -/
theorem weakly_no_neutral_consequence {lo hi : V} (hlt : lo < hi) (hΓ : ∀ γ ∈ Γ, γ.Descriptive)
    (hsat : ∃ M : Model.{u} V, M.WeaklyIntended ∧ ∃ w, ∀ γ ∈ Γ, M.Sat w γ) (φ : Fml) :
    ¬ ∀ M : Model.{u} V, M.WeaklyIntended → ∀ w, (∀ γ ∈ Γ, M.Sat w γ) → M.Sat w (η φ) := by
  obtain ⟨M, hM, w, hw⟩ := hsat
  intro h
  let D := M.toDesignation hM.wit w
  have hI := lemma_4_10_3 D hlt (Equiv.refl _)
  have := h _ hI.weakly (D.world hlt (Equiv.refl _) w) fun γ hγ =>
    (lemma_4_10_2' D hlt _ γ w).2 ((M.toDesignation_descriptive _ _ _ (hΓ γ hγ)).2 (hw γ hγ))
  exact hI.hasIdeal.not_neutral (Model.sat_neut_iff_neutral.1 this)

end WeakDescriptive

/-! #### The three qualifications -/

/-- First qualification: `δ(δ(p) → p)` is a theorem, whereas `δ(p) → p` and `□(δ(p) → p)` are not. -/
theorem first_qualification (n : ℕ) :
    ⊢ δ (δ (Fml.var n) ➝ Fml.var n) ∧ ¬ ⊢ (δ (Fml.var n) ➝ Fml.var n) ∧
      ¬ ⊢ □(δ (Fml.var n) ➝ Fml.var n) := by
  have h : ¬ ⊢ (δ (Fml.var n) ➝ Fml.var n) := fun h => by
    -- ideal world `0`, evaluated at world `1`
    have h' := (twoWorlds 0).sound (Γ := {δ (Fml.var n)}) (φ := .var n)
      (Derives.singleton_iff.2 h) 1 (by rintro γ rfl; exact Set.mem_singleton (0 : Fin 2))
    have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h'
    simp at this
  refine ⟨?_, h, fun h' => h (.mp (.T _) h')⟩
  by_contra hn
  obtain ⟨W, D, w, -, hw⟩ := exists_designation (mt Derives.empty_iff.1 hn)
  exact hw ((em (D.star ∈ D.ι n)).symm.imp (fun h => h) fun h => h)

/-- Second qualification: `p ∨ δ(q)` follows from `p`, and `δ(p) → δ(q)` from `□(p → q)`. -/
theorem second_qualification (φ ψ : Fml) :
    Derives ALax {φ} (φ ⋎ δ ψ) ∧ Derives ALax {□(φ ➝ ψ)} (δ φ ➝ δ ψ) :=
  ⟨Derives.singleton_iff.2 (.taut (by bool_taut)), Derives.singleton_iff.2 (thm_mono φ ψ)⟩

end Descriptive

/-! ### Section 5.3: semantic incompleteness -/

section Semantic

variable {V : Type v} [LinearOrder V] {M : Model.{u} V}

/-- `Th_ev(M)`: the evaluative formulas that hold at every world of `M` (Section 5.3). -/
def ThEv (M : Model.{u} V) : Set Fml := {φ | φ.Evaluative ∧ ∀ w, M.Sat w φ}

/-- `Thm_ev(AL)`: the evaluative theorems of `AL` (Section 5.3). -/
def ThmEv : Set Fml := {φ | φ.Evaluative ∧ ⊢ φ}

/-- **Proposition 5.7(1) (Strict Extension)** [prop:strict-extension]: every evaluative formula holds
at every world of `M` or at none, and `Th_ev(M)` contains exactly one of `φ` and `¬φ`.  This holds in
every model. -/
theorem proposition_5_7_1 (hφ : φ.Evaluative) :
    ((∀ w, M.Sat w φ) ∨ ∀ w, ¬ M.Sat w φ) ∧
      ((φ ∈ ThEv M ∧ ∼φ ∉ ThEv M) ∨ (φ ∉ ThEv M ∧ ∼φ ∈ ThEv M)) := by
  obtain ⟨w₀⟩ : Nonempty M.W := inferInstance
  have h := Model.evaluative_all_or_none (M := M) hφ
  refine ⟨h, h.imp (fun h => ⟨⟨hφ, h⟩, fun h' => Model.sat_neg.1 (h'.2 w₀) (h w₀)⟩)
    fun h => ⟨fun h' => h w₀ (h'.2 w₀), hφ.neg, fun w => Model.sat_neg.2 (h w)⟩⟩

/-- **Proposition 5.7(2) (Strict Extension)** [prop:strict-extension]:
`Thm_ev(AL) ⊊ Th_ev(M)`. -/
theorem proposition_5_7_2 (hM : M.Intended) : ThmEv ⊂ ThEv M := by
  refine ⟨fun φ hφ => ⟨hφ.1, Model.soundness hM hφ.2⟩, fun hsub => ?_⟩
  rcases (proposition_5_7_1 (M := M) (.good (.var 0))).2 with ⟨h, -⟩ | ⟨-, h⟩
  · exact (gap_syntactic 0).1 (hsub h).2
  · exact (gap_syntactic 0).2.2 (hsub h).2

/-- After Proposition 5.7: the formulas valid in an intended model strictly include the theorems. -/
theorem theorems_ssubset_valid (hM : M.Intended) : theorems ⊂ {φ | M ⊨ φ} := by
  refine ⟨fun φ hφ => Model.soundness hM hφ, fun hsub => (proposition_5_7_2 hM).2 fun φ hφ => ?_⟩
  exact ⟨hφ.1, hsub hφ.2⟩

/-- Section 5.1: `AL` is semantically incomplete relative to each intended model taken alone. -/
theorem semanticallyIncomplete_single (hM : M.Intended) :
    SemanticallyIncomplete theorems (· = M) := by
  obtain ⟨φ, h₁, h₂⟩ := Set.exists_of_ssubset (theorems_ssubset_valid hM)
  exact ⟨φ, by rintro _ rfl; exact h₁, h₂⟩

/-- After Proposition 5.7: neither `𝔤` nor `¬𝔤` is valid in an intended model. -/
theorem wit_undecided (hM : M.Intended) : ¬ M ⊨ 𝔤 ∧ ¬ M ⊨ ∼𝔤 := by
  obtain ⟨⟨w₁, h₁⟩, w₂, h₂⟩ := hM.wit
  exact ⟨fun h => h₂ (h w₂), fun h => Model.sat_neg.1 (h w₁) h₁⟩

/-- After Proposition 5.7: the pattern is not peculiar to value.  In every model exactly one of `□p` and
`¬□p` is valid, and S5 proves neither. -/
theorem box_pattern (n : ℕ) :
    ((M ⊨ □(Fml.var n) ∧ ¬ M ⊨ ∼□(Fml.var n)) ∨ (¬ M ⊨ □(Fml.var n) ∧ M ⊨ ∼□(Fml.var n))) ∧
      ¬ Prov ∅ (□(Fml.var n)) ∧ ¬ Prov ∅ (∼□(Fml.var n)) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rcases Model.box_all_or_none (M := M) (.var n) with h | h
    · exact Or.inl ⟨h, fun h' => Model.not_valid_and_neg ⟨h, h'⟩⟩
    · have h' : M ⊨ ∼□(Fml.var n) := fun w => Model.sat_neg.2 (h w)
      exact Or.inr ⟨fun k => Model.not_valid_and_neg ⟨k, h'⟩, h'⟩
  · -- a structure with one world at which no variable holds
    exact ((designated id (fun _ => (∅ : Set Unit)) ∅).sound (by simp) h ()) ()
  · exact ((designated id (fun _ => (Set.univ : Set Unit)) ∅).sound (by simp) h ()) fun _ => trivial

/-- **Lemma 5.8 (Link)** [lem:link]. -/
theorem lemma_5_8 (T F : Set Fml) (hT : ∀ φ ∈ T, M ⊨ φ) (hF : NegClosed F)
    (hall : ∀ φ ∈ F, (∀ w, M.Sat w φ) ∨ ∀ w, ¬ M.Sat w φ) :
    NegationIncomplete T F ↔ ∃ φ ∈ F, M ⊨ φ ∧ φ ∉ T := by
  constructor
  · rintro ⟨φ, hφ, h₁, h₂⟩
    rcases hall φ hφ with h | h
    · exact ⟨φ, hφ, h, h₁⟩
    · exact ⟨∼φ, hF φ hφ, fun w => Model.sat_neg.2 (h w), h₂⟩
  · rintro ⟨φ, hφ, h₁, h₂⟩
    exact ⟨φ, hφ, h₂, fun h => Model.not_valid_and_neg ⟨h₁, hT _ h⟩⟩

/-- After Lemma 5.8: for every intended model there is an evaluative formula that is valid in it and
that `AL` does not prove.  (Derived from the Gap Theorem by the Link.) -/
theorem link_application (hM : M.Intended) : ∃ φ : Fml, φ.Evaluative ∧ M ⊨ φ ∧ ¬ ⊢ φ :=
  (lemma_5_8 (M := M) theorems Lev (fun _ h => Model.soundness hM h) Lev_negClosed
    fun _ h => Model.evaluative_all_or_none h).1 negationIncomplete_Lev

end Semantic

/-! ### Section 5.4: "This link is soft" -/

/-- The unprovable formula changes with the model: `δ(p)` in `M₁`, `δ(¬p)` in `M₂`; and no single
formula is valid in all intended models and unprovable. -/
theorem soft_link_1 {V : Type v} [LinearOrder V] {lo hi : V} (hlt : lo < hi) (n : ℕ) :
    (∃ M₁ M₂ : Model.{0} V, M₁.Intended ∧ M₂.Intended ∧
      (M₁ ⊨ δ (Fml.var n) ∧ ¬ M₂ ⊨ δ (Fml.var n)) ∧
      (M₂ ⊨ δ (∼(Fml.var n)) ∧ ¬ M₁ ⊨ δ (∼(Fml.var n)))) ∧
    ¬ ∃ φ, (∀ M : Model.{0} V, M.Intended → M ⊨ φ) ∧ ¬ ⊢ φ := by
  obtain ⟨M₁, M₂, h₁, h₂, hp₁, hp₂⟩ := lemma_2_2_general hlt n
  exact ⟨⟨M₁, M₂, h₁, h₂, ⟨hp₁, fun h => h₂.dn.not_good_and_good_neg ⟨h, hp₂⟩⟩, hp₂,
    fun h => h₁.dn.not_good_and_good_neg ⟨hp₁, h⟩⟩,
    fun ⟨φ, h, hn⟩ => hn ((theorem_4_12_theorems.{0} hlt).2 h)⟩

/-- The truth values of a formula at `w₁` and `w₂` in the model `M₁` of Lemma 2.2, in which every
variable and `𝔤` express `{w₁}`.  This function is defined by recursion on formulas with Boolean
values, so it is computable. -/
def evalOne : Fml → Bool × Bool
  | .var _ => (true, false)
  | .wit => (true, false)
  | .neg φ => (!(evalOne φ).1, !(evalOne φ).2)
  | .or φ ψ => ((evalOne φ).1 || (evalOne ψ).1, (evalOne φ).2 || (evalOne ψ).2)
  | .box φ => ((evalOne φ).1 && (evalOne φ).2, (evalOne φ).1 && (evalOne φ).2)
  | .good φ => ((evalOne φ).1, (evalOne φ).1)
  | .evil φ => (!(evalOne φ).1, !(evalOne φ).1)
  | .neut _ => (false, false)

/-- The model `M₁` of Lemma 2.2, with the numerals of the paper. -/
noncomputable def modelOne : Model.{0} ℕ := intensional (best (![10, 3] : Fin 2 → ℕ) 0) (fun _ => {0}) {0}

theorem modelOne_good (S : Set (Fin 2)) :
    best (![10, 3] : Fin 2 → ℕ) 0 Sᶜ < best (![10, 3] : Fin 2 → ℕ) 0 S ↔ 0 ∈ S :=
  best_lt_iff (by decide) (by decide) S

theorem modelOne_intended : modelOne.Intended := (lemma_2_2 0).1

/-- "The truth set of a formula in it can be computed." -/
theorem evalOne_spec (φ : Fml) :
    ((evalOne φ).1 = true ↔ (0 : Fin 2) ∈ dens (best (![10, 3] : Fin 2 → ℕ) 0) (fun _ => {0}) {0} φ) ∧
    ((evalOne φ).2 = true ↔ (1 : Fin 2) ∈ dens (best (![10, 3] : Fin 2 → ℕ) 0) (fun _ => {0}) {0} φ) := by
  have hgood := modelOne_good
  induction φ with
  | var n => simp [evalOne]
  | wit => simp [evalOne]
  | neg φ ih => simp [evalOne, ← ih.1, ← ih.2]
  | or φ ψ ih₁ ih₂ => simp [evalOne, ih₁.1, ih₁.2, ih₂.1, ih₂.2]
  | box φ ih =>
    have key : ∀ w : Fin 2, (w ∈ dens (best (![10, 3] : Fin 2 → ℕ) 0) (fun _ => {0}) {0} (□φ) ↔
        (evalOne φ).1 = true ∧ (evalOne φ).2 = true) := fun w => by
      rw [ih.1, ih.2]
      change dens _ _ _ φ = Set.univ ↔ _
      rw [Set.eq_univ_iff_forall, Fin.forall_fin_two]
    rw [key, key]; simp [evalOne]
  | good φ ih =>
    have key : ∀ w : Fin 2, (w ∈ dens (best (![10, 3] : Fin 2 → ℕ) 0) (fun _ => {0}) {0} (δ φ) ↔
        (evalOne φ).1 = true) := fun w => by
      rw [ih.1, ← hgood]; rfl
    rw [key, key]; simp [evalOne]
  | evil φ ih =>
    have key : ∀ w : Fin 2, (w ∈ dens (best (![10, 3] : Fin 2 → ℕ) 0) (fun _ => {0}) {0} (ε φ) ↔
        ¬ (evalOne φ).1 = true) := fun w => by
      rw [ih.1, ← Set.mem_compl_iff, ← hgood, compl_compl]; rfl
    rw [key, key]; simp [evalOne]
  | neut φ ih =>
    have key : ∀ w : Fin 2, ¬ w ∈ dens (best (![10, 3] : Fin 2 → ℕ) 0) (fun _ => {0}) {0} (η φ) :=
      fun w h => intensional_no_neutral hgood _ h
    simp [evalOne, key]

/-- "The set of formulas valid in it is decidable": `φ` is valid in `M₁` iff `evalOne φ` is
`(true, true)`. -/
theorem modelOne_valid_iff (φ : Fml) : modelOne ⊨ φ ↔ evalOne φ = (true, true) := by
  rw [modelOne, valid_intensional, Set.eq_univ_iff_forall, Fin.forall_fin_two, ← (evalOne_spec φ).1,
    ← (evalOne_spec φ).2, Prod.ext_iff]

/-- A decision procedure for validity in `M₁` (computable). -/
instance : DecidablePred (modelOne ⊨ ·) := fun φ => decidable_of_iff _ (modelOne_valid_iff φ).symm

/-- "The set contains the theorems of `AL`, is closed under modus ponens and necessitation, and contains
exactly one of `ψ` and `¬ψ` for every evaluative formula `ψ`." -/
theorem modelOne_theory :
    (∀ φ, ⊢ φ → modelOne ⊨ φ) ∧
    (∀ φ ψ, modelOne ⊨ (φ ➝ ψ) → modelOne ⊨ φ → modelOne ⊨ ψ) ∧
    (∀ φ, modelOne ⊨ φ → modelOne ⊨ □φ) ∧
    (∀ ψ : Fml, ψ.Evaluative →
      (modelOne ⊨ ψ ∧ ¬ modelOne ⊨ ∼ψ) ∨ (¬ modelOne ⊨ ψ ∧ modelOne ⊨ ∼ψ)) := by
  refine ⟨fun φ => Model.soundness modelOne_intended, fun φ ψ h₁ h₂ w => Model.sat_imp.1 (h₁ w) (h₂ w),
    fun φ h => Model.valid_box.2 h, fun ψ hψ => ?_⟩
  rcases (proposition_5_7_1 (M := modelOne) hψ).2 with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨h.2, fun k => h' ⟨hψ.neg, k⟩⟩
  · exact Or.inr ⟨fun k => h ⟨hψ, k⟩, h'.2⟩

/-! ### Section 5.5.1: unprovable evaluative truths -/

/-- **Proposition 5.10 (Unprovable Evaluative Truths)** [prop:unprovable-truths].  `M` is the model that
the paper calls `M_true`; of the necessary-values conjecture only (NV3), "`M_true` is an intended
model", is used.  So the statement holds for every intended model. -/
theorem proposition_5_10 {V : Type v} [LinearOrder V] {M : Model.{u} V} (hM : M.Intended)
    (hφ : φ.Descriptive) (h₁ : ∃ w, M.Sat w φ) (h₂ : ∃ w, ¬ M.Sat w φ) :
    ((M ⊨ δ φ ∧ ∀ w, ¬ M.Sat w (δ (∼φ))) ∨ (M ⊨ δ (∼φ) ∧ ∀ w, ¬ M.Sat w (δ φ))) ∧
      (¬ ⊢ δ φ ∧ ¬ ⊢ δ (∼φ)) ∧
      ∀ w, ¬ Derives ALax {γ | γ.Descriptive ∧ M.Sat w γ} (δ φ) ∧
        ¬ Derives ALax {γ | γ.Descriptive ∧ M.Sat w γ} (δ (∼φ)) := by
  have key : ∀ w, ¬ Derives ALax {γ | γ.Descriptive ∧ M.Sat w γ} (δ φ) ∧
      ¬ Derives ALax {γ | γ.Descriptive ∧ M.Sat w γ} (δ (∼φ)) := fun w => by
    have hc : Consistent ALax {γ | γ.Descriptive ∧ M.Sat w γ} := consistent_iff.2 fun h =>
      Model.not_sat_bot (Model.soundness_derives hM h w fun γ (hγ : _ ∧ _) => hγ.2)
    have hd : Derives ALax {γ | γ.Descriptive ∧ M.Sat w γ} (◇φ ⋏ ◇(∼φ)) := by
      refine .of_mem ⟨by simp [hφ], ?_⟩
      rw [Model.sat_and, Model.sat_dia, Model.sat_dia]
      exact ⟨h₁, h₂.imp fun _ => Model.sat_neg.2⟩
    have := corollary_5_5 (Γ := {γ | γ.Descriptive ∧ M.Sat w γ}) (fun γ hγ => hγ.1) hc hφ hd
    exact ⟨this.1, fun h => this.2 (h.tc2 (.of_prov (thm_not_good φ)) (by bool_taut))⟩
  obtain ⟨w₀⟩ : Nonempty M.W := inferInstance
  exact ⟨exactly_one_good hM φ, ⟨fun h => (key w₀).1 (.of_prov h), fun h => (key w₀).2 (.of_prov h)⟩,
    key⟩

/-! ### Section 5.7: the naturalistic fallacy -/

section Naturalism

variable {V : Type v} [LinearOrder V]

/-- Section 5.7: "By completeness, the same holds for semantic consequence over the intended models."
Premises as in Descriptive Silence hold in intended models that disagree about `δ(φ)`. -/
theorem descriptive_silence_semantic {lo hi : V} (hlt : lo < hi) (hΓ : ∀ γ ∈ Γ, γ.Descriptive)
    (hc : Consistent ALax Γ) (hφ : φ.Descriptive) (h : Derives ALax Γ (◇φ ⋏ ◇(∼φ))) :
    (∃ M : Model.{u} V, M.Intended ∧ ∃ w, (∀ γ ∈ Γ, M.Sat w γ) ∧ M.Sat w (δ φ)) ∧
      ∃ M : Model.{u} V, M.Intended ∧ ∃ w, (∀ γ ∈ Γ, M.Sat w γ) ∧ ¬ M.Sat w (δ φ) := by
  obtain ⟨h₁, h₂⟩ := corollary_5_5 hΓ hc hφ h
  rw [theorem_4_12.{u} hlt] at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨M₁, hM₁, w₁, k₁, k₁'⟩ := h₁
  obtain ⟨M₂, hM₂, w₂, k₂, k₂'⟩ := h₂
  rw [Model.sat_neg, not_not] at k₂'
  exact ⟨⟨M₂, hM₂, w₂, k₂, k₂'⟩, M₁, hM₁, w₁, k₁, k₁'⟩

/-- Section 5.7: "a system that closed [the gap] would no longer be sound for the intended models". -/
theorem closing_the_gap_is_unsound {lo hi : V} (hlt : lo < hi) (hΓ : ∀ γ ∈ Γ, γ.Descriptive)
    (hc : Consistent ALax Γ) (hφ : φ.Descriptive) (h : Derives ALax Γ (◇φ ⋏ ◇(∼φ))) (Ax : Set Fml)
    (hAx : Derives Ax Γ (δ φ) ∨ Derives Ax Γ (∼(δ φ))) :
    ¬ ∀ M : Model.{u} V, M.Intended → ∀ χ ∈ Ax, M ⊨ χ := by
  obtain ⟨⟨M₁, hM₁, w₁, k₁, k₁'⟩, M₂, hM₂, w₂, k₂, k₂'⟩ :=
    descriptive_silence_semantic.{u} hlt hΓ hc hφ h
  intro hs
  rcases hAx with hd | hd
  · exact k₂' (Model.sound_derives (hs M₂ hM₂) hd w₂ k₂)
  · exact Model.sat_neg.1 (Model.sound_derives (hs M₁ hM₁) hd w₁ k₁) k₁'

/-- Section 5.7.1 and Figure 3: there are intended models with the same propositions and the same worlds
that agree on all descriptive facts and differ in their valuations.  If `φ` holds at `w₁` and fails at
`w₂`, the ideal `w₁` makes `φ` good and the ideal `w₂` makes `¬φ` good. -/
theorem same_facts_other_values {W : Type u} (D : Designation W) {lo hi : V} (hlt : lo < hi)
    (p : Set W ≃ Set W) (hφ : φ.Descriptive) {w₁ w₂ : W} (h₁ : w₁ ∈ D.truthSet φ)
    (h₂ : w₂ ∉ D.truthSet φ) :
    let M₁ := (D.move w₁).model lo hi hlt p
    let M₂ := (D.move w₂).model lo hi hlt p
    M₁.Intended ∧ M₂.Intended ∧ M₁.toFrame = M₂.toFrame ∧
      (∀ (χ : Fml), χ.Descriptive → ∀ w, M₁.Sat ((D.move w₁).world hlt p w) χ ↔
        M₂.Sat ((D.move w₂).world hlt p w) χ) ∧
      M₁ ⊨ δ φ ∧ M₂ ⊨ δ (∼φ) := by
  refine ⟨lemma_4_10_3 _ hlt p, lemma_4_10_3 _ hlt p, rfl, fun χ hχ w => ?_, ?_, ?_⟩
  · rw [lemma_4_10_2', lemma_4_10_2', D.truthSet_move _ hχ, D.truthSet_move _ hχ]
  · refine ((D.move w₁).model_idealAt hlt p φ).2 ((lemma_4_10_2' _ hlt p φ _).2 ?_)
    rw [D.truthSet_move _ hφ]; exact h₁
  · refine ((D.move w₂).model_idealAt hlt p (∼φ)).2 ((lemma_4_10_2' _ hlt p (∼φ) _).2 ?_)
    rw [D.truthSet_move _ (φ := ∼φ) hφ]; exact h₂

/-- Figure 3 (four valuations of the same four worlds): `p` holds at the first two worlds.  Whether `p`
holds depends only on the column `j`, whether `δ(p)` holds only on the row `r`. -/
theorem figure_worlds_valuations (g : Set (Fin 4)) (h₁ : g.Nonempty) (h₂ : g ≠ Set.univ) (r j : Fin 4) :
    let D : Designation (Fin 4) := ⟨fun _ => {0, 1}, g, h₁, h₂, r⟩
    (j ∈ D.truthSet (.var 0) ↔ j = 0 ∨ j = 1) ∧ (j ∈ D.truthSet (δ (.var 0)) ↔ r = 0 ∨ r = 1) ∧
      (j ∈ D.truthSet (δ (∼(.var 0))) ↔ r = 2 ∨ r = 3) := by
  intro D
  refine ⟨Iff.rfl, Iff.rfl, ?_⟩
  change ¬ (r = 0 ∨ r = 1) ↔ _
  revert r; decide

/-- Section 5.7.1: a necessary proposition is strictly implied by every proposition. -/
theorem necessary_implied_by_all (φ ψ : Fml) : ⊢ (□φ ➝ □(ψ ➝ φ)) :=
  Prov.box_mono (.taut (by bool_taut))

/-- **Proposition 5.29 (Descriptive Coextension)** [prop:coextension].  The assumption that `ψ` is
descriptive is not used. -/
theorem proposition_5_29 {M : Model.{u} V} {w₀ : M.W} (hw₀ : ∀ φ, M ⊨ δ φ ↔ M.Sat w₀ φ)
    (hψ : ∀ w, M.Sat w ψ ↔ w = w₀) (φ : Fml) : M ⊨ (δ φ ⭤ □(ψ ➝ φ)) := by
  intro w
  rw [Model.sat_iff, Model.sat_box, Model.valid_imp]
  have : M.Sat w (δ φ) ↔ M ⊨ δ φ := Model.sat_good_iff_good
  rw [this, hw₀]
  exact ⟨fun h w' hw' => (hψ w').1 hw' ▸ h, fun h => h w₀ ((hψ w₀).2 rfl)⟩

end Naturalism

end AL
