import AxiologicalLogic.Derivations
import AxiologicalLogic.Countermodels

/-!
# Soundness (Section 4.6) and the independence claims of Section 4
-/

namespace AL

universe u v

/-! ### S5 structures with an arbitrary reading of the evaluative operators -/

/-- A satisfaction relation on a set `W` of worlds that respects `¬` and `∨` and reads `□` as truth at
all worlds.  Nothing is assumed about `δ`, `ε`, `η`.  Every model gives such a relation; the structure
that shows the independence of IP (Section 4.5) is not a model but gives one, too. -/
structure S5Sat (W : Type u) where
  sat : W → Fml → Prop
  bool : ∀ w, BoolVal (sat w)
  box : ∀ w φ, sat w (□φ) ↔ ∀ w', sat w' φ

variable {Ax : Set Fml} {φ ψ : Fml}

theorem S5Sat.dia {W : Type u} (K : S5Sat W) (w : W) (φ : Fml) :
    K.sat w (◇φ) ↔ ∃ w', K.sat w' φ := by
  rw [Fml.dia, (K.bool w).neg, K.box]
  simp only [(K.bool _).neg]
  push Not; rfl

/-- The axioms of S5 are valid and the rules preserve validity: if all formulas of `Ax` are valid,
then so is everything derivable from `Ax`. -/
theorem S5Sat.sound {W : Type u} (K : S5Sat W) (hAx : ∀ χ ∈ Ax, ∀ w, K.sat w χ)
    (h : Prov Ax φ) : ∀ w, K.sat w φ := by
  induction h with
  | taut h => exact fun w => h _ (K.bool w)
  | K φ ψ =>
    intro w
    rw [(K.bool w).imp, (K.bool w).imp, K.box, K.box, K.box]
    exact fun h₁ h₂ w' => ((K.bool w').imp _ _).1 (h₁ w') (h₂ w')
  | T φ => intro w; rw [(K.bool w).imp, K.box]; exact fun h => h w
  | four φ =>
    intro w; rw [(K.bool w).imp, K.box, K.box]
    exact fun h w' => (K.box w' φ).2 h
  | five φ =>
    intro w; rw [(K.bool w).imp, K.dia, K.box]
    exact fun h w' => (K.dia w' φ).2 h
  | ax h => exact hAx _ h
  | mp _ _ ih₁ ih₂ => exact fun w => ((K.bool w).imp _ _).1 (ih₁ w) (ih₂ w)
  | nec _ ih => exact fun w => (K.box w _).2 ih

namespace Model

variable {V : Type v} [LinearOrder V] {M : Model.{u} V}

variable (M) in
theorem boolVal (w : M.W) : BoolVal (M.Sat w) := ⟨fun _ => sat_neg, fun _ _ => sat_or⟩

variable (M) in
/-- The satisfaction relation of a model. -/
def toS5Sat : S5Sat M.W := ⟨M.Sat, M.boolVal, fun _ _ => sat_box⟩

/-- If all formulas of `Ax` are valid in `M`, then so is everything derivable from `Ax`. -/
theorem sound_of_axioms (hAx : ∀ χ ∈ Ax, M ⊨ χ) (h : Prov Ax φ) : M ⊨ φ :=
  M.toS5Sat.sound hAx h

theorem sound_derives {Γ : Set Fml} (hAx : ∀ χ ∈ Ax, M ⊨ χ) (h : Derives Ax Γ φ) (w : M.W)
    (hΓ : ∀ γ ∈ Γ, M.Sat w γ) : M.Sat w φ := by
  obtain ⟨l, hl, hp⟩ := derives_iff.1 h
  exact sat_imp.1 (sound_of_axioms hAx hp w) (sat_conj.2 fun γ hγ => hΓ γ (hl γ hγ))

/-! ### Validity of the axioms, one by one (Section 4.6) -/

/-- A1, trichotomy: valid in every model. -/
theorem valid_A1t (φ : Fml) : M ⊨ (δ φ ⋎ ε φ ⋎ η φ) := fun w => by
  rw [sat_or, sat_or, sat_good_iff_good, sat_evil_iff_evil, sat_neut_iff_neutral]
  exact trichotomy φ

/-- A1, exclusivity: valid in every model. -/
theorem valid_A1e (φ : Fml) : M ⊨ (∼(δ φ ⋏ ε φ) ⋏ ∼(δ φ ⋏ η φ) ⋏ ∼(ε φ ⋏ η φ)) := fun w => by
  simp only [sat_and, sat_neg, sat_good_iff_good, sat_evil_iff_evil, sat_neut_iff_neutral]
  exact status_exclusive φ

/-- A2 is valid in `M` iff `M` satisfies No Necessary Evil. -/
theorem valid_A2_iff : (∀ φ, M ⊨ (□φ ➝ ∼(ε φ))) ↔ M.NoNecessaryEvil := by
  refine ⟨fun h φ hφ => ?_, fun h φ w => ?_⟩
  · obtain ⟨w⟩ : Nonempty M.W := inferInstance
    have := sat_imp.1 (h φ w) (hφ w)
    rwa [sat_neg, sat_evil_iff_evil, not_evil_iff] at this
  · rw [sat_imp, sat_neg, sat_evil_iff_evil, not_evil_iff, sat_box]
    exact fun hφ => h φ (valid_box.2 hφ)

/-- A3 is valid in every model **with (DN)**.  As the text says, (DN) gives the step from `A⟦¬¬φ⟧` to
`A⟦φ⟧`, and the rest is the symmetry of equality; `a3_fails_without_dn` shows that (DN) is needed. -/
theorem valid_A3 (h : M.DN) (φ : Fml) : M ⊨ (η φ ⭤ η (∼φ)) := fun w => by
  rw [sat_iff, sat_neut_iff_neutral, sat_neut_iff_neutral, h.neutral_neg_iff]

/-- A4 is valid in every model with (DN). -/
theorem valid_A4 (h : M.DN) (φ : Fml) : M ⊨ (ε φ ⭤ δ (∼φ)) := fun w => by
  rw [sat_iff]; exact h.sat_evil_iff

/-- BP is valid in every model in which no formula is neutral. -/
theorem valid_BP (h : ∀ φ, ¬ M.Neutral φ) (φ ψ : Fml) :
    M ⊨ (□(φ ➝ ψ) ⋏ ∼□(∼φ ➝ ψ) ⋏ ∼(η ψ) ➝ ∼(η φ)) := fun w => by
  rw [sat_imp, sat_neg (φ := η φ), sat_neut_iff_neutral]; exact fun _ => h φ

/-- CW is valid in `M` iff `𝔤` is contingent in `M`. -/
theorem valid_CW_iff : M ⊨ (◇𝔤 ⋏ ◇(∼𝔤)) ↔ M.WitContingent := by
  unfold Valid
  simp only [sat_and, sat_dia, sat_neg]
  exact ⟨fun h => h (Classical.arbitrary _), fun h _ => h⟩

/-- NW is valid in `M` iff `𝔤` is not neutral in `M`. -/
theorem valid_NW_iff : M ⊨ ∼(η 𝔤) ↔ ¬ M.Neutral 𝔤 := by
  unfold Valid
  simp only [sat_neg, sat_neut_iff_neutral]
  exact ⟨fun h => h (Classical.arbitrary _), fun h _ => h⟩

/-- MONO is valid in `M` if goodness is preserved under necessary consequence. -/
theorem valid_MONO (h : ∀ φ ψ, M.Good φ → (∀ w, M.Sat w φ → M.Sat w ψ) → M.Good ψ) (φ ψ : Fml) :
    M ⊨ (□(φ ➝ ψ) ⋏ δ φ ➝ δ ψ) := fun w => by
  rw [sat_imp, sat_and, sat_box, sat_good_iff_good, sat_good_iff_good]
  exact fun ⟨h₁, h₂⟩ => h φ ψ h₂ (valid_imp.1 h₁)

/-- EXT is valid in `M` if goodness is preserved under necessary consequence. -/
theorem valid_EXT (h : ∀ φ ψ, M.Good φ → (∀ w, M.Sat w φ → M.Sat w ψ) → M.Good ψ) (φ ψ : Fml) :
    M ⊨ (□(φ ⭤ ψ) ➝ (δ φ ⭤ δ ψ)) := fun w => by
  rw [sat_imp, sat_iff, sat_box, sat_good_iff_good, sat_good_iff_good]
  intro he
  have he' : ∀ w, M.Sat w φ ↔ M.Sat w ψ := fun w => sat_iff.1 (he w)
  exact ⟨fun hφ => h φ ψ hφ fun w => (he' w).1, fun hψ => h ψ φ hψ fun w => (he' w).2⟩

/-- DISJ is valid in `M` iff every good disjunction has a good disjunct. -/
theorem valid_DISJ_iff : (∀ φ ψ, M ⊨ (δ (φ ⋎ ψ) ➝ δ φ ⋎ δ ψ)) ↔
    ∀ φ ψ, M.Good (φ ⋎ ψ) → M.Good φ ∨ M.Good ψ := by
  unfold Valid
  simp only [sat_imp, sat_or, sat_good_iff_good]
  exact ⟨fun h φ ψ => h φ ψ (Classical.arbitrary _), fun h φ ψ _ => h φ ψ⟩

/-- IP is valid in every model (Section 4.5). -/
theorem valid_IP (φ : Fml) : M ⊨ (δ φ ➝ □(δ φ)) := fun _ => sat_imp.2 proposition_2_4_box

/-- CIP for `δ` is valid in every model. -/
theorem valid_CIPd (φ : Fml) : M ⊨ (□φ ➝ δ φ ➝ □(δ φ)) := fun w => by
  rw [sat_imp]; exact fun _ => valid_IP φ w

/-- CIP for `ε` is valid in every model. -/
theorem valid_CIPe (φ : Fml) : M ⊨ (□φ ➝ ε (∼φ) ➝ □(ε (∼φ))) := fun w => by
  rw [sat_imp, sat_imp, sat_evil_iff_evil]
  exact fun _ h => sat_box.2 h

/-- The axioms other than DISJ are valid in every model that satisfies (DN), No Necessary Evil and in
which goodness is preserved under necessary consequence, no formula is neutral and `𝔤` is
contingent. -/
theorem valid_without_DISJ (hDN : M.DN) (hE : M.NoNecessaryEvil)
    (hmono : ∀ φ ψ, M.Good φ → (∀ w, M.Sat w φ → M.Sat w ψ) → M.Good ψ)
    (hn : ∀ φ, ¬ M.Neutral φ) (hw : M.WitContingent) {s : Schema} (hs : s ≠ .DISJ) {χ : Fml}
    (hχ : χ ∈ s.inst) : M ⊨ χ := by
  cases s
  case DISJ => exact absurd rfl hs
  case A1t => obtain ⟨φ, rfl⟩ := hχ; exact valid_A1t φ
  case A1e => obtain ⟨φ, rfl⟩ := hχ; exact valid_A1e φ
  case A2 => obtain ⟨φ, rfl⟩ := hχ; exact valid_A2_iff.2 hE φ
  case A3 => obtain ⟨φ, rfl⟩ := hχ; exact valid_A3 hDN φ
  case A4 => obtain ⟨φ, rfl⟩ := hχ; exact valid_A4 hDN φ
  case BP => obtain ⟨φ, ψ, rfl⟩ := hχ; exact valid_BP hn φ ψ
  case CW => cases hχ; exact valid_CW_iff.2 hw
  case NW => cases hχ; exact valid_NW_iff.2 (hn _)
  case EXT => obtain ⟨φ, ψ, rfl⟩ := hχ; exact valid_EXT hmono φ ψ
  case MONO => obtain ⟨φ, ψ, rfl⟩ := hχ; exact valid_MONO hmono φ ψ
  case CIPd => obtain ⟨φ, rfl⟩ := hχ; exact valid_CIPd φ
  case CIPe => obtain ⟨φ, rfl⟩ := hχ; exact valid_CIPe φ
  case IP => obtain ⟨φ, rfl⟩ := hχ; exact valid_IP φ

/-- All axioms of `AL` are valid in every model that satisfies (DN), Necessity Implies Goodness and
Distribution and in which `𝔤` is contingent.  (MV) is not needed (text after Theorem 4.12). -/
theorem HasIdeal.valid_axioms (h : M.HasIdeal) (hw : M.WitContingent) :
    ∀ χ ∈ ALax, M ⊨ χ := by
  rintro χ ⟨s, -, hχ⟩
  by_cases hs : s = .DISJ
  · subst hs
    obtain ⟨φ, ψ, rfl⟩ := hχ
    exact valid_DISJ_iff.2 (fun φ ψ => h.good_or.1) φ ψ
  · exact valid_without_DISJ h.dn (theorem_2_8_2 h.nig).2.2 (fun φ ψ => h.good_of_imp)
      (fun φ => h.not_neutral) hw hs hχ

/-- **Soundness of `AL`** (Section 4.6): every theorem of `AL` is valid in every intended model. -/
theorem soundness (hM : M.Intended) (h : ⊢ φ) : M ⊨ φ :=
  sound_of_axioms (hM.hasIdeal.valid_axioms hM.wit) h

/-- Soundness for consequence from premises (first part of the proof of Theorem 4.12). -/
theorem soundness_derives (hM : M.Intended) {Γ : Set Fml} (h : Derives ALax Γ φ) (w : M.W)
    (hΓ : ∀ γ ∈ Γ, M.Sat w γ) : M.Sat w φ :=
  sound_derives (hM.hasIdeal.valid_axioms hM.wit) h w hΓ

/-- Section 4.6, the paper's two cases in the soundness of BP: from `□(φ → ψ)` it follows that
`¬φ` or `ψ` is good. -/
theorem HasIdeal.bp_cases (h : M.HasIdeal) (himp : M ⊨ □(φ ➝ ψ)) :
    M.Good (∼φ) ∨ M.Good ψ := h.good_or.1 (h.nig _ himp)

/-! ### Section 4.3: BP and Common Conditions -/

/-- Section 4.3, "Relation to Common Conditions": if BP is valid in a model with (DN), then the model
satisfies Common Conditions. -/
theorem commonConditions_of_BP (hDN : M.DN)
    (hBP : ∀ φ ψ, M ⊨ (□(φ ➝ ψ) ⋏ ∼□(∼φ ➝ ψ) ⋏ ∼(η ψ) ➝ ∼(η φ))) : M.CommonConditions := by
  intro hn φ hφ
  have hnec : M ⊨ φ := valid_box.1 (commonCondition_is_necessary hDN hn hφ)
  obtain ⟨ψ, hψ⟩ := hn
  -- one of `ψ` and `¬ψ`, call it `χ`, is not a necessary truth; neither is neutral
  obtain ⟨χ, hχ, hχn⟩ : ∃ χ, ¬ M ⊨ χ ∧ ¬ M.Neutral χ := by
    by_cases h : M ⊨ ψ
    · exact ⟨∼ψ, fun h' => not_valid_and_neg ⟨h, h'⟩,
        fun h' => hψ (neutral_iff.1 (hDN.neutral_neg_iff.1 h'))⟩
    · exact ⟨ψ, h, not_neutral_iff.2 hψ⟩
  -- `¬φ` holds at no world, so it strictly implies `χ`, and `¬¬φ` does not
  obtain ⟨w⟩ : Nonempty M.W := inferInstance
  have hb := sat_imp.1 (hBP (∼φ) χ w)
  rw [sat_and, sat_and, sat_neg, sat_neg, sat_neg (φ := η (∼φ)), sat_neut_iff_neutral,
    sat_neut_iff_neutral, sat_box, sat_box, hDN.neutral_neg_iff] at hb
  refine not_neutral_iff.1 (hb ⟨?_, ?_, hχn⟩)
  · exact valid_imp.2 fun w hw => absurd (hnec w) (sat_neg.1 hw)
  · intro h'
    exact hχ fun w => valid_imp.1 h' w (sat_neg.2 fun hw => sat_neg.1 hw (hnec w))

end Model

/-! ### DISJ is independent (Section 4.1) -/

section Majority

variable {V : Type v} [LinearOrder V] {lo hi : V}

/-- Section 4.1, DISJ-SEM: each of the other axioms is valid in the majority model under every
interpretation that makes `𝔤` contingent. -/
theorem majority_other_axioms (h : lo < hi) (I : ℕ → Set (Fin 3)) {g : Set (Fin 3)}
    (h₁ : g.Nonempty) (h₂ : g ≠ Set.univ) {s : Schema} (hs : s ≠ .DISJ) {χ : Fml}
    (hχ : χ ∈ s.inst) : intensional (majority lo hi) I g ⊨ χ := by
  obtain ⟨hN, -, -, hn, hMV⟩ := example_2_11 h I g
  exact Model.valid_without_DISJ intensional_dn (Model.theorem_2_8_2 hN).2.2
    (fun φ ψ => hMV.good_of_imp) (fun φ hφ => hn _ (intensional_neutral_iff.1 hφ))
    (intensional_witContingent h₁ h₂) hs hχ

/-- Section 4.1: DISJ-SEM does not follow from the other axioms.  The instance `δ(p ∨ q) → δp ∨ δq`
is not derivable from them. -/
theorem disj_independent :
    ¬ Prov (axioms {.DISJ}ᶜ) (δ (.var 0 ⋎ .var 1) ➝ δ (.var 0) ⋎ δ (.var 1)) := by
  intro h
  let I : ℕ → Set (Fin 3) := fun n => if n = 0 then {0} else {1}
  have hv := Model.sound_of_axioms (M := intensional (majority (0 : ℕ) 1) I {0}) (by
    rintro χ ⟨s, hs, hχ⟩
    refine majority_other_axioms Nat.zero_lt_one I (Set.singleton_nonempty _) (fun he => ?_) hs hχ
    have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := he ▸ Set.mem_univ _
    simp at this) h (hat _ _ _ 0)
  obtain ⟨e₀, e₁, g₀₁, -⟩ := example_2_11_clauses_fail Nat.zero_lt_one I {0}
    (φ := .var 0) (ψ := .var 1) rfl rfl
  rw [Model.sat_imp, Model.sat_or, Model.sat_good_iff_good, Model.sat_good_iff_good,
    Model.sat_good_iff_good] at hv
  rcases hv g₀₁ with h' | h'
  · exact (Model.status_exclusive _).1 ⟨h', e₀⟩
  · exact (Model.status_exclusive _).1 ⟨h', e₁⟩

end Majority

/-! ### Without DISJ, BP is independent (end of Section 4.6) -/

section PairGood

open Classical in
/-- The model at the end of Section 4.6: three worlds; exactly the sets that include `{w₁, w₂}` are
good.  The value is `2` for these sets, `0` for their complements and `1` for the others. -/
noncomputable def pairGood (S : Set (Fin 3)) : ℕ :=
  if 0 ∈ S ∧ 1 ∈ S then 2 else if 0 ∉ S ∧ 1 ∉ S then 0 else 1

theorem pairGood_lt_iff (S : Set (Fin 3)) : pairGood Sᶜ < pairGood S ↔ 0 ∈ S ∧ 1 ∈ S := by
  by_cases h₀ : (0 : Fin 3) ∈ S <;> by_cases h₁ : (1 : Fin 3) ∈ S <;> simp [pairGood, h₀, h₁]

theorem pairGood_mono : Monotone pairGood := fun S T hST => by
  have s₀ : (0 : Fin 3) ∈ S → (0 : Fin 3) ∈ T := fun h => hST h
  have s₁ : (1 : Fin 3) ∈ S → (1 : Fin 3) ∈ T := fun h => hST h
  by_cases h₀ : (0 : Fin 3) ∈ S <;> by_cases h₁ : (1 : Fin 3) ∈ S <;>
    by_cases k₀ : (0 : Fin 3) ∈ T <;> by_cases k₁ : (1 : Fin 3) ∈ T <;>
    simp_all [pairGood]

/-- Section 4.6: let the variables express `{w₁}` and `𝔤` express `{w₁, w₂}`.  All axioms other than BP
and DISJ are valid; `{w₁}` strictly implies `𝔤`, its negation does not, `𝔤` is good and `{w₁}` is
neutral, so BP fails.  The model satisfies Necessity Implies Goodness, and hence Common Conditions
(end of Section 4.3). -/
theorem pairGood_model :
    let M := intensional pairGood (fun _ => {0}) {0, 1}
    (∀ s : Schema, s ≠ .BP → s ≠ .DISJ → ∀ χ ∈ s.inst, M ⊨ χ) ∧
      M ⊨ □(Fml.var 0 ➝ 𝔤) ∧ ¬ M ⊨ □(∼(Fml.var 0) ➝ 𝔤) ∧ M.Good 𝔤 ∧ M.Neutral (.var 0) ∧
      ¬ M ⊨ (□(Fml.var 0 ➝ 𝔤) ⋏ ∼□(∼(Fml.var 0) ➝ 𝔤) ⋏ ∼(η 𝔤) ➝ ∼(η (Fml.var 0))) ∧
      M.NecImpGood ∧ M.CommonConditions := by
  intro M
  have hMV : M.MV := intensional_mv pairGood_mono
  have hN : M.NecImpGood := intensional_nig_iff.2 (by
    have := (pairGood_lt_iff Set.univ).2 (by simp)
    rwa [Set.compl_univ] at this)
  have hg : M.Good 𝔤 := intensional_good_iff.2 ((pairGood_lt_iff _).2 (by simp))
  have hn : M.Neutral (.var 0) := intensional_neutral_iff.2 (by simp [pairGood])
  have h₁ : M ⊨ □(Fml.var 0 ➝ 𝔤) := valid_box_imp_intensional.2 (by simp)
  have h₂ : ¬ M ⊨ □(∼(Fml.var 0) ➝ 𝔤) := fun h => by
    have := valid_box_imp_intensional.1 h (show (2 : Fin 3) ∈ _ by simp)
    simp at this
  have hw : M.WitContingent := intensional_witContingent ⟨0, by simp⟩ fun he => by
    have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := he ▸ Set.mem_univ _
    simp at this
  refine ⟨fun s hs₁ hs₂ χ hχ => ?_, h₁, h₂, hg, hn, fun h => ?_, hN, (Model.theorem_2_8_2 hN).2.1⟩
  · cases s
    case BP => exact absurd rfl hs₁
    case DISJ => exact absurd rfl hs₂
    case A1t => obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_A1t φ
    case A1e => obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_A1e φ
    case A2 =>
      obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_A2_iff.2 (Model.theorem_2_8_2 hN).2.2 φ
    case A3 => obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_A3 intensional_dn φ
    case A4 => obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_A4 intensional_dn φ
    case CW => cases hχ; exact Model.valid_CW_iff.2 hw
    case NW =>
      cases hχ; exact Model.valid_NW_iff.2 fun h => (Model.status_exclusive _).2.1 ⟨hg, h⟩
    case EXT => obtain ⟨φ, ψ, rfl⟩ := hχ; exact Model.valid_EXT (fun φ ψ => hMV.good_of_imp) φ ψ
    case MONO => obtain ⟨φ, ψ, rfl⟩ := hχ; exact Model.valid_MONO (fun φ ψ => hMV.good_of_imp) φ ψ
    case CIPd => obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_CIPd φ
    case CIPe => obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_CIPe φ
    case IP => obtain ⟨φ, rfl⟩ := hχ; exact Model.valid_IP φ
  · have hw := h (hat _ _ _ 0)
    rw [Model.sat_imp, Model.sat_and, Model.sat_and, Model.sat_neg, Model.sat_neg, Model.sat_neg,
      Model.sat_neut_iff_neutral, Model.sat_neut_iff_neutral, Model.sat_box, Model.sat_box] at hw
    exact hw ⟨Model.valid_box.1 h₁, fun h' => h₂ (Model.valid_box.2 h'),
      fun h' => (Model.status_exclusive _).2.1 ⟨hg, h'⟩⟩ hn

/-- Section 4.6: without DISJ-SEM, BP is not derivable from the other axioms. -/
theorem bp_independent : ¬ Prov (axioms {.BP, .DISJ}ᶜ)
    (□(Fml.var 0 ➝ 𝔤) ⋏ ∼□(∼(Fml.var 0) ➝ 𝔤) ⋏ ∼(η 𝔤) ➝ ∼(η (Fml.var 0))) := by
  intro h
  obtain ⟨hAx, -, -, -, -, hf, -⟩ := pairGood_model
  refine hf (Model.sound_of_axioms ?_ h)
  rintro χ ⟨s, hs, hχ⟩
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  exact hAx s hs.1 hs.2 χ hχ

end PairGood

/-! ### World-relative designation; IP is independent (Section 4.5) -/

section Designated

variable {W : Type u}

/-- Truth in a structure in which `δ(φ)` holds at `w` iff `φ` holds at the world `d w`, `ε(φ)` iff `φ`
fails at `d w`, and `η(φ)` never.  With a constant `d` this is the clause of designation structures
(Definition 4.9); with `d w = w` it is the structure of Section 4.5; Section 5.5.6 uses it for goodness
by choice. -/
def satD (d : W → W) (I : ℕ → Set W) (g : Set W) (w : W) : Fml → Prop
  | .var n => w ∈ I n
  | .wit => w ∈ g
  | .neg φ => ¬ satD d I g w φ
  | .or φ ψ => satD d I g w φ ∨ satD d I g w ψ
  | .box φ => ∀ w', satD d I g w' φ
  | .good φ => satD d I g (d w) φ
  | .evil φ => ¬ satD d I g (d w) φ
  | .neut _ => False

/-- `satD` as an S5 structure. -/
def designated (d : W → W) (I : ℕ → Set W) (g : Set W) : S5Sat W where
  sat := satD d I g
  bool _ := ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  box _ _ := Iff.rfl

/-- `satD` arises from a world-relative valuation: with `A_w(φ) = hi` if `φ` holds at `d w` and `lo`
otherwise, `δ(φ)` holds at `w` iff `A_w(¬φ) < A_w(φ)`, and similarly for `ε` and `η`. -/
theorem satD_valuation {V : Type v} [LinearOrder V] {lo hi : V} (h : lo < hi) (d : W → W)
    (I : ℕ → Set W) (g : Set W) (w : W) (φ : Fml) :
    open Classical in
    let A : W → Fml → V := fun w φ => if satD d I g (d w) φ then hi else lo
    (satD d I g w (δ φ) ↔ A w (∼φ) < A w φ) ∧ (satD d I g w (ε φ) ↔ A w φ < A w (∼φ)) ∧
      (satD d I g w (η φ) ↔ A w φ = A w (∼φ)) := by
  classical
  intro A
  by_cases hφ : satD d I g (d w) φ <;> simp [A, satD, hφ, h, h.le, h.ne, h.ne']

/-- Section 4.5: every axiom of `AL` other than IP is valid in these structures, if `𝔤` is
contingent. -/
theorem satD_other_axioms (d : W → W) (I : ℕ → Set W) {g : Set W} (h₁ : g.Nonempty)
    (h₂ : g ≠ Set.univ) {s : Schema} (hs : s ≠ .IP) {χ : Fml} (hχ : χ ∈ s.inst) (w : W) :
    (designated d I g).sat w χ := by
  have B := (designated d I g).bool
  have good : ∀ w φ, (designated d I g).sat w (δ φ) ↔ (designated d I g).sat (d w) φ :=
    fun _ _ => Iff.rfl
  have evil : ∀ w φ, (designated d I g).sat w (ε φ) ↔ ¬ (designated d I g).sat (d w) φ :=
    fun _ _ => Iff.rfl
  have neut : ∀ w φ, ¬ (designated d I g).sat w (η φ) := fun _ _ h => h
  have box := (designated d I g).box
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ : ∃ w, w ∉ g := by
    by_contra hne; push Not at hne; exact h₂ (Set.eq_univ_of_forall hne)
  cases s
  case IP => exact absurd rfl hs
  case A1t =>
    obtain ⟨φ, rfl⟩ := hχ; rw [(B w).or, (B w).or, good, evil]; tauto
  case A1e =>
    obtain ⟨φ, rfl⟩ := hχ
    have := neut w φ
    rw [(B w).and, (B w).and, (B w).neg, (B w).neg, (B w).neg, (B w).and, (B w).and, (B w).and,
      good, evil]
    tauto
  case A2 =>
    obtain ⟨φ, rfl⟩ := hχ; rw [(B w).imp, (B w).neg, evil, box]; exact fun h h' => h' (h _)
  case A3 =>
    obtain ⟨φ, rfl⟩ := hχ; rw [(B w).iff]; exact iff_of_false (neut _ _) (neut _ _)
  case A4 => obtain ⟨φ, rfl⟩ := hχ; rw [(B w).iff, evil, good, (B _).neg]
  case BP =>
    obtain ⟨φ, ψ, rfl⟩ := hχ; rw [(B w).imp, (B w).neg (η φ)]; exact fun _ => neut _ _
  case CW =>
    cases hχ
    rw [(B w).and, S5Sat.dia, S5Sat.dia]
    exact ⟨⟨w₁, hw₁⟩, w₂, hw₂⟩
  case NW => cases hχ; rw [(B w).neg]; exact neut _ _
  case DISJ =>
    obtain ⟨φ, ψ, rfl⟩ := hχ; rw [(B w).imp, (B w).or, good, good, good, (B _).or]; exact id
  case EXT =>
    obtain ⟨φ, ψ, rfl⟩ := hχ; rw [(B w).imp, (B w).iff, good, good, box]
    exact fun h => ((B _).iff _ _).1 (h (d w))
  case MONO =>
    obtain ⟨φ, ψ, rfl⟩ := hχ; rw [(B w).imp, (B w).and, good, good, box]
    exact fun h => ((B _).imp _ _).1 (h.1 (d w)) h.2
  case CIPd =>
    obtain ⟨φ, rfl⟩ := hχ; rw [(B w).imp, (B w).imp, box, box]
    exact fun h _ w' => (good w' φ).2 (h _)
  case CIPe =>
    obtain ⟨φ, rfl⟩ := hχ; rw [(B w).imp, (B w).imp, box, box]
    exact fun h _ w' => (evil w' _).2 (by rw [(B _).neg, not_not]; exact h _)

/-- Section 4.5: IP is not derivable from the other axioms.  The structure has two worlds, `δ(φ)`
holds at a world exactly when `φ` holds there, and `p` and `𝔤` hold at one world only. -/
theorem ip_independent : ¬ Prov (axioms {.IP}ᶜ) (δ (Fml.var 0) ➝ □(δ (Fml.var 0))) := by
  intro h
  have hv := (designated id (fun _ => {0}) ({0} : Set (Fin 2))).sound (by
    rintro χ ⟨s, hs, hχ⟩
    exact satD_other_axioms _ _ (Set.singleton_nonempty _) singleton_zero_ne_univ hs hχ) h 0
  rw [((designated id _ _).bool 0).imp, S5Sat.box] at hv
  have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hv (Set.mem_singleton (0 : Fin 2)) 1
  simp at this

end Designated

end AL
