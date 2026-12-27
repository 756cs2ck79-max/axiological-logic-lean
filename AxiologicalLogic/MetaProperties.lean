import AxiologicalLogic.Disjunction

/-!
# Semantic meta-properties (Section 3)

Non-neutrality (3.1), the peak properties (3.2), positivity (3.3.1), implications and the
Benatar–Plantinga Principle (3.4).  The countermodels of this section are in `Countermodels.lean`.
-/

namespace AL

universe u v

namespace Model

variable {V : Type v} [LinearOrder V] (M : Model.{u} V) {N : Model.{u} V}

/-! ### Section 3.1: nothing is neutral -/

/-- **Proposition 3.1 (Semantic Universal Non-Neutrality)** [prop:semantic-universal-nonneutral]. -/
theorem proposition_3_1 (h : N.Intended) (φ : Fml) (w : N.W) : N.Sat w (∼(η φ)) := by
  rw [sat_neg, sat_neut_iff_neutral]; exact h.hasIdeal.not_neutral

/-- Section 3.1: the ingredients of Proposition 3.1 are Necessity Implies Goodness, Distribution,
(DN) and the total order; (MV) is not used. -/
theorem nonneutral_without_mv (h₁ : N.NecImpGood) (h₂ : N.Distribution) (h₃ : N.DN) (φ : Fml) :
    ¬ N.Neutral φ := HasIdeal.not_neutral ⟨h₃, h₁, h₂⟩

/-- Remark 3.2, "Dependence": if a good requires a condition, then by (MV) the condition is good. -/
theorem condition_of_good (h : N.MV) {φ ψ : Fml} (hφ : N.Good φ) (himp : N ⊨ □(φ ➝ ψ)) :
    N.Good ψ := h.good_of_imp hφ (valid_box_imp.1 himp)

/-- Remark 3.2, "Dependence": where every formula or its negation is necessary for some good, no
formula is neutral; this follows from (MV) without Distribution. -/
theorem nonneutral_of_dependence (h : N.MV)
    (hdep : ∀ φ, ∃ ψ, N.Good ψ ∧ (N ⊨ □(ψ ➝ φ) ∨ N ⊨ □(ψ ➝ ∼φ))) (φ : Fml) : ¬ N.Neutral φ := by
  intro hn
  obtain ⟨ψ, hψ, himp | himp⟩ := hdep φ
  · exact (status_exclusive φ).2.1 ⟨condition_of_good h hψ himp, hn⟩
  · exact (status_exclusive (∼φ)).2.1 ⟨condition_of_good h hψ himp, h.dn.neutral_neg_iff.2 hn⟩

/-! ### Section 3.2: local and global peaks -/

/-- `φ` is a (non-strict) local maximum among the formulas logically related to it: the right-hand
side of Definition 3.3. -/
def LocalPeak (φ : Fml) : Prop := ∀ ψ, M.Related ψ φ → M.val ψ ≤ M.val φ

/-- **Definition 3.3 (Local Peak Property)** [def:lpp], read as a condition on `M`. -/
def LPP : Prop := ∀ (φ : Fml) (w : M.W), M.Sat w (δ φ) ↔ M.LocalPeak φ

variable {M} {φ ψ χ : Fml}

theorem lpp_iff : M.LPP ↔ ∀ φ, M.Good φ ↔ M.LocalPeak φ := by
  simp only [LPP, sat_good_iff_good]
  exact ⟨fun h φ => h φ (Classical.arbitrary _), fun h φ _ => h φ⟩

/-- **Theorem 3.4 (Exclusivity)** [thm:lpp-argument], first part. -/
theorem theorem_3_4 (h : M.MV) (hφ : M ⊨ δ φ) (hinc : M ⊨ □(ψ ➝ ∼φ)) : M.val ψ < M.val φ :=
  (h _ _ hinc).trans_lt (good_iff.1 hφ)

/-- **Theorem 3.4 (Exclusivity)** [thm:lpp-argument], second part: two mutually inconsistent
propositions are not both good. -/
theorem theorem_3_4' (h : M.MV) (hinc : ∀ w, ¬ (M.Sat w φ ∧ M.Sat w ψ)) :
    ¬ (M ⊨ δ φ ∧ M ⊨ δ ψ) := fun ⟨hφ, hψ⟩ => by
  obtain ⟨w, hw⟩ := h.exists_common_world hφ hψ
  exact hinc w hw

/-- In a model in which no formula is neutral, a local peak satisfies the clause for `δ`. -/
theorem proposition_3_6 (hn : ∀ φ, ¬ M.Neutral φ) (h : M.LocalPeak φ) : M.val (∼φ) < M.val φ :=
  lt_of_le_of_ne (h (∼φ) related_neg.symm) fun he => hn φ (neutral_iff.2 he.symm)

/-- **Proposition 3.6** [prop:lpp-clause]: in an intended model, a local peak satisfies the clause for
`δ`. -/
theorem proposition_3_6_intended (hM : M.Intended) (h : M.LocalPeak φ) : M.val (∼φ) < M.val φ :=
  proposition_3_6 (fun _ => hM.hasIdeal.not_neutral) h

/-- Proposition 3.6 does not hold in every model, because it needs that no formula is neutral: if all values
are equal, every formula is a local peak and none satisfies the clause for `δ`. -/
theorem proposition_3_6_needs_nonneutrality (h : ∀ φ ψ, M.val φ = M.val ψ) (φ : Fml) :
    M.LocalPeak φ ∧ ¬ M.val (∼φ) < M.val φ :=
  ⟨fun ψ _ => (h ψ φ).le, (h φ (∼φ)).le.not_gt⟩

/-- **Lemma 3.8** [lem:necessary-related]: a necessary truth is logically related to every
formula. -/
theorem lemma_3_8 (hφ : M ⊨ □φ) (ψ : Fml) : M.Related φ ψ :=
  related_iff.2 (Or.inr (Or.inl fun w _ => valid_box.1 hφ w))

/-- **Theorem 3.9 (Necessary Propositions Have Maximal Value)** [thm:necessary-good-maximal]. -/
theorem theorem_3_9 (h : M.MV) (hφ : M ⊨ □φ) (ψ : Fml) : M.val ψ ≤ M.val φ :=
  (h.bounds (valid_box.1 hφ) ψ).2

/-- **Theorem 3.10 (All Necessary Propositions Have Equal Value)** [cor:necessary-goods-equal]. -/
theorem theorem_3_10 (h : M.MV) (hφ : M ⊨ □φ) (hψ : M ⊨ □ψ) : M.val φ = M.val ψ :=
  le_antisymm (theorem_3_9 h hψ φ) (theorem_3_9 h hφ ψ)

/-- **Theorem 3.11 (Global Peak Property)** [thm:all-goods-equal]. -/
theorem theorem_3_11 (h : M.LPP) (hφ : M ⊨ □φ) (hg : M ⊨ δ φ) {ψ₁ ψ₂ : Fml}
    (h₁ : M ⊨ δ ψ₁) (h₂ : M ⊨ δ ψ₂) :
    M.val ψ₁ = M.val ψ₂ ∧ M.val ψ₂ = M.val φ := by
  have key : ∀ ψ, M ⊨ δ ψ → M.val ψ = M.val φ := fun ψ hψ =>
    le_antisymm ((lpp_iff.1 h φ).1 hg ψ (lemma_3_8 hφ ψ).symm)
      ((lpp_iff.1 h ψ).1 hψ φ (lemma_3_8 hφ ψ))
  exact ⟨(key _ h₁).trans (key _ h₂).symm, key _ h₂⟩

/-- **Proposition 3.13(1) (Good Dominance)** [prop:peak-intended].  Non-Degeneracy enters only
through Necessity Implies Goodness. -/
theorem proposition_3_13_1 (hM : M.Intended) (hφ : M ⊨ δ φ) (hψ : ¬ M ⊨ δ ψ) :
    M.val ψ < M.val φ := by
  have h := hM.hasIdeal
  have hχ : M.Good (φ ⋏ ∼ψ) := theorem_2_12_3 h hφ (h.good_neg.2 hψ)
  calc M.val ψ ≤ M.val (∼(φ ⋏ ∼ψ)) := hM.mv _ _ (valid_box_imp.2 fun w hw => by
          rw [sat_neg, sat_and, sat_neg]; tauto)
    _ < M.val (φ ⋏ ∼ψ) := good_iff.1 hχ
    _ ≤ M.val φ := hM.mv _ _ (valid_box_imp.2 fun w hw => (sat_and.1 hw).1)

/-- The right-hand side of Definition 3.3 in a model with (MV) (proof of Proposition 3.13(2)). -/
theorem MV.localPeak_iff (h : M.MV) : M.LocalPeak φ ↔ M.val φ = M.val ⊤' := by
  have htop : M ⊨ □⊤' := valid_box.2 valid_top
  constructor
  · intro hp
    exact le_antisymm (theorem_3_9 h htop φ) (hp ⊤' (lemma_3_8 htop φ))
  · intro he ψ _
    rw [he]; exact theorem_3_9 h htop ψ

/-- **Proposition 3.13(2)** [prop:peak-intended]: an intended model satisfies LPP iff all good
propositions have the same value. -/
theorem proposition_3_13_2 (hM : M.Intended) :
    M.LPP ↔ ∀ φ ψ, M ⊨ δ φ → M ⊨ δ ψ → M.val φ = M.val ψ := by
  have htop : M.Good ⊤' := hM.hasIdeal.good_of_valid valid_top
  rw [lpp_iff]
  constructor
  · intro h φ ψ hφ hψ
    rw [hM.mv.localPeak_iff.1 ((h φ).1 hφ), hM.mv.localPeak_iff.1 ((h ψ).1 hψ)]
  · intro h φ
    rw [hM.mv.localPeak_iff]
    refine ⟨fun hφ => h φ ⊤' hφ htop, fun he => ?_⟩
    refine good_iff.2 (lt_of_le_of_ne ?_ fun he' => hM.hasIdeal.not_neutral (neutral_iff.2 he'.symm))
    rw [he]; exact theorem_3_9 hM.mv (valid_box.2 valid_top) _

/-- **Proposition 3.13(2)** [prop:peak-intended], last sentence: the common value is that of `⊤`. -/
theorem proposition_3_13_2' (hM : M.Intended) (h : M.LPP) (hφ : M ⊨ δ φ) :
    M.val φ = M.val ⊤' :=
  hM.mv.localPeak_iff.1 ((lpp_iff.1 h φ).1 hφ)

/-- Section 3.3.1: in an intended model `δ` satisfies positivity.  A proposition at least as valuable
as a good one is good. -/
theorem positivity (hM : M.Intended) (hφ : M.Good φ) (hle : M.val φ ≤ M.val ψ) : M.Good ψ := by
  by_contra hψ
  exact absurd (proposition_3_13_1 hM hφ hψ) (not_lt.2 hle)

/-! ### Section 3.4: strict implication -/

/-- Section 3.4: the biconditional `M ⊨ δ(□(φ → ψ)) ⟺ A⟦φ⟧ ≤ A⟦ψ⟧` is inconsistent with Necessity
Implies Goodness and (DN) in every model in which some formula is contingent. -/
theorem strict_biconditional_inconsistent (hDN : M.DN) (hN : M.NecImpGood)
    (hχ : (∃ w, M.Sat w χ) ∧ ∃ w, ¬ M.Sat w χ) :
    ¬ ∀ φ ψ, M ⊨ δ (□(φ ➝ ψ)) ↔ M.val φ ≤ M.val ψ := by
  intro h
  -- `χ'` is possible and `A⟦χ'⟧ ≤ A⟦¬χ'⟧`
  obtain ⟨χ', ⟨w₀, hw₀⟩, hle⟩ : ∃ χ', (∃ w, M.Sat w χ') ∧ M.val χ' ≤ M.val (∼χ') := by
    rcases le_total (M.val χ) (M.val (∼χ)) with hle | hle
    · exact ⟨χ, hχ.1, hle⟩
    · obtain ⟨w, hw⟩ := hχ.2
      exact ⟨∼χ, ⟨w, sat_neg.2 hw⟩, by rw [hDN χ]; exact hle⟩
  have hg : M.Good (□(χ' ➝ ∼χ')) := (h χ' (∼χ')).2 hle
  have hfalse : M ⊨ □(∼(□(χ' ➝ ∼χ'))) := valid_box.2 fun w => sat_neg.2 fun hb =>
    sat_neg.1 (valid_box_imp.1 (valid_box.2 (sat_box.1 hb)) w₀ hw₀) hw₀
  exact hDN.not_good_and_good_neg ⟨hg, hN _ hfalse⟩

/-- Section 3.4, Edge Case 1. -/
theorem edge_case_1 (hN : M.NecImpGood) (φ : Fml) : M.Good (φ ➝ φ) ∧ M.val φ ≤ M.val φ :=
  ⟨hN _ (valid_box_imp.2 fun _ h => h), le_rfl⟩

/-- Section 3.4, Edge Case 2. -/
theorem edge_case_2 (hN : M.NecImpGood) :
    M.Good (⊥' ➝ ⊤') ∧ M.val ⊥' < M.val ⊤' :=
  ⟨hN _ (valid_box_imp.2 fun _ _ => sat_top), good_iff.1 (hN _ (valid_box.2 valid_top))⟩

/-- Section 3.4, Edge Case 3: `⊤ → ⊥` is false at every world, and it is evil by Necessity Implies
Goodness and (DN); and `A⟦⊤⟧ > A⟦⊥⟧`. -/
theorem edge_case_3 (hDN : M.DN) (hN : M.NecImpGood) :
    (∀ w, ¬ M.Sat w (⊤' ➝ ⊥')) ∧ M.Evil (⊤' ➝ ⊥') ∧ ¬ M.val ⊤' ≤ M.val ⊥' := by
  have h : ∀ w, ¬ M.Sat w (⊤' ➝ ⊥') := fun w hw => not_sat_bot (sat_imp.1 hw sat_top)
  exact ⟨h, hDN.evil_iff_good_neg.2 (hN _ (valid_box.2 fun w => sat_neg.2 (h w))),
    not_le.2 (edge_case_2 hN).2⟩

/-! ### Section 3.4.1: the Benatar–Plantinga Principle -/

variable (M) in
/-- `φ^⇒`, the class of the formulas that `φ` necessitates in `M`. -/
def conseq (φ : Fml) : Set Fml := {ψ | M ⊨ □(φ ➝ ψ)}

variable (M) in
/-- `min(Γ) = v` (Section 3.4.1): `v` is the value of some member of `Γ`, and no member of `Γ` has a
smaller value. -/
def IsMin (Γ : Set Fml) (v : V) : Prop := (∃ φ ∈ Γ, v = M.val φ) ∧ ∀ ψ ∈ Γ, v ≤ M.val ψ

variable (M) in
/-- `max(Γ) = v` (Section 3.4.1): `v` is the value of some member of `Γ`, and no member of `Γ` has a
greater value. -/
def IsMax (Γ : Set Fml) (v : V) : Prop := (∃ φ ∈ Γ, v = M.val φ) ∧ ∀ ψ ∈ Γ, M.val ψ ≤ v

theorem mem_conseq : ψ ∈ M.conseq φ ↔ ∀ w, M.Sat w φ → M.Sat w ψ := valid_box_imp

theorem self_mem_conseq : φ ∈ M.conseq φ := mem_conseq.2 fun _ h => h

/-- `min(φ^⇒) ≤ A⟦φ⟧ ≤ max(φ^⇒)`, if the minimum and the maximum exist. -/
theorem min_le_val_le_max {a b : V} (ha : M.IsMin (M.conseq φ) a) (hb : M.IsMax (M.conseq φ) b) :
    a ≤ M.val φ ∧ M.val φ ≤ b := ⟨ha.2 φ self_mem_conseq, hb.2 φ self_mem_conseq⟩

/-- With (MV) both the minimum and the maximum of `φ^⇒` exist: they are `A⟦φ⟧` and `A⟦⊤⟧`. -/
theorem MV.min_max_exist (h : M.MV) (φ : Fml) :
    M.IsMin (M.conseq φ) (M.val φ) ∧ M.IsMax (M.conseq φ) (M.val ⊤') :=
  ⟨⟨⟨φ, self_mem_conseq, rfl⟩, fun ψ hψ => h φ ψ hψ⟩,
   ⟨⟨⊤', mem_conseq.2 fun _ _ => sat_top, rfl⟩, fun ψ _ => theorem_3_9 h (valid_box.2 valid_top) ψ⟩⟩

/-- **Lemma 3.15** [lem:value-bounds]: if `M` satisfies (MV), then `min(φ^⇒) ≤ A⟦φ⟧ ≤ max(φ^⇒)`.  (MV) is
needed for the existence of the minimum and the maximum, see `min_max_need_not_exist` in
`SideClaims.lean`. -/
theorem lemma_3_15 (h : M.MV) (φ : Fml) : ∃ a b, M.IsMin (M.conseq φ) a ∧ M.IsMax (M.conseq φ) b ∧
    a ≤ M.val φ ∧ M.val φ ≤ b :=
  ⟨_, _, (h.min_max_exist φ).1, (h.min_max_exist φ).2,
    min_le_val_le_max (h.min_max_exist φ).1 (h.min_max_exist φ).2⟩

/-- Why Section 3.4.1 defines `min(Γ) = v` for values `v`, and not `min(Γ) = A⟦χ⟧` for formulas `χ`, by the
condition that `χ` belongs to `Γ` and no member of `Γ` has a smaller value.  In an intended model with the
Local Peak Property no value satisfies the second equivalence for `Γ = ⊤^⇒`: a formula outside `Γ` can have
the least value of `Γ`, here the good one of `𝔤` and `¬𝔤`, which has the value of `⊤` and is not a necessary
truth.  Similarly for `max(Γ)`. -/
theorem literal_min_max_definition_fails (hM : M.Intended) (hL : M.LPP) :
    (¬ ∃ c, ∀ χ, c = M.val χ ↔ χ ∈ M.conseq ⊤' ∧ ∀ ψ ∈ M.conseq ⊤', M.val χ ≤ M.val ψ) ∧
      ¬ ∃ c, ∀ χ, c = M.val χ ↔ χ ∈ M.conseq ⊤' ∧ ∀ ψ ∈ M.conseq ⊤', M.val ψ ≤ M.val χ := by
  obtain ⟨χ, hg, w, hw⟩ : ∃ χ, M.Good χ ∧ ∃ w, ¬ M.Sat w χ := by
    obtain ⟨⟨w₁, h₁⟩, w₂, h₂⟩ := hM.wit
    by_cases h : M.Good 𝔤
    · exact ⟨_, h, w₂, h₂⟩
    · exact ⟨∼𝔤, hM.hasIdeal.good_neg.2 h, w₁, by simpa using h₁⟩
  have hχ : M.val χ = M.val ⊤' := proposition_3_13_2' hM hL hg
  have hout : χ ∉ M.conseq ⊤' := fun h => hw (mem_conseq.1 h w sat_top)
  have heq : ∀ ψ ∈ M.conseq ⊤', M.val ψ = M.val ⊤' := fun ψ hψ =>
    theorem_3_10 hM.mv (valid_box.2 fun w => mem_conseq.1 hψ w sat_top) (valid_box.2 valid_top)
  constructor
  · rintro ⟨c, hc⟩
    have h₁ : c = M.val ⊤' := (hc _).2 ⟨self_mem_conseq, fun ψ hψ => (heq ψ hψ).ge⟩
    exact hout ((hc χ).1 (h₁.trans hχ.symm)).1
  · rintro ⟨c, hc⟩
    have h₁ : c = M.val ⊤' := (hc _).2 ⟨self_mem_conseq, fun ψ hψ => (heq ψ hψ).le⟩
    exact hout ((hc χ).1 (h₁.trans hχ.symm)).1

variable (M) in
/-- The Benatar–Plantinga Principle: `A⟦φ⟧ = min(φ^⇒)` for every `φ`. -/
def BPP : Prop := ∀ φ, M.IsMin (M.conseq φ) (M.val φ)

/-- **Theorem 3.16 (BPP)** [thm:bpp]: if `M` satisfies (MV), then `A⟦φ⟧ = min(φ^⇒)`. -/
theorem theorem_3_16 (h : M.MV) : M.BPP := fun φ => (h.min_max_exist φ).1

/-- **Remark 3.17** [rem:bpp-mv]: BPP is equivalent to (MV). -/
theorem remark_3_17 : M.BPP ↔ M.MV := by
  refine ⟨fun h φ ψ himp => ?_, theorem_3_16⟩
  exact (h φ).2 ψ himp

/-- Section 3.4.1, "Against Averaging": an evil formula is not a local peak. -/
theorem evil_not_localPeak (hφ : M.Evil φ) : ¬ M.LocalPeak φ := fun h =>
  absurd (h (∼φ) related_neg.symm) (not_le.2 (evil_iff.1 hφ))

/-- Section 3.4.1: `⊥` and `¬⊥` are logically related to every formula. -/
theorem bot_related (φ : Fml) : M.Related ⊥' φ ∧ M.Related (∼⊥') φ :=
  ⟨related_iff.2 (Or.inl fun _ h => absurd h not_sat_bot),
   related_iff.2 (Or.inr (Or.inl fun _ _ => sat_neg.2 not_sat_bot))⟩

/-- Section 3.4.1: `⊥` is a peak in no full set of logically related formulas, if it is evil. -/
theorem bot_no_peak (h : M.Evil ⊥') (φ : Fml) :
    ¬ ∀ ψ, M.Related ψ φ → M.val ψ ≤ M.val ⊥' := fun hp =>
  absurd (hp (∼⊥') (bot_related φ).2) (not_le.2 (evil_iff.1 h))

/-- Section 3.4.1: with (MV), `A⟦⊥⟧ = min(⊥^⇒)`, and every formula belongs to `⊥^⇒`. -/
theorem bot_isMin (h : M.MV) :
    M.IsMin (M.conseq ⊥') (M.val ⊥') ∧ M.conseq ⊥' = Set.univ ∧ ∀ ψ, M.val ⊥' ≤ M.val ψ := by
  have huniv : ∀ ψ, ψ ∈ M.conseq ⊥' := fun ψ => mem_conseq.2 fun _ hw => absurd hw not_sat_bot
  exact ⟨theorem_3_16 h _, Set.eq_univ_of_forall huniv, fun ψ => h _ _ (huniv ψ)⟩

/-- Section 3.4.1, "Against Averaging": where necessary truths are good, the least and the greatest
value in `⊥^⇒` differ, and the value of `⊥` is the least, not a value between them. -/
theorem against_averaging (h : M.MV) (hN : M.NecImpGood) :
    ∃ a b, M.IsMin (M.conseq ⊥') a ∧ M.IsMax (M.conseq ⊥') b ∧ a < b ∧ M.val ⊥' = a :=
  ⟨_, _, (h.min_max_exist ⊥').1, (h.min_max_exist ⊥').2, (edge_case_2 hN).2, rfl⟩

/-- Section 3.4.1, "Against Maximum": "by (MV) no formula has a greater value than a tautology", so the
principle `A⟦φ⟧ = max(φ^⇒)` makes every formula neutral. -/
theorem against_maximum (hMV : M.MV) (h : ∀ φ, M.IsMax (M.conseq φ) (M.val φ)) (φ : Fml) :
    M.Neutral φ := by
  have key : ∀ φ, M.val φ = M.val ⊤' := fun φ =>
    le_antisymm (theorem_3_9 hMV (valid_box.2 valid_top) φ)
      ((h φ).2 ⊤' (mem_conseq.2 fun _ _ => sat_top))
  exact neutral_iff.2 ((key φ).trans (key (∼φ)).symm)

/-- "Against Maximum" without (MV): the maximum principle already contradicts Necessity Implies
Goodness.  (By itself it is satisfiable: it holds iff values decrease along `⇒`.) -/
theorem against_maximum' (hN : M.NecImpGood) : ¬ ∀ φ, M.IsMax (M.conseq φ) (M.val φ) := by
  intro h
  exact absurd (edge_case_2 hN).2 (not_lt.2 ((h ⊥').2 ⊤' (mem_conseq.2 fun _ _ => sat_top)))

/-- The maximum principle holds iff no formula is less valuable than a formula it necessitates. -/
theorem maximum_iff_antitone :
    (∀ φ, M.IsMax (M.conseq φ) (M.val φ)) ↔ ∀ φ ψ, M ⊨ □(φ ➝ ψ) → M.val ψ ≤ M.val φ := by
  exact ⟨fun h φ ψ himp => (h φ).2 ψ himp,
    fun h φ => ⟨⟨φ, self_mem_conseq, rfl⟩, fun ψ hψ => h φ ψ hψ⟩⟩

/-! ### Section 3.4.2: two readings of implication -/

/-- Section 3.4.2, "Connection to Disjunction-Based Implication Semantics":
`δ(φ → ψ)` iff `δ(¬φ)` or `δ(ψ)`, by Distribution. -/
theorem good_imp_iff (h : M.Distribution) : M.Good (φ ➝ ψ) ↔ M.Good (∼φ) ∨ M.Good ψ :=
  distribution_iff.1 h (∼φ) ψ

/-- Section 3.4.2: "an intended model therefore satisfies the alternative
`δ(φ → ψ) ⟺ A⟦φ⟧ ≤ A⟦ψ⟧` only if its formulas have just two values"; and the converse, "and then the
two semantics coincide". -/
theorem alternative_iff_two_values (hM : M.Intended) :
    (∀ φ ψ, M.Good (φ ➝ ψ) ↔ M.val φ ≤ M.val ψ) ↔
      ∀ φ, M.val φ = M.val ⊤' ∨ M.val φ = M.val ⊥' := by
  have h := hM.hasIdeal
  have hb : ∀ φ, M.val ⊥' ≤ M.val φ := (bot_isMin hM.mv).2.2
  have ht : ∀ φ, M.val φ ≤ M.val ⊤' := theorem_3_9 hM.mv (valid_box.2 valid_top)
  have hlt : M.val ⊥' < M.val ⊤' := (edge_case_2 h.nig).2
  have hnbot : ¬ M.Good ⊥' := theorem_2_12_3' h fun _ => not_sat_bot
  constructor
  · intro halt φ
    by_cases hφ : M.Good φ
    · refine Or.inl (le_antisymm (ht φ) ((halt ⊤' φ).1 ?_))
      exact (good_imp_iff h.dist).2 (Or.inr hφ)
    · refine Or.inr (le_antisymm ((halt φ ⊥').1 ?_) (hb φ))
      exact (good_imp_iff h.dist).2 (Or.inl (h.good_neg.2 hφ))
  · intro htwo φ ψ
    -- the good formulas are those of the value of `⊤`
    have hval : ∀ χ, M.Good χ ↔ M.val χ = M.val ⊤' := fun χ => by
      constructor
      · intro hχ
        refine (htwo χ).resolve_right fun he => ?_
        exact absurd (proposition_3_13_1 hM hχ hnbot) (by rw [he]; exact lt_irrefl _)
      · intro he
        exact positivity hM (h.good_of_valid valid_top) he.ge
    rw [good_imp_iff h.dist, h.good_neg, hval, hval]
    rcases htwo φ with h₁ | h₁ <;> rcases htwo ψ with h₂ | h₂ <;> rw [h₁, h₂] <;>
      simp [hlt.ne, hlt.le, hlt.not_ge]

/-- Section 3.4.2: in an intended model an implication from an evil formula is good, in particular
the implication from an evil to a lesser evil. -/
theorem evil_imp_good (hM : M.Intended) (hφ : M.Evil φ) (ψ : Fml) : M.Good (φ ➝ ψ) :=
  (good_imp_iff hM.dist).2 (Or.inl (hM.dn.evil_iff_good_neg.1 hφ))

/-- Section 3.4.2, the reason given in the text: whatever requires an evil is evil. -/
theorem evil_of_requires_evil (hM : M.Intended) (hψ : M.Evil ψ) (himp : M ⊨ □(φ ➝ ψ)) :
    M.Evil φ := by
  rw [hM.hasIdeal.evil_iff_not_good] at *
  exact fun hφ => hψ (theorem_2_12_2 hM.hasIdeal hφ himp)

end Model

end AL
