import AxiologicalLogic.Choice
import AxiologicalLogic.SideClaims

/-!
# Expressible propositions (Sections 2.1, 2.5 and 3.1)

The conditions that the paper places on models concern the propositions that are *expressible* by formulas.
This module makes the notion precise and proves what the restriction amounts to:

1. the conditions of Definition 2.18 are conditions on expressible propositions, and on no others
   (`Model.intended_iff_expressible`);
2. they leave open which values the other propositions have: such a proposition can be given any value
   whatever, and no formula notices the difference (`Model.value_left_open`);
3. formulas express at most countably many propositions of a model, so some proposition is not expressible if
   there are uncountably many (`Model.exists_not_expressible`);
4. a universal condition holds of all propositions of a model iff it holds of the expressible ones under every
   interpretation (`Model.forall_iff_forall_interp`).

"Expressible" is relative to the model, and so to its interpretation `I_M`.  Under *some* interpretation every
proposition is expressible (`Model.expressible_under_some_interp`).
-/

namespace AL

universe u v

namespace Model

variable {V : Type v} [LinearOrder V] (M : Model.{u} V)

/-- A proposition of `M` is *expressible* iff some formula expresses it in `M`. -/
def Expressible (p : M.Prp) : Prop := ∃ φ, M.den φ = p

variable {M}

theorem expressible_den (φ : Fml) : M.Expressible (M.den φ) := ⟨φ, rfl⟩

/-- `M.Expressive`, the hypothesis of Theorem 2.14, says that every proposition of `M` is expressible. -/
theorem expressive_iff : M.Expressive ↔ ∀ p, M.Expressible p := Iff.rfl

/-! ### Closure (after Theorem 2.14) -/

/-- "The expressible propositions are closed under the operations of `M`." -/
theorem Expressible.closed {p q : M.Prp} (hp : M.Expressible p) (hq : M.Expressible q) :
    M.Expressible (M.neg p) ∧ M.Expressible (M.or p q) ∧ M.Expressible (M.nec p) ∧
      M.Expressible (M.good p) ∧ M.Expressible (M.evil p) ∧ M.Expressible (M.neut p) := by
  obtain ⟨φ, rfl⟩ := hp
  obtain ⟨ψ, rfl⟩ := hq
  exact ⟨⟨∼φ, rfl⟩, ⟨φ ⋎ ψ, rfl⟩, ⟨□φ, rfl⟩, ⟨δ φ, rfl⟩, ⟨ε φ, rfl⟩, ⟨η φ, rfl⟩⟩

/-! ### The conditions on intended models are conditions on expressible propositions -/

theorem dn_iff_expressible : M.DN ↔ ∀ p, M.Expressible p → M.A (M.neg (M.neg p)) = M.A p :=
  ⟨fun h _ ⟨φ, hφ⟩ => hφ ▸ h φ, fun h φ => h _ (expressible_den φ)⟩

theorem nonDegeneracy_iff_expressible :
    M.NonDegeneracy ↔ ∃ p, M.Expressible p ∧ M.A p ≠ M.A (M.neg p) :=
  ⟨fun ⟨φ, hφ⟩ => ⟨M.den φ, expressible_den φ, hφ⟩, fun ⟨_, ⟨φ, hφ⟩, h⟩ => ⟨φ, by subst hφ; exact h⟩⟩

theorem distribution_iff_expressible : M.Distribution ↔ ∀ p q, M.Expressible p → M.Expressible q →
    (M.toFrame.GoodOn M.A (M.or p q) ↔ M.toFrame.GoodOn M.A p ∨ M.toFrame.GoodOn M.A q) := by
  rw [distribution_iff]
  constructor
  · rintro h _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    have := h φ ψ
    rwa [good_iff, good_iff, good_iff] at this
  · intro h φ ψ
    rw [good_iff, good_iff, good_iff]
    exact h _ _ (expressible_den φ) (expressible_den ψ)

theorem mv_iff_expressible : M.MV ↔ ∀ p q, M.Expressible p → M.Expressible q →
    M.toFrame.Follows p q → M.A p ≤ M.A q := by
  constructor
  · rintro h _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩ hf
    exact h φ ψ (valid_box_imp.2 fun w hw => hf _ w.2 hw)
  · intro h φ ψ himp
    exact h _ _ (expressible_den φ) (expressible_den ψ) fun w hw hφ => valid_box_imp.1 himp ⟨w, hw⟩ hφ

/-- **The conditions of Definition 2.18 concern the expressible propositions, and no others.**  (The last
one concerns `I_M(𝔤)`, which `𝔤` expresses.) -/
theorem intended_iff_expressible : M.Intended ↔
    (∀ p, M.Expressible p → M.A (M.neg (M.neg p)) = M.A p) ∧
    (∃ p, M.Expressible p ∧ M.A p ≠ M.A (M.neg p)) ∧
    (∀ p q, M.Expressible p → M.Expressible q →
      (M.toFrame.GoodOn M.A (M.or p q) ↔ M.toFrame.GoodOn M.A p ∨ M.toFrame.GoodOn M.A q)) ∧
    (∀ p q, M.Expressible p → M.Expressible q → M.toFrame.Follows p q → M.A p ≤ M.A q) ∧
    (∃ w ∈ M.W, M.Iwit ∈ w) ∧ ∃ w ∈ M.W, M.Iwit ∉ w := by
  rw [← dn_iff_expressible, ← nonDegeneracy_iff_expressible, ← distribution_iff_expressible,
    ← mv_iff_expressible]
  exact ⟨fun h => ⟨h.dn, h.nonDegeneracy, h.dist, h.mv, let ⟨⟨w, hw⟩, w', hw'⟩ := h.wit
      ⟨⟨w.1, w.2, hw⟩, w'.1, w'.2, hw'⟩⟩,
    fun ⟨h₁, h₂, h₃, h₄, ⟨w, hw, h⟩, w', hw', h'⟩ => ⟨h₁, h₂, h₃, h₄, ⟨⟨w, hw⟩, h⟩, ⟨w', hw'⟩, h'⟩⟩

/-- **Proposition 3.1**, in terms of propositions: no expressible proposition of an intended model is
neutral. -/
theorem Intended.expressible_not_neutral (h : M.Intended) {p : M.Prp} (hp : M.Expressible p) :
    ¬ M.toFrame.NeutralOn M.A p := by
  obtain ⟨φ, rfl⟩ := hp
  exact fun hn => h.hasIdeal.not_neutral (neutral_iff.2 hn)

/-! ### The other propositions: their values are left open -/

section Reassign

variable (M) in
open Classical in
/-- The model that differs from `M` in the values `B p` of the propositions that are not expressible.  Its
operations `good`, `evil` and `neut` agree with those of `M` on the expressible propositions; to the others
they assign `or p (neg p)` or its negation, according to the new values. -/
noncomputable def reassign (B : M.Prp → V) (hB : ∀ p, M.Expressible p → B p = M.A p) : Model.{u} V where
  toFrame := M.toFrame
  good p := if M.Expressible p then M.good p else
    if B (M.neg p) < B p then M.or p (M.neg p) else M.neg (M.or p (M.neg p))
  evil p := if M.Expressible p then M.evil p else
    if B p < B (M.neg p) then M.or p (M.neg p) else M.neg (M.or p (M.neg p))
  neut p := if M.Expressible p then M.neut p else
    if B p = B (M.neg p) then M.or p (M.neg p) else M.neg (M.or p (M.neg p))
  I := M.I
  Iwit := M.Iwit
  A := B
  good_mem := fun w hw p => by
    have ht := Frame.necessary_or_neg (F := M.toFrame) p w hw
    by_cases hp : M.Expressible p
    · rw [ite_eq_left hp, hB _ hp, hB _ (hp.closed hp).1]; exact M.good_mem w hw p
    · rw [ite_eq_right hp]
      by_cases h : B (M.neg p) < B p
      · simp [h, ht]
      · simp [h, ht, M.neg_mem w hw]
  evil_mem := fun w hw p => by
    have ht := Frame.necessary_or_neg (F := M.toFrame) p w hw
    by_cases hp : M.Expressible p
    · rw [ite_eq_left hp, hB _ hp, hB _ (hp.closed hp).1]; exact M.evil_mem w hw p
    · rw [ite_eq_right hp]
      by_cases h : B p < B (M.neg p)
      · simp [h, ht]
      · simp [h, ht, M.neg_mem w hw]
  neut_mem := fun w hw p => by
    have ht := Frame.necessary_or_neg (F := M.toFrame) p w hw
    by_cases hp : M.Expressible p
    · rw [ite_eq_left hp, hB _ hp, hB _ (hp.closed hp).1]; exact M.neut_mem w hw p
    · rw [ite_eq_right hp]
      by_cases h : B p = B (M.neg p)
      · simp [h, ht]
      · simp [h, ht, M.neg_mem w hw]

variable {B : M.Prp → V} (hB : ∀ p, M.Expressible p → B p = M.A p)

/-- Every formula expresses the same proposition as before. -/
theorem den_reassign (φ : Fml) : (M.reassign B hB).den φ = M.den φ := by
  induction φ with
  | var n => rfl
  | wit => rfl
  | neg φ ih => exact congrArg M.neg ih
  | or φ ψ ih₁ ih₂ => exact congrArg₂ M.or ih₁ ih₂
  | box φ ih => exact congrArg M.nec ih
  | good φ ih =>
    change (M.reassign B hB).good _ = M.good (M.den φ); rw [ih]; exact ite_eq_left (expressible_den φ)
  | evil φ ih =>
    change (M.reassign B hB).evil _ = M.evil (M.den φ); rw [ih]; exact ite_eq_left (expressible_den φ)
  | neut φ ih =>
    change (M.reassign B hB).neut _ = M.neut (M.den φ); rw [ih]; exact ite_eq_left (expressible_den φ)

/-- Every formula has the same value as before. -/
theorem val_reassign (φ : Fml) : (M.reassign B hB).val φ = M.val φ := by
  change B ((M.reassign B hB).den φ) = M.A (M.den φ)
  rw [den_reassign, hB _ (expressible_den φ)]

/-- Every formula holds at the same worlds as before. -/
theorem sat_reassign (w : M.W) (φ : Fml) : (M.reassign B hB).Sat w φ ↔ M.Sat w φ := by
  change (M.reassign B hB).den φ ∈ w.1 ↔ M.den φ ∈ w.1
  rw [den_reassign]; exact Iff.rfl

theorem valid_reassign (φ : Fml) : (M.reassign B hB) ⊨ φ ↔ M ⊨ φ :=
  forall_congr' fun w => sat_reassign hB w φ

/-- The new model is intended iff the old one is. -/
theorem intended_reassign : (M.reassign B hB).Intended ↔ M.Intended := by
  rw [intended_iff, intended_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · refine forall_congr' fun φ => ?_
    rw [valid_reassign, good_iff, good_iff, val_reassign, val_reassign]
  · rw [distribution_iff, distribution_iff]
    refine forall_congr' fun φ => forall_congr' fun ψ => ?_
    simp only [good_iff, val_reassign]
  · refine forall_congr' fun φ => forall_congr' fun ψ => ?_
    rw [valid_reassign, val_reassign, val_reassign]
  · exact and_congr (exists_congr fun w => sat_reassign hB w _)
      (exists_congr fun w => not_congr (sat_reassign hB w _))

/-- **"They leave open which values the other propositions have"** (Section 2.1).  Let `p` be a proposition
of an intended model that is not expressible, and let `v` be any value.  Then some intended model has the
same propositions, the same operations `neg`, `or` and `nec`, the same worlds and the same interpretation;
every formula expresses the same proposition in it, with the same value, and holds at the same worlds; but `p`
has the value `v`. -/
theorem value_left_open (h : M.Intended) {p : M.Prp} (hp : ¬ M.Expressible p) (v : V) :
    ∃ (B : M.Prp → V) (hB : ∀ q, M.Expressible q → B q = M.A q), (M.reassign B hB).Intended ∧
      (M.reassign B hB).A p = v ∧ (∀ φ, (M.reassign B hB).den φ = M.den φ) ∧
      (∀ φ, (M.reassign B hB).val φ = M.val φ) ∧
      ∀ (w : M.W) (φ : Fml), (M.reassign B hB).Sat w φ ↔ M.Sat w φ := by
  classical
  have hB : ∀ q, M.Expressible q → Function.update M.A p v q = M.A q := fun q hq =>
    Function.update_of_ne (by rintro rfl; exact hp hq) _ _
  exact ⟨Function.update M.A p v, hB, (intended_reassign hB).2 h, Function.update_self .., den_reassign hB,
    val_reassign hB, sat_reassign hB⟩

/-- A proposition and its negation are different, because they belong to no common world. -/
theorem neg_ne (p : M.Prp) : M.neg p ≠ p := fun h => by
  obtain ⟨w, hw⟩ := M.nonempty
  have := M.neg_mem w hw p
  rw [h] at this
  exact iff_not_self this

/-- In particular the proposition may be neutral.  So "no proposition is neutral" (Proposition 3.1) holds of
the expressible propositions and says nothing about any other. -/
theorem neutrality_left_open (h : M.Intended) {p : M.Prp} (hp : ¬ M.Expressible p) :
    ∃ (B : M.Prp → V) (hB : ∀ q, M.Expressible q → B q = M.A q), (M.reassign B hB).Intended ∧
      M.toFrame.NeutralOn (M.reassign B hB).A p := by
  classical
  have hB : ∀ q, M.Expressible q → Function.update M.A p (M.A (M.neg p)) q = M.A q := fun q hq =>
    Function.update_of_ne (by rintro rfl; exact hp hq) _ _
  refine ⟨_, hB, (intended_reassign hB).2 h, ?_⟩
  change Function.update M.A p (M.A (M.neg p)) p = Function.update M.A p (M.A (M.neg p)) (M.neg p)
  rw [Function.update_self, Function.update_of_ne (neg_ne p)]

end Reassign

/-! ### How many propositions are expressible -/

variable (M) in
/-- Section 2.1, "Scope": at most `ℵ₀` propositions of a model are expressible. -/
theorem countable_expressible : {p | M.Expressible p}.Countable := M.countable_expressed

variable (M) in
/-- So a model with uncountably many propositions has some that are not expressible: under one interpretation
there are not enough formulas. -/
theorem exists_not_expressible [Uncountable M.Prp] : ∃ p, ¬ M.Expressible p := by
  by_contra h
  push Not at h
  exact Set.not_countable_univ ((Set.eq_univ_of_forall h : {p | M.Expressible p} = Set.univ) ▸
    M.countable_expressible)

/-! ### Universal conditions: all interpretations take the place of all propositions -/

variable (M) in
/-- The model that differs from `M` in its interpretation: the variables express the propositions `I n`, and
`𝔤` expresses `g`. -/
def withInterp (I : ℕ → M.Prp) (g : M.Prp) : Model.{u} V := { M with I := I, Iwit := g }

/-- Under some interpretation every proposition is expressible.  So "expressible" must be read relative to the
interpretation of the model; otherwise the word would exclude nothing. -/
theorem expressible_under_some_interp (p : M.Prp) :
    ∃ I : ℕ → M.Prp, (M.withInterp I M.Iwit).Expressible p := ⟨fun _ => p, .var 0, rfl⟩

/-- **A universal condition holds of all propositions iff it holds of the expressible ones under every
interpretation.**  The condition `C` may concern countably many propositions at once; it must not mention the
interpretation. -/
theorem forall_iff_forall_interp (C : (ℕ → M.Prp) → Prop) :
    (∀ s, C s) ↔ ∀ (I : ℕ → M.Prp) (g : M.Prp) (f : ℕ → Fml), C fun n => (M.withInterp I g).den (f n) :=
  ⟨fun h _ _ _ => h _, fun h s => h s M.Iwit .var⟩

/-- (DN), Distribution and (MV) hold for all propositions of `M` iff they hold, as conditions on formulas,
under every interpretation. -/
theorem conditions_iff_forall_interp :
    (M.toFrame.PDN M.A ↔ ∀ I g, (M.withInterp I g).DN) ∧
    (M.toFrame.PDistribution M.A ↔ ∀ I g, (M.withInterp I g).Distribution) ∧
    (M.toFrame.PMV M.A ↔ ∀ I g, (M.withInterp I g).MV) := by
  refine ⟨⟨fun h I g => dn_iff_expressible.2 fun p _ => h p, fun h p => ?_⟩,
    ⟨fun h I g => distribution_iff_expressible.2 fun p q _ _ => h p q, fun h p q => ?_⟩,
    ⟨fun h I g => mv_iff_expressible.2 fun p q _ _ => h p q, fun h p q hf => ?_⟩⟩
  · exact dn_iff_expressible.1 (h (fun _ => p) p) p ⟨.var 0, rfl⟩
  · exact distribution_iff_expressible.1 (h (fun _ => p) q) p q ⟨.var 0, rfl⟩ ⟨𝔤, rfl⟩
  · exact mv_iff_expressible.1 (h (fun _ => p) q) p q ⟨.var 0, rfl⟩ ⟨𝔤, rfl⟩ hf

/-- "No proposition is neutral" holds without restriction iff it holds of the formulas under every
interpretation. -/
theorem no_neutral_iff_forall_interp :
    (∀ p, ¬ M.toFrame.NeutralOn M.A p) ↔ ∀ I g φ, ¬ (M.withInterp I g).Neutral φ :=
  ⟨fun h I g φ hn => h ((M.withInterp I g).den φ) (neutral_iff.1 hn),
    fun h p hn => h (fun _ => p) p (.var 0) (neutral_iff.2 hn)⟩

end Model

/-- What is expressible depends on the interpretation: some proposition of some intended model is not
expressible there, and is expressible in the model that differs only in its interpretation. -/
theorem expressible_depends_on_interp : ∃ (M : Model.{0} ℕ) (p : M.Prp) (I : ℕ → M.Prp), M.Intended ∧
    ¬ M.Expressible p ∧ (M.withInterp I M.Iwit).Expressible p := by
  obtain ⟨M, hM, -, p, hp⟩ := unexpressed_neutral_proposition
  obtain ⟨I, hI⟩ := M.expressible_under_some_interp p
  exact ⟨M, p, I, hM, fun h => hM.expressible_not_neutral h hp, hI⟩

end AL
