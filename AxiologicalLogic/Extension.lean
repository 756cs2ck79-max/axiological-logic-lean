import AxiologicalLogic.Intensional
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Fin.Basic

/-!
# The Ideal-World Extension and Remark 2.19

Theorem 2.14 with the text after it, the infinite model of Remark 2.13, and the second and third
construction of Remark 2.19 (revaluation, pair model).
-/

namespace AL

universe u v v'

namespace Model

variable {V : Type v} [LinearOrder V] (M : Model.{u} V)

/-! ### Theorem 2.14 -/

/-- `w* = {p ∈ P_M : A(p) > A(neg p)}` (Theorem 2.14): the *ideal* of `M` as a set of
propositions. -/
def idealWorld : Set M.Prp := {p | M.A (M.neg p) < M.A p}

/-- Every proposition of `M` is `⟦φ⟧` for some formula `φ`. -/
def Expressive : Prop := Function.Surjective M.den

variable {M}

/-- First sentence of the proof of Theorem 2.14: `⟦φ⟧ ∈ w*` iff `M ⊨ δ(φ)`. -/
theorem den_mem_idealWorld {φ : Fml} : M.den φ ∈ M.idealWorld ↔ M.Good φ := good_iff.symm

/-- A formula that holds at every world or at none is good iff it is valid in `M`. -/
theorem HasIdeal.good_iff_valid (h : M.HasIdeal) {χ : Fml}
    (hχ : (∀ w, M.Sat w χ) ∨ ∀ w, ¬ M.Sat w χ) : M.Good χ ↔ M ⊨ χ := by
  rcases hχ with hχ | hχ
  · exact iff_of_true (h.good_of_valid hχ) hχ
  · exact iff_of_false (theorem_2_12_3' h hχ) fun hv => hχ (Classical.arbitrary _) (hv _)

/-- `w*` satisfies the conditions on worlds of Definition 2.1, relative to the worlds of `M`. -/
theorem idealWorld_conditions (h : M.HasIdeal) (hs : M.Expressive) :
    (∀ p, M.neg p ∈ M.idealWorld ↔ p ∉ M.idealWorld) ∧
    (∀ p q, M.or p q ∈ M.idealWorld ↔ p ∈ M.idealWorld ∨ q ∈ M.idealWorld) ∧
    (∀ p, M.nec p ∈ M.idealWorld ↔ ∀ w ∈ M.W, p ∈ w) ∧
    (∀ p, M.good p ∈ M.idealWorld ↔ M.A (M.neg p) < M.A p) ∧
    (∀ p, M.evil p ∈ M.idealWorld ↔ M.A p < M.A (M.neg p)) ∧
    (∀ p, M.neut p ∈ M.idealWorld ↔ M.A p = M.A (M.neg p)) := by
  refine ⟨fun p => ?_, fun p q => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩ <;>
    obtain ⟨φ, rfl⟩ := hs p
  · exact den_mem_idealWorld (φ := ∼φ).trans (h.good_neg.trans (not_congr den_mem_idealWorld.symm))
  · obtain ⟨ψ, rfl⟩ := hs q
    exact den_mem_idealWorld (φ := φ ⋎ ψ).trans
      (h.good_or.trans (or_congr den_mem_idealWorld.symm den_mem_idealWorld.symm))
  · refine den_mem_idealWorld (φ := □φ).trans ((h.good_iff_valid (box_all_or_none φ)).trans ?_)
    rw [valid_box]
    exact ⟨fun hv w hw => hv ⟨w, hw⟩, fun hv w => hv w.1 w.2⟩
  · exact den_mem_idealWorld (φ := δ φ).trans
      ((h.good_iff_valid (evaluative_all_or_none (.good φ))).trans valid_good)
  · exact den_mem_idealWorld (φ := ε φ).trans
      ((h.good_iff_valid (evaluative_all_or_none (.evil φ))).trans valid_evil)
  · exact den_mem_idealWorld (φ := η φ).trans
      ((h.good_iff_valid (evaluative_all_or_none (.neut φ))).trans valid_neut)

/-- `⋂ (W ∪ {w*}) = ⋂ W` (proof of Theorem 2.14). -/
theorem mem_all_extend_iff (h : M.HasIdeal) (hs : M.Expressive) (p : M.Prp) :
    (∀ w ∈ insert M.idealWorld M.W, p ∈ w) ↔ ∀ w ∈ M.W, p ∈ w := by
  refine ⟨fun hp w hw => hp w (Set.mem_insert_of_mem _ hw), fun hp w hw => ?_⟩
  rcases Set.mem_insert_iff.1 hw with rfl | hw
  · obtain ⟨φ, rfl⟩ := hs p
    exact den_mem_idealWorld.2 (h.good_of_valid fun w => hp w.1 w.2)
  · exact hp w hw

variable (M) in
/-- The structure `M*` of Theorem 2.14.  That it is a model is part of statement (1) of the
theorem; here it is the content of the proof obligations. -/
def extend (h : M.HasIdeal) (hs : M.Expressive) : Model.{u} V where
  Prp := M.Prp
  neg := M.neg
  or := M.or
  nec := M.nec
  good := M.good
  evil := M.evil
  neut := M.neut
  I := M.I
  Iwit := M.Iwit
  A := M.A
  W := insert M.idealWorld M.W
  nonempty := Set.insert_nonempty _ _
  neg_mem := fun w hw p => by
    rcases Set.mem_insert_iff.1 hw with rfl | hw
    · exact (idealWorld_conditions h hs).1 p
    · exact M.neg_mem w hw p
  or_mem := fun w hw p q => by
    rcases Set.mem_insert_iff.1 hw with rfl | hw
    · exact (idealWorld_conditions h hs).2.1 p q
    · exact M.or_mem w hw p q
  nec_mem := fun w hw p => by
    rw [mem_all_extend_iff h hs]
    rcases Set.mem_insert_iff.1 hw with rfl | hw
    · exact (idealWorld_conditions h hs).2.2.1 p
    · exact M.nec_mem w hw p
  good_mem := fun w hw p => by
    rcases Set.mem_insert_iff.1 hw with rfl | hw
    · exact (idealWorld_conditions h hs).2.2.2.1 p
    · exact M.good_mem w hw p
  evil_mem := fun w hw p => by
    rcases Set.mem_insert_iff.1 hw with rfl | hw
    · exact (idealWorld_conditions h hs).2.2.2.2.1 p
    · exact M.evil_mem w hw p
  neut_mem := fun w hw p => by
    rcases Set.mem_insert_iff.1 hw with rfl | hw
    · exact (idealWorld_conditions h hs).2.2.2.2.2 p
    · exact M.neut_mem w hw p

section Extend

variable (h : M.HasIdeal) (hs : M.Expressive)

theorem den_extend (φ : Fml) : (M.extend h hs).den φ = M.den φ := by
  induction φ with
  | var n => rfl
  | wit => rfl
  | neg φ ih => exact congrArg M.neg ih
  | or φ ψ ih₁ ih₂ => exact congrArg₂ M.or ih₁ ih₂
  | box φ ih => exact congrArg M.nec ih
  | good φ ih => exact congrArg M.good ih
  | evil φ ih => exact congrArg M.evil ih
  | neut φ ih => exact congrArg M.neut ih

theorem val_extend (φ : Fml) : (M.extend h hs).val φ = M.val φ := congrArg M.A (den_extend h hs φ)

/-- A world of `M` as a world of `M*`. -/
def extendWorld (w : M.W) : (M.extend h hs).W := ⟨w.1, Set.mem_insert_of_mem _ w.2⟩

/-- The new world `w*` of `M*`. -/
def extendIdeal : (M.extend h hs).W := ⟨M.idealWorld, Set.mem_insert _ _⟩

theorem good_extend (φ : Fml) : (M.extend h hs).Good φ ↔ M.Good φ := by
  rw [good_iff, good_iff, val_extend, val_extend]

/-- **Theorem 2.14(3) (Ideal-World Extension)** [thm:ideal-extension]. -/
theorem theorem_2_14_3 (φ : Fml) :
    M.extend h hs ⊨ δ φ ↔ (M.extend h hs).Sat (extendIdeal h hs) φ := by
  refine (good_extend h hs φ).trans ?_
  unfold Sat; rw [den_extend]; exact den_mem_idealWorld.symm

/-- **Theorem 2.14(2) (Ideal-World Extension)** [thm:ideal-extension], first part. -/
theorem theorem_2_14_2 (φ : Fml) (w : M.W) :
    (M.extend h hs).Sat (extendWorld h hs w) φ ↔ M.Sat w φ := by
  unfold Sat; rw [den_extend]; rfl

/-- **Theorem 2.14(2) (Ideal-World Extension)** [thm:ideal-extension], second part. -/
theorem theorem_2_14_2' (φ : Fml) : M.extend h hs ⊨ φ ↔ M ⊨ φ := by
  constructor
  · exact fun hv w => (theorem_2_14_2 h hs φ w).1 (hv _)
  · rintro hv ⟨w, hw⟩
    rcases Set.mem_insert_iff.1 hw with rfl | hw
    · exact (theorem_2_14_3 h hs φ).1 ((good_extend h hs φ).2 (h.good_of_valid hv))
    · exact (theorem_2_14_2 h hs φ ⟨w, hw⟩).2 (hv _)

/-- **Theorem 2.14(1) (Ideal-World Extension)** [thm:ideal-extension]: the model `M*` satisfies (DN),
Necessity Implies Goodness and Distribution. -/
theorem theorem_2_14_1 : (M.extend h hs).HasIdeal where
  dn := fun φ => by rw [val_extend, val_extend, h.dn]
  nig := fun φ hφ => (good_extend h hs φ).2 (h.nig φ ((theorem_2_14_2' h hs _).1 hφ))
  dist := distribution_iff.2 fun φ ψ => by
    rw [good_extend, good_extend, good_extend, h.good_or]

/-- Section 2.5: the ideal-world extension preserves (MV). -/
theorem extend_mv (hMV : M.MV) : (M.extend h hs).MV := fun φ ψ himp => by
  rw [val_extend, val_extend]
  exact hMV φ ψ ((theorem_2_14_2' h hs _).1 himp)

/-- So the extension of an intended model is intended. -/
theorem extend_intended (hM : M.Intended) (hs : M.Expressive) :
    (M.extend hM.hasIdeal hs).Intended := by
  refine intended_iff.2 ⟨(theorem_2_14_1 _ hs).nig, (theorem_2_14_1 _ hs).dist,
    extend_mv _ hs hM.mv, ?_⟩
  obtain ⟨⟨w₁, h₁⟩, w₂, h₂⟩ := hM.wit
  exact ⟨⟨_, (theorem_2_14_2 _ hs _ w₁).2 h₁⟩, ⟨extendWorld _ hs w₂,
    fun h' => h₂ ((theorem_2_14_2 _ hs _ w₂).1 h')⟩⟩

end Extend

/-- After Theorem 2.14: if `W_M` already contains every subset of `P_M` that satisfies the
conditions on worlds relative to `W_M`, then `w* ∈ W_M`, and the ideal is realized in `M`. -/
theorem ideal_realized_of_all_worlds (h : M.HasIdeal) (hs : M.Expressive)
    (hall : ∀ w : Set M.Prp, (∀ p, M.neg p ∈ w ↔ p ∉ w) → (∀ p q, M.or p q ∈ w ↔ p ∈ w ∨ q ∈ w) →
      (∀ p, M.nec p ∈ w ↔ ∀ w' ∈ M.W, p ∈ w') → (∀ p, M.good p ∈ w ↔ M.A (M.neg p) < M.A p) →
      (∀ p, M.evil p ∈ w ↔ M.A p < M.A (M.neg p)) →
      (∀ p, M.neut p ∈ w ↔ M.A p = M.A (M.neg p)) → w ∈ M.W) :
    ∃ hw : M.idealWorld ∈ M.W, M.IdealAt ⟨M.idealWorld, hw⟩ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := idealWorld_conditions h hs
  exact ⟨hall _ h₁ h₂ h₃ h₄ h₅ h₆, fun φ => den_mem_idealWorld.symm⟩

/-! ### Restriction to the expressed propositions (text after Theorem 2.14) -/

variable (M) in
/-- The restriction of `M` to the propositions that formulas express. -/
def restrict : Model.{u} V where
  Prp := Set.range M.den
  neg p := ⟨M.neg p.1, by obtain ⟨_, φ, rfl⟩ := p; exact ⟨∼φ, rfl⟩⟩
  or p q := ⟨M.or p.1 q.1, by
    obtain ⟨_, φ, rfl⟩ := p; obtain ⟨_, ψ, rfl⟩ := q; exact ⟨φ ⋎ ψ, rfl⟩⟩
  nec p := ⟨M.nec p.1, by obtain ⟨_, φ, rfl⟩ := p; exact ⟨□φ, rfl⟩⟩
  good p := ⟨M.good p.1, by obtain ⟨_, φ, rfl⟩ := p; exact ⟨δ φ, rfl⟩⟩
  evil p := ⟨M.evil p.1, by obtain ⟨_, φ, rfl⟩ := p; exact ⟨ε φ, rfl⟩⟩
  neut p := ⟨M.neut p.1, by obtain ⟨_, φ, rfl⟩ := p; exact ⟨η φ, rfl⟩⟩
  I n := ⟨M.I n, .var n, rfl⟩
  Iwit := ⟨M.Iwit, 𝔤, rfl⟩
  A p := M.A p.1
  W := (fun w => {p : Set.range M.den | p.1 ∈ w}) '' M.W
  nonempty := M.nonempty.image _
  neg_mem := by rintro _ ⟨w, hw, rfl⟩ p; exact M.neg_mem w hw p.1
  or_mem := by rintro _ ⟨w, hw, rfl⟩ p q; exact M.or_mem w hw p.1 q.1
  nec_mem := by
    rintro _ ⟨w, hw, rfl⟩ p
    refine (M.nec_mem w hw p.1).trans ⟨?_, fun h w' hw' => h _ ⟨w', hw', rfl⟩⟩
    rintro h _ ⟨w', hw', rfl⟩; exact h w' hw'
  good_mem := by rintro _ ⟨w, hw, rfl⟩ p; exact M.good_mem w hw p.1
  evil_mem := by rintro _ ⟨w, hw, rfl⟩ p; exact M.evil_mem w hw p.1
  neut_mem := by rintro _ ⟨w, hw, rfl⟩ p; exact M.neut_mem w hw p.1

theorem den_restrict (φ : Fml) : (M.restrict.den φ : Set.range M.den).1 = M.den φ := by
  induction φ with
  | var n => rfl
  | wit => rfl
  | neg φ ih => exact congrArg M.neg ih
  | or φ ψ ih₁ ih₂ => exact congrArg₂ M.or ih₁ ih₂
  | box φ ih => exact congrArg M.nec ih
  | good φ ih => exact congrArg M.good ih
  | evil φ ih => exact congrArg M.evil ih
  | neut φ ih => exact congrArg M.neut ih

theorem val_restrict (φ : Fml) : M.restrict.val φ = M.val φ := congrArg M.A (den_restrict φ)

/-- The world of the restriction that corresponds to a world of `M`. -/
def restrictWorld (w : M.W) : M.restrict.W := ⟨_, w.1, w.2, rfl⟩

/-- Text after Theorem 2.14: the hypothesis that every proposition is expressible costs nothing.  In the
restriction of `M` to its expressible propositions every proposition is expressible, and its worlds satisfy
the same formulas as the corresponding worlds of `M`. -/
theorem restrict_equivalent : M.restrict.Expressive ∧ Function.Surjective (restrictWorld (M := M)) ∧
    ∀ (φ : Fml) (w : M.W), M.restrict.Sat (restrictWorld w) φ ↔ M.Sat w φ := by
  refine ⟨?_, ?_, fun φ w => ?_⟩
  · rintro ⟨_, φ, rfl⟩
    exact ⟨φ, Subtype.ext (den_restrict φ)⟩
  · rintro ⟨_, w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  · change (M.restrict.den φ : Set.range M.den).1 ∈ w.1 ↔ _
    rw [den_restrict]; rfl

theorem valid_restrict (φ : Fml) : M.restrict ⊨ φ ↔ M ⊨ φ := by
  obtain ⟨-, hs, he⟩ := restrict_equivalent (M := M)
  refine ⟨fun h w => (he φ w).1 (h _), fun h w => ?_⟩
  obtain ⟨w, rfl⟩ := hs w
  exact (he φ w).2 (h w)

theorem restrict_hasIdeal (h : M.HasIdeal) : M.restrict.HasIdeal where
  dn := fun φ => by rw [val_restrict, val_restrict, h.dn]
  nig := fun φ hφ => by
    rw [good_iff, val_restrict, val_restrict, ← good_iff]
    exact h.nig φ ((valid_restrict _).1 hφ)
  dist := distribution_iff.2 fun φ ψ => by
    simp only [good_iff, val_restrict]
    simpa only [good_iff] using h.good_or (φ := φ) (ψ := ψ)

/-- (MV) passes to the restriction, so the restriction of an intended model is intended. -/
theorem restrict_intended (h : M.Intended) : M.restrict.Intended := by
  refine intended_iff.2 ⟨(restrict_hasIdeal h.hasIdeal).nig, (restrict_hasIdeal h.hasIdeal).dist,
    fun φ ψ himp => ?_, ?_⟩
  · rw [val_restrict, val_restrict]; exact h.mv φ ψ ((valid_restrict _).1 himp)
  · obtain ⟨-, -, he⟩ := restrict_equivalent (M := M)
    obtain ⟨⟨w₁, h₁⟩, w₂, h₂⟩ := h.wit
    exact ⟨⟨_, (he _ w₁).2 h₁⟩, _, fun h' => h₂ ((he _ w₂).1 h')⟩

/-! ### Remark 2.19: revaluation with two values -/

section Revalue

variable {V' : Type v'} [LinearOrder V'] {lo hi : V'}

variable (M) in
open Classical in
/-- Remark 2.19: the model that gives the value `hi` to every good proposition of `M` and `lo` to
every other one.  The operations and worlds are those of `M`. -/
noncomputable def revalue (h : M.HasIdeal) (hs : M.Expressive) (hlt : lo < hi) :
    Model.{u} V' where
  toFrame := M.toFrame
  good := M.good
  evil := M.evil
  neut := M.neut
  I := M.I
  Iwit := M.Iwit
  A p := if M.A (M.neg p) < M.A p then hi else lo
  good_mem := fun w hw p => by
    refine (M.good_mem w hw p).trans ?_
    obtain ⟨φ, rfl⟩ := hs p
    have := h.good_neg (φ := φ)
    rw [good_iff, good_iff] at this
    change M.val (∼φ) < M.val φ ↔
      (if M.val (∼(∼φ)) < M.val (∼φ) then hi else lo) < if M.val (∼φ) < M.val φ then hi else lo
    by_cases hg : M.val (∼φ) < M.val φ <;> simp [this, hg, hlt, hlt.le]
  evil_mem := fun w hw p => by
    refine (M.evil_mem w hw p).trans ?_
    obtain ⟨φ, rfl⟩ := hs p
    have h₁ := h.good_neg (φ := φ)
    have h₂ := h.evil_iff_not_good (φ := φ)
    rw [good_iff, good_iff] at h₁
    rw [good_iff, evil_iff] at h₂
    change M.val φ < M.val (∼φ) ↔
      (if M.val (∼φ) < M.val φ then hi else lo) < if M.val (∼(∼φ)) < M.val (∼φ) then hi else lo
    rw [h₂]
    by_cases hg : M.val (∼φ) < M.val φ <;> simp [h₁, hg, hlt, hlt.le]
  neut_mem := fun w hw p => by
    refine (M.neut_mem w hw p).trans ?_
    obtain ⟨φ, rfl⟩ := hs p
    have h₁ := h.good_neg (φ := φ)
    have h₂ := h.not_neutral (φ := φ)
    rw [good_iff, good_iff] at h₁
    rw [neutral_iff] at h₂
    change M.val φ = M.val (∼φ) ↔
      (if M.val (∼φ) < M.val φ then hi else lo) = if M.val (∼(∼φ)) < M.val (∼φ) then hi else lo
    by_cases hg : M.val (∼φ) < M.val φ <;> simp [h₁, h₂, hg, hlt.ne, hlt.ne']

/-- **Remark 2.19** [rem:monotonicity], "The rest of (MV) makes no difference to any formula": after
the revaluation every formula expresses the same proposition and holds at the same worlds, every
formula keeps its status, and (MV) holds. -/
theorem remark_2_19_revaluation (h : M.HasIdeal) (hs : M.Expressive) (hlt : lo < hi) :
    (∀ φ, (M.revalue h hs hlt).den φ = M.den φ) ∧
      (∀ φ (w : M.W), (M.revalue h hs hlt).Sat w φ ↔ M.Sat w φ) ∧
      (∀ φ, (M.revalue h hs hlt).Good φ ↔ M.Good φ) ∧ (M.revalue h hs hlt).MV := by
  have hden : ∀ φ, (M.revalue h hs hlt).den φ = M.den φ := fun φ => by
    induction φ with
    | var n => rfl
    | wit => rfl
    | neg φ ih => exact congrArg M.neg ih
    | or φ ψ ih₁ ih₂ => exact congrArg₂ M.or ih₁ ih₂
    | box φ ih => exact congrArg M.nec ih
    | good φ ih => exact congrArg M.good ih
    | evil φ ih => exact congrArg M.evil ih
    | neut φ ih => exact congrArg M.neut ih
  have hsat : ∀ φ (w : M.W), (M.revalue h hs hlt).Sat w φ ↔ M.Sat w φ := fun φ w => by
    unfold Sat; rw [hden]; exact Iff.rfl
  have hgood : ∀ φ, (M.revalue h hs hlt).Good φ ↔ M.Good φ := fun φ =>
    forall_congr' fun w => hsat (δ φ) w
  refine ⟨hden, hsat, hgood, fun φ ψ himp => ?_⟩
  classical
  have hval : ∀ χ, (M.revalue h hs hlt).val χ = if M.Good χ then hi else lo := fun χ => by
    change (if M.A (M.neg ((M.revalue h hs hlt).den χ)) < M.A ((M.revalue h hs hlt).den χ)
      then hi else lo) = _
    rw [hden]
    by_cases hg : M.Good χ
    · rw [ite_eq_left hg]; exact ite_eq_left (good_iff.1 hg)
    · rw [ite_eq_right hg]; exact ite_eq_right (mt good_iff.2 hg)
  rw [hval, hval]
  by_cases hφ : M.Good φ
  · have hψ : M.Good ψ := theorem_2_12_2 h hφ fun w => (hsat _ w).1 (himp w)
    simp [hφ, hψ]
  · by_cases hψ : M.Good ψ <;> simp [hφ, hψ, hlt.le]

end Revalue

/-! ### Remark 2.19: without (MV) one good necessary truth need not make all of them good -/

/-- Remark 2.19: by Non-Degeneracy, (DN) and Distribution some necessary truth is good. -/
theorem some_necessary_truth_good (hDN : M.DN) (hn : M.NonDegeneracy) (hD : M.Distribution) :
    ∃ φ, M ⊨ □φ ∧ M.Good φ := by
  obtain ⟨φ, hφ⟩ := hn
  have hg : M.Good φ ∨ M.Good (∼φ) := by
    rcases trichotomy (M := M) φ with h | h | h
    · exact Or.inl h
    · exact Or.inr (hDN.evil_iff_good_neg.1 h)
    · exact absurd (neutral_iff.1 h) hφ
  exact ⟨φ ⋎ ∼φ, valid_box.2 fun w => by rw [sat_or, sat_neg]; exact em _,
    (distribution_iff.1 hD _ _).2 hg⟩

/-- Remark 2.19, last sentence: if formulas that hold at the same worlds of `M` have the same status,
then one good necessary truth makes all of them good. -/
theorem all_necessary_truths_good (hext : ∀ φ ψ, (∀ w, M.Sat w φ ↔ M.Sat w ψ) →
    (M.Good φ ↔ M.Good ψ)) (h : ∃ φ, M ⊨ □φ ∧ M.Good φ) : M.NecImpGood := by
  obtain ⟨φ, hφ, hg⟩ := h
  exact fun ψ hψ => (hext φ ψ fun w => iff_of_true (valid_box.1 hφ w) (valid_box.1 hψ w)).1 hg

end Model

/-! ### The pair model of Remark 2.19 -/

section PairModel

variable {W : Type u} [Nonempty W]

open Classical in
/-- The value `(W, hi)` or `(∅, lo)` of the operations of the pair model. -/
noncomputable def pairTest (P : Prop) : Set W × Fin 3 := if P then (Set.univ, 2) else (∅, 0)

theorem mem_pairTest {P : Prop} (w : W) : w ∈ (pairTest (W := W) P).1 ↔ P := by
  by_cases h : P <;> simp [pairTest, h]

/-- The *pair model* of Remark 2.19: the propositions are the pairs `(W₁, v)` with
`v ∈ {lo, mid, hi}`, here `Fin 3 = {0, 1, 2}`; `(W₁, v)` has the value `v` and belongs to the worlds
that correspond to the members of `W₁`.  Negation takes complements and exchanges `lo` and `hi`,
disjunction takes unions and the greater value. -/
noncomputable def pairModel (I : ℕ → Set W × Fin 3) (g : Set W × Fin 3) : Model.{u} (Fin 3) where
  Prp := Set W × Fin 3
  neg p := (p.1ᶜ, Fin.rev p.2)
  or p q := (p.1 ∪ q.1, max p.2 q.2)
  nec p := pairTest (p.1 = Set.univ)
  good p := pairTest (Fin.rev p.2 < p.2)
  evil p := pairTest (p.2 < Fin.rev p.2)
  neut p := pairTest (p.2 = Fin.rev p.2)
  I := I
  Iwit := g
  A p := p.2
  W := Set.range fun w : W => {p : Set W × Fin 3 | w ∈ p.1}
  nonempty := Set.range_nonempty _
  neg_mem := by rintro _ ⟨w, rfl⟩ p; rfl
  or_mem := by rintro _ ⟨w, rfl⟩ p q; rfl
  nec_mem := by
    rintro _ ⟨w, rfl⟩ p
    refine (mem_pairTest w).trans ?_
    simp [Set.eq_univ_iff_forall]
  good_mem := by rintro _ ⟨w, rfl⟩ p; exact mem_pairTest w
  evil_mem := by rintro _ ⟨w, rfl⟩ p; exact mem_pairTest w
  neut_mem := by rintro _ ⟨w, rfl⟩ p; exact mem_pairTest w

/-- **Remark 2.19** [rem:monotonicity], the pair model.  Let `𝔤` and `p` (variable 0) express
`({w₁}, hi)`, and let all other variables express `({w₁}, mid)`, where `w₁` is one of at least two
worlds.  Then (DN), Distribution, Non-Degeneracy and No Necessary Evil hold and `𝔤` is contingent;
`p ∨ ¬p` is good and `q ∨ ¬q` (variable 1) is neutral, although both hold at every world.  So Common
Conditions and Necessity Implies Goodness fail. -/
theorem remark_2_19_pairModel (w₁ w₂ : W) (hne : w₂ ≠ w₁) :
    let M := pairModel (fun n => ({w₁}, if n = 0 then 2 else 1)) (({w₁} : Set W), 2)
    M.DN ∧ M.Distribution ∧ M.NonDegeneracy ∧ M.NoNecessaryEvil ∧ M.WitContingent ∧
      (M ⊨ □(Fml.var 0 ⋎ ∼(Fml.var 0)) ∧ M.Good (Fml.var 0 ⋎ ∼(Fml.var 0))) ∧
      (M ⊨ □(Fml.var 1 ⋎ ∼(Fml.var 1)) ∧ M.Neutral (Fml.var 1 ⋎ ∼(Fml.var 1))) ∧
      ¬ M.CommonConditions ∧ ¬ M.NecImpGood := by
  intro M
  have hem : ∀ φ, M ⊨ □(φ ⋎ ∼φ) := fun φ => Model.valid_box.2 fun w => by
    rw [Model.sat_or, Model.sat_neg]; exact em _
  have hDN : M.DN := fun φ => Fin.rev_rev _
  have hdist : ∀ v u : Fin 3,
      Fin.rev (max v u) < max v u ↔ Fin.rev v < v ∨ Fin.rev u < u := by decide
  have hD : M.Distribution := Model.distribution_iff.2 fun φ ψ => by
    rw [Model.good_iff, Model.good_iff, Model.good_iff]
    exact hdist (M.den φ).2 (M.den ψ).2
  have g₀ : M.Good (.var 0) := Model.good_iff.2 (show Fin.rev (2 : Fin 3) < 2 by decide)
  have hn : M.NonDegeneracy := ⟨.var 0, (Model.good_iff.1 g₀).ne'⟩
  have n₁ : M.Neutral (.var 1 ⋎ ∼(.var 1)) := Model.neutral_iff.2
    (show max (1 : Fin 3) (Fin.rev 1) = Fin.rev (max 1 (Fin.rev 1)) by decide)
  have nN : ¬ M.NecImpGood := fun h => (Model.status_exclusive _).2.1 ⟨h _ (hem (.var 1)), n₁⟩
  -- by induction, formulas that hold at `w₁` have the value `mid` or `hi`, the others `mid` or `lo`
  have key : ∀ φ, (w₁ ∈ (M.den φ).1 → 1 ≤ (M.den φ).2) ∧ (w₁ ∉ (M.den φ).1 → (M.den φ).2 ≤ 1) := by
    have htest : ∀ P : Prop, (w₁ ∈ (pairTest (W := W) P).1 → 1 ≤ (pairTest (W := W) P).2) ∧
        (w₁ ∉ (pairTest (W := W) P).1 → (pairTest (W := W) P).2 ≤ 1) := fun P => by
      by_cases h : P <;> simp [pairTest, h]
    intro φ
    induction φ with
    | var n =>
      refine ⟨fun _ => ?_, fun h => absurd (Set.mem_singleton w₁) h⟩
      change 1 ≤ (if n = 0 then (2 : Fin 3) else 1)
      split <;> decide
    | wit => exact ⟨fun _ => (by decide : (1 : Fin 3) ≤ 2), fun h => absurd (Set.mem_singleton w₁) h⟩
    | neg φ ih =>
      have hrev : ∀ v : Fin 3, (v ≤ 1 → 1 ≤ Fin.rev v) ∧ (1 ≤ v → Fin.rev v ≤ 1) := by decide
      exact ⟨fun h => (hrev _).1 (ih.2 h), fun h => (hrev _).2 (ih.1 (not_not.1 h))⟩
    | or φ ψ ih₁ ih₂ =>
      refine ⟨?_, fun h => ?_⟩
      · rintro (h | h)
        · exact (ih₁.1 h).trans (le_max_left _ _)
        · exact (ih₂.1 h).trans (le_max_right _ _)
      · have h' : w₁ ∉ (M.den φ).1 ∧ w₁ ∉ (M.den ψ).1 :=
          ⟨fun h₁ => h (Or.inl h₁), fun h₁ => h (Or.inr h₁)⟩
        exact max_le (ih₁.2 h'.1) (ih₂.2 h'.2)
    | box φ _ | good φ _ | evil φ _ | neut φ _ => exact htest _
  have hE : M.NoNecessaryEvil := fun φ hφ => by
    have hw : w₁ ∈ (M.den φ).1 := Model.valid_box.1 hφ ⟨_, w₁, rfl⟩
    have : ∀ v : Fin 3, 1 ≤ v → Fin.rev v ≤ v := by decide
    exact this _ ((key φ).1 hw)
  refine ⟨hDN, hD, hn, hE, ⟨⟨⟨_, w₁, rfl⟩, Set.mem_singleton w₁⟩, ⟨_, w₂, rfl⟩, hne⟩,
    ⟨hem _, (Model.distribution_iff.1 hD _ _).2 (Or.inl g₀)⟩, ⟨hem _, n₁⟩, fun hC => ?_, nN⟩
  exact nN (Model.necImpGood_of_principles hn hC hE)

end PairModel

/-! ### The infinite model of Remark 2.13 -/

section Cofinite

variable {V : Type v} [LinearOrder V] {lo hi : V}

/-- The finite and the cofinite sets of natural numbers. -/
abbrev FinCof : Type := {S : Set ℕ // S.Finite ∨ Sᶜ.Finite}

/-- `ℕ` or `∅`, as a member of `FinCof`. -/
def FinCof.test (P : Prop) : FinCof := ⟨{_n | P}, by
  by_cases h : P
  · right; simp [h]
  · left; simp [h]⟩

theorem finite_xor_compl_finite (S : FinCof) : S.1ᶜ.Finite ↔ ¬ S.1.Finite := by
  refine ⟨fun h h' => ?_, fun h => S.2.resolve_left h⟩
  exact Set.infinite_univ (by rw [← Set.union_compl_self S.1]; exact h'.union h)

open Classical in
/-- The infinite model of Remark 2.13: `P_M` consists of the finite and cofinite subsets of `ℕ`, the
worlds are the natural numbers, and `A(S) = hi` if `S` is cofinite and `lo` otherwise. -/
noncomputable def cofiniteModel (lo hi : V) (I : ℕ → FinCof) (g : FinCof) : Model.{0} V where
  Prp := FinCof
  neg S := ⟨S.1ᶜ, by rw [compl_compl]; exact S.2.symm⟩
  or S T := ⟨S.1 ∪ T.1, by
    rcases S.2 with hS | hS
    · rcases T.2 with hT | hT
      · exact Or.inl (hS.union hT)
      · exact Or.inr (hT.subset (by simp))
    · exact Or.inr (hS.subset (by simp))⟩
  nec S := .test (S.1 = Set.univ)
  good S := .test ((if S.1ᶜᶜ.Finite then hi else lo) < if S.1ᶜ.Finite then hi else lo)
  evil S := .test ((if S.1ᶜ.Finite then hi else lo) < if S.1ᶜᶜ.Finite then hi else lo)
  neut S := .test ((if S.1ᶜ.Finite then hi else lo) = if S.1ᶜᶜ.Finite then hi else lo)
  I := I
  Iwit := g
  A S := if S.1ᶜ.Finite then hi else lo
  W := Set.range fun n : ℕ => {S : FinCof | n ∈ S.1}
  nonempty := Set.range_nonempty _
  neg_mem := by rintro _ ⟨n, rfl⟩ S; rfl
  or_mem := by rintro _ ⟨n, rfl⟩ S T; rfl
  nec_mem := by
    rintro _ ⟨n, rfl⟩ S
    simp [FinCof.test, Set.eq_univ_iff_forall]
  good_mem := by rintro _ ⟨n, rfl⟩ S; rfl
  evil_mem := by rintro _ ⟨n, rfl⟩ S; rfl
  neut_mem := by rintro _ ⟨n, rfl⟩ S; rfl

open Classical in
theorem cofinite_lt_iff (h : lo < hi) (I : ℕ → FinCof) (g : FinCof)
    (S : (cofiniteModel lo hi I g).Prp) :
    S ∈ (cofiniteModel lo hi I g).idealWorld ↔ (S : FinCof).1ᶜ.Finite := by
  have h₁ := finite_xor_compl_finite S
  change (if (S : FinCof).1ᶜᶜ.Finite then hi else lo) < (if (S : FinCof).1ᶜ.Finite then hi else lo) ↔ _
  rw [compl_compl]
  by_cases hS : (S : FinCof).1.Finite <;> simp [h₁, hS, h, h.le]

open Classical in
/-- **Remark 2.13** [rem:ideal], infinite model: (DN), Necessity Implies Goodness and Distribution
hold for every interpretation; the ideal, which consists exactly of the cofinite sets, is not a world
of the model. -/
theorem remark_2_13_infinite (h : lo < hi) (I : ℕ → FinCof) (g : FinCof) :
    let M := cofiniteModel lo hi I g
    M.HasIdeal ∧ (∀ S, S ∈ M.idealWorld ↔ (S : FinCof).1ᶜ.Finite) ∧ M.idealWorld ∉ M.W := by
  intro M
  have hg : ∀ φ, M.Good φ ↔ (M.den φ : FinCof).1ᶜ.Finite := fun φ =>
    Model.den_mem_idealWorld.symm.trans (cofinite_lt_iff h I g _)
  refine ⟨⟨fun φ => ?_, fun φ hφ => ?_, Model.distribution_iff.2 fun φ ψ => ?_⟩,
    cofinite_lt_iff h I g, ?_⟩
  · change (if (M.den φ : FinCof).1ᶜᶜᶜ.Finite then hi else lo) =
      if (M.den φ : FinCof).1ᶜ.Finite then hi else lo
    rw [compl_compl]
  · rw [hg]
    have : (M.den φ : FinCof).1 = Set.univ :=
      Set.eq_univ_of_forall fun n => Model.valid_box.1 hφ ⟨_, n, rfl⟩
    rw [this]; simp
  · rw [hg, hg, hg]
    change ((M.den φ : FinCof).1 ∪ (M.den ψ : FinCof).1)ᶜ.Finite ↔ _
    constructor
    · intro hf
      by_contra hne
      push Not at hne
      have h₁ : (M.den φ : FinCof).1.Finite := (M.den φ).2.resolve_right hne.1
      have h₂ : (M.den ψ : FinCof).1.Finite := (M.den ψ).2.resolve_right hne.2
      exact Set.infinite_univ (by
        rw [← Set.union_compl_self ((M.den φ : FinCof).1 ∪ (M.den ψ : FinCof).1)]
        exact (h₁.union h₂).union hf)
    · rintro (hf | hf) <;> exact hf.subset (by simp)
  · rintro ⟨n, hn⟩
    -- the complement of `{n}` is cofinite and does not contain `n`
    let S : FinCof := ⟨{n}ᶜ, Or.inr (by simp)⟩
    have h₁ : S ∈ M.idealWorld := (cofinite_lt_iff h I g S).2 (by simp [S])
    rw [← hn] at h₁
    exact h₁ rfl

/-- The same at the level of formulas: if the variable `n` expresses `ℕ ∖ {n}`, no world satisfies
exactly the good formulas. -/
theorem remark_2_13_infinite_formulas (h : lo < hi) (I : ℕ → FinCof) (g : FinCof)
    (hI : ∀ n, (I n).1 = {n}ᶜ) : ¬ ∃ w₀, (cofiniteModel lo hi I g).IdealAt w₀ := by
  rintro ⟨⟨_, n, rfl⟩, hw⟩
  have h₁ : (cofiniteModel lo hi I g).Good (.var n) :=
    Model.den_mem_idealWorld.1 ((cofinite_lt_iff h I g _).2 (by
      change ((I n).1)ᶜ.Finite; rw [hI]; simp))
  have h₂ : n ∈ (I n).1 := (hw _).1 h₁
  rw [hI] at h₂
  exact h₂ rfl

/-- If the variable `n` expresses `{n}`, every proposition of the infinite model is expressed by a
formula, so that Theorem 2.14 applies to it. -/
theorem cofiniteModel_expressive (I : ℕ → FinCof) (g : FinCof) (hI : ∀ n, (I n).1 = {n}) :
    (cofiniteModel lo hi I g).Expressive := by
  have hfin : ∀ S : Set ℕ, S.Finite →
      ∃ φ, ((cofiniteModel lo hi I g).den φ : FinCof).1 = S := fun S hS => by
    induction S, hS using Set.Finite.induction_on with
    | empty =>
      refine ⟨⊥', ?_⟩
      change ((I 0).1 ∪ (I 0).1ᶜ)ᶜ = ∅
      rw [Set.union_compl_self, Set.compl_univ]
    | @insert n S _ _ ih =>
      obtain ⟨φ, hφ⟩ := ih
      refine ⟨.var n ⋎ φ, ?_⟩
      change (I n).1 ∪ ((cofiniteModel lo hi I g).den φ : FinCof).1 = _
      rw [hI, hφ]; rfl
  rintro ⟨S, hS⟩
  rcases hS with hS | hS
  · obtain ⟨φ, hφ⟩ := hfin S hS
    exact ⟨φ, Subtype.ext hφ⟩
  · obtain ⟨φ, hφ⟩ := hfin Sᶜ hS
    refine ⟨∼φ, Subtype.ext ?_⟩
    change ((cofiniteModel lo hi I g).den φ : FinCof).1ᶜ = S
    rw [hφ, compl_compl]

end Cofinite

end AL
