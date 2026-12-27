import AxiologicalLogic.Choice
import Mathlib.Basic.Countable.Defs

/-!
# Choice making (Section 5.5.7)

Definition 5.21, Theorem 5.22 (Platonic Conditionals), the equivalence with the model `M_B`, the product
construction, iterated choices, the choice making that a best-realization model induces, and the limits
of the theorem.

`W` and `ι` are given by a designation structure `D₀` whose designated world plays no role: the
structures `(W, ι, w)` are `D₀.move w`, and descriptive formulas have the same truth set in all of them
(`Designation.truthSet_move`).
-/

namespace AL

universe u v w

/-! ### The model determined by a frame and a value assignment -/

section WithValues

variable (F : Frame.{u}) {V : Type v} [LinearOrder V]

open Classical in
/-- The model with the propositions and worlds of `F`, the value assignment `A`, and the operations
`good`, `evil`, `neut` that `A` determines: their values belong to every world or to none. -/
noncomputable def Frame.withValues (A : F.Prp → V) (I : ℕ → F.Prp) (g : F.Prp) : Model.{u} V where
  toFrame := F
  good p := if A (F.neg p) < A p then F.or p (F.neg p) else F.neg (F.or p (F.neg p))
  evil p := if A p < A (F.neg p) then F.or p (F.neg p) else F.neg (F.or p (F.neg p))
  neut p := if A p = A (F.neg p) then F.or p (F.neg p) else F.neg (F.or p (F.neg p))
  I := I
  Iwit := g
  A := A
  good_mem w hw p := by
    have h := Frame.necessary_or_neg p w hw
    by_cases hp : A (F.neg p) < A p <;> simp [hp, h, F.neg_mem w hw (F.or p (F.neg p))]
  evil_mem w hw p := by
    have h := Frame.necessary_or_neg p w hw
    by_cases hp : A p < A (F.neg p) <;> simp [hp, h, F.neg_mem w hw (F.or p (F.neg p))]
  neut_mem w hw p := by
    have h := Frame.necessary_or_neg p w hw
    by_cases hp : A p = A (F.neg p) <;> simp [hp, h, F.neg_mem w hw (F.or p (F.neg p))]

end WithValues

section ChoiceMaking

variable {W : Type u} {J : Type w} {V : Type v} [LinearOrder V] {lo hi : V} {O : Type*}

/-- *Choice formulas* (Section 5.5.7): descriptive formulas such that exactly one of them holds at each
world and each of them holds at some world.  That there are at least two is the hypothesis
`Nontrivial J` where it is used. -/
structure ChoiceFormulas (D₀ : Designation W) (c : J → Fml) : Prop where
  descriptive : ∀ i, (c i).Descriptive
  exactly_one : ∀ w, ∃! i, w ∈ D₀.truthSet (c i)
  possible : ∀ i, ∃ w, w ∈ D₀.truthSet (c i)

/-- **Definition 5.21 (Choice Making)** [def:choice-making]: it assigns to each `i` the designation
structure `D i = (W, ι, w*_i)` such that `c i` holds at `w*_i`. -/
structure ChoiceMaking (D₀ : Designation W) (c : J → Fml) where
  formulas : ChoiceFormulas D₀ c
  star : J → W
  star_mem : ∀ i, star i ∈ D₀.truthSet (c i)

/-- The propositions and worlds that all models `M_{D i}` share. -/
noncomputable def desFrame (D₀ : Designation W) (hlt : lo < hi) (p : Set W ≃ O) : Frame :=
  (D₀.model lo hi hlt p).toFrame

/-- The range of the value assignments of the models `M_{D i}`, for designated worlds `s i`. -/
noncomputable def desRange (D₀ : Designation W) (hlt : lo < hi) (p : Set W ≃ O) (s : J → W) :
    J → (desFrame D₀ hlt p).Prp → V := fun i => ((D₀.move (s i)).model lo hi hlt p).A

/-- "The models `M_{D i}` have the same propositions and the same worlds, and a descriptive formula
expresses the same proposition in all of them." -/
theorem same_proposition (D₀ : Designation W) (hlt : lo < hi) (p : Set W ≃ O) (w : W) :
    ((D₀.move w).model lo hi hlt p).toFrame = desFrame D₀ hlt p ∧
      ∀ φ : Fml, φ.Descriptive →
        ((D₀.move w).model lo hi hlt p).den φ = p (D₀.truthSet φ) :=
  ⟨rfl, fun φ hφ => by rw [lemma_4_10_2, D₀.truthSet_move w hφ]⟩

/-- A descriptive formula is a necessitarian good if the proposition that it expresses is one in the
range of the `A i`. -/
def NecGoodFml (D₀ : Designation W) (hlt : lo < hi) (p : Set W ≃ O) (s : J → W) (φ : Fml) : Prop :=
  NecessitarianGood (desRange D₀ hlt p s) (p (D₀.truthSet φ))

/-- A descriptive formula is a possible good if the proposition that it expresses is one in the range of
the `A i`. -/
def PossGoodFml (D₀ : Designation W) (hlt : lo < hi) (p : Set W ≃ O) (s : J → W) (φ : Fml) : Prop :=
  PossibleGood (desRange D₀ hlt p s) (p (D₀.truthSet φ))

theorem goodOn_desRange (D₀ : Designation W) (hlt : lo < hi) (p : Set W ≃ O) (s : J → W) (i : J)
    (S : Set W) : (desFrame D₀ hlt p).GoodOn (desRange D₀ hlt p s i) (p S) ↔ s i ∈ S := by
  classical
  change (if s i ∈ p.symm (p (p.symm (p S))ᶜ) then hi else lo) <
    (if s i ∈ p.symm (p S) then hi else lo) ↔ _
  rw [p.symm_apply_apply, p.symm_apply_apply]
  by_cases h : s i ∈ S <;> simp [h, hlt, hlt.le]

/-- By Lemma 4.10(2), a descriptive formula is a necessitarian good iff it holds at all designated
worlds. -/
theorem necGood_iff (D₀ : Designation W) (hlt : lo < hi) (p : Set W ≃ O) (s : J → W) (φ : Fml) :
    NecGoodFml D₀ hlt p s φ ↔ ∀ i, s i ∈ D₀.truthSet φ :=
  forall_congr' fun i => goodOn_desRange D₀ hlt p s i _

theorem possGood_iff (D₀ : Designation W) (hlt : lo < hi) (p : Set W ≃ O) (s : J → W) (φ : Fml) :
    PossGoodFml D₀ hlt p s φ ↔ ∃ i, s i ∈ D₀.truthSet φ :=
  exists_congr fun i => goodOn_desRange D₀ hlt p s i _

/-- The range satisfies the assumption of Section 5.5.2, (MV) for all propositions. -/
theorem desRange_mv (D₀ : Designation W) (hlt : lo < hi) (p : Set W ≃ O) (s : J → W) (i : J) :
    (desFrame D₀ hlt p).PMV (desRange D₀ hlt p s i) := fun o o' hf => by
  classical
  change (if s i ∈ p.symm o then hi else lo) ≤ if s i ∈ p.symm o' then hi else lo
  by_cases ho : s i ∈ p.symm o
  · have ho' : s i ∈ p.symm o' := hf _ ⟨s i, rfl⟩ ho
    simp [ho, ho']
  · by_cases ho' : s i ∈ p.symm o' <;> simp [ho, ho', hlt.le]

theorem mem_imp_iff (D₀ : Designation W) (φ ψ : Fml) (w : W) :
    w ∈ D₀.truthSet (φ ➝ ψ) ↔ (w ∈ D₀.truthSet φ → w ∈ D₀.truthSet ψ) := by
  change (¬ w ∈ D₀.truthSet φ) ∨ w ∈ D₀.truthSet ψ ↔ _; tauto

theorem mem_and_iff (D₀ : Designation W) (φ ψ : Fml) (w : W) :
    w ∈ D₀.truthSet (φ ⋏ ψ) ↔ w ∈ D₀.truthSet φ ∧ w ∈ D₀.truthSet ψ := by
  change ¬ ((¬ w ∈ D₀.truthSet φ) ∨ ¬ w ∈ D₀.truthSet ψ) ↔ _; tauto

theorem mem_not_iff (D₀ : Designation W) (φ : Fml) (w : W) :
    w ∈ D₀.truthSet (∼φ) ↔ w ∉ D₀.truthSet φ := Iff.rfl

namespace ChoiceMaking

variable {D₀ : Designation W} {c : J → Fml} (K : ChoiceMaking D₀ c) {φ : Fml}

/-- The structure `D i` of the choice making. -/
def str (i : J) : Designation W := D₀.move (K.star i)

/-- "At `w*_j` the choice formula `c j` holds and no other." -/
theorem star_mem_iff (i j : J) : K.star j ∈ D₀.truthSet (c i) ↔ i = j :=
  ⟨fun h => (K.formulas.exactly_one _).unique h (K.star_mem j), fun h => h ▸ K.star_mem i⟩

/-- **Definition 5.21 (Choice Making)** [def:choice-making]: `φ` is *good by choice* at `w` iff `δ(φ)`
holds in `M_{D i}`, where `D i` is the structure chosen at `w`, that is, `c i` holds at `w`.  The models
are taken over a scale with the values `lo < hi`. -/
def GoodByChoice (hlt : lo < hi) (p : Set W ≃ O) (w : W) (φ : Fml) : Prop :=
  ∃ i, w ∈ D₀.truthSet (c i) ∧ (K.str i).model lo hi hlt p ⊨ δ φ

/-- `φ` is good by choice at the worlds at which `c i` holds iff `φ` holds at `w*_i`. -/
theorem goodByChoice_iff (hlt : lo < hi) (p : Set W ≃ O) (hφ : φ.Descriptive) {w : W} {i : J}
    (hw : w ∈ D₀.truthSet (c i)) : K.GoodByChoice hlt p w φ ↔ K.star i ∈ D₀.truthSet φ := by
  have key : ∀ j, (K.str j).model lo hi hlt p ⊨ δ φ ↔ K.star j ∈ D₀.truthSet φ := fun j => by
    have h := (K.str j).model_idealAt hlt p φ
    rw [lemma_4_10_2', str, D₀.truthSet_move _ hφ] at h
    exact h
  constructor
  · rintro ⟨j, hj, h⟩
    rw [(K.formulas.exactly_one w).unique hw hj]
    exact (key j).1 h
  · exact fun h => ⟨i, hw, (key i).2 h⟩

/-- "The facts do not determine the choice making: whichever worlds `w*_i` we select at which the
formulas `c i` hold, we obtain one."  In particular one exists. -/
theorem exists_choiceMaking (h : ChoiceFormulas D₀ c) :
    (∀ s : J → W, (∀ i, s i ∈ D₀.truthSet (c i)) → ∃ K : ChoiceMaking D₀ c, K.star = s) ∧
      Nonempty (ChoiceMaking D₀ c) := by
  choose s hs using h.possible
  exact ⟨fun s hs => ⟨⟨h, s, hs⟩, rfl⟩, ⟨⟨h, s, hs⟩⟩⟩

section Main

variable (hlt : lo < hi) (p : Set W ≃ O)

/-- **Theorem 5.22(1) (Platonic Conditionals)** [thm:platonic-conditionals]. -/
theorem _root_.AL.theorem_5_22_1 (i : J) (hφ : φ.Descriptive) :
    (∀ w ∈ D₀.truthSet (c i), K.GoodByChoice hlt p w φ) ↔ NecGoodFml D₀ hlt p K.star (c i ➝ φ) := by
  rw [necGood_iff]
  simp only [mem_imp_iff, K.star_mem_iff]
  constructor
  · rintro h j rfl
    exact (K.goodByChoice_iff hlt p hφ (K.star_mem i)).1 (h _ (K.star_mem i))
  · exact fun h w hw => (K.goodByChoice_iff hlt p hφ hw).2 (h i rfl)

/-- **Theorem 5.22(2) (Platonic Conditionals)** [thm:platonic-conditionals]: exactly one of `c i → φ` and
`c i → ¬φ` is a necessitarian good. -/
theorem _root_.AL.theorem_5_22_2 (i : J) (φ : Fml) :
    (NecGoodFml D₀ hlt p K.star (c i ➝ φ) ∧ ¬ NecGoodFml D₀ hlt p K.star (c i ➝ ∼φ)) ∨
      (¬ NecGoodFml D₀ hlt p K.star (c i ➝ φ) ∧ NecGoodFml D₀ hlt p K.star (c i ➝ ∼φ)) := by
  simp only [necGood_iff, mem_imp_iff, K.star_mem_iff, mem_not_iff, forall_eq']
  tauto

/-- **Theorem 5.22(3) (Platonic Conditionals)** [thm:platonic-conditionals]. -/
theorem _root_.AL.theorem_5_22_3 (hφ : φ.Descriptive) :
    ((∀ w, K.GoodByChoice hlt p w φ) ↔ NecGoodFml D₀ hlt p K.star φ) ∧
      ((∃ w, K.GoodByChoice hlt p w φ) ↔ PossGoodFml D₀ hlt p K.star φ) := by
  rw [necGood_iff, possGood_iff]
  constructor
  · refine ⟨fun h i => (K.goodByChoice_iff hlt p hφ (K.star_mem i)).1 (h _), fun h w => ?_⟩
    obtain ⟨i, hi, -⟩ := K.formulas.exactly_one w
    exact (K.goodByChoice_iff hlt p hφ hi).2 (h i)
  · constructor
    · rintro ⟨w, hw⟩
      obtain ⟨i, hi, -⟩ := K.formulas.exactly_one w
      exact ⟨i, (K.goodByChoice_iff hlt p hφ hi).1 hw⟩
    · rintro ⟨i, hi⟩
      exact ⟨K.star i, (K.goodByChoice_iff hlt p hφ (K.star_mem i)).2 hi⟩

/-- **Theorem 5.22(4) (Platonic Conditionals)** [thm:platonic-conditionals]: neither `c i` nor `¬c i` is
a necessitarian good.  Here the family has at least two members. -/
theorem _root_.AL.theorem_5_22_4 [Nontrivial J] (i : J) :
    ¬ NecGoodFml D₀ hlt p K.star (c i) ∧ ¬ NecGoodFml D₀ hlt p K.star (∼(c i)) := by
  obtain ⟨j, hj⟩ := exists_ne i
  rw [necGood_iff, necGood_iff]
  exact ⟨fun h => hj ((K.star_mem_iff i j).1 (h j)).symm, fun h => h i (K.star_mem i)⟩

/-- After Definition 5.21: "`c i` is good by choice exactly at the worlds at which it holds." -/
theorem choice_goodByChoice (i : J) (w : W) :
    K.GoodByChoice hlt p w (c i) ↔ w ∈ D₀.truthSet (c i) := by
  obtain ⟨j, hj, -⟩ := K.formulas.exactly_one w
  rw [K.goodByChoice_iff hlt p (K.formulas.descriptive i) hj, K.star_mem_iff]
  exact ⟨fun h => h ▸ hj, fun h => (K.formulas.exactly_one w).unique h hj⟩

/-- "`φ` is good by choice at a world iff, for the choice formula `c i` that holds there, `c i → φ` is a
platonic conditional." -/
theorem goodByChoice_iff_platonic (hφ : φ.Descriptive) {w : W} {i : J} (hw : w ∈ D₀.truthSet (c i)) :
    K.GoodByChoice hlt p w φ ↔ NecGoodFml D₀ hlt p K.star (c i ➝ φ) := by
  rw [← theorem_5_22_1 K hlt p i hφ]
  exact ⟨fun h w' hw' => (K.goodByChoice_iff hlt p hφ hw').2 ((K.goodByChoice_iff hlt p hφ hw).1 h),
    fun h => h w hw⟩

/-! #### Goodness by choice violates IP and satisfies the other axioms -/

/-- The world designated at `w`: the ideal of the choice that is made at `w`. -/
noncomputable def ideal (w : W) : W := K.star (K.formulas.exactly_one w).choose

/-- After Definition 5.21: goodness by choice is the reading of `δ` in the structure of Section 4.5 that
designates at `w` the ideal of the choice made at `w`.  All axioms of `AL` other than IP are valid in
it. -/
theorem goodByChoice_axioms :
    (∀ φ : Fml, φ.Descriptive → ∀ w,
      ((designated K.ideal D₀.ι D₀.g).sat w (δ φ) ↔ K.GoodByChoice hlt p w φ)) ∧
      ∀ s : Schema, s ≠ .IP → ∀ χ ∈ s.inst, ∀ w, (designated K.ideal D₀.ι D₀.g).sat w χ := by
  have hdesc : ∀ φ : Fml, φ.Descriptive → ∀ w,
      satD K.ideal D₀.ι D₀.g w φ ↔ w ∈ D₀.truthSet φ := by
    intro φ hφ
    induction φ with
    | var n => exact fun _ => Iff.rfl
    | wit => exact fun _ => Iff.rfl
    | neg φ ih => exact fun w => not_congr (ih hφ w)
    | or φ ψ ih₁ ih₂ => exact fun w => or_congr (ih₁ hφ.1 w) (ih₂ hφ.2 w)
    | box φ ih => exact fun w => (forall_congr' (ih hφ)).trans Set.eq_univ_iff_forall.symm
    | good | evil | neut => exact hφ.elim
  refine ⟨fun φ hφ w => ?_, fun s hs χ hχ w =>
    satD_other_axioms K.ideal D₀.ι D₀.g_nonempty D₀.g_ne_univ hs hχ w⟩
  rw [K.goodByChoice_iff hlt p hφ (K.formulas.exactly_one w).choose_spec.1]
  exact hdesc φ hφ (K.ideal w)

/-- After Definition 5.21: goodness by choice "can be true at one world and false at another … This
violates IP." -/
theorem goodByChoice_violates_IP [Nontrivial J] (i : J) :
    (∃ w, K.GoodByChoice hlt p w (c i)) ∧ (∃ w, ¬ K.GoodByChoice hlt p w (c i)) ∧
      ∃ w, ¬ (designated K.ideal D₀.ι D₀.g).sat w (δ (c i) ➝ □(δ (c i))) := by
  obtain ⟨j, hj⟩ := exists_ne i
  have h₁ : K.GoodByChoice hlt p (K.star i) (c i) :=
    (K.choice_goodByChoice hlt p i _).2 (K.star_mem i)
  have h₂ : ¬ K.GoodByChoice hlt p (K.star j) (c i) := fun h =>
    hj ((K.star_mem_iff i j).1 ((K.choice_goodByChoice hlt p i _).1 h)).symm
  refine ⟨⟨_, h₁⟩, ⟨_, h₂⟩, K.star i, fun h => h₂ ?_⟩
  have hs := (K.goodByChoice_axioms hlt p).1 (c i) (K.formulas.descriptive i)
  rw [((designated _ _ _).bool _).imp, S5Sat.box] at h
  exact (hs _).1 (h ((hs _).2 h₁) _)

/-! #### The model `M_B` -/

variable {mid : V}

/-- The model `M_B`: the propositions and worlds of the models `M_{D i}`, the valuation `B` of the
necessitarian goods, and the operations that `B` determines.  `l < m < h` are the values of `B`; they
may differ from the values `lo < hi` of the models `M_{D i}`. -/
noncomputable def modelB (l m h : V) : Model V :=
  (desFrame D₀ hlt p).withValues (rangeValue (desRange D₀ hlt p K.star) l m h)
    (fun n => p (D₀.ι n)) (p D₀.g)

theorem den_modelB (l m h : V) (hφ : φ.Descriptive) :
    (K.modelB hlt p l m h).den φ = p (D₀.truthSet φ) := by
  have key : ∀ S, p.symm (p S) = S := p.symm_apply_apply
  induction φ with
  | var n => rfl
  | wit => rfl
  | neg φ ih =>
    change p (p.symm ((K.modelB hlt p l m h).den φ))ᶜ = _
    rw [ih hφ, key]; rfl
  | or φ ψ ih₁ ih₂ =>
    change p (p.symm ((K.modelB hlt p l m h).den φ) ∪ p.symm ((K.modelB hlt p l m h).den ψ)) = _
    rw [ih₁ hφ.1, ih₂ hφ.2, key, key]; rfl
  | box φ ih =>
    change p {_w | p.symm ((K.modelB hlt p l m h).den φ) = Set.univ} = _
    rw [ih hφ, key]; rfl
  | good | evil | neut => exact hφ.elim

/-- In `M_B` a descriptive formula is good iff it is a necessitarian good. -/
theorem modelB_good_iff [Nonempty J] {l m h : V} (h₁ : l < m) (h₂ : m < h) (hφ : φ.Descriptive) :
    K.modelB hlt p l m h ⊨ δ φ ↔ NecGoodFml D₀ hlt p K.star φ := by
  rw [← Model.Good, Model.good_iff]
  have := (rangeValue_status (desRange_mv D₀ hlt p K.star) h₁ h₂ (p (D₀.truthSet φ))).1
  unfold NecGoodFml
  rw [← this, ← K.den_modelB hlt p l m h hφ]
  rfl

/-- After Theorem 5.22: `□(c i → δ_ch(φ)) ⟺ M_B ⊨ δ(c i → φ)`. -/
theorem collapse (i : J) {l m h : V} (h₁ : l < m) (h₂ : m < h) (hφ : φ.Descriptive) :
    (∀ w ∈ D₀.truthSet (c i), K.GoodByChoice hlt p w φ) ↔ K.modelB hlt p l m h ⊨ δ (c i ➝ φ) := by
  have : Nonempty J := ⟨i⟩
  rw [theorem_5_22_1 K hlt p i hφ, K.modelB_good_iff hlt p h₁ h₂]
  exact ⟨K.formulas.descriptive i, hφ⟩

/-- "In `M_B` the choice formulas are neutral." -/
theorem choice_neutral_in_modelB [Nontrivial J] (i : J) {l m h : V} (h₁ : l < m) (h₂ : m < h) :
    K.modelB hlt p l m h ⊨ η (c i) := by
  have hs := theorem_5_22_4 K hlt p i
  rw [← K.modelB_good_iff hlt p h₁ h₂ (K.formulas.descriptive i),
    ← K.modelB_good_iff hlt p h₁ h₂ (φ := ∼(c i)) (K.formulas.descriptive i)] at hs
  have hDN : (K.modelB hlt p l m h).DN := fun φ =>
    (rangeValue_mv (desRange_mv D₀ hlt p K.star) h₁ h₂).dn _
  rcases Model.trichotomy (M := K.modelB hlt p l m h) (c i) with h' | h' | h'
  · exact absurd h' hs.1
  · exact absurd (hDN.evil_iff_good_neg.1 h') hs.2
  · exact h'

/-! #### Platonic conditionals need not be necessary -/

/-- "Suppose that `c i` leaves `φ` open … Then `c i → φ` and `c i → ¬φ` are contingent, and by (2)
exactly one of them is good whichever choice is made." -/
theorem platonic_contingent (i : J) (h₁ : ∃ w, w ∈ D₀.truthSet (c i ⋏ φ))
    (h₂ : ∃ w, w ∈ D₀.truthSet (c i ⋏ ∼φ)) :
    ((∃ w, w ∈ D₀.truthSet (c i ➝ φ)) ∧ ∃ w, w ∉ D₀.truthSet (c i ➝ φ)) ∧
      ((∃ w, w ∈ D₀.truthSet (c i ➝ ∼φ)) ∧ ∃ w, w ∉ D₀.truthSet (c i ➝ ∼φ)) ∧
      ((NecGoodFml D₀ hlt p K.star (c i ➝ φ) ∧ ¬ NecGoodFml D₀ hlt p K.star (c i ➝ ∼φ)) ∨
        (¬ NecGoodFml D₀ hlt p K.star (c i ➝ φ) ∧ NecGoodFml D₀ hlt p K.star (c i ➝ ∼φ))) := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  rw [mem_and_iff] at hw₁ hw₂
  rw [mem_not_iff] at hw₂
  refine ⟨⟨⟨w₁, ?_⟩, w₂, ?_⟩, ⟨⟨w₂, ?_⟩, w₁, ?_⟩, theorem_5_22_2 K hlt p i φ⟩ <;>
    simp only [mem_imp_iff, mem_not_iff] <;> tauto

/-- "If the first structure makes `φ` good and the second `¬φ` … then neither `φ` nor `¬φ` is a
necessitarian good, but `c₁ → φ` and `c₂ → ¬φ` are." -/
theorem two_ideals {i j : J} (hi' : K.star i ∈ D₀.truthSet φ) (hj : K.star j ∉ D₀.truthSet φ) :
    ¬ NecGoodFml D₀ hlt p K.star φ ∧ ¬ NecGoodFml D₀ hlt p K.star (∼φ) ∧
      NecGoodFml D₀ hlt p K.star (c i ➝ φ) ∧ NecGoodFml D₀ hlt p K.star (c j ➝ ∼φ) := by
  simp only [necGood_iff, mem_imp_iff, K.star_mem_iff, mem_not_iff, forall_eq']
  exact ⟨fun h => hj (h j), fun h => h i hi', hi', hj⟩

end Main

/-- "The platonic conditional that corresponds to [self-support] is the tautology `c i → c i`." -/
theorem self_support (i : J) : ⊢ (c i ➝ c i) := .taut (by bool_taut)

/-! #### Iterated choices -/

/-- "If formulas `c' k` describe which choice making is adopted, the conjunctions `c' k ∧ c i`, as far as
they are possible, are choice formulas in their turn." -/
theorem iterated_choices {J' : Type*} {c' : J' → Fml} (h : ChoiceFormulas D₀ c)
    (h' : ChoiceFormulas D₀ c') :
    ChoiceFormulas D₀ (fun x : {x : J' × J // ∃ w, w ∈ D₀.truthSet (c' x.1 ⋏ c x.2)} =>
      c' x.1.1 ⋏ c x.1.2) where
  descriptive x := Fml.descriptive_and.2 ⟨h'.descriptive _, h.descriptive _⟩
  exactly_one w := by
    obtain ⟨i, hi, hi'⟩ := h.exactly_one w
    obtain ⟨k, hk, hk'⟩ := h'.exactly_one w
    refine ⟨⟨(k, i), w, (mem_and_iff _ _ _ _).2 ⟨hk, hi⟩⟩, (mem_and_iff _ _ _ _).2 ⟨hk, hi⟩, ?_⟩
    rintro ⟨⟨k₁, i₁⟩, _⟩ hx
    have hx' := (mem_and_iff _ _ _ _).1 hx
    exact Subtype.ext (Prod.ext (hk' _ hx'.1) (hi' _ hx'.2))
  possible x := x.2

/-- The family of these conjunctions has at least two members if the family `c` has. -/
theorem iterated_nontrivial [Nontrivial J] {J' : Type*} {c' : J' → Fml} (h : ChoiceFormulas D₀ c)
    (h' : ChoiceFormulas D₀ c') :
    Nontrivial {x : J' × J // ∃ w, w ∈ D₀.truthSet (c' x.1 ⋏ c x.2)} := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne J
  obtain ⟨w₁, h₁⟩ := h.possible i
  obtain ⟨w₂, h₂⟩ := h.possible j
  obtain ⟨k₁, hk₁, -⟩ := h'.exactly_one w₁
  obtain ⟨k₂, hk₂, -⟩ := h'.exactly_one w₂
  refine ⟨⟨(k₁, i), w₁, (mem_and_iff _ _ _ _).2 ⟨hk₁, h₁⟩⟩,
    ⟨(k₂, j), w₂, (mem_and_iff _ _ _ _).2 ⟨hk₂, h₂⟩⟩, fun he => hij ?_⟩
  exact congrArg (fun x => x.1.2) he

/-! #### The limits of Theorem 5.22 -/

/-- First limit: "If `c i` holds at none of the designated worlds, then `c i → φ` and `c i → ¬φ` are good
on every valuation of the range, and (2) fails." -/
theorem limit_first (hlt : lo < hi) (p : Set W ≃ O) (s : J → W) (d : Fml)
    (hs : ∀ j, s j ∉ D₀.truthSet d) (φ : Fml) :
    NecGoodFml D₀ hlt p s (d ➝ φ) ∧ NecGoodFml D₀ hlt p s (d ➝ ∼φ) := by
  simp only [necGood_iff, mem_imp_iff]
  exact ⟨fun j h => absurd h (hs j), fun j h => absurd h (hs j)⟩

/-- Second limit: for `j ≠ i` the conditional `c i → φ` is good on `A j` whatever `φ` is, because `¬c i`
is good there; and `A i` excludes one of the two conditionals. -/
theorem limit_second (hlt : lo < hi) (p : Set W ≃ O) (i : J) (φ : Fml) :
    (∀ j, j ≠ i → (desFrame D₀ hlt p).GoodOn (desRange D₀ hlt p K.star j) (p (D₀.truthSet (∼(c i)))) ∧
      (desFrame D₀ hlt p).GoodOn (desRange D₀ hlt p K.star j) (p (D₀.truthSet (c i ➝ φ)))) ∧
    ¬ ((desFrame D₀ hlt p).GoodOn (desRange D₀ hlt p K.star i) (p (D₀.truthSet (c i ➝ φ))) ∧
      (desFrame D₀ hlt p).GoodOn (desRange D₀ hlt p K.star i) (p (D₀.truthSet (c i ➝ ∼φ)))) := by
  simp only [goodOn_desRange, mem_imp_iff, mem_not_iff, K.star_mem_iff]
  exact ⟨fun j hj => ⟨fun h => hj h.symm, fun h => absurd h.symm hj⟩, by simp⟩

end ChoiceMaking

/-- "`⊢ δ(c → φ) ↔ (δ(c) → δ(φ))`". -/
theorem thm_good_imp (c φ : Fml) : ⊢ (δ (c ➝ φ) ⭤ (δ c ➝ δ φ)) := by
  have h : ⊢ (δ (∼c) ⋎ δ φ ➝ δ (∼c ⋎ φ)) := disj_converse (axioms_subset _) (∼c) φ
  have h' : ⊢ (δ (∼c) ⋎ δ φ ➝ δ (c ➝ φ)) := h
  exact .tc3 (lemma_4_11_3 c φ) h' (thm_not_good c) (by bool_taut)

/-! #### The product construction -/

section Product

/-- No variable of `X` occurs in the formula. -/
def Fml.Avoids (X : Set ℕ) : Fml → Prop
  | .var n => n ∉ X
  | .wit => True
  | .neg φ => φ.Avoids X
  | .or φ ψ => φ.Avoids X ∧ ψ.Avoids X
  | .box φ => φ.Avoids X
  | .good φ => φ.Avoids X
  | .evil φ => φ.Avoids X
  | .neut φ => φ.Avoids X

variable [Nonempty J]

open Classical in
/-- The product of Section 5.5.7: the worlds are the pairs `(w, j)`, the variable `x i` (the choice
formula `c i`) holds at the pairs `(w, i)`, and all other variables and `𝔤` hold at `(w, j)` iff they hold
at `w`. -/
noncomputable def productStructure (D₀ : Designation W) (x : J → ℕ) : Designation (W × J) where
  ι n := {q | if n ∈ Set.range x then x q.2 = n else q.1 ∈ D₀.ι n}
  g := {q | q.1 ∈ D₀.g}
  g_nonempty := by
    obtain ⟨w, hw⟩ := D₀.g_nonempty
    exact ⟨(w, Classical.arbitrary J), hw⟩
  g_ne_univ h := D₀.g_ne_univ (Set.eq_univ_of_forall fun w =>
    (h ▸ Set.mem_univ (w, Classical.arbitrary J) : (w, Classical.arbitrary J) ∈ {q | q.1 ∈ D₀.g}))
  star := (D₀.star, Classical.arbitrary J)

open Classical in
/-- Descriptive formulas without the variables `x i` hold at `(w, j)` iff they hold at `w`. -/
theorem productStructure_truthSet (D₀ : Designation W) (x : J → ℕ) {φ : Fml} (hφ : φ.Descriptive)
    (hx : φ.Avoids (Set.range x)) (q : W × J) :
    q ∈ (productStructure D₀ x).truthSet φ ↔ q.1 ∈ D₀.truthSet φ := by
  induction φ generalizing q with
  | var n =>
    change (if n ∈ Set.range x then x q.2 = n else q.1 ∈ D₀.ι n) ↔ _
    rw [ite_eq_right hx]; rfl
  | wit => rfl
  | neg φ ih => exact not_congr (ih hφ hx q)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ hφ.1 hx.1 q) (ih₂ hφ.2 hx.2 q)
  | box φ ih =>
    refine Set.eq_univ_iff_forall.trans (Iff.trans ?_ Set.eq_univ_iff_forall.symm)
    exact ⟨fun h w => (ih hφ hx (w, Classical.arbitrary J)).1 (h _), fun h q => (ih hφ hx q).2 (h _)⟩
  | good | evil | neut => exact hφ.elim

open Classical in
/-- "Every countable family of at least two designation structures `(W, ι, w*_i)` … yields a choice
making, once the choice between them is counted among the facts."  The variables `x i` play the role of
the `c i`; they can be chosen so that all variables with even index remain unused.  For descriptive
formulas without these variables, the structure `D i` of the choice making makes good what the `i`-th
given structure makes good. -/
theorem product_choiceMaking [Countable J] (D₀ : Designation W) (s : J → W) :
    ∃ x : J → ℕ, Function.Injective x ∧ (∀ n, 2 * n ∉ Set.range x) ∧
      ∃ K : ChoiceMaking (productStructure D₀ x) (fun i => Fml.var (x i)),
        (∀ i, K.star i = (s i, i)) ∧
        ∀ φ : Fml, φ.Descriptive → φ.Avoids (Set.range x) →
          ∀ i, K.star i ∈ (productStructure D₀ x).truthSet φ ↔ s i ∈ D₀.truthSet φ := by
  obtain ⟨f, hf⟩ := exists_injective_nat J
  let x : J → ℕ := fun i => 2 * f i + 1
  have hx : Function.Injective x := fun i j h => hf (by
    have : 2 * f i + 1 = 2 * f j + 1 := h
    omega)
  have hc : ∀ (i : J) (q : W × J), q ∈ (productStructure D₀ x).truthSet (.var (x i)) ↔ q.2 = i := by
    intro i q
    change (if x i ∈ Set.range x then x q.2 = x i else q.1 ∈ D₀.ι (x i)) ↔ _
    rw [ite_eq_left ⟨i, rfl⟩]; exact hx.eq_iff
  refine ⟨x, hx, ?_, ⟨⟨fun _ => trivial, fun q => ⟨q.2, (hc _ _).2 rfl, fun j hj => ((hc _ _).1 hj).symm⟩,
    fun i => ⟨(s i, i), (hc _ _).2 rfl⟩⟩, fun i => (s i, i), fun i => (hc _ _).2 rfl⟩, fun _ => rfl,
    fun φ hφ hav i => productStructure_truthSet D₀ x hφ hav _⟩
  rintro n ⟨i, hi⟩
  have : 2 * f i + 1 = 2 * n := hi
  omega

end Product

/-! #### Choice making and best realization -/

section Best

variable [Finite W] [Nonempty W] {D₀ : Designation W} {c : J → Fml} {v : W → V} {b : V} {w₀ : W}

/-- In an intensional model with the interpretation `ι`, descriptive formulas express their truth
sets. -/
theorem dens_descriptive (a : Set W → V) {φ : Fml} (hφ : φ.Descriptive) :
    dens a D₀.ι D₀.g φ = D₀.truthSet φ := by
  induction φ with
  | var n => rfl
  | wit => rfl
  | neg φ ih => rw [dens_neg, ih hφ]; rfl
  | or φ ψ ih₁ ih₂ => rw [dens_or, ih₁ hφ.1, ih₂ hφ.2]; rfl
  | box φ ih =>
    change {_w | dens a D₀.ι D₀.g φ = Set.univ} = _
    rw [ih hφ]; rfl
  | good | evil | neut => exact hφ.elim

theorem platonic_iff_best_sets (hb : ∀ w, b < v w) (K : ChoiceMaking D₀ c)
    (hK : ∀ i w, w ∈ D₀.truthSet (c i) → w ≠ K.star i → v w < v (K.star i)) (hlt : lo < hi)
    (p : Set W ≃ O) (i : J) (φ : Fml) :
    NecGoodFml D₀ hlt p K.star (c i ➝ φ) ↔
      best v b (D₀.truthSet (c i ⋏ ∼φ)) < best v b (D₀.truthSet (c i ⋏ φ)) := by
  have h₁ : NecGoodFml D₀ hlt p K.star (c i ➝ φ) ↔ K.star i ∈ D₀.truthSet φ := by
    simp only [necGood_iff, mem_imp_iff, K.star_mem_iff, forall_eq']
  -- the set that contains `w*_i` has the greater value
  have key : ∀ ψ χ : Fml, K.star i ∈ D₀.truthSet (c i ⋏ ψ) → K.star i ∉ D₀.truthSet (c i ⋏ χ) →
      best v b (D₀.truthSet (c i ⋏ χ)) < best v b (D₀.truthSet (c i ⋏ ψ)) := by
    intro ψ χ hψ hχ
    refine lt_of_lt_of_le ?_ (le_best hψ)
    rcases Set.eq_empty_or_nonempty (D₀.truthSet (c i ⋏ χ)) with he | hne
    · rw [he, best_empty]; exact hb _
    · obtain ⟨w, hw, heq⟩ := (best_isGreatest (v := v) (b := b) hne).1
      rw [← heq]
      exact hK i w ((mem_and_iff _ _ _ _).1 hw).1 fun h => hχ (h ▸ hw)
  rw [h₁]
  constructor
  · intro h
    exact key φ (∼φ) ((mem_and_iff _ _ _ _).2 ⟨K.star_mem i, h⟩)
      fun h' => ((mem_and_iff _ _ _ _).1 h').2 h
  · intro h
    by_contra hn
    exact lt_asymm h (key (∼φ) φ ((mem_and_iff _ _ _ _).2 ⟨K.star_mem i, hn⟩)
      fun h' => hn ((mem_and_iff _ _ _ _).1 h').2)

/-- "In the best-realization model for `v` (Proposition 2.15) `c i → φ` is a platonic conditional iff
`A⟦c i ∧ φ⟧ > A⟦c i ∧ ¬φ⟧`": `W` is finite, and `w*_i` has a greater value than all other worlds at which
`c i` holds. -/
theorem platonic_iff_best (hb : ∀ w, b < v w) (K : ChoiceMaking D₀ c)
    (hK : ∀ i w, w ∈ D₀.truthSet (c i) → w ≠ K.star i → v w < v (K.star i)) (hlt : lo < hi)
    (p : Set W ≃ O) (i : J) {φ : Fml} (hφ : φ.Descriptive) :
    let M := intensional (best v b) D₀.ι D₀.g
    NecGoodFml D₀ hlt p K.star (c i ➝ φ) ↔ M.val (c i ⋏ ∼φ) < M.val (c i ⋏ φ) := by
  intro M
  have hc := K.formulas.descriptive i
  have h₁ : M.val (c i ⋏ ∼φ) = best v b (D₀.truthSet (c i ⋏ ∼φ)) :=
    congrArg _ (dens_descriptive _ (φ := c i ⋏ ∼φ) (Fml.descriptive_and.2 ⟨hc, hφ⟩))
  have h₂ : M.val (c i ⋏ φ) = best v b (D₀.truthSet (c i ⋏ φ)) :=
    congrArg _ (dens_descriptive _ (Fml.descriptive_and.2 ⟨hc, hφ⟩))
  rw [h₁, h₂]
  exact platonic_iff_best_sets hb K hK hlt p i φ

theorem best_one_choice_sets (hmax : ∀ w, w ≠ w₀ → v w < v w₀) (hb : ∀ w, b < v w) (K : ChoiceMaking D₀ c)
    (hK : ∀ i w, w ∈ D₀.truthSet (c i) → w ≠ K.star i → v w < v (K.star i)) :
    (∃! i, best v b (D₀.truthSet (c i))ᶜ < best v b (D₀.truthSet (c i))) ∧
      ∀ i, best v b (D₀.truthSet (c i))ᶜ < best v b (D₀.truthSet (c i)) ↔ K.star i = w₀ := by
  have key : ∀ i, best v b (D₀.truthSet (c i))ᶜ < best v b (D₀.truthSet (c i)) ↔
      w₀ ∈ D₀.truthSet (c i) := fun i => best_lt_iff hmax hb _
  refine ⟨?_, fun i => (key i).trans ⟨fun h => ?_, fun h => h ▸ K.star_mem i⟩⟩
  · obtain ⟨i, hi, hu⟩ := K.formulas.exactly_one w₀
    exact ⟨i, (key i).2 hi, fun j hj => hu j ((key j).1 hj)⟩
  · by_contra hne
    exact lt_asymm (hK i w₀ h fun h' => hne h'.symm) (hmax _ hne)

/-- "One choice is good in this model, the one whose ideal is the ideal of the model." -/
theorem best_one_choice (hmax : ∀ w, w ≠ w₀ → v w < v w₀) (hb : ∀ w, b < v w) (K : ChoiceMaking D₀ c)
    (hK : ∀ i w, w ∈ D₀.truthSet (c i) → w ≠ K.star i → v w < v (K.star i)) :
    let M := intensional (best v b) D₀.ι D₀.g
    (∃! i, M.Good (c i)) ∧ ∀ i, M.Good (c i) ↔ K.star i = w₀ := by
  intro M
  have h := best_one_choice_sets hmax hb K hK
  have key : ∀ i, M.Good (c i) ↔ best v b (D₀.truthSet (c i))ᶜ < best v b (D₀.truthSet (c i)) :=
    fun i => by rw [intensional_good_iff, dens_descriptive _ (K.formulas.descriptive i)]
  simp only [key]
  exact h

/-- Such a choice making exists for every family of choice formulas if `v` has, on the worlds at which
`c i` holds, a greatest value that is taken once. -/
theorem best_choiceMaking_exists (h : ChoiceFormulas D₀ c)
    (hv : ∀ i, ∃ w ∈ D₀.truthSet (c i), ∀ w' ∈ D₀.truthSet (c i), w' ≠ w → v w' < v w) :
    ∃ K : ChoiceMaking D₀ c, ∀ i w, w ∈ D₀.truthSet (c i) → w ≠ K.star i → v w < v (K.star i) := by
  choose s hs hs' using hv
  exact ⟨⟨h, s, hs⟩, hs'⟩

end Best

end ChoiceMaking

end AL
