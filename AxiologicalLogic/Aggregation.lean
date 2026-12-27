import AxiologicalLogic.ChoiceMaking
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Combining several evaluators (Section 5.5.8)

Definition 5.23, Lemmas 5.24 and 5.25, Theorem 5.26 and the claims of the text.
-/

namespace AL

universe u v w

section Aggregation

variable {E : Type u} {J : Type w}

/-- **Definition 5.23 (Aggregation)** [def:aggregation]: a rule is given by the set `𝒟` of decisive sets
of evaluators.  For a profile `x : E → J` it *judges `p_{J₁}` good* iff the set of the evaluators `e` with
`x e ∈ J₁` is decisive. -/
def Judges (𝒟 : Set (Set E)) (x : E → J) (J₁ : Set J) : Prop := {e | x e ∈ J₁} ∈ 𝒟

/-- **Definition 5.23 (Aggregation)** [def:aggregation]: *admissible* rules. -/
structure Admissible (𝒟 : Set (Set E)) (J : Type w) : Prop where
  /-- (1) it judges `p_J` good -/
  univ : ∀ x : E → J, Judges 𝒟 x Set.univ
  /-- (2) it judges exactly one of `p_{J₁}` and `p_{J ∖ J₁}` good -/
  compl : ∀ (x : E → J) (J₁ : Set J),
    (Judges 𝒟 x J₁ ∧ ¬ Judges 𝒟 x J₁ᶜ) ∨ (¬ Judges 𝒟 x J₁ ∧ Judges 𝒟 x J₁ᶜ)
  /-- (3) it judges `p_{J₁ ∪ J₂}` good iff it judges `p_{J₁}` good or `p_{J₂}` good -/
  union : ∀ (x : E → J) (J₁ J₂ : Set J),
    Judges 𝒟 x (J₁ ∪ J₂) ↔ Judges 𝒟 x J₁ ∨ Judges 𝒟 x J₂

variable {𝒟 : Set (Set E)}

open Classical in
/-- **Lemma 5.24 (Complements)** [lem:complements].  There are at least two candidates. -/
theorem lemma_5_24 [Nontrivial J] (h : Admissible 𝒟 J) :
    Set.univ ∈ 𝒟 ∧ ∀ E₁ : Set E, (E₁ ∈ 𝒟 ∧ E₁ᶜ ∉ 𝒟) ∨ (E₁ ∉ 𝒟 ∧ E₁ᶜ ∈ 𝒟) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne J
  constructor
  · have := h.univ fun _ => i
    simpa [Judges] using this
  · intro E₁
    -- the members of `E₁` favour `i`, all others favour `j`
    let x : E → J := fun e => if e ∈ E₁ then i else j
    have h₁ : {e | x e ∈ ({i} : Set J)} = E₁ := by
      ext e; by_cases he : e ∈ E₁ <;> simp [x, he, hij.symm]
    have h₂ : {e | x e ∈ ({i} : Set J)ᶜ} = E₁ᶜ := by rw [← h₁]; rfl
    have := h.compl x {i}
    unfold Judges at this
    rwa [h₁, h₂] at this

open Classical in
/-- **Lemma 5.25 (Unions)** [lem:unions]: `J` has at least three members. -/
theorem lemma_5_25 (hJ : ∃ i j k : J, i ≠ j ∧ i ≠ k ∧ j ≠ k) (h : Admissible 𝒟 J) {E₁ E₂ : Set E}
    (hd : Disjoint E₁ E₂) : E₁ ∪ E₂ ∈ 𝒟 ↔ E₁ ∈ 𝒟 ∨ E₂ ∈ 𝒟 := by
  obtain ⟨i, j, k, hij, hik, hjk⟩ := hJ
  -- the members of `E₁` favour `i`, those of `E₂` favour `j`, all others `k`
  let x : E → J := fun e => if e ∈ E₁ then i else if e ∈ E₂ then j else k
  have hd' : ∀ e, e ∈ E₂ → e ∉ E₁ := fun e h₂ h₁ => Set.disjoint_left.1 hd h₁ h₂
  have h₁ : {e | x e ∈ ({i} : Set J)} = E₁ := by
    ext e
    by_cases he : e ∈ E₁
    · simp [x, he]
    · by_cases he' : e ∈ E₂ <;> simp [x, he, he', hij.symm, hik.symm]
  have h₂ : {e | x e ∈ ({j} : Set J)} = E₂ := by
    ext e
    by_cases he : e ∈ E₁
    · have : e ∉ E₂ := fun h' => hd' e h' he
      simp [x, he, this, hij]
    · by_cases he' : e ∈ E₂ <;> simp [x, he, he', hjk.symm]
  have h₃ : {e | x e ∈ ({i} : Set J) ∪ {j}} = E₁ ∪ E₂ := by
    rw [← h₁, ← h₂]; rfl
  have := h.union x {i} {j}
  unfold Judges at this
  rwa [h₁, h₂, h₃] at this

/-- **Theorem 5.26 (One Evaluator Decides)** [thm:one-evaluator]: there is exactly one `e₀` such that a
set is decisive iff `e₀` belongs to it.  That `E` is not empty need not be assumed: with no evaluators no
rule is admissible. -/
theorem theorem_5_26 [Finite E] (hJ : ∃ i j k : J, i ≠ j ∧ i ≠ k ∧ j ≠ k) (h : Admissible 𝒟 J) :
    ∃! e₀ : E, ∀ E₁ : Set E, E₁ ∈ 𝒟 ↔ e₀ ∈ E₁ := by
  have : Nontrivial J := by obtain ⟨i, j, _, hij, _⟩ := hJ; exact ⟨i, j, hij⟩
  obtain ⟨huniv, hcompl⟩ := lemma_5_24 h
  have hempty : (∅ : Set E) ∉ 𝒟 := fun he => by
    rcases hcompl ∅ with h' | h'
    · rw [Set.compl_empty] at h'; exact h'.2 huniv
    · exact h'.1 he
  -- a decisive finite set has a decisive singleton
  have key : ∀ S : Set E, S.Finite → S ∈ 𝒟 → ∃ e, {e} ∈ 𝒟 := fun S hS => by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact fun he => absurd he hempty
    | @insert e S he _ ih =>
      intro hin
      rw [Set.insert_eq, lemma_5_25 hJ h (Set.disjoint_singleton_left.2 he)] at hin
      exact hin.elim (fun h' => ⟨e, h'⟩) ih
  obtain ⟨e₀, he₀⟩ := key Set.univ Set.finite_univ huniv
  have up : ∀ E₁ : Set E, e₀ ∈ E₁ → E₁ ∈ 𝒟 := fun E₁ hE₁ => by
    have hs : E₁ = {e₀} ∪ (E₁ \ {e₀}) := by
      ext e; by_cases hee : e = e₀ <;> simp [hee, hE₁]
    have hd : Disjoint ({e₀} : Set E) (E₁ \ {e₀}) := Set.disjoint_left.2 fun e he he' => he'.2 he
    rw [hs]
    exact (lemma_5_25 hJ h hd).2 (Or.inl he₀)
  have hmain : ∀ E₁ : Set E, E₁ ∈ 𝒟 ↔ e₀ ∈ E₁ := fun E₁ => by
    refine ⟨fun hE₁ => ?_, up E₁⟩
    by_contra hn
    rcases hcompl E₁ with h' | h'
    · exact h'.2 (up _ hn)
    · exact h'.1 hE₁
  exact ⟨e₀, hmain, fun e he => ((he {e₀}).1 he₀)⟩

/-- **Theorem 5.26**, second sentence: whatever the profile, the rule judges good exactly those
propositions that `e₀` judges good. -/
theorem theorem_5_26' {e₀ : E} (h : ∀ E₁ : Set E, E₁ ∈ 𝒟 ↔ e₀ ∈ E₁) (x : E → J) (J₁ : Set J) :
    Judges 𝒟 x J₁ ↔ x e₀ ∈ J₁ := h _

/-! ### The conditions of the theorem are needed -/

/-- "If three evaluators choose between two candidates, the majority rule is admissible, and no single
evaluator decides." -/
theorem majority_rule :
    let 𝒟 : Set (Set (Fin 3)) := {S | S.Nontrivial}
    Admissible 𝒟 Bool ∧ ∀ e₀ : Fin 3, ∃ (x : Fin 3 → Bool) (J₁ : Set Bool),
      ¬ (Judges 𝒟 x J₁ ↔ x e₀ ∈ J₁) := by
  classical
  intro 𝒟
  -- the candidate that at least two evaluators favour
  have key : ∀ x : Fin 3 → Bool, ∃ m : Bool, ∀ J₁ : Set Bool, Judges 𝒟 x J₁ ↔ m ∈ J₁ := by
    intro x
    have hj : ∀ J₁ : Set Bool, Judges 𝒟 x J₁ ↔ (x 0 ∈ J₁ ∧ x 1 ∈ J₁) ∨ (x 0 ∈ J₁ ∧ x 2 ∈ J₁) ∨
        (x 1 ∈ J₁ ∧ x 2 ∈ J₁) := fun J₁ => nontrivial_fin3 _
    by_cases h₁ : x 0 = x 1
    · exact ⟨x 0, fun J₁ => by rw [hj, ← h₁]; tauto⟩
    · by_cases h₂ : x 0 = x 2
      · exact ⟨x 0, fun J₁ => by rw [hj, ← h₂]; tauto⟩
      · have h₃ : x 1 = x 2 := by
          revert h₁ h₂; cases x 0 <;> cases x 1 <;> cases x 2 <;> simp
        exact ⟨x 1, fun J₁ => by rw [hj, ← h₃]; tauto⟩
  refine ⟨⟨fun x => ?_, fun x J₁ => ?_, fun x J₁ J₂ => ?_⟩, fun e₀ => ?_⟩
  · obtain ⟨m, hm⟩ := key x; exact (hm _).2 trivial
  · obtain ⟨m, hm⟩ := key x
    rw [hm, hm, Set.mem_compl_iff]; tauto
  · obtain ⟨m, hm⟩ := key x
    rw [hm, hm, hm]; exact Iff.rfl
  · -- the evaluator `e₀` is outvoted
    refine ⟨fun e => decide (e = e₀), {true}, ?_⟩
    have : ({e | decide (e = e₀) ∈ ({true} : Set Bool)} : Set (Fin 3)) = {e₀} := by ext e; simp
    unfold Judges
    rw [this]
    simp [𝒟]

/-- "For infinite sets of agents the conditions of Arrow's theorem … can be met without a dictator; the
same holds for the conditions used here": a non-principal ultrafilter on an infinite set of evaluators
is an admissible rule for every `J`, and no evaluator decides. -/
theorem infinite_rule [Infinite E] (J : Type w) :
    let 𝒟 : Set (Set E) := {S | S ∈ Filter.hyperfilter E}
    Admissible 𝒟 J ∧ ¬ ∃ e₀ : E, ∀ E₁ : Set E, E₁ ∈ 𝒟 ↔ e₀ ∈ E₁ := by
  intro 𝒟
  refine ⟨⟨fun x => ?_, fun x J₁ => ?_, fun x J₁ J₂ => ?_⟩, ?_⟩
  · have : {e | x e ∈ (Set.univ : Set J)} = Set.univ := by ext; simp
    change {e | x e ∈ (Set.univ : Set J)} ∈ Filter.hyperfilter E
    rw [this]; exact Filter.univ_mem
  · change ({e | x e ∈ J₁} ∈ Filter.hyperfilter E ∧ {e | x e ∈ J₁}ᶜ ∉ Filter.hyperfilter E) ∨
      ({e | x e ∈ J₁} ∉ Filter.hyperfilter E ∧ {e | x e ∈ J₁}ᶜ ∈ Filter.hyperfilter E)
    rw [Ultrafilter.compl_mem_iff_notMem]; tauto
  · change {e | x e ∈ J₁} ∪ {e | x e ∈ J₂} ∈ Filter.hyperfilter E ↔ _
    rw [Ultrafilter.union_mem_iff]; rfl
  · rintro ⟨e₀, h⟩
    exact Filter.notMem_hyperfilter_of_finite (Set.finite_singleton e₀) ((h {e₀}).2 rfl)

/-- "If only `E` is decisive, the rule demands unanimity": it judges `p_{J₁}` good iff all evaluators do. -/
theorem unanimity_iff (x : E → J) (J₁ : Set J) :
    Judges {Set.univ} x J₁ ↔ ∀ e, x e ∈ J₁ := by
  unfold Judges
  rw [Set.mem_singleton_iff, Set.eq_univ_iff_forall]; rfl

/-- "… and it violates conditions (2) and (3) as soon as two evaluators favour different
candidates." -/
theorem unanimity_violates {x : E → J} {e₁ e₂ : E} (h : x e₁ ≠ x e₂) :
    (¬ Judges {Set.univ} x {x e₁} ∧ ¬ Judges {Set.univ} x {x e₁}ᶜ) ∧
      (Judges {Set.univ} x ({x e₁} ∪ {x e₁}ᶜ) ∧
        ¬ (Judges {Set.univ} x {x e₁} ∨ Judges {Set.univ} x {x e₁}ᶜ)) := by
  have h₁ : ¬ Judges {Set.univ} x {x e₁} := fun hj => h ((unanimity_iff x _).1 hj e₂).symm
  have h₂ : ¬ Judges {Set.univ} x {x e₁}ᶜ := fun hj => (unanimity_iff x _).1 hj e₁ rfl
  exact ⟨⟨h₁, h₂⟩, (unanimity_iff x _).2 fun e => by simp, fun h' => h'.elim h₁ h₂⟩

end Aggregation

/-! ### Assessments as valuations of the choices -/

section Assessments

variable {F : Frame.{u}} {J : Type w} {D : ChoiceData F J} {V : Type v} [LinearOrder V]
  {A : F.Prp → V}

/-- "Every assessment that satisfies the constraints has this form: if `c i` is the good choice, then
`p_{J₁}` is good iff `i ∈ J₁`."  Here `q` is a proposition that belongs to the worlds `w j` with
`j ∈ J₁`, and to no others. -/
theorem assessment_form (h : D.Basic A) {i : J} (hi : F.GoodOn A (D.c i)) {q : F.Prp} {J₁ : Set J}
    (hq : ∀ j, q ∈ D.world j ↔ j ∈ J₁) : F.GoodOn A q ↔ i ∈ J₁ :=
  (ChoiceData.good_iff_mem h.mv hi q).trans (hq i)

/-- "[The unanimity rule] then judges good exactly the necessitarian goods in the range of the evaluators'
assessments": each evaluator `e` has an assessment `A e` that satisfies the constraints and makes
`c (x e)` good. -/
theorem unanimity_necessitarian {E : Type*} {A : E → F.Prp → V} (h : ∀ e, D.Basic (A e)) {x : E → J}
    (hx : ∀ e, F.GoodOn (A e) (D.c (x e))) {q : F.Prp} {J₁ : Set J}
    (hq : ∀ j, q ∈ D.world j ↔ j ∈ J₁) :
    Judges {Set.univ} x J₁ ↔ NecessitarianGood A q := by
  rw [unanimity_iff]
  exact forall_congr' fun e => (assessment_form (h e) (hx e) hq).symm

/-- "If the candidates had values on a common scale, and one of these values were the greatest, best
realization would determine the good choice in the same way": the worlds are the candidates, and `c i`
is `{i}`. -/
theorem common_scale {J : Type u} [Finite J] [Nonempty J] {v : J → V} {b : V} {i₀ : J}
    (hmax : ∀ i, i ≠ i₀ → v i < v i₀) (hb : ∀ i, b < v i) (i : J) :
    best v b {i}ᶜ < best v b {i} ↔ i = i₀ := by
  rw [best_lt_iff hmax hb]; exact eq_comm

end Assessments

end AL
