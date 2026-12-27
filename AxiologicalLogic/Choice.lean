import AxiologicalLogic.Range
import AxiologicalLogic.Extension

/-!
# Choices (Sections 5.5.4 to 5.5.6, and the remarks on ties in Section 5.6.2)

Lemma 5.14, Definitions 5.15 and 5.16, Propositions 5.17, 5.18 and 5.20, Theorem 5.19 and the claims of
the text.

The last section compares two readings of Definition 2.18: its conditions required of the propositions that
formulas express, as in the paper, or of all propositions, as in Definition 5.15.
-/

namespace AL

universe u v w

/-! ### Section 5.5.4: choices described in the object language -/

section ObjectChoices

variable {Γ : Set Fml} {φ ψ : Fml}

/-- **Lemma 5.14** [lem:noncontingent], first claim. -/
theorem lemma_5_14 (φ : Fml) : ⊢ (□φ ⋎ □(∼φ) ➝ (δ φ ⭤ φ)) :=
  .tc5 (thm_nig φ) (thm_nig (∼φ)) (Prov.T φ) (Prov.T (∼φ)) (thm_not_good φ) (by bool_taut)

/-- The step of the proof of Lemma 5.14 that uses completeness: `⊢ □ψ ∨ □¬ψ` for evaluative `ψ`. -/
theorem evaluative_noncontingent (hψ : ψ.Evaluative) : ⊢ (□ψ ⋎ □(∼ψ)) :=
  (theorem_4_12_theorems.{0} Nat.zero_lt_one).2 fun M _ w => by
    rw [Model.sat_or, Model.sat_box, Model.sat_box]
    exact (Model.evaluative_all_or_none (M := M) hψ).imp id fun h w => Model.sat_neg.2 (h w)

/-- **Lemma 5.14** [lem:noncontingent], second claim: `⊢ δ(ψ) ↔ ψ` for evaluative `ψ`. -/
theorem lemma_5_14' (hψ : ψ.Evaluative) : ⊢ (δ ψ ⭤ ψ) :=
  .mp (lemma_5_14 ψ) (evaluative_noncontingent hψ)

/-- After Lemma 5.14: in every intended model a statement of verdicts is good iff it is true there. -/
theorem verdicts_endorsed {V : Type v} [LinearOrder V] {M : Model.{u} V} (hM : M.Intended)
    (hψ : ψ.Evaluative) : M.Good ψ ↔ M ⊨ ψ :=
  ⟨fun h w => (Model.sat_iff.1 (Model.soundness hM (lemma_5_14' hψ) w)).1 (h w),
    fun h w => (Model.sat_iff.1 (Model.soundness hM (lemma_5_14' hψ) w)).2 (h w)⟩

/-- DISJ-SEM for a finite disjunction. -/
theorem thm_good_disj (l : List Fml) : ⊢ (δ (Fml.disj l) ➝ Fml.disj (l.map fun φ => δ φ)) := by
  induction l with
  | nil =>
    have h : ⊢ δ (∼⊥') := .mp (thm_nig _) (.nec (.taut (by bool_taut)))
    exact .tc2 h (thm_not_good ⊥') (by unfold Fml.disj; bool_taut)
  | cons φ l ih =>
    cases l with
    | nil => exact .taut (by unfold Fml.disj; bool_taut)
    | cons ψ l =>
      have h := Prov.disj (axioms_subset {.DISJ}) φ (Fml.disj (ψ :: l))
      exact .tc2 h ih (by
        intro v hv; simp only [Fml.disj, List.map_cons, hv.imp, hv.or]; tauto)

/-- Section 5.5.4: let `Γ ⊢ □(c₁ ∨ … ∨ cₙ)` and `Γ ⊢ □¬(cᵢ ∧ cⱼ)` for `i ≠ j`.  Then `Γ` proves that
exactly one of these formulas is good. -/
theorem exactly_one_convention_good (l : List Fml) (h₁ : Derives ALax Γ (□(Fml.disj l)))
    (h₂ : l.Pairwise fun a b => Derives ALax Γ (□(∼(a ⋏ b)))) :
    Derives ALax Γ (Fml.disj (l.map fun c => δ c)) ∧
      l.Pairwise fun a b => Derives ALax Γ (∼(δ a ⋏ δ b)) := by
  refine ⟨.mp' (thm_good_disj l) (.mp' (thm_nig _) h₁), h₂.imp fun {a b} h => ?_⟩
  have h₃ : Derives ALax Γ (δ (∼(a ⋏ b))) := .mp' (thm_nig _) h
  have h₄ : ⊢ (δ (∼(a ⋏ b)) ➝ ∼(δ a ⋏ δ b)) :=
    .tc2 (lemma_4_11_2 a b) (thm_not_good (a ⋏ b)) (by bool_taut)
  exact .mp' h₄ h₃

/-- Section 5.5.4: `Γ` proves `δ(cᵢ)` only if it proves `□cᵢ`, by Theorem 5.4. -/
theorem convention_gap_returns (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hφ : φ.Descriptive)
    (h : ¬ Derives ALax Γ (□φ)) : ¬ Derives ALax Γ (δ φ) := mt (theorem_5_4 hΓ hφ).1 h

end ObjectChoices

/-! ### The Ideal World Theorem for propositions

The paper says that the Ideal World Theorem 2.12 and Good Dominance (Proposition 3.13(1)) hold for the
propositions of a choice model, "because their proofs use only the conditions required here and
Necessity Implies Goodness".  This section carries that out. -/

namespace Frame

variable {F : Frame.{u}} {V : Type v} [LinearOrder V] {A : F.Prp → V} {p q r : F.Prp}

/-- (DN), Necessity Implies Goodness and Distribution for all propositions. -/
structure PHasIdeal (F : Frame.{u}) (A : F.Prp → V) : Prop where
  dn : F.PDN A
  nig : F.PNecImpGood A
  dist : F.PDistribution A

/-- Non-Degeneracy and (MV) give Necessity Implies Goodness, as in the proof of Theorem 2.8. -/
theorem PMV.nig (h : F.PMV A) (hn : F.PNonDegeneracy A) : F.PNecImpGood A := by
  obtain ⟨p, hp⟩ := hn
  intro q hq
  rcases lt_or_gt_of_ne hp with hlt | hlt
  · have hg : F.GoodOn A (F.neg p) := by unfold GoodOn; rw [h.dn]; exact hlt
    exact h.good_of_follows hg (hq.follows _)
  · exact h.good_of_follows hlt (hq.follows _)

namespace PHasIdeal

variable (h : F.PHasIdeal A)
include h

/-- Theorem 2.12(1) for propositions. -/
theorem good_neg : F.GoodOn A (F.neg p) ↔ ¬ F.GoodOn A p :=
  ⟨fun h₁ h₂ => not_good_and_good_neg h.dn ⟨h₂, h₁⟩,
    ((h.dist _ _).1 (h.nig _ (necessary_or_neg p))).resolve_left⟩

/-- Theorem 2.12(2) for propositions. -/
theorem good_of_follows (hp : F.GoodOn A p) (hpq : F.Follows p q) : F.GoodOn A q := by
  have hn : F.Necessary (F.or (F.neg p) q) := fun w hw => by
    rw [F.or_mem w hw, F.neg_mem w hw]
    by_cases hp : p ∈ w
    · exact Or.inr (hpq w hw hp)
    · exact Or.inl hp
  exact ((h.dist _ _).1 (h.nig _ hn)).resolve_left fun h' => h.good_neg.1 h' hp

/-- Theorem 2.12(3) for propositions: the good propositions are closed under conjunction. -/
theorem good_and (hp : F.GoodOn A p) (hq : F.GoodOn A q) :
    F.GoodOn A (F.neg (F.or (F.neg p) (F.neg q))) := by
  rw [h.good_neg, h.dist, h.good_neg, h.good_neg]; tauto

/-- Theorem 2.12(3) for propositions: no good proposition belongs to no world. -/
theorem exists_world (hp : F.GoodOn A p) : ∃ w ∈ F.W, p ∈ w := by
  by_contra hne
  push Not at hne
  exact h.good_neg.1 (h.nig (F.neg p) fun w hw => (F.neg_mem w hw p).2 (hne w hw)) hp

/-- Theorem 2.12(4) for propositions: finitely many good propositions share a world. -/
theorem common_world (l : List F.Prp) (hl : ∀ p ∈ l, F.GoodOn A p) :
    ∃ w ∈ F.W, ∀ p ∈ l, p ∈ w := by
  -- a good proposition from which all members of `l` follow
  have key : ∀ (l : List F.Prp) (p₀ : F.Prp), F.GoodOn A p₀ → (∀ p ∈ l, F.GoodOn A p) →
      ∃ d, F.GoodOn A d ∧ ∀ p ∈ l, F.Follows d p := by
    intro l p₀ hp₀
    induction l with
    | nil => exact fun _ => ⟨p₀, hp₀, by simp⟩
    | cons p l ih =>
      intro hl
      obtain ⟨d, hd, hdl⟩ := ih fun q hq => hl q (by simp [hq])
      refine ⟨_, h.good_and (hl p (by simp)) hd, ?_⟩
      have hsplit : ∀ w ∈ F.W, F.neg (F.or (F.neg p) (F.neg d)) ∈ w → p ∈ w ∧ d ∈ w :=
        fun w hw hm => by
          rw [F.neg_mem w hw, F.or_mem w hw, F.neg_mem w hw, F.neg_mem w hw] at hm; tauto
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact fun w hw hm => (hsplit w hw hm).1
      · exact fun w hw hm => hdl q hq w hw (hsplit w hw hm).2
  cases l with
  | nil => obtain ⟨w, hw⟩ := F.nonempty; exact ⟨w, hw, by simp⟩
  | cons p l =>
    obtain ⟨d, hd, hdl⟩ := key (p :: l) p (hl p (by simp)) hl
    obtain ⟨w, hw, hdw⟩ := h.exists_world hd
    exact ⟨w, hw, fun q hq => hdl q hq w hw hdw⟩

/-- Theorem 2.12(5) for propositions: if there are finitely many worlds, the good propositions are the
members of one world. -/
theorem exists_ideal (hfin : F.W.Finite) : ∃ w₀ ∈ F.W, ∀ p, F.GoodOn A p ↔ p ∈ w₀ := by
  by_contra hne
  push Not at hne
  -- for each world a good proposition that does not belong to it
  have hx : ∀ w ∈ F.W, ∃ p, F.GoodOn A p ∧ p ∉ w := fun w hw => by
    obtain ⟨p, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hne w hw
    · exact ⟨p, h₁, h₂⟩
    · exact ⟨F.neg p, h.good_neg.2 h₁, fun hn => (F.neg_mem w hw p).1 hn h₂⟩
  have : Nonempty F.Prp := ⟨(hx _ F.nonempty.some_mem).choose⟩
  choose! d hd hdw using hx
  obtain ⟨w, hw, hall⟩ := h.common_world (hfin.toFinset.toList.map d) (by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hp
    exact hd w (by simpa using hw))
  exact hdw w hw (hall _ (List.mem_map.2 ⟨w, by simpa using hw, rfl⟩))

/-- Theorem 2.12(6) for propositions: the clause for evil disjunctions. -/
theorem evil_or : F.EvilOn A (F.or p q) ↔ F.EvilOn A p ∧ F.EvilOn A q := by
  have key : ∀ p, F.EvilOn A p ↔ ¬ F.GoodOn A p := fun p => by
    rw [← h.good_neg]; unfold EvilOn GoodOn; rw [h.dn]
  rw [key, key, key, h.dist]; tauto

/-- Proposition 3.13(1) (Good Dominance) for propositions: with (MV) every good proposition is more
valuable than every proposition that is not good. -/
theorem good_dominance (hMV : F.PMV A) (hp : F.GoodOn A p) (hq : ¬ F.GoodOn A q) : A q < A p := by
  -- `d` says that `p` and not `q`
  have hd := h.good_and hp (h.good_neg.2 hq)
  set d := F.neg (F.or (F.neg p) (F.neg (F.neg q)))
  have hm : ∀ w ∈ F.W, d ∈ w ↔ p ∈ w ∧ q ∉ w := fun w hw => by
    rw [F.neg_mem w hw, F.or_mem w hw, F.neg_mem w hw, F.neg_mem w hw, F.neg_mem w hw]; tauto
  calc A q ≤ A (F.neg d) := hMV _ _ fun w hw hqw => by
        rw [F.neg_mem w hw, hm w hw]; exact fun h' => h'.2 hqw
    _ < A d := hd
    _ ≤ A p := hMV _ _ fun w hw hdw => ((hm w hw).1 hdw).1

end PHasIdeal

/-- (NC) for propositions. -/
def PNC (F : Frame.{u}) (A : F.Prp → V) : Prop :=
  ∀ l : List F.Prp, (∀ p ∈ l, F.GoodOn A p) → ∃ w ∈ F.W, ∀ p ∈ l, p ∈ w

/-- (CO) for propositions. -/
def PCO (F : Frame.{u}) (A : F.Prp → V) : Prop :=
  ∀ p, (∀ q, F.GoodOn A q → ∃ w ∈ F.W, p ∈ w ∧ q ∈ w) → F.GoodOn A p

/-- The part of Proposition 2.20(1) that Section 5.5.6 uses, for propositions: (NC) and (CO) yield
Distribution. -/
theorem distribution_of_nc_co (h₁ : F.PNC A) (h₂ : F.PCO A) : F.PDistribution A := by
  have mono : ∀ {p q}, F.GoodOn A p → F.Follows p q → F.GoodOn A q := fun {p q} hp hpq =>
    h₂ q fun r hr => by
      obtain ⟨w, hw, hall⟩ := h₁ [p, r] (by simp [hp, hr])
      exact ⟨w, hw, hpq w hw (hall p (by simp)), hall r (by simp)⟩
  intro p q
  constructor
  · intro hg
    by_contra hne
    push Not at hne
    have aux : ∀ r, ¬ F.GoodOn A r → ∃ s, F.GoodOn A s ∧ ∀ w ∈ F.W, r ∈ w → s ∉ w := fun r hr => by
      by_contra hn; push Not at hn; exact hr (h₂ r hn)
    obtain ⟨s₁, hs₁, k₁⟩ := aux p hne.1
    obtain ⟨s₂, hs₂, k₂⟩ := aux q hne.2
    obtain ⟨w, hw, hall⟩ := h₁ [F.or p q, s₁, s₂] (by simp [hg, hs₁, hs₂])
    rcases (F.or_mem w hw p q).1 (hall _ (by simp)) with hm | hm
    · exact k₁ w hw hm (hall _ (by simp))
    · exact k₂ w hw hm (hall _ (by simp))
  · rintro (hg | hg)
    · exact mono hg fun w hw hm => (F.or_mem w hw p q).2 (Or.inl hm)
    · exact mono hg fun w hw hm => (F.or_mem w hw p q).2 (Or.inr hm)

end Frame

/-! ### Section 5.5.5: choice propositions -/

/-- The worlds and the choice propositions of Definition 5.15, on a frame `F`: the worlds are `w i`,
one for each `i ∈ J`, and `c i` belongs to `w i` and to no other world.  The family of candidates
`(A i)` enters only through its index set `J` ("The results below do not depend on which valuations
the candidates are"). -/
structure ChoiceData (F : Frame.{u}) (J : Type w) where
  world : J → Set F.Prp
  worlds_eq : F.W = Set.range world
  c : J → F.Prp
  c_mem : ∀ i j, c i ∈ world j ↔ i = j

namespace ChoiceData

variable {F : Frame.{u}} {J : Type w} (D : ChoiceData F J) {V : Type v} [LinearOrder V]

/-- The conditions of Definition 5.15 on the value assignment: (DN), Non-Degeneracy, Distribution and
(MV) for all propositions. -/
structure Basic (_ : ChoiceData F J) (A : F.Prp → V) : Prop where
  dn : F.PDN A
  nonDegeneracy : F.PNonDegeneracy A
  dist : F.PDistribution A
  mv : F.PMV A

/-- **Definition 5.16 (Infinitary Distribution)** [def:infinitary-distribution]. -/
def InfDist (A : F.Prp → V) : Prop := ∀ (p : F.Prp) (Q : Set F.Prp),
  (∀ i, p ∈ D.world i ↔ (Q ∩ D.world i).Nonempty) → (F.GoodOn A p ↔ ∃ q ∈ Q, F.GoodOn A q)

theorem world_mem (i : J) : D.world i ∈ F.W := by rw [D.worlds_eq]; exact ⟨i, rfl⟩

theorem mem_worlds {W₁ : Set F.Prp} : W₁ ∈ F.W ↔ ∃ i, D.world i = W₁ := by rw [D.worlds_eq]; rfl

/-- The worlds of different candidates are different. -/
theorem world_injective : Function.Injective D.world := fun i j h =>
  (D.c_mem i j).1 (h ▸ (D.c_mem i i).2 rfl)

variable {D} {A : F.Prp → V}

theorem Basic.hasIdeal (h : D.Basic A) : F.PHasIdeal A := ⟨h.dn, h.mv.nig h.nonDegeneracy, h.dist⟩

/-- If `c i` is good, then the good propositions are exactly the members of the world `w i`.  This is
used in Section 5.5.5 ("this settles which propositions about the choice are good, namely those that
belong to the world of the good choice") and in Section 5.5.8 ("Every assessment that satisfies the
constraints has this form").  Of the constraints it uses (MV) only. -/
theorem good_iff_mem (hmv : F.PMV A) {i : J} (hi : F.GoodOn A (D.c i)) (p : F.Prp) :
    F.GoodOn A p ↔ p ∈ D.world i := by
  have h₁ : ∀ q, q ∈ D.world i → F.GoodOn A q := fun q hq =>
    hmv.good_of_follows hi fun w hw hc => by
      obtain ⟨j, rfl⟩ := D.mem_worlds.1 hw
      rwa [← (D.c_mem i j).1 hc]
  refine ⟨fun hp => ?_, h₁ p⟩
  by_contra hn
  exact Frame.not_good_and_good_neg hmv.dn ⟨hp, h₁ _ ((F.neg_mem _ (D.world_mem i) p).2 hn)⟩

/-- Infinitary Distribution holds iff some choice proposition is good, given (MV) and Necessity Implies
Goodness. -/
theorem infDist_iff (hmv : F.PMV A) (hnig : F.PNecImpGood A) [Nonempty J] :
    D.InfDist A ↔ ∃ i, F.GoodOn A (D.c i) := by
  constructor
  · intro h
    obtain ⟨i₀⟩ : Nonempty J := inferInstance
    have hn := Frame.necessary_or_neg (F := F) (D.c i₀)
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (h _ (Set.range D.c) fun i =>
      ⟨fun _ => ⟨D.c i, ⟨i, rfl⟩, (D.c_mem i i).2 rfl⟩, fun _ => hn _ (D.world_mem i)⟩).1 (hnig _ hn)
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩ p Q hQ
    rw [good_iff_mem hmv hi, hQ i]
    constructor
    · rintro ⟨q, hq, hqw⟩; exact ⟨q, hq, (good_iff_mem hmv hi q).2 hqw⟩
    · rintro ⟨q, hq, hg⟩; exact ⟨q, hq, (good_iff_mem hmv hi q).1 hg⟩

/-- After Definition 5.16: "If `J` is finite, Infinitary Distribution follows from the other conditions
by Theorem 2.12(5)." -/
theorem infDist_of_finite [Finite J] (h : D.Basic A) : D.InfDist A := by
  have hfin : F.W.Finite := by rw [D.worlds_eq]; exact Set.finite_range _
  obtain ⟨w₀, hw₀, hall⟩ := h.hasIdeal.exists_ideal hfin
  obtain ⟨i, rfl⟩ := D.mem_worlds.1 hw₀
  have : Nonempty J := ⟨i⟩
  exact (infDist_iff h.mv h.hasIdeal.nig).2 ⟨i, (hall _).2 ((D.c_mem i i).2 rfl)⟩

/-- **Proposition 5.17 (One Good Choice)** [prop:one-good-choice], first claim: at most one choice
proposition is good. -/
theorem _root_.AL.proposition_5_17_1 (h : D.Basic A) {i j : J} (hi : F.GoodOn A (D.c i))
    (hj : F.GoodOn A (D.c j)) : i = j := by
  obtain ⟨w, hw, h₁, h₂⟩ := h.mv.exists_common_world hi hj
  obtain ⟨k, rfl⟩ := D.mem_worlds.1 hw
  exact ((D.c_mem i k).1 h₁).trans ((D.c_mem j k).1 h₂).symm

/-- **Proposition 5.17 (One Good Choice)** [prop:one-good-choice], second claim: with Infinitary
Distribution exactly one choice proposition is good, and it is more valuable than every other. -/
theorem _root_.AL.proposition_5_17_2 [Nonempty J] (h : D.Basic A) (hinf : D.InfDist A) :
    ∃ i, F.GoodOn A (D.c i) ∧ ∀ j, j ≠ i → ¬ F.GoodOn A (D.c j) ∧ A (D.c j) < A (D.c i) := by
  obtain ⟨i, hi⟩ := (infDist_iff h.mv h.hasIdeal.nig).1 hinf
  have hn : ∀ j, j ≠ i → ¬ F.GoodOn A (D.c j) := fun j hj hg => hj (proposition_5_17_1 h hg hi)
  exact ⟨i, hi, fun j hj => ⟨hn j hj, h.hasIdeal.good_dominance h.mv hi (hn j hj)⟩⟩

end ChoiceData

/-- **Definition 5.15 (Choice Model)** [def:choice-model]: a model whose worlds are indexed by `J`, with
a choice proposition for each `i ∈ J`, and with the conditions on its value assignment.  The paper
assumes that there are at least two candidates; this is the hypothesis `Nontrivial J` below. -/
structure ChoiceModel (J : Type w) (V : Type v) [LinearOrder V] where
  M : Model.{u} V
  data : ChoiceData M.toFrame J
  basic : data.Basic M.A

namespace ChoiceModel

variable {J : Type w} {V : Type v} [LinearOrder V] (C : ChoiceModel.{u} J V)

/-- A proposition of a choice model is good. -/
def Good (p : C.M.Prp) : Prop := C.M.toFrame.GoodOn C.M.A p

/-- Infinitary Distribution for a choice model (Definition 5.16). -/
def InfDist : Prop := C.data.InfDist C.M.A

/-- The operation `good` of the model `C.M` agrees with goodness in the sense of Definition 5.11. -/
theorem good_mem_iff (p : C.M.Prp) {w : Set C.M.Prp} (hw : w ∈ C.M.W) :
    C.M.good p ∈ w ↔ C.Good p := C.M.good_mem w hw p

/-- A choice model satisfies Necessity Implies Goodness, Distribution and (MV) for formulas, too, and
is an intended model if `𝔤` is contingent in it. -/
theorem intended (hw : C.M.WitContingent) : C.M.Intended := by
  refine Model.intended_iff.2 ⟨fun φ hφ => ?_, Model.distribution_iff.2 fun φ ψ => ?_, fun φ ψ h => ?_, hw⟩
  · refine Model.good_iff.2 (C.basic.hasIdeal.nig _ fun w hw => ?_)
    exact Model.valid_box.1 hφ ⟨w, hw⟩
  · rw [Model.good_iff, Model.good_iff, Model.good_iff]
    exact C.basic.dist (C.M.den φ) (C.M.den ψ)
  · exact C.basic.mv _ _ fun w hw hφ => Model.valid_box_imp.1 h ⟨w, hw⟩ hφ

end ChoiceModel

/-! #### An infinite choice model without a good choice -/

section Cofinite

variable {V : Type v} [LinearOrder V] {lo hi : V}

/-- After Proposition 5.17: "Without Infinitary Distribution there may be no good choice: the infinite
model of Remark 2.13, read as a choice model with `J = ℕ`, makes good only the propositions associated
with cofinite sets, and so no choice proposition." -/
theorem no_good_choice (h : lo < hi) (I : ℕ → FinCof) (g : FinCof) :
    ∃ C : ChoiceModel.{0} ℕ V, C.M = cofiniteModel lo hi I g ∧ (∀ i, ¬ C.Good (C.data.c i)) ∧
      ¬ C.InfDist := by
  classical
  let M := cofiniteModel lo hi I g
  have hgood : ∀ S : FinCof, M.toFrame.GoodOn M.A S ↔ S.1ᶜ.Finite := cofinite_lt_iff h I g
  let D : ChoiceData M.toFrame ℕ :=
    { world := fun n => {S : FinCof | n ∈ S.1}
      worlds_eq := rfl
      c := fun n => (⟨{n}, Or.inl (Set.finite_singleton n)⟩ : FinCof)
      c_mem := fun i j => eq_comm }
  have hmv : M.toFrame.PMV M.A := fun S T hf => by
    have hsub : (S : FinCof).1 ⊆ (T : FinCof).1 := fun n hn => hf _ ⟨n, rfl⟩ hn
    change (if (S : FinCof).1ᶜ.Finite then hi else lo) ≤ if (T : FinCof).1ᶜ.Finite then hi else lo
    by_cases hS : (S : FinCof).1ᶜ.Finite
    · have hT : (T : FinCof).1ᶜ.Finite := hS.subset (Set.compl_subset_compl.2 hsub)
      simp [hS, hT]
    · by_cases hT : (T : FinCof).1ᶜ.Finite <;> simp [hS, hT, h.le]
  have hu : M.toFrame.GoodOn M.A (⟨Set.univ, Or.inr (by simp)⟩ : FinCof) := (hgood _).2 (by simp)
  have hdist : M.toFrame.PDistribution M.A := fun S T => by
    refine (hgood _).trans (Iff.trans ?_ (or_congr (hgood S) (hgood T)).symm)
    change ((S : FinCof).1 ∪ (T : FinCof).1)ᶜ.Finite ↔ _
    constructor
    · intro hf
      by_contra hne
      push Not at hne
      have h₁ : (S : FinCof).1.Finite := (S : FinCof).2.resolve_right hne.1
      have h₂ : (T : FinCof).1.Finite := (T : FinCof).2.resolve_right hne.2
      exact Set.infinite_univ (by
        rw [← Set.union_compl_self ((S : FinCof).1 ∪ (T : FinCof).1)]
        exact (h₁.union h₂).union hf)
    · rintro (hf | hf) <;> exact hf.subset (by simp)
  have hB : D.Basic M.A := ⟨hmv.dn, ⟨_, hu.ne'⟩, hdist, hmv⟩
  have hno : ∀ i, ¬ M.toFrame.GoodOn M.A (D.c i) := fun i hi => by
    have h₁ : (({i} : Set ℕ))ᶜ.Finite := (hgood _).1 hi
    exact Set.infinite_univ (by
      rw [← Set.union_compl_self ({i} : Set ℕ)]; exact (Set.finite_singleton i).union h₁)
  refine ⟨⟨M, D, hB⟩, rfl, hno, fun hinf => ?_⟩
  obtain ⟨i, hi, -⟩ := proposition_5_17_2 hB hinf
  exact hno i hi

end Cofinite

/-! #### Proposition 5.18: the Gap for Choices -/

section Gap

variable {J : Type u} {V : Type v} [LinearOrder V] {lo hi : V} {O : Type*}

/-- The choice propositions `c j = p_{{j}}` and the worlds of a designation model whose worlds are the
candidates (proof of Proposition 5.18). -/
def designationChoice (D : Designation J) (hlt : lo < hi) (p : Set J ≃ O) :
    ChoiceData (D.model lo hi hlt p).toFrame J where
  world j := {o | j ∈ p.symm o}
  worlds_eq := rfl
  c j := p {j}
  c_mem i j := by
    change j ∈ p.symm (p {i}) ↔ _
    rw [p.symm_apply_apply]; exact eq_comm

/-- In `M_D` a proposition `o` is good iff the designated world belongs to its set. -/
theorem designation_good_iff (D : Designation J) (hlt : lo < hi) (p : Set J ≃ O) (o : O) :
    (D.model lo hi hlt p).toFrame.GoodOn (D.model lo hi hlt p).A o ↔ D.star ∈ p.symm o := by
  classical
  change (if D.star ∈ p.symm (p (p.symm o)ᶜ) then hi else lo) <
    (if D.star ∈ p.symm o then hi else lo) ↔ _
  rw [p.symm_apply_apply]
  by_cases h : D.star ∈ p.symm o <;> simp [h, hlt, hlt.le]

/-- "The proof of Lemma 4.10(3) … establishes (DN), Non-Degeneracy, Distribution and (MV) for all
propositions `p_{J₁}`.  Infinitary Distribution holds because `i` belongs to a union of subsets of `J`
iff it belongs to one of them.  Finally, `cᵢ` is good." -/
theorem designationChoice_spec (D : Designation J) (hlt : lo < hi) (p : Set J ≃ O) :
    (designationChoice D hlt p).Basic (D.model lo hi hlt p).A ∧
      (designationChoice D hlt p).InfDist (D.model lo hi hlt p).A ∧
      ∀ j, (D.model lo hi hlt p).toFrame.GoodOn (D.model lo hi hlt p).A
        ((designationChoice D hlt p).c j) ↔ j = D.star := by
  classical
  have hg := designation_good_iff D hlt p
  have hmv : (D.model lo hi hlt p).toFrame.PMV (D.model lo hi hlt p).A := fun o o' hf => by
    change (if D.star ∈ p.symm o then hi else lo) ≤ if D.star ∈ p.symm o' then hi else lo
    by_cases ho : D.star ∈ p.symm o
    · have ho' : D.star ∈ p.symm o' := hf _ ⟨D.star, rfl⟩ ho
      simp [ho, ho']
    · by_cases ho' : D.star ∈ p.symm o' <;> simp [ho, ho', hlt.le]
  have hc : ∀ j, (D.model lo hi hlt p).toFrame.GoodOn (D.model lo hi hlt p).A
      ((designationChoice D hlt p).c j) ↔ j = D.star := fun j => by
    refine (hg _).trans ?_
    change D.star ∈ p.symm (p {j}) ↔ _
    rw [p.symm_apply_apply]; exact eq_comm
  have hstar := (hc D.star).2 rfl
  have hB : (designationChoice D hlt p).Basic (D.model lo hi hlt p).A :=
    ⟨hmv.dn, ⟨_, hstar.ne'⟩, fun o o' => by
      refine (hg _).trans (Iff.trans ?_ (or_congr (hg o) (hg o')).symm)
      change D.star ∈ p.symm (p (p.symm o ∪ p.symm o')) ↔ _
      rw [p.symm_apply_apply]; exact Iff.rfl, hmv⟩
  have : Nonempty J := ⟨D.star⟩
  exact ⟨hB, (ChoiceData.infDist_iff hmv hB.hasIdeal.nig).2 ⟨_, hstar⟩, hc⟩

/-- A designation structure on the candidates, with designated candidate `i`; the interpretation of the
variables and of `𝔤` plays no role. -/
def choiceDesignation [Nontrivial J] (i : J) : Designation J where
  ι _ := {i}
  g := {i}
  g_nonempty := Set.singleton_nonempty i
  g_ne_univ := fun h => by
    obtain ⟨j, hj⟩ := exists_ne i
    exact hj (h ▸ Set.mem_univ j : j ∈ ({i} : Set J))
  star := i

/-- **Proposition 5.18 (The Gap for Choices)** [prop:choice-gap]: for every `i ∈ J` some choice model
satisfies Infinitary Distribution and makes `c i` good. -/
theorem proposition_5_18 [Nontrivial J] (hlt : lo < hi) (i : J) :
    ∃ C : ChoiceModel.{u} J V, C.InfDist ∧ C.Good (C.data.c i) := by
  have h := designationChoice_spec (choiceDesignation i) hlt (Equiv.refl (Set J))
  exact ⟨⟨_, _, h.1⟩, h.2.1, (h.2.2 i).2 rfl⟩

/-- After Proposition 5.18, in the terms of Section 5.5.2: on one frame of worlds and choice
propositions, every choice proposition is good on some valuation that satisfies the constraints, and
none is a necessitarian good in the range of all these valuations.  So "for every valuation of the
choices there is exactly one good choice" holds, and "there is a choice that is good on every valuation
of the choices" does not. -/
theorem choice_quantifiers [Nontrivial J] (hlt : lo < hi) :
    ∃ (F : Frame.{u}) (D : ChoiceData F J),
      let 𝒜 := {A : F.Prp → V // D.Basic A ∧ D.InfDist A}
      Nonempty 𝒜 ∧ (∀ i, PossibleGood (fun A : 𝒜 => A.1) (D.c i)) ∧
      (∀ A : 𝒜, ∃! i, F.GoodOn A.1 (D.c i)) ∧
      ¬ ∃ i, NecessitarianGood (fun A : 𝒜 => A.1) (D.c i) := by
  obtain ⟨i₀, j₀, hne⟩ := exists_pair_ne J
  -- the frames of the designation models for different designated candidates are the same
  let p := Equiv.refl (Set J)
  let D := designationChoice (choiceDesignation i₀) hlt p
  have h : ∀ i : J, D.Basic ((choiceDesignation i).model lo hi hlt p).A ∧
      D.InfDist ((choiceDesignation i).model lo hi hlt p).A ∧
      ∀ j, ((choiceDesignation i₀).model lo hi hlt p).toFrame.GoodOn
        ((choiceDesignation i).model lo hi hlt p).A (D.c j) ↔ j = i := fun i =>
    designationChoice_spec (choiceDesignation i) hlt p
  refine ⟨_, D, ⟨⟨_, (h i₀).1, (h i₀).2.1⟩⟩, fun i => ⟨⟨_, (h i).1, (h i).2.1⟩, ((h i).2.2 i).2 rfl⟩,
    fun A => ?_, ?_⟩
  · obtain ⟨i, hi, hj⟩ := proposition_5_17_2 A.2.1 A.2.2
    exact ⟨i, hi, fun j hj' => proposition_5_17_1 A.2.1 hj' hi⟩
  · rintro ⟨i, hi⟩
    have h₁ := ((h i₀).2.2 i).1 (hi ⟨_, (h i₀).1, (h i₀).2.1⟩)
    have h₂ := ((h j₀).2.2 i).1 (hi ⟨_, (h j₀).1, (h j₀).2.1⟩)
    exact hne (h₁.symm.trans h₂)

end Gap

/-! ### Section 5.5.6: could the choice be contingent? -/

section Dependence

variable {Ax : Set Fml}

/-- **Theorem 5.19(1) (Dependence on a Choice)** [thm:dependence]; only IP and the modal logic are
used. -/
theorem theorem_5_19_1 (h : axioms {.IP} ⊆ Ax) (φ c : Fml) :
    Prov Ax (□(δ φ ➝ c) ⋏ ∼□c ➝ ∼(δ φ)) :=
  .tc2 (.ip h φ) (.K (δ φ) c) (by bool_taut)

/-- **Theorem 5.19(2) (Dependence on a Choice)** [thm:dependence]. -/
theorem theorem_5_19_2 (c : Fml) : ⊢ (□(δ ⊤' ➝ c) ➝ □c) := by
  have h : ⊢ □(δ ⊤') := .nec (.mp (thm_nig _) (.nec (.taut fun v hv => hv.top)))
  exact .tc2 h (.K (δ ⊤') c) (by bool_taut)

variable {V : Type v} [LinearOrder V] {M : Model.{u} V}

/-- After Theorem 5.19: "so (1) holds in every model". -/
theorem dependence_in_every_model (φ c : Fml) : M ⊨ (□(δ φ ➝ c) ⋏ ∼□c ➝ ∼(δ φ)) :=
  Model.sound_of_axioms (Ax := axioms {.IP})
    (by rintro χ ⟨_, rfl, ψ, rfl⟩; exact Model.valid_IP ψ) (theorem_5_19_1 subset_rfl φ c)

/-- After Theorem 5.19: "it holds one level up as well, for the propositions of a choice model".  It
holds for the propositions of every model. -/
theorem dependence_for_propositions (p c : M.Prp) (h : M.toFrame.Follows (M.good p) c)
    (hc : ¬ M.toFrame.Necessary c) : ¬ M.toFrame.GoodOn M.A p := fun hp =>
  hc fun w hw => h w hw ((M.good_mem w hw p).2 hp)

/-- After Theorem 5.19: if everything good depends on `c`, and `c` is not necessary, then nothing is
good. -/
theorem contingent_choice_no_goods (c : Fml) (h : ∀ φ, M ⊨ □(δ φ ➝ c)) (hc : ¬ M ⊨ □c) :
    ∀ φ, ¬ M.Good φ := fun φ hφ => hc (Model.valid_box.2 fun w =>
  Model.sat_imp.1 (Model.valid_box.1 (h φ) w) (hφ w))

/-- After Theorem 5.19: in an intended model this case is excluded; whatever all goodness depends on is
necessary. -/
theorem contingentism_excluded (hM : M.Intended) (c : Fml) (h : ∀ φ, M ⊨ □(δ φ ➝ c)) : M ⊨ □c := by
  by_contra hc
  exact contingent_choice_no_goods c h hc ⊤' (hM.nig _ (Model.valid_box.2 Model.valid_top))

/-- "Contingent self-endorsement violates VI at the level of the choice": if there are at least two
candidates, it is impossible that at each world `w i` the choice `c i` made there is the good one.  No
constraint on the value assignment is used. -/
theorem no_contingent_self_endorsement {J : Type w} [Nontrivial J] (D : ChoiceData M.toFrame J) :
    ¬ ∀ i, M.good (D.c i) ∈ D.world i ∧ ∀ j, j ≠ i → M.good (D.c j) ∉ D.world i := fun h => by
  obtain ⟨i, j, hij⟩ := exists_pair_ne J
  have h₁ := (M.good_mem _ (D.world_mem i) _).1 (h i).1
  exact (h j).2 i hij ((M.good_mem _ (D.world_mem j) _).2 h₁)

/-- **Proposition 5.20 (Idle Choice)** [prop:idle-choice]; only IP and the modal logic are used. -/
theorem proposition_5_20 (h : axioms {.IP} ⊆ Ax) (φ c : Fml) :
    Prov Ax (◇c ⋏ □(c ➝ δ φ) ➝ δ φ) := by
  have h₁ := (good_rigid h φ).1
  have h₂ : Prov Ax (□(c ➝ δ φ) ➝ □(∼(δ φ)) ➝ □(∼c)) := .box_mono₂ (.taut (by bool_taut))
  exact .tc2 h₁ h₂ (by unfold Fml.dia; bool_taut)

/-- After Proposition 5.20: "the proposition holds in every model". -/
theorem idle_choice_in_every_model (φ c : Fml) : M ⊨ (◇c ⋏ □(c ➝ δ φ) ➝ δ φ) :=
  Model.sound_of_axioms (Ax := axioms {.IP})
    (by rintro χ ⟨_, rfl, ψ, rfl⟩; exact Model.valid_IP ψ) (proposition_5_20 subset_rfl φ c)

end Dependence

/-! ### Ties (Sections 5.5.6 and 5.6.2) -/

section Ties

variable {F : Frame.{u}} {J : Type w} {D : ChoiceData F J} {V : Type v} [LinearOrder V]
  {A : F.Prp → V}

/-- Two candidates *tie for the best*. -/
def ChoiceData.TieForBest (D : ChoiceData F J) (A : F.Prp → V) : Prop :=
  ∃ i j, i ≠ j ∧ A (D.c i) = A (D.c j) ∧ ∀ k, A (D.c k) ≤ A (D.c i)

/-- Section 5.5.6: "the constraints make the good choice more valuable than every other", so no two
candidates tie for the best. -/
theorem no_tie [Nonempty J] (h : D.Basic A) (hinf : D.InfDist A) : ¬ D.TieForBest A := by
  rintro ⟨i, j, hij, heq, hmax⟩
  obtain ⟨k, _, hk⟩ := proposition_5_17_2 h hinf
  by_cases hik : i = k
  · subst hik
    exact (hk j hij.symm).2.ne heq.symm
  · exact not_lt.2 (hmax k) (hk i hik).2

/-- Section 5.5.6: "If there are finitely many candidates and (DN), Non-Degeneracy and (MV) hold, then
Distribution fails, and with it absence of conflict or completion (Proposition 2.20(1))." -/
theorem tie_violates [Finite J] (hn : F.PNonDegeneracy A) (hmv : F.PMV A) (ht : D.TieForBest A) :
    ¬ F.PDistribution A ∧ ¬ (F.PNC A ∧ F.PCO A) := by
  have key : ¬ F.PDistribution A := fun hd => by
    have hB : D.Basic A := ⟨hmv.dn, hn, hd, hmv⟩
    have : Nonempty J := ⟨ht.choose⟩
    exact no_tie hB (ChoiceData.infDist_of_finite hB) ht
  exact ⟨key, fun h => key (Frame.distribution_of_nc_co h.1 h.2)⟩

/-- Section 5.6.2: "By (MV), moreover, none of the tied choices is good, because its negation follows
from each of the others and is therefore at least as valuable." -/
theorem tied_not_good (hmv : F.PMV A) {i j : J} (hij : i ≠ j) (heq : A (D.c i) = A (D.c j)) :
    ¬ F.GoodOn A (D.c i) := fun hg => by
  have : F.Follows (D.c j) (F.neg (D.c i)) := fun w hw hj => by
    obtain ⟨k, rfl⟩ := D.mem_worlds.1 hw
    rw [F.neg_mem _ hw]
    exact fun hi => hij (((D.c_mem i k).1 hi).trans ((D.c_mem j k).1 hj).symm)
  exact not_lt.2 (heq.le.trans (hmv _ _ this)) hg

/-- Section 5.6.2: "if Distribution is given up they leave it open": on one frame of choices there are
valuations with (DN), Non-Degeneracy and (MV) on which all choices tie and others on which no two
choices tie for the best. -/
theorem ties_left_open {J : Type u} [Nontrivial J] {lo hi : V} (hlt : lo < hi) :
    ∃ (F : Frame.{u}) (D : ChoiceData F J) (A A' : F.Prp → V),
      (F.PDN A ∧ F.PNonDegeneracy A ∧ F.PMV A ∧ D.TieForBest A) ∧
      (F.PDN A' ∧ F.PNonDegeneracy A' ∧ F.PMV A' ∧ ¬ D.TieForBest A') := by
  classical
  obtain ⟨i₀, j₀, hne⟩ := exists_pair_ne J
  let p := Equiv.refl (Set J)
  have h := designationChoice_spec (choiceDesignation i₀) hlt p
  let A : Set J → V := fun S => if S = ∅ then lo else hi
  have hc : ∀ i : J, A {i} = hi := fun i => by simp [A]
  have hmv : ((choiceDesignation i₀).model lo hi hlt p).toFrame.PMV A :=
      fun (S T : Set J) hf => by
    change (if S = (∅ : Set J) then lo else hi) ≤ if T = (∅ : Set J) then lo else hi
    by_cases hS : S = (∅ : Set J)
    · rw [ite_eq_left hS]; split_ifs <;> [exact le_rfl; exact hlt.le]
    · have hT : ¬ T = (∅ : Set J) := fun hT => by
        obtain ⟨j, hj⟩ := Set.ne_empty_iff_nonempty.1 hS
        have : j ∈ T := hf _ ⟨j, rfl⟩ hj
        rw [hT] at this; exact this
      rw [ite_eq_right hS, ite_eq_right hT]
  refine ⟨_, designationChoice (choiceDesignation i₀) hlt p, A, _,
    ⟨hmv.dn, ⟨(Set.univ : Set J), ?_⟩, hmv, i₀, j₀, hne, ?_, fun k => ?_⟩,
    h.1.dn, h.1.nonDegeneracy, h.1.mv, no_tie h.1 h.2.1⟩
  · change A Set.univ ≠ A (Set.univ)ᶜ
    simp [A, Set.univ_nonempty.ne_empty, hlt.ne']
  · exact (hc i₀).trans (hc j₀).symm
  · exact ((hc k).trans (hc i₀).symm).le

end Ties

/-! ### The conditions on intended models, required of all propositions

Definition 2.18 states its conditions for formulas, and so for the expressible propositions
(`Expressible.lean`).  Definition 5.15 requires the same conditions of all propositions of a choice model,
expressible or not.  This section compares the two readings.  The stronger one excludes neutral propositions
altogether, and it has the same theorems. -/

section AllPropositions

variable {V : Type v} [LinearOrder V] {M : Model.{u} V}

/-- The conditions of Definition 2.18, required of *all* propositions of `M`.  (DN) need not be listed,
because (MV) implies it. -/
structure Model.PIntended (M : Model.{u} V) : Prop where
  nonDegeneracy : M.toFrame.PNonDegeneracy M.A
  dist : M.toFrame.PDistribution M.A
  mv : M.toFrame.PMV M.A
  wit : M.WitContingent

theorem Model.PIntended.hasIdeal (h : M.PIntended) : M.toFrame.PHasIdeal M.A :=
  ⟨h.mv.dn, h.mv.nig h.nonDegeneracy, h.dist⟩

/-- A model that satisfies the conditions for all propositions is an intended model. -/
theorem Model.PIntended.intended (h : M.PIntended) : M.Intended := by
  refine Model.intended_iff.2 ⟨fun φ hφ => Model.good_iff.2 (h.hasIdeal.nig _ fun w hw => ?_),
    Model.distribution_iff.2 fun φ ψ => ?_, fun φ ψ himp => ?_, h.wit⟩
  · exact Model.valid_box.1 hφ ⟨w, hw⟩
  · rw [Model.good_iff, Model.good_iff, Model.good_iff]
    exact h.dist (M.den φ) (M.den ψ)
  · exact h.mv _ _ fun w hw hφ => Model.valid_box_imp.1 himp ⟨w, hw⟩ hφ

/-- Conversely, an intended model in which all propositions are expressible satisfies the conditions for all
propositions. -/
theorem Model.Intended.pIntended (h : M.Intended) (hs : M.Expressive) : M.PIntended where
  nonDegeneracy := by obtain ⟨φ, hφ⟩ := h.nonDegeneracy; exact ⟨M.den φ, hφ⟩
  dist p q := by
    obtain ⟨φ, rfl⟩ := hs p
    obtain ⟨ψ, rfl⟩ := hs q
    have := Model.distribution_iff.1 h.dist φ ψ
    rwa [Model.good_iff, Model.good_iff, Model.good_iff] at this
  mv p q hf := by
    obtain ⟨φ, rfl⟩ := hs p
    obtain ⟨ψ, rfl⟩ := hs q
    exact h.mv φ ψ (Model.valid_box_imp.2 fun w hw => hf _ w.2 hw)
  wit := h.wit

/-- With the conditions for all propositions no proposition whatever is neutral.  Compare
`unexpressed_neutral_proposition` in `SideClaims.lean`: Definition 2.18 leaves this open for propositions
that are not expressible. -/
theorem Model.PIntended.not_neutral (h : M.PIntended) (p : M.Prp) : ¬ M.toFrame.NeutralOn M.A p := by
  intro hn
  have hng : ¬ M.toFrame.GoodOn M.A p := fun hg => (ne_of_gt hg) hn
  have hg := h.hasIdeal.good_neg.2 hng
  unfold Frame.GoodOn at hg
  rw [h.mv.dn] at hg
  exact (ne_of_gt hg) hn.symm

/-- `AL` has the same theorems, and the same consequences from premises, if Definition 2.18 requires its
conditions of all propositions: the designation models satisfy them. -/
theorem complete_all_propositions {lo hi : V} (hlt : lo < hi) {Γ : Set Fml} {φ : Fml} :
    Derives ALax Γ φ ↔ ∀ M : Model.{u} V, M.PIntended →
      ∀ w : M.W, (∀ γ ∈ Γ, M.Sat w γ) → M.Sat w φ :=
  strong_completeness_for hlt _
    (fun _ hM => hM.intended.hasIdeal.valid_axioms hM.wit)
    fun _ D _ p => by
      have h := (designationChoice_spec D hlt p).1
      exact ⟨h.nonDegeneracy, h.dist, h.mv, (lemma_4_10_3 D hlt p).wit⟩

end AllPropositions

end AL
