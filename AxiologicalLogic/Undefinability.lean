import AxiologicalLogic.Diagonal

/-!
# Self-reference and the undefinability of goodness (Section 5.6)

1. `ModalTheory`: the arguments of Section 5.6.1 for an arbitrary language, with the sentence that the
   diagonal lemma provides as a hypothesis (`liar_argument`, `undefinability_from_diagonal`).
2. The same results for the language `Arith.Fm`, without that hypothesis (`theorem_5_27`).

The text assumes "the axioms of S5 for all sentences" of the language, and closure under modus ponens,
necessitation and "the replacement of provably equivalent formulas".  With the last assumption the theorem
holds for every formula `G(x)` (`theorem_5_27_replacement`); without it, it does not (`Replacement.lean`).
The assumption is not needed if `x` is in the scope of no operator of `G` but `□` and S5 holds for all
formulas (`theorem_5_27_formulas`); and S5 for sentences is enough if, besides, no quantifier in `G` binds a
variable in the scope of `□` (`theorem_5_27_sentences`).

`Levels.lean` has the semantic form of the theorem, the stratification of Section 5.6.2 and Proposition 5.28
for the operator `δ`.
-/

namespace AL

universe u v

/-! ## The arguments for an arbitrary language -/

/-- A theory with classical propositional logic, the axioms of S5, modus ponens and necessitation.  `S`
is the set of its sentences, and `Pr φ` says that it proves `φ`. -/
structure ModalTheory (S : Type u) where
  neg : S → S
  imp : S → S → S
  box : S → S
  Pr : S → Prop
  taut : ∀ φ, (∀ v : S → Prop, (∀ a, v (neg a) ↔ ¬ v a) → (∀ a b, v (imp a b) ↔ (v a → v b)) → v φ) →
    Pr φ
  mp : ∀ {φ ψ}, Pr (imp φ ψ) → Pr φ → Pr ψ
  axK : ∀ φ ψ, Pr (imp (box (imp φ ψ)) (imp (box φ) (box ψ)))
  axT : ∀ φ, Pr (imp (box φ) φ)
  ax5 : ∀ φ, Pr (imp (neg (box φ)) (box (neg (box φ))))
  nec : ∀ {φ}, Pr φ → Pr (box φ)

namespace ModalTheory

variable {S : Type u} (T : ModalTheory S)

def and (φ ψ : S) : S := T.neg (T.imp φ (T.neg ψ))
def or (φ ψ : S) : S := T.imp (T.neg φ) ψ
def iff (φ ψ : S) : S := T.and (T.imp φ ψ) (T.imp ψ φ)

/-- A theory is *inconsistent* if it proves a sentence and its negation. -/
def Inconsistent : Prop := ∃ φ, T.Pr φ ∧ T.Pr (T.neg φ)

/-- Boolean valuations of the sentences. -/
structure BoolVal (v : S → Prop) : Prop where
  neg : ∀ a, v (T.neg a) ↔ ¬ v a
  imp : ∀ a b, v (T.imp a b) ↔ (v a → v b)

variable {T} in
theorem BoolVal.and {v : S → Prop} (hv : T.BoolVal v) (a b : S) : v (T.and a b) ↔ v a ∧ v b := by
  rw [ModalTheory.and, hv.neg, hv.imp, hv.neg]; tauto
variable {T} in
theorem BoolVal.or {v : S → Prop} (hv : T.BoolVal v) (a b : S) : v (T.or a b) ↔ v a ∨ v b := by
  rw [ModalTheory.or, hv.imp, hv.neg]; tauto
variable {T} in
theorem BoolVal.iff {v : S → Prop} (hv : T.BoolVal v) (a b : S) : v (T.iff a b) ↔ (v a ↔ v b) := by
  rw [ModalTheory.iff, hv.and, hv.imp, hv.imp]; tauto

/-- Tautological consequences of theorems are theorems. -/
theorem tc (Γ : List S) (hΓ : ∀ γ ∈ Γ, T.Pr γ) {φ : S}
    (h : ∀ v, T.BoolVal v → (∀ γ ∈ Γ, v γ) → v φ) : T.Pr φ := by
  induction Γ generalizing φ with
  | nil => exact T.taut φ fun v h₁ h₂ => h v ⟨h₁, h₂⟩ (by simp)
  | cons γ Γ ih =>
    refine T.mp (ih (fun a ha => hΓ a (List.mem_cons_of_mem _ ha)) fun v hv hv' => ?_)
      (hΓ γ List.mem_cons_self)
    rw [hv.imp]
    exact fun hγ => h v hv fun a ha => (List.mem_cons.1 ha).elim (fun h' => h' ▸ hγ) (hv' a)

/-- An inconsistent theory proves every sentence. -/
theorem Inconsistent.all {T : ModalTheory S} (h : T.Inconsistent) (φ : S) : T.Pr φ := by
  obtain ⟨ψ, h₁, h₂⟩ := h
  refine T.tc [ψ, T.neg ψ] (by simp [h₁, h₂]) fun v hv h => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hv.neg] at h
  exact absurd h.1 h.2

theorem box_mono {φ ψ : S} (h : T.Pr (T.imp φ ψ)) : T.Pr (T.imp (T.box φ) (T.box ψ)) :=
  T.mp (T.axK φ ψ) (T.nec h)

/-- The axiom 4 is derivable. -/
theorem four (φ : S) : T.Pr (T.imp (T.box φ) (T.box (T.box φ))) := by
  have h₁ := T.axT (T.neg (T.box φ))
  have h₂ := T.ax5 (T.neg (T.box φ))
  have h₃ : T.Pr (T.imp (T.neg (T.box (T.neg (T.box φ)))) (T.box φ)) :=
    T.tc [_] (List.forall_mem_singleton.2 (T.ax5 φ)) fun v hv h => by
      have h := List.forall_mem_singleton.1 h
      simp only [hv.neg, hv.imp] at h ⊢; tauto
  refine T.tc [_, _, _] (List.forall_mem_cons.2 ⟨h₁, List.forall_mem_cons.2 ⟨h₂,
    List.forall_mem_singleton.2 (T.box_mono h₃)⟩⟩) fun v hv h => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hv.neg,
    hv.imp] at h ⊢
  tauto

/-- "For every sentence `ψ`, S5 proves `□□ψ ∨ □¬□ψ`." -/
theorem box_noncontingent (ψ : S) :
    T.Pr (T.or (T.box (T.box ψ)) (T.box (T.neg (T.box ψ)))) := by
  refine T.tc [_, _] (List.forall_mem_cons.2 ⟨T.four ψ, List.forall_mem_singleton.2 (T.ax5 ψ)⟩)
    fun v hv h => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hv.neg,
    hv.imp, hv.or] at h ⊢
  tauto

/-! ### The principles for a predicate of goodness

`G φ` stands for the sentence `G(⌜φ⌝)`. -/

/-- (P_G): `□φ → G(⌜φ⌝)`. -/
def PG (G : S → S) : Prop := ∀ φ, T.Pr (T.imp (T.box φ) (G φ))
/-- (X_G): `¬(G(⌜φ⌝) ∧ G(⌜¬φ⌝))`. -/
def XG (G : S → S) : Prop := ∀ φ, T.Pr (T.neg (T.and (G φ) (G (T.neg φ))))
/-- (IP_G): `G(⌜φ⌝) → □G(⌜φ⌝)`. -/
def IPG (G : S → S) : Prop := ∀ φ, T.Pr (T.imp (G φ) (T.box (G φ)))

variable {T} {G : S → S}

/-- "The counterpart of the liar shows that `T` is inconsistent if it proves all three."  The hypothesis
`hl` is what the diagonal lemma provides. -/
theorem liar_argument (hP : T.PG G) (hX : T.XG G) (hIP : T.IPG G) {l : S}
    (hl : T.Pr (T.iff l (T.neg (G l)))) : T.Inconsistent := by
  -- the goodness of `λ` strictly implies `¬λ`
  have h₁ : T.Pr (T.imp (T.box (G l)) (T.box (T.neg l))) :=
    T.box_mono (T.tc [_] (List.forall_mem_singleton.2 hl) fun v hv h => by
      have h := List.forall_mem_singleton.1 h
      simp only [hv.neg, hv.imp, hv.iff] at h ⊢; tauto)
  -- `T ⊢ ¬G(⌜λ⌝)`
  have h₂ : T.Pr (T.neg (G l)) := by
    refine T.tc [_, _, _, _] (List.forall_mem_cons.2 ⟨hIP l, List.forall_mem_cons.2 ⟨h₁,
      List.forall_mem_cons.2 ⟨hP (T.neg l), List.forall_mem_singleton.2 (hX l)⟩⟩⟩) fun v hv h => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hv.neg,
      hv.imp, hv.and] at h ⊢
    tauto
  -- hence `T ⊢ λ`, `T ⊢ □λ` and `T ⊢ G(⌜λ⌝)`
  have h₃ : T.Pr l := T.tc [_, _] (List.forall_mem_cons.2 ⟨hl, List.forall_mem_singleton.2 h₂⟩)
    fun v hv h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hv.neg,
        hv.iff] at h
      tauto
  exact ⟨G l, T.mp (hP l) (T.nec h₃), h₂⟩

/-- The first step in the proof of Theorem 5.27, "the counterpart of Lemma 5.14, for every sentence":
`T ⊢ (□φ ∨ □¬φ) → (G(⌜φ⌝) ↔ φ)`. -/
theorem noncontingent (hP : T.PG G) (hX : T.XG G) (φ : S) :
    T.Pr (T.imp (T.or (T.box φ) (T.box (T.neg φ))) (T.iff (G φ) φ)) := by
  refine T.tc [_, _, _, _, _] (List.forall_mem_cons.2 ⟨hP φ, List.forall_mem_cons.2 ⟨hP (T.neg φ),
    List.forall_mem_cons.2 ⟨hX φ, List.forall_mem_cons.2 ⟨T.axT φ,
      List.forall_mem_singleton.2 (T.axT (T.neg φ))⟩⟩⟩⟩) fun v hv h => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hv.neg,
    hv.imp, hv.and, hv.or, hv.iff] at h ⊢
  tauto

/-- "With `□ψ` for `φ` we obtain `T ⊢ G(⌜□ψ⌝) ↔ □ψ`." -/
theorem good_box_iff (hP : T.PG G) (hX : T.XG G) (ψ : S) :
    T.Pr (T.iff (G (T.box ψ)) (T.box ψ)) :=
  T.mp (noncontingent hP hX (T.box ψ)) (T.box_noncontingent ψ)

/-- **Theorem 5.27 (Undefinability of Goodness)** [thm:undefinability], for an arbitrary language and with
the diagonal sentence `κ`, `T ⊢ κ ↔ ¬G(⌜□κ⌝)`, as a hypothesis. -/
theorem undefinability_from_diagonal (hP : T.PG G) (hX : T.XG G) {k : S}
    (hk : T.Pr (T.iff k (T.neg (G (T.box k))))) : T.Inconsistent := by
  -- `T ⊢ κ ↔ ¬□κ`, and `T ⊢ □κ → κ`; so `T ⊢ ¬□κ` and `T ⊢ κ`
  have h₁ : T.Pr (T.and (T.neg (T.box k)) k) := by
    refine T.tc [_, _, _] (List.forall_mem_cons.2 ⟨hk, List.forall_mem_cons.2 ⟨good_box_iff hP hX k,
      List.forall_mem_singleton.2 (T.axT k)⟩⟩) fun v hv h => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hv.neg,
      hv.imp, hv.and, hv.iff] at h ⊢
    tauto
  have h₂ : T.Pr k := T.tc [_] (List.forall_mem_singleton.2 h₁) fun v hv h =>
    ((hv.and _ _).1 (List.forall_mem_singleton.1 h)).2
  exact ⟨T.box k, T.nec h₂, T.tc [_] (List.forall_mem_singleton.2 h₁) fun v hv h =>
    ((hv.and _ _).1 (List.forall_mem_singleton.1 h)).1⟩

end ModalTheory

/-! ## A language with arithmetic -/

namespace Arith

/-! ### Theorem 5.27 -/

/-- The sentences of a theory of the kind described form a `ModalTheory`. -/
def Theory.modal {T : Fm → Prop} {R : Prop} (hT : Theory T R) :
    ModalTheory {φ : Fm // φ.Sentence} where
  neg φ := ⟨.neg φ.1, φ.2⟩
  imp φ ψ := ⟨.imp φ.1 ψ.1, fun x h => h.elim (φ.2 x) (ψ.2 x)⟩
  box φ := ⟨.box φ.1, φ.2⟩
  Pr φ := T φ.1
  taut φ h := hT.taut φ.1 fun v hv => h (fun a => v a.1) (fun a => hv.neg a.1) fun a b => hv.imp a.1 b.1
  mp := hT.mp
  axK φ ψ := hT.axK φ.1 ψ.1 φ.2 ψ.2
  axT φ := hT.axT φ.1 φ.2
  ax5 φ := hT.ax5 φ.1 φ.2
  nec {φ} := hT.nec φ.2

section Undefinability

variable {T : Fm → Prop} {R : Prop} (hT : Theory T R) {G : Fm} {x : ℕ}
include hT

/-- The sentence `λ` with `T ⊢ λ ↔ ¬G(⌜λ⌝)`: "it says of itself that it is not good". -/
theorem liar_sentence (hG : ∀ y, G.Free y → y = x) (hGx : G.Scope (Replaces T) x ∨ R) :
    ∃ l : Fm, l.Sentence ∧ T (.iff l (.neg (app G x l))) := by
  obtain ⟨l, h₁, h₂, -⟩ := diagonal_lemma hT (ψ := .neg G) hG hGx
  exact ⟨l, h₁, h₂⟩

/-- The sentence `κ` with `T ⊢ κ ↔ ¬G(⌜□κ⌝)`. -/
theorem necessity_liar_sentence (hG : ∀ y, G.Free y → y = x) (hGx : G.Scope (Replaces T) x ∨ R) :
    ∃ k : Fm, k.Sentence ∧ T (.iff k (.neg (app G x (.box k)))) := by
  -- `N` is the term that expresses the function which takes the code of `φ` to the code of `□φ`
  let N : Tm := tpr (.num 5) (tpr (.num 0) (.var x))
  have hN : ∀ y, N.Occurs y → y = x := fun y h => by
    rcases occurs_tpr h with h | h
    · exact absurd h (Tm.num_closed _ y)
    rcases occurs_tpr h with h | h
    · exact absurd h (Tm.num_closed _ y)
    · exact Eq.symm h
  obtain ⟨k, h₁, h₂, -⟩ := diagonal_lemma hT (ψ := .neg (G.subst x N)) (x := x)
    (fun y hy => (Fm.free_subst hy).elim (fun h => hG y h.1) (hN y)) (hGx.imp_left (Fm.Scope.subst hN))
  refine ⟨k, h₁, ?_⟩
  have h₃ : app (.neg (G.subst x N)) x k = .neg (G.subst x (N.subst x (quote k))) :=
    congrArg Fm.neg Fm.subst_subst
  have h₄ : (N.subst x (quote k)).value = (Fm.box k).code := by
    simp only [N, subst_tpr, value_tpr, Tm.subst_num, Tm.value_num, Tm.subst, ite_true, quote,
      Fm.code]
  have h₅ : T (.iff (G.subst x (N.subst x (quote k))) (app G x (.box k))) :=
    hGx.elim (fun h => hT.replace_iff_of_scope h (Tm.closed_subst (Tm.num_closed _) hN) h₄)
      fun h => hT.replace_iff (Or.inr h) (Tm.closed_subst (Tm.num_closed _) hN) h₄
  rw [h₃] at h₂
  refine hT.tc [_, _] (List.forall_mem_cons.2 ⟨h₂, List.forall_mem_singleton.2 h₅⟩) fun v hv h => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hv.neg,
    hv.iff] at h ⊢
  tauto

/-- "`T` is inconsistent if it proves all three" principles (P_G), (X_G) and (IP_G); the proof is the
argument with the sentence `λ`. -/
theorem three_principles_inconsistent (hG : ∀ y, G.Free y → y = x) (hGx : G.Scope (Replaces T) x ∨ R)
    (hP : ∀ φ : Fm, φ.Sentence → T (.imp (.box φ) (app G x φ)))
    (hX : ∀ φ : Fm, φ.Sentence → T (.neg (.and (app G x φ) (app G x (.neg φ)))))
    (hIP : ∀ φ : Fm, φ.Sentence → T (.imp (app G x φ) (.box (app G x φ)))) :
    ∃ φ : Fm, φ.Sentence ∧ T φ ∧ T (.neg φ) := by
  obtain ⟨l, hl, hl'⟩ := liar_sentence hT hG hGx
  obtain ⟨φ, h₁, h₂⟩ := ModalTheory.liar_argument (T := hT.modal)
    (G := fun φ => ⟨app G x φ.1, app_sentence hG _⟩) (fun φ => hP φ.1 φ.2) (fun φ => hX φ.1 φ.2)
    (fun φ => hIP φ.1 φ.2) (l := ⟨l, hl⟩) hl'
  exact ⟨φ.1, φ.2, h₁, h₂⟩

/-- **Theorem 5.27 (Undefinability of Goodness)** [thm:undefinability].  `G` has the one free variable `x`.
If `T` is consistent, it does not prove all instances of (P_G) and (X_G).  The hypothesis `hGx` concerns the
case in which `x` is free in `G` in the scope of operators.  It says that provably equivalent formulas may
replace each other there, or that `T` has the laws of instantiation and identity for all formulas.  The three
theorems that follow are special cases of the first condition. -/
theorem _root_.AL.theorem_5_27 (hG : ∀ y, G.Free y → y = x) (hGx : G.Scope (Replaces T) x ∨ R)
    (hcons : ¬ ∃ φ : Fm, T φ ∧ T (.neg φ)) :
    ¬ ((∀ φ : Fm, φ.Sentence → T (.imp (.box φ) (app G x φ))) ∧
      ∀ φ : Fm, φ.Sentence → T (.neg (.and (app G x φ) (app G x (.neg φ))))) := by
  rintro ⟨hP, hX⟩
  obtain ⟨k, hk, hk'⟩ := necessity_liar_sentence hT hG hGx
  obtain ⟨φ, h₁, h₂⟩ := ModalTheory.undefinability_from_diagonal (T := hT.modal)
    (G := fun φ => ⟨app G x φ.1, app_sentence hG _⟩) (fun φ => hP φ.1 φ.2) (fun φ => hX φ.1 φ.2)
    (k := ⟨k, hk⟩) hk'
  exact hcons ⟨φ.1, h₁, h₂⟩

/-- **Theorem 5.27 (Undefinability of Goodness)** [thm:undefinability], as the text states it: for theories
that are closed under the replacement of provably equivalent formulas in the scope of all operators.  It
holds for every formula `G(x)`. -/
theorem _root_.AL.theorem_5_27_replacement (hG : ∀ y, G.Free y → y = x) (hR : ∀ i, Replaces T i)
    (hcons : ¬ ∃ φ : Fm, T φ ∧ T (.neg φ)) :
    ¬ ((∀ φ : Fm, φ.Sentence → T (.imp (.box φ) (app G x φ))) ∧
      ∀ φ : Fm, φ.Sentence → T (.neg (.and (app G x φ) (app G x (.neg φ))))) :=
  theorem_5_27 hT hG (Or.inl (Fm.scope_of_forall hR)) hcons

/-- Theorem 5.27 for theories in which K and necessitation hold for all formulas, and not only for sentences.
In `G`, `x` may be in the scope of `□`, but of no other operator.  No law of identity is assumed there. -/
theorem _root_.AL.theorem_5_27_formulas (hG : ∀ y, G.Free y → y = x) (hGx : G.Scope (· = 0) x)
    (hK : ∀ φ ψ : Fm, T (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ))))
    (hN : ∀ φ : Fm, T φ → T (.box φ)) (hcons : ¬ ∃ φ : Fm, T φ ∧ T (.neg φ)) :
    ¬ ((∀ φ : Fm, φ.Sentence → T (.imp (.box φ) (app G x φ))) ∧
      ∀ φ : Fm, φ.Sentence → T (.neg (.and (app G x φ) (app G x (.neg φ))))) :=
  theorem_5_27 hT hG (Or.inl (hGx.mono fun i (hi : i = 0) => by
    rw [hi]; exact hT.replaces_of_mono hN hK)) hcons

/-- Theorem 5.27 for theories in which S5 and necessitation hold for all sentences, without the assumption
on replacement.  In `G`, `x` may be in the scope of `□`, but of no other operator, and where it is, no other
variable is free. -/
theorem _root_.AL.theorem_5_27_sentences (hG : ∀ y, G.Free y → y = x) (hGx : G.Scope (fun _ => False) x)
    (hcons : ¬ ∃ φ : Fm, T φ ∧ T (.neg φ)) :
    ¬ ((∀ φ : Fm, φ.Sentence → T (.imp (.box φ) (app G x φ))) ∧
      ∀ φ : Fm, φ.Sentence → T (.neg (.and (app G x φ) (app G x (.neg φ))))) :=
  theorem_5_27 hT hG (Or.inl (hGx.mono fun _ h => h.elim)) hcons

/-- In `T`, axioms of `AL` hold for all formulas of a language with arithmetic, in which the operators with
the indices 1, 2 and 3 are `δ`, `ε` and `η`.  The list contains only what Theorem 5.27 needs: necessitation,
K, EXT□, A4, and the consequence `η(φ) ↔ ¬δ(φ) ∧ ¬ε(φ)` of A1. -/
structure ExtendsAL (T : Fm → Prop) : Prop where
  nec : ∀ φ : Fm, T φ → T (.box φ)
  axK : ∀ φ ψ : Fm, T (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  ext : ∀ φ ψ : Fm, T (.imp (.box (.iff φ ψ)) (.iff (.op 1 φ) (.op 1 ψ)))
  a4 : ∀ φ : Fm, T (.iff (.op 2 φ) (.op 1 (.neg φ)))
  a1 : ∀ φ : Fm, T (.iff (.op 3 φ) (.and (.neg (.op 1 φ)) (.neg (.op 2 φ))))

/-- In an extension of `AL`, provably equivalent formulas may replace each other in the scope of all four
operators. -/
theorem ExtendsAL.replaces (hA : ExtendsAL T) : ∀ i ≤ 3, Replaces T i := by
  have h₁ : Replaces T 1 := hT.replaces_of_ext hA.nec hA.ext
  have h₂ : Replaces T 2 := fun φ ψ h =>
    hT.iff_trans (hT.iff_trans (hA.a4 φ) (h₁ _ _ (hT.tc₁ h fun v hv h => by
      simp only [hv.iff, hv.neg] at h ⊢; exact not_congr h))) (hT.iff_symm (hA.a4 ψ))
  have h₃ : Replaces T 3 := fun φ ψ h =>
    hT.iff_trans (hT.iff_trans (hA.a1 φ) (hT.tc₂ (h₁ _ _ h) (h₂ _ _ h) fun v hv h h' => by
      simp only [hv.iff, hv.and, hv.neg] at h h' ⊢; rw [h, h'])) (hT.iff_symm (hA.a1 ψ))
  intro i hi
  interval_cases i
  exacts [hT.replaces_of_mono hA.nec hA.axK, h₁, h₂, h₃]

/-- After Theorem 5.27: "If `AL` … is extended by arithmetic in this way, then no formula of the extended
language defines goodness for all sentences of that language", as long as it satisfies the two principles.
The axioms of `AL` hold for all formulas of the extended language, whose operators are `□`, `δ`, `ε`, `η`. -/
theorem _root_.AL.no_predicate_in_extended_AL (hA : ExtendsAL T) (hG : ∀ y, G.Free y → y = x)
    (hGx : G.Scope (· ≤ 3) x) (hcons : ¬ ∃ φ : Fm, T φ ∧ T (.neg φ)) :
    ¬ ((∀ φ : Fm, φ.Sentence → T (.imp (.box φ) (app G x φ))) ∧
      ∀ φ : Fm, φ.Sentence → T (.neg (.and (app G x φ) (app G x (.neg φ))))) :=
  theorem_5_27 hT hG (Or.inl (hGx.mono (hA.replaces hT))) hcons

/-- "Both principles are needed: the formula `x = x` satisfies (P_G), and `x ≠ x` satisfies (X_G)." -/
theorem both_principles_needed (x : ℕ) :
    (∀ φ : Fm, T (.imp (.box φ) (app (.eq (.var x) (.var x)) x φ))) ∧
      ∀ φ : Fm, T (.neg (.and (app (.neg (.eq (.var x) (.var x))) x φ)
        (app (.neg (.eq (.var x) (.var x))) x (.neg φ)))) := by
  have key : ∀ φ : Fm, app (.eq (.var x) (.var x)) x φ = .eq (quote φ) (quote φ) := fun φ => by
    simp [app, Fm.subst, Tm.subst]
  have key' : ∀ φ : Fm, app (.neg (.eq (.var x) (.var x))) x φ = .neg (.eq (quote φ) (quote φ)) :=
    fun φ => congrArg Fm.neg (key φ)
  refine ⟨fun φ => ?_, fun φ => ?_⟩
  · rw [key]
    exact hT.tc [_] (List.forall_mem_singleton.2 (hT.refl (quote φ))) fun v hv h => by
      rw [hv.imp]; exact fun _ => List.forall_mem_singleton.1 h
  · rw [key', key']
    exact hT.tc [_] (List.forall_mem_singleton.2 (hT.refl (quote φ))) fun v hv h => by
      have h := List.forall_mem_singleton.1 h
      simp only [hv.neg, hv.and]; tauto

end Undefinability

end Arith

end AL
