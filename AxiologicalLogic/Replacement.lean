import AxiologicalLogic.Undefinability

/-!
# Theorem 5.27 needs the replacement of provably equivalent formulas (Section 5.6.1)

The text assumes that the theory is closed under "the replacement of provably equivalent formulas".  Here is
why.  S5 for all sentences of the language, with modus ponens and necessitation, does not say how `□` behaves
in front of a formula with free variables, and it says nothing about operators other than `□`.  In two
consistent theories that satisfy these assumptions, but not the one on replacement, all instances of the
principles (P_G), (X_G) and (IP_G) are provable:

1. `sentences_not_enough`: S5 holds for all sentences, and `G(x)` is `∃y □R(x, y)`;
2. `formulas_not_enough`: S5 holds for all formulas, and `G(x)` is `O R(x)`, with a further operator `O`.

Both theories are theories of the natural numbers.  Operators do nothing there, with one exception: one
operator in front of `R(⌜χ⌝, …)` says that the sentence `χ` is true.  This definition of truth is not
circular, because the numeral `⌜χ⌝` has a greater code than `χ`.
-/

namespace AL

namespace Arith

theorem lt_pr (a b : ℕ) (h : 0 < a) : b < pr a b := by
  unfold pr; nlinarith [Nat.zero_le b, Nat.zero_le (a * b)]

theorem le_pr_left (a b : ℕ) : a ≤ pr a b := by unfold pr; omega

theorem le_pr_right (a b : ℕ) : b ≤ pr a b := by
  unfold pr; nlinarith [Nat.zero_le a, Nat.zero_le b, Nat.zero_le (a * b), Nat.le_mul_self b]

theorem code_lt_rel (χ : Fm) (i : ℕ) (ts : List Tm) :
    χ.code < (Fm.op i (.rel 0 (quote χ :: ts))).code := by
  have h₁ : χ.code ≤ (quote χ).code := by rw [quote, code_num]; omega
  have h₂ : (quote χ).code < codeList (quote χ :: ts) := Nat.lt_succ_of_le (le_pr_left _ _)
  exact ((h₁.trans_lt h₂).trans_le (le_pr_right 0 _)).trans ((lt_pr 1 _ one_pos).trans
    ((le_pr_right i _).trans_lt (lt_pr 5 _ (by norm_num))))

/-- The value of a term in the standard natural numbers. -/
def Tm.val (e : ℕ → ℕ) : Tm → ℕ
  | .var n => e n
  | .zero => 0
  | .succ t => t.val e + 1
  | .add s t => s.val e + t.val e
  | .mul s t => s.val e * t.val e

/-- Truth in the standard natural numbers under an assignment.  `R` is false of all numbers, and an operator
does nothing, with one exception: the operator with the index `j` in front of `R(⌜χ⌝, ts)` says that the
sentence `χ` is true. -/
def Std (j : ℕ) (ts : List Tm) : Fm → (ℕ → ℕ) → Prop
  | .eq s t, e => s.val e = t.val e
  | .rel _ _, _ => False
  | .neg φ, e => ¬ Std j ts φ e
  | .imp φ ψ, e => Std j ts φ e → Std j ts ψ e
  | .all x φ, e => ∀ n, Std j ts φ (Function.update e x n)
  | .op i φ, e => Std j ts φ e ∨
      i = j ∧ ∃ χ : Fm, ∃ _ : φ = .rel 0 (quote χ :: ts), χ.Sentence ∧ Std j ts χ e
termination_by φ => φ.code
decreasing_by
  · exact lt_pr 2 _ (by norm_num)
  · exact (le_pr_left _ _).trans_lt (lt_pr 3 _ (by norm_num))
  · exact (le_pr_right _ _).trans_lt (lt_pr 3 _ (by norm_num))
  · exact (le_pr_right _ _).trans_lt (lt_pr 4 _ (by norm_num))
  · exact (le_pr_right _ _).trans_lt (lt_pr 5 _ (by norm_num))
  · rename_i h; subst h; exact code_lt_rel χ _ _

section Std

variable {j : ℕ} {ts : List Tm}

theorem std_eq {s t : Tm} {e} : Std j ts (.eq s t) e ↔ s.val e = t.val e := by rw [Std]
theorem std_rel {i ts' e} : ¬ Std j ts (.rel i ts') e := by rw [Std]; exact id
theorem std_neg {φ : Fm} {e} : Std j ts (.neg φ) e ↔ ¬ Std j ts φ e := by rw [Std]
theorem std_imp {φ ψ : Fm} {e} : Std j ts (.imp φ ψ) e ↔ (Std j ts φ e → Std j ts ψ e) := by rw [Std]
theorem std_all {φ : Fm} {x e} :
    Std j ts (.all x φ) e ↔ ∀ n, Std j ts φ (Function.update e x n) := by rw [Std]
theorem std_op {φ : Fm} {i e} : Std j ts (.op i φ) e ↔ Std j ts φ e ∨
    i = j ∧ ∃ χ : Fm, ∃ _ : φ = .rel 0 (quote χ :: ts), χ.Sentence ∧ Std j ts χ e := by rw [Std]

theorem val_congr {t : Tm} {e e' : ℕ → ℕ} (h : ∀ x, t.Occurs x → e x = e' x) : t.val e = t.val e' := by
  induction t with
  | var n => exact h n rfl
  | zero => rfl
  | succ t ih => exact congrArg (· + 1) (ih h)
  | add s t ih₁ ih₂ =>
    exact congrArg₂ (· + ·) (ih₁ fun x hx => h x (Or.inl hx)) (ih₂ fun x hx => h x (Or.inr hx))
  | mul s t ih₁ ih₂ =>
    exact congrArg₂ (· * ·) (ih₁ fun x hx => h x (Or.inl hx)) (ih₂ fun x hx => h x (Or.inr hx))

theorem val_subst {t r : Tm} {x : ℕ} {e : ℕ → ℕ} :
    (t.subst x r).val e = t.val (Function.update e x (r.val e)) := by
  induction t with
  | var n => by_cases h : n = x <;> simp [Tm.subst, Tm.val, h]
  | zero => rfl
  | succ t ih => exact congrArg (· + 1) ih
  | add s t ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂
  | mul s t ih₁ ih₂ => exact congrArg₂ (· * ·) ih₁ ih₂

theorem std_congr (φ : Fm) {e e' : ℕ → ℕ} (h : ∀ x, φ.Free x → e x = e' x) :
    Std j ts φ e ↔ Std j ts φ e' := by
  match φ, h with
  | .eq s t, h =>
    rw [std_eq, std_eq, val_congr fun x hx => h x (Or.inl hx), val_congr fun x hx => h x (Or.inr hx)]
  | .rel i ts', _ => exact iff_of_false std_rel std_rel
  | .neg φ, h => rw [std_neg, std_neg, std_congr φ h]
  | .imp φ ψ, h =>
    rw [std_imp, std_imp, std_congr φ fun x hx => h x (Or.inl hx), std_congr ψ fun x hx => h x (Or.inr hx)]
  | .all y φ, h =>
    rw [std_all, std_all]
    refine forall_congr' fun n => std_congr φ fun x hx => ?_
    by_cases hxy : x = y
    · rw [hxy, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hxy, Function.update_of_ne hxy]
      exact h x ⟨fun h' => hxy h'.symm, hx⟩
  | .op i φ, h =>
    rw [std_op, std_op]
    refine or_congr (std_congr φ h) (and_congr_right fun _ => exists_congr fun χ => exists_congr
      fun hχ => and_congr_right fun hs => ?_)
    exact std_congr χ fun x hx => absurd hx (hs x)
termination_by φ.code
decreasing_by
  · exact lt_pr 2 _ (by norm_num)
  · exact (le_pr_left _ _).trans_lt (lt_pr 3 _ (by norm_num))
  · exact (le_pr_right _ _).trans_lt (lt_pr 3 _ (by norm_num))
  · exact (le_pr_right _ _).trans_lt (lt_pr 4 _ (by norm_num))
  · exact (le_pr_right _ _).trans_lt (lt_pr 5 _ (by norm_num))
  · subst hχ; exact code_lt_rel χ _ _

theorem std_sentence {φ : Fm} (h : φ.Sentence) (e e' : ℕ → ℕ) : Std j ts φ e ↔ Std j ts φ e' :=
  std_congr φ fun x hx => absurd hx (h x)

theorem num_inj {a b : ℕ} (h : Tm.num a = Tm.num b) : a = b := by
  have := congrArg Tm.value h
  rwa [Tm.value_num, Tm.value_num] at this

/-- The operator `j` in front of `R(⌜χ⌝, ts)` says that the sentence `χ` is true. -/
theorem std_special {χ : Fm} (hχ : χ.Sentence) {e} :
    Std j ts (.op j (.rel 0 (quote χ :: ts))) e ↔ Std j ts χ e := by
  rw [std_op]
  refine ⟨?_, fun h => Or.inr ⟨rfl, χ, rfl, hχ, h⟩⟩
  rintro (h | ⟨-, χ', h, -, h'⟩)
  · exact absurd h std_rel
  · have h₁ : quote χ = quote χ' := by simpa using h
    rwa [← Fm.code_injective (num_inj h₁)] at h'

theorem std_subst {φ : Fm} {x : ℕ} {r : Tm} (hr : r.Closed) (h : φ.Ext x) {e : ℕ → ℕ} :
    Std j ts (φ.subst x r) e ↔ Std j ts φ (Function.update e x (r.val e)) := by
  induction φ generalizing e with
  | eq s t => rw [Fm.subst, std_eq, std_eq, val_subst, val_subst]
  | rel i ts => exact iff_of_false std_rel std_rel
  | neg φ ih => rw [Fm.subst, std_neg, std_neg, ih h]
  | imp φ ψ ih₁ ih₂ => rw [Fm.subst, std_imp, std_imp, ih₁ h.1, ih₂ h.2]
  | all y φ ih =>
    by_cases hy : y = x
    · rw [Fm.subst, ite_eq_left hy, hy, std_all, std_all]
      refine forall_congr' fun d => ?_
      rw [Function.update_idem]
    · rw [Fm.subst, ite_eq_right hy, std_all, std_all]
      refine forall_congr' fun d => ?_
      rw [ih (h.resolve_left hy), Function.update_comm hy,
        val_congr (t := r) (e := Function.update e y d) (e' := e) fun z hz => absurd hz (hr z)]
  | op i φ ih =>
    rw [Fm.subst_of_not_free (φ := .op i φ) h]
    refine std_congr _ fun z hz => (Function.update_of_ne (fun hzx => h ?_) _ _).symm
    rwa [← hzx]

/-- If `□` does nothing in front of sentences, the formulas that are true under every assignment form a theory
of the kind described. -/
theorem std_theory (hbox : ∀ φ : Fm, φ.Sentence → ∀ e, Std j ts (.box φ) e ↔ Std j ts φ e) :
    Theory (fun φ => ∀ e, Std j ts φ e) False where
  taut φ h e := h (fun ψ => Std j ts ψ e) ⟨fun _ => std_neg, fun _ _ => std_imp⟩
  mp h₁ h₂ e := std_imp.1 (h₁ e) (h₂ e)
  gen x h e := std_all.2 fun _ => h _
  inst φ x t ht h e := std_imp.2 fun hφ => (std_subst ht (h.resolve_right id)).2 (std_all.1 hφ _)
  mono φ ψ x e := by
    simp only [std_imp, std_all]; exact fun h h' n => h n (h' n)
  distr φ ψ x hx e := by
    rw [std_imp, std_imp, std_all, std_all]
    intro h hφ n
    refine std_imp.1 (h n) ((std_congr φ fun y hy => ?_).2 hφ)
    refine Function.update_of_ne (fun hyx => hx ?_) _ _
    rwa [← hyx]
  refl t e := std_eq.2 rfl
  ident φ x t ht h e := by
    rw [std_imp, std_imp, std_eq, std_subst ht (h.resolve_right id)]
    intro he hφ
    have he' : e x = t.val e := he
    rwa [← he', Function.update_eq_self] at hφ
  arith φ hφ e := by
    simp only [robinson, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [std_all, std_neg, std_imp, std_eq, Tm.val, Function.update_self, ne_eq, zero_ne_one,
        not_false_eq_true, Function.update_of_ne]
    · omega
    · omega
    · intro m hm h; exact h (m - 1) (by omega)
    · omega
    · omega
    · intro m; exact Nat.mul_zero m
    · intro m n; exact Nat.mul_succ m n
  axK φ ψ hφ hψ e := by
    have hs : (Fm.imp φ ψ).Sentence := fun x hx => hx.elim (hφ x) (hψ x)
    rw [std_imp, std_imp, hbox φ hφ, hbox ψ hψ, hbox _ hs, std_imp]
    exact id
  axT φ hφ e := by rw [std_imp, hbox φ hφ]; exact id
  ax5 φ hφ e := by rw [std_imp, hbox (.neg (.box φ)) hφ]; exact id
  nec _ h e := std_op.2 (Or.inl (h e))

theorem std_consistent : ¬ ∃ φ : Fm, (∀ e, Std j ts φ e) ∧ ∀ e, Std j ts (.neg φ) e := by
  rintro ⟨φ, h₁, h₂⟩
  exact std_neg.1 (h₂ fun _ => 0) (h₁ _)

/-- If, for every sentence `φ`, `G(⌜φ⌝)` is true iff `φ` is, and `□` does nothing in front of sentences, then
all instances of the three principles are true. -/
theorem std_principles (hbox : ∀ φ : Fm, φ.Sentence → ∀ e, Std j ts (.box φ) e ↔ Std j ts φ e) {G : Fm}
    (hG : ∀ y, G.Free y → y = 0)
    (key : ∀ φ : Fm, φ.Sentence → ∀ e, Std j ts (app G 0 φ) e ↔ Std j ts φ e) :
    (∀ φ : Fm, φ.Sentence → ∀ e, Std j ts (.iff (app G 0 φ) φ) e) ∧
    (∀ φ : Fm, φ.Sentence → ∀ e, Std j ts (.imp (.box φ) (app G 0 φ)) e) ∧
    (∀ φ : Fm, φ.Sentence → ∀ e, Std j ts (.neg (.and (app G 0 φ) (app G 0 (.neg φ)))) e) ∧
    ∀ φ : Fm, φ.Sentence → ∀ e, Std j ts (.imp (app G 0 φ) (.box (app G 0 φ))) e := by
  have hv : ∀ e, Fm.BoolVal fun ψ => Std j ts ψ e := fun e => ⟨fun _ => std_neg, fun _ _ => std_imp⟩
  refine ⟨fun φ hφ e => ((hv e).iff _ _).2 (key φ hφ e), fun φ hφ e => ?_, fun φ hφ e => ?_,
    fun φ hφ e => ?_⟩
  · rw [std_imp, hbox φ hφ, key φ hφ]; exact id
  · rw [std_neg, (hv e).and, key φ hφ, key (.neg φ) hφ, std_neg]
    exact fun h => h.2 h.1
  · rw [std_imp, hbox _ (app_sentence hG φ)]; exact id

end Std

/-- **S5 for sentences is not enough for Theorem 5.27**, if a quantifier in `G` binds a variable in the scope
of `□`.  Let `G(x)` be `∃y □R(x, y)`.  There is a consistent theory `T` with classical predicate logic,
Robinson arithmetic, the axioms of S5 for all sentences and necessitation for all formulas that proves
`G(⌜φ⌝) ↔ φ` for every sentence `φ`, and so all instances of (P_G), (X_G) and (IP_G).  In `T`, the laws of
instantiation and identity are restricted to formulas in which the variable is not free in the scope of an
operator (the second argument of `Theory` is `False`). -/
theorem _root_.AL.sentences_not_enough : ∃ (T : Fm → Prop) (G : Fm), Theory T False ∧
    (∀ φ : Fm, T φ → T (.box φ)) ∧
    (¬ ∃ φ : Fm, T φ ∧ T (.neg φ)) ∧ (∀ y, G.Free y → y = 0) ∧
    (∀ φ : Fm, φ.Sentence → T (.iff (app G 0 φ) φ)) ∧
    (∀ φ : Fm, φ.Sentence → T (.imp (.box φ) (app G 0 φ))) ∧
    (∀ φ : Fm, φ.Sentence → T (.neg (.and (app G 0 φ) (app G 0 (.neg φ))))) ∧
    ∀ φ : Fm, φ.Sentence → T (.imp (app G 0 φ) (.box (app G 0 φ))) := by
  let G : Fm := .neg (.all 1 (.neg (.box (.rel 0 [.var 0, .var 1]))))
  have hG : ∀ y, G.Free y → y = 0 := by
    rintro y ⟨hy, t, ht, h⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact Eq.symm h
    · rw [List.mem_singleton.1 ht] at h; exact absurd h hy
  -- the exception concerns `□R(⌜χ⌝, y)`; these formulas are not sentences
  have hbox : ∀ φ : Fm, φ.Sentence → ∀ e, Std 0 [.var 1] (.box φ) e ↔ Std 0 [.var 1] φ e := by
    intro φ hφ e
    rw [std_op]
    refine or_iff_left ?_
    rintro ⟨-, χ, rfl, -⟩
    exact hφ 1 ⟨.var 1, by simp, rfl⟩
  have key : ∀ φ : Fm, φ.Sentence → ∀ e, Std 0 [.var 1] (app G 0 φ) e ↔ Std 0 [.var 1] φ e := by
    intro φ hφ e
    have h₁ : app G 0 φ = .neg (.all 1 (.neg (.box (.rel 0 [quote φ, .var 1])))) := by
      simp [G, app, Fm.subst, Tm.subst]
    simp only [h₁, std_neg, std_all, std_special hφ, not_forall, not_not]
    exact ⟨fun ⟨n, h⟩ => (std_sentence hφ _ _).1 h, fun h => ⟨0, (std_sentence hφ _ _).1 h⟩⟩
  exact ⟨fun φ => ∀ e, Std 0 [.var 1] φ e, G, std_theory hbox, fun φ h e => std_op.2 (Or.inl (h e)),
    std_consistent, hG, std_principles hbox hG key⟩

/-- **S5 for all formulas is not enough either**, if `x` is in the scope of an operator `O` other than `□` in
`G`.  Let `G(x)` be `O R(x)`.  There is a consistent theory `T` with classical predicate logic, Robinson
arithmetic, and the axioms of S5 and necessitation for all formulas that proves `G(⌜φ⌝) ↔ φ` for every
sentence `φ`, and so all instances of (P_G), (X_G) and (IP_G).  In `T`, provably equivalent formulas may not
replace each other in the scope of `O`, and the laws of instantiation and identity are restricted as in the
first example. -/
theorem _root_.AL.formulas_not_enough : ∃ (T : Fm → Prop) (G : Fm), Theory T False ∧
    (∀ φ ψ : Fm, T (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))) ∧
    (∀ φ : Fm, T (.imp (.box φ) φ)) ∧
    (∀ φ : Fm, T (.imp (.neg (.box φ)) (.box (.neg (.box φ))))) ∧
    (∀ φ : Fm, T φ → T (.box φ)) ∧
    (¬ ∃ φ : Fm, T φ ∧ T (.neg φ)) ∧ (∀ y, G.Free y → y = 0) ∧
    (∀ φ : Fm, φ.Sentence → T (.iff (app G 0 φ) φ)) ∧
    (∀ φ : Fm, φ.Sentence → T (.imp (.box φ) (app G 0 φ))) ∧
    (∀ φ : Fm, φ.Sentence → T (.neg (.and (app G 0 φ) (app G 0 (.neg φ))))) ∧
    ∀ φ : Fm, φ.Sentence → T (.imp (app G 0 φ) (.box (app G 0 φ))) := by
  let G : Fm := .op 1 (.rel 0 [.var 0])
  have hG : ∀ y, G.Free y → y = 0 := by
    rintro y ⟨t, ht, h⟩
    rw [List.mem_singleton.1 ht] at h; exact Eq.symm h
  -- the exception concerns the operator with the index 1
  have hbox : ∀ (φ : Fm) (e), Std 1 [] (.box φ) e ↔ Std 1 [] φ e := fun φ e =>
    std_op.trans (or_iff_left fun h => absurd h.1 zero_ne_one)
  have key : ∀ φ : Fm, φ.Sentence → ∀ e, Std 1 [] (app G 0 φ) e ↔ Std 1 [] φ e := by
    intro φ hφ e
    have h₁ : app G 0 φ = .op 1 (.rel 0 [quote φ]) := by simp [G, app, Fm.subst, Tm.subst]
    rw [h₁, std_special hφ]
  refine ⟨fun φ => ∀ e, Std 1 [] φ e, G, std_theory fun φ _ => hbox φ, fun φ ψ e => ?_, fun φ e => ?_,
    fun φ e => ?_, fun φ h e => (hbox φ e).2 (h e), std_consistent, hG,
    std_principles (fun φ _ => hbox φ) hG key⟩
  · rw [std_imp, std_imp, hbox, hbox, hbox, std_imp]; exact id
  · rw [std_imp, hbox]; exact id
  · rw [std_imp, hbox (.neg (.box φ))]; exact id

end Arith

end AL
