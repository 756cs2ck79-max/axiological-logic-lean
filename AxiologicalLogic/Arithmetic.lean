import AxiologicalLogic.Aggregation
import Mathlib.Logic.Function.Basic

/-!
# A language with arithmetic (Section 5.6.1)

`Arith.Fm` is a language with the vocabulary of arithmetic, `□`, countably many further sentential operators
(`δ`, `ε`, `η` and others) and countably many predicates of any number of places.  `Fm.code` assigns to each
formula its Gödel number, and `Arith.Theory` describes the theories of Section 5.6.1.  The last part shows
that they compute the values of closed terms.
-/

namespace AL

/-! ## A language with arithmetic -/

namespace Arith

/-- Terms: variables, `0`, successor, sum and product. -/
inductive Tm
  | var (n : ℕ)
  | zero
  | succ (t : Tm)
  | add (s t : Tm)
  | mul (s t : Tm)

/-- Formulas.  `rel i ts` applies the `i`-th predicate to a list of terms, `op 0` is `□`, and `op 1`,
`op 2`, … are further operators on formulas.  A predicate of goodness may be one of the predicates or a
complex formula. -/
inductive Fm
  | eq (s t : Tm)
  | rel (i : ℕ) (ts : List Tm)
  | neg (φ : Fm)
  | imp (φ ψ : Fm)
  | all (x : ℕ) (φ : Fm)
  | op (i : ℕ) (φ : Fm)

namespace Tm

/-- The numeral `S…S0` of `n`. -/
def num : ℕ → Tm
  | 0 => zero
  | n + 1 => succ (num n)

def Occurs (x : ℕ) : Tm → Prop
  | var n => n = x
  | zero => False
  | succ t => t.Occurs x
  | add s t => s.Occurs x ∨ t.Occurs x
  | mul s t => s.Occurs x ∨ t.Occurs x

def Closed (t : Tm) : Prop := ∀ x, ¬ t.Occurs x

/-- `t.subst x r` is the term `t` with `r` in the place of `x`. -/
def subst (x : ℕ) : Tm → Tm → Tm
  | var n, r => if n = x then r else var n
  | zero, _ => zero
  | succ t, r => succ (t.subst x r)
  | add s t, r => add (s.subst x r) (t.subst x r)
  | mul s t, r => mul (s.subst x r) (t.subst x r)

/-- The number that a closed term denotes. -/
def value : Tm → ℕ
  | var _ => 0
  | zero => 0
  | succ t => t.value + 1
  | add s t => s.value + t.value
  | mul s t => s.value * t.value

variable {x : ℕ} {r s t : Tm}

theorem num_closed (n : ℕ) : (num n).Closed := by
  intro x; induction n with
  | zero => exact id
  | succ n ih => exact ih

theorem Closed.add (hs : s.Closed) (ht : t.Closed) : (Tm.add s t).Closed :=
  fun x h => h.elim (hs x) (ht x)
theorem Closed.mul (hs : s.Closed) (ht : t.Closed) : (Tm.mul s t).Closed :=
  fun x h => h.elim (hs x) (ht x)

@[simp] theorem value_num (n : ℕ) : (num n).value = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

theorem subst_of_not_occurs (h : ¬ t.Occurs x) : t.subst x r = t := by
  induction t with
  | var n => exact ite_eq_right h
  | zero => rfl
  | succ t ih => exact congrArg succ (ih h)
  | add s t ih₁ ih₂ =>
    exact congrArg₂ add (ih₁ fun h' => h (Or.inl h')) (ih₂ fun h' => h (Or.inr h'))
  | mul s t ih₁ ih₂ =>
    exact congrArg₂ mul (ih₁ fun h' => h (Or.inl h')) (ih₂ fun h' => h (Or.inr h'))

@[simp] theorem subst_num (n : ℕ) : (num n).subst x r = num n := subst_of_not_occurs (num_closed n x)

theorem subst_subst : (t.subst x r).subst x s = t.subst x (r.subst x s) := by
  induction t with
  | var n =>
    by_cases h : n = x
    · simp [subst, h]
    · simp [subst, h]
  | zero => rfl
  | succ t ih => exact congrArg succ ih
  | add s t ih₁ ih₂ => exact congrArg₂ add ih₁ ih₂
  | mul s t ih₁ ih₂ => exact congrArg₂ mul ih₁ ih₂

@[simp] theorem subst_self : t.subst x (var x) = t := by
  induction t with
  | var n =>
    by_cases h : n = x
    · simp [subst, h]
    · simp [subst, h]
  | zero => rfl
  | succ t ih => exact congrArg succ ih
  | add s t ih₁ ih₂ => exact congrArg₂ add ih₁ ih₂
  | mul s t ih₁ ih₂ => exact congrArg₂ mul ih₁ ih₂

theorem occurs_subst {y : ℕ} (h : (t.subst x r).Occurs y) : (t.Occurs y ∧ y ≠ x) ∨ r.Occurs y := by
  induction t with
  | var n =>
    by_cases hn : n = x
    · simp only [subst, hn, ite_true] at h; exact Or.inr h
    · simp only [subst, hn, ite_false] at h
      exact Or.inl ⟨h, fun hy => hn (Eq.trans h hy)⟩
  | zero => exact h.elim
  | succ t ih => exact ih h
  | add s t ih₁ ih₂ | mul s t ih₁ ih₂ =>
    rcases h with h | h
    · exact (ih₁ h).imp_left fun h' => ⟨Or.inl h'.1, h'.2⟩
    · exact (ih₂ h).imp_left fun h' => ⟨Or.inr h'.1, h'.2⟩

theorem closed_subst (hr : r.Closed) (ht : ∀ y, t.Occurs y → y = x) : (t.subst x r).Closed :=
  fun y hy => (occurs_subst hy).elim (fun h => h.2 (ht y h.1)) (hr y)

end Tm

namespace Fm

/-- `x` has a free occurrence in the formula. -/
def Free (x : ℕ) : Fm → Prop
  | eq s t => s.Occurs x ∨ t.Occurs x
  | rel _ ts => ∃ t ∈ ts, t.Occurs x
  | neg φ => φ.Free x
  | imp φ ψ => φ.Free x ∨ ψ.Free x
  | all y φ => y ≠ x ∧ φ.Free x
  | op _ φ => φ.Free x

/-- Sentences are formulas without free variables. -/
def Sentence (φ : Fm) : Prop := ∀ x, ¬ φ.Free x

/-- `φ(r)`: the term `r` replaces the free occurrences of `x`.  It is used only for terms `r` in which no
variable but `x` occurs, so that no variable is captured. -/
def subst (x : ℕ) (r : Tm) : Fm → Fm
  | eq s t => eq (s.subst x r) (t.subst x r)
  | rel i ts => rel i (ts.map fun t => t.subst x r)
  | neg φ => neg (φ.subst x r)
  | imp φ ψ => imp (φ.subst x r) (ψ.subst x r)
  | all y φ => if y = x then all y φ else all y (φ.subst x r)
  | op i φ => op i (φ.subst x r)

/-- No free occurrence of `x` in `φ` is in the scope of an operator (`□`, `δ`, …). -/
def Ext (x : ℕ) : Fm → Prop
  | eq _ _ => True
  | rel _ _ => True
  | neg φ => φ.Ext x
  | imp φ ψ => φ.Ext x ∧ ψ.Ext x
  | all y φ => y = x ∨ φ.Ext x
  | op _ φ => ¬ φ.Free x

/-- `□φ` -/
abbrev box (φ : Fm) : Fm := op 0 φ
/-- `φ ∧ ψ` -/
def and (φ ψ : Fm) : Fm := neg (imp φ (neg ψ))
/-- `φ ↔ ψ` -/
def iff (φ ψ : Fm) : Fm := and (imp φ ψ) (imp ψ φ)

/-- Boolean valuations and tautologies. -/
structure BoolVal (v : Fm → Prop) : Prop where
  neg : ∀ φ, v (neg φ) ↔ ¬ v φ
  imp : ∀ φ ψ, v (imp φ ψ) ↔ (v φ → v ψ)

theorem BoolVal.and {v : Fm → Prop} (hv : BoolVal v) (φ ψ : Fm) : v (and φ ψ) ↔ v φ ∧ v ψ := by
  rw [Fm.and, hv.neg, hv.imp, hv.neg]; tauto
theorem BoolVal.iff {v : Fm → Prop} (hv : BoolVal v) (φ ψ : Fm) : v (iff φ ψ) ↔ (v φ ↔ v ψ) := by
  rw [Fm.iff, hv.and, hv.imp, hv.imp]; tauto

def Taut (φ : Fm) : Prop := ∀ v, BoolVal v → v φ

variable {x : ℕ} {r s : Tm} {φ : Fm}

theorem subst_of_not_free (h : ¬ φ.Free x) : φ.subst x r = φ := by
  induction φ with
  | eq s t =>
    exact congrArg₂ eq (Tm.subst_of_not_occurs fun h' => h (Or.inl h'))
      (Tm.subst_of_not_occurs fun h' => h (Or.inr h'))
  | rel i ts =>
    refine congrArg (rel i) ((List.map_congr_left fun t ht => ?_).trans (List.map_id ts))
    exact Tm.subst_of_not_occurs fun h' => h ⟨t, ht, h'⟩
  | neg φ ih => exact congrArg neg (ih h)
  | imp φ ψ ih₁ ih₂ =>
    exact congrArg₂ imp (ih₁ fun h' => h (Or.inl h')) (ih₂ fun h' => h (Or.inr h'))
  | all y φ ih =>
    by_cases hy : y = x
    · exact ite_eq_left hy
    · exact (ite_eq_right hy).trans (congrArg (all y) (ih fun h' => h ⟨hy, h'⟩))
  | op i φ ih => exact congrArg (op i) (ih h)

theorem subst_subst : (φ.subst x r).subst x s = φ.subst x (r.subst x s) := by
  induction φ with
  | eq s t => exact congrArg₂ eq Tm.subst_subst Tm.subst_subst
  | rel i ts =>
    refine congrArg (rel i) ?_
    rw [List.map_map]
    exact List.map_congr_left fun t _ => Tm.subst_subst
  | neg φ ih => exact congrArg neg ih
  | imp φ ψ ih₁ ih₂ => exact congrArg₂ imp ih₁ ih₂
  | all y φ ih => by_cases hy : y = x <;> simp [subst, hy, ih]
  | op i φ ih => exact congrArg (op i) ih

theorem free_subst {y : ℕ} (h : (φ.subst x r).Free y) : (φ.Free y ∧ y ≠ x) ∨ r.Occurs y := by
  induction φ with
  | eq s t =>
    rcases h with h | h
    · exact (Tm.occurs_subst h).imp_left fun h' => ⟨Or.inl h'.1, h'.2⟩
    · exact (Tm.occurs_subst h).imp_left fun h' => ⟨Or.inr h'.1, h'.2⟩
  | rel i ts =>
    obtain ⟨t', ht', h⟩ := h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
    exact (Tm.occurs_subst h).imp_left fun h' => ⟨⟨t, ht, h'.1⟩, h'.2⟩
  | neg φ ih => exact ih h
  | imp φ ψ ih₁ ih₂ =>
    rcases h with h | h
    · exact (ih₁ h).imp_left fun h' => ⟨Or.inl h'.1, h'.2⟩
    · exact (ih₂ h).imp_left fun h' => ⟨Or.inr h'.1, h'.2⟩
  | all z φ ih =>
    by_cases hz : z = x
    · rw [subst, ite_eq_left hz] at h
      exact Or.inl ⟨h, fun hy => h.1 (hz.trans hy.symm)⟩
    · rw [subst, ite_eq_right hz] at h
      exact (ih h.2).imp_left fun h' => ⟨⟨h.1, h'.1⟩, h'.2⟩
  | op i φ ih => exact ih h

/-- If only `x` is free in `φ` and `r` is closed, `φ(r)` is a sentence. -/
theorem sentence_subst (hφ : ∀ y, φ.Free y → y = x) (hr : r.Closed) : (φ.subst x r).Sentence :=
  fun y hy => (free_subst hy).elim (fun h => h.2 (hφ y h.1)) (hr y)

theorem ext_subst (h : φ.Ext x) : (φ.subst x r).Ext x := by
  induction φ with
  | eq | rel => trivial
  | neg φ ih => exact ih h
  | imp φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all y φ ih =>
    by_cases hy : y = x
    · rw [subst, ite_eq_left hy]; exact Or.inl hy
    · rw [subst, ite_eq_right hy]; exact Or.inr (ih (h.resolve_left hy))
  | op i φ ih => change ¬ (φ.subst x r).Free x; rwa [subst_of_not_free h]

end Fm

/-! ### Codes

A pairing function that is a polynomial, and a coding in which the numeral of `n` has the code `2n`.  The
code of `∀x(x = n → φ)` is then a polynomial in `n` and the code of `φ`, so that the function that the
diagonal lemma needs is given by a term of the language. -/

/-- The pairing function `(a + b)² + a`. -/
def pr (a b : ℕ) : ℕ := (a + b) * (a + b) + a

theorem pr_inj {a b c d : ℕ} (h : pr a b = pr c d) : a = c ∧ b = d := by
  unfold pr at h
  have key : a + b = c + d := by
    rcases Nat.lt_trichotomy (a + b) (c + d) with hl | he | hl
    · exfalso
      have := Nat.mul_le_mul hl hl
      nlinarith
    · exact he
    · exfalso
      have := Nat.mul_le_mul hl hl
      nlinarith
  rw [key] at h
  omega

def Tm.code : Tm → ℕ
  | .var n => 2 * pr 0 n + 1
  | .zero => 0
  | .succ t => if t.code % 2 = 0 then t.code + 2 else 2 * pr 1 t.code + 1
  | .add s t => 2 * pr 2 (pr s.code t.code) + 1
  | .mul s t => 2 * pr 3 (pr s.code t.code) + 1

def codeList : List Tm → ℕ
  | [] => 0
  | t :: ts => pr t.code (codeList ts) + 1

/-- The Gödel number of a formula. -/
def Fm.code : Fm → ℕ
  | .eq s t => pr 0 (pr s.code t.code)
  | .rel i ts => pr 1 (pr i (codeList ts))
  | .neg φ => pr 2 φ.code
  | .imp φ ψ => pr 3 (pr φ.code ψ.code)
  | .all x φ => pr 4 (pr x φ.code)
  | .op i φ => pr 5 (pr i φ.code)

theorem code_num (n : ℕ) : (Tm.num n).code = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if (Tm.num n).code % 2 = 0 then (Tm.num n).code + 2 else _) = _
    rw [ih, ite_eq_left (by omega)]; omega

theorem Tm.code_injective : Function.Injective Tm.code := by
  intro s
  induction s with
  | var n =>
    intro t h
    cases t with
    | var m =>
      have : pr 0 n = pr 0 m := by simp only [Tm.code] at h; omega
      rw [(pr_inj this).2]
    | zero => simp only [Tm.code] at h; omega
    | succ t =>
      simp only [Tm.code] at h
      split at h
      · omega
      · have : pr 0 n = pr 1 t.code := by omega
        exact absurd (pr_inj this).1 (by decide)
    | add s t =>
      have : pr 0 n = pr 2 (pr s.code t.code) := by simp only [Tm.code] at h; omega
      exact absurd (pr_inj this).1 (by decide)
    | mul s t =>
      have : pr 0 n = pr 3 (pr s.code t.code) := by simp only [Tm.code] at h; omega
      exact absurd (pr_inj this).1 (by decide)
  | zero =>
    intro t h
    cases t with
    | zero => rfl
    | succ t => simp only [Tm.code] at h; split at h <;> omega
    | var | add | mul => simp only [Tm.code] at h; omega
  | succ s ih =>
    intro t h
    cases t with
    | var m =>
      simp only [Tm.code] at h
      split at h
      · omega
      · have : pr 1 s.code = pr 0 m := by omega
        exact absurd (pr_inj this).1 (by decide)
    | zero => simp only [Tm.code] at h; split at h <;> omega
    | succ t =>
      refine congrArg Tm.succ (ih ?_)
      simp only [Tm.code] at h
      split at h <;> split at h
      · omega
      · omega
      · omega
      · have : pr 1 s.code = pr 1 t.code := by omega
        exact (pr_inj this).2
    | add s' t =>
      simp only [Tm.code] at h
      split at h
      · omega
      · have : pr 1 s.code = pr 2 (pr s'.code t.code) := by omega
        exact absurd (pr_inj this).1 (by decide)
    | mul s' t =>
      simp only [Tm.code] at h
      split at h
      · omega
      · have : pr 1 s.code = pr 3 (pr s'.code t.code) := by omega
        exact absurd (pr_inj this).1 (by decide)
  | add s₁ s₂ ih₁ ih₂ =>
    intro t h
    cases t with
    | var m =>
      have : pr 2 (pr s₁.code s₂.code) = pr 0 m := by simp only [Tm.code] at h; omega
      exact absurd (pr_inj this).1 (by decide)
    | zero => simp only [Tm.code] at h; omega
    | succ t =>
      simp only [Tm.code] at h
      split at h
      · omega
      · have : pr 2 (pr s₁.code s₂.code) = pr 1 t.code := by omega
        exact absurd (pr_inj this).1 (by decide)
    | add t₁ t₂ =>
      have : pr 2 (pr s₁.code s₂.code) = pr 2 (pr t₁.code t₂.code) := by
        simp only [Tm.code] at h; omega
      have := pr_inj (pr_inj this).2
      rw [ih₁ this.1, ih₂ this.2]
    | mul t₁ t₂ =>
      have : pr 2 (pr s₁.code s₂.code) = pr 3 (pr t₁.code t₂.code) := by
        simp only [Tm.code] at h; omega
      exact absurd (pr_inj this).1 (by decide)
  | mul s₁ s₂ ih₁ ih₂ =>
    intro t h
    cases t with
    | var m =>
      have : pr 3 (pr s₁.code s₂.code) = pr 0 m := by simp only [Tm.code] at h; omega
      exact absurd (pr_inj this).1 (by decide)
    | zero => simp only [Tm.code] at h; omega
    | succ t =>
      simp only [Tm.code] at h
      split at h
      · omega
      · have : pr 3 (pr s₁.code s₂.code) = pr 1 t.code := by omega
        exact absurd (pr_inj this).1 (by decide)
    | add t₁ t₂ =>
      have : pr 3 (pr s₁.code s₂.code) = pr 2 (pr t₁.code t₂.code) := by
        simp only [Tm.code] at h; omega
      exact absurd (pr_inj this).1 (by decide)
    | mul t₁ t₂ =>
      have : pr 3 (pr s₁.code s₂.code) = pr 3 (pr t₁.code t₂.code) := by
        simp only [Tm.code] at h; omega
      have := pr_inj (pr_inj this).2
      rw [ih₁ this.1, ih₂ this.2]

theorem codeList_injective : Function.Injective codeList := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons t ts => simp only [codeList] at h; omega
  | cons t ts ih =>
    intro l' h
    cases l' with
    | nil => simp only [codeList] at h; omega
    | cons t' ts' =>
      have h' := pr_inj (Nat.succ.inj h)
      rw [Tm.code_injective h'.1, ih h'.2]

/-- Different formulas have different codes. -/
theorem Fm.code_injective : Function.Injective Fm.code := by
  intro φ
  induction φ with
  | eq s t =>
    intro ψ h
    cases ψ with
    | eq s' t' =>
      have h' := pr_inj (pr_inj h).2
      rw [Tm.code_injective h'.1, Tm.code_injective h'.2]
    | rel | neg | imp | all | op => exact absurd (pr_inj h).1 (by decide)
  | rel i ts =>
    intro ψ h
    cases ψ with
    | rel j ts' =>
      have h' := pr_inj (pr_inj h).2
      rw [h'.1, codeList_injective h'.2]
    | eq | neg | imp | all | op => exact absurd (pr_inj h).1 (by decide)
  | neg φ ih =>
    intro ψ h
    cases ψ with
    | neg ψ => rw [ih (pr_inj h).2]
    | eq | rel | imp | all | op => exact absurd (pr_inj h).1 (by decide)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ with
    | imp ψ₁ ψ₂ =>
      have h' := pr_inj (pr_inj h).2
      rw [ih₁ h'.1, ih₂ h'.2]
    | eq | rel | neg | all | op => exact absurd (pr_inj h).1 (by decide)
  | all x φ ih =>
    intro ψ h
    cases ψ with
    | all y ψ =>
      have h' := pr_inj (pr_inj h).2
      rw [h'.1, ih h'.2]
    | eq | rel | neg | imp | op => exact absurd (pr_inj h).1 (by decide)
  | op i φ ih =>
    intro ψ h
    cases ψ with
    | op j ψ =>
      have h' := pr_inj (pr_inj h).2
      rw [h'.1, ih h'.2]
    | eq | rel | neg | imp | all => exact absurd (pr_inj h).1 (by decide)

/-- The name `⌜φ⌝` of a formula: the numeral of its code. -/
def quote (φ : Fm) : Tm := .num φ.code

/-- `G(⌜φ⌝)`, for a formula `G` with the free variable `x`. -/
def app (G : Fm) (x : ℕ) (φ : Fm) : Fm := G.subst x (quote φ)

theorem app_sentence {G : Fm} {x : ℕ} (hG : ∀ y, G.Free y → y = x) (φ : Fm) : (app G x φ).Sentence :=
  Fm.sentence_subst hG (Tm.num_closed _)

/-! ### Theories -/

/-- The axioms of Robinson arithmetic. -/
def robinson : List Fm :=
  [ .all 0 (.neg (.eq (.succ (.var 0)) .zero)),
    .all 0 (.all 1 (.imp (.eq (.succ (.var 0)) (.succ (.var 1))) (.eq (.var 0) (.var 1)))),
    .all 0 (.imp (.neg (.eq (.var 0) .zero)) (.neg (.all 1 (.neg (.eq (.var 0) (.succ (.var 1))))))),
    .all 0 (.eq (.add (.var 0) .zero) (.var 0)),
    .all 0 (.all 1 (.eq (.add (.var 0) (.succ (.var 1))) (.succ (.add (.var 0) (.var 1))))),
    .all 0 (.eq (.mul (.var 0) .zero) .zero),
    .all 0 (.all 1 (.eq (.mul (.var 0) (.succ (.var 1))) (.add (.mul (.var 0) (.var 1)) (.var 0)))) ]

/-- The theories of Section 5.6.1.  `T` contains classical first-order logic with identity, Robinson
arithmetic, and the axioms of S5 for all sentences; it is closed under modus ponens, generalization and,
for sentences, necessitation.

Instantiation and the law of identity, `x = t → (φ(t) → φ(x))`, are assumed for closed terms `t` and for
the formulas `φ` in which `x` is not free in the scope of an operator.  `R` states whether they are
assumed for all formulas, as is usual if the terms are rigid.  The text does not say which of these laws
it assumes; Theorem 5.27 is proved without `R` (`theorem_5_27_replacement`). -/
structure Theory (T : Fm → Prop) (R : Prop) : Prop where
  taut : ∀ φ : Fm, φ.Taut → T φ
  mp : ∀ {φ ψ : Fm}, T (.imp φ ψ) → T φ → T ψ
  gen : ∀ {φ : Fm} (x : ℕ), T φ → T (.all x φ)
  inst : ∀ (φ : Fm) (x : ℕ) (t : Tm), t.Closed → φ.Ext x ∨ R → T (.imp (.all x φ) (φ.subst x t))
  mono : ∀ (φ ψ : Fm) (x : ℕ), T (.imp (.all x (.imp φ ψ)) (.imp (.all x φ) (.all x ψ)))
  distr : ∀ (φ ψ : Fm) (x : ℕ), ¬ φ.Free x → T (.imp (.all x (.imp φ ψ)) (.imp φ (.all x ψ)))
  refl : ∀ t : Tm, T (.eq t t)
  ident : ∀ (φ : Fm) (x : ℕ) (t : Tm), t.Closed → φ.Ext x ∨ R →
    T (.imp (.eq (.var x) t) (.imp (φ.subst x t) φ))
  arith : ∀ φ ∈ robinson, T φ
  axK : ∀ φ ψ : Fm, φ.Sentence → ψ.Sentence →
    T (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  axT : ∀ φ : Fm, φ.Sentence → T (.imp (.box φ) φ)
  ax5 : ∀ φ : Fm, φ.Sentence → T (.imp (.neg (.box φ)) (.box (.neg (.box φ))))
  nec : ∀ {φ : Fm}, φ.Sentence → T φ → T (.box φ)

namespace Theory

variable {T : Fm → Prop} {R : Prop} (hT : Theory T R)
include hT

/-- Tautological consequences. -/
theorem tc (Γ : List Fm) (hΓ : ∀ γ ∈ Γ, T γ) {φ : Fm}
    (h : ∀ v, Fm.BoolVal v → (∀ γ ∈ Γ, v γ) → v φ) : T φ := by
  induction Γ generalizing φ with
  | nil => exact hT.taut φ fun v hv => h v hv (by simp)
  | cons γ Γ ih =>
    refine hT.mp (ih (fun a ha => hΓ a (List.mem_cons_of_mem _ ha)) fun v hv hv' => ?_)
      (hΓ γ List.mem_cons_self)
    rw [hv.imp]
    exact fun hγ => h v hv fun a ha => (List.mem_cons.1 ha).elim (fun h' => h' ▸ hγ) (hv' a)

/-! #### Identity and arithmetic -/

variable {s t r s' t' : Tm}

/-- `s = t → (ψ(t) → ψ(s))` for closed terms. -/
theorem replace (ψ : Fm) (x : ℕ) (hs : s.Closed) (ht : t.Closed) (h : ψ.Ext x ∨ R) :
    T (.imp (.eq s t) (.imp (ψ.subst x t) (ψ.subst x s))) := by
  have h₁ := hT.mp (hT.inst (.imp (.eq (.var x) t) (.imp (ψ.subst x t) ψ)) x s hs
    (h.imp_left fun h' => ⟨trivial, Fm.ext_subst h', h'⟩)) (hT.gen x (hT.ident ψ x t ht h))
  have h₂ : (Fm.imp (.eq (.var x) t) (.imp (ψ.subst x t) ψ)).subst x s =
      .imp (.eq s t) (.imp (ψ.subst x t) (ψ.subst x s)) := by
    have h₃ : ¬ (ψ.subst x t).Free x := fun hx =>
      (Fm.free_subst hx).elim (fun h' => h'.2 rfl) (ht x)
    simp [Fm.subst, Tm.subst, Tm.subst_of_not_occurs (ht x), Fm.subst_of_not_free h₃]
  exact h₂ ▸ h₁

theorem symm (hs : s.Closed) (ht : t.Closed) (h : T (.eq s t)) : T (.eq t s) := by
  have := hT.replace (.eq t (.var 0)) 0 hs ht (Or.inl trivial)
  simp only [Fm.subst, Tm.subst, Tm.subst_of_not_occurs (ht 0), ite_true] at this
  exact hT.mp (hT.mp this h) (hT.refl t)

theorem trans (hs : s.Closed) (ht : t.Closed) (hr : r.Closed) (h₁ : T (.eq s t)) (h₂ : T (.eq t r)) :
    T (.eq s r) := by
  have := hT.replace (.eq (.var 0) r) 0 hs ht (Or.inl trivial)
  simp only [Fm.subst, Tm.subst, Tm.subst_of_not_occurs (hr 0), ite_true] at this
  exact hT.mp (hT.mp this h₁) h₂

theorem congr_succ (hs : s.Closed) (ht : t.Closed) (h : T (.eq s t)) :
    T (.eq (.succ s) (.succ t)) := by
  have := hT.replace (.eq (.succ (.var 0)) (.succ t)) 0 hs ht (Or.inl trivial)
  simp only [Fm.subst, Tm.subst, Tm.subst_of_not_occurs (ht 0), ite_true] at this
  exact hT.mp (hT.mp this h) (hT.refl _)

theorem congr_add (hs : s.Closed) (hs' : s'.Closed) (ht : t.Closed) (ht' : t'.Closed)
    (h₁ : T (.eq s s')) (h₂ : T (.eq t t')) : T (.eq (.add s t) (.add s' t')) := by
  have h₃ := hT.replace (.eq (.add (.var 0) t) (.add s' t)) 0 hs hs' (Or.inl trivial)
  have h₄ := hT.replace (.eq (.add s' (.var 0)) (.add s' t')) 0 ht ht' (Or.inl trivial)
  simp only [Fm.subst, Tm.subst, Tm.subst_of_not_occurs (hs' 0), Tm.subst_of_not_occurs (ht 0),
    Tm.subst_of_not_occurs (ht' 0), ite_true] at h₃ h₄
  exact hT.trans (hs.add ht) (hs'.add ht) (hs'.add ht') (hT.mp (hT.mp h₃ h₁) (hT.refl _))
    (hT.mp (hT.mp h₄ h₂) (hT.refl _))

theorem congr_mul (hs : s.Closed) (hs' : s'.Closed) (ht : t.Closed) (ht' : t'.Closed)
    (h₁ : T (.eq s s')) (h₂ : T (.eq t t')) : T (.eq (.mul s t) (.mul s' t')) := by
  have h₃ := hT.replace (.eq (.mul (.var 0) t) (.mul s' t)) 0 hs hs' (Or.inl trivial)
  have h₄ := hT.replace (.eq (.mul s' (.var 0)) (.mul s' t')) 0 ht ht' (Or.inl trivial)
  simp only [Fm.subst, Tm.subst, Tm.subst_of_not_occurs (hs' 0), Tm.subst_of_not_occurs (ht 0),
    Tm.subst_of_not_occurs (ht' 0), ite_true] at h₃ h₄
  exact hT.trans (hs.mul ht) (hs'.mul ht) (hs'.mul ht') (hT.mp (hT.mp h₃ h₁) (hT.refl _))
    (hT.mp (hT.mp h₄ h₂) (hT.refl _))

theorem inst₁ {φ : Fm} (h : T (.all 0 φ)) (hφ : φ.Ext 0) (hs : s.Closed) : T (φ.subst 0 s) :=
  hT.mp (hT.inst _ 0 s hs (Or.inl hφ)) h

theorem inst₂ {φ : Fm} (h : T (.all 0 (.all 1 φ))) (h₀ : φ.Ext 0) (hs : s.Closed)
    (ht : t.Closed) (h₁ : (φ.subst 0 s).Ext 1) : T ((φ.subst 0 s).subst 1 t) := by
  have h₂ := hT.inst₁ h (Or.inr h₀) hs
  exact hT.mp (hT.inst _ 1 t ht (Or.inl h₁)) h₂

theorem add_zero (hs : s.Closed) : T (.eq (.add s .zero) s) :=
  hT.inst₁ (φ := .eq (.add (.var 0) .zero) (.var 0)) (hT.arith _ (by simp [robinson])) trivial hs

theorem add_succ (hs : s.Closed) (ht : t.Closed) :
    T (.eq (.add s (.succ t)) (.succ (.add s t))) := by
  have := hT.inst₂ (hT.arith (.all 0 (.all 1 (.eq (.add (.var 0) (.succ (.var 1)))
    (.succ (.add (.var 0) (.var 1)))))) (by simp [robinson])) trivial hs ht trivial
  simpa [Fm.subst, Tm.subst, Tm.subst_of_not_occurs (hs 1)] using this

theorem mul_zero (hs : s.Closed) : T (.eq (.mul s .zero) .zero) :=
  hT.inst₁ (φ := .eq (.mul (.var 0) .zero) .zero) (hT.arith _ (by simp [robinson])) trivial hs

theorem mul_succ (hs : s.Closed) (ht : t.Closed) :
    T (.eq (.mul s (.succ t)) (.add (.mul s t) s)) := by
  have := hT.inst₂ (hT.arith (.all 0 (.all 1 (.eq (.mul (.var 0) (.succ (.var 1)))
    (.add (.mul (.var 0) (.var 1)) (.var 0))))) (by simp [robinson])) trivial hs ht trivial
  simpa [Fm.subst, Tm.subst, Tm.subst_of_not_occurs (hs 1)] using this

theorem num_add (m n : ℕ) : T (.eq (.add (.num m) (.num n)) (.num (m + n))) := by
  have hm := Tm.num_closed m
  induction n with
  | zero => exact hT.add_zero hm
  | succ n ih =>
    have hn := Tm.num_closed n
    have hmn : (Tm.succ (.add (.num m) (.num n))).Closed := hm.add hn
    exact hT.trans (hm.add (Tm.num_closed (n + 1))) hmn (Tm.num_closed (m + n + 1))
      (hT.add_succ hm hn) (hT.congr_succ (hm.add hn) (Tm.num_closed _) ih)

theorem num_mul (m n : ℕ) : T (.eq (.mul (.num m) (.num n)) (.num (m * n))) := by
  have hm := Tm.num_closed m
  induction n with
  | zero => exact hT.mul_zero hm
  | succ n ih =>
    have hn := Tm.num_closed n
    have hmn := hm.mul hn
    exact hT.trans (hm.mul (Tm.num_closed (n + 1))) (hmn.add hm) (Tm.num_closed (m * n + m))
      (hT.mul_succ hm hn) (hT.trans (hmn.add hm) ((Tm.num_closed (m * n)).add hm) (Tm.num_closed _)
        (hT.congr_add hmn (Tm.num_closed _) hm hm ih (hT.refl _)) (hT.num_add (m * n) m))

/-- `T` proves of each closed term which number it denotes. -/
theorem eval (ht : t.Closed) : T (.eq t (.num t.value)) := by
  induction t with
  | var n => exact absurd rfl (ht n)
  | zero => exact hT.refl _
  | succ t ih => exact hT.congr_succ ht (Tm.num_closed _) (ih ht)
  | add s t ih₁ ih₂ =>
    have hs : s.Closed := fun x h => ht x (Or.inl h)
    have ht' : t.Closed := fun x h => ht x (Or.inr h)
    exact hT.trans ht ((Tm.num_closed s.value).add (Tm.num_closed t.value)) (Tm.num_closed _)
      (hT.congr_add hs (Tm.num_closed _) ht' (Tm.num_closed _) (ih₁ hs) (ih₂ ht')) (hT.num_add _ _)
  | mul s t ih₁ ih₂ =>
    have hs : s.Closed := fun x h => ht x (Or.inl h)
    have ht' : t.Closed := fun x h => ht x (Or.inr h)
    exact hT.trans ht ((Tm.num_closed s.value).mul (Tm.num_closed t.value)) (Tm.num_closed _)
      (hT.congr_mul hs (Tm.num_closed _) ht' (Tm.num_closed _) (ih₁ hs) (ih₂ ht')) (hT.num_mul _ _)

/-- `T ⊢ ψ(s) ↔ ψ(n)` if the closed term `s` denotes `n`. -/
theorem replace_iff {ψ : Fm} {x : ℕ} (h : ψ.Ext x ∨ R) (hs : s.Closed) {n : ℕ} (hn : s.value = n) :
    T (.iff (ψ.subst x s) (ψ.subst x (.num n))) := by
  have h₁ : T (.eq s (.num n)) := hn ▸ hT.eval hs
  have h₂ := hT.mp (hT.replace ψ x hs (Tm.num_closed n) h) h₁
  have h₃ := hT.mp (hT.replace ψ x (Tm.num_closed n) hs h) (hT.symm hs (Tm.num_closed n) h₁)
  refine hT.tc [_, _] (List.forall_mem_cons.2 ⟨h₂, List.forall_mem_singleton.2 h₃⟩) fun v hv h => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hv.imp,
    hv.iff] at h ⊢
  tauto

end Theory

end Arith

end AL
