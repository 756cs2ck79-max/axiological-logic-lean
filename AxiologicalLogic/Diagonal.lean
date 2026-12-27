import AxiologicalLogic.Arithmetic

/-!
# The diagonal lemma for a language with operators (Section 5.6.1)

"By the diagonal lemma … there is a sentence `λ` such that `T ⊢ λ ↔ ¬G(⌜λ⌝)`."  The usual proof uses the
laws of instantiation and identity for `G(x)`.  If `x` is free in `G` in the scope of `□`, these laws are an
additional assumption (`diagonal_lemma_of_identity`).  It can be avoided: it is enough that provably
equivalent formulas may replace each other in the scope of the operators in which `x` is free
(`diagonal_lemma_of_replacement`), and for `□` this follows from K and necessitation.  `diagonal_lemma` has
both cases.
-/

namespace AL

namespace Arith

/-! ### Predicates and terms -/

/-- The predicate `i` occurs in the formula. -/
def Fm.HasRel (i : ℕ) : Fm → Prop
  | .eq _ _ => False
  | .rel j _ => j = i
  | .neg φ => φ.HasRel i
  | .imp φ ψ => φ.HasRel i ∨ ψ.HasRel i
  | .all _ φ => φ.HasRel i
  | .op _ φ => φ.HasRel i

theorem Fm.hasRel_subst {i x : ℕ} {r : Tm} (φ : Fm) : (φ.subst x r).HasRel i ↔ φ.HasRel i := by
  induction φ with
  | eq | rel => exact Iff.rfl
  | neg φ ih => exact ih
  | imp φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | all y φ ih =>
    by_cases hy : y = x
    · rw [Fm.subst, ite_eq_left hy]
    · rw [Fm.subst, ite_eq_right hy]; exact ih
  | op _ φ ih => exact ih

/-- The term `(s + t)·(s + t) + s`, which expresses the pairing function. -/
def tpr (s t : Tm) : Tm := .add (.mul (.add s t) (.add s t)) s

theorem value_tpr (s t : Tm) : (tpr s t).value = pr s.value t.value := rfl

theorem subst_tpr {x : ℕ} {r : Tm} (s t : Tm) :
    (tpr s t).subst x r = tpr (s.subst x r) (t.subst x r) := rfl

theorem occurs_tpr {x : ℕ} {s t : Tm} (h : (tpr s t).Occurs x) : s.Occurs x ∨ t.Occurs x := by
  rcases h with ((h | h) | (h | h)) | h <;> tauto

/-- The term with the variable `x` that expresses the function which takes the code of `θ` to the code of
`∀x(x = ⌜θ⌝ → θ)`. -/
def diagTm (x : ℕ) : Tm :=
  tpr (.num 4) (tpr (.num x) (tpr (.num 3) (tpr (tpr (.num 0) (tpr (.num (Tm.var x).code)
    (.add (.var x) (.var x)))) (.var x))))

theorem occurs_diagTm {x y : ℕ} (h : (diagTm x).Occurs y) : y = x := by
  have hn : ∀ n, ¬ (Tm.num n).Occurs y := fun n => Tm.num_closed n y
  have hx : (Tm.var x).Occurs y → y = x := fun h => Eq.symm h
  rcases occurs_tpr h with h | h
  · exact absurd h (hn _)
  rcases occurs_tpr h with h | h
  · exact absurd h (hn _)
  rcases occurs_tpr h with h | h
  · exact absurd h (hn _)
  rcases occurs_tpr h with h | h
  · rcases occurs_tpr h with h | h
    · exact absurd h (hn _)
    rcases occurs_tpr h with h | h
    · exact absurd h (hn _)
    · exact h.elim hx hx
  · exact hx h

theorem value_diagTm (x : ℕ) (θ : Fm) : ((diagTm x).subst x (quote θ)).value =
    (Fm.all x (.imp (.eq (.var x) (quote θ)) θ)).code := by
  simp only [diagTm, subst_tpr, value_tpr, Tm.subst_num, Tm.value_num, Fm.code, quote, code_num,
    Tm.subst, Tm.value, ite_true, two_mul]

/-! ### The usual proof -/

/-- The usual proof of the diagonal lemma, with the sentence `∀x(x = ⌜θ⌝ → θ)`.  If `x` is free in `ψ` in
the scope of an operator, it needs the laws of instantiation and identity for all formulas (`R`). -/
theorem diagonal_lemma_of_identity {T : Fm → Prop} {R : Prop} (hT : Theory T R) {ψ : Fm} {x : ℕ}
    (hψ : ∀ y, ψ.Free y → y = x) (h : ψ.Ext x ∨ R) :
    ∃ κ : Fm, κ.Sentence ∧ T (.iff κ (app ψ x κ)) ∧ ∀ i, ψ.HasRel i → κ.HasRel i := by
  let θ := ψ.subst x (diagTm x)
  let κ : Fm := .all x (.imp (.eq (.var x) (quote θ)) θ)
  let q := (diagTm x).subst x (quote θ)
  have ht : (quote θ).Closed := Tm.num_closed _
  have hq : q.Closed := Tm.closed_subst ht fun y => occurs_diagTm
  have hθ : θ.subst x (quote θ) = ψ.subst x q := Fm.subst_subst
  have hθx : θ.Ext x ∨ R := h.imp_left Fm.ext_subst
  -- `T ⊢ ψ(q) ↔ ψ(⌜κ⌝)`, because the closed term `q` denotes the code of `κ`
  have h₁ : T (.iff (ψ.subst x q) (app ψ x κ)) := hT.replace_iff h hq (value_diagTm x θ)
  -- `T ⊢ κ → ψ(q)`
  have h₂ : T (.imp κ (ψ.subst x q)) := by
    have h₃ := hT.inst (.imp (.eq (.var x) (quote θ)) θ) x (quote θ) ht
      (hθx.imp_left fun h' => ⟨trivial, h'⟩)
    have h₄ : (Fm.imp (.eq (.var x) (quote θ)) θ).subst x (quote θ) =
        .imp (.eq (quote θ) (quote θ)) (ψ.subst x q) := by
      rw [← hθ]; simp [Fm.subst, Tm.subst, Tm.subst_of_not_occurs (ht x)]
    rw [h₄] at h₃
    refine hT.tc [_, _] (List.forall_mem_cons.2 ⟨h₃, List.forall_mem_singleton.2
      (hT.refl (quote θ))⟩) fun v hv h => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hv.imp] at h ⊢
    exact fun hκ => h.1 hκ h.2
  -- `T ⊢ ψ(q) → κ`
  have h₃ : T (.imp (ψ.subst x q) κ) := by
    have h₄ := hT.ident θ x (quote θ) ht hθx
    rw [hθ] at h₄
    have h₅ : T (.imp (ψ.subst x q) (.imp (.eq (.var x) (quote θ)) θ)) :=
      hT.tc [_] (List.forall_mem_singleton.2 h₄) fun v hv h => by
        have h := List.forall_mem_singleton.1 h
        simp only [hv.imp] at h ⊢; exact fun a b => h b a
    exact hT.mp (hT.distr _ _ x (Fm.sentence_subst hψ hq x)) (hT.gen x h₅)
  refine ⟨κ, ?_, ?_, fun i hi => Or.inr ((Fm.hasRel_subst ψ).2 hi)⟩
  · rintro y ⟨hy, (hy' | hy') | hy'⟩
    · exact hy hy'
    · exact ht y hy'
    · rcases Fm.free_subst hy' with h' | h'
      · exact h'.2 (hψ y h'.1)
      · exact hy (occurs_diagTm h').symm
  · refine hT.tc [_, _, _] (List.forall_mem_cons.2 ⟨h₁, List.forall_mem_cons.2 ⟨h₂,
      List.forall_mem_singleton.2 h₃⟩⟩) fun v hv h => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hv.imp,
      hv.iff] at h ⊢
    tauto

/-! ### Variables and atomic formulas -/

theorem Tm.exists_bound (t : Tm) : ∃ n, ∀ y, t.Occurs y → y < n := by
  induction t with
  | var n => exact ⟨n + 1, fun y h => by cases h; exact Nat.lt_succ_self n⟩
  | zero => exact ⟨0, fun _ h => h.elim⟩
  | succ t ih => exact ih
  | add s t ih₁ ih₂ | mul s t ih₁ ih₂ =>
    obtain ⟨m, hm⟩ := ih₁
    obtain ⟨n, hn⟩ := ih₂
    exact ⟨max m n, fun y h => h.elim (fun h => (hm y h).trans_le (le_max_left _ _))
      fun h => (hn y h).trans_le (le_max_right _ _)⟩

theorem exists_bound_list {A : Type} {P : A → ℕ → Prop} (h : ∀ a, ∃ n, ∀ y, P a y → y < n)
    (L : List A) : ∃ n, ∀ a ∈ L, ∀ y, P a y → y < n := by
  induction L with
  | nil => exact ⟨0, fun a ha => absurd ha List.not_mem_nil⟩
  | cons a L ih =>
    obtain ⟨m, hm⟩ := h a
    obtain ⟨n, hn⟩ := ih
    refine ⟨max m n, fun b hb y hy => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact (hm y hy).trans_le (le_max_left _ _)
    · exact (hn b hb y hy).trans_le (le_max_right _ _)

namespace Fm

theorem exists_bound (φ : Fm) : ∃ n, ∀ y, φ.Free y → y < n := by
  induction φ with
  | eq s t =>
    obtain ⟨m, hm⟩ := s.exists_bound
    obtain ⟨n, hn⟩ := t.exists_bound
    exact ⟨max m n, fun y h => h.elim (fun h => (hm y h).trans_le (le_max_left _ _))
      fun h => (hn y h).trans_le (le_max_right _ _)⟩
  | rel i ts =>
    obtain ⟨n, hn⟩ := exists_bound_list Tm.exists_bound ts
    exact ⟨n, fun y ⟨t, ht, hy⟩ => hn t ht y hy⟩
  | neg φ ih => exact ih
  | imp φ ψ ih₁ ih₂ =>
    obtain ⟨m, hm⟩ := ih₁
    obtain ⟨n, hn⟩ := ih₂
    exact ⟨max m n, fun y h => h.elim (fun h => (hm y h).trans_le (le_max_left _ _))
      fun h => (hn y h).trans_le (le_max_right _ _)⟩
  | all x φ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n, fun y h => hn y h.2⟩
  | op i φ ih => exact ih

def IsAtom : Fm → Prop
  | eq _ _ => True
  | rel _ _ => True
  | _ => False

/-- The atomic formulas that occur in a formula. -/
def atoms : Fm → List Fm
  | eq s t => [eq s t]
  | rel i ts => [rel i ts]
  | neg φ => φ.atoms
  | imp φ ψ => φ.atoms ++ ψ.atoms
  | all _ φ => φ.atoms
  | op _ φ => φ.atoms

theorem isAtom_of_mem {φ α : Fm} (h : α ∈ φ.atoms) : α.IsAtom := by
  induction φ with
  | eq | rel => rw [List.mem_singleton.1 h]; trivial
  | neg φ ih | all _ φ ih | op _ φ ih => exact ih h
  | imp φ ψ ih₁ ih₂ => exact (List.mem_append.1 h).elim ih₁ ih₂

theorem IsAtom.ext {α : Fm} (h : α.IsAtom) (x : ℕ) : α.Ext x := by
  cases α <;> trivial

theorem IsAtom.subst {α : Fm} (h : α.IsAtom) (x : ℕ) (r : Tm) : (α.subst x r).IsAtom := by
  cases α <;> trivial

/-- In `φ`, the operators in whose scope `x` is free belong to `C`, or are `□` and are applied to formulas
in which no other variable is free. -/
def Scope (C : ℕ → Prop) (x : ℕ) : Fm → Prop
  | eq _ _ => True
  | rel _ _ => True
  | neg φ => φ.Scope C x
  | imp φ ψ => φ.Scope C x ∧ ψ.Scope C x
  | all y φ => y = x ∨ φ.Scope C x
  | op i φ => ¬ φ.Free x ∨ φ.Scope C x ∧ (C i ∨ i = 0 ∧ ∀ y, φ.Free y → y = x)

variable {C : ℕ → Prop} {x : ℕ} {φ : Fm}

theorem Ext.scope (h : φ.Ext x) : φ.Scope C x := by
  induction φ with
  | eq | rel => trivial
  | neg φ ih => exact ih h
  | imp φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all y φ ih => exact h.imp_right ih
  | op i φ ih => exact Or.inl h

theorem scope_of_forall (hC : ∀ i, C i) : φ.Scope C x := by
  induction φ with
  | eq | rel => trivial
  | neg φ ih => exact ih
  | imp φ ψ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | all y φ ih => exact Or.inr ih
  | op i φ ih => exact Or.inr ⟨ih, Or.inl (hC i)⟩

theorem Scope.subst {r : Tm} (hr : ∀ y, r.Occurs y → y = x) (h : φ.Scope C x) : (φ.subst x r).Scope C x := by
  induction φ with
  | eq | rel => trivial
  | neg φ ih => exact ih h
  | imp φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all y φ ih =>
    by_cases hy : y = x
    · rw [Fm.subst, ite_eq_left hy]; exact Or.inl hy
    · rw [Fm.subst, ite_eq_right hy]; exact Or.inr (ih (h.resolve_left hy))
  | op i φ ih =>
    rcases h with h | ⟨h, hi⟩
    · refine Or.inl ?_; rwa [subst_of_not_free h]
    · exact Or.inr ⟨ih h, hi.imp_right fun hi => ⟨hi.1, fun y hy =>
        (free_subst hy).elim (fun h' => hi.2 y h'.1) (hr y)⟩⟩

theorem Scope.mono {C' : ℕ → Prop} (hC : ∀ i, C i → C' i) (h : φ.Scope C x) : φ.Scope C' x := by
  induction φ with
  | eq | rel => trivial
  | neg φ ih => exact ih h
  | imp φ ψ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all y φ ih => exact h.imp_right ih
  | op i φ ih => exact h.imp_right fun h => ⟨ih h.1, h.2.imp_left (hC i)⟩

/-! ### Replacing the atomic formulas -/

open Classical in
/-- `φ` with `B α` in the place of each atomic formula `α` in which the free `x` of `φ` may occur. -/
noncomputable def rep (x : ℕ) (B : Fm → Fm) : Fm → Fm
  | eq s t => B (eq s t)
  | rel i ts => B (rel i ts)
  | neg φ => neg (φ.rep x B)
  | imp φ ψ => imp (φ.rep x B) (ψ.rep x B)
  | all y φ => if y = x then all y φ else all y (φ.rep x B)
  | op i φ => if φ.Free x then op i (φ.rep x B) else op i φ

theorem free_rep {B : Fm → Fm} (hB : ∀ α ∈ φ.atoms, ∀ y, (B α).Free y → α.Free y ∧ y ≠ x) {y : ℕ}
    (h : (φ.rep x B).Free y) : φ.Free y ∧ y ≠ x := by
  induction φ with
  | eq s t => exact hB _ (List.mem_singleton_self _) y h
  | rel i ts => exact hB _ (List.mem_singleton_self _) y h
  | neg φ ih => exact ih hB h
  | imp φ ψ ih₁ ih₂ =>
    rcases h with h | h
    · exact (ih₁ (fun α hα => hB α (List.mem_append_left _ hα)) h).imp_left Or.inl
    · exact (ih₂ (fun α hα => hB α (List.mem_append_right _ hα)) h).imp_left Or.inr
  | all z φ ih =>
    by_cases hz : z = x
    · rw [rep, ite_eq_left hz] at h
      exact ⟨h, fun hy => h.1 (hz.trans hy.symm)⟩
    · rw [rep, ite_eq_right hz] at h
      exact (ih hB h.2).imp_left fun h' => ⟨h.1, h'⟩
  | op i φ ih =>
    by_cases hx : φ.Free x
    · rw [rep, ite_eq_left hx] at h
      exact ih hB h
    · rw [rep, ite_eq_right hx] at h
      exact ⟨h, fun hy => hx (hy ▸ h)⟩

theorem hasRel_rep {B : Fm → Fm} {i : ℕ} (hB : ∀ α ∈ φ.atoms, α.HasRel i → (B α).HasRel i)
    (h : φ.HasRel i) : (φ.rep x B).HasRel i := by
  induction φ with
  | eq | rel => exact hB _ (List.mem_singleton_self _) h
  | neg φ ih => exact ih hB h
  | imp φ ψ ih₁ ih₂ =>
    exact h.imp (ih₁ fun α hα => hB α (List.mem_append_left _ hα))
      (ih₂ fun α hα => hB α (List.mem_append_right _ hα))
  | all y φ ih =>
    by_cases hy : y = x
    · rw [rep, ite_eq_left hy]; exact h
    · rw [rep, ite_eq_right hy]; exact ih hB h
  | op j φ ih =>
    by_cases hx : φ.Free x
    · rw [rep, ite_eq_left hx]; exact ih hB h
    · rw [rep, ite_eq_right hx]; exact h

theorem rep_subst (r : Tm) : φ.rep x (fun α => α.subst x r) = φ.subst x r := by
  induction φ with
  | eq | rel => rfl
  | neg φ ih => exact congrArg neg ih
  | imp φ ψ ih₁ ih₂ => exact congrArg₂ imp ih₁ ih₂
  | all y φ ih => by_cases hy : y = x <;> simp [rep, Fm.subst, hy, ih]
  | op i φ ih =>
    by_cases hx : φ.Free x
    · rw [rep, ite_eq_left hx, ih]; rfl
    · rw [rep, ite_eq_right hx]; exact (subst_of_not_free (φ := op i φ) hx).symm

end Fm

/-! ### Replacement of provable equivalents in the scope of operators -/

/-- In the scope of the operator `i`, provably equivalent formulas may replace each other. -/
def Replaces (T : Fm → Prop) (i : ℕ) : Prop :=
  ∀ φ ψ : Fm, T (.iff φ ψ) → T (.iff (.op i φ) (.op i ψ))

namespace Theory

variable {T : Fm → Prop} {R : Prop} (hT : Theory T R)
include hT

theorem tc₁ {α φ : Fm} (h₁ : T α) (h : ∀ v, Fm.BoolVal v → v α → v φ) : T φ :=
  hT.tc [α] (List.forall_mem_singleton.2 h₁) fun v hv h' => h v hv (List.forall_mem_singleton.1 h')

theorem tc₂ {α β φ : Fm} (h₁ : T α) (h₂ : T β) (h : ∀ v, Fm.BoolVal v → v α → v β → v φ) : T φ :=
  hT.tc [α, β] (List.forall_mem_cons.2 ⟨h₁, List.forall_mem_singleton.2 h₂⟩) fun v hv h' =>
    h v hv (h' α (by simp)) (h' β (by simp))

theorem iff_refl (φ : Fm) : T (.iff φ φ) := hT.taut _ fun _ hv => (hv.iff φ φ).2 Iff.rfl
theorem iff_symm {φ ψ : Fm} (h : T (.iff φ ψ)) : T (.iff ψ φ) :=
  hT.tc₁ h fun _ hv h => (hv.iff _ _).2 ((hv.iff _ _).1 h).symm
theorem iff_trans {φ ψ χ : Fm} (h₁ : T (.iff φ ψ)) (h₂ : T (.iff ψ χ)) : T (.iff φ χ) :=
  hT.tc₂ h₁ h₂ fun _ hv h₁ h₂ => (hv.iff _ _).2 (((hv.iff _ _).1 h₁).trans ((hv.iff _ _).1 h₂))

theorem all_congr {φ ψ : Fm} (x : ℕ) (h : T (.iff φ ψ)) : T (.iff (.all x φ) (.all x ψ)) := by
  have h₁ : T (.imp φ ψ) := hT.tc₁ h fun v hv h => (hv.imp _ _).2 ((hv.iff _ _).1 h).1
  have h₂ : T (.imp ψ φ) := hT.tc₁ h fun v hv h => (hv.imp _ _).2 ((hv.iff _ _).1 h).2
  refine hT.tc₂ (hT.mp (hT.mono φ ψ x) (hT.gen x h₁)) (hT.mp (hT.mono ψ φ x) (hT.gen x h₂))
    fun v hv h₁ h₂ => ?_
  rw [hv.imp] at h₁ h₂
  exact (hv.iff _ _).2 ⟨h₁, h₂⟩

/-- If necessitation holds for all formulas and `T` contains EXT□ for an operator, such as `δ`, then provably
equivalent formulas may replace each other in its scope. -/
theorem replaces_of_ext (hN : ∀ φ : Fm, T φ → T (.box φ)) {i : ℕ}
    (h : ∀ φ ψ : Fm, T (.imp (.box (.iff φ ψ)) (.iff (.op i φ) (.op i ψ)))) : Replaces T i :=
  fun φ ψ h' => hT.mp (h φ ψ) (hN _ h')

/-- The same with monotonicity in the place of EXT□.  For `□` this is the axiom K, for `δ` it is MONO□. -/
theorem replaces_of_mono (hN : ∀ φ : Fm, T φ → T (.box φ)) {i : ℕ}
    (h : ∀ φ ψ : Fm, T (.imp (.box (.imp φ ψ)) (.imp (.op i φ) (.op i ψ)))) : Replaces T i := by
  intro φ ψ h'
  have h₁ : T (.imp φ ψ) := hT.tc₁ h' fun v hv h => (hv.imp _ _).2 ((hv.iff _ _).1 h).1
  have h₂ : T (.imp ψ φ) := hT.tc₁ h' fun v hv h => (hv.imp _ _).2 ((hv.iff _ _).1 h).2
  refine hT.tc₂ (hT.mp (h _ _) (hN _ h₁)) (hT.mp (h _ _) (hN _ h₂)) fun v hv h₁ h₂ => ?_
  rw [hv.imp] at h₁ h₂
  exact (hv.iff _ _).2 ⟨h₁, h₂⟩

/-- With S5 and necessitation for sentences only, provably equivalent sentences may replace each other in
the scope of `□`. -/
theorem box_congr {φ ψ : Fm} (hφ : φ.Sentence) (hψ : ψ.Sentence) (h : T (.iff φ ψ)) :
    T (.iff (.box φ) (.box ψ)) := by
  have h₁ : T (.imp φ ψ) := hT.tc₁ h fun v hv h => (hv.imp _ _).2 ((hv.iff _ _).1 h).1
  have h₂ : T (.imp ψ φ) := hT.tc₁ h fun v hv h => (hv.imp _ _).2 ((hv.iff _ _).1 h).2
  have hs : (Fm.imp φ ψ).Sentence := fun x hx => hx.elim (hφ x) (hψ x)
  have hs' : (Fm.imp ψ φ).Sentence := fun x hx => hx.elim (hψ x) (hφ x)
  refine hT.tc₂ (hT.mp (hT.axK _ _ hφ hψ) (hT.nec hs h₁)) (hT.mp (hT.axK _ _ hψ hφ) (hT.nec hs' h₂))
    fun v hv h₁ h₂ => ?_
  rw [hv.imp] at h₁ h₂
  exact (hv.iff _ _).2 ⟨h₁, h₂⟩

/-- If `T ⊢ B α ↔ α(n)` for every atomic formula `α` of `φ`, then `T ⊢ φ.rep x B ↔ φ(n)`. -/
theorem rep_iff {φ : Fm} {x : ℕ} {B : Fm → Fm} {n : ℕ} (h : φ.Scope (Replaces T) x)
    (hB : ∀ α ∈ φ.atoms, T (.iff (B α) (α.subst x (.num n))))
    (hB' : ∀ α ∈ φ.atoms, ∀ y, (B α).Free y → α.Free y ∧ y ≠ x) :
    T (.iff (φ.rep x B) (φ.subst x (.num n))) := by
  induction φ with
  | eq s t => exact hB _ (List.mem_singleton_self _)
  | rel i ts => exact hB _ (List.mem_singleton_self _)
  | neg φ ih =>
    refine hT.tc₁ (ih h hB hB') fun v hv h => (hv.iff _ _).2 ?_
    exact (hv.neg _).trans ((not_congr ((hv.iff _ _).1 h)).trans (hv.neg _).symm)
  | imp φ ψ ih₁ ih₂ =>
    refine hT.tc₂ (ih₁ h.1 (fun α hα => hB α (List.mem_append_left _ hα))
      fun α hα => hB' α (List.mem_append_left _ hα)) (ih₂ h.2 (fun α hα => hB α
        (List.mem_append_right _ hα)) fun α hα => hB' α (List.mem_append_right _ hα))
      fun v hv h₁ h₂ => (hv.iff _ _).2 ?_
    exact (hv.imp _ _).trans ((imp_congr ((hv.iff _ _).1 h₁) ((hv.iff _ _).1 h₂)).trans
      (hv.imp _ _).symm)
  | all y φ ih =>
    by_cases hy : y = x
    · rw [Fm.rep, ite_eq_left hy, Fm.subst, ite_eq_left hy]; exact hT.iff_refl _
    · rw [Fm.rep, ite_eq_right hy, Fm.subst, ite_eq_right hy]
      exact hT.all_congr y (ih (h.resolve_left hy) hB hB')
  | op i φ ih =>
    by_cases hx : φ.Free x
    · obtain ⟨h₁, h₂⟩ := h.resolve_left (not_not_intro hx)
      rw [Fm.rep, ite_eq_left hx]
      have h₃ := ih h₁ hB hB'
      rcases h₂ with h₂ | ⟨rfl, h₂⟩
      · exact h₂ _ _ h₃
      · exact hT.box_congr (fun y hy => (Fm.free_rep (φ := φ) hB' hy).2
          (h₂ y (Fm.free_rep (φ := φ) hB' hy).1)) (Fm.sentence_subst h₂ (Tm.num_closed _)) h₃
    · rw [Fm.rep, ite_eq_right hx, Fm.subst_of_not_free (φ := .op i φ) hx]; exact hT.iff_refl _

/-- `T ⊢ ψ(s) ↔ ψ(n)` if the closed term `s` denotes `n`: in the scope of operators, replacement of
provable equivalents takes the place of the law of identity. -/
theorem replace_iff_of_scope {ψ : Fm} {x : ℕ} (h : ψ.Scope (Replaces T) x) {s : Tm} (hs : s.Closed) {n : ℕ}
    (hn : s.value = n) : T (.iff (ψ.subst x s) (ψ.subst x (.num n))) := by
  rw [← Fm.rep_subst (φ := ψ) s]
  exact hT.rep_iff h (fun α hα => hT.replace_iff (Or.inl ((Fm.isAtom_of_mem hα).ext x)) hs hn)
    fun α _ y hy => (Fm.free_subst hy).resolve_right (hs y)

/-! ### Numerals, and quantifiers that fix a value -/

theorem succ_ne_zero {s : Tm} (hs : s.Closed) : T (.neg (.eq (.succ s) .zero)) :=
  hT.inst₁ (φ := .neg (.eq (.succ (.var 0)) .zero)) (hT.arith _ (by simp [robinson])) trivial hs

theorem succ_inj {s t : Tm} (hs : s.Closed) (ht : t.Closed) :
    T (.imp (.eq (.succ s) (.succ t)) (.eq s t)) := by
  have := hT.inst₂ (hT.arith (.all 0 (.all 1 (.imp (.eq (.succ (.var 0)) (.succ (.var 1)))
    (.eq (.var 0) (.var 1))))) (by simp [robinson])) ⟨trivial, trivial⟩ hs ht ⟨trivial, trivial⟩
  simpa [Fm.subst, Tm.subst, Tm.subst_of_not_occurs (hs 1)] using this

/-- `T` proves that different numerals denote different numbers. -/
theorem num_ne {a b : ℕ} (h : a ≠ b) : T (.neg (.eq (.num a) (.num b))) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact absurd rfl h
    | succ b =>
      have hb := Tm.num_closed (b + 1)
      have h₁ := hT.replace (.eq (.num (b + 1)) (.var 0)) 0 (Tm.num_closed 0) hb (Or.inl trivial)
      simp only [Fm.subst, Tm.subst, Tm.subst_num, ite_true] at h₁
      refine hT.tc [_, _, _] (List.forall_mem_cons.2 ⟨h₁, List.forall_mem_cons.2
        ⟨hT.refl (.num (b + 1)), List.forall_mem_singleton.2
          (hT.succ_ne_zero (Tm.num_closed b))⟩⟩) fun v hv h => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hv.imp,
        hv.neg] at h ⊢
      exact fun h' => h.2.2 (h.1 h' h.2.1)
  | succ a ih =>
    cases b with
    | zero => exact hT.succ_ne_zero (Tm.num_closed a)
    | succ b =>
      refine hT.tc₂ (hT.succ_inj (Tm.num_closed a) (Tm.num_closed b)) (ih fun h' => h (by rw [h']))
        fun v hv h₁ h₂ => ?_
      rw [hv.imp] at h₁; rw [hv.neg] at h₂ ⊢
      exact fun h' => h₂ (h₁ h')

/-- `T ⊢ ∀x(x = t → φ) ↔ φ(t)` for a closed term `t`, if `x` is not free in `φ` in the scope of an
operator. -/
theorem all_eq_iff {φ : Fm} {x : ℕ} {t : Tm} (ht : t.Closed) (h : φ.Ext x) :
    T (.iff (.all x (.imp (.eq (.var x) t) φ)) (φ.subst x t)) := by
  have h₁ := hT.inst (.imp (.eq (.var x) t) φ) x t ht (Or.inl ⟨trivial, h⟩)
  have h₂ : (Fm.imp (.eq (.var x) t) φ).subst x t = .imp (.eq t t) (φ.subst x t) := by
    simp [Fm.subst, Tm.subst, Tm.subst_of_not_occurs (ht x)]
  rw [h₂] at h₁
  have h₃ : T (.imp (φ.subst x t) (.imp (.eq (.var x) t) φ)) :=
    hT.tc₁ (hT.ident φ x t ht (Or.inl h)) fun v hv h => by
      simp only [hv.imp] at h ⊢; exact fun a b => h b a
  have h₄ := hT.mp (hT.distr _ _ x fun hx => (Fm.free_subst hx).elim (fun h' => h'.2 rfl) (ht x))
    (hT.gen x h₃)
  refine hT.tc [_, _, _] (List.forall_mem_cons.2 ⟨h₁, List.forall_mem_cons.2 ⟨h₄,
    List.forall_mem_singleton.2 (hT.refl t)⟩⟩) fun v hv h => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hv.imp,
    hv.iff] at h ⊢
  tauto

omit hT in
theorem _root_.AL.Arith.Fm.ext_of_not_free {φ : Fm} {x : ℕ} (h : ¬ φ.Free x) : φ.Ext x := by
  induction φ with
  | eq | rel => trivial
  | neg φ ih => exact ih h
  | imp φ ψ ih₁ ih₂ => exact ⟨ih₁ fun h' => h (Or.inl h'), ih₂ fun h' => h (Or.inr h')⟩
  | all y φ ih =>
    by_cases hy : y = x
    · exact Or.inl hy
    · exact Or.inr (ih fun h' => h ⟨hy, h'⟩)
  | op i φ ih => exact h

/-- A quantifier that binds nothing may be omitted. -/
theorem all_vacuous {φ : Fm} {x : ℕ} (h : ¬ φ.Free x) : T (.iff (.all x φ) φ) := by
  have h₁ := hT.inst φ x .zero (Tm.num_closed 0) (Or.inl (Fm.ext_of_not_free h))
  rw [Fm.subst_of_not_free h] at h₁
  have h₂ := hT.mp (hT.distr φ φ x h) (hT.gen x (hT.taut _ fun _ hv => (hv.imp φ φ).2 id))
  refine hT.tc₂ h₁ h₂ fun v hv h₁ h₂ => ?_
  rw [hv.imp] at h₁ h₂
  exact (hv.iff _ _).2 ⟨h₁, h₂⟩

end Theory

/-- `⋀ (w = ⌜α⌝ → α(t))`, for the formulas `α` of a list. -/
def sel (x w : ℕ) (t : Tm) : List Fm → Fm
  | [] => .eq .zero .zero
  | α :: L => .and (.imp (.eq (.var w) (quote α)) (α.subst x t)) (sel x w t L)

theorem sel_ext {x w y : ℕ} {t : Tm} {L : List Fm} (hL : ∀ α ∈ L, α.IsAtom) :
    (sel x w t L).Ext y := by
  induction L with
  | nil => trivial
  | cons α L ih =>
    exact ⟨⟨trivial, ((hL α List.mem_cons_self).subst x t).ext y⟩,
      ih fun β hβ => hL β (List.mem_cons_of_mem _ hβ)⟩

theorem sel_subst {x w : ℕ} (hw : w ≠ x) {t u : Tm} (L : List Fm) :
    (sel x w t L).subst x u = sel x w (t.subst x u) L := by
  induction L with
  | nil => rfl
  | cons α L ih =>
    simp only [sel, Fm.and, Fm.subst, Tm.subst, hw, ite_false, quote, Tm.subst_num, Fm.subst_subst, ih]

theorem free_sel {x w y : ℕ} {t : Tm} {L : List Fm} (h : (sel x w t L).Free y) :
    y = w ∨ ∃ α ∈ L, (α.subst x t).Free y := by
  induction L with
  | nil => exact h.elim id id |>.elim
  | cons α L ih =>
    rcases h with ((h | h) | h) | h
    · exact Or.inl (Eq.symm h)
    · exact absurd h (Tm.num_closed _ y)
    · exact Or.inr ⟨α, List.mem_cons_self, h⟩
    · exact (ih h).imp_right fun ⟨β, hβ, h'⟩ => ⟨β, List.mem_cons_of_mem _ hβ, h'⟩

theorem hasRel_sel {x w i : ℕ} {t : Tm} {L : List Fm} {α : Fm} (hα : α ∈ L) (h : α.HasRel i) :
    (sel x w t L).HasRel i := by
  induction L with
  | nil => exact absurd hα List.not_mem_nil
  | cons β L ih =>
    rcases List.mem_cons.1 hα with rfl | hα
    · exact Or.inl (Or.inr ((Fm.hasRel_subst _).2 h))
    · exact Or.inr (ih hα)

/-- `∀z₁ … ∀zₙ φ` -/
def alls : List ℕ → Fm → Fm
  | [], φ => φ
  | z :: V, φ => .all z (alls V φ)

/-- The term for the code of `∀z₁ … ∀zₙ φ`, if `t` is the term for the code of `φ`. -/
def allsTm : List ℕ → Tm → Tm
  | [], t => t
  | z :: V, t => tpr (.num 4) (tpr (.num z) (allsTm V t))

theorem free_alls {V : List ℕ} {φ : Fm} {y : ℕ} (h : (alls V φ).Free y) : y ∉ V ∧ φ.Free y := by
  induction V with
  | nil => exact ⟨List.not_mem_nil, h⟩
  | cons z V ih =>
    exact ⟨fun hy => (List.mem_cons.1 hy).elim (fun h' => h.1 h'.symm) (ih h.2).1, (ih h.2).2⟩

theorem hasRel_alls {V : List ℕ} {φ : Fm} {i : ℕ} (h : φ.HasRel i) : (alls V φ).HasRel i := by
  induction V with
  | nil => exact h
  | cons z V ih => exact ih

theorem value_allsTm {V : List ℕ} {t u : Tm} {x : ℕ} {φ : Fm} (h : (t.subst x u).value = φ.code) :
    ((allsTm V t).subst x u).value = (alls V φ).code := by
  induction V with
  | nil => exact h
  | cons z V ih =>
    simp only [allsTm, alls, subst_tpr, value_tpr, Tm.subst_num, Tm.value_num, Fm.code, ih]

theorem occurs_allsTm {V : List ℕ} {t : Tm} {y : ℕ} (h : (allsTm V t).Occurs y) : t.Occurs y := by
  induction V with
  | nil => exact h
  | cons z V ih =>
    rcases occurs_tpr h with h | h
    · exact absurd h (Tm.num_closed _ y)
    rcases occurs_tpr h with h | h
    · exact absurd h (Tm.num_closed _ y)
    · exact ih h

open Classical in
/-- The term for the code of `φ.rep x B`, if `b α` is the term for the code of `B α`. -/
noncomputable def Fm.repTm (x : ℕ) (b : Fm → Tm) : Fm → Tm
  | .eq s t => b (.eq s t)
  | .rel i ts => b (.rel i ts)
  | .neg φ => tpr (.num 2) (φ.repTm x b)
  | .imp φ ψ => tpr (.num 3) (tpr (φ.repTm x b) (ψ.repTm x b))
  | .all y φ => if y = x then quote (.all y φ) else tpr (.num 4) (tpr (.num y) (φ.repTm x b))
  | .op i φ => if φ.Free x then tpr (.num 5) (tpr (.num i) (φ.repTm x b)) else quote (.op i φ)

theorem value_repTm {φ : Fm} {x : ℕ} {b : Fm → Tm} {B : Fm → Fm} {u : Tm}
    (h : ∀ α ∈ φ.atoms, ((b α).subst x u).value = (B α).code) :
    ((φ.repTm x b).subst x u).value = (φ.rep x B).code := by
  induction φ with
  | eq | rel => exact h _ (List.mem_singleton_self _)
  | neg φ ih =>
    simp only [Fm.repTm, Fm.rep, subst_tpr, value_tpr, Tm.subst_num, Tm.value_num, Fm.code, ih h]
  | imp φ ψ ih₁ ih₂ =>
    simp only [Fm.repTm, Fm.rep, subst_tpr, value_tpr, Tm.subst_num, Tm.value_num, Fm.code,
      ih₁ fun α hα => h α (List.mem_append_left _ hα), ih₂ fun α hα => h α (List.mem_append_right _ hα)]
  | all y φ ih =>
    by_cases hy : y = x
    · rw [Fm.repTm, ite_eq_left hy, Fm.rep, ite_eq_left hy, quote, Tm.subst_num, Tm.value_num]
    · rw [Fm.repTm, ite_eq_right hy, Fm.rep, ite_eq_right hy]
      simp only [subst_tpr, value_tpr, Tm.subst_num, Tm.value_num, Fm.code, ih h]
  | op i φ ih =>
    by_cases hx : φ.Free x
    · rw [Fm.repTm, ite_eq_left hx, Fm.rep, ite_eq_left hx]
      simp only [subst_tpr, value_tpr, Tm.subst_num, Tm.value_num, Fm.code, ih h]
    · rw [Fm.repTm, ite_eq_right hx, Fm.rep, ite_eq_right hx, quote, Tm.subst_num, Tm.value_num]

theorem occurs_repTm {φ : Fm} {x y : ℕ} {b : Fm → Tm} (hb : ∀ α, (b α).Occurs y → y = x)
    (h : (φ.repTm x b).Occurs y) : y = x := by
  have hn : ∀ n, ¬ (Tm.num n).Occurs y := fun n => Tm.num_closed n y
  induction φ with
  | eq | rel => exact hb _ h
  | neg φ ih => exact (occurs_tpr h).elim (fun h => absurd h (hn _)) ih
  | imp φ ψ ih₁ ih₂ =>
    exact (occurs_tpr h).elim (fun h => absurd h (hn _)) fun h => (occurs_tpr h).elim ih₁ ih₂
  | all z φ ih =>
    by_cases hz : z = x
    · rw [Fm.repTm, ite_eq_left hz] at h; exact absurd h (hn _)
    · rw [Fm.repTm, ite_eq_right hz] at h
      exact (occurs_tpr h).elim (fun h => absurd h (hn _)) fun h =>
        (occurs_tpr h).elim (fun h => absurd h (hn _)) ih
  | op i φ ih =>
    by_cases hx : φ.Free x
    · rw [Fm.repTm, ite_eq_left hx] at h
      exact (occurs_tpr h).elim (fun h => absurd h (hn _)) fun h =>
        (occurs_tpr h).elim (fun h => absurd h (hn _)) ih
    · rw [Fm.repTm, ite_eq_right hx] at h; exact absurd h (hn _)

namespace Theory

variable {T : Fm → Prop} {R : Prop} (hT : Theory T R)
include hT

/-- `T ⊢ (⋀ (⌜α⌝ = ⌜β⌝ → β(t))) ↔ α(t)`, if `α` is one of the formulas `β`. -/
theorem sel_iff {x w : ℕ} {t : Tm} (ht : t.Closed) {L : List Fm} (hL : ∀ β ∈ L, ¬ β.Free w)
    {α : Fm} (hα : α ∈ L) : T (.iff ((sel x w t L).subst w (quote α)) (α.subst x t)) := by
  have key : T (.imp (α.subst x t) ((sel x w t L).subst w (quote α))) ∧
      (α ∈ L → T (.imp ((sel x w t L).subst w (quote α)) (α.subst x t))) := by
    clear hα
    induction L with
    | nil =>
      exact ⟨hT.tc₁ (hT.refl .zero) fun v hv h => (hv.imp _ _).2 fun _ => h,
        fun h => absurd h List.not_mem_nil⟩
    | cons β L ih =>
      obtain ⟨ih₁, ih₂⟩ := ih fun γ hγ => hL γ (List.mem_cons_of_mem _ hγ)
      have hβ : ¬ (β.subst x t).Free w := fun h =>
        (Fm.free_subst h).elim (fun h' => hL β List.mem_cons_self h'.1) (ht w)
      have e : (sel x w t (β :: L)).subst w (quote α) =
          .and (.imp (.eq (quote α) (quote β)) (β.subst x t)) ((sel x w t L).subst w (quote α)) := by
        simp only [sel, Fm.and, Fm.subst, Tm.subst, ite_true, Fm.subst_of_not_free hβ]
        rw [quote, quote, Tm.subst_num]
      rw [e]
      by_cases hαβ : α = β
      · subst hαβ
        refine ⟨hT.tc₁ ih₁ fun v hv h => ?_, fun _ => hT.tc₁ (hT.refl (quote α)) fun v hv h => ?_⟩
        · simp only [hv.imp, hv.and] at h ⊢; exact fun h' => ⟨fun _ => h', h h'⟩
        · simp only [hv.imp, hv.and] at h ⊢; exact fun h' => h'.1 h
      · have hne : T (.neg (.eq (quote α) (quote β))) :=
          hT.num_ne fun h => hαβ (Fm.code_injective h)
        refine ⟨hT.tc₂ ih₁ hne fun v hv h₁ h₂ => ?_, fun h => hT.tc₁
          (ih₂ ((List.mem_cons.1 h).resolve_left hαβ)) fun v hv h => ?_⟩
        · simp only [hv.imp, hv.and, hv.neg] at h₁ h₂ ⊢; exact fun h' => ⟨fun h => absurd h h₂, h₁ h'⟩
        · simp only [hv.imp, hv.and] at h ⊢; exact fun h' => h h'.2
  refine hT.tc₂ key.1 (key.2 hα) fun v hv h₁ h₂ => ?_
  rw [hv.imp] at h₁ h₂
  exact (hv.iff _ _).2 ⟨h₂, h₁⟩

theorem alls_iff {V : List ℕ} {φ ψ : Fm} (h : T (.iff φ ψ)) (hV : ∀ z ∈ V, ¬ ψ.Free z) :
    T (.iff (alls V φ) ψ) := by
  induction V with
  | nil => exact h
  | cons z V ih =>
    exact hT.iff_trans (hT.all_congr z (ih fun y hy => hV y (List.mem_cons_of_mem _ hy)))
      (hT.all_vacuous (hV z List.mem_cons_self))

/-- The diagonal lemma without laws of identity in the scope of operators.  The sentence `κ` is `ψ` with
`∀x(x = ⌜θ⌝ → ∀w(w = ⌜α⌝ → θ))` in the place of each atomic formula `α`, where `θ` is the conjunction of
the formulas `w = ⌜β⌝ → β(t)` for all atomic formulas `β` of `ψ`, and the term `t` expresses the code of `κ`
as a function of the code of `θ`.  Quantifiers bind the variables of `θ` that are not free in `α`.  So no
variable becomes free in the scope of an operator that was not free there in `ψ`. -/
theorem diagonal_lemma_of_replacement {ψ : Fm} {x : ℕ} (hψ : ∀ y, ψ.Free y → y = x)
    (h : ψ.Scope (Replaces T) x) :
    ∃ κ : Fm, κ.Sentence ∧ T (.iff κ (app ψ x κ)) ∧ ∀ i, ψ.HasRel i → κ.HasRel i := by
  classical
  obtain ⟨n, hn⟩ := exists_bound_list Fm.exists_bound ψ.atoms
  obtain ⟨w, hnw, hxw⟩ : ∃ w, n ≤ w ∧ x < w :=
    ⟨max n (x + 1), le_max_left _ _, Nat.lt_of_succ_le (le_max_right _ _)⟩
  have hwx : w ≠ x := hxw.ne'
  have hw : ∀ α ∈ ψ.atoms, ¬ α.Free w := fun α hα hy => absurd (hn α hα w hy) (not_lt.2 hnw)
  let V : Fm → List ℕ := fun α => (List.range n).filter fun z => ¬ α.Free z
  -- the term for the code of `B₀ α` (see below), with `x` for the code of `θ`
  let c : Fm → Tm := fun α => tpr (.num 4) (tpr (.num x) (tpr (.num 3)
    (tpr (tpr (.num 0) (tpr (.num (Tm.var x).code) (.add (.var x) (.var x))))
      (tpr (.num 4) (tpr (.num w) (tpr (.num 3)
        (tpr (quote (.eq (.var w) (quote α))) (.var x))))))))
  let t := ψ.repTm x fun α => allsTm (V α) (c α)
  let θ := sel x w t ψ.atoms
  let B₀ : Fm → Fm := fun α =>
    .all x (.imp (.eq (.var x) (quote θ)) (.all w (.imp (.eq (.var w) (quote α)) θ)))
  let B : Fm → Fm := fun α => alls (V α) (B₀ α)
  let κ := ψ.rep x B
  let t' := t.subst x (quote θ)
  have htx : ∀ y, t.Occurs y → y = x := fun y => occurs_repTm fun α h => by
    have hn' : ∀ n, ¬ (Tm.num n).Occurs y := fun n => Tm.num_closed n y
    have hx : (Tm.var x).Occurs y → y = x := fun h => Eq.symm h
    have h := occurs_allsTm h
    rcases occurs_tpr h with h | h
    · exact absurd h (hn' _)
    rcases occurs_tpr h with h | h
    · exact absurd h (hn' _)
    rcases occurs_tpr h with h | h
    · exact absurd h (hn' _)
    rcases occurs_tpr h with h | h
    · rcases occurs_tpr h with h | h
      · exact absurd h (hn' _)
      rcases occurs_tpr h with h | h
      · exact absurd h (hn' _)
      · exact h.elim hx hx
    rcases occurs_tpr h with h | h
    · exact absurd h (hn' _)
    rcases occurs_tpr h with h | h
    · exact absurd h (hn' _)
    rcases occurs_tpr h with h | h
    · exact absurd h (hn' _)
    rcases occurs_tpr h with h | h
    · exact absurd h (hn' _)
    · exact hx h
  have ht' : t'.Closed := Tm.closed_subst (Tm.num_closed _) htx
  have hval : t'.value = κ.code := value_repTm fun α _ => value_allsTm (by
    simp only [c, B₀, subst_tpr, value_tpr, Tm.subst_num, Tm.value_num, Fm.code, quote, code_num,
      Tm.subst, Tm.value, ite_true, two_mul])
  have hat : ∀ α ∈ ψ.atoms, α.IsAtom := fun α => Fm.isAtom_of_mem
  have hB : ∀ α ∈ ψ.atoms, T (.iff (B α) (α.subst x (.num κ.code))) := by
    intro α hα
    have h₁ := hT.all_eq_iff (φ := .all w (.imp (.eq (.var w) (quote α)) θ)) (x := x)
      (t := quote θ) (Tm.num_closed _) (Or.inr ⟨trivial, sel_ext hat⟩)
    have e : (Fm.all w (.imp (.eq (.var w) (quote α)) θ)).subst x (quote θ) =
        .all w (.imp (.eq (.var w) (quote α)) (sel x w t' ψ.atoms)) := by
      rw [Fm.subst, ite_eq_right hwx, Fm.subst, sel_subst hwx, Fm.subst, Tm.subst, ite_eq_right hwx,
        quote, Tm.subst_num]
    rw [e] at h₁
    have h₂ := hT.all_eq_iff (φ := sel x w t' ψ.atoms) (x := w) (t := quote α) (Tm.num_closed _)
      (sel_ext hat)
    have h₃ := hT.sel_iff (x := x) ht' hw hα
    have h₄ := hT.replace_iff (Or.inl ((hat α hα).ext x)) ht' hval
    refine hT.alls_iff (hT.iff_trans h₁ (hT.iff_trans h₂ (hT.iff_trans h₃ h₄))) fun z hz hf => ?_
    have hz' := (List.mem_filter.1 hz).2
    exact (of_decide_eq_true hz') (((Fm.free_subst hf).resolve_right (Tm.num_closed _ z)).1)
  have hB' : ∀ α ∈ ψ.atoms, ∀ y, (B α).Free y → α.Free y ∧ y ≠ x := by
    intro α hα y hy
    obtain ⟨hyV, hxy, (hy | hy) | ⟨hwy, (hy | hy) | hy⟩⟩ := free_alls hy
    · exact absurd hy hxy
    · exact absurd hy (Tm.num_closed _ y)
    · exact absurd hy hwy
    · exact absurd hy (Tm.num_closed _ y)
    · rcases free_sel hy with hy | ⟨β, hβ, hy⟩
      · exact absurd hy.symm hwy
      · rcases Fm.free_subst hy with hy | hy
        · refine ⟨by_contra fun hα' => hyV (List.mem_filter.2 ⟨List.mem_range.2 (hn β hβ y hy.1), ?_⟩),
            hy.2⟩
          exact decide_eq_true hα'
        · exact absurd (htx y hy).symm hxy
  refine ⟨κ, fun y hy => ?_, hT.rep_iff h hB hB', fun i => Fm.hasRel_rep fun α hα hi =>
    hasRel_alls (Or.inr (Or.inr (hasRel_sel hα hi)))⟩
  have h' := Fm.free_rep hB' hy
  exact h'.2 (hψ y h'.1)

end Theory

/-- **The diagonal lemma** (Section 5.6.1 cites it): for every formula `ψ` with the one free variable `x`
there is a sentence `κ` with `T ⊢ κ ↔ ψ(⌜κ⌝)`.  Every predicate of `ψ` occurs in `κ`.  If `x` is free in `ψ`
in the scope of an operator, provably equivalent formulas must be allowed to replace each other there, or
`T` must have the laws of instantiation and identity for all formulas (`R`). -/
theorem diagonal_lemma {T : Fm → Prop} {R : Prop} (hT : Theory T R) {ψ : Fm} {x : ℕ}
    (hψ : ∀ y, ψ.Free y → y = x) (h : ψ.Scope (Replaces T) x ∨ R) :
    ∃ κ : Fm, κ.Sentence ∧ T (.iff κ (app ψ x κ)) ∧ ∀ i, ψ.HasRel i → κ.HasRel i :=
  h.elim (hT.diagonal_lemma_of_replacement hψ) fun h => diagonal_lemma_of_identity hT hψ (Or.inr h)

end Arith

end AL
