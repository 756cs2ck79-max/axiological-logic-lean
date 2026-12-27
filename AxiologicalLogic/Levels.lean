import AxiologicalLogic.Replacement
import AxiologicalLogic.Incompleteness

/-!
# Models with arithmetic, the levels of goodness, and the operator `δ` (Section 5.6)

1. The semantic form of Theorem 5.27: "in no such model does a formula satisfy both principles for all
   sentences" (`no_predicate_in_a_model`).
2. Stratification (Section 5.6.2): predicates `G n`, each for the sentences in which no `G m` with `m ≥ n`
   occurs, interpreted as truth at one ideal world.  The three principles hold at every level
   (`stratification`), and `G n` does not apply to the sentence that says of itself that it is not `G n`
   (`liar_above_its_level`).
3. Proposition 5.28 for the operator `δ`.
-/

namespace AL

universe u v

namespace Arith

/-! ### Models -/

/-- Models of the language with arithmetic: a non-empty set `W` of worlds, one domain `D` of objects for
all worlds, and at each world an interpretation of `0`, successor, sum, product and the predicates.
`□` ranges over all worlds; every other operator is interpreted by a function on sets of worlds. -/
structure KModel where
  W : Type u
  D : Type v
  nonempty : Nonempty W
  zero : W → D
  succ : W → D → D
  add : W → D → D → D
  mul : W → D → D → D
  rel : ℕ → W → List D → Prop
  op : ℕ → Set W → Set W

namespace KModel

variable (M : KModel.{u, v})

/-- The denotation of a term at a world under an assignment. -/
def tm (w : M.W) (a : ℕ → M.D) : Tm → M.D
  | .var n => a n
  | .zero => M.zero w
  | .succ t => M.succ w (tm w a t)
  | .add s t => M.add w (tm w a s) (tm w a t)
  | .mul s t => M.mul w (tm w a s) (tm w a t)

/-- Truth at a world under an assignment. -/
def Sat : Fm → M.W → (ℕ → M.D) → Prop
  | .eq s t, w, a => M.tm w a s = M.tm w a t
  | .rel i ts, w, a => M.rel i w (ts.map (M.tm w a))
  | .neg φ, w, a => ¬ Sat φ w a
  | .imp φ ψ, w, a => Sat φ w a → Sat ψ w a
  | .all x φ, w, a => ∀ d, Sat φ w (Function.update a x d)
  | .op 0 φ, _, a => ∀ w', Sat φ w' a
  | .op (i + 1) φ, w, a => w ∈ M.op i {w' | Sat φ w' a}

/-- The formula holds at every world (under every assignment). -/
def Valid (φ : Fm) : Prop := ∀ w a, M.Sat φ w a

/-- `0`, successor, sum and product do not vary between the worlds. -/
def Rigid : Prop :=
  ∀ w w', M.zero w = M.zero w' ∧ M.succ w = M.succ w' ∧ M.add w = M.add w' ∧ M.mul w = M.mul w'

variable {M}

@[simp] theorem sat_neg {φ : Fm} {w a} : M.Sat (.neg φ) w a ↔ ¬ M.Sat φ w a := Iff.rfl
@[simp] theorem sat_imp {φ ψ : Fm} {w a} : M.Sat (.imp φ ψ) w a ↔ (M.Sat φ w a → M.Sat ψ w a) := Iff.rfl
@[simp] theorem sat_box {φ : Fm} {w a} : M.Sat (.box φ) w a ↔ ∀ w', M.Sat φ w' a := Iff.rfl
@[simp] theorem sat_all {φ : Fm} {x : ℕ} {w a} :
    M.Sat (.all x φ) w a ↔ ∀ d, M.Sat φ w (Function.update a x d) := Iff.rfl
@[simp] theorem sat_eq {s t : Tm} {w a} : M.Sat (.eq s t) w a ↔ M.tm w a s = M.tm w a t := Iff.rfl
@[simp] theorem sat_and {φ ψ : Fm} {w a} : M.Sat (.and φ ψ) w a ↔ M.Sat φ w a ∧ M.Sat ψ w a := by
  change ¬ (M.Sat φ w a → ¬ M.Sat ψ w a) ↔ _; tauto
@[simp] theorem sat_iff {φ ψ : Fm} {w a} :
    M.Sat (.iff φ ψ) w a ↔ (M.Sat φ w a ↔ M.Sat ψ w a) := by
  rw [Fm.iff, sat_and, sat_imp, sat_imp]; tauto

theorem tm_congr {t : Tm} {w : M.W} {a b : ℕ → M.D} (h : ∀ x, t.Occurs x → a x = b x) :
    M.tm w a t = M.tm w b t := by
  induction t with
  | var n => exact h n rfl
  | zero => rfl
  | succ t ih => exact congrArg (M.succ w) (ih h)
  | add s t ih₁ ih₂ =>
    exact congrArg₂ (M.add w) (ih₁ fun x hx => h x (Or.inl hx)) (ih₂ fun x hx => h x (Or.inr hx))
  | mul s t ih₁ ih₂ =>
    exact congrArg₂ (M.mul w) (ih₁ fun x hx => h x (Or.inl hx)) (ih₂ fun x hx => h x (Or.inr hx))

theorem sat_congr {φ : Fm} {w : M.W} {a b : ℕ → M.D} (h : ∀ x, φ.Free x → a x = b x) :
    M.Sat φ w a ↔ M.Sat φ w b := by
  induction φ generalizing w a b with
  | eq s t =>
    rw [sat_eq, sat_eq, tm_congr fun x hx => h x (Or.inl hx), tm_congr fun x hx => h x (Or.inr hx)]
  | rel i ts =>
    change M.rel i w _ ↔ M.rel i w _
    rw [List.map_congr_left fun t ht => tm_congr fun x hx => h x ⟨t, ht, hx⟩]
  | neg φ ih => exact not_congr (ih h)
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ fun x hx => h x (Or.inl hx)) (ih₂ fun x hx => h x (Or.inr hx))
  | all y φ ih =>
    refine forall_congr' fun d => ih fun x hx => ?_
    by_cases hxy : x = y
    · rw [hxy, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hxy, Function.update_of_ne hxy]
      exact h x ⟨fun h' => hxy h'.symm, hx⟩
  | op i φ ih =>
    cases i with
    | zero => exact forall_congr' fun w' => ih h
    | succ i =>
      have : {w' | M.Sat φ w' a} = {w' | M.Sat φ w' b} := Set.ext fun w' => ih h
      change w ∈ M.op i _ ↔ w ∈ M.op i _
      rw [this]

/-- The truth value of a sentence does not depend on the assignment. -/
theorem sat_sentence {φ : Fm} (hφ : φ.Sentence) {w : M.W} (a b : ℕ → M.D) :
    M.Sat φ w a ↔ M.Sat φ w b := sat_congr fun x hx => absurd hx (hφ x)

theorem tm_subst {t r : Tm} {x : ℕ} {w : M.W} {a : ℕ → M.D} :
    M.tm w a (t.subst x r) = M.tm w (Function.update a x (M.tm w a r)) t := by
  induction t with
  | var n =>
    by_cases h : n = x
    · rw [h]; simp [Tm.subst, tm]
    · simp [Tm.subst, tm, h]
  | zero => rfl
  | succ t ih => exact congrArg (M.succ w) ih
  | add s t ih₁ ih₂ => exact congrArg₂ (M.add w) ih₁ ih₂
  | mul s t ih₁ ih₂ => exact congrArg₂ (M.mul w) ih₁ ih₂

theorem Rigid.tm_eq (hM : M.Rigid) (t : Tm) (w w' : M.W) (a : ℕ → M.D) :
    M.tm w a t = M.tm w' a t := by
  induction t with
  | var n => rfl
  | zero => exact (hM w w').1
  | succ t ih => change M.succ w _ = M.succ w' _; rw [ih, (hM w w').2.1]
  | add s t ih₁ ih₂ => change M.add w _ _ = M.add w' _ _; rw [ih₁, ih₂, (hM w w').2.2.1]
  | mul s t ih₁ ih₂ => change M.mul w _ _ = M.mul w' _ _; rw [ih₁, ih₂, (hM w w').2.2.2]

/-- Substitution of closed terms, for formulas in which `x` is not free in the scope of an operator, and
for all formulas if the terms are rigid. -/
theorem sat_subst {φ : Fm} {r : Tm} {x : ℕ} (hr : r.Closed) (h : φ.Ext x ∨ M.Rigid) {w : M.W}
    {a : ℕ → M.D} : M.Sat (φ.subst x r) w a ↔ M.Sat φ w (Function.update a x (M.tm w a r)) := by
  induction φ generalizing w a with
  | eq s t => rw [Fm.subst, sat_eq, sat_eq, tm_subst, tm_subst]
  | rel i ts =>
    change M.rel i w _ ↔ M.rel i w _
    rw [List.map_map]
    exact iff_of_eq (congrArg (M.rel i w) (List.map_congr_left fun t _ => tm_subst))
  | neg φ ih => exact not_congr (ih h)
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ (h.imp_left And.left)) (ih₂ (h.imp_left And.right))
  | all y φ ih =>
    by_cases hy : y = x
    · rw [Fm.subst, ite_eq_left hy, hy]
      refine forall_congr' fun d => ?_
      rw [Function.update_idem]
    · rw [Fm.subst, ite_eq_right hy]
      refine forall_congr' fun d => ?_
      rw [ih (h.imp_left fun h' => h'.resolve_left hy), Function.update_comm hy]
      rw [tm_congr (t := r) (a := Function.update a y d) (b := a) fun z hz => absurd hz (hr z)]
  | op i φ ih =>
    have key : ∀ w', M.Sat (φ.subst x r) w' a ↔ M.Sat φ w' (Function.update a x (M.tm w a r)) := by
      intro w'
      rcases h with h | h
      · rw [Fm.subst_of_not_free h]
        refine sat_congr fun z hz => (Function.update_of_ne (fun hzx => h ?_) _ _).symm
        rwa [← hzx]
      · rw [ih (Or.inr h), h.tm_eq r w' w a]
    cases i with
    | zero => exact forall_congr' key
    | succ i =>
      have : {w' | M.Sat (φ.subst x r) w' a} =
          {w' | M.Sat φ w' (Function.update a x (M.tm w a r))} := Set.ext key
      change w ∈ M.op i _ ↔ w ∈ M.op i _
      rw [this]

/-- "The sentences that hold at every world of a model in which Robinson arithmetic and S5 are valid, and in
which formulas that hold at the same worlds may replace each other, form a consistent theory of the kind
described."  This theorem gives the axioms and rules; `consistent` and `replaces` give the rest.  (The
condition on replacement holds here because every operator is interpreted by a function on sets of worlds.) -/
theorem theory (hQ : ∀ φ ∈ robinson, M.Valid φ) : Theory M.Valid M.Rigid where
  taut φ h w a := h (fun ψ => M.Sat ψ w a) ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  mp h₁ h₂ w a := h₁ w a (h₂ w a)
  gen x h w a d := h w _
  inst φ x t ht h w a hφ := (sat_subst ht h).2 (hφ _)
  mono φ ψ x w a h h' d := h d (h' d)
  distr φ ψ x hx w a h hφ d := by
    refine h d ((sat_congr fun y hy => ?_).2 hφ)
    refine Function.update_of_ne (fun hyx => hx ?_) _ _
    rwa [← hyx]
  refl t w a := rfl
  ident φ x t ht h w a he hφ := by
    have he' : a x = M.tm w a t := he
    rwa [sat_subst ht h, ← he', Function.update_eq_self] at hφ
  arith := hQ
  axK φ ψ _ _ w a h h' w' := h w' (h' w')
  axT φ _ w a h := h w
  ax5 φ _ w a h _ := h
  nec _ h _ a w' := h w' a

/-- The theory of a model is consistent. -/
theorem consistent : ¬ ∃ φ : Fm, M.Valid φ ∧ M.Valid (.neg φ) := by
  rintro ⟨φ, h₁, h₂⟩
  obtain ⟨w⟩ := M.nonempty
  exact h₂ w (fun _ => M.zero w) (h₁ w _)

/-- In a model, formulas that are true at the same worlds may replace each other in the scope of every
operator. -/
theorem replaces (i : ℕ) : Replaces M.Valid i := by
  intro φ ψ h w a
  have h' : ∀ w', M.Sat φ w' a ↔ M.Sat ψ w' a := fun w' => sat_iff.1 (h w' a)
  rw [sat_iff]
  cases i with
  | zero => exact forall_congr' h'
  | succ i =>
    have h₁ : {w' | M.Sat φ w' a} = {w' | M.Sat ψ w' a} := Set.ext h'
    change w ∈ M.op i _ ↔ w ∈ M.op i _
    rw [h₁]

/-- After Theorem 5.27: "in no such model does a formula satisfy both principles for all sentences".  This
holds for every formula `G(x)`, whether or not the arithmetical terms are rigid. -/
theorem _root_.AL.no_predicate_in_a_model (hQ : ∀ φ ∈ robinson, M.Valid φ) {G : Fm} {x : ℕ}
    (hG : ∀ y, G.Free y → y = x) :
    ¬ ((∀ φ : Fm, φ.Sentence → M.Valid (.imp (.box φ) (app G x φ))) ∧
      ∀ φ : Fm, φ.Sentence → M.Valid (.neg (.and (app G x φ) (app G x (.neg φ))))) :=
  theorem_5_27_replacement (theory hQ) hG replaces consistent

end KModel

/-! ### Stratification -/

/-- Every predicate `rel (2m)`, which stands for `G m`, that occurs in the formula has `m < n`: "no `G m`
with `m ≥ n` occurs". -/
def Fm.Below (n : ℕ) (φ : Fm) : Prop := ∀ m, φ.HasRel (2 * m) → m < n

section Stratification

variable {W : Type u} [Nonempty W]

/-- The model over the standard natural numbers in which `rel (2m)` holds of the numbers in `E m`, at
every world.  The other predicates and the operators are interpreted by `r` and `o`. -/
@[reducible] def levelModel (r : ℕ → W → List ℕ → Prop) (o : ℕ → Set W → Set W) (E : ℕ → Set ℕ) :
    KModel.{u, 0} where
  W := W
  D := ℕ
  nonempty := inferInstance
  zero _ := 0
  succ _ n := n + 1
  add _ m n := m + n
  mul _ m n := m * n
  rel i w ts := (i % 2 = 0 ∧ ∃ k, ts = [k] ∧ k ∈ E (i / 2)) ∨ (i % 2 = 1 ∧ r i w ts)
  op := o

variable (r : ℕ → W → List ℕ → Prop) (o : ℕ → Set W → Set W) (w₀ : W)

/-- For a formula in which only the predicates `G m` with `m < n` occur, only their extensions matter. -/
theorem levelModel_congr {E E' : ℕ → Set ℕ} {n : ℕ} (hE : ∀ m < n, E m = E' m) {φ : Fm}
    (hφ : φ.Below n) (w : W) (a : ℕ → ℕ) :
    (levelModel r o E).Sat φ w a ↔ (levelModel r o E').Sat φ w a := by
  have htm : ∀ (t : Tm) (w : W) (a : ℕ → ℕ),
      (levelModel r o E).tm w a t = (levelModel r o E').tm w a t := by
    intro t w a
    induction t with
    | var | zero => rfl
    | succ t ih => exact congrArg (· + 1) ih
    | add s t ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂
    | mul s t ih₁ ih₂ => exact congrArg₂ (· * ·) ih₁ ih₂
  induction φ generalizing w a with
  | eq s t =>
    change (levelModel r o E).tm w a s = (levelModel r o E).tm w a t ↔
      (levelModel r o E').tm w a s = (levelModel r o E').tm w a t
    rw [htm, htm]
  | rel i ts =>
    have h₁ : ts.map ((levelModel r o E).tm w a) = ts.map ((levelModel r o E').tm w a) :=
      List.map_congr_left fun t _ => htm t w a
    change (i % 2 = 0 ∧ ∃ k, ts.map ((levelModel r o E).tm w a) = [k] ∧ k ∈ E (i / 2)) ∨
        (i % 2 = 1 ∧ r i w (ts.map ((levelModel r o E).tm w a))) ↔
      (i % 2 = 0 ∧ ∃ k, ts.map ((levelModel r o E').tm w a) = [k] ∧ k ∈ E' (i / 2)) ∨
        (i % 2 = 1 ∧ r i w (ts.map ((levelModel r o E').tm w a)))
    rw [h₁]
    refine or_congr (and_congr_right fun hi => ?_) Iff.rfl
    rw [hE (i / 2) (hφ (i / 2) (show i = 2 * (i / 2) by omega))]
  | neg φ ih => exact not_congr (ih hφ w a)
  | imp φ ψ ih₁ ih₂ =>
    exact imp_congr (ih₁ (fun m hm => hφ m (Or.inl hm)) w a) (ih₂ (fun m hm => hφ m (Or.inr hm)) w a)
  | all x φ ih => exact forall_congr' fun d => ih hφ w _
  | op i φ ih =>
    cases i with
    | zero => exact forall_congr' fun w' => ih hφ w' a
    | succ i =>
      have : ({w' | (levelModel r o E).Sat φ w' a} : Set W) =
          {w' | (levelModel r o E').Sat φ w' a} := Set.ext fun w' => ih hφ w' a
      change w ∈ o i _ ↔ w ∈ o i _
      rw [this]

/-- The extension of `G n`: the codes of the sentences in which no `G m` with `m ≥ n` occurs and which
hold at the ideal world `w₀`.  It is defined by recursion on `n`. -/
def level (n : ℕ) : Set ℕ :=
  {k | ∃ φ : Fm, φ.code = k ∧ φ.Sentence ∧ φ.Below n ∧
    (levelModel r o fun m => if _h : m < n then level m else ∅).Sat φ w₀ (fun _ => 0)}
termination_by n

/-- The model of Section 5.6.2, with all predicates `G n`. -/
@[reducible] def stratified : KModel.{u, 0} := levelModel r o (level r o w₀)

/-- `G n` holds of `⌜φ⌝` iff `φ` is a sentence in which no `G m` with `m ≥ n` occurs and which holds at the
ideal world. -/
theorem mem_level (n : ℕ) (φ : Fm) : φ.code ∈ level r o w₀ n ↔
    φ.Sentence ∧ φ.Below n ∧ (stratified r o w₀).Sat φ w₀ (fun _ => (0 : ℕ)) := by
  have key : ∀ ψ : Fm, ψ.Below n → ((levelModel r o fun m => if _h : m < n then level r o w₀ m else ∅).Sat ψ
      w₀ (fun _ => (0 : ℕ)) ↔ (stratified r o w₀).Sat ψ w₀ (fun _ => (0 : ℕ))) := fun ψ hψ =>
    levelModel_congr r o (E' := level r o w₀) (fun _ hm => dite_eq_left hm) hψ w₀ _
  rw [level]
  constructor
  · rintro ⟨ψ, hc, h₁, h₂, h₃⟩
    obtain rfl := Fm.code_injective hc
    exact ⟨h₁, h₂, (key _ h₂).1 h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨φ, rfl, h₁, h₂, (key _ h₂).2 h₃⟩

/-- The formula `G n (x)`, with the variable `0`. -/
def GPred (n : ℕ) : Fm := .rel (2 * n) [.var 0]

theorem sat_GPred (n : ℕ) (φ : Fm) (w : W) (a : ℕ → ℕ) :
    (stratified r o w₀).Sat (app (GPred n) 0 φ) w a ↔ φ.code ∈ level r o w₀ n := by
  have h₁ : (stratified r o w₀).tm w a (quote φ) = φ.code := by
    unfold quote
    induction φ.code with
    | zero => rfl
    | succ k ih => exact congrArg (· + 1) ih
  change ((2 * n) % 2 = 0 ∧ ∃ k, [(stratified r o w₀).tm w a (quote φ)] = [k] ∧
    k ∈ level r o w₀ (2 * n / 2)) ∨ ((2 * n) % 2 = 1 ∧ _) ↔ _
  rw [h₁, show 2 * n / 2 = n by omega]
  constructor
  · rintro (⟨-, k, hk, h⟩ | ⟨h, -⟩)
    · rw [List.cons.injEq] at hk; exact hk.1 ▸ h
    · omega
  · exact fun h => Or.inl ⟨by omega, _, rfl, h⟩

/-- "If `G n (⌜φ⌝)` is interpreted as saying that `φ` holds at the ideal world …": it does, for the
sentences `φ` to which `G n` applies. -/
theorem GPred_iff {n : ℕ} {φ : Fm} (hs : φ.Sentence) (hb : φ.Below n) (w : W) (a b : ℕ → ℕ) :
    (stratified r o w₀).Sat (app (GPred n) 0 φ) w a ↔ (stratified r o w₀).Sat φ w₀ b := by
  rw [sat_GPred, mem_level]
  exact ⟨fun h => (KModel.sat_sentence hs _ _).1 h.2.2,
    fun h => ⟨hs, hb, (KModel.sat_sentence hs _ _).1 h⟩⟩

/-- Section 5.6.2: "with the same ideal world for every `n`, … the three principles hold at every
level." -/
theorem stratification (n : ℕ) {φ : Fm} (hs : φ.Sentence) (hb : φ.Below n) :
    (stratified r o w₀).Valid (.imp (.box φ) (app (GPred n) 0 φ)) ∧
    (stratified r o w₀).Valid (.neg (.and (app (GPred n) 0 φ) (app (GPred n) 0 (.neg φ)))) ∧
    (stratified r o w₀).Valid (.imp (app (GPred n) 0 φ) (.box (app (GPred n) 0 φ))) := by
  have key := GPred_iff r o w₀ hs hb
  have key' := GPred_iff r o w₀ (φ := .neg φ) hs hb
  refine ⟨fun w a h => (key w a a).2 (h w₀), fun w a h => ?_, fun w a h w' => ?_⟩
  · rw [KModel.sat_and] at h
    exact (key' w a a).1 h.2 ((key w a a).1 h.1)
  · exact (key w' a a).2 ((key w a a).1 h)

/-- The model is one "in which Robinson arithmetic and S5 are valid", and its terms are rigid. -/
theorem stratified_arithmetic : (∀ φ ∈ robinson, (stratified r o w₀).Valid φ) ∧
    (stratified r o w₀).Rigid := by
  refine ⟨fun φ hφ w a => ?_, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  simp only [robinson, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro (m : ℕ) h
    exact Nat.succ_ne_zero m h
  · intro (m : ℕ) (n : ℕ) h
    exact Nat.succ.inj h
  · intro (m : ℕ) h h'
    have hm : m ≠ 0 := h
    exact h' (m - 1) (show m = m - 1 + 1 by omega)
  · intro (m : ℕ); rfl
  · intro (m : ℕ) (n : ℕ)
    exact (rfl : m + (n + 1) = m + n + 1)
  · intro (m : ℕ); exact Nat.mul_zero m
  · intro (m : ℕ) (n : ℕ); exact Nat.mul_succ m n

/-- The hypotheses of `no_predicate_in_extended_AL` can be satisfied: `δ` is truth at one world, `ε` is falsity
there, and `η` applies to nothing. -/
theorem _root_.AL.extendsAL_satisfiable : ∃ T : Fm → Prop, Theory T True ∧ ExtendsAL T ∧
    ¬ ∃ φ : Fm, T φ ∧ T (.neg φ) := by
  let o : ℕ → Set Unit → Set Unit := fun i X => match i with
    | 0 => {_w | () ∈ X}
    | 1 => {_w | () ∉ X}
    | _ => ∅
  let M := stratified (fun _ _ _ => False) o ()
  obtain ⟨hQ, hR⟩ := stratified_arithmetic (fun _ _ _ => False) o ()
  refine ⟨M.Valid, eq_true hR ▸ KModel.theory hQ, ⟨fun φ h _ a w' => h w' a,
    fun φ ψ w a h h' w' => h w' (h' w'), fun φ ψ w a h => ?_, fun φ w a => ?_, fun φ w a => ?_⟩,
    KModel.consistent⟩
  · exact KModel.sat_iff.2 (KModel.sat_iff.1 (h ()))
  · exact KModel.sat_iff.2 Iff.rfl
  · refine KModel.sat_iff.2 (iff_of_false (fun h => h) fun h => ?_)
    obtain ⟨h₁, h₂⟩ := KModel.sat_and.1 h
    exact h₂ h₁

/-- "The sentence that says of itself that it is not `G n` contains `G n`, and so `G n` does not apply to
it."  There is such a sentence; and every sentence that is equivalent, at all worlds, to its not being
`G n` contains a predicate `G m` with `m ≥ n`. -/
theorem liar_above_its_level (n : ℕ) :
    (∃ l : Fm, l.Sentence ∧ (stratified r o w₀).Valid (.iff l (.neg (app (GPred n) 0 l))) ∧
      l.HasRel (2 * n) ∧ l.code ∉ level r o w₀ n) ∧
    ∀ l : Fm, l.Sentence → (stratified r o w₀).Valid (.iff l (.neg (app (GPred n) 0 l))) →
      ∃ m, n ≤ m ∧ l.HasRel (2 * m) := by
  obtain ⟨hQ, hR⟩ := stratified_arithmetic r o w₀
  constructor
  · obtain ⟨l, h₁, h₂, h₃⟩ := diagonal_lemma (KModel.theory hQ) (ψ := .neg (GPred n)) (x := 0)
      (by rintro y ⟨t, ht, hy⟩; rw [List.mem_singleton.1 ht] at hy; exact Eq.symm hy) (Or.inr hR)
    have h₄ : l.HasRel (2 * n) := h₃ _ rfl
    refine ⟨l, h₁, h₂, h₄, fun h => ?_⟩
    exact lt_irrefl n (((mem_level r o w₀ n l).1 h).2.1 n h₄)
  · intro l hs hl
    by_contra hn
    push Not at hn
    have hb : l.Below n := fun m hm => by
      by_contra hmn
      exact hn m (not_lt.1 hmn) hm
    have h₁ := KModel.sat_iff.1 (hl w₀ fun _ => (0 : ℕ))
    rw [KModel.sat_neg, GPred_iff r o w₀ hs hb w₀ _ fun _ => 0] at h₁
    tauto

end Stratification

end Arith

/-! ### The operator `δ` -/

/-- **Proposition 5.28 (No Necessary Liar for the Operator)** [prop:operator], first half. -/
theorem proposition_5_28_1 (φ : Fml) : ⊢ (∼□(φ ⭤ ∼(δ φ))) := by
  by_contra hn
  obtain ⟨W, D, w, -, hw⟩ := exists_designation (mt Derives.empty_iff.1 hn)
  rw [D.mem_truthSet_iff] at hw
  let K := designated (fun _ : W => D.star) D.ι D.g
  have h₁ : K.sat w (□(φ ⭤ ∼(δ φ))) := by
    by_contra h
    exact hw (((K.bool w).neg _).2 h)
  -- the biconditional fails at the designated world
  have h₂ := (K.box w _).1 h₁ D.star
  rw [(K.bool _).iff, (K.bool _).neg] at h₂
  have h₃ : K.sat D.star (δ φ) ↔ K.sat D.star φ := Iff.rfl
  tauto

/-- **Proposition 5.28 (No Necessary Liar for the Operator)** [prop:operator], second half. -/
theorem proposition_5_28_2 (φ : Fml) : ⊢ (∼□(φ ⭤ ∼(δ (□φ)))) := by
  by_contra hn
  obtain ⟨W, D, w, -, hw⟩ := exists_designation (mt Derives.empty_iff.1 hn)
  rw [D.mem_truthSet_iff] at hw
  let K := designated (fun _ : W => D.star) D.ι D.g
  have h₁ : K.sat w (□(φ ⭤ ∼(δ (□φ)))) := by
    by_contra h
    exact hw (((K.bool w).neg _).2 h)
  have h₂ : ∀ w', K.sat w' φ ↔ ¬ ∀ w'', K.sat w'' φ := fun w' => by
    have h := (K.box w _).1 h₁ w'
    rw [(K.bool _).iff, (K.bool _).neg] at h
    exact h.trans (not_congr (K.box D.star φ))
  by_cases hall : ∀ w'', K.sat w'' φ
  · exact (h₂ w).1 (hall w) hall
  · exact hall fun w'' => (h₂ w'').2 hall

/-- After Proposition 5.28: "No formula of `AL` is thus necessarily equivalent to the statement that it,
or its necessity, is not good", in any intended model. -/
theorem no_liar_for_operator {V : Type v} [LinearOrder V] {M : Model.{u} V} (hM : M.Intended)
    (φ : Fml) : ¬ (M ⊨ (φ ⭤ ∼(δ φ))) ∧ ¬ (M ⊨ (φ ⭤ ∼(δ (□φ)))) := by
  obtain ⟨w, hw⟩ := M.nonempty
  constructor
  · intro h
    have := Model.soundness hM (proposition_5_28_1 φ) ⟨w, hw⟩
    rw [Model.sat_neg, Model.sat_box] at this
    exact this h
  · intro h
    have := Model.soundness hM (proposition_5_28_2 φ) ⟨w, hw⟩
    rw [Model.sat_neg, Model.sat_box] at this
    exact this h

end AL
