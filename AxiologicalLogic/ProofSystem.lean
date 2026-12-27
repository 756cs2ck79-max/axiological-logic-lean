import AxiologicalLogic.Syntax
import Mathlib.Data.Set.Insert

/-!
# The proof system `AL` (Sections 4.1, 4.5 to 4.7)

`Prov Ax φ` says that `φ` is derivable by modus ponens and necessitation from the instances of the
axiom schemata of S5 (classical tautologies, K, T, 4, 5) and from the formulas in `Ax`.
The axiom schemata of `AL` are listed in `Schema`; `axioms S` is the set of all instances of the
schemata in `S`, and `AL = axioms univ`.  A theorem that is stated for all `Ax ⊇ axioms S` uses only
the schemata in `S`, besides S5.
-/

namespace AL

/-! ### Tautologies -/

/-- A Boolean valuation of all formulas: it respects `¬` and `∨` and treats every other formula as an
atom. -/
structure BoolVal (v : Fml → Prop) : Prop where
  neg : ∀ φ, v (∼φ) ↔ ¬ v φ
  or : ∀ φ ψ, v (φ ⋎ ψ) ↔ v φ ∨ v ψ

/-- Classical tautologies, in the full language. -/
def Taut (φ : Fml) : Prop := ∀ v, BoolVal v → v φ

namespace BoolVal
variable {v : Fml → Prop} (h : BoolVal v)
include h

theorem imp (φ ψ : Fml) : v (φ ➝ ψ) ↔ (v φ → v ψ) := by rw [Fml.imp, h.or, h.neg]; tauto
theorem and (φ ψ : Fml) : v (φ ⋏ ψ) ↔ v φ ∧ v ψ := by
  rw [Fml.and, h.neg, h.or, h.neg, h.neg]; tauto
theorem iff (φ ψ : Fml) : v (φ ⭤ ψ) ↔ (v φ ↔ v ψ) := by rw [Fml.iff, h.and, h.imp, h.imp]; tauto
theorem top : v ⊤' := by rw [Fml.top, h.or, h.neg]; tauto
theorem bot : ¬ v ⊥' := by rw [Fml.bot, h.neg]; exact not_not.2 h.top

theorem conj (l : List Fml) : v (Fml.conj l) ↔ ∀ φ ∈ l, v φ := by
  induction l with
  | nil => simp [Fml.conj, h.top]
  | cons φ l ih =>
    cases l with
    | nil => simp [Fml.conj]
    | cons ψ l => rw [Fml.conj, h.and, ih]; simp

theorem disj (l : List Fml) : v (Fml.disj l) ↔ ∃ φ ∈ l, v φ := by
  induction l with
  | nil => simp [Fml.disj, h.bot]
  | cons φ l ih =>
    cases l with
    | nil => simp [Fml.disj]
    | cons ψ l => rw [Fml.disj, h.or, ih]; simp

end BoolVal

/-- Unfold a Boolean valuation on the connectives and finish by propositional reasoning. -/
macro "bool_taut" : tactic =>
  `(tactic| (intro v hv; simp only [hv.neg, hv.or, hv.imp, hv.and, hv.iff, hv.top, hv.bot]; tauto))

/-! ### Derivability -/

/-- `Prov Ax φ`: `φ` is derivable by modus ponens and necessitation from the axiom schemata of S5 and
the formulas in `Ax` (Section 4.7). -/
inductive Prov (Ax : Set Fml) : Fml → Prop
  /-- classical tautologies -/
  | taut {φ : Fml} : Taut φ → Prov Ax φ
  /-- axiom K -/
  | K (φ ψ : Fml) : Prov Ax (□(φ ➝ ψ) ➝ □φ ➝ □ψ)
  /-- axiom T -/
  | T (φ : Fml) : Prov Ax (□φ ➝ φ)
  /-- axiom 4 -/
  | four (φ : Fml) : Prov Ax (□φ ➝ □(□φ))
  /-- axiom 5 -/
  | five (φ : Fml) : Prov Ax (◇φ ➝ □(◇φ))
  /-- the additional axioms -/
  | ax {φ : Fml} : φ ∈ Ax → Prov Ax φ
  /-- modus ponens -/
  | mp {φ ψ : Fml} : Prov Ax (φ ➝ ψ) → Prov Ax φ → Prov Ax ψ
  /-- necessitation -/
  | nec {φ : Fml} : Prov Ax φ → Prov Ax (□φ)

variable {Ax Ax' : Set Fml} {φ ψ χ θ a b c d : Fml}

theorem Prov.mono (h : Ax ⊆ Ax') (hφ : Prov Ax φ) : Prov Ax' φ := by
  induction hφ with
  | taut h => exact .taut h
  | K φ ψ => exact .K φ ψ
  | T φ => exact .T φ
  | four φ => exact .four φ
  | five φ => exact .five φ
  | ax h' => exact .ax (h h')
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih

namespace Prov

/-! Closure under tautological consequence of one to five theorems. -/

theorem tc1 (h₁ : Prov Ax a) (h : ∀ v, BoolVal v → v a → v φ) : Prov Ax φ :=
  .mp (.taut fun v hv => (hv.imp _ _).2 (h v hv)) h₁

theorem tc2 (h₁ : Prov Ax a) (h₂ : Prov Ax b) (h : ∀ v, BoolVal v → v a → v b → v φ) :
    Prov Ax φ :=
  .mp (h₁.tc1 (φ := b ➝ φ) fun v hv ha => (hv.imp _ _).2 (h v hv ha)) h₂

theorem tc3 (h₁ : Prov Ax a) (h₂ : Prov Ax b) (h₃ : Prov Ax c)
    (h : ∀ v, BoolVal v → v a → v b → v c → v φ) : Prov Ax φ :=
  .mp (tc2 h₁ h₂ (φ := c ➝ φ) fun v hv ha hb => (hv.imp _ _).2 (h v hv ha hb)) h₃

theorem tc4 (h₁ : Prov Ax a) (h₂ : Prov Ax b) (h₃ : Prov Ax c) (h₄ : Prov Ax d)
    (h : ∀ v, BoolVal v → v a → v b → v c → v d → v φ) : Prov Ax φ :=
  .mp (tc3 h₁ h₂ h₃ (φ := d ➝ φ) fun v hv ha hb hc => (hv.imp _ _).2 (h v hv ha hb hc)) h₄

theorem tc5 {e : Fml} (h₁ : Prov Ax a) (h₂ : Prov Ax b) (h₃ : Prov Ax c) (h₄ : Prov Ax d)
    (h₅ : Prov Ax e) (h : ∀ v, BoolVal v → v a → v b → v c → v d → v e → v φ) : Prov Ax φ :=
  .mp (tc4 h₁ h₂ h₃ h₄ (φ := e ➝ φ) fun v hv ha hb hc hd => (hv.imp _ _).2 (h v hv ha hb hc hd)) h₅

/-- `⊢ φ → ψ` yields `⊢ □φ → □ψ`. -/
theorem box_mono (h : Prov Ax (φ ➝ ψ)) : Prov Ax (□φ ➝ □ψ) := .mp (.K φ ψ) h.nec

/-- `⊢ φ → (ψ → χ)` yields `⊢ □φ → (□ψ → □χ)`. -/
theorem box_mono₂ (h : Prov Ax (φ ➝ ψ ➝ χ)) : Prov Ax (□φ ➝ □ψ ➝ □χ) :=
  tc2 h.box_mono (.K ψ χ) (by bool_taut)

/-- `⊢ φ → ψ` yields `⊢ ◇φ → ◇ψ`. -/
theorem dia_mono (h : Prov Ax (φ ➝ ψ)) : Prov Ax (◇φ ➝ ◇ψ) := by
  have h₁ : Prov Ax (∼ψ ➝ ∼φ) := h.tc1 (by bool_taut)
  exact h₁.box_mono.tc1 (by unfold Fml.dia; bool_taut)

/-- The negation of a formula `□φ` is necessary if true (5, 4 and T). -/
theorem not_box_imp_box_not_box (φ : Fml) : Prov Ax (∼□φ ➝ □(∼□φ)) := by
  -- `¬□φ` is `◇¬φ` up to a double negation
  have h₁ : Prov Ax (□φ ➝ □(∼(∼φ))) := box_mono (.taut (by bool_taut))
  have h₂ : Prov Ax (□(∼(∼φ)) ➝ □φ) := box_mono (.taut (by bool_taut))
  have h₃ : Prov Ax (◇(∼φ) ➝ □(◇(∼φ))) := .five _
  have h₄ : Prov Ax (□(◇(∼φ)) ➝ □(∼□φ)) :=
    box_mono (h₁.tc1 (by unfold Fml.dia; bool_taut))
  exact tc3 h₂ h₃ h₄ (by unfold Fml.dia; bool_taut)

end Prov

/-! ### The axiom schemata of `AL` -/

/-- Names of the axiom schemata of `AL` (Sections 4.1, 4.4.1, 4.4.2, 4.5; collected in Section 4.6).
Axiom A1 of the paper has two parts, *trichotomy* `A1t` and *exclusivity* `A1e`. -/
inductive Schema
  | A1t | A1e | A2 | A3 | A4 | BP | CW | NW | DISJ | EXT | MONO | CIPd | CIPe | IP
  deriving DecidableEq

/-- The instances of the axiom schemata. -/
def Schema.inst : Schema → Set Fml
  | .A1t => {χ | ∃ φ, χ = δ φ ⋎ ε φ ⋎ η φ}
  | .A1e => {χ | ∃ φ, χ = ∼(δ φ ⋏ ε φ) ⋏ ∼(δ φ ⋏ η φ) ⋏ ∼(ε φ ⋏ η φ)}
  | .A2 => {χ | ∃ φ, χ = (□φ ➝ ∼(ε φ))}
  | .A3 => {χ | ∃ φ, χ = (η φ ⭤ η (∼φ))}
  | .A4 => {χ | ∃ φ, χ = (ε φ ⭤ δ (∼φ))}
  | .BP => {χ | ∃ φ ψ, χ = (□(φ ➝ ψ) ⋏ ∼□(∼φ ➝ ψ) ⋏ ∼(η ψ) ➝ ∼(η φ))}
  | .CW => {◇𝔤 ⋏ ◇(∼𝔤)}
  | .NW => {∼(η 𝔤)}
  | .DISJ => {χ | ∃ φ ψ, χ = (δ (φ ⋎ ψ) ➝ δ φ ⋎ δ ψ)}
  | .EXT => {χ | ∃ φ ψ, χ = (□(φ ⭤ ψ) ➝ (δ φ ⭤ δ ψ))}
  | .MONO => {χ | ∃ φ ψ, χ = (□(φ ➝ ψ) ⋏ δ φ ➝ δ ψ)}
  | .CIPd => {χ | ∃ φ, χ = (□φ ➝ δ φ ➝ □(δ φ))}
  | .CIPe => {χ | ∃ φ, χ = (□φ ➝ ε (∼φ) ➝ □(ε (∼φ)))}
  | .IP => {χ | ∃ φ, χ = (δ φ ➝ □(δ φ))}

/-- The instances of the schemata in `S`. -/
def axioms (S : Set Schema) : Set Fml := {χ | ∃ s ∈ S, χ ∈ s.inst}

/-- The axioms of `AL` besides those of S5 (Section 4.6). -/
def ALax : Set Fml := axioms Set.univ

/-- `⊢ φ`: `φ` is a theorem of `AL`. -/
def Thm (φ : Fml) : Prop := Prov ALax φ

@[inherit_doc] scoped notation:50 "⊢ " φ:51 => Thm φ

theorem axioms_mono {S T : Set Schema} (h : S ⊆ T) : axioms S ⊆ axioms T :=
  fun _ ⟨s, hs, hχ⟩ => ⟨s, h hs, hχ⟩

theorem axioms_subset (S : Set Schema) : axioms S ⊆ ALax := axioms_mono (Set.subset_univ S)

section Instances

variable {S : Set Schema} (h : axioms S ⊆ Ax)
include h

theorem Prov.of_schema {s : Schema} (hs : s ∈ S) {χ : Fml} (hχ : χ ∈ s.inst) : Prov Ax χ :=
  .ax (h ⟨s, hs, hχ⟩)

/-! One lemma for each schema; the side condition that the schema belongs to `S` is proved by
`simp`. -/

theorem Prov.a1t (φ : Fml) (hs : Schema.A1t ∈ S := by simp) : Prov Ax (δ φ ⋎ ε φ ⋎ η φ) :=
  .of_schema h hs ⟨φ, rfl⟩
theorem Prov.a1e (φ : Fml) (hs : Schema.A1e ∈ S := by simp) :
    Prov Ax (∼(δ φ ⋏ ε φ) ⋏ ∼(δ φ ⋏ η φ) ⋏ ∼(ε φ ⋏ η φ)) := .of_schema h hs ⟨φ, rfl⟩
theorem Prov.a2 (φ : Fml) (hs : Schema.A2 ∈ S := by simp) : Prov Ax (□φ ➝ ∼(ε φ)) :=
  .of_schema h hs ⟨φ, rfl⟩
theorem Prov.a3 (φ : Fml) (hs : Schema.A3 ∈ S := by simp) : Prov Ax (η φ ⭤ η (∼φ)) :=
  .of_schema h hs ⟨φ, rfl⟩
theorem Prov.a4 (φ : Fml) (hs : Schema.A4 ∈ S := by simp) : Prov Ax (ε φ ⭤ δ (∼φ)) :=
  .of_schema h hs ⟨φ, rfl⟩
theorem Prov.bp (φ ψ : Fml) (hs : Schema.BP ∈ S := by simp) :
    Prov Ax (□(φ ➝ ψ) ⋏ ∼□(∼φ ➝ ψ) ⋏ ∼(η ψ) ➝ ∼(η φ)) := .of_schema h hs ⟨φ, ψ, rfl⟩
theorem Prov.cw (hs : Schema.CW ∈ S := by simp) : Prov Ax (◇𝔤 ⋏ ◇(∼𝔤)) := .of_schema h hs rfl
theorem Prov.nw (hs : Schema.NW ∈ S := by simp) : Prov Ax (∼(η 𝔤)) := .of_schema h hs rfl
theorem Prov.disj (φ ψ : Fml) (hs : Schema.DISJ ∈ S := by simp) :
    Prov Ax (δ (φ ⋎ ψ) ➝ δ φ ⋎ δ ψ) := .of_schema h hs ⟨φ, ψ, rfl⟩
theorem Prov.ext (φ ψ : Fml) (hs : Schema.EXT ∈ S := by simp) :
    Prov Ax (□(φ ⭤ ψ) ➝ (δ φ ⭤ δ ψ)) := .of_schema h hs ⟨φ, ψ, rfl⟩
theorem Prov.monoAx (φ ψ : Fml) (hs : Schema.MONO ∈ S := by simp) :
    Prov Ax (□(φ ➝ ψ) ⋏ δ φ ➝ δ ψ) := .of_schema h hs ⟨φ, ψ, rfl⟩
theorem Prov.cipd (φ : Fml) (hs : Schema.CIPd ∈ S := by simp) : Prov Ax (□φ ➝ δ φ ➝ □(δ φ)) :=
  .of_schema h hs ⟨φ, rfl⟩
theorem Prov.cipe (φ : Fml) (hs : Schema.CIPe ∈ S := by simp) :
    Prov Ax (□φ ➝ ε (∼φ) ➝ □(ε (∼φ))) := .of_schema h hs ⟨φ, rfl⟩
theorem Prov.ip (φ : Fml) (hs : Schema.IP ∈ S := by simp) : Prov Ax (δ φ ➝ □(δ φ)) :=
  .of_schema h hs ⟨φ, rfl⟩

end Instances

/-! ### Uniform substitution (Section 2.1) -/

theorem subst_imp (σ : ℕ → Fml) : (φ ➝ ψ).subst σ = (φ.subst σ ➝ ψ.subst σ) := rfl
theorem subst_and (σ : ℕ → Fml) : (φ ⋏ ψ).subst σ = φ.subst σ ⋏ ψ.subst σ := rfl
theorem subst_iff (σ : ℕ → Fml) : (φ ⭤ ψ).subst σ = (φ.subst σ ⭤ ψ.subst σ) := rfl
theorem subst_dia (σ : ℕ → Fml) : (◇φ).subst σ = ◇(φ.subst σ) := rfl

theorem Taut.subst (σ : ℕ → Fml) (h : Taut φ) : Taut (φ.subst σ) := fun v hv =>
  h (fun χ => v (χ.subst σ)) ⟨fun _ => hv.neg _, fun _ _ => hv.or _ _⟩

theorem Schema.inst_subst (σ : ℕ → Fml) (s : Schema) (h : φ ∈ s.inst) : φ.subst σ ∈ s.inst := by
  cases s <;> simp only [Schema.inst, Set.mem_ofPred_eq, Set.mem_singleton_iff] at h ⊢
  case A1t | A1e | A2 | A3 | A4 | CIPd | CIPe | IP =>
    obtain ⟨φ, rfl⟩ := h; exact ⟨φ.subst σ, rfl⟩
  case BP | DISJ | EXT | MONO =>
    obtain ⟨φ, ψ, rfl⟩ := h; exact ⟨φ.subst σ, ψ.subst σ, rfl⟩
  case CW | NW => rw [h]; rfl

/-- The theorems from any set of schemata are closed under uniform substitution for propositional
variables; `𝔤` is left unchanged. -/
theorem Prov.subst {S : Set Schema} (σ : ℕ → Fml) (h : Prov (axioms S) φ) :
    Prov (axioms S) (φ.subst σ) := by
  induction h with
  | taut h => exact .taut (h.subst σ)
  | K φ ψ => exact .K _ _
  | T φ => exact .T _
  | four φ => exact .four _
  | five φ => exact .five _
  | ax h => obtain ⟨s, hs, hχ⟩ := h; exact .ax ⟨s, hs, s.inst_subst σ hχ⟩
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih

theorem Thm.subst (σ : ℕ → Fml) (h : ⊢ φ) : ⊢ φ.subst σ := Prov.subst σ h

/-! ### Derivability from premises (Section 4.7) -/

/-- `Γ ⊢ φ` as defined in Section 4.7: `⊢ φ`, or `⊢ (γ₁ ∧ … ∧ γₙ) → φ` for some `γ₁, …, γₙ ∈ Γ`
(`n ≥ 1`).  Necessitation is not applied to premises. -/
def Derives (Ax : Set Fml) (Γ : Set Fml) (φ : Fml) : Prop :=
  Prov Ax φ ∨ ∃ l : List Fml, l ≠ [] ∧ (∀ γ ∈ l, γ ∈ Γ) ∧ Prov Ax (Fml.conj l ➝ φ)

/-- `Γ` is *consistent*: there is no `ψ` with `Γ ⊢ ψ` and `Γ ⊢ ¬ψ`. -/
def Consistent (Ax : Set Fml) (Γ : Set Fml) : Prop := ¬ ∃ ψ, Derives Ax Γ ψ ∧ Derives Ax Γ (∼ψ)

/-- `Γ` is *maximal consistent*: it is consistent and contains `ψ` or `¬ψ` for every `ψ`. -/
def MaxConsistent (Ax : Set Fml) (Γ : Set Fml) : Prop :=
  Consistent Ax Γ ∧ ∀ ψ, ψ ∈ Γ ∨ ∼ψ ∈ Γ

variable {Γ Γ' : Set Fml}

/-- A more convenient form of the definition: the list may be empty. -/
theorem derives_iff : Derives Ax Γ φ ↔
    ∃ l : List Fml, (∀ γ ∈ l, γ ∈ Γ) ∧ Prov Ax (Fml.conj l ➝ φ) := by
  constructor
  · rintro (h | ⟨l, _, hl, h⟩)
    · exact ⟨[], by simp, h.tc1 (by bool_taut)⟩
    · exact ⟨l, hl, h⟩
  · rintro ⟨l, hl, h⟩
    rcases eq_or_ne l [] with rfl | hne
    · exact Or.inl (h.tc1 (by unfold Fml.conj; bool_taut))
    · exact Or.inr ⟨l, hne, hl, h⟩

namespace Derives

theorem of_prov (h : Prov Ax φ) : Derives Ax Γ φ := Or.inl h

theorem of_mem (h : φ ∈ Γ) : Derives Ax Γ φ :=
  Or.inr ⟨[φ], by simp, by simpa using h, .taut (by unfold Fml.conj; bool_taut)⟩

theorem mono (h : Γ ⊆ Γ') (hφ : Derives Ax Γ φ) : Derives Ax Γ' φ :=
  hφ.imp_right fun ⟨l, hne, hl, hp⟩ => ⟨l, hne, fun γ hγ => h (hl γ hγ), hp⟩

/-- Closure under tautological consequence of two derivable formulas. -/
theorem tc2 (h₁ : Derives Ax Γ a) (h₂ : Derives Ax Γ b)
    (h : ∀ v, BoolVal v → v a → v b → v φ) : Derives Ax Γ φ := by
  obtain ⟨l₁, hl₁, hp₁⟩ := derives_iff.1 h₁
  obtain ⟨l₂, hl₂, hp₂⟩ := derives_iff.1 h₂
  refine derives_iff.2 ⟨l₁ ++ l₂, ?_, Prov.tc2 hp₁ hp₂ fun v hv k₁ k₂ => ?_⟩
  · intro γ hγ
    rcases List.mem_append.1 hγ with hγ | hγ
    · exact hl₁ γ hγ
    · exact hl₂ γ hγ
  · rw [hv.imp, hv.conj] at *
    exact fun hc => h v hv (k₁ fun φ hφ => hc φ (List.mem_append_left _ hφ))
      (k₂ fun φ hφ => hc φ (List.mem_append_right _ hφ))

theorem tc1 (h₁ : Derives Ax Γ a) (h : ∀ v, BoolVal v → v a → v φ) : Derives Ax Γ φ :=
  tc2 h₁ h₁ fun v hv k _ => h v hv k

theorem mp (h₁ : Derives Ax Γ (φ ➝ ψ)) (h₂ : Derives Ax Γ φ) : Derives Ax Γ ψ :=
  tc2 h₁ h₂ (by bool_taut)

/-- From theorems and derivable formulas: `⊢ φ → ψ` and `Γ ⊢ φ` give `Γ ⊢ ψ`. -/
theorem mp' (h₁ : Prov Ax (φ ➝ ψ)) (h₂ : Derives Ax Γ φ) : Derives Ax Γ ψ := mp (of_prov h₁) h₂

theorem conj (l : List Fml) (h : ∀ φ ∈ l, Derives Ax Γ φ) : Derives Ax Γ (Fml.conj l) := by
  induction l with
  | nil => exact of_prov (.taut fun v hv => hv.top)
  | cons φ l ih =>
    refine tc2 (h φ (by simp)) (ih fun ψ hψ => h ψ (by simp [hψ])) fun v hv h₁ h₂ => ?_
    rw [hv.conj] at h₂ ⊢
    simpa using ⟨h₁, h₂⟩

/-- The deduction theorem. -/
theorem deduction : Derives Ax (insert φ Γ) ψ ↔ Derives Ax Γ (φ ➝ ψ) := by
  constructor
  · intro h
    obtain ⟨l, hl, hp⟩ := derives_iff.1 h
    classical
    refine derives_iff.2 ⟨l.filter (· ≠ φ), ?_, hp.tc1 fun v hv hc => ?_⟩
    · intro γ hγ
      simp only [List.mem_filter, decide_eq_true_eq] at hγ
      exact (Set.mem_insert_iff.1 (hl γ hγ.1)).resolve_left hγ.2
    · rw [hv.imp, hv.conj] at *
      intro hrest
      rw [hv.imp]
      refine fun hφ => hc fun χ hχ => ?_
      by_cases he : χ = φ
      · rw [he]; exact hφ
      · exact hrest χ (by simp [hχ, he])
  · intro h
    exact mp (h.mono (Set.subset_insert _ _)) (of_mem (Set.mem_insert _ _))

/-- Transitivity of derivability. -/
theorem trans (h : ∀ γ ∈ Γ', Derives Ax Γ γ) (hφ : Derives Ax Γ' φ) : Derives Ax Γ φ := by
  obtain ⟨l, hl, hp⟩ := derives_iff.1 hφ
  exact mp' hp (conj l fun γ hγ => h γ (hl γ hγ))

theorem empty_iff : Derives Ax ∅ φ ↔ Prov Ax φ := by
  refine ⟨fun h => ?_, of_prov⟩
  obtain ⟨l, hl, hp⟩ := derives_iff.1 h
  have : l = [] := List.eq_nil_iff_forall_not_mem.2 fun γ hγ => hl γ hγ
  subst this
  exact hp.tc1 (by unfold Fml.conj; bool_taut)

/-- Derivability from one premise. -/
theorem singleton_iff : Derives Ax {φ} ψ ↔ Prov Ax (φ ➝ ψ) := by
  rw [← empty_iff, ← deduction]
  simp

theorem prov_mono (h : Ax ⊆ Ax') (hφ : Derives Ax Γ φ) : Derives Ax' Γ φ :=
  hφ.imp (Prov.mono h) fun ⟨l, hne, hl, hp⟩ => ⟨l, hne, hl, hp.mono h⟩

end Derives

/-- `Γ` is consistent iff `⊥` is not derivable from it. -/
theorem consistent_iff : Consistent Ax Γ ↔ ¬ Derives Ax Γ ⊥' := by
  refine not_congr ⟨fun ⟨ψ, h₁, h₂⟩ => h₁.tc2 h₂ (by bool_taut), fun h => ⟨⊥', h, h.tc1 (by bool_taut)⟩⟩

end AL
