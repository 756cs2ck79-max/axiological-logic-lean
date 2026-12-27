import AxiologicalLogic.ProofSystem
import Mathlib.Tactic.FinCases

/-!
# Derivations in `AL` (Sections 4.1 to 4.7)

Theorems 4.1, 4.2, 4.4, 4.6, 4.7, 4.8, Proposition 4.3, Lemma 4.11, and the derivability claims of the
text.  Each theorem is stated for every `Ax` that includes the schemata it uses, so its hypothesis
`axioms {…} ⊆ Ax` displays the dependencies.  With `axioms_subset _` as this hypothesis one gets the
statement about `⊢`.
-/

namespace AL

variable {Ax : Set Fml}

/-! ### Theorems 4.1 and 4.2 -/

/-- **Theorem 4.1 (Contradictions Are Non-Neutral)** [thm:contradiction-non-neutral], as the schema
`⊢ □¬φ → ¬η(φ)`, in which form Theorem 4.4 uses it.  The derivation uses BP, NW and only the conjunct
`◇¬𝔤` of CW (remark after Theorem 4.4). -/
theorem theorem_4_1 (h : axioms {.BP, .NW} ⊆ Ax) (hc : Prov Ax (◇(∼𝔤))) (φ : Fml) :
    Prov Ax (□(∼φ) ➝ ∼(η φ)) := by
  -- step 1: `□(⊥ → 𝔤)`
  have s₁ : Prov Ax (□(∼φ) ➝ □(φ ➝ 𝔤)) := .box_mono (.taut (by bool_taut))
  -- step 2: `¬□(¬⊥ → 𝔤)`, since otherwise `□𝔤`, against `◇¬𝔤`
  have s₂ : Prov Ax (□(∼φ) ➝ □(∼φ ➝ 𝔤) ➝ □(∼(∼𝔤))) := .box_mono₂ (.taut (by bool_taut))
  have s₂' : Prov Ax (□(∼φ) ➝ ∼□(∼φ ➝ 𝔤)) := .tc2 s₂ hc (by unfold Fml.dia; bool_taut)
  -- step 3 and BP
  exact .tc4 s₁ s₂' (.nw h) (.bp h φ 𝔤) (by bool_taut)

/-- **Theorem 4.1** for a formula whose negation is a theorem. -/
theorem theorem_4_1_rule (h : axioms {.BP, .NW} ⊆ Ax) (hc : Prov Ax (◇(∼𝔤))) {φ : Fml}
    (hφ : Prov Ax (□(∼φ))) : Prov Ax (∼(η φ)) := .mp (theorem_4_1 h hc φ) hφ

/-- **Theorem 4.2 (Tautologies Are Non-Neutral)** [cor:tautology-non-neutral], as the schema
`⊢ □φ → ¬η(φ)`.  Besides Theorem 4.1 it uses A3. -/
theorem theorem_4_2 (h : axioms {.BP, .NW, .A3} ⊆ Ax) (hc : Prov Ax (◇(∼𝔤))) (φ : Fml) :
    Prov Ax (□φ ➝ ∼(η φ)) := by
  have s₁ : Prov Ax (□φ ➝ □(∼(∼φ))) := .box_mono (.taut (by bool_taut))
  have s₂ := theorem_4_1 ((axioms_mono (by simp)).trans h) hc (∼φ)
  exact .tc3 s₁ s₂ (.a3 h φ) (by bool_taut)

/-- **Theorem 4.2** for a formula that is a theorem. -/
theorem theorem_4_2_rule (h : axioms {.BP, .NW, .A3} ⊆ Ax) (hc : Prov Ax (◇(∼𝔤))) {φ : Fml}
    (hφ : Prov Ax (□φ)) : Prov Ax (∼(η φ)) := .mp (theorem_4_2 h hc φ) hφ

/-! ### Proposition 4.3 -/

/-- The first part of the proof of Proposition 4.3, steps 1 to 8:
`⊢ ◇(φ ∧ 𝔤) → ¬η(φ)`. -/
theorem nonneutral_of_compatible (h : axioms {.BP, .A3, .CW, .NW} ⊆ Ax) (φ : Fml) :
    Prov Ax (◇(φ ⋏ 𝔤) ➝ ∼(η φ)) := by
  have s₁ : Prov Ax (□(φ ⋏ 𝔤 ➝ 𝔤)) := .nec (.taut (by bool_taut))
  have s₂ : Prov Ax (∼□(∼(φ ⋏ 𝔤) ➝ 𝔤)) := by
    have : Prov Ax (□(∼(φ ⋏ 𝔤) ➝ 𝔤) ➝ □(∼(∼𝔤))) := .box_mono (.taut (by bool_taut))
    exact .tc2 this (.cw h) (by unfold Fml.dia; bool_taut)
  have s₃ : Prov Ax (∼(η (φ ⋏ 𝔤))) := .tc4 s₁ s₂ (.nw h) (.bp h (φ ⋏ 𝔤) 𝔤) (by bool_taut)
  have s₄ : Prov Ax (∼(η (∼(φ ⋏ 𝔤)))) := .tc2 s₃ (.a3 h (φ ⋏ 𝔤)) (by bool_taut)
  have s₅ : Prov Ax (□(∼φ ➝ ∼(φ ⋏ 𝔤))) := .nec (.taut (by bool_taut))
  have s₆ : Prov Ax (◇(φ ⋏ 𝔤) ➝ ∼□(∼(∼φ) ➝ ∼(φ ⋏ 𝔤))) := by
    have : Prov Ax (□(∼(∼φ) ➝ ∼(φ ⋏ 𝔤)) ➝ □(∼(φ ⋏ 𝔤))) := .box_mono (.taut (by bool_taut))
    exact this.tc1 (by unfold Fml.dia; bool_taut)
  have s₇ : Prov Ax (◇(φ ⋏ 𝔤) ➝ ∼(η (∼φ))) :=
    .tc4 s₄ s₅ s₆ (.bp h (∼φ) (∼(φ ⋏ 𝔤))) (by bool_taut)
  exact .tc2 s₇ (.a3 h φ) (by bool_taut)

/-- **Proposition 4.3 (Universal Non-Neutrality from BP)** [prop:bp-unn]: `⊢ ¬η(φ)`, from BP, A3, CW
and NW together with S5, without the disjunction axiom. -/
theorem proposition_4_3 (h : axioms {.BP, .A3, .CW, .NW} ⊆ Ax) (φ : Fml) : Prov Ax (∼(η φ)) := by
  have s₁ := nonneutral_of_compatible h φ
  have s₂ : Prov Ax (◇(∼φ ⋏ 𝔤) ➝ ∼(η φ)) :=
    .tc2 (nonneutral_of_compatible h (∼φ)) (.a3 h φ) (by bool_taut)
  have s₃ : Prov Ax (□(∼(φ ⋏ 𝔤)) ➝ □(∼(∼φ ⋏ 𝔤)) ➝ □(∼𝔤)) := .box_mono₂ (.taut (by bool_taut))
  exact .tc4 s₁ s₂ s₃ (.cw h) (by unfold Fml.dia; bool_taut)

/-! ### Theorem 4.4 -/

/-- **Theorem 4.4 (Necessity Implies Goodness in `AL`)** [thm:necessity-goodness-full]:
`⊢ □φ → δ(φ)`.  As the remark after the theorem says, it uses the trichotomy part of A1, A2, A3, BP,
NW and the conjunct `◇¬𝔤` of CW. -/
theorem theorem_4_4 (h : axioms {.A1t, .A2, .A3, .BP, .NW} ⊆ Ax) (hc : Prov Ax (◇(∼𝔤))) (φ : Fml) :
    Prov Ax (□φ ➝ δ φ) :=
  .tc3 (theorem_4_2 ((axioms_mono (by intro s; simp; tauto)).trans h) hc φ) (.a1t h φ) (.a2 h φ)
    (by bool_taut)

/-- **Remark 4.5** and Section 5.5.2: the shorter derivation of `⊢ □φ → δ(φ)` from NW, A1, A4 and
MONO, without A2 and BP.  Only the trichotomy part of A1 is needed. -/
theorem nig_short (h : axioms {.NW, .A1t, .A4, .MONO} ⊆ Ax) (φ : Fml) : Prov Ax (□φ ➝ δ φ) := by
  -- one of `𝔤` and `¬𝔤` is good, and both strictly imply every necessary formula
  have s₁ : Prov Ax (δ 𝔤 ⋎ δ (∼𝔤)) := .tc3 (.nw h) (.a1t h 𝔤) (.a4 h 𝔤) (by bool_taut)
  have s₂ : Prov Ax (□φ ➝ □(𝔤 ➝ φ)) := .box_mono (.taut (by bool_taut))
  have s₃ : Prov Ax (□φ ➝ □(∼𝔤 ➝ φ)) := .box_mono (.taut (by bool_taut))
  exact .tc5 s₁ s₂ s₃ (.monoAx h 𝔤 φ) (.monoAx h (∼𝔤) φ) (by bool_taut)

/-! ### Theorems 4.6 and 4.7 -/

/-- **Theorem 4.6 (Non-Equivalence from Evaluative Difference)** [thm:eval-difference].  EXT and the
exclusivity part of A1 suffice; A4, which the proof in the text uses, is not needed. -/
theorem theorem_4_6 (h : axioms {.EXT, .A1e} ⊆ Ax) (φ ψ : Fml) :
    Prov Ax (δ φ ➝ ε ψ ➝ ∼□(φ ⭤ ψ)) :=
  .tc2 (.ext h φ ψ) (.a1e h ψ) (by bool_taut)

/-- **Theorem 4.7 (De Morgan-Style Relations)** [thm:demorgan].  MONO and the exclusivity part of A1
suffice; A4 is not needed. -/
theorem theorem_4_7 (h : axioms {.MONO, .A1e} ⊆ Ax) (φ ψ : Fml) :
    Prov Ax (δ (φ ⋏ ψ) ➝ ∼(ε φ ⋎ ε ψ)) := by
  have s₁ : Prov Ax (□(φ ⋏ ψ ➝ φ)) := .nec (.taut (by bool_taut))
  have s₂ : Prov Ax (□(φ ⋏ ψ ➝ ψ)) := .nec (.taut (by bool_taut))
  have s₃ : Prov Ax (δ (φ ⋏ ψ) ➝ δ φ ⋏ δ ψ) :=
    .tc4 s₁ s₂ (.monoAx h (φ ⋏ ψ) φ) (.monoAx h (φ ⋏ ψ) ψ) (by bool_taut)
  exact .tc3 s₃ (.a1e h φ) (.a1e h ψ) (by bool_taut)

/-! ### Theorem 4.8 -/

/-- **Theorem 4.8 (Iteration of `δ`)** [thm:iteration]: `⊢ δ(φ) ↔ δ(δ(φ))`. -/
theorem theorem_4_8 (φ : Fml) : ⊢ (δ φ ⭤ δ (δ φ)) := by
  have hAx := axioms_subset {.A1t, .A1e, .A2, .A3, .A4, .BP, .NW, .CW, .IP}
  have hc : Prov ALax (◇(∼𝔤)) := (Prov.cw hAx).tc1 (by bool_taut)
  have nig : ∀ χ, Prov ALax (□χ ➝ δ χ) := theorem_4_4 (axioms_subset _) hc
  have unn : ∀ χ, Prov ALax (∼(η χ)) := proposition_4_3 (axioms_subset _)
  -- left to right: IP, then Theorem 4.4
  have r : Prov ALax (δ φ ➝ δ (δ φ)) := .tc2 (.ip hAx φ) (nig (δ φ)) (by bool_taut)
  -- right to left, by reductio as in the text
  have s₁ : Prov ALax (∼(δ φ) ➝ δ (∼φ)) :=
    .tc3 (unn φ) (.a1t hAx φ) (.a4 hAx φ) (by bool_taut)
  have s₂ : Prov ALax (δ (∼φ) ➝ ∼(δ φ)) := .tc2 (.a1e hAx φ) (.a4 hAx φ) (by bool_taut)
  have s₃ : Prov ALax (□(δ (∼φ)) ➝ □(∼(δ φ))) := .box_mono s₂
  have s₄ : Prov ALax (δ (∼(δ φ)) ➝ ∼(δ (δ φ))) :=
    .tc2 (.a1e hAx (δ φ)) (.a4 hAx (δ φ)) (by bool_taut)
  have l : Prov ALax (∼(δ φ) ➝ ∼(δ (δ φ))) :=
    .tc5 s₁ (.ip hAx (∼φ)) s₃ (nig (∼(δ φ))) s₄ (by bool_taut)
  exact .tc2 r l (by bool_taut)

/-! ### Lemma 4.11 -/

/-- **Lemma 4.11(1) (Commutation with the Connectives)** [lem:completeness-facts], first part.  DISJ is
not used (Section 5.2). -/
theorem lemma_4_11_1 (h : axioms {.A1t, .A3, .A4, .BP, .CW, .NW} ⊆ Ax) (φ : Fml) :
    Prov Ax (δ φ ⋎ δ (∼φ)) :=
  .tc3 (proposition_4_3 ((axioms_mono (by intro s; simp; tauto)).trans h) φ) (.a1t h φ) (.a4 h φ)
    (by bool_taut)

/-- **Lemma 4.11(1)** [lem:completeness-facts], second part. -/
theorem lemma_4_11_1' (h : axioms {.A1t, .A1e, .A3, .A4, .BP, .CW, .NW} ⊆ Ax) (φ : Fml) :
    Prov Ax (∼(δ φ) ⭤ δ (∼φ)) :=
  .tc3 (lemma_4_11_1 ((axioms_mono (by intro s; simp; tauto)).trans h) φ) (.a1e h φ) (.a4 h φ)
    (by bool_taut)

/-- **Lemma 4.11(2) (Commutation with the Connectives)** [lem:completeness-facts]. -/
theorem lemma_4_11_2 (φ ψ : Fml) : ⊢ (δ φ ⋏ δ ψ ➝ δ (φ ⋏ ψ)) := by
  have hAx := axioms_subset {.EXT, .DISJ}
  have c := fun χ => lemma_4_11_1' (Ax := ALax) (axioms_subset _) χ
  have s₁ : Prov ALax (□(∼(φ ⋏ ψ) ⭤ ∼φ ⋎ ∼ψ)) := .nec (.taut (by bool_taut))
  have s₂ : Prov ALax (δ (∼(φ ⋏ ψ)) ➝ δ (∼φ) ⋎ δ (∼ψ)) :=
    .tc3 s₁ (.ext hAx (∼(φ ⋏ ψ)) (∼φ ⋎ ∼ψ)) (.disj hAx (∼φ) (∼ψ)) (by bool_taut)
  exact .tc4 s₂ (c (φ ⋏ ψ)) (c φ) (c ψ) (by bool_taut)

/-- **Lemma 4.11(3) (Commutation with the Connectives)** [lem:completeness-facts]. -/
theorem lemma_4_11_3 (φ ψ : Fml) : ⊢ (δ (φ ➝ ψ) ➝ δ φ ➝ δ ψ) := by
  have hAx := axioms_subset {.MONO}
  have s₁ : Prov ALax (□((φ ➝ ψ) ⋏ φ ➝ ψ)) := .nec (.taut (by bool_taut))
  exact .tc3 (lemma_4_11_2 (φ ➝ ψ) φ) s₁ (.monoAx hAx ((φ ➝ ψ) ⋏ φ) ψ) (by bool_taut)

/-! ### Frequently used theorems of `AL` -/

theorem thm_dia_not_wit : ⊢ ◇(∼𝔤) := (Prov.cw (axioms_subset {.CW})).tc1 (by bool_taut)
theorem thm_nig (φ : Fml) : ⊢ (□φ ➝ δ φ) := theorem_4_4 (axioms_subset _) thm_dia_not_wit φ
theorem thm_unn (φ : Fml) : ⊢ ∼(η φ) := proposition_4_3 (axioms_subset _) φ
theorem thm_not_good (φ : Fml) : ⊢ (∼(δ φ) ⭤ δ (∼φ)) := lemma_4_11_1' (axioms_subset _) φ
theorem thm_evil (φ : Fml) : ⊢ (ε φ ⭤ δ (∼φ)) := .a4 (axioms_subset {.A4}) φ
theorem thm_ip (φ : Fml) : ⊢ (δ φ ➝ □(δ φ)) := .ip (axioms_subset {.IP}) φ
theorem thm_mono (φ ψ : Fml) : ⊢ (□(φ ➝ ψ) ➝ δ φ ➝ δ ψ) :=
  (Prov.monoAx (axioms_subset {.MONO}) φ ψ).tc1 (by bool_taut)

/-- `⊢ φ → ψ` yields `⊢ δφ → δψ`. -/
theorem Thm.good_mono {φ ψ : Fml} (h : ⊢ (φ ➝ ψ)) : ⊢ (δ φ ➝ δ ψ) :=
  .mp (thm_mono φ ψ) (Prov.nec h)

/-! ### Derivability claims in the text of Section 4 -/

/-- Section 4.1, CW: an axiom `𝔤 ∧ ◇¬𝔤` would, with necessitation, yield `⊢ □𝔤` and `⊢ ◇¬𝔤`, and hence
an inconsistency. -/
theorem strong_witness_inconsistent :
    let Ax : Set Fml := {𝔤 ⋏ ◇(∼𝔤)}
    Prov Ax (□𝔤) ∧ Prov Ax (◇(∼𝔤)) ∧ ∀ φ, Prov Ax φ := by
  intro Ax
  have h : Prov Ax (𝔤 ⋏ ◇(∼𝔤)) := .ax rfl
  have h₁ : Prov Ax (□𝔤) := .nec (h.tc1 (by bool_taut))
  have h₂ : Prov Ax (◇(∼𝔤)) := h.tc1 (by bool_taut)
  have h₃ : Prov Ax (□𝔤 ➝ □(∼(∼𝔤))) := .box_mono (.taut (by bool_taut))
  exact ⟨h₁, h₂, fun φ => .tc3 h₁ h₂ h₃ (by unfold Fml.dia; bool_taut)⟩

/-- Section 4.3, Case 1: if both `φ` and `¬φ` necessarily imply `ψ`, then `ψ` is necessary.  Conversely, BP
is silent on every necessary `ψ`: "tautologies (which are implied by everything) do not make propositions
non-neutral precisely because the implication is symmetric".  Only S5 is used. -/
theorem symmetric_implication (φ ψ : Fml) :
    Prov Ax (□(φ ➝ ψ) ⋏ □(∼φ ➝ ψ) ➝ □ψ) ∧
      Prov Ax (□ψ ➝ ∼(□(φ ➝ ψ) ⋏ ∼□(∼φ ➝ ψ) ⋏ ∼(η ψ))) := by
  have h₁ : Prov Ax (□(φ ➝ ψ) ➝ □(∼φ ➝ ψ) ➝ □ψ) := .box_mono₂ (.taut (by bool_taut))
  have h₂ : Prov Ax (□ψ ➝ □(∼φ ➝ ψ)) := .box_mono (.taut (by bool_taut))
  exact ⟨h₁.tc1 (by bool_taut), h₂.tc1 (by bool_taut)⟩

/-- Section 4.1, DISJ-SEM: the converse implication follows from MONO. -/
theorem disj_converse (h : axioms {.MONO} ⊆ Ax) (φ ψ : Fml) :
    Prov Ax (δ φ ⋎ δ ψ ➝ δ (φ ⋎ ψ)) := by
  have s₁ : Prov Ax (□(φ ➝ φ ⋎ ψ)) := .nec (.taut (by bool_taut))
  have s₂ : Prov Ax (□(ψ ➝ φ ⋎ ψ)) := .nec (.taut (by bool_taut))
  exact .tc4 s₁ s₂ (.monoAx h φ (φ ⋎ ψ)) (.monoAx h ψ (φ ⋎ ψ)) (by bool_taut)

/-- Section 4.5: CIP for `δ` is IP weakened by the antecedent `□φ`, and CIP for `ε` follows from IP
and A4. -/
theorem cip_of_ip (h : axioms {.IP, .A4} ⊆ Ax) (φ : Fml) :
    Prov Ax (□φ ➝ δ φ ➝ □(δ φ)) ∧ Prov Ax (□φ ➝ ε (∼φ) ➝ □(ε (∼φ))) := by
  refine ⟨(Prov.ip h φ).tc1 (by bool_taut), ?_⟩
  have s₁ : Prov Ax (□(δ (∼(∼φ))) ➝ □(ε (∼φ))) :=
    .box_mono ((Prov.a4 h (∼φ)).tc1 (by bool_taut))
  exact .tc3 (.ip h (∼(∼φ))) (.a4 h (∼φ)) s₁ (by bool_taut)

/-- The seven axioms from which, by Section 4.6, the others are derivable.  A1 has two parts here. -/
def seven : Set Schema := {.A1t, .A1e, .A4, .CW, .NW, .MONO, .IP, .DISJ}

/-- Section 4.6, "The list is not minimal": A2, A3, BP, EXT, CIP for `δ` and CIP for `ε` are derivable
from the other seven axioms, so these seven have the same theorems as `AL`. -/
theorem seven_suffice (φ : Fml) : ⊢ φ ↔ Prov (axioms seven) φ := by
  refine ⟨fun h => ?_, fun h => h.mono (axioms_subset _)⟩
  have hAx : axioms seven ⊆ axioms seven := subset_rfl
  have hs : ∀ {S : Set Schema}, S ⊆ seven → axioms S ⊆ axioms seven := axioms_mono
  have nig : ∀ χ, Prov (axioms seven) (□χ ➝ δ χ) :=
    nig_short (hs (by intro s; simp [seven]; tauto))
  have ext : ∀ φ ψ, Prov (axioms seven) (□(φ ⭤ ψ) ➝ (δ φ ⭤ δ ψ)) := fun φ ψ => by
    have s₁ : Prov (axioms seven) (□(φ ⭤ ψ) ➝ □(φ ➝ ψ)) := .box_mono (.taut (by bool_taut))
    have s₂ : Prov (axioms seven) (□(φ ⭤ ψ) ➝ □(ψ ➝ φ)) := .box_mono (.taut (by bool_taut))
    exact .tc4 s₁ s₂ (.monoAx hAx φ ψ (by simp [seven])) (.monoAx hAx ψ φ (by simp [seven]))
      (by bool_taut)
  have a1t := fun χ => Prov.a1t hAx χ (by simp [seven])
  have a1e := fun χ => Prov.a1e hAx χ (by simp [seven])
  have a4 := fun χ => Prov.a4 hAx χ (by simp [seven])
  -- every `φ ∨ ¬φ` is good, so `φ` is good or evil, and not neutral
  have unn : ∀ χ, Prov (axioms seven) (∼(η χ)) := fun χ => by
    have s₁ : Prov (axioms seven) (δ (χ ⋎ ∼χ)) := .mp (nig _) (.nec (.taut (by bool_taut)))
    exact .tc4 s₁ (.disj hAx χ (∼χ) (by simp [seven])) (a4 χ) (a1e χ) (by bool_taut)
  induction h with
  | taut h => exact .taut h
  | K φ ψ => exact .K φ ψ
  | T φ => exact .T φ
  | four φ => exact .four φ
  | five φ => exact .five φ
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih
  | ax h =>
    obtain ⟨s, -, hs'⟩ := h
    cases s
    case A1t | A1e | A4 | CW | NW | MONO | IP | DISJ => exact .ax ⟨_, by simp [seven], hs'⟩
    case A2 =>
      obtain ⟨φ, rfl⟩ := hs'
      exact .tc2 (nig φ) (a1e φ) (by bool_taut)
    case A3 =>
      obtain ⟨φ, rfl⟩ := hs'
      exact .tc2 (unn φ) (unn (∼φ)) (by bool_taut)
    case BP =>
      obtain ⟨φ, ψ, rfl⟩ := hs'
      exact (unn φ).tc1 (by bool_taut)
    case EXT =>
      obtain ⟨φ, ψ, rfl⟩ := hs'
      exact ext φ ψ
    case CIPd =>
      obtain ⟨φ, rfl⟩ := hs'
      exact (cip_of_ip (hs (by intro s; simp [seven]; tauto)) φ).1
    case CIPe =>
      obtain ⟨φ, rfl⟩ := hs'
      exact (cip_of_ip (hs (by intro s; simp [seven]; tauto)) φ).2

/-- Section 4.6: EXT with A1 and A4 gives A3, without DISJ. -/
theorem a3_of_ext (h : axioms {.EXT, .A1t, .A1e, .A4} ⊆ Ax) (φ : Fml) : Prov Ax (η φ ⭤ η (∼φ)) := by
  have s₁ : Prov Ax (δ φ ⭤ δ (∼(∼φ))) := .mp (.ext h φ (∼(∼φ))) (.nec (.taut (by bool_taut)))
  have s₂ : Prov Ax (η φ ⭤ ∼(δ φ) ⋏ ∼(ε φ)) := .tc2 (.a1t h φ) (.a1e h φ) (by bool_taut)
  have s₃ : Prov Ax (η (∼φ) ⭤ ∼(δ (∼φ)) ⋏ ∼(ε (∼φ))) :=
    .tc2 (.a1t h (∼φ)) (.a1e h (∼φ)) (by bool_taut)
  exact .tc5 s₁ s₂ s₃ (.a4 h φ) (.a4 h (∼φ)) (by bool_taut)

end AL
