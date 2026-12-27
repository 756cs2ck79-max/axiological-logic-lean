import AxiologicalLogic.Soundness
import Mathlib.Order.Zorn
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Set

/-!
# Designation models and strong completeness (Section 4.7)

Definition 4.9, Lemma 4.10, Theorem 4.12, the claims after it and Remark 4.13.
-/

namespace AL

universe u v

/-! ### Definition 4.9 and Lemma 4.10 -/

/-- **Definition 4.9 (Designation Structure)** [def:designation]: `D = (W, ι, w*)`.  The component
`g` is `ι(𝔤)`. -/
structure Designation (W : Type u) where
  ι : ℕ → Set W
  g : Set W
  g_nonempty : g.Nonempty
  g_ne_univ : g ≠ Set.univ
  star : W

namespace Designation

variable {W : Type u} (D : Designation W)

/-- The truth set `|φ|_D` (Definition 4.9).  `{_w | P}` is `W` if `P` holds and `∅` otherwise, see
`truthSet_box`, `truthSet_good` and `truthSet_evil`. -/
def truthSet : Fml → Set W
  | .var n => D.ι n
  | .wit => D.g
  | .neg φ => (truthSet φ)ᶜ
  | .or φ ψ => truthSet φ ∪ truthSet ψ
  | .box φ => {_w | truthSet φ = Set.univ}
  | .good φ => {_w | D.star ∈ truthSet φ}
  | .evil φ => {_w | D.star ∉ truthSet φ}
  | .neut _ => ∅

theorem setOf_const (P : Prop) :
    (P → {_w : W | P} = Set.univ) ∧ (¬ P → {_w : W | P} = ∅) :=
  ⟨fun h => Set.eq_univ_of_forall fun _ => h, fun h => Set.eq_empty_of_forall_notMem fun _ => h⟩

theorem truthSet_box (φ : Fml) : (D.truthSet φ = Set.univ → D.truthSet (□φ) = Set.univ) ∧
    (D.truthSet φ ≠ Set.univ → D.truthSet (□φ) = ∅) := setOf_const _

theorem truthSet_good (φ : Fml) : (D.star ∈ D.truthSet φ → D.truthSet (δ φ) = Set.univ) ∧
    (D.star ∉ D.truthSet φ → D.truthSet (δ φ) = ∅) := setOf_const _

theorem truthSet_evil (φ : Fml) : (D.star ∉ D.truthSet φ → D.truthSet (ε φ) = Set.univ) ∧
    (D.star ∈ D.truthSet φ → D.truthSet (ε φ) = ∅) :=
  ⟨(setOf_const _).1, fun h => (setOf_const _).2 (not_not.2 h)⟩

/-- Truth sets are the special case of `satD` in which the designation is constant. -/
theorem mem_truthSet_iff (φ : Fml) (w : W) :
    w ∈ D.truthSet φ ↔ satD (fun _ => D.star) D.ι D.g w φ := by
  induction φ generalizing w with
  | var n => rfl
  | wit => rfl
  | neg φ ih => exact not_congr (ih w)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ w) (ih₂ w)
  | box φ ih => exact Set.eq_univ_iff_forall.trans (forall_congr' ih)
  | good φ ih => exact ih D.star
  | evil φ ih => exact not_congr (ih D.star)
  | neut φ _ => exact Iff.rfl

section DesignationModel

variable {V : Type v} [LinearOrder V] {O : Type*}

open Classical in
/-- **Lemma 4.10 (Designation Models)** [lem:designation]: the structure `M_D`.  The propositions are
the members of a type `O` of objects, one for each set of worlds: `p : Set W ≃ O` is the map
`W₁ ↦ p_{W₁}`.  Nothing else is assumed about `O`.  That `M_D` is a model (part (1) of the lemma) is
the content of the proof obligations. -/
noncomputable def model (lo hi : V) (hlt : lo < hi) (p : Set W ≃ O) : Model V where
  Prp := O
  neg o := p (p.symm o)ᶜ
  or o o' := p (p.symm o ∪ p.symm o')
  nec o := p {_w | p.symm o = Set.univ}
  good o := p {_w | D.star ∈ p.symm o}
  evil o := p {_w | D.star ∉ p.symm o}
  neut _ := p ∅
  I n := p (D.ι n)
  Iwit := p D.g
  A o := if D.star ∈ p.symm o then hi else lo
  W := Set.range fun w : W => {o | w ∈ p.symm o}
  nonempty := ⟨_, D.star, rfl⟩
  neg_mem := by rintro _ ⟨w, rfl⟩ o; simp
  or_mem := by rintro _ ⟨w, rfl⟩ o o'; simp
  nec_mem := by rintro _ ⟨w, rfl⟩ o; simp [Set.eq_univ_iff_forall]
  good_mem := by
    rintro _ ⟨w, rfl⟩ o
    by_cases h : D.star ∈ p.symm o <;> simp [h, hlt, hlt.le]
  evil_mem := by
    rintro _ ⟨w, rfl⟩ o
    by_cases h : D.star ∈ p.symm o <;> simp [h, hlt, hlt.le]
  neut_mem := by
    rintro _ ⟨w, rfl⟩ o
    by_cases h : D.star ∈ p.symm o <;> simp [h, hlt.ne, hlt.ne']

variable {lo hi : V} (hlt : lo < hi) (p : Set W ≃ O)

/-- The world `ŵ = {p_{W₁} : w ∈ W₁}` of `M_D`. -/
def world (w : W) : (D.model lo hi hlt p).W := ⟨{o | w ∈ p.symm o}, w, rfl⟩

/-- **Lemma 4.10(1) (Designation Models)** [lem:designation]: `p_{W₁}` belongs exactly to the worlds
`ŵ` with `w ∈ W₁`. -/
theorem _root_.AL.lemma_4_10_1 (S : Set W) (w : W) : p S ∈ (D.world hlt p w).1 ↔ w ∈ S := by
  change w ∈ p.symm (p S) ↔ _
  rw [p.symm_apply_apply]

/-- **Lemma 4.10(2) (Designation Models)** [lem:designation], first part: `⟦φ⟧ = p_{|φ|_D}`. -/
theorem _root_.AL.lemma_4_10_2 (φ : Fml) : (D.model lo hi hlt p).den φ = p (D.truthSet φ) := by
  have key : ∀ S, p.symm (p S) = S := p.symm_apply_apply
  induction φ with
  | var n => rfl
  | wit => rfl
  | neg φ ih =>
    change p (p.symm ((D.model lo hi hlt p).den φ))ᶜ = _
    rw [ih, key]; rfl
  | or φ ψ ih₁ ih₂ =>
    change p (p.symm ((D.model lo hi hlt p).den φ) ∪ p.symm ((D.model lo hi hlt p).den ψ)) = _
    rw [ih₁, ih₂, key, key]; rfl
  | box φ ih =>
    change p {_w | p.symm ((D.model lo hi hlt p).den φ) = Set.univ} = _
    rw [ih, key]; rfl
  | good φ ih =>
    change p {_w | D.star ∈ p.symm ((D.model lo hi hlt p).den φ)} = _
    rw [ih, key]; rfl
  | evil φ ih =>
    change p {_w | D.star ∉ p.symm ((D.model lo hi hlt p).den φ)} = _
    rw [ih, key]; rfl
  | neut φ _ => rfl

/-- **Lemma 4.10(2) (Designation Models)** [lem:designation], second part: `M_D, ŵ ⊨ φ` iff
`w ∈ |φ|_D`. -/
theorem _root_.AL.lemma_4_10_2' (φ : Fml) (w : W) :
    (D.model lo hi hlt p).Sat (D.world hlt p w) φ ↔ w ∈ D.truthSet φ := by
  unfold Model.Sat; rw [lemma_4_10_2]; exact lemma_4_10_1 D hlt p _ w

theorem worlds_surj (w : (D.model lo hi hlt p).W) : ∃ w', w = D.world hlt p w' := by
  obtain ⟨_, w, rfl⟩ := w; exact ⟨w, rfl⟩

open Classical in
theorem val_model (φ : Fml) :
    (D.model lo hi hlt p).val φ = if D.star ∈ D.truthSet φ then hi else lo := by
  change (if D.star ∈ p.symm ((D.model lo hi hlt p).den φ) then hi else lo) = _
  rw [lemma_4_10_2, p.symm_apply_apply]

theorem star_mem_neg (φ : Fml) : D.star ∈ D.truthSet (∼φ) ↔ D.star ∉ D.truthSet φ := Iff.rfl

theorem model_dn : (D.model lo hi hlt p).DN := fun φ => by
  classical
  rw [val_model, val_model]
  simp only [star_mem_neg, not_not]

theorem model_idealAt : (D.model lo hi hlt p).IdealAt (D.world hlt p D.star) := fun φ => by
  classical
  rw [lemma_4_10_2', Model.good_iff, val_model, val_model]
  by_cases h : D.star ∈ D.truthSet φ <;> simp [star_mem_neg, h, hlt, hlt.le]

/-- **Lemma 4.10(3) (Designation Models)** [lem:designation]: `M_D` is an intended model. -/
theorem _root_.AL.lemma_4_10_3 : (D.model lo hi hlt p).Intended := by
  classical
  have h := (D.model_idealAt hlt p).hasIdeal (D.model_dn hlt p)
  refine Model.intended_iff.2 ⟨h.nig, h.dist, fun φ ψ himp => ?_, ?_⟩
  · rw [val_model, val_model]
    have := (lemma_4_10_2' D hlt p φ D.star)
    by_cases hφ : D.star ∈ D.truthSet φ
    · have hψ := (lemma_4_10_2' D hlt p ψ D.star).1
        (Model.valid_box_imp.1 himp _ (this.2 hφ))
      simp [hφ, hψ]
    · by_cases hψ : D.star ∈ D.truthSet ψ <;> simp [hφ, hψ, hlt.le]
  · obtain ⟨w, hw⟩ := D.g_nonempty
    obtain ⟨w', hw'⟩ : ∃ w, w ∉ D.g := by
      by_contra hne; push Not at hne; exact D.g_ne_univ (Set.eq_univ_of_forall hne)
    exact ⟨⟨_, (lemma_4_10_2' D hlt p 𝔤 w).2 hw⟩, _, fun h => hw' ((lemma_4_10_2' D hlt p 𝔤 w').1 h)⟩

/-- After Theorem 4.12: designation models satisfy LPP. -/
theorem model_lpp : (D.model lo hi hlt p).LPP := by
  classical
  have hM := lemma_4_10_3 D hlt p
  refine (Model.proposition_3_13_2 hM).2 fun φ ψ hφ hψ => ?_
  have key : ∀ χ, (D.model lo hi hlt p).Good χ → (D.model lo hi hlt p).val χ = hi := fun χ hχ => by
    have := (lemma_4_10_2' D hlt p χ D.star).1 ((D.model_idealAt hlt p χ).1 hχ)
    rw [val_model]; simp [this]
  rw [key φ hφ, key ψ hψ]

end DesignationModel

end Designation

/-! ### Maximal consistent sets -/

section MaxConsistent

variable {Ax Γ Δ : Set Fml} {φ ψ : Fml}

theorem Consistent.mono (h : Γ ⊆ Δ) (hΔ : Consistent Ax Δ) : Consistent Ax Γ :=
  fun ⟨ψ, h₁, h₂⟩ => hΔ ⟨ψ, h₁.mono h, h₂.mono h⟩

/-- `Γ ∪ {¬φ}` is consistent iff `φ` is not derivable from `Γ` (Step 1 of the proof of
Theorem 4.12). -/
theorem consistent_insert_neg : Consistent Ax (insert (∼φ) Γ) ↔ ¬ Derives Ax Γ φ := by
  rw [consistent_iff, Derives.deduction]
  exact not_congr ⟨fun h => h.tc1 (by bool_taut), fun h => h.tc1 (by bool_taut)⟩

/-- *Lindenbaum's Lemma*: every consistent set is included in a maximal consistent set.  (The proof
uses Zorn's Lemma instead of an enumeration of the countable language.) -/
theorem lindenbaum (h : Consistent Ax Γ) : ∃ Δ, Γ ⊆ Δ ∧ MaxConsistent Ax Δ := by
  obtain ⟨Δ, hΓ, hΔ, hmax⟩ := zorn_subset_nonempty {Δ | Consistent Ax Δ} (by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro ⟨ψ, h₁, h₂⟩
    -- finitely many premises lie in one member of the chain
    have fin : ∀ l : List Fml, (∀ γ ∈ l, γ ∈ ⋃₀ c) → ∃ s ∈ c, ∀ γ ∈ l, γ ∈ s := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨_, hne.some_mem, by simp⟩
      | cons γ l ih =>
        intro hl
        obtain ⟨s, hs, hls⟩ := ih fun χ hχ => hl χ (by simp [hχ])
        obtain ⟨t, ht, hγ⟩ := hl γ (by simp)
        rcases hchain.total hs ht with hst | hst
        · exact ⟨t, ht, by simpa [hγ] using fun χ hχ => hst (hls χ hχ)⟩
        · exact ⟨s, hs, by simpa [hst hγ] using hls⟩
    obtain ⟨l, hl, hp⟩ := derives_iff.1 (h₁.tc2 h₂ (φ := ⊥') (by bool_taut))
    obtain ⟨s, hs, hls⟩ := fin l hl
    exact consistent_iff.1 (hc hs) (derives_iff.2 ⟨l, hls, hp⟩)) Γ h
  refine ⟨Δ, hΓ, hΔ, fun ψ => ?_⟩
  by_contra hne
  push Not at hne
  -- neither `ψ` nor `¬ψ` can be added consistently
  have h₁ : ¬ Consistent Ax (insert ψ Δ) := fun hc =>
    hne.1 (hmax hc (Set.subset_insert _ _) (Set.mem_insert _ _))
  have h₂ : ¬ Consistent Ax (insert (∼ψ) Δ) := fun hc =>
    hne.2 (hmax hc (Set.subset_insert _ _) (Set.mem_insert _ _))
  rw [consistent_insert_neg, not_not] at h₂
  rw [consistent_iff, Derives.deduction, not_not] at h₁
  exact consistent_iff.1 hΔ (Derives.mp h₁ h₂)

namespace MaxConsistent

variable (h : MaxConsistent Ax Δ)
include h

/-- A maximal consistent set contains every formula derivable from it. -/
theorem mem_of_derives (hφ : Derives Ax Δ φ) : φ ∈ Δ :=
  (h.2 φ).resolve_right fun hn => h.1 ⟨φ, hφ, .of_mem hn⟩

theorem mem_iff_derives : φ ∈ Δ ↔ Derives Ax Δ φ := ⟨.of_mem, h.mem_of_derives⟩

theorem mem_of_prov (hφ : Prov Ax φ) : φ ∈ Δ := h.mem_of_derives (.of_prov hφ)

theorem mem_mp (hp : Prov Ax (φ ➝ ψ)) (hφ : φ ∈ Δ) : ψ ∈ Δ :=
  h.mem_of_derives (.mp' hp (.of_mem hφ))

/-- A maximal consistent set contains exactly one of `ψ` and `¬ψ`. -/
theorem mem_neg : ∼φ ∈ Δ ↔ φ ∉ Δ :=
  ⟨fun hn hφ => h.1 ⟨φ, .of_mem hφ, .of_mem hn⟩, (h.2 φ).resolve_left⟩

theorem mem_or : φ ⋎ ψ ∈ Δ ↔ φ ∈ Δ ∨ ψ ∈ Δ := by
  constructor
  · intro ho
    by_contra hne
    push Not at hne
    exact h.1 ⟨φ ⋎ ψ, .of_mem ho, Derives.tc2 (.of_mem (h.mem_neg.2 hne.1))
      (.of_mem (h.mem_neg.2 hne.2)) (by bool_taut)⟩
  · rintro (hφ | hφ)
    · exact h.mem_mp (.taut (by bool_taut)) hφ
    · exact h.mem_mp (.taut (by bool_taut)) hφ

/-- Membership in a maximal consistent set is a Boolean valuation. -/
theorem boolVal : BoolVal (· ∈ Δ) := ⟨fun _ => h.mem_neg, fun _ _ => h.mem_or⟩

theorem mem_imp : (φ ➝ ψ) ∈ Δ ↔ (φ ∈ Δ → ψ ∈ Δ) := h.boolVal.imp φ ψ
theorem mem_iff : (φ ⭤ ψ) ∈ Δ ↔ (φ ∈ Δ ↔ ψ ∈ Δ) := h.boolVal.iff φ ψ
theorem mem_and : φ ⋏ ψ ∈ Δ ↔ φ ∈ Δ ∧ ψ ∈ Δ := h.boolVal.and φ ψ

end MaxConsistent

/-- If a set contains every theorem and is closed under modus ponens, and contains exactly one of `ψ`
and `¬ψ` for every `ψ`, it is maximal consistent (Step 3 of the proof of Theorem 4.12). -/
theorem maxConsistent_of_closed (h₁ : ∀ φ, Prov Ax φ → φ ∈ Δ)
    (h₂ : ∀ φ ψ, (φ ➝ ψ) ∈ Δ → φ ∈ Δ → ψ ∈ Δ) (h₃ : ∀ φ, ∼φ ∈ Δ ↔ φ ∉ Δ) : MaxConsistent Ax Δ := by
  have hand : ∀ φ ψ, φ ∈ Δ → ψ ∈ Δ → φ ⋏ ψ ∈ Δ := fun φ ψ hφ hψ =>
    h₂ _ _ (h₂ φ (ψ ➝ φ ⋏ ψ) (h₁ _ (.taut (by bool_taut))) hφ) hψ
  have hconj : ∀ l : List Fml, (∀ γ ∈ l, γ ∈ Δ) → Fml.conj l ∈ Δ := fun l => by
    induction l with
    | nil => exact fun _ => h₁ _ (.taut fun v hv => hv.top)
    | cons φ l ih =>
      intro hl
      refine h₂ (φ ⋏ Fml.conj l) _ (h₁ _ (.taut fun v hv => ?_))
        (hand _ _ (hl φ (by simp)) (ih fun ψ hψ => hl ψ (by simp [hψ])))
      rw [hv.imp, hv.and, hv.conj, hv.conj]; simp
  have hcl : ∀ φ, Derives Ax Δ φ → φ ∈ Δ := fun φ hφ => by
    obtain ⟨l, hl, hp⟩ := derives_iff.1 hφ
    exact h₂ _ _ (h₁ _ hp) (hconj l hl)
  exact ⟨fun ⟨ψ, ha, hb⟩ => (h₃ ψ).1 (hcl _ hb) (hcl _ ha), fun ψ => by
    rw [h₃]; exact em _⟩

end MaxConsistent

/-! ### The canonical designation structure (Steps 2 to 5 of the proof of Theorem 4.12) -/

section Canonical

variable {Δ₀ : Set Fml} (h₀ : MaxConsistent ALax Δ₀)

/-- `W_c`: the maximal consistent sets that include `N₀ = {ψ : □ψ ∈ Δ₀}` (Step 2). -/
def CanonWorld (Δ₀ : Set Fml) : Type :=
  {Δ : Set Fml // MaxConsistent ALax Δ ∧ ∀ ψ, □ψ ∈ Δ₀ → ψ ∈ Δ}

include h₀

/-- Step 2: `Δ₀ ∈ W_c`. -/
def canonBase : CanonWorld Δ₀ := ⟨Δ₀, h₀, fun _ h => h₀.mem_mp (.T _) h⟩

/-- Step 2: `□ψ ∈ Δ` iff `□ψ ∈ Δ₀`, by 4 and 5. -/
theorem canon_box (Δ : CanonWorld Δ₀) (ψ : Fml) : □ψ ∈ Δ.1 ↔ □ψ ∈ Δ₀ := by
  refine ⟨fun h => ?_, fun h => Δ.2.2 _ (h₀.mem_mp (.four ψ) h)⟩
  by_contra hn
  have h₁ : □(∼□ψ) ∈ Δ₀ := h₀.mem_mp (Prov.not_box_imp_box_not_box ψ) (h₀.mem_neg.2 hn)
  exact Δ.2.1.mem_neg.1 (Δ.2.2 _ h₁) h

/-- Step 2: `□ψ ∈ Δ₀` iff `ψ ∈ Δ` for every `Δ ∈ W_c`. -/
theorem canon_box_iff (ψ : Fml) : □ψ ∈ Δ₀ ↔ ∀ Δ : CanonWorld Δ₀, ψ ∈ Δ.1 := by
  refine ⟨fun h Δ => Δ.2.2 ψ h, fun h => ?_⟩
  by_contra hn
  -- otherwise `N₀ ∪ {¬ψ}` is consistent, by K and necessitation
  have hcons : Consistent ALax (insert (∼ψ) {χ | □χ ∈ Δ₀}) := by
    rw [consistent_insert_neg]
    intro hd
    obtain ⟨l, hl, hp⟩ := derives_iff.1 hd
    refine hn (h₀.mem_mp hp.box_mono ?_)
    clear hp hd
    induction l with
    | nil => exact h₀.mem_of_prov (.nec (.taut fun v hv => hv.top))
    | cons χ l ih =>
      have h₁ : Prov ALax (□χ ➝ □(Fml.conj l) ➝ □(Fml.conj (χ :: l))) :=
        .box_mono₂ (.taut fun v hv => by
          rw [hv.imp, hv.imp, hv.conj, hv.conj]; intro h₁ h₂; simpa using ⟨h₁, h₂⟩)
      exact h₀.mem_imp.1 (h₀.mem_mp h₁ (hl χ (by simp))) (ih fun χ hχ => hl χ (by simp [hχ]))
  obtain ⟨Δ, hsub, hΔ⟩ := lindenbaum hcons
  have hmem := h ⟨Δ, hΔ, fun χ hχ => hsub (Set.mem_insert_of_mem _ hχ)⟩
  exact hΔ.mem_neg.1 (hsub (Set.mem_insert _ _)) hmem

/-- Step 3: `Δ* = {ψ : δ(ψ) ∈ Δ₀}` belongs to `W_c`. -/
def canonStar : CanonWorld Δ₀ := ⟨{ψ | δ ψ ∈ Δ₀}, maxConsistent_of_closed
    (fun φ hφ => h₀.mem_of_prov (.mp (thm_nig φ) (.nec hφ)))
    (fun φ ψ h₁ h₂ => h₀.mem_imp.1 (h₀.mem_mp (lemma_4_11_3 φ ψ) h₁) h₂)
    (fun φ => (h₀.mem_iff.1 (h₀.mem_of_prov (thm_not_good φ))).symm.trans h₀.mem_neg),
  fun ψ hψ => h₀.mem_mp (thm_nig ψ) hψ⟩

/-- Step 4 for `δ`: `δ(ψ) ∈ Δ` iff `δ(ψ) ∈ Δ₀`. -/
theorem canon_good (Δ : CanonWorld Δ₀) (ψ : Fml) : δ ψ ∈ Δ.1 ↔ δ ψ ∈ Δ₀ := by
  have key : ∀ χ, δ χ ∈ Δ₀ → δ χ ∈ Δ.1 := fun χ hχ => Δ.2.2 _ (h₀.mem_mp (thm_ip χ) hχ)
  refine ⟨fun h => ?_, key ψ⟩
  by_contra hn
  have h₁ : δ (∼ψ) ∈ Δ₀ :=
    (h₀.mem_iff.1 (h₀.mem_of_prov (thm_not_good ψ))).1 (h₀.mem_neg.2 hn)
  exact Δ.2.1.mem_neg.1 ((Δ.2.1.mem_iff.1 (Δ.2.1.mem_of_prov (thm_not_good ψ))).2 (key _ h₁)) h

/-- Step 5: the canonical designation structure `D_c = (W_c, ι_c, Δ*)`. -/
def canonDesignation : Designation (CanonWorld Δ₀) where
  ι n := {Δ | .var n ∈ Δ.1}
  g := {Δ | 𝔤 ∈ Δ.1}
  g_nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hne
    have h₁ : □(∼𝔤) ∈ Δ₀ := (canon_box_iff h₀ _).2 fun Δ => Δ.2.1.mem_neg.2 (hne Δ)
    have h₂ : ∼□(∼𝔤) ∈ Δ₀ :=
      h₀.mem_of_prov ((Prov.cw (axioms_subset {.CW})).tc1 (by unfold Fml.dia; bool_taut))
    exact h₀.mem_neg.1 h₂ h₁
  g_ne_univ := fun he => by
    have h₁ : □(∼(∼𝔤)) ∈ Δ₀ := (canon_box_iff h₀ _).2 fun Δ => by
      rw [Δ.2.1.mem_neg, Δ.2.1.mem_neg, not_not]
      exact (he ▸ Set.mem_univ Δ : Δ ∈ {Δ : CanonWorld Δ₀ | 𝔤 ∈ Δ.1})
    exact h₀.mem_neg.1 (h₀.mem_of_prov thm_dia_not_wit) h₁
  star := canonStar h₀

/-- Step 5, truth lemma: `Δ ∈ |ψ|_{D_c}` iff `ψ ∈ Δ`. -/
theorem canon_truth (ψ : Fml) (Δ : CanonWorld Δ₀) :
    Δ ∈ (canonDesignation h₀).truthSet ψ ↔ ψ ∈ Δ.1 := by
  induction ψ generalizing Δ with
  | var n => rfl
  | wit => rfl
  | neg φ ih => exact (not_congr (ih Δ)).trans Δ.2.1.mem_neg.symm
  | or φ ψ ih₁ ih₂ => exact (or_congr (ih₁ Δ) (ih₂ Δ)).trans Δ.2.1.mem_or.symm
  | box φ ih =>
    rw [canon_box h₀, canon_box_iff h₀]
    exact Set.eq_univ_iff_forall.trans (forall_congr' ih)
  | good φ ih =>
    rw [canon_good h₀]
    exact ih (canonStar h₀)
  | evil φ ih =>
    rw [Δ.2.1.mem_iff.1 (Δ.2.1.mem_of_prov (thm_evil φ)),
      ← Δ.2.1.mem_iff.1 (Δ.2.1.mem_of_prov (thm_not_good φ)), Δ.2.1.mem_neg, canon_good h₀]
    exact not_congr (ih (canonStar h₀))
  | neut φ _ =>
    exact iff_of_false id (Δ.2.1.mem_neg.1 (Δ.2.1.mem_of_prov (thm_unn φ)))

end Canonical

/-! ### Theorem 4.12 -/

variable {Γ : Set Fml} {φ : Fml}

/-- **Theorem 4.12 (Strong Completeness)** [thm:completeness], second sentence, for designation
structures: if `Γ ⊬ φ`, some designation structure has a world at which every member of `Γ` holds and
`φ` fails. -/
theorem exists_designation (h : ¬ Derives ALax Γ φ) :
    ∃ (W : Type) (D : Designation W) (w : W), (∀ γ ∈ Γ, w ∈ D.truthSet γ) ∧ w ∉ D.truthSet φ := by
  obtain ⟨Δ₀, hsub, h₀⟩ := lindenbaum (consistent_insert_neg.2 h)
  refine ⟨CanonWorld Δ₀, canonDesignation h₀, canonBase h₀, fun γ hγ => ?_, ?_⟩
  · exact (canon_truth h₀ γ _).2 (hsub (Set.mem_insert_of_mem _ hγ))
  · rw [canon_truth h₀]
    exact h₀.mem_neg.1 (hsub (Set.mem_insert _ _))

section Main

variable {V : Type v} [LinearOrder V] {lo hi : V}

/-- **Theorem 4.12 (Strong Completeness)** [thm:completeness], second sentence: if `Γ ⊬ φ`, some
designation model `M_D` has a world at which every member of `Γ` holds and `φ` fails.  The scale `V`
must have two values `lo < hi`; the model can be found in every universe. -/
theorem theorem_4_12_countermodel (hlt : lo < hi) (h : ¬ Derives ALax Γ φ) :
    ∃ (W : Type) (D : Designation W) (O : Type u) (p : Set W ≃ O) (w : (D.model lo hi hlt p).W),
      (∀ γ ∈ Γ, (D.model lo hi hlt p).Sat w γ) ∧ ¬ (D.model lo hi hlt p).Sat w φ := by
  obtain ⟨W, D, w, h₁, h₂⟩ := exists_designation h
  refine ⟨W, D, ULift.{u} (Set W), Equiv.ulift.symm, D.world hlt _ w, fun γ hγ => ?_, fun hφ => ?_⟩
  · exact (lemma_4_10_2' D hlt _ γ w).2 (h₁ γ hγ)
  · exact h₂ ((lemma_4_10_2' D hlt _ φ w).1 hφ)

/-- A general form of Theorem 4.12: `AL` is sound and strongly complete for every class of models that
contains the designation models and whose members validate the axioms. -/
theorem strong_completeness_for (hlt : lo < hi) (𝒞 : Model.{u} V → Prop)
    (hsound : ∀ M, 𝒞 M → ∀ χ ∈ ALax, M ⊨ χ)
    (hdes : ∀ (W : Type) (D : Designation W) (O : Type u) (p : Set W ≃ O),
      𝒞 (D.model lo hi hlt p)) :
    Derives ALax Γ φ ↔
      ∀ M : Model.{u} V, 𝒞 M → ∀ w : M.W, (∀ γ ∈ Γ, M.Sat w γ) → M.Sat w φ := by
  refine ⟨fun h M hM w hΓ => Model.sound_derives (hsound M hM) h w hΓ, fun h => ?_⟩
  by_contra hn
  obtain ⟨W, D, O, p, w, h₁, h₂⟩ := theorem_4_12_countermodel.{u} hlt hn
  exact h₂ (h _ (hdes W D O p) w h₁)

/-- **Theorem 4.12 (Strong Completeness)** [thm:completeness]: `Γ ⊢ φ` iff `φ` holds at every world of
every intended model at which every member of `Γ` holds. -/
theorem theorem_4_12 (hlt : lo < hi) : Derives ALax Γ φ ↔
    ∀ M : Model.{u} V, M.Intended → ∀ w : M.W, (∀ γ ∈ Γ, M.Sat w γ) → M.Sat w φ :=
  strong_completeness_for hlt Model.Intended (fun _ hM => hM.hasIdeal.valid_axioms hM.wit)
    fun _ D _ p => lemma_4_10_3 D hlt p

/-- **Theorem 4.12 (Strong Completeness)** [thm:completeness], last sentence: a formula is a theorem
of `AL` iff it is valid in every intended model. -/
theorem theorem_4_12_theorems (hlt : lo < hi) :
    ⊢ φ ↔ ∀ M : Model.{u} V, M.Intended → M ⊨ φ := by
  rw [Thm, ← Derives.empty_iff, theorem_4_12.{u} hlt]
  exact ⟨fun h M hM w => h M hM w (by simp), fun h M hM w _ => h M hM w⟩

/-- **Theorem 4.12 (Strong Completeness)** [thm:completeness], with quantification over the intended models
over *all* scales of values (in some universe), and not only over those with one fixed scale.  A scale with
one value has no intended models (`no_intended_model_of_subsingleton`). -/
theorem theorem_4_12_all_scales : Derives ALax Γ φ ↔
    ∀ (V : Type v) [LinearOrder V] (M : Model.{u} V), M.Intended → ∀ w : M.W,
      (∀ γ ∈ Γ, M.Sat w γ) → M.Sat w φ := by
  refine ⟨fun h V _ M hM w hΓ => M.soundness_derives hM h w hΓ, fun h => ?_⟩
  let _ : LinearOrder (ULift.{v} Bool) := LinearOrder.lift' ULift.down ULift.down_injective
  exact (theorem_4_12.{u} (V := ULift.{v} Bool) (lo := ⟨false⟩) (hi := ⟨true⟩)
    (show false < true by decide)).2 fun M hM => h _ M hM

/-! ### Text after Theorem 4.12 -/

/-- "Hence `AL` is also complete for the class of designation models." -/
theorem complete_designation (hlt : lo < hi) : Derives ALax Γ φ ↔
    ∀ (W : Type) (D : Designation W) (O : Type u) (p : Set W ≃ O) (w : (D.model lo hi hlt p).W),
      (∀ γ ∈ Γ, (D.model lo hi hlt p).Sat w γ) → (D.model lo hi hlt p).Sat w φ := by
  refine ⟨fun h W D O p w hΓ => Model.soundness_derives (lemma_4_10_3 D hlt p) h w hΓ, fun h => ?_⟩
  by_contra hn
  obtain ⟨W, D, O, p, w, h₁, h₂⟩ := theorem_4_12_countermodel.{u} hlt hn
  exact h₂ (h W D O p w h₁)

/-- "`AL` has the same theorems if these two principles [Common Conditions and No Necessary Evil] take
the place of (MV) in the definition"; the same holds for consequence from premises. -/
theorem complete_principles (hlt : lo < hi) : Derives ALax Γ φ ↔
    ∀ M : Model.{u} V, (M.DN ∧ M.NonDegeneracy ∧ M.Distribution ∧ M.CommonConditions ∧
      M.NoNecessaryEvil ∧ M.WitContingent) →
      ∀ w : M.W, (∀ γ ∈ Γ, M.Sat w γ) → M.Sat w φ :=
  strong_completeness_for hlt _
    (fun _ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => Model.HasIdeal.valid_axioms
      ⟨h₁, Model.necImpGood_of_principles h₂ h₄ h₅, h₃⟩ h₆)
    fun _ D _ p => by
      have h := lemma_4_10_3 D hlt p
      exact ⟨h.dn, h.nonDegeneracy, h.dist, h.principles.2.1, h.principles.2.2, h.wit⟩

/-- "Adding the Local Peak Property to Definition 2.18 would not change the theorems either." -/
theorem complete_lpp (hlt : lo < hi) : Derives ALax Γ φ ↔
    ∀ M : Model.{u} V, (M.Intended ∧ M.LPP) →
      ∀ w : M.W, (∀ γ ∈ Γ, M.Sat w γ) → M.Sat w φ :=
  strong_completeness_for hlt _ (fun _ hM => hM.1.hasIdeal.valid_axioms hM.1.wit)
    fun _ D _ p => ⟨lemma_4_10_3 D hlt p, D.model_lpp hlt p⟩

/-- "Consequence from premises that hold at every world reduces to the local notion": `φ` holds at
every world of every intended model in which every member of `Γ` holds at every world iff
`{□γ : γ ∈ Γ} ⊢ φ`. -/
theorem global_consequence (hlt : lo < hi) :
    (∀ M : Model.{u} V, M.Intended → (∀ γ ∈ Γ, M ⊨ γ) → M ⊨ φ) ↔
      Derives ALax ((fun γ => □γ) '' Γ) φ := by
  rw [theorem_4_12.{u} hlt]
  constructor
  · intro h M hM w hΓ
    exact h M hM (fun γ hγ => Model.sat_box.1 (hΓ _ ⟨γ, hγ, rfl⟩)) w
  · rintro h M hM hΓ w
    refine h M hM w ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact Model.sat_box.2 (hΓ γ hγ)

end Main

/-- `AL` is consistent. -/
theorem AL_consistent : ¬ ⊢ ⊥' := fun h => by
  obtain ⟨M, -, hM, -⟩ := lemma_2_2_general Nat.zero_lt_one 0
  obtain ⟨w⟩ : Nonempty M.W := inferInstance
  exact Model.not_sat_bot (Model.soundness hM h w)

/-! ### Remark 4.13: the operator "actually" -/

/-- Formulas without `𝔤`, `ε` and `η`. -/
def Fml.Plain : Fml → Prop
  | .var _ => True
  | .wit => False
  | .neg φ => φ.Plain
  | .or φ ψ => φ.Plain ∧ ψ.Plain
  | .box φ => φ.Plain
  | .good φ => φ.Plain
  | .evil _ => False
  | .neut _ => False

/-- Truth at a world of a model of S5 with a designated world `w*`, where `δ` is read as "actually":
`δ(φ)` holds at `w` iff `φ` holds at `w*`.  The clauses for `𝔤`, `ε`, `η` play no role below. -/
def satActually {W : Type u} (ι : ℕ → Set W) (star : W) (w : W) : Fml → Prop
  | .var n => w ∈ ι n
  | .wit => False
  | .neg φ => ¬ satActually ι star w φ
  | .or φ ψ => satActually ι star w φ ∨ satActually ι star w ψ
  | .box φ => ∀ w', satActually ι star w' φ
  | .good φ => satActually ι star star φ
  | .evil _ => False
  | .neut _ => False

theorem truthSet_plain {W : Type u} (D : Designation W) (hφ : φ.Plain) (w : W) :
    w ∈ D.truthSet φ ↔ satActually D.ι D.star w φ := by
  induction φ generalizing w with
  | var n => rfl
  | wit => exact hφ.elim
  | neg φ ih => exact not_congr (ih hφ w)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ hφ.1 w) (ih₂ hφ.2 w)
  | box φ ih => exact Set.eq_univ_iff_forall.trans (forall_congr' (ih hφ))
  | good φ ih => exact ih hφ D.star
  | evil φ _ => exact hφ.elim
  | neut φ _ => exact hφ.elim

/-- Doubling every world does not change the satisfaction of formulas without `𝔤`, `ε`, `η`. -/
theorem satActually_double {W : Type u} (ι : ℕ → Set W) (star : W) (hφ : φ.Plain) (w : W × Bool) :
    satActually (fun n => {w : W × Bool | w.1 ∈ ι n}) (star, true) w φ ↔
      satActually ι star w.1 φ := by
  induction φ generalizing w with
  | var n => rfl
  | wit => exact hφ.elim
  | neg φ ih => exact not_congr (ih hφ w)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ hφ.1 w) (ih₂ hφ.2 w)
  | box φ ih => exact ⟨fun h w' => (ih hφ (w', true)).1 (h _), fun h w' => (ih hφ w').2 (h _)⟩
  | good φ ih => exact ih hφ (star, true)
  | evil φ _ => exact hφ.elim
  | neut φ _ => exact hφ.elim

/-- **Remark 4.13 (The Operator 'Actually')** [rem:actually]: the theorems of `AL` without `𝔤`, `ε` and
`η` are the formulas that hold, with `δ` read as "actually", at every world of every model of S5 with
a designated world, models with a single world included. -/
theorem remark_4_13 (hφ : φ.Plain) :
    ⊢ φ ↔ ∀ (W : Type) (ι : ℕ → Set W) (star w : W), satActually ι star w φ := by
  constructor
  · intro h W ι star w
    -- double every world, so that `𝔤` can be contingent
    let D : Designation (W × Bool) :=
      { ι := fun n => {w | w.1 ∈ ι n}
        g := {w | w.2 = true}
        g_nonempty := ⟨(star, true), rfl⟩
        g_ne_univ := fun he => by
          have : (star, false) ∈ {w : W × Bool | w.2 = true} := he ▸ Set.mem_univ _
          exact Bool.false_ne_true this
        star := (star, true) }
    have hv := Model.soundness (lemma_4_10_3 D Nat.zero_lt_one (Equiv.refl _)) h
      (D.world Nat.zero_lt_one (Equiv.refl _) (w, true))
    rw [lemma_4_10_2', truthSet_plain D hφ] at hv
    exact (satActually_double ι star hφ (w, true)).1 hv
  · intro h
    by_contra hn
    obtain ⟨W, D, w, -, hw⟩ := exists_designation (mt Derives.empty_iff.1 hn)
    exact hw ((truthSet_plain D hφ w).2 (h W D.ι D.star w))

end AL
